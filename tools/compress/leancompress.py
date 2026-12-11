#!/usr/bin/env python3
"""Tools for compressing a Lean 4 development after its statements of record are proved.

  leancompress.py dead  <repo> <module> [--via M] [--root NAME ...]
      List the declarations of <module> that no root constant depends on, by walking the
      constants reachable from the roots in the built environment. Roots default to the
      `[records] names` of <repo>/conductor.toml; --via is the module that declares them
      (default Solution).
  leancompress.py fingerprint <repo> <module> [<module> ...]
      Print name, kind and type hash of every user-facing constant of the modules (private
      ones included), sorted. Diff the output before and after a change: equal lines mean
      the statements are the same terms.
  leancompress.py passes <repo> <file.lean> [--jobs N] [--passes delete,tail,delete] [--log F]
      Mechanical proof shortening. `delete` removes one tactic block (a line and its
      deeper-indented continuation); `tail` replaces the rest of a tactic block by one
      closing tactic. Only lines inside `theorem`/`lemma` tactic bodies (after a line ending
      in `:= by`) are changed, and the script asserts this before writing. Each candidate is
      checked by Lean with every other theorem body stubbed to `sorry`.

Run `lake build` first: `dead` and `fingerprint` read the built .olean files. None of the
three is a proof of anything; after any change run the full build and the audit.
See docs/COMPRESSION.md.
"""
import argparse, concurrent.futures as cf, json, os, re, subprocess, sys, tempfile, tomllib

LIVE_LEAN = r"""import Lean
open Lean
/-- <module> <via> <root>... : print the user-facing constants of <module> that are NOT
reachable (through types and values) from the root constants. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := args.head!.toName
  let via := args.tail!.head!.toName
  let roots := args.tail!.tail!.map String.toName
  let env ← importModules #[{module := mod, importAll := true}, {module := via, importAll := true}] {} (loadExts := false)
  let inMod (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some idx => env.header.moduleNames[idx.toNat]! == mod | none => false
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.head!; stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    for u in used do
      if !seen.contains u && (inMod u || roots.contains u) then stack := u :: stack
  let mut out := #[]
  for (n, _) in env.constants.map₁.toList do
    if inMod n && !seen.contains n && !(privateToUserName n).isInternalDetail then
      let u := privateToUserName n
      if u.isStr && !(u.getString!.endsWith "_simp" || u.getString!.startsWith "eq_" || u.getString!.endsWith "eq_def") then
        out := out.push u.toString
  for l in out.qsort (· < ·) do IO.println l
"""

FINGERPRINT_LEAN = r"""import Lean
open Lean
/-- Print name, kind and type hash of every non-internal constant of the modules given
as arguments (after importing them), sorted; definitions also get a value hash. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.toArray.map fun m => {module := m, importAll := true}) {} (loadExts := false)
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless mods.contains env.header.moduleNames[idx.toNat]! do continue
    if (privateToUserName n).isInternalDetail then continue
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque" | _ => "other"
    let v := match ci with
      | .defnInfo d => s!" value={d.value.hash}" | _ => ""
    out := out.push s!"{n} {kind} type={ci.type.hash}{v}"
  for l in out.qsort (· < ·) do IO.println l
"""

CLOSERS = ["omega", "simp", "grind", "simp_all", "aesop"]
DECL = re.compile(r"^(private |protected )?(theorem|lemma) ")
TIMEOUT = 120


def indent(s):
    return len(s) - len(s.lstrip(" "))


def blank(s):
    t = s.strip()
    return t == "" or t.startswith("--")


class Decl:
    def __init__(self, start, body, end):
        self.start, self.body, self.end = start, body, end  # body..end = tactic lines


def parse(lines):
    """Return theorem declarations whose proof is a tactic block opened by `:= by` at EOL."""
    decls, i, n = [], 0, len(lines)
    while i < n:
        if DECL.match(lines[i]):
            j = i + 1
            while j < n and (lines[j].strip() == "" or lines[j][0] == " "):
                j += 1
            end = j
            while end > i and lines[end - 1].strip() == "":
                end -= 1
            body = None
            for k in range(i, end):
                if lines[k].rstrip().endswith(":= by"):
                    body = k + 1
                    break
            if body is not None and body < end:
                decls.append(Decl(i, body, end))
            i = j
        else:
            i += 1
    return decls


def block_end(lines, i, lim):
    """Exclusive end of the block headed by line i: following lines indented deeper."""
    d, j, last = indent(lines[i]), i + 1, i + 1
    while j < lim:
        if lines[j].strip() == "":
            j += 1
            continue
        if indent(lines[j]) > d:
            j += 1
            last = j
        else:
            break
    return last


def tail_end(lines, i, lim):
    """Exclusive end of the run of lines from i that stay at indent >= indent(i)."""
    d, j, last = indent(lines[i]), i + 1, i + 1
    while j < lim:
        if lines[j].strip() == "":
            j += 1
            continue
        if indent(lines[j]) >= d:
            j += 1
            last = j
        else:
            break
    return last


def lake_env(repo):
    """The environment `lake env` gives, from a clean one (a conda env breaks elan)."""
    base = {"HOME": os.environ["HOME"],
            "PATH": os.path.expanduser("~/.elan/bin") + ":/usr/bin:/bin"}
    out = subprocess.run(["lake", "env", "printenv"], cwd=repo, env=base,
                         capture_output=True, text=True, check=True).stdout
    return dict(l.split("=", 1) for l in out.splitlines() if "=" in l)


def run_lean_script(repo, source, args):
    env = lake_env(repo)
    with tempfile.TemporaryDirectory(prefix="leancompress-") as tmp:
        path = os.path.join(tmp, "Script.lean")
        open(path, "w").write(source)
        r = subprocess.run([env["LEAN"], "--run", path, *args], cwd=repo, env=env,
                           capture_output=True, text=True)
    sys.stdout.write(r.stdout)
    sys.stderr.write(r.stderr)
    return r.returncode


class Env:
    def __init__(self, repo, jobs):
        self.repo, self.jobs = repo, jobs
        self.env = lake_env(repo)
        self.lean = self.env["LEAN"]
        self.opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                     "-DmaxSynthPendingDepth=3"]
        self.tmp = tempfile.mkdtemp(prefix="leancompress-")
        self.count = 0

    def check(self, text):
        self.count += 1
        fd, path = tempfile.mkstemp(suffix=".lean", dir=self.tmp)
        with os.fdopen(fd, "w") as f:
            f.write(text)
        try:
            r = subprocess.run([self.lean, *self.opts, path], cwd=self.repo, env=self.env,
                               capture_output=True, text=True, timeout=TIMEOUT)
            ok = r.returncode == 0 and ": error" not in r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            ok = False
        os.unlink(path)
        return ok

    def map(self, texts):
        with cf.ThreadPoolExecutor(self.jobs) as ex:
            return list(ex.map(self.check, texts))


def stubbed(lines, decls, keep, edits):
    """File text with every theorem body but `keep` replaced by sorry; edits applied to keep.

    edits: list of (lo, hi, replacement_lines), non-overlapping, inside keep's body."""
    out, pos = [], 0
    for d in decls:
        out += lines[pos:d.body]
        if d is keep:
            p = d.body
            for lo, hi, rep in sorted(edits):
                out += lines[p:lo] + rep
                p = hi
            out += lines[p:d.end]
        else:
            out.append("  sorry")
        pos = d.end
    out += lines[pos:]
    return "\n".join(out) + "\n"


def apply_all(lines, per_decl):
    out, pos = [], 0
    for d, edits in per_decl:
        for lo, hi, rep in sorted(edits):
            out += lines[pos:lo] + rep
            pos = hi
    out += lines[pos:]
    return out


def choose(cands):
    """Greedy non-overlapping subset, largest saving first."""
    chosen = []
    for c in sorted(cands, key=lambda c: -(c[1] - c[0] - len(c[2]))):
        if all(c[1] <= o[0] or c[0] >= o[1] for o in chosen):
            chosen.append(c)
    return chosen


def settle(env, lines, decls, accepted):
    """Combine per-declaration accepted edits; fall back to greedy when they interact."""
    per_decl, todo = [], []
    for d in decls:
        ch = choose(accepted.get(d.start, []))
        if ch:
            todo.append((d, ch))
    oks = env.map([stubbed(lines, decls, d, ch) for d, ch in todo])
    for (d, ch), ok in zip(todo, oks):
        if not ok:
            kept = []
            for c in ch:
                if env.check(stubbed(lines, decls, d, kept + [c])):
                    kept.append(c)
            ch = kept
        if ch:
            per_decl.append((d, ch))
    return per_decl


def pass_delete(env, lines, decls):
    cands = []
    for d in decls:
        for i in range(d.body, d.end):
            if blank(lines[i]):
                continue
            j = block_end(lines, i, d.end)
            if i == d.body and j == d.end:
                continue
            cands.append((d, (i, j, [])))
    oks = env.map([stubbed(lines, decls, d, [c]) for d, c in cands])
    acc = {}
    for (d, c), ok in zip(cands, oks):
        if ok:
            acc.setdefault(d.start, []).append(c)
    return settle(env, lines, decls, acc), len(cands)


def pass_tail(env, lines, decls):
    combo = "first | " + " | ".join(CLOSERS)
    cands = []
    for d in decls:
        for i in range(d.body, d.end):
            if blank(lines[i]):
                continue
            s = lines[i]
            ind = indent(s)
            bullet = s.lstrip().startswith("· ")
            j = block_end(lines, i, d.end) if bullet else tail_end(lines, i, d.end)
            if sum(1 for k in range(i, j) if lines[k].strip()) < 2:
                continue
            cands.append((d, i, j, " " * ind + ("· " if bullet else "")))
    oks = env.map([stubbed(lines, decls, d, [(i, j, [p + combo])]) for d, i, j, p in cands])
    hits = [c for c, ok in zip(cands, oks) if ok]
    # keep only outermost hits per declaration, then pin each to one closer
    acc = {}
    by_decl = {}
    for d, i, j, p in hits:
        by_decl.setdefault(d.start, (d, []))[1].append((i, j, [p]))
    pin = []
    for d, cs in by_decl.values():
        for i, j, (p,) in choose(cs):
            pin.append((d, i, j, p))
    tests = [stubbed(lines, decls, d, [(i, j, [p + c])]) for d, i, j, p in pin for c in CLOSERS]
    res = env.map(tests)
    for n, (d, i, j, p) in enumerate(pin):
        for m, c in enumerate(CLOSERS):
            if res[n * len(CLOSERS) + m]:
                acc.setdefault(d.start, []).append((i, j, [p + c]))
                break
    return settle(env, lines, decls, acc), len(cands)


def cmd_passes(a):
    path = os.path.join(a.repo, a.file)
    original = open(path).read().split("\n")
    if original[-1] == "":
        original.pop()
    lines = list(original)
    env = Env(a.repo, a.jobs)

    def skeleton(ls, ds):
        bounds = [Decl(0, 0, 0)] + ds + [Decl(len(ls), len(ls), 0)]
        return [l for d0, d1 in zip(bounds, bounds[1:]) for l in ls[d0.end:d1.body]]

    decls = parse(lines)
    frame = skeleton(lines, decls)
    print(f"{len(lines)} lines, {len(decls)} tactic-block theorems, "
          f"{sum(d.end - d.body for d in decls)} proof lines", flush=True)
    if not env.check("\n".join(lines) + "\n"):
        sys.exit("baseline does not compile")
    if not env.check(stubbed(lines, decls, None, [])):
        sys.exit("stubbed baseline does not compile")

    log = []
    for name in a.passes.split(","):
        for _ in range(3 if name == "delete" else 1):  # a delete pass repeats while it saves
            per_decl, ncand = (pass_delete if name == "delete" else pass_tail)(env, lines, decls)
            saved = sum(hi - lo - len(rep) for _, es in per_decl for lo, hi, rep in es)
            for d, es in per_decl:
                for lo, hi, rep in sorted(es):
                    log.append({"pass": name, "decl": lines[d.start][:80],
                                "removed": lines[lo:hi], "replacement": rep})
            lines = apply_all(lines, per_decl)
            decls = parse(lines)
            assert skeleton(lines, decls) == frame, "non-proof text changed"
            print(f"pass {name}: {ncand} candidates, {sum(len(e) for _, e in per_decl)} edits, "
                  f"-{saved} lines -> {len(lines)} (lean runs so far: {env.count})", flush=True)
            if not saved:
                break

    if not env.check("\n".join(lines) + "\n"):
        sys.exit("combined result does not compile; nothing written")
    open(path, "w").write("\n".join(lines) + "\n")
    if a.log:
        json.dump(log, open(a.log, "w"), indent=1, ensure_ascii=False)
    print(f"wrote {path}: {len(original)} -> {len(lines)} lines", flush=True)


def cmd_dead(a):
    roots = a.root
    if not roots:
        with open(os.path.join(a.repo, "conductor.toml"), "rb") as f:
            roots = tomllib.load(f)["records"]["names"]
    sys.exit(run_lean_script(a.repo, LIVE_LEAN, [a.module, a.via, *roots]))


def cmd_fingerprint(a):
    sys.exit(run_lean_script(a.repo, FINGERPRINT_LEAN, a.modules))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("dead")
    p.add_argument("repo"); p.add_argument("module")
    p.add_argument("--via", default="Solution")
    p.add_argument("--root", action="append", default=[])
    p.set_defaults(fn=cmd_dead)
    p = sub.add_parser("fingerprint")
    p.add_argument("repo"); p.add_argument("modules", nargs="+")
    p.set_defaults(fn=cmd_fingerprint)
    p = sub.add_parser("passes")
    p.add_argument("repo"); p.add_argument("file")
    p.add_argument("--jobs", type=int, default=12)
    p.add_argument("--passes", default="delete,tail,delete")
    p.add_argument("--log")
    p.set_defaults(fn=cmd_passes)
    a = ap.parse_args()
    a.fn(a)


if __name__ == "__main__":
    main()

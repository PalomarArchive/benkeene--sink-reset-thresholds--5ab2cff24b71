# Compressing the development after verification

`SinkReset/Plan.lean` was shortened from 2149 to 1074 lines at commit 1db501f072e8, after the four statements of
record had been proved, audited and registered. This file records how, as the procedure to follow on another
repository of the same layout. Who wrote the change and what happened to each declaration is in
`CORRESPONDENCE.md` §7; the checks that ran on the result are the §8 rows dated 2026-12-11.

## Purpose

A formalize run ends when the records are proved. What it leaves is correct and usually not readable: it carries
the scaffolding of the plan it was written from, and nothing in the run rewards removing it. The aim of
compression is a development whose declarations are the lemmas of the informal proof, each stated once, in the
order of the argument, so that a person can read the Lean beside `docs/PROOF.md`, and so that prose written from
the Lean later has something clean to follow. Fewer lines is the measure that is easy to take, not the aim.

## What may not change

- `Challenge.lean`, `Solution.lean`, `SinkReset/Basic.lean`, `records.yaml`, `comparator.json`, `lakefile.toml`,
  `lean-toolchain`, `lake-manifest.json`, `conductor.toml`.
- The types of the statements of record and of the `_dev` theorems `Solution.lean` names (checked by type hash).
- The axioms the records depend on.
- No `variable`, `include` or `omit` on an added line, and none of the constructs the audit's static scan
  reports (`sorry`, `native_decide`, new axioms, `implemented_by`, and the rest).

Everything else in the development library may be renamed, restated, merged or removed.

## Procedure

Work on a branch. Each step ends with a build.

**0. Baseline.** Build, and record the statement fingerprints.

```
lake build
python3 tools/compress/leancompress.py fingerprint . SinkReset.Plan SinkReset.Basic Solution > before.txt
```

**1. Remove what the records do not use.** List the declarations of the development that no record depends
on, delete them, build.

```
python3 tools/compress/leancompress.py dead . SinkReset.Plan
```

The list comes from the constants reachable from the records in the built environment, so it is exact where a
text search is not: here a text search for unused names found 32 declarations and the environment found 66. A
proof can need a removed declaration only while it elaborates, and then the build fails and says so; here it
did not.

Read the list before deleting. A long one means the development has two layers, and here it did: definitions and
theorems written to the plan, beside private copies with the definitions unfolded that the records were actually
proved from. That is worth knowing for the next step, because the layer to keep may be the worse-named one.

**2. Restructure by reading.** This is the step a script cannot do. Read the file from the top beside the
informal proof and change what a referee would query:

- A hypothesis written out in many signatures gets a name. The two-line distance hypothesis stood in a dozen
  signatures; it is `IsDist A d`.
- A lemma is stated as it is used. `few_bad` proved a pair of facts and one was used; `two_bad` took an arbitrary
  two-element subset and was applied to the whole set; `one_game_iff` was an equivalence used in one direction.
- A lemma whose only job is to feed one caller is merged into it, and a wrapper that renames is removed.
- An argument that reaches for choice or a hand-built injection is checked against Mathlib's counting lemmas.
  The level-count lemma lost its `Classical.choose` to `Finset.card_image_le`.
- A sum identity needed only to convert one bound into another is a sign that the first bound was stated in the
  wrong form. Rystsov's bound stated against `f 1` directly removed one.
- Two branches that end the same way share a local lemma.
- Each declaration that formalizes a lemma of the informal proof says which, in its docstring.

Build after each lemma or small group. With every other proof untouched a wrong edit fails where it was made.

**3. Mechanical passes, last and optional.**

```
python3 tools/compress/leancompress.py passes . SinkReset/Plan.lean --log passes.json
```

`delete` tries removing each tactic block; `tail` tries closing the rest of a block with one of `omega`, `simp`,
`grind`, `simp_all`, `aesop`. The deletions are free. The closers are a trade: a `grind` in place of six explicit
lines is shorter, slower to check and says less to a reader. Review the log and keep a closer only where the
step it replaces is routine.

**4. Check.**

```
lake build
python3 tools/compress/leancompress.py fingerprint . SinkReset.Plan SinkReset.Basic Solution | diff before.txt -
python3 tools/compress/leancompress.py dead . SinkReset.Plan          # expect no output
git diff main -- '*.lean' | grep -E '^\+' | grep -E '\b(variable|include|omit)\b'   # expect no output
conductor audit <clone at the commit>
conductor package check .
```

In the fingerprint diff every line outside the development library must be unchanged, and so must the lines of
the `_dev` theorems. The audit is the check of record; the others are quick ways to fail early.

**5. Documents.** These go stale and are corrected in the same change:

| file | what |
|---|---|
| `CORRESPONDENCE.md` header | the sentence saying since when the Lean sources are unchanged |
| `CORRESPONDENCE.md` §5 | line numbers and names of development theorems cited |
| `CORRESPONDENCE.md` §7 | a subsection after the generated table: who wrote the rewrite, what was removed, and a table of the declarations now in the file. The generated table is left as the run's record |
| `CORRESPONDENCE.md` §8 | rows at the new commit quoting the audit, and `NOT RUN` rows for what did not run |
| `CORRESPONDENCE.md` §9 | the sentence saying the reconstruction still covers the statements |
| `formalization.yaml` | the line count in `status.scope` |
| `docs/CHECKLIST.md` | a note that the ticks are for the registered development |
| `README.md` | that the registered versions hold the earlier development |

`docs/PROOF.md`, `docs/CLAIM.md`, `records.yaml` and the `Challenge.lean` docstring do not change.

**6. Publish.** The comparator runs in CI on the push. A compressed development is a new version of a registered
entry, submitted like any other, and never a silent replacement of the registered one.

## What happened here

| stage | lines of `SinkReset/Plan.lean` | declarations |
|---|---|---|
| as registered (a63d7a7) | 2149 | 132 |
| mechanical passes | 1944 | 132 |
| unused declarations removed | 1234 | 66 |
| restructured | 1048 | 69 |
| explicit binders in place of added `variable` lines | 1053 | 69 |
| docstrings naming the lemmas of `docs/PROOF.md` | 1074 | 69 |

The mechanical passes were run first here, before the unused layer was known, which is the wrong order: most of
what they shortened was then deleted. Their output on the registered file:

```
2149 lines, 99 tactic-block theorems, 1540 proof lines
pass delete: 1530 candidates, 62 edits, -66 lines -> 2083 (lean runs so far: 1579)
pass delete: 1462 candidates, 3 edits, -3 lines -> 2080 (lean runs so far: 3044)
pass delete: 1457 candidates, 0 edits, -0 lines -> 2080 (lean runs so far: 4501)
pass tail: 1091 candidates, 52 edits, -120 lines -> 1960 (lean runs so far: 5879)
pass delete: 1337 candidates, 12 edits, -15 lines -> 1945 (lean runs so far: 7223)
pass delete: 1322 candidates, 1 edits, -1 lines -> 1944 (lean runs so far: 8546)
pass delete: 1321 candidates, 0 edits, -0 lines -> 1944 (lean runs so far: 9867)
```

That is about 80 minutes on 14 cores for a tenth of the file. Removing the unused declarations took one command
and a third of the file.

Cost. The file as registered has no `grind`; the compressed file has 28, of which the `tail` pass put in most.
Elaborating `SinkReset/Plan.lean` alone took about 10 s of CPU before and about 14 s after on the machine used
(`/usr/bin/time -p lake env lean SinkReset/Plan.lean`, with the lakefile's options).

## Things that went wrong

- In a `module` file under `@[expose] public section`, a private theorem whose signature mentions a private `def`
  elaborates that hypothesis to `sorry` without an error at the binder; the failure shows up later as an
  unusable hypothesis. Definitions used in signatures are not private (`IsDist`, `bad`).
- The first restructuring used `variable ... (hd : IsDist A d)` with `include hd`. The conductor judge refuses
  those on added lines (a section variable can change the statement of the theorems below it without appearing
  in any of them). They were replaced by explicit binders.
- A counting argument was rewritten to a tidier set and was wrong (it counted states at distance up to `d q`
  where the bound needs distance below `d q`). The build caught it. A restatement is a new proof obligation,
  however small it looks.
- The first line-reference comments (`-- PROOF 54-69`) were dropped in the rewrite and had to be put back, as
  docstrings naming lemmas, which survive edits to `docs/PROOF.md` better than line numbers do.

## Left alone

- The reduction to the strongly connected case re-indexes a closed set and its complement onto smaller `Fin`
  types, about eighty lines. Proving the upper bound relative to a closed subset would avoid the re-indexing and
  would put a subset hypothesis on every lemma of the strongly connected case. Judged not shorter.
- The case analysis of `two_bad` is the argument of Proposition 9 and Lemma 7, and stays.
- The 28 `grind` calls. For a file meant to be read, those standing where the informal proof gives a reason
  should be opened up again; that has not been done.

## For writing prose from the Lean

The table in `CORRESPONDENCE.md` §7 gives, for each of the 69 declarations in file order, the part of
`docs/PROOF.md` it formalizes. The file's sections follow the proof: the value `f`, words and the game, distances
to the sink (Lemmas 1, 2, 6), transport and the reduction (Lemma 3), the strongly connected case (Lemmas 5, 7, 8,
Proposition 9), the upper bound (Proposition 10), the lower bounds (Lemmas 11 to 14). Lemma 1(a) is built into
the definition of `AliceWins` and has no declaration; Lemma 7 has none of its own and is proved inside `two_bad`.

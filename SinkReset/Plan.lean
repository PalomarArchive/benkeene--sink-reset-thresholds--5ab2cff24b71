/-
Copyright (c) 2026 Ben Keene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Keene
-/
module

public import SinkReset.Basic

/-!
# Sharp reset thresholds for bounded-response synchronization games with a sink: the plan

The proofs of `docs/PROOF.md`, followed by the statements of record restated under `_dev` names;
`Solution.lean` bridges each statement of record to its `_dev` copy.
-/

@[expose] public section

namespace SinkReset

namespace Plan

/-! ### The value `f k n` -/

private theorem f_succ (k n : ℕ) : f k (n + 1) = f k n + (n + k - 1) / k :=
  Finset.sum_range_succ _ _

private theorem f_mono (k : ℕ) {n n' : ℕ} (h : n ≤ n') : f k n ≤ f k n' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

/-- `f k n = n - 1` for `n ≤ k + 1` (the value in PROOF.md §5 for `n ≤ k + 1`). -/
theorem f_small {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k + 1) : f k n = n - 1 := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    rw [f_succ, ih (by omega)]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp only [zero_add]
      rw [Nat.div_eq_of_lt (by omega)]
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
      omega

/-- `f k (k + m + 1) = k + 2m` for `m ≤ k` (the value in PROOF.md §5 for `k + 2 ≤ n ≤ 2k + 1`). -/
private theorem f_cycle {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    f k (k + m + 1) = k + 2 * m := by
  induction m with
  | zero => rw [f_small hk (by omega)]; omega
  | succ m ih =>
    rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega, f_succ, ih (by omega),
      Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)]
    omega

/-- PROOF.md Lemma 4: superadditivity of `f k`. -/
theorem f_split {k c d : ℕ} (hk : 1 ≤ k) :
    f k (c + 1) + f k (d + 1) ≤ f k (c + d + 1) := by
  have h1 : f k (c + d + 1) = f k (d + 1) + ∑ x ∈ Finset.range c, (d + 1 + x + k - 1) / k := by
    rw [show c + d + 1 = (d + 1) + c by omega]
    exact Finset.sum_range_add _ _ _
  have h2 : f k (c + 1) = ∑ x ∈ Finset.range c, (x + 1 + k - 1) / k := by
    unfold f
    rw [Finset.sum_range_succ']
    simp only [zero_add, add_eq_left]
    exact Nat.div_eq_of_lt (by omega)
  rw [h1, h2, add_comm]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun x _ => Nat.div_le_div_right (by omega)) _

private theorem f_lower_aux {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ k + 3) :
    n - 1 + (n - 1 - k) ≤ f k n := by
  rcases Nat.lt_or_ge n (k + 2) with h | h
  · rw [f_small (by omega) (by omega)]; omega
  · obtain ⟨m, rfl, hm⟩ : ∃ m, n = k + m + 1 ∧ m ≤ 2 := ⟨n - k - 1, by omega, by omega⟩
    rw [f_cycle (by omega) (by omega)]; omega

/-! ### Words, actions and the game -/

section Basic
variable {n : ℕ} [NeZero n] (A : Automaton n)

theorem act_append (u v : List (Letter n)) (q : Fin n) :
    act (u ++ v) q = act v (act u q) := by
  simp [act, List.foldl_append]

private theorem act_nil (q : Fin n) : act ([] : List (Letter n)) q = q := rfl

theorem word_append (u v : List (Letter n)) :
    A.IsWord (u ++ v) ↔ A.IsWord u ∧ A.IsWord v := by
  simp only [Automaton.IsWord, List.mem_append, or_imp, forall_and]

private theorem word_cons {a : Letter n} {u : List (Letter n)} :
    A.IsWord (a :: u) ↔ a ∈ A.letters ∧ A.IsWord u := by
  simp [Automaton.IsWord]

private theorem word_nil : A.IsWord [] := by simp [Automaton.IsWord]

private theorem word_single {a : Letter n} (ha : a ∈ A.letters) : A.IsWord [a] :=
  (word_cons A).2 ⟨ha, word_nil A⟩

private theorem word_take {w : List (Letter n)} (hw : A.IsWord w) (i : ℕ) : A.IsWord (w.take i) :=
  fun a ha => hw a (List.mem_of_mem_take ha)

private theorem word_drop {w : List (Letter n)} (hw : A.IsWord w) (i : ℕ) : A.IsWord (w.drop i) :=
  fun a ha => hw a (List.mem_of_mem_drop ha)

theorem act_zero (w : List (Letter n)) (hw : A.IsWord w) : act w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [word_cons] at hw
    exact (congrArg (act w) (A.sink_fixed a hw.1)).trans (ih hw.2)

private theorem eq_zero_of_erase_eq_empty {S : Finset (Fin n)} (h : S.erase 0 = ∅) :
    ∀ q ∈ S, q = 0 := fun q hq => by
  by_contra hq0
  simpa [h] using Finset.mem_erase.2 ⟨hq0, hq⟩

/-- A map fixing the sink does not increase the number of active states. -/
private theorem image_active_le (S : Finset (Fin n)) (g : Fin n → Fin n) (hg : g 0 = 0) :
    ((S.image g).erase 0).card ≤ (S.erase 0).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S.erase 0) (f := g))
  grind

/-- The killing step (PROOF.md §0): a map fixing the sink and killing an active state decreases the
number of active states. -/
private theorem kill_decreases (S : Finset (Fin n)) (q : Fin n) (hq : q ∈ S.erase 0)
    (g : Fin n → Fin n) (hg : g 0 = 0) (hkill : g q = 0) :
    ((S.image g).erase 0).card + 1 ≤ (S.erase 0).card := by
  have hsub : (S.image g).erase 0 ⊆ ((S.erase 0).erase q).image g := by grind
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem hq] at h1
  have h2 : 0 < (S.erase 0).card := Finset.card_pos.2 ⟨q, hq⟩
  omega

private theorem active_univ_card : ((Finset.univ : Finset (Fin n)).erase 0).card = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

private theorem active_card_le (S : Finset (Fin n)) : (S.erase 0).card ≤ n - 1 :=
  active_univ_card (n := n) ▸
    Finset.card_le_card (Finset.erase_subset_erase _ (Finset.subset_univ _))

/-- PROOF.md Lemma 1(b): a winning position has a word resetting it (Bob always plays the empty
word). -/
private theorem wins_word {k : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)}
    (h : A.AliceWins k S) : ∃ w, A.IsWord w ∧ ∀ q ∈ S, act w q = 0 := by
  induction h with
  | reset S hS => exact ⟨[], word_nil A, hS⟩
  | step S a ha _ ih =>
    obtain ⟨w, hw, hw0⟩ := ih [] (word_nil A) hk
    exact ⟨a :: w, (word_cons A).2 ⟨ha, hw⟩, fun q hq => hw0 _ (Finset.mem_image_of_mem _ hq)⟩

/-- In the `1`-game Bob never moves, so a word resetting a position wins from it (used in PROOF.md
Lemma 12). -/
private theorem wins_one (w : List (Letter n)) (hw : A.IsWord w) (S : Finset (Fin n))
    (hS : ∀ q ∈ S, act w q = 0) : A.AliceWins 1 S := by
  induction w generalizing S with
  | nil => exact .reset S hS
  | cons a w ih =>
    rw [word_cons] at hw
    refine .step S a hw.1 fun u _ hlen => ih hw.2 _ ?_
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact fun q hq => by obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq; exact hS p hp

/-- Bob's token argument of PROOF.md Lemmas 5 and 7(b): a set avoiding the sink into which Bob can
always return is a trap, and Alice does not win. -/
theorem trap {k : ℕ} (T : Finset (Fin n)) (hne : T.Nonempty) (hzero : 0 ∉ T)
    (hreply : ∀ t ∈ T, ∀ a ∈ A.letters, ∃ u,
      A.IsWord u ∧ u.length < k ∧ act (a :: u) t ∈ T) :
    ¬ A.IsAk k := by
  obtain ⟨t, ht⟩ := hne
  suffices H : ∀ S, A.AliceWins k S → ∀ t ∈ S, t ∉ T from fun h => H _ h t (Finset.mem_univ t) ht
  intro S h
  induction h with
  | reset S hS => grind
  | step S a ha _ ih => grind

/-- The progress argument of PROOF.md Lemmas 13 and 14: a rank on positions that Alice can always
strictly decrease is a winning strategy. -/
private theorem wins_of_rank {k : ℕ} (rank : Finset (Fin n) → ℕ)
    (hstep : ∀ S : Finset (Fin n), (S.erase 0).Nonempty → ∃ a ∈ A.letters,
      ∀ u, A.IsWord u → u.length < k → rank (S.image (act (a :: u))) < rank S) :
    ∀ S, A.AliceWins k S := by
  intro S
  induction hr : rank S using Nat.strong_induction_on generalizing S with
  | _ r ih =>
    rcases (S.erase 0).eq_empty_or_nonempty with h | h
    · exact .reset S (eq_zero_of_erase_eq_empty h)
    · obtain ⟨a, ha, hlt⟩ := hstep S h
      exact .step S a ha fun u hu hlen => ih _ (hr ▸ hlt u hu hlen) _ rfl

end Basic

/-! ### Distances to the sink -/

/-- `d` is the distance-to-sink function of `A`: `d q` is the least length of a word killing `q`. -/
def IsDist {n : ℕ} [NeZero n] (A : Automaton n) (d : Fin n → ℕ) : Prop :=
  ∀ q, (∃ w, A.IsWord w ∧ act w q = 0 ∧ w.length = d q) ∧
    ∀ w, A.IsWord w → act w q = 0 → d q ≤ w.length

private theorem dist_exists {n : ℕ} [NeZero n] (A : Automaton n)
    (h : ∀ q, ∃ w, A.IsWord w ∧ act w q = 0) : ∃ d, IsDist A d := by
  classical
  have hP : ∀ q, ∃ ℓ, ∃ w, A.IsWord w ∧ act w q = 0 ∧ w.length = ℓ := fun q =>
    let ⟨w, hw, hw0⟩ := h q; ⟨_, w, hw, hw0, rfl⟩
  exact ⟨fun q => Nat.find (hP q), fun q =>
    ⟨Nat.find_spec (hP q), fun w hw hw0 => Nat.find_min' (hP q) ⟨w, hw, hw0, rfl⟩⟩⟩

/-- The bad states: the active states that no letter kills. -/
noncomputable def bad {n : ℕ} [NeZero n] (A : Automaton n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun q => q ≠ 0 ∧ ∀ a ∈ A.letters, a q ≠ 0

private theorem mem_bad {n : ℕ} [NeZero n] (A : Automaton n) {q : Fin n} : q ∈ bad A ↔ q ≠ 0 ∧ ∀ a ∈ A.letters, a q ≠ 0 := by
  simp [bad]

private theorem dist_of_isAk {n : ℕ} [NeZero n] (A : Automaton n) {k : ℕ} (hk : 1 ≤ k) (hA : A.IsAk k) :
    ∃ d, IsDist A d := by
  obtain ⟨w, hw, hw0⟩ := wins_word A hk hA
  exact dist_exists A fun q => ⟨w, hw, hw0 q (Finset.mem_univ q)⟩

private theorem dist_zero {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    : d 0 = 0 := by
  simpa using (hd 0).2 [] (word_nil A) rfl

private theorem dist_eq_zero {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    {q : Fin n} (h : d q = 0) : q = 0 := by
  obtain ⟨w, _, hw0, hlen⟩ := (hd q).1
  rwa [List.eq_nil_of_length_eq_zero (hlen.trans h)] at hw0

private theorem dist_le_succ {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    (q : Fin n) {a : Letter n} (ha : a ∈ A.letters) :
    d q ≤ d (a q) + 1 := by
  obtain ⟨w, hw, hw0, hlen⟩ := (hd (a q)).1
  simpa [hlen] using (hd q).2 (a :: w) ((word_cons A).2 ⟨ha, hw⟩) hw0

private theorem dist_step {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    {q : Fin n} {j : ℕ} (h : d q = j + 1) :
    ∃ a ∈ A.letters, d (a q) = j := by
  obtain ⟨w, hw, hw0, hlen⟩ := (hd q).1
  cases w with
  | nil => simp at hlen; omega
  | cons a w =>
    rw [word_cons] at hw
    have h1 := (hd (a q)).2 w hw.2 hw0
    have h2 := dist_le_succ hd q hw.1
    simp only [List.length_cons] at hlen
    exact ⟨a, hw.1, by omega⟩

/-- Every distance up to `d q` is attained. -/
private theorem dist_surj {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    (q : Fin n) {j : ℕ} (hj : j ≤ d q) : ∃ p, d p = j := by
  induction hj using Nat.decreasingInduction with
  | self => exact ⟨q, rfl⟩
  | of_succ j _ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨a, _, ha⟩ := dist_step hd hp
    exact ⟨a p, ha⟩

/-- A set containing every state at distance in `[lo, d q]` has at least `d q + 1 - lo` elements. -/
private theorem dist_card_le {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    (q : Fin n) (X : Finset (Fin n)) (lo : ℕ)
    (hX : ∀ p, lo ≤ d p → d p ≤ d q → p ∈ X) : d q + 1 - lo ≤ X.card := by
  rw [← Nat.card_Icc]
  refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_image_le (s := X) (f := d))
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  obtain ⟨p, rfl⟩ := dist_surj hd q h2
  exact Finset.mem_image_of_mem _ (hX p h1 h2)

/-- The counting step of PROOF.md Lemma 2: some active state of `S` is killed by a word of length
at most `n - |S \ {0}|`. -/
private theorem short_kill {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    (S : Finset (Fin n)) (hne : (S.erase 0).Nonempty) :
    ∃ q ∈ S.erase 0, ∃ w, A.IsWord w ∧ act w q = 0 ∧ w.length ≤ n - (S.erase 0).card := by
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (S.erase 0) d hne
  obtain ⟨w, hw, hw0, hlen⟩ := (hd q).1
  refine ⟨q, hq, w, hw, hw0, ?_⟩
  have hq0 : d q ≠ 0 := fun h => (Finset.mem_erase.1 hq).1 (dist_eq_zero hd h)
  obtain ⟨q', hq'⟩ := dist_surj hd q (Nat.sub_le (d q) 1)
  have hcount := dist_card_le hd q' (insert 0 (S.erase 0))ᶜ 1 fun p h1 h2 => by
    rw [Finset.mem_compl, Finset.mem_insert, not_or]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [hp, dist_zero hd] at h1; omega
    · have := hmin p hp; omega
  rw [Finset.card_compl, Finset.card_insert_of_notMem (by simp), Fintype.card_fin] at hcount
  have := active_card_le S
  omega

/-- PROOF.md Lemma 2 (Rystsov's bound), in the form `|w| + f 1 (n - |S \ {0}|) ≤ f 1 n` for a word
`w` resetting `S`. -/
private theorem classical_bound {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    (S : Finset (Fin n)) :
    ∃ w, A.IsWord w ∧ (∀ q ∈ S, act w q = 0) ∧
      w.length + f 1 (n - (S.erase 0).card) ≤ f 1 n := by
  induction hm : (S.erase 0).card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    rcases (S.erase 0).eq_empty_or_nonempty with h | h
    · exact ⟨[], word_nil A, eq_zero_of_erase_eq_empty h, by simp [← hm, h]⟩
    · obtain ⟨q, hq, w, hw, hw0, hlen⟩ := short_kill hd S h
      have hdec := kill_decreases S q hq (act w) (act_zero A w hw) hw0
      obtain ⟨w', hw', hw'0, hlen'⟩ := ih _ (by omega) (S.image (act w)) rfl
      refine ⟨w ++ w', (word_append A w w').2 ⟨hw, hw'⟩, fun p hp => ?_, ?_⟩
      · rw [act_append]; exact hw'0 _ (Finset.mem_image_of_mem _ hp)
      · have := active_card_le S
        have h1 : f 1 (n - m + 1) ≤ f 1 (n - ((S.image (act w)).erase 0).card) :=
          f_mono 1 (by omega)
        have h2 : f 1 (n - m + 1) = f 1 (n - m) + (n - m) := by rw [f_succ]; simp
        rw [List.length_append]; omega

/-- The bad states (`Y` of PROOF.md §2) are those at distance at least two. -/
private theorem mem_bad_iff_dist {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    (p : Fin n) : p ∈ bad A ↔ 2 ≤ d p := by
  rw [mem_bad]
  constructor
  · rintro ⟨hp0, hpa⟩
    by_contra hlt
    rcases Nat.eq_zero_or_pos (d p) with h | h
    · exact hp0 (dist_eq_zero hd h)
    · obtain ⟨a, ha, had⟩ := dist_step hd (q := p) (j := 0) (by omega)
      exact hpa a ha (dist_eq_zero hd had)
  · refine fun h2 => ⟨fun hp0 => ?_, fun a ha hap => ?_⟩
    · rw [hp0, dist_zero hd] at h2; omega
    · have := (hd p).2 [a] (word_single A ha) hap
      simp at this; omega

/-- PROOF.md Lemma 6(b): every distance is at most `|Y| + 1`. -/
private theorem dist_le_bad {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    (q : Fin n) : d q ≤ (bad A).card + 1 := by
  have := dist_card_le hd q (bad A) 2 fun p h1 _ => (mem_bad_iff_dist hd p).2 h1
  omega

/-- PROOF.md Lemma 6(a): some bad state is at distance exactly two. -/
private theorem dist_two_of_bad {n : ℕ} [NeZero n] {A : Automaton n} {d : Fin n → ℕ} (hd : IsDist A d)
    (hne : (bad A).Nonempty) : ∃ y ∈ bad A, d y = 2 := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (bad A) d hne
  have h2 := (mem_bad_iff_dist hd y).1 hy
  refine ⟨y, hy, ?_⟩
  by_contra hne2
  obtain ⟨a, _, had⟩ := dist_step hd (q := y) (j := d y - 1) (by omega)
  have := hmin (a y) ((mem_bad_iff_dist hd (a y)).2 (by omega))
  omega


/-! ### Transporting the game along a map of automata

Lifting words is needed because transformed alphabets can identify letters. -/

section Transport
variable {n m : ℕ} [NeZero n] [NeZero m]
variable (A : Automaton n) (B : Automaton m) (τ : Letter n → Letter m)

theorem lift_word (hletters : ∀ b, b ∈ B.letters ↔ ∃ a ∈ A.letters, τ a = b)
    (v : List (Letter m)) (hv : B.IsWord v) : ∃ u, A.IsWord u ∧ u.map τ = v := by
  induction v with
  | nil => exact ⟨[], word_nil A, rfl⟩
  | cons b v ih =>
    rw [word_cons] at hv
    obtain ⟨a, ha, rfl⟩ := (hletters b).1 hv.1
    obtain ⟨u, hu, rfl⟩ := ih hv.2
    exact ⟨a :: u, (word_cons A).2 ⟨ha, hu⟩, rfl⟩

private theorem push_act (φ : Fin n → Fin m)
    (hcomm : ∀ a ∈ A.letters, ∀ q, φ (a q) = τ a (φ q))
    (u : List (Letter n)) (hu : A.IsWord u) (q : Fin n) :
    φ (act u q) = act (u.map τ) (φ q) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [word_cons] at hu
    exact (ih hu.2 (a q)).trans (congrArg (act (u.map τ)) (hcomm a hu.1 q))

private theorem pull_act (φ : Fin m → Fin n)
    (hcomm : ∀ a ∈ A.letters, ∀ q, φ (τ a q) = a (φ q))
    (u : List (Letter n)) (hu : A.IsWord u) (q : Fin m) :
    φ (act (u.map τ) q) = act u (φ q) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [word_cons] at hu
    exact (ih hu.2 (τ a q)).trans (congrArg (act u) (hcomm a hu.1 q))

theorem wins_push
    (hletters : ∀ b, b ∈ B.letters ↔ ∃ a ∈ A.letters, τ a = b) (φ : Fin n → Fin m) (hzero : φ 0 = 0)
    (hcomm : ∀ a ∈ A.letters, ∀ q, φ (a q) = τ a (φ q))
    {k : ℕ} {S : Finset (Fin n)} (h : A.AliceWins k S) :
    B.AliceWins k (S.image φ) := by
  induction h with
  | reset S hS => exact .reset _ fun q hq => by grind
  | step S a ha _ ih =>
    refine .step _ (τ a) ((hletters _).2 ⟨a, ha, rfl⟩) fun v hv hlen => ?_
    obtain ⟨u, hu, rfl⟩ := lift_word A B τ hletters v hv
    have key := ih u hu (by simpa using hlen)
    rw [Finset.image_image] at key ⊢
    convert key using 2
    funext q
    exact (push_act A τ φ hcomm (a :: u) ((word_cons A).2 ⟨ha, hu⟩) q).symm

theorem wins_pull
    (hletters : ∀ b, b ∈ B.letters ↔ ∃ a ∈ A.letters, τ a = b) (φ : Fin m → Fin n)
    (hzero : ∀ q, φ q = 0 → q = 0) (hcomm : ∀ a ∈ A.letters, ∀ q, φ (τ a q) = a (φ q))
    {k : ℕ} {X : Finset (Fin n)} (h : A.AliceWins k X) (S : Finset (Fin m))
    (hS : S.image φ ⊆ X) : B.AliceWins k S := by
  induction h generalizing S with
  | reset X hX => exact .reset S fun q hq => hzero q (hX _ (hS (Finset.mem_image_of_mem _ hq)))
  | step X a ha _ ih =>
    refine .step _ (τ a) ((hletters _).2 ⟨a, ha, rfl⟩) fun v hv hlen => ?_
    obtain ⟨u, hu, rfl⟩ := lift_word A B τ hletters v hv
    refine ih u hu (by simpa using hlen) _ fun x hx => ?_
    simp only [Finset.mem_image] at hx
    obtain ⟨q, ⟨p, hp, rfl⟩, rfl⟩ := hx
    have := pull_act A τ φ hcomm (a :: u) ((word_cons A).2 ⟨ha, hu⟩) p
    simp only [List.map_cons] at this
    rw [this]
    exact Finset.mem_image_of_mem _ (hS (Finset.mem_image_of_mem _ hp))

end Transport

/-! ### Reduction to the strongly connected case -/

/-- PROOF.md Lemma 3, first step: if the active states are not strongly connected, some proper
closed set has at least two states (the states reachable from a suitable `p`, with the sink). -/
private theorem closed_set_of_not_sc {n : ℕ} [NeZero n] (A : Automaton n)
    (h : ¬ ∀ p q : Fin n, p ≠ 0 → q ≠ 0 → ∃ w, A.IsWord w ∧ act w p = q) :
    ∃ R : Finset (Fin n), 0 ∈ R ∧ 2 ≤ R.card ∧ R.card < n ∧
      ∀ a ∈ A.letters, ∀ q ∈ R, a q ∈ R := by
  classical
  push_neg at h
  obtain ⟨p, q, hp, hq, hpq⟩ := h
  refine ⟨Finset.univ.filter fun x => x = 0 ∨ ∃ w, A.IsWord w ∧ act w p = x, by simp, ?_, ?_, ?_⟩
  · exact Finset.one_lt_card.2
      ⟨0, by simp, p, by simpa using Or.inr ⟨[], word_nil A, rfl⟩, hp.symm⟩
  · refine (Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun h => ?_)).trans_eq (by simp)
    have := h ▸ Finset.mem_univ q
    grind
  · intro a ha x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | ⟨w, hw, rfl⟩
    · exact Or.inl (A.sink_fixed a ha)
    · exact Or.inr ⟨w ++ [a], (word_append A w [a]).2 ⟨hw, word_single A ha⟩, act_append w [a] p⟩

private theorem emb_of_finset {n : ℕ} [NeZero n]
    (X : Finset (Fin n)) (h0 : (0 : Fin n) ∈ X)
    (p : ℕ) (hp : X.card = p + 1) :
    ∃ e : Fin (p + 1) → Fin n, Function.Injective e ∧ e 0 = 0 ∧ ∀ x, x ∈ X ↔ ∃ i, e i = x := by
  refine ⟨X.orderEmbOfFin hp, (X.orderEmbOfFin hp).injective, ?_, ?_⟩
  · have h1 := Finset.orderEmbOfFin_zero hp (Nat.succ_pos p)
    have h2 : X.min' (Finset.card_pos.mp (hp.symm ▸ Nat.succ_pos p)) ≤ 0 := Finset.min'_le X 0 h0
    grind
  · intro x
    have := congrArg (x ∈ ·) (Finset.range_orderEmbOfFin X hp)
    exact Iff.of_eq this.symm

/-- PROOF.md Lemma 3: a proper closed set `R` splits `A` into the quotient by `R` and the
subautomaton on `R`; both are `A_k`, and reset words of the two concatenate to a reset word of `A`.
-/
theorem closed_reduction {n : ℕ} [NeZero n] (A : Automaton n)
    {k : ℕ} (hA : A.IsAk k) (R : Finset (Fin n)) (hz : 0 ∈ R)
    (hcard : 2 ≤ R.card) (hproper : R.card < n)
    (hclosed : ∀ a ∈ A.letters, ∀ q ∈ R, a q ∈ R) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ c + d + 1 = n ∧
      ∃ B : Automaton (c + 1), ∃ C : Automaton (d + 1),
        B.IsAk k ∧ C.IsAk k ∧
        ∀ u v, B.IsReset u → C.IsReset v →
          ∃ w, A.IsReset w ∧ w.length = u.length + v.length := by
  set c := n - R.card with hc
  set d := R.card - 1 with hd
  refine ⟨c, d, by omega, by omega, by omega, ?_⟩
  -- the subautomaton on `R`
  obtain ⟨eC, heCi, heC0, heCr⟩ := emb_of_finset R hz d (by omega)
  set iC := Function.invFun eC with hiC
  have hiCl : ∀ i, iC (eC i) = i := Function.leftInverse_invFun heCi
  have hiCr : ∀ x ∈ R, eC (iC x) = x := fun x hx => Function.invFun_eq ((heCr x).1 hx)
  have heCR : ∀ i, eC i ∈ R := fun i => (heCr _).2 ⟨i, rfl⟩
  let τC : Letter n → Letter (d + 1) := fun a i => iC (a (eC i))
  let C : Automaton (d + 1) :=
    { letters := τC '' A.letters
      sink_fixed := by
        rintro _ ⟨a, ha, rfl⟩
        change iC (a (eC 0)) = 0
        rw [heC0, A.sink_fixed a ha, ← heC0, hiCl] }
  have hCl : ∀ b, b ∈ C.letters ↔ ∃ a ∈ A.letters, τC a = b := fun b => Iff.rfl
  have hCc : ∀ a ∈ A.letters, ∀ q, eC (τC a q) = a (eC q) :=
    fun a ha q => hiCr _ (hclosed a ha _ (heCR q))
  -- the quotient on `Rᶜ ∪ {0}`
  have hXc : (insert 0 Rᶜ).card = c + 1 := by
    rw [Finset.card_insert_of_notMem (by simpa using hz), Finset.card_compl, Fintype.card_fin]
  obtain ⟨eB, heBi, heB0, heBr⟩ := emb_of_finset (insert 0 Rᶜ) (Finset.mem_insert_self _ _) c hXc
  set iB := Function.invFun eB with hiB
  have hiBl : ∀ i, iB (eB i) = i := Function.leftInverse_invFun heBi
  have hiBr : ∀ x ∉ R, eB (iB x) = x := fun x hx =>
    Function.invFun_eq ((heBr x).1 (Finset.mem_insert_of_mem (Finset.mem_compl.2 hx)))
  let π : Fin n → Fin (c + 1) := fun q => if q ∈ R then 0 else iB q
  have hπ0 : π 0 = 0 := by simp [π, hz]
  have hπR : ∀ x, π x = 0 → x ∈ R := by grind
  let τB : Letter n → Letter (c + 1) := fun a i => π (a (eB i))
  let B : Automaton (c + 1) :=
    { letters := τB '' A.letters
      sink_fixed := by
        rintro _ ⟨a, ha, rfl⟩
        change π (a (eB 0)) = 0
        rw [heB0, A.sink_fixed a ha, hπ0] }
  have hBl : ∀ b, b ∈ B.letters ↔ ∃ a ∈ A.letters, τB a = b := fun b => Iff.rfl
  have hBc : ∀ a ∈ A.letters, ∀ q, π (a q) = τB a (π q) := by grind
  refine ⟨B, C, ?_, ?_, ?_⟩
  · have := wins_push A B τB hBl π hπ0 hBc hA
    have hsurj : (Finset.univ : Finset (Fin n)).image π = Finset.univ := by
      refine Finset.eq_univ_of_forall fun i => Finset.mem_image.2 ⟨eB i, Finset.mem_univ _, ?_⟩
      by_cases hi : eB i ∈ R
      · rcases Finset.mem_insert.1 ((heBr (eB i)).2 ⟨i, rfl⟩) with h | h
        · grind
        · exact absurd hi (Finset.mem_compl.1 h)
      · simp [π, hi, hiBl]
    rwa [hsurj] at this
  · exact wins_pull A C τC hCl eC (fun q h => heCi (h.trans heC0.symm)) hCc hA Finset.univ
      (Finset.subset_univ _)
  · rintro u v ⟨hu, hu0⟩ ⟨hv, hv0⟩
    obtain ⟨u', hu', rfl⟩ := lift_word A B τB hBl u hu
    obtain ⟨v', hv', rfl⟩ := lift_word A C τC hCl v hv
    refine ⟨u' ++ v', ⟨(word_append A u' v').2 ⟨hu', hv'⟩, fun q => ?_⟩, by simp⟩
    have h1 : π (act u' q) = 0 := by rw [push_act A τB π hBc u' hu' q]; exact hu0 _
    obtain ⟨j, hj⟩ := (heCr _).1 (hπR _ h1)
    rw [act_append, ← hj, ← pull_act A τC eC hCc v' hv' j, hv0, heC0]

/-! ### The strongly connected case -/

/-- PROOF.md Lemma 8 (greedy accounting): kill the states outside `bad A` one letter at a time,
then reset what is left, a set of bad states. -/
private theorem greedy {n : ℕ} [NeZero n] (A : Automaton n)
    (b : ℕ) (hb : n - 1 ≤ b)
    (hT : ∀ T : Finset (Fin n), T.Nonempty → T ⊆ bad A →
      ∃ w, (A.IsWord w ∧ ∀ q ∈ T, act w q = 0) ∧ w.length + (n - 1 - T.card) ≤ b) :
    ∃ w, A.IsReset w ∧ w.length ≤ b := by
  suffices H : ∀ S : Finset (Fin n), ∃ w, A.IsWord w ∧ (∀ q ∈ S, act w q = 0) ∧
      w.length + (n - 1 - (S.erase 0).card) ≤ b by
    obtain ⟨w, hw, hw0, hlen⟩ := H Finset.univ
    exact ⟨w, ⟨hw, fun q => hw0 q (Finset.mem_univ q)⟩, by omega⟩
  intro S
  induction hm : (S.erase 0).card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    by_cases hex : ∃ q ∈ S.erase 0, q ∉ bad A
    · obtain ⟨q, hq, hqY⟩ := hex
      obtain ⟨a, ha, haq⟩ : ∃ a ∈ A.letters, a q = 0 := by
        simpa [mem_bad, (Finset.mem_erase.1 hq).1] using hqY
      have hdec := kill_decreases S q hq a (A.sink_fixed a ha) haq
      obtain ⟨w', hw', hw'0, hlen'⟩ := ih _ (by omega) (S.image a) rfl
      have hle := active_card_le S
      exact ⟨a :: w', (word_cons A).2 ⟨ha, hw'⟩, fun p hp => hw'0 _ (Finset.mem_image_of_mem _ hp),
        by simp only [List.length_cons]; omega⟩
    · simp only [not_exists, not_and, not_not] at hex
      rcases (S.erase 0).eq_empty_or_nonempty with h | h
      · exact ⟨[], word_nil A, eq_zero_of_erase_eq_empty h, by simpa [← hm, h] using hb⟩
      · obtain ⟨w, ⟨hw, hw0⟩, hlen⟩ := hT (S.erase 0) h hex
        refine ⟨w, hw, fun q hq => ?_, hm ▸ hlen⟩
        by_cases hq0 : q = 0
        · rw [hq0]; exact act_zero A w hw
        · exact hw0 q (Finset.mem_erase.2 ⟨hq0, hq⟩)

/-- The shortest-path step of PROOF.md Lemma 5: a shortest word from `x` into `bad A` visits
distinct active states outside `bad A`. -/
private theorem escape {n : ℕ} [NeZero n] (A : Automaton n)
    (x : Fin n) (hreach : ∃ w, A.IsWord w ∧ act w x ∈ bad A) :
    ∃ w, A.IsWord w ∧ act w x ∈ bad A ∧ w.length + (bad A).card ≤ n - 1 := by
  classical
  have hP : ∃ ℓ, ∃ w, A.IsWord w ∧ act w x ∈ bad A ∧ w.length = ℓ :=
    let ⟨w, hw, hwY⟩ := hreach; ⟨_, w, hw, hwY, rfl⟩
  obtain ⟨w, hw, hwY, hlen⟩ := Nat.find_spec hP
  have hmin : ∀ v, A.IsWord v → act v x ∈ bad A → w.length ≤ v.length := fun v hv hvY =>
    hlen ▸ Nat.find_min' hP ⟨v, hv, hvY, rfl⟩
  refine ⟨w, hw, hwY, ?_⟩
  have hsplit : ∀ i, act w x = act (w.drop i) (act (w.take i) x) := fun i => by
    rw [← act_append, List.take_append_drop]
  have hsub : bad A ⊆ Finset.univ.erase 0 := fun q hq =>
    Finset.mem_erase.2 ⟨((mem_bad A).1 hq).1, Finset.mem_univ _⟩
  have hinj : (Finset.range w.length).card ≤ (Finset.univ.erase 0 \ bad A).card := by
    refine Finset.card_le_card_of_injOn (fun i => act (w.take i) x) (fun i hi => ?_) ?_
    · have hne : act (w.take i) x ≠ 0 := fun h0 => ((mem_bad A).1 hwY).1 <| by
        rw [hsplit i, h0, act_zero A _ (word_drop A hw i)]
      have hnb : act (w.take i) x ∉ bad A := fun hmem => by
        have := hmin _ (word_take A hw i) hmem
        grind
      simpa [hne] using hnb
    · -- a repeated state would give a shortcut
      have key : ∀ i j, i < j → j < w.length → act (w.take i) x ≠ act (w.take j) x := by
        intro i j hlt hj hij
        have := hmin (w.take i ++ w.drop j)
          ((word_append A _ _).2 ⟨word_take A hw i, word_drop A hw j⟩)
          (by rw [act_append, hij, ← hsplit j]; exact hwY)
        grind
      intro i hi j hj hij
      grind
  have := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_range] at hinj
  rw [active_univ_card] at this
  omega

/-- PROOF.md Lemma 5: in a strongly connected `A_k` automaton at most `n - 1 - k` states are bad;
otherwise Bob can always return to `bad A`. -/
private theorem few_bad {n : ℕ} [NeZero n] (A : Automaton n)
    {k : ℕ} (hA : A.IsAk k)
    (hsc : ∀ p q : Fin n, p ≠ 0 → q ≠ 0 → ∃ w, A.IsWord w ∧ act w p = q) :
    (bad A).card ≤ n - 1 - k := by
  rcases (bad A).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [h]
  by_contra hlt
  refine trap A (bad A) ⟨y, hy⟩ (fun h0 => ((mem_bad A).1 h0).1 rfl) (fun t ht a ha => ?_) hA
  obtain ⟨w, hw, hwy⟩ := hsc (a t) y (((mem_bad A).1 ht).2 a ha) ((mem_bad A).1 hy).1
  obtain ⟨u, hu, huY, hlen⟩ := escape A (a t) ⟨w, hw, hwy ▸ hy⟩
  exact ⟨u, hu, by omega, huY⟩

/-- The case `|Y| = 2` of PROOF.md Proposition 9, with Lemma 7 (no way back up) proved inline: two
bad states are reset by a word of length at most four. -/
private theorem two_bad {n : ℕ} [NeZero n] (A : Automaton n)
    {k : ℕ} (hk : 2 ≤ k) (hA : A.IsAk k) {d : Fin n → ℕ} (hd : IsDist A d)
    (hcard : (bad A).card = 2) :
    ∃ w, (A.IsWord w ∧ ∀ q ∈ bad A, act w q = 0) ∧ w.length ≤ 4 := by
  have hY := fun q => mem_bad A (q := q)
  obtain ⟨y₁, hy₁, hd₁⟩ := dist_two_of_bad hd (Finset.card_pos.1 (by omega))
  obtain ⟨y₂, hy₂e⟩ := Finset.card_eq_one.1
    (show ((bad A).erase y₁).card = 1 by rw [Finset.card_erase_of_mem hy₁, hcard])
  have hmemT : ∀ q, q ∈ bad A ↔ q = y₁ ∨ q = y₂ := fun q => by
    have := Finset.ext_iff.1 hy₂e q; grind
  have hne : y₂ ≠ y₁ := by have := Finset.ext_iff.1 hy₂e y₂; grind
  have hy₂ : y₂ ∈ bad A := (hmemT y₂).2 (Or.inr rfl)
  -- states outside `bad A` are at distance at most one
  have hsmall : ∀ r, r ∉ bad A → d r ≤ 1 := fun r hr => by
    by_contra h
    exact hr ((mem_bad_iff_dist hd r).2 (by omega))
  have hd₂ : 2 ≤ d y₂ ∧ d y₂ ≤ 3 :=
    ⟨(mem_bad_iff_dist hd y₂).1 hy₂, by have := dist_le_bad hd y₂; omega⟩
  have hdist_le : ∀ r, r ≠ y₂ → d r ≤ 2 := fun r hr => by grind
  obtain ⟨w₁, hw₁, hw₁0, hlw₁⟩ := (hd y₁).1
  rcases Nat.lt_or_ge (d y₂) 3 with h3 | h3
  · -- both bad states at distance two: every state is at distance at most two
    have hall : ∀ r, d r ≤ 2 := fun r => by grind
    obtain ⟨w₂, hw₂, hw₂0, hlw₂⟩ := (hd (act w₁ y₂)).1
    refine ⟨w₁ ++ w₂, ⟨(word_append A _ _).2 ⟨hw₁, hw₂⟩, fun q hq => ?_⟩, ?_⟩
    · rw [act_append]
      rcases (hmemT q).1 hq with rfl | rfl
      · rw [hw₁0]; exact act_zero A w₂ hw₂
      · exact hw₂0
    · rw [List.length_append, hlw₁, hlw₂]
      have := hall (act w₁ y₂); omega
  · -- `d y₂ = 3`: Lemma 7
    have hmap : ∀ a ∈ A.letters, a y₂ = y₁ ∨ a y₂ = y₂ := fun a ha => by
      have := dist_le_succ hd y₂ ha
      exact (hmemT _).1 ((mem_bad_iff_dist hd _).2 (by omega))
    obtain ⟨c, hc, hcd⟩ := dist_step hd (q := y₂) (j := 2) (by omega)
    have hcy : c y₂ = y₁ := by grind
    have hno : ∀ a ∈ A.letters, a y₁ ≠ y₂ := by
      intro b hb hby
      refine trap A {y₂} (Finset.singleton_nonempty _) ?_ ?_ hA
      · rw [Finset.mem_singleton]
        exact fun h => ((hY y₂).1 hy₂).1 h.symm
      · intro t ht x hx
        rw [Finset.mem_singleton] at ht
        subst ht
        rcases hmap x hx with h | h
        · refine ⟨[b], word_single A hb, by simp only [List.length_singleton]; omega, ?_⟩
          change b (x t) ∈ _
          rw [h, hby]; exact Finset.mem_singleton_self _
        · refine ⟨[], word_nil A, by simp only [List.length_nil]; omega, ?_⟩
          change x t ∈ _
          rw [h]; exact Finset.mem_singleton_self _
    by_cases hz1 : c y₁ = y₁
    · refine ⟨c :: w₁, ⟨(word_cons A).2 ⟨hc, hw₁⟩, fun q hq => ?_⟩, ?_⟩
      · rcases (hmemT q).1 hq with rfl | rfl
        · change act w₁ (c q) = 0; rw [hz1]; exact hw₁0
        · change act w₁ (c q) = 0; rw [hcy]; exact hw₁0
      · simp only [List.length_cons]; omega
    · have hzT : c y₁ ∉ bad A := fun h => by grind
      obtain ⟨β, hβ, hβz⟩ : ∃ β ∈ A.letters, β (c y₁) = 0 := by grind
      obtain ⟨w₂, hw₂, hw₂0, hlw₂⟩ := (hd (β y₁)).1
      refine ⟨c :: β :: w₂, ⟨(word_cons A).2 ⟨hc, (word_cons A).2 ⟨hβ, hw₂⟩⟩, fun q hq => ?_⟩, ?_⟩
      · rcases (hmemT q).1 hq with rfl | rfl
        · change act w₂ (β (c q)) = 0; rw [hβz]; exact act_zero A w₂ hw₂
        · change act w₂ (β (c q)) = 0; rw [hcy]; exact hw₂0
      · simp only [List.length_cons]
        have := hdist_le (β y₁) (hno β hβ)
        omega

/-- PROOF.md Proposition 9: the upper bound for a strongly connected `A_k` automaton with `k ≥ 2`
and `n ≤ k + 3`. -/
private theorem sc_upper {n : ℕ} [NeZero n] (A : Automaton n)
    {k : ℕ} (hk : 2 ≤ k) (hA : A.IsAk k)
    (hsc : ∀ p q : Fin n, p ≠ 0 → q ≠ 0 → ∃ w, A.IsWord w ∧ act w p = q)
    (hn : n ≤ k + 3) : ∃ w, A.IsReset w ∧ w.length ≤ f k n := by
  obtain ⟨d, hd⟩ := dist_of_isAk A (by omega) hA
  have hfew := few_bad A hA hsc
  have hf := f_lower_aux hk hn
  refine greedy A (f k n) (by omega) fun T hTne hTY => ?_
  have hTc := Finset.card_le_card hTY
  have hT1 : 1 ≤ T.card := Finset.card_pos.2 hTne
  rcases Nat.lt_or_ge T.card 2 with h | h
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 (show T.card = 1 by omega)
    obtain ⟨w, hw, hw0, hlw⟩ := (hd y).1
    have h1 := dist_le_bad hd y
    exact ⟨w, ⟨hw, by simpa using hw0⟩, by simp only [Finset.card_singleton] at *; omega⟩
  · obtain rfl : T = bad A := Finset.eq_of_subset_of_card_le hTY (by omega)
    obtain ⟨w, hw, hlw⟩ := two_bad A hk hA hd (by omega)
    exact ⟨w, hw, by omega⟩

/-- PROOF.md Proposition 10 for `k ≥ 2`, by strong induction on the number of states. -/
private theorem upper_ge_two {k : ℕ} (hk : 2 ≤ k) : ∀ N n, n ≤ N → ∀ [NeZero n] (A : Automaton n),
    A.IsAk k → n ≤ k + 3 → ∃ w, A.IsReset w ∧ w.length ≤ f k n := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    intro n hn _ A hA hnk
    by_cases hsc : ∀ p q : Fin n, p ≠ 0 → q ≠ 0 → ∃ w, A.IsWord w ∧ act w p = q
    · exact sc_upper A hk hA hsc hnk
    · obtain ⟨R, hz, hcard, hproper, hclosed⟩ := closed_set_of_not_sc A hsc
      obtain ⟨c, d, hc, hd, rfl, B, C, hB, hC, hcomb⟩ :=
        closed_reduction A hA R hz hcard hproper hclosed
      obtain ⟨u, hu, hlu⟩ := ih (c + 1) (by omega) B hB (by omega)
      obtain ⟨v, hv, hlv⟩ := ih (d + 1) (by omega) C hC (by omega)
      obtain ⟨w, hw, hlw⟩ := hcomb u v hu hv
      have := f_split (k := k) (c := c) (d := d) (by omega)
      exact ⟨w, hw, by omega⟩

/-- PROOF.md Proposition 10 (the upper bound); for `k = 1` it is Lemma 2. -/
private theorem upper {n k : ℕ} [NeZero n] (A : Automaton n) (hk : 1 ≤ k)
    (hnk : k = 1 ∨ n ≤ k + 3) (hA : A.IsAk k) :
    ∃ w, A.IsReset w ∧ w.length ≤ f k n := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    obtain ⟨d, hd⟩ := dist_of_isAk A le_rfl hA
    obtain ⟨w, hw, hw0, hlw⟩ := classical_bound hd Finset.univ
    exact ⟨w, ⟨hw, fun q => hw0 q (Finset.mem_univ q)⟩, by omega⟩
  · exact upper_ge_two h n n le_rfl A hA (by omega)

/-! ### Lower bounds -/

/-- PROOF.md Lemma 11: a potential that no letter lowers by more than one bounds the length of
every reset word. -/
private theorem potential_bound {n : ℕ} [NeZero n] (A : Automaton n) (weight : Fin n → ℕ)
    (hzero : weight 0 = 0)
    (hstep : ∀ a ∈ A.letters, ∀ S : Finset (Fin n),
      ∑ q ∈ S, weight q ≤ ∑ q ∈ S.image a, weight q + 1)
    (w : List (Letter n)) (hw : A.IsReset w) :
    ∑ q, weight q ≤ w.length := by
  have key : ∀ (w : List (Letter n)), A.IsWord w → ∀ S : Finset (Fin n),
      ∑ q ∈ S, weight q ≤ ∑ q ∈ S.image (act w), weight q + w.length := by
    intro w
    induction w with
    | nil =>
      intro _ S
      simp [show act ([] : List (Letter n)) = id from rfl]
    | cons a w ih =>
      intro hw S
      rw [word_cons] at hw
      have h1 := hstep a hw.1 S
      have h2 := ih hw.2 (S.image a)
      rw [Finset.image_image, show act w ∘ a = act (a :: w) from rfl] at h2
      simp only [List.length_cons]
      omega
  have := key w hw.1 Finset.univ
  have h0 : ∑ q ∈ Finset.univ.image (act w), weight q = 0 := Finset.sum_eq_zero fun x hx => by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hx
    rw [hw.2 q, hzero]
  omega

/-- One step of a potential argument for an injective letter with a single unit deficit at `p`. -/
private theorem pot_perm {n : ℕ} (weight : Fin n → ℕ) (g : Fin n → Fin n) (hg : Function.Injective g)
    (p : Fin n) (hle : ∀ q, q ≠ p → weight q ≤ weight (g q)) (hp : weight p ≤ weight (g p) + 1)
    (S : Finset (Fin n)) :
    ∑ q ∈ S, weight q ≤ ∑ q ∈ S.image g, weight q + 1 := by
  rw [Finset.sum_image (fun x _ y _ h => hg h)]
  calc ∑ q ∈ S, weight q ≤ ∑ q ∈ S, (weight (g q) + if q = p then 1 else 0) :=
        Finset.sum_le_sum fun q _ => by
          grind
    _ = ∑ q ∈ S, weight (g q) + ∑ q ∈ S, (if q = p then 1 else 0) := Finset.sum_add_distrib
    _ ≤ ∑ q ∈ S, weight (g q) + 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> simp

/-- One step of a potential argument for a letter sending `p` to the sink and fixing the rest. -/
private theorem pot_kill {n : ℕ} (weight : Fin n → ℕ) (g : Fin n → Fin n) (p : Fin n)
    (hfix : ∀ q, q ≠ p → g q = q) (hp : weight p ≤ 1) (S : Finset (Fin n)) :
    ∑ q ∈ S, weight q ≤ ∑ q ∈ S.image g, weight q + 1 := by
  have hsub : S.erase p ⊆ S.image g := fun q hq => by
    obtain ⟨hqp, hq⟩ := Finset.mem_erase.1 hq
    exact Finset.mem_image.2 ⟨q, hq, hfix q hqp⟩
  have h1 := Finset.sum_le_sum_of_subset (f := weight) hsub
  by_cases hpS : p ∈ S
  · rw [← Finset.add_sum_erase S weight hpS]; omega
  · rw [Finset.erase_eq_of_notMem hpS] at h1; omega

/-- Iterates of the cyclic letter of `C_{k,m}`, on values. -/
private theorem cyc_iter {k m : ℕ} (hkm : 0 < k + m) (e : Letter (k + m + 1))
    (he : ∀ q : Fin (k + m + 1), (e q).val = if q.val = 0 then 0 else q.val % (k + m) + 1)
    (q : Fin (k + m + 1)) (hq : q.val ≠ 0) :
    ∀ s, (e^[s] q).val = (q.val - 1 + s) % (k + m) + 1 := by
  intro s
  induction s with
  | zero =>
    rw [Function.iterate_zero_apply, add_zero, Nat.mod_eq_of_lt (by omega)]
    omega
  | succ s ih =>
    rw [Function.iterate_succ_apply', he, ih, if_neg (Nat.succ_ne_zero _), Nat.mod_add_mod,
      show q.val - 1 + s + 1 = q.val - 1 + (s + 1) by omega]

/-- A single token under a word of `C_{k,m}`: it is killed or advanced by the letters `e` it meets. -/
private theorem cyc_token {N : ℕ} [NeZero N] (A : Automaton N) (e : Letter N)
    (hlet : ∀ a ∈ A.letters, a = e ∨ ∀ q, a q = q ∨ a q = 0) :
    ∀ u : List (Letter N), A.IsWord u → ∀ q, act u q ≠ 0 → ∃ r ≤ u.length, act u q = e^[r] q := by
  intro u
  induction u with
  | nil => intro _ q _; exact ⟨0, le_rfl, rfl⟩
  | cons a u ih =>
    intro hu q hne
    rw [word_cons] at hu
    change act u (a q) ≠ 0 at hne
    change ∃ r ≤ u.length + 1, act u (a q) = e^[r] q
    rcases hlet a hu.1 with rfl | h
    · obtain ⟨r, hr, hrq⟩ := ih hu.2 (a q) hne
      exact ⟨r + 1, by omega, by rw [hrq, Function.iterate_succ_apply]⟩
    · rcases h q with h | h
      · grind
      · rw [h, act_zero A u hu.2] at hne
        exact absurd rfl hne

/-- The delay of a token of `O` strictly drops in a round where Alice plays `e`. -/
private theorem cyc_delta_lt {k m v s : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (δ : ℕ → ℕ)
    (hδ : ∀ v, δ v = if v = 1 then 1 else if k + 1 < v then k + m + 2 - v else 0)
    (hv : v = 1 ∨ (k + 2 ≤ v ∧ v ≤ k + m)) (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    δ ((v - 1 + s) % (k + m) + 1) < δ v := by
  rcases Nat.lt_or_ge (v - 1 + s) (k + m) with h | h
  · rw [Nat.mod_eq_of_lt h, hδ, hδ]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), hδ, hδ]
    split_ifs <;> omega

/-- PROOF.md Lemma 13: the path automaton, one letter lowering every positive state by one. -/
private theorem path_exists {n : ℕ} [NeZero n] (k : ℕ) :
    ∃ A : Automaton n, A.IsAk k ∧ ∀ w, A.IsReset w → n - 1 ≤ w.length := by
  let pred : Letter n := fun q => ⟨q.val - 1, by omega⟩
  have hpred : ∀ q, (pred q).val = q.val - 1 := fun q => rfl
  let P : Automaton n :=
    { letters := {pred}
      sink_fixed := by
        rintro a rfl
        exact Fin.ext (by rw [hpred]; simp) }
  have hact : ∀ w, P.IsWord w → ∀ q : Fin n, (act w q).val = q.val - w.length := by
    intro w
    induction w with
    | nil => intro _ q; simp [act_nil]
    | cons a w ih =>
      intro hw q
      rw [word_cons] at hw
      have ha : a = pred := hw.1
      change (act w (a q)).val = _
      rw [ih hw.2, ha, hpred, List.length_cons]
      omega
  refine ⟨P, ?_, ?_⟩
  · refine wins_of_rank P (fun S => ∑ q ∈ S, q.val) (fun S hS => ?_) Finset.univ
    refine ⟨pred, rfl, fun u hu hlen => ?_⟩
    have hu' : P.IsWord (pred :: u) := (word_cons P).2 ⟨rfl, hu⟩
    obtain ⟨q₀, hq₀⟩ := hS
    calc ∑ x ∈ S.image (act (pred :: u)), x.val ≤ ∑ q ∈ S, (act (pred :: u) q).val :=
          Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ < ∑ q ∈ S, q.val := by
          refine Finset.sum_lt_sum (fun q _ => by rw [hact _ hu']; omega) ⟨q₀, (Finset.mem_erase.1 hq₀).2, ?_⟩
          rw [hact _ hu']
          have : q₀.val ≠ 0 := fun h => (Finset.mem_erase.1 hq₀).1 (Fin.ext (by simpa using h))
          simp only [List.length_cons]
          omega
  · rintro w ⟨hw, hw0⟩
    have := hact w hw ⟨n - 1, by have := NeZero.ne n; omega⟩
    rw [hw0] at this
    simp at this
    omega

/-- PROOF.md Lemma 12: the transposition automaton (`k = 1`). -/
private theorem transposition_exists {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∃ A : Automaton n, A.IsAk 1 ∧ ∀ w, A.IsReset w → f 1 n ≤ w.length := by
  let kill1 : Letter n := fun q => if q.val = 1 then 0 else q
  let T : Automaton n :=
    { letters := {a | a = kill1 ∨ ∃ i j : Fin n, 1 ≤ i.val ∧ j.val = i.val + 1 ∧
        a = ⇑(Equiv.swap i j)}
      sink_fixed := by
        rintro a (rfl | ⟨i, j, hi, hj, rfl⟩)
        · simp [kill1]
        · refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
          · intro h; rw [← h] at hi; simp at hi
          · intro h; rw [← h] at hj; simp at hj }
  have hkill1 : kill1 ∈ T.letters := Or.inl rfl
  refine ⟨T, ?_, ?_⟩
  · -- every state can be sent to the sink, hence `T` is synchronizing
    have hreach : ∀ v, ∀ q : Fin n, q.val = v → ∃ w, T.IsWord w ∧ act w q = 0 := by
      intro v
      induction v with
      | zero => intro q hq; exact ⟨[], word_nil T, by rw [act_nil]; exact Fin.ext (by simp [hq])⟩
      | succ v ih =>
        intro q hq
        rcases Nat.eq_zero_or_pos v with rfl | hv
        · exact ⟨[kill1], word_single T hkill1, by
            change kill1 q = 0; simp [kill1, hq]⟩
        · let i : Fin n := ⟨v, by omega⟩
          have hsw : ⇑(Equiv.swap i q) ∈ T.letters := Or.inr ⟨i, q, hv, hq, rfl⟩
          obtain ⟨w, hw, hw0⟩ := ih i rfl
          refine ⟨⇑(Equiv.swap i q) :: w, (word_cons T).2 ⟨hsw, hw⟩, ?_⟩
          change act w (Equiv.swap i q q) = 0
          rw [Equiv.swap_apply_right]; exact hw0
    obtain ⟨d, hd⟩ := dist_exists T fun q => hreach q.val q rfl
    obtain ⟨w, hw, hw0, _⟩ := classical_bound hd Finset.univ
    exact wins_one T w hw _ hw0
  · intro w hw
    have hpot := potential_bound T (fun q => q.val) rfl (fun a ha S => ?_) w hw
    · have hsum : ∑ q : Fin n, q.val = f 1 n := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      omega
    · rcases ha with rfl | ⟨i, j, hi, hj, rfl⟩
      · refine pot_kill _ kill1 ⟨1, by omega⟩ (fun q hq => ?_) le_rfl S
        grind
      · refine pot_perm _ _ (Equiv.injective _) j (fun q hq => ?_) ?_ S
        · by_cases hqi : q = i
          · subst hqi; simp [Equiv.swap_apply_left]; omega
          · simp [Equiv.swap_apply_of_ne_of_ne hqi hq]
        · simp [Equiv.swap_apply_right]; omega

/-- PROOF.md Lemma 14: the cycle automaton `C_{k,m}`, an `A_k` automaton with no reset word shorter
than `k + 2m`. -/
private theorem cycle_exists {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ A : Automaton (k + m + 1), A.IsAk k ∧ ∀ w, A.IsReset w → k + 2 * m ≤ w.length := by
  have hkm : 0 < k + m := by omega
  let e : Letter (k + m + 1) := fun q =>
    if h : q.val = 0 then 0 else ⟨q.val % (k + m) + 1, by have := Nat.mod_lt q.val hkm; omega⟩
  have he : ∀ q : Fin (k + m + 1), (e q).val = if q.val = 0 then 0 else q.val % (k + m) + 1 :=
    fun q => by simp only [e]; split_ifs <;> rfl
  let kl : Fin (k + m + 1) → Letter (k + m + 1) := fun i q => if q = i then 0 else q
  let C : Automaton (k + m + 1) :=
    { letters := {a | a = e ∨ ∃ i : Fin (k + m + 1), 2 ≤ i.val ∧ i.val ≤ k + 1 ∧ a = kl i}
      sink_fixed := by
        rintro a (rfl | ⟨i, _, _, rfl⟩)
        · exact Fin.ext (by rw [he, if_pos (show ((0 : Fin (k + m + 1)) : ℕ) = 0 from rfl)]; rfl)
        · show (if (0 : Fin (k + m + 1)) = i then 0 else 0) = 0
          exact ite_self _ }
  have hval0 : ∀ q : Fin (k + m + 1), q = 0 ↔ q.val = 0 := fun q => Fin.ext_iff
  have hev : ∀ q : Fin (k + m + 1), q.val ≠ 0 →
      (e q).val = if q.val < k + m then q.val + 1 else 1 := by
    intro q hq
    rw [he, if_neg hq]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show q.val = k + m by omega, Nat.mod_self]
  refine ⟨C, ?_, ?_⟩
  · -- `C` is `A_k`: Alice kills a token of `K` if there is one, and plays `e` otherwise
    obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, ∀ v, δ v = if v = 1 then 1 else if k + 1 < v then k + m + 2 - v else 0 :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨delay, hdelay⟩ : ∃ delay : Finset (Fin (k + m + 1)) → ℕ,
        ∀ S, delay S = sInf {r | ∃ q ∈ S.erase 0, δ q.val = r} := ⟨_, fun _ => rfl⟩
    have hδm : ∀ v, δ v ≤ m := fun v => by rw [hδ]; split_ifs <;> omega
    have hdelay_min : ∀ S, ∀ q ∈ S.erase 0, delay S ≤ δ q.val := fun S q hq =>
      hdelay S ▸ Nat.sInf_le ⟨q, hq, rfl⟩
    have hdelay_le : ∀ S, delay S ≤ m := fun S => by
      rcases (S.erase 0).eq_empty_or_nonempty with h | ⟨q, hq⟩
      · simp [hdelay, h]
      · exact (hdelay_min S q hq).trans (hδm _)
    have hdelay_mem : ∀ S : Finset (Fin (k + m + 1)), (S.erase 0).Nonempty →
        ∃ q ∈ S.erase 0, δ q.val = delay S := fun S ⟨q, hq⟩ =>
      hdelay S ▸ Nat.sInf_mem (s := {r | ∃ q ∈ S.erase 0, δ q.val = r}) ⟨_, q, hq, rfl⟩
    -- killing an active token lowers the rank, whatever happens to the delay
    have hkill : ∀ (S : Finset (Fin (k + m + 1))) (g : Letter (k + m + 1)), g 0 = 0 →
        (∃ q ∈ S.erase 0, g q = 0) →
        (m + 1) * ((S.image g).erase 0).card + delay (S.image g) <
          (m + 1) * (S.erase 0).card + delay S := fun S g hg ⟨q, hq, hgq⟩ => by
      have h1 := hdelay_le (S.image g)
      have h2 := Nat.mul_le_mul_left (m + 1) (kill_decreases S q hq g hg hgq)
      rw [mul_add, mul_one] at h2
      omega
    have hlet' : ∀ a ∈ C.letters, a = e ∨ ∀ q, a q = q ∨ a q = 0 := by
      rintro a (rfl | ⟨i, _, _, rfl⟩)
      · exact Or.inl rfl
      · grind
    refine wins_of_rank C (fun S => (m + 1) * (S.erase 0).card + delay S) (fun S hS => ?_)
      Finset.univ
    by_cases hK : ∃ i ∈ S.erase 0, 2 ≤ i.val ∧ i.val ≤ k + 1
    · obtain ⟨i, hi, hi2, hik⟩ := hK
      have hkli : kl i ∈ C.letters := Or.inr ⟨i, hi2, hik, rfl⟩
      refine ⟨kl i, hkli, fun u hu _ => ?_⟩
      refine hkill S _ (act_zero C _ ((word_cons C).2 ⟨hkli, hu⟩)) ⟨i, hi, ?_⟩
      change act u (if i = i then 0 else i) = 0
      rw [if_pos rfl]
      exact act_zero C u hu
    · simp only [not_exists, not_and] at hK
      refine ⟨e, Or.inl rfl, fun u hu hlen => ?_⟩
      have hw : C.IsWord (e :: u) := (word_cons C).2 ⟨Or.inl rfl, hu⟩
      have hle := image_active_le S (act (e :: u)) (act_zero C _ hw)
      obtain ⟨q, hq, hqδ⟩ := hdelay_mem S hS
      have hq0 : q.val ≠ 0 := fun h => (Finset.mem_erase.1 hq).1 ((hval0 q).2 h)
      have hqO : q.val = 1 ∨ (k + 2 ≤ q.val ∧ q.val ≤ k + m) := by
        grind
      by_cases hp0 : act (e :: u) q = 0
      · exact hkill S _ (act_zero C _ hw) ⟨q, hq, hp0⟩
      · obtain ⟨r, hr, hpr⟩ := cyc_token C e hlet' u hu (e q) hp0
        have hp : act (e :: u) q = e^[r + 1] q := by
          change act u (e q) = _
          rw [hpr, Function.iterate_succ_apply]
        have hpval := cyc_iter hkm e he q hq0 (r + 1)
        have hlt := cyc_delta_lt hk hm δ hδ hqO (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ k)
        have hpmem : act (e :: u) q ∈ (S.image (act (e :: u))).erase 0 :=
          Finset.mem_erase.2 ⟨hp0, Finset.mem_image_of_mem _ (Finset.mem_erase.1 hq).2⟩
        have h1 := hdelay_min _ _ hpmem
        rw [hp, hpval] at h1
        have h2 := Nat.mul_le_mul_left (m + 1) hle
        omega
  · -- lower bound by the potential with weight `1` on `K` and `2` on `O`
    intro w hw
    obtain ⟨wt, hwt⟩ : ∃ wt : ℕ → ℕ, ∀ v, wt v = if v = 0 then 0 else if 2 ≤ v ∧ v ≤ k + 1 then 1 else 2 :=
      ⟨_, fun _ => rfl⟩
    have wt0 : wt 0 = 0 := by rw [hwt, if_pos rfl]
    have wt1 : wt 1 = 2 := by rw [hwt]; split_ifs <;> omega
    have wtK : ∀ v, 2 ≤ v → v ≤ k + 1 → wt v = 1 := fun v h1 h2 => by
      rw [hwt]; split_ifs <;> omega
    have hpot := potential_bound C (fun q => wt q.val) wt0 (fun a ha S => ?_) w hw
    · have hsum : ∑ q : Fin (k + m + 1), wt q.val = k + 2 * m := by
        rw [Fin.sum_univ_eq_sum_range wt (k + m + 1)]
        have hK : ∑ i ∈ Finset.range k, wt (i + 1 + 1) = (Finset.range k).card • 1 :=
          Finset.sum_eq_card_nsmul fun i hi =>
            wtK (i + 1 + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)
        have hO : ∑ i ∈ Finset.Ico (k + 2) (k + m + 1), wt i = (Finset.Ico (k + 2) (k + m + 1)).card • 2 :=
          Finset.sum_eq_card_nsmul fun i hi => by
            have := Finset.mem_Ico.1 hi
            rw [hwt]; split_ifs <;> omega
        rw [← Finset.sum_range_add_sum_Ico wt (show k + 2 ≤ k + m + 1 by omega),
          Finset.sum_range_succ', Finset.sum_range_succ', hK, hO, wt0, wt1]
        simp
        omega
      omega
    · rcases ha with rfl | ⟨i, hi2, hik, rfl⟩
      · let one : Fin (k + m + 1) := ⟨1, by omega⟩
        refine pot_perm _ e ?_ one (fun q hq => ?_) ?_ S
        · intro x y hxy
          grind
        · grind
        · grind
      · refine pot_kill _ (kl i) i (fun q hq => if_neg hq) ?_ S
        rw [wtK _ hi2 hik]

/-- PROOF.md §5, Theorem (lower bound), on a larger range than the record: `k = 1` or `n ≤ 2k + 1`.
-/
theorem lower {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hnk : k = 1 ∨ n ≤ 2 * k + 1) :
    ∃ A : Automaton n, A.IsAk k ∧ ∀ w, A.IsReset w → f k n ≤ w.length := by
  rcases Nat.lt_or_ge (k + 1) n with h1 | h1
  · rcases hnk with rfl | hnk
    · exact transposition_exists hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m + 1 := ⟨n - k - 1, by omega⟩
      obtain ⟨A, hA, hlow⟩ := cycle_exists hk (by omega : 1 ≤ m)
      refine ⟨A, hA, fun w hw => ?_⟩
      rw [f_cycle hk (by omega)]
      exact hlow w hw
  · obtain ⟨A, hA, hlow⟩ := path_exists (n := n) k
    refine ⟨A, hA, fun w hw => ?_⟩
    rw [f_small hk h1]
    exact hlow w hw

end Plan

/-! Exact statement signatures from `Challenge.lean`, under `_dev` names. -/

theorem reset_word_le_of_isAk_dev (n k : ℕ) [NeZero n] (hk : 1 ≤ k) (hnk : k = 1 ∨ n ≤ k + 3) (A : Automaton n) (hA : A.IsAk k) : ∃ w, A.IsReset w ∧ w.length ≤ f k n := by
  exact Plan.upper A hk hnk hA

theorem exists_isAk_reset_ge_dev (n k : ℕ) [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k) (hnk : k = 1 ∨ n ≤ k + 3) : ∃ A : Automaton n, A.IsAk k ∧ ∀ w, A.IsReset w → f k n ≤ w.length := by
  refine Plan.lower hn hk ?_
  omega

theorem five_two_reset_word_le_dev (A : Automaton 5) (hA : A.IsAk 2) : ∃ w, A.IsReset w ∧ w.length ≤ 6 := by
  exact reset_word_le_of_isAk_dev 5 2 (by norm_num) (by norm_num) A hA

theorem five_two_exists_isAk_reset_ge_dev : ∃ A : Automaton 5, A.IsAk 2 ∧ ∀ w, A.IsReset w → 6 ≤ w.length := by
  exact exists_isAk_reset_ge_dev 5 2 (by norm_num) (by norm_num) (by norm_num)

end SinkReset

module

public import ECA.FactorCountObserver
public import ECA.KinkObserver
public import ECA.KinkMonotone
public import ECA.ObservedRays
public import ECA.ParityRays
public import ECA.Rule26Fronts
public import ECA.ReproductionBracket
public import ErgodicTheory.DrivenColumns
public import Mathlib.Order.Int.LeastGreatest

/-!
# Columns of the rules agreeing with rule `90` off adjacent cells have few factors
([RuleSpace] §4)

A column of one of the eight rules agreeing with rule `90` off adjacent cells, from a finite state,
has at most `C * n ^ 2` factors of length `n`, so an observer's errors at it are as rare as wanted.
At rules `154`, `210`, `26`, `82` and `218` the count is linear.

Where the orbit holds, from some step and cell on, a suffix of one parity, the column at a cell is,
late enough, a column of rule `90` from that suffix. Rule `26` holds such a suffix, and so does
rule `154`: the least set cell with only cells of its parity above it moves left by at least one at
each step, and it cannot move faster than the light cone, so from some step on it moves by exactly
one. Rules `82` and `210` are rules `26` and `154` in a mirror. At rule `218` either no state of the
orbit has two adjacent set cells, so the orbit is that of rule `90`, or two adjacent set cells stay
set and the set of such cells grows on both sides, so every column is eventually periodic.

## Main results

* `LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix` — a held suffix of one parity
  gives linearly many factors.
* `eventuallyOneParitySuffix_f154` — rule `154` holds a suffix of one parity.
* `iterate_f218_eq_f90_or_eventuallyPeriodic` — the orbit of rule `218` is that of rule `90`, or
  every column is eventually periodic; `iterate_f218_ne_f90_pair` and
  `not_eventuallyPeriodic_observedColumn_f218_single_one` show neither side can be dropped.
* `exists_ncard_factors_observedColumn_offAdjacent_le`,
  `exists_observerErrors_observedColumn_offAdjacent_le` — the five rules `154`, `210`, `26`, `82`
  and `218`.
* `LocalRule.AgreesOffAdjacent.exists_ncard_factors_observedColumn_le`,
  `LocalRule.AgreesOffAdjacent.exists_observerErrors_observedColumn_le` — all eight rules.
-/

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

private theorem po_bit (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-! ## Counting factors -/

/-- A word that is, from `N` on, another word shifted back by `d ≤ N` has at most `N` more
factors of each length than that word. -/
private theorem po_factors_shift (s r : ℕ → ZMod 2) (N d : ℕ) (hd : d ≤ N)
    (h : ∀ j, N ≤ j → s j = r (j - d)) (k : ℕ) :
    {v : Fin k → ZMod 2 | ∃ j, ∀ m : Fin k, v m = s (j + m)}.ncard
      ≤ N + {v : Fin k → ZMod 2 | ∃ j, ∀ m : Fin k, v m = r (j + m)}.ncard := by
  set F : ℕ → Fin k → ZMod 2 := fun j m => s (j + m) with hF
  have hsub : {v : Fin k → ZMod 2 | ∃ j, ∀ m : Fin k, v m = s (j + m)}
      ⊆ F '' Set.Iio N ∪ {v : Fin k → ZMod 2 | ∃ j, ∀ m : Fin k, v m = r (j + m)} := by
    rintro v ⟨j, hj⟩
    rcases lt_or_ge j N with hjN | hjN
    · exact Or.inl ⟨j, hjN, funext fun m => (hj m).symm⟩
    · refine Or.inr ⟨j - d, fun m => ?_⟩
      rw [hj m, h _ (by omega)]
      congr 1
      omega
  have hearly : (F '' Set.Iio N).ncard ≤ N := by
    refine (Set.ncard_image_le (Set.finite_Iio N)).trans_eq ?_
    rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right hearly _))

/-- A word with an eventual period `P` from `N` on has at most `N + P` factors of each length. -/
private theorem po_factors_periodic {α : Type*} (s : ℕ → α) (N P : ℕ) (hP : 0 < P)
    (h : ∀ u, N ≤ u → s (u + P) = s u) (k : ℕ) :
    {v : Fin k → α | ∃ j, ∀ m : Fin k, v m = s (j + m)}.ncard ≤ N + P := by
  set F : ℕ → Fin k → α := fun j m => s (j + m) with hF
  have hmul : ∀ q u, N ≤ u → s (u + q * P) = s u := by
    intro q u hu
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]
  have hsub : {v : Fin k → α | ∃ j, ∀ m : Fin k, v m = s (j + m)} ⊆ F '' Set.Iio (N + P) := by
    rintro v ⟨j, hj⟩
    rcases lt_or_ge j (N + P) with hlt | hge
    · exact ⟨j, hlt, funext fun m => (hj m).symm⟩
    · refine ⟨N + (j - N) % P, ?_, funext fun m => ?_⟩
      · exact Nat.add_lt_add_left (Nat.mod_lt _ hP) N
      · have e : j + m = N + (j - N) % P + m + (j - N) / P * P := by
          have := Nat.mod_add_div' (j - N) P
          omega
        rw [hj m, e, hmul _ _ (by omega)]
  refine (Set.ncard_le_ncard hsub ((Set.finite_Iio _).image _)).trans
    ((Set.ncard_image_le (Set.finite_Iio _)).trans_eq ?_)
  rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-! ## A held suffix of one parity -/

/-- **A held suffix of one parity gives few factors** ([RuleSpace] §4). Where a rule agrees with
rule `90` off adjacent cells, a finite state whose part from the cell `q` on is of one parity after
`n` steps, and whose orbit agrees with that part's own orbit on every cell from `q - m` on at `m`
further steps, has at every cell a column with linearly many factors. -/
theorem LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix (f : LocalRule)
    (h : AgreesOffAdjacent f) (z : FiniteConfiguration) (n : ℕ) (q : ℤ)
    (hone : OneParity (((finRule f h.1)^[n] z).filter (fun i => q ≤ i)))
    (hheld : ∀ (m : ℕ) (i : ℤ), q - m ≤ i →
      ((finRule f h.1)^[n + m] z) i =
        ((finRule f h.1)^[m] (((finRule f h.1)^[n] z).filter (fun i => q ≤ i))) i)
    (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ k, 0 < k →
      {v : Fin k → ZMod 2 | ∃ j, ∀ m : Fin k,
        v m = observedColumn (finRule f h.1) z i (j + m)}.ncard ≤ C * k := by
  set s : FiniteConfiguration := ((finRule f h.1)^[n] z).filter (fun i => q ≤ i) with hs
  obtain ⟨C, hC, hc⟩ := exists_ncard_factors_observedColumn_additive_le f90 hq90
    ⟨1, 0, 1, fun a b c => by simp [f90]⟩ s i
  set m₀ : ℕ := (q - i).toNat with hm₀
  refine ⟨n + m₀ + C, by omega, fun k hk => ?_⟩
  have hshift : ∀ j, n + m₀ ≤ j → observedColumn (finRule f h.1) z i j
      = observedColumn (finRule f90 hq90) s i (j - n) := by
    intro j hj
    have h1 := hheld (j - n) i (by omega)
    rw [Nat.add_sub_cancel' (by omega : n ≤ j),
      FiniteConfiguration.OneParity.iterate_eq_f90 f h s hone] at h1
    exact h1
  refine (po_factors_shift _ _ (n + m₀) n (Nat.le_add_right _ _) hshift k).trans ?_
  refine (Nat.add_le_add_left (hc k hk) _).trans ?_
  rw [Nat.add_mul (n + m₀)]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk) _

/-- The three hypotheses of `LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix`
hold together: at rule `90`, the one-cell state, at time `0` from cell `0`. -/
theorem LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix_nonvacuous :
    ∃ h : AgreesOffAdjacent f90,
      OneParity (((finRule f90 h.1)^[0] (Finsupp.single (0 : ℤ) (1 : ZMod 2))).filter
          (fun i => (0 : ℤ) ≤ i)) ∧
        ∀ (m : ℕ) (i : ℤ), (0 : ℤ) - m ≤ i →
          ((finRule f90 h.1)^[0 + m] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) i =
            ((finRule f90 h.1)^[m] (((finRule f90 h.1)^[0]
              (Finsupp.single (0 : ℤ) (1 : ZMod 2))).filter (fun i => (0 : ℤ) ≤ i))) i :=
  LocalRule.exists_iterate_zero_of_oneParitySuffix_nonvacuous

/-- **A rule that holds a suffix of one parity from every finite state has columns with linearly
many factors** ([RuleSpace] §4), where it agrees with rule `90` off adjacent cells. -/
theorem LocalRule.EventuallyOneParitySuffix.exists_ncard_factors_observedColumn_le
    {f : LocalRule} {hq : f 0 0 0 = 0} (hs : f.EventuallyOneParitySuffix hq)
    (h : AgreesOffAdjacent f) (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n →
      {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
        v m = observedColumn (finRule f hq) x i (j + m)}.ncard ≤ C * n := by
  obtain ⟨n, q, hone, hheld⟩ := hs x
  exact LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix f h x n q hone hheld i

/-- The two hypotheses of
`LocalRule.EventuallyOneParitySuffix.exists_ncard_factors_observedColumn_le` hold together, at
rule `26`. -/
theorem LocalRule.EventuallyOneParitySuffix.exists_ncard_factors_observedColumn_le_nonvacuous :
    LocalRule.EventuallyOneParitySuffix f26 hq26 ∧ AgreesOffAdjacent f26 :=
  ⟨reachesSpaced_f26.eventuallyOneParitySuffix spacedHeld_f26, agreesOffAdjacent_f26⟩

/-! ## Rule `154` -/

/-- The cell `e` is set and every set cell above it is at even distance from it. -/
private def po_Good (s : FiniteConfiguration) (e : ℤ) : Prop :=
  s e = 1 ∧ ∀ p, e < p → s p = 1 → Even (p - e)

/-- A nonzero state has a least good cell. -/
private theorem po_exists_least {s : FiniteConfiguration} (hs : s ≠ 0) :
    ∃ e, po_Good s e ∧ ∀ e', po_Good s e' → e ≤ e' := by
  classical
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  have hmem : ∀ e, po_Good s e → e ∈ s.support := fun e he =>
    Finsupp.mem_support_iff.mpr (by rw [he.1]; exact one_ne_zero)
  have hmax : po_Good s (s.support.max' hne) := by
    refine ⟨one _ (Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)), fun p hp hsp => ?_⟩
    have := Finset.le_max' s.support p (Finsupp.mem_support_iff.mpr (by
      rw [hsp]; exact one_ne_zero))
    omega
  set G := s.support.filter (po_Good s) with hG
  have hGne : G.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨hmem _ hmax, hmax⟩⟩
  refine ⟨G.min' hGne, (Finset.mem_filter.mp (G.min'_mem hGne)).2, fun e' he' => ?_⟩
  exact G.min'_le _ (Finset.mem_filter.mpr ⟨hmem _ he', he'⟩)

/-- Below the least good cell, the two cells next to it are not `1, 0`. -/
private theorem po_least_neighbors {s : FiniteConfiguration} {e : ℤ} (he : po_Good s e)
    (hmin : ∀ e', po_Good s e' → e ≤ e') : s (e - 2) = 0 ∨ s (e - 1) = 1 := by
  rcases po_bit (s (e - 2)) with h2 | h2
  · exact Or.inl h2
  rcases po_bit (s (e - 1)) with h1 | h1
  swap
  · exact Or.inr h1
  exfalso
  have hg : po_Good s (e - 2) := by
    refine ⟨h2, fun p hp hsp => ?_⟩
    rcases lt_trichotomy p e with h | h | h
    · have : p = e - 1 := by omega
      rw [this, h1] at hsp
      exact absurd hsp (by decide)
    · exact ⟨1, by omega⟩
    · obtain ⟨j, hj⟩ := he.2 p h hsp
      exact ⟨j + 1, by omega⟩
  have := hmin _ hg
  omega

/-- A good cell of rule `154` with that property moves one cell to the left. -/
private theorem po_good_step {s : FiniteConfiguration} {e : ℤ} (he : po_Good s e)
    (hn : s (e - 2) = 0 ∨ s (e - 1) = 1) : po_Good (finRule f154 hq154 s) (e - 1) := by
  have h1 : ∀ a b : ZMod 2, (a = 0 ∨ b = 1) → f154 a b 1 = 1 := by unfold f154; decide
  have h2 : ∀ a c : ZMod 2, f154 a 1 c = c := by unfold f154; decide
  have h3 : ∀ b : ZMod 2, f154 0 b 0 = 0 := by unfold f154; decide
  have hodd : ∀ p, e < p → ¬ Even (p - e) → s p = 0 := fun p hp hev =>
    (po_bit (s p)).resolve_right fun h => hev (he.2 p hp h)
  refine ⟨?_, fun p hp hsp => ?_⟩
  · rw [finRule_apply, show e - 1 - 1 = e - 2 by ring, sub_add_cancel, he.1]
    exact h1 _ _ hn
  · by_contra hev
    rw [Int.even_iff] at hev
    have hp1 : s (p + 1) = 0 :=
      hodd _ (by omega) (by rw [Int.even_iff]; omega)
    rcases eq_or_lt_of_le (show e ≤ p by omega) with h | h
    · subst h
      rw [finRule_apply, he.1, h2, hp1] at hsp
      exact absurd hsp (by decide)
    · have hm1 : s (p - 1) = 0 :=
        hodd _ (by omega) (by rw [Int.even_iff]; omega)
      rw [finRule_apply, hm1, hp1, h3] at hsp
      exact absurd hsp (by decide)

/-- **Rule `154` holds a suffix of one parity from every finite state** ([RuleSpace] §4): the
least set cell with only cells of its parity above it moves left by exactly one at each step from
some step on, and the part of the state from that cell on runs on its own. -/
theorem eventuallyOneParitySuffix_f154 : LocalRule.EventuallyOneParitySuffix f154 hq154 := by
  have h1 : ∀ a c : ZMod 2, f154 a 1 c = c := by unfold f154; decide
  have h001 : f154 0 0 1 = 1 := by unfold f154; decide
  intro z
  set U := finRule f154 hq154 with hU
  by_cases hz : z = 0
  · subst hz
    have hU0 : U 0 = 0 := by
      ext i
      rw [hU, finRule_apply]
      exact hq154
    have h0 : ∀ t, U^[t] (0 : FiniteConfiguration) = 0 := fun t => Function.iterate_fixed hU0 t
    refine ⟨0, 0, ?_, fun m i _ => ?_⟩
    · rw [h0, Finsupp.filter_zero]
      intro a b ha _
      exact absurd rfl ha
    · rw [h0, h0, Finsupp.filter_zero, h0]
  -- every state of the orbit has a least good cell
  have hgood : ∀ t, ∃ e, po_Good (U^[t] z) e ∧ ∀ e', po_Good (U^[t] z) e' → e ≤ e' := by
    intro t
    induction t with
    | zero => exact po_exists_least hz
    | succ t ih =>
      obtain ⟨e, he, hmin⟩ := ih
      have hstep := po_good_step he (po_least_neighbors he hmin)
      rw [← hU, ← Function.iterate_succ_apply' U] at hstep
      refine po_exists_least fun h0 => ?_
      have := hstep.1
      rw [h0] at this
      exact zero_ne_one this
  choose E hE hmin using hgood
  have hE1 : ∀ t, E (t + 1) ≤ E t - 1 := by
    intro t
    refine hmin (t + 1) _ ?_
    rw [Function.iterate_succ_apply', hU]
    exact po_good_step (hE t) (po_least_neighbors (hE t) (hmin t))
  -- the light cone
  have hcone : ∀ (w : FiniteConfiguration) (ℓ : ℤ), (∀ i, i < ℓ → w i = 0) →
      ∀ (t : ℕ) (i : ℤ), i < ℓ - t → (U^[t] w) i = 0 := by
    intro w ℓ hw t
    induction t with
    | zero => exact fun i hi => hw i (by omega)
    | succ t ih =>
      intro i hi
      rw [Function.iterate_succ_apply', hU, finRule_apply, ← hU, ih _ (by omega),
        ih _ (by omega), ih _ (by omega)]
      exact hq154
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℤ, ∀ i, i < ℓ → z i = 0 := by
    have hne : z.support.Nonempty := Finsupp.support_nonempty_iff.mpr hz
    refine ⟨z.support.min' hne, fun i hi => ?_⟩
    by_contra h
    have := z.support.min'_le i (Finsupp.mem_support_iff.mpr h)
    omega
  have hlow : ∀ t : ℕ, ℓ - t ≤ E t := by
    intro t
    by_contra h
    have h0 := hcone z ℓ hℓ t (E t) (by omega)
    rw [(hE t).1] at h0
    exact absurd h0 (by decide)
  -- the excess over the light cone settles
  set κ : ℕ → ℕ := fun t => (E t + t - ℓ).toNat with hκ
  have hanti : Antitone κ := antitone_nat_of_succ_le fun t => by
    have := hE1 t
    simp only [hκ]
    omega
  obtain ⟨n, hn⟩ : ∃ n, κ n = sInf (Set.range κ) := Nat.sInf_mem (Set.range_nonempty κ)
  have hmove : ∀ m : ℕ, E (n + m) = E n - m := by
    intro m
    have h2 : κ (n + m) ≤ κ n := hanti (Nat.le_add_right _ _)
    have h3 : κ n ≤ κ (n + m) := hn ▸ Nat.sInf_le ⟨_, rfl⟩
    have h4 := le_antisymm h2 h3
    have h5 := hlow n
    have h6 := hlow (n + m)
    simp only [hκ] at h4
    omega
  set q := E n with hq
  set s : FiniteConfiguration := (U^[n] z).filter (fun i => q ≤ i) with hs
  have hspos : ∀ i, q ≤ i → s i = (U^[n] z) i := fun i hi => by
    rw [hs, Finsupp.filter_apply_pos (fun i => q ≤ i) _ hi]
  have hsneg : ∀ i, i < q → s i = 0 := fun i hi => by
    rw [hs, Finsupp.filter_apply_neg (fun i => q ≤ i) _ (by omega)]
  have hsone : ∀ i, s i ≠ 0 → q ≤ i ∧ Even (i - q) := by
    intro i hi
    have hqi : q ≤ i := by
      by_contra h
      exact hi (hsneg i (by omega))
    refine ⟨hqi, ?_⟩
    rcases eq_or_lt_of_le hqi with h | h
    · exact ⟨0, by omega⟩
    · rw [hspos i hqi] at hi
      exact (hE n).2 i h ((po_bit _).resolve_left hi)
  refine ⟨n, q, fun a b ha hb => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (hsone a ha).2
    obtain ⟨d, hd⟩ := (hsone b hb).2
    exact ⟨c - d, by omega⟩
  intro m
  induction m with
  | zero =>
    intro i hi
    exact (hspos i (by omega)).symm
  | succ m ih =>
    intro i hi
    have hx1 : (U^[n + m] z) (q - m) = 1 := by
      have := (hE (n + m)).1
      rwa [hmove] at this
    rcases lt_trichotomy i (q - m) with h | h | h
    · have hi' : i = E (n + (m + 1)) := by rw [hmove]; omega
      have hl : (U^[n + (m + 1)] z) i = 1 := by rw [hi']; exact (hE _).1
      have hclear : ∀ j, j < q - m → (U^[m] s) j = 0 := hcone s q hsneg m
      rw [hl, Function.iterate_succ_apply' U, hU, finRule_apply, ← hU,
        hclear _ (by omega), hclear _ h, show i + 1 = q - (m : ℤ) by omega,
        ← ih _ le_rfl, hx1, h001]
    · rw [← Nat.add_assoc, Function.iterate_succ_apply' U, Function.iterate_succ_apply' U, hU,
        finRule_apply, finRule_apply, ← hU, ← ih i (by omega), ← ih (i + 1) (by omega),
        h, hx1, h1, h1]
    · rw [← Nat.add_assoc, Function.iterate_succ_apply' U, Function.iterate_succ_apply' U, hU,
        finRule_apply, finRule_apply, ← hU, ← ih i (by omega), ← ih (i + 1) (by omega),
        ← ih (i - 1) (by omega)]

/-! ## Rule `218` -/

private theorem po_agreesOffAdjacent_f218 : AgreesOffAdjacent f218 := by
  unfold AgreesOffAdjacent f218; decide

/-- The cell `c` is set at step `t` beside a set cell. -/
private def po_Pair (y : ℕ → ℤ → ZMod 2) (t : ℕ) (c : ℤ) : Prop :=
  y t c = 1 ∧ (y t (c - 1) = 1 ∨ y t (c + 1) = 1)

/-- A cell of an adjacent pair stays one at rule `218`. -/
private theorem po_pair_persist (y : ℕ → ℤ → ZMod 2)
    (hstep : ∀ t i, y (t + 1) i = f218 (y t (i - 1)) (y t i) (y t (i + 1)))
    (t : ℕ) (c : ℤ) (h : po_Pair y t c) (u : ℕ) : po_Pair y (t + u) c := by
  have hr : ∀ a : ZMod 2, f218 a 1 1 = 1 := by unfold f218; decide
  have hl : ∀ a : ZMod 2, f218 1 1 a = 1 := by unfold f218; decide
  induction u with
  | zero => exact h
  | succ u ih =>
    obtain ⟨hc, hn⟩ := ih
    rw [← Nat.add_assoc]
    rcases hn with hn | hn
    · have e1 : y (t + u + 1) c = 1 := by rw [hstep, hn, hc, hl]
      have e2 : y (t + u + 1) (c - 1) = 1 := by rw [hstep, sub_add_cancel, hn, hc, hr]
      exact ⟨e1, Or.inl e2⟩
    · have e1 : y (t + u + 1) c = 1 := by rw [hstep, hc, hn, hr]
      have e2 : y (t + u + 1) (c + 1) = 1 := by rw [hstep, add_sub_cancel_right, hc, hn, hl]
      exact ⟨e1, Or.inr e2⟩

/-- Among the cells of adjacent pairs of a row clear far to the left there is a least one below
any given one. -/
private theorem po_least_pair (y : ℕ → ℤ → ZMod 2) (t : ℕ) (B : ℤ) (hB : ∀ i, y t i = 1 → B ≤ i)
    (c : ℤ) (hc : po_Pair y t c) :
    ∃ L, L ≤ c ∧ po_Pair y t L ∧ ∀ j, po_Pair y t j → L ≤ j := by
  obtain ⟨L, hL, hmin⟩ := Int.exists_least_of_bdd (P := po_Pair y t)
    ⟨B, fun j hj => hB j hj.1⟩ ⟨c, hc⟩
  exact ⟨L, hmin c hc, hL, hmin⟩

/-- The set of cells of adjacent pairs grows by a cell on the left every two steps. -/
private theorem po_pair_grow (y : ℕ → ℤ → ZMod 2)
    (hstep : ∀ t i, y (t + 1) i = f218 (y t (i - 1)) (y t i) (y t (i + 1)))
    (hbdd : ∀ t, ∃ B : ℤ, ∀ i, y t i = 1 → B ≤ i)
    (t : ℕ) (c : ℤ) (hc : po_Pair y t c) : ∃ c', c' ≤ c - 1 ∧ po_Pair y (t + 2) c' := by
  have h001 : f218 0 0 1 = 1 := by unfold f218; decide
  have h010 : f218 0 1 0 = 0 := by unfold f218; decide
  have h101 : f218 1 0 1 = 0 := by unfold f218; decide
  -- the case where the two cells left of the least pair are clear
  have case0 : ∀ (s : ℕ) (L : ℤ), po_Pair y s L → y s (L - 1) = 0 → y s (L - 2) = 0 →
      po_Pair y (s + 1) (L - 1) := by
    intro s L hL h1 h2
    have e1 : y (s + 1) (L - 1) = 1 := by
      rw [hstep, sub_add_cancel, show L - 1 - 1 = L - 2 by ring, h1, h2, hL.1, h001]
    refine ⟨e1, Or.inr ?_⟩
    rw [sub_add_cancel]
    exact (po_pair_persist y hstep s L hL 1).1
  obtain ⟨B, hB⟩ := hbdd t
  obtain ⟨L, hLc, hL, hmin⟩ := po_least_pair y t B hB c hc
  have h1 : y t (L - 1) = 0 := by
    refine (po_bit _).resolve_right fun h => ?_
    have := hmin (L - 1) ⟨h, Or.inr (by rw [sub_add_cancel]; exact hL.1)⟩
    omega
  rcases po_bit (y t (L - 2)) with h2 | h2
  · exact ⟨L - 1, by omega, po_pair_persist y hstep _ _ (case0 t L hL h1 h2) 1⟩
  have h3 : y t (L - 3) = 0 := by
    refine (po_bit _).resolve_right fun h => ?_
    have := hmin (L - 2) ⟨h2, Or.inl (by rw [show L - 2 - 1 = L - 3 by ring]; exact h)⟩
    omega
  have hL1 : po_Pair y (t + 1) L := po_pair_persist y hstep t L hL 1
  have e2 : y (t + 1) (L - 2) = 0 := by
    rw [hstep, show L - 2 - 1 = L - 3 by ring, show L - 2 + 1 = L - 1 by ring, h3, h2, h1, h010]
  have e1 : y (t + 1) (L - 1) = 0 := by
    rw [hstep, sub_add_cancel, show L - 1 - 1 = L - 2 by ring, h2, h1, hL.1, h101]
  exact ⟨L - 1, by omega, case0 (t + 1) L hL1 e1 e2⟩

/-- Iterating the growth: `k` cells further after `2 * k` steps. -/
private theorem po_pair_reach (y : ℕ → ℤ → ZMod 2)
    (hstep : ∀ t i, y (t + 1) i = f218 (y t (i - 1)) (y t i) (y t (i + 1)))
    (hbdd : ∀ t, ∃ B : ℤ, ∀ i, y t i = 1 → B ≤ i)
    (t : ℕ) (c : ℤ) (hc : po_Pair y t c) (k : ℕ) :
    ∃ c', c' ≤ c - k ∧ po_Pair y (t + 2 * k) c' := by
  induction k with
  | zero => exact ⟨c, by simp, hc⟩
  | succ k ih =>
    obtain ⟨c', hc', h'⟩ := ih
    obtain ⟨c'', hc'', h''⟩ := po_pair_grow y hstep hbdd _ c' h'
    exact ⟨c'', by push_cast; omega, h''⟩

/-- **The orbit of rule `218` from a finite state is that of rule `90`, or every column is
eventually periodic** ([RuleSpace] §4). -/
theorem iterate_f218_eq_f90_or_eventuallyPeriodic (x : FiniteConfiguration) :
    (∀ t, (finRule f218 hq218)^[t] x = (finRule f90 hq90)^[t] x) ∨
      ∀ i, DrivenColumns.EventuallyPeriodic (observedColumn (finRule f218 hq218) x i) := by
  set U := finRule f218 hq218 with hU
  set y : ℕ → ℤ → ZMod 2 := fun t i => (U^[t] x) i with hy
  have hstep : ∀ t i, y (t + 1) i = f218 (y t (i - 1)) (y t i) (y t (i + 1)) := by
    intro t i
    simp only [hy]
    rw [Function.iterate_succ_apply', hU, finRule_apply]
  by_cases hadj : ∃ t c, y t c = 1 ∧ y t (c + 1) = 1
  swap
  · left
    have h90 : ∀ a b c : ZMod 2, ¬ (a = 1 ∧ b = 1) → ¬ (b = 1 ∧ c = 1) →
        f218 a b c = f90 a b c := by unfold f218 f90; decide
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      ext i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hU, finRule_apply,
        finRule_apply, ← hU]
      refine h90 _ _ _ (fun h => hadj ⟨t, i - 1, h.1, ?_⟩) (fun h => hadj ⟨t, i, h.1, h.2⟩)
      rw [sub_add_cancel]
      exact h.2
  right
  obtain ⟨t₀, c₀, h0, h1⟩ := hadj
  have hP : po_Pair y t₀ c₀ := ⟨h0, Or.inr h1⟩
  intro i
  -- the mirrored orbit
  set y' : ℕ → ℤ → ZMod 2 := fun t j => y t (-j) with hy'
  have hsymm : ∀ a b c : ZMod 2, f218 a b c = f218 c b a := by unfold f218; decide
  have hstep' : ∀ t j, y' (t + 1) j = f218 (y' t (j - 1)) (y' t j) (y' t (j + 1)) := by
    intro t j
    simp only [hy']
    rw [hstep, hsymm, show -j - 1 = -(j + 1) by ring, show -j + 1 = -(j - 1) by ring]
  have hsupp : ∀ t j, y t j = 1 → j ∈ (U^[t] x).support := fun t j h =>
    Finsupp.mem_support_iff.mpr (by
      change y t j ≠ 0
      rw [h]
      exact one_ne_zero)
  have hbdd : ∀ t, ∃ B : ℤ, ∀ j, y t j = 1 → B ≤ j := fun t => by
    obtain ⟨B, hB⟩ := (U^[t] x).support.bddBelow
    exact ⟨B, fun j hj => hB (hsupp t j hj)⟩
  have hbdd' : ∀ t, ∃ B : ℤ, ∀ j, y' t j = 1 → B ≤ j := fun t => by
    obtain ⟨B, hB⟩ := (U^[t] x).support.bddAbove
    refine ⟨-B, fun j hj => ?_⟩
    have := hB (hsupp t (-j) hj)
    omega
  have hP' : po_Pair y' t₀ (-c₀) := by
    refine ⟨?_, Or.inl ?_⟩
    · simp only [hy', neg_neg]
      exact h0
    · simp only [hy', show -(-c₀ - 1) = c₀ + 1 by ring]
      exact h1
  obtain ⟨a, ha, hPa⟩ := po_pair_reach y hstep hbdd t₀ c₀ hP (c₀ - i).toNat
  obtain ⟨b, hb, hPb⟩ := po_pair_reach y' hstep' hbdd' t₀ (-c₀) hP' (i - c₀).toNat
  set c := -b with hc
  have hai : a ≤ i := by omega
  have hic : i ≤ c := by omega
  set t₂ := t₀ + 2 * (c₀ - i).toNat + 2 * (i - c₀).toNat with ht₂
  have hseta : ∀ u, y (t₂ + u) a = 1 := by
    intro u
    have := (po_pair_persist y hstep _ _ hPa (2 * (i - c₀).toNat + u)).1
    rwa [show t₀ + 2 * (c₀ - i).toNat + (2 * (i - c₀).toNat + u) = t₂ + u by omega] at this
  have hsetc : ∀ u, y (t₂ + u) c = 1 := by
    intro u
    have := (po_pair_persist y' hstep' _ _ hPb (2 * (c₀ - i).toNat + u)).1
    rwa [show t₀ + 2 * (i - c₀).toNat + (2 * (c₀ - i).toNat + u) = t₂ + u by omega] at this
  -- the segment between the two cells runs on its own
  set seg : ℕ → Finset.Icc a c → ZMod 2 := fun u j => y (t₂ + u) j with hseg
  have hnext : ∀ u v, seg u = seg v → seg (u + 1) = seg (v + 1) := by
    intro u v h
    have hv : ∀ j, a ≤ j → j ≤ c → y (t₂ + u) j = y (t₂ + v) j := fun j h1 h2 =>
      congrFun h ⟨j, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
    funext ⟨j, hj⟩
    rw [Finset.mem_Icc] at hj
    simp only [hseg]
    rcases eq_or_lt_of_le hj.1 with h1 | h1
    · rw [← h1]
      exact (hseta (u + 1)).trans (hseta (v + 1)).symm
    rcases eq_or_lt_of_le hj.2 with h2 | h2
    · rw [h2]
      exact (hsetc (u + 1)).trans (hsetc (v + 1)).symm
    rw [← Nat.add_assoc, ← Nat.add_assoc, hstep, hstep, hv (j - 1) (by omega) (by omega),
      hv j hj.1 hj.2, hv (j + 1) (by omega) (by omega)]
  obtain ⟨k, l, hkl, he⟩ : ∃ k l, k < l ∧ seg k = seg l := by
    obtain ⟨k, l, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite seg
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k, l, h, he⟩
    · exact ⟨l, k, h, he.symm⟩
  have hall : ∀ u, seg (k + u) = seg (l + u) := by
    intro u
    induction u with
    | zero => exact he
    | succ u ih => exact hnext _ _ ih
  refine ⟨l - k, t₂ + k, by omega, fun u hu => ?_⟩
  have := congrFun (hall (u - (t₂ + k))) ⟨i, Finset.mem_Icc.mpr ⟨hai, hic⟩⟩
  simp only [hseg] at this
  rw [show t₂ + (k + (u - (t₂ + k))) = u by omega,
    show t₂ + (l + (u - (t₂ + k))) = u + (l - k) by omega] at this
  exact this.symm

/-- **From two adjacent cells rule `218` leaves the orbit of rule `90`** ([RuleSpace] §4), at the
second step and the cell `0`. -/
theorem iterate_f218_ne_f90_pair :
    ((finRule f218 hq218)^[2] (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single 1 1)) 0 ≠
      ((finRule f90 hq90)^[2] (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single 1 1)) 0 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, finRule_apply,
    add_apply, Finsupp.single_apply]
  norm_num
  unfold f218 f90
  decide

/-- **From one cell the column beside it at rule `218` is not eventually periodic**
([RuleSpace] §4): the state is of one parity, so the orbit is that of rule `90`. -/
theorem not_eventuallyPeriodic_observedColumn_f218_single_one :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f218 hq218) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 1) := by
  have e : observedColumn (finRule f218 hq218) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 1
      = observedColumn (finRule f90 hq90) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 1 := by
    funext t
    exact DFunLike.congr_fun (FiniteConfiguration.OneParity.iterate_eq_f90 f218
      po_agreesOffAdjacent_f218 _ FiniteConfiguration.oneParity_single t) 1
  rw [e]
  exact not_eventuallyPeriodic_observedColumn_f90_single_one

/-! ## The five rules -/

private theorem po_reflect_apply (s : FiniteConfiguration) (x : ℤ) : reflect s x = s (-x) := by
  have h := Finsupp.mapDomain_apply_of_injective
    (neg_injective : Function.Injective (Neg.neg : ℤ → ℤ)) s (-x)
  rw [neg_neg] at h
  exact h

/-- A column of the mirror of a rule is the rule's column from the reflected state. -/
private theorem po_observedColumn_mirror (g : LocalRule) (hg : g 0 0 0 = 0)
    (x : FiniteConfiguration) (i : ℤ) :
    observedColumn (finRule (mirrorRule g) hg) x i
      = observedColumn (finRule g hg) (reflect x) (-i) := by
  have hit : ∀ (s : FiniteConfiguration) (k : ℕ),
      (finRule (mirrorRule g) hg)^[k] (reflect s) = reflect ((finRule g hg)^[k] s) := by
    intro s k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        finRule_mirrorRule_reflect]
  funext t
  change ((finRule (mirrorRule g) hg)^[t] x) i = ((finRule g hg)^[t] (reflect x)) (-i)
  conv_lhs => rw [← FiniteConfiguration.reflect_reflect x]
  rw [hit, po_reflect_apply]

/-- **A column of rule `154`, `210`, `26`, `82` or `218` has at most linearly many factors**
([RuleSpace] §4), from any finite state and at any cell. -/
theorem exists_ncard_factors_observedColumn_offAdjacent_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f154 ∨ f = f210 ∨ f = f26 ∨ f = f82 ∨ f = f218) (x : FiniteConfiguration)
    (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n →
      {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
        v m = observedColumn (LocalRule.finRule f hq) x i (j + m)}.ncard ≤ C * n := by
  have h154 := fun x i => eventuallyOneParitySuffix_f154.exists_ncard_factors_observedColumn_le
    agreesOffAdjacent_f154 x i
  have h26 := fun x i => (reachesSpaced_f26.eventuallyOneParitySuffix
    spacedHeld_f26).exists_ncard_factors_observedColumn_le agreesOffAdjacent_f26 x i
  have mirror : ∀ (g : LocalRule) (hg : g 0 0 0 = 0),
      (∀ (x : FiniteConfiguration) (i : ℤ), ∃ C, 0 < C ∧ ∀ n, 0 < n →
        {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
          v m = observedColumn (finRule g hg) x i (j + m)}.ncard ≤ C * n) →
      ∀ (f : LocalRule) (hq : f 0 0 0 = 0), f = mirrorRule g → ∃ C, 0 < C ∧ ∀ n, 0 < n →
        {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
          v m = observedColumn (finRule f hq) x i (j + m)}.ncard ≤ C * n := by
    intro g hg h f hq e
    subst e
    rw [po_observedColumn_mirror g hg]
    exact h _ _
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact h154 x i
  · exact mirror f154 hq154 h154 f210 hq (by
      funext a b c
      revert a b c
      unfold f210 f154 mirrorRule
      decide)
  · exact h26 x i
  · exact mirror f26 hq26 h26 f82 hq f82_eq_mirror_f26
  · rcases iterate_f218_eq_f90_or_eventuallyPeriodic x with h | h
    · have e : observedColumn (finRule f218 hq) x i = observedColumn (finRule f90 hq90) x i := by
        funext t
        exact DFunLike.congr_fun (h t) i
      rw [e]
      exact exists_ncard_factors_observedColumn_additive_le f90 hq90
        ⟨1, 0, 1, fun a b c => by simp [f90]⟩ x i
    · obtain ⟨P, N, hP, hper⟩ := h i
      refine ⟨N + P, by omega, fun n hn => ?_⟩
      exact (po_factors_periodic _ N P hP hper n).trans (Nat.le_mul_of_pos_right _ hn)

/-- **An observer at a column of rule `154`, `210`, `26`, `82` or `218`** ([RuleSpace] §4): for
every `n` some observer with at most `C * n ^ 2` states has, at every time `t`, at most
`(t / n + 1) * log₂ (C * n)` errors. -/
theorem exists_observerErrors_observedColumn_offAdjacent_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f154 ∨ f = f210 ∨ f = f26 ∨ f = f82 ∨ f = f218) (x : FiniteConfiguration)
    (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n → ∃ k, k ≤ C * n ^ 2 ∧
      ∃ (δ : Fin k → ZMod 2 → Fin k) (o : Fin k → ZMod 2) (q : Fin k),
        ∀ t, observerErrors δ o q (observedColumn (LocalRule.finRule f hq) x i) t
          ≤ (t / n + 1) * Nat.log 2 (C * n) := by
  obtain ⟨C, hC, h⟩ := exists_ncard_factors_observedColumn_offAdjacent_le f hq hf x i
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨k, hk, hobs⟩ := exists_observerErrors_le_of_factors hn (Set.toFinite _) (h n hn)
  exact ⟨k, hk.trans_eq (by ring), hobs⟩

/-! ## The eight rules -/

/-- **A column of a rule agreeing with rule `90` off adjacent cells has at most quadratically many
factors** ([RuleSpace] §4), from any finite state and at any cell. -/
theorem LocalRule.AgreesOffAdjacent.exists_ncard_factors_observedColumn_le {f : LocalRule}
    (h : AgreesOffAdjacent f) (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n →
      {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
        v m = observedColumn (finRule f h.1) x i (j + m)}.ncard ≤ C * n ^ 2 := by
  have weaken : (∃ C, 0 < C ∧ ∀ n, 0 < n →
      {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
        v m = observedColumn (finRule f h.1) x i (j + m)}.ncard ≤ C * n) →
      ∃ C, 0 < C ∧ ∀ n, 0 < n →
        {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
          v m = observedColumn (finRule f h.1) x i (j + m)}.ncard ≤ C * n ^ 2 := by
    rintro ⟨C, hC, hb⟩
    exact ⟨C, hC, fun n hn => (hb n hn).trans
      (Nat.mul_le_mul_left C (Nat.le_self_pow two_ne_zero n))⟩
  have kink := exists_ncard_factors_observedColumn_kink_le f h.1
  have five := fun hf => weaken
    (exists_ncard_factors_observedColumn_offAdjacent_le f h.1 hf x i)
  obtain ⟨h000, h001, h100, h010, h101⟩ := h
  rcases po_bit (f 0 1 1) with h011 | h011 <;> rcases po_bit (f 1 1 0) with h110 | h110 <;>
    rcases po_bit (f 1 1 1) with h111 | h111
  all_goals
    first
    | have e : f = f18 := by
        funext a b c
        rcases po_bit a with rfl | rfl <;> rcases po_bit b with rfl | rfl <;>
          rcases po_bit c with rfl | rfl <;> simp only [*] <;> decide
      exact kink (Or.inl e) x i
    | have e : f = f146 := by
        funext a b c
        rcases po_bit a with rfl | rfl <;> rcases po_bit b with rfl | rfl <;>
          rcases po_bit c with rfl | rfl <;> simp only [*] <;> decide
      exact kink (Or.inr (Or.inl e)) x i
    | have e : f = f90 := by
        funext a b c
        rcases po_bit a with rfl | rfl <;> rcases po_bit b with rfl | rfl <;>
          rcases po_bit c with rfl | rfl <;> simp only [*] <;> decide
      exact weaken (exists_ncard_factors_observedColumn_additive_le f h000
        ⟨1, 0, 1, fun a b c => by rw [e]; simp [f90]⟩ x i)
    | have e : f = f154 := by
        funext a b c
        rcases po_bit a with rfl | rfl <;> rcases po_bit b with rfl | rfl <;>
          rcases po_bit c with rfl | rfl <;> simp only [*] <;> decide
      exact five (Or.inl e)
    | have e : f = f210 := by
        funext a b c
        rcases po_bit a with rfl | rfl <;> rcases po_bit b with rfl | rfl <;>
          rcases po_bit c with rfl | rfl <;> simp only [*] <;> decide
      exact five (Or.inr (Or.inl e))
    | have e : f = f26 := by
        funext a b c
        rcases po_bit a with rfl | rfl <;> rcases po_bit b with rfl | rfl <;>
          rcases po_bit c with rfl | rfl <;> simp only [*] <;> decide
      exact five (Or.inr (Or.inr (Or.inl e)))
    | have e : f = f82 := by
        funext a b c
        rcases po_bit a with rfl | rfl <;> rcases po_bit b with rfl | rfl <;>
          rcases po_bit c with rfl | rfl <;> simp only [*] <;> decide
      exact five (Or.inr (Or.inr (Or.inr (Or.inl e))))
    | have e : f = f218 := by
        funext a b c
        rcases po_bit a with rfl | rfl <;> rcases po_bit b with rfl | rfl <;>
          rcases po_bit c with rfl | rfl <;> simp only [*] <;> decide
      exact five (Or.inr (Or.inr (Or.inr (Or.inr e))))

/-- **An observer at a column of a rule agreeing with rule `90` off adjacent cells**
([RuleSpace] §4): for every `n` some observer with at most `C * n ^ 3` states has, at every time
`t`, at most `(t / n + 1) * log₂ (C * n ^ 2)` errors. -/
theorem LocalRule.AgreesOffAdjacent.exists_observerErrors_observedColumn_le {f : LocalRule}
    (h : AgreesOffAdjacent f) (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n → ∃ k, k ≤ C * n ^ 3 ∧
      ∃ (δ : Fin k → ZMod 2 → Fin k) (o : Fin k → ZMod 2) (q : Fin k),
        ∀ t, observerErrors δ o q (observedColumn (finRule f h.1) x i) t
          ≤ (t / n + 1) * Nat.log 2 (C * n ^ 2) := by
  obtain ⟨C, hC, hb⟩ := h.exists_ncard_factors_observedColumn_le x i
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨k, hk, hobs⟩ := exists_observerErrors_le_of_factors hn (Set.toFinite _) (hb n hn)
  exact ⟨k, hk.trans_eq (by ring), hobs⟩

end ECA

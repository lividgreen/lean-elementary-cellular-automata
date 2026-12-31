module

public import ECA.ParitySuffixObserver
public import ECA.ConservedCodeTransfer
public import ECA.Rule126Difference
public import ECA.Rule146AsRule18
public import ECA.Rule150Rays
public import ErgodicTheory.Rule18Lift
public import Batteries.Tactic.OpenPrivate
import all ECA.KinkObserver
import all ECA.ConservedCodeTransfer
import all ECA.ParitySuffixObserver
import all ECA.Rule26Fronts

/-!
# Columns of eight rules from a finite state are sparse ([RuleSpace] §4)

A column of rule `90` from a finite state is Pascal's triangle modulo `2`, read by Lucas' theorem:
a column of a single cell at distance `d` differs from zero at no more than `|d| * k + 1` of the
first `2 ^ k` steps.
E. Jen, *Aperiodicity in one-dimensional cellular automata*, Physica D 45 (1990) 3–18, shows in
the proof of its Proposition 2 that a column of rule `90` from a finite state is zero on a stretch
of about `2 ^ k` steps after each step `2 ^ k`, and in the proof of its Proposition 5 the same at
rule `18`.
The counts here, and the readings for an observer, are this library's.

The same count holds, up to a constant, at rules `18`, `26`, `82`, `126`, `146`, `154` and `210`,
so an observer with one state errs at no more than a logarithmic number of the first `t` letters.
At rule `90` from one cell no finite observer errs less often, up to a constant.

## Main results

* `card_observedColumn_f90_ne_zero_le`, `observedColumn_f90_single_one_ne_zero_iff` — the count at
  rule `90`, and the column of a single cell beside it.
* `exists_card_observedColumn_ne_zero_le` — the count at the eight rules.
* `exists_observerErrors_observedColumn_zero_le` — the observer with one state.
* `exists_card_observedColumn_f218_le_or_eventuallyPeriodic` — rule `218`.
* `le_observerErrors_observedColumn_f90_single_one` — every finite observer errs about `k` times
  in the first `2 ^ k` letters of the column of rule `90` beside one cell.
* `exists_card_window_ne_zero_le`, `exists_ge_iterate_window_eq_zero`,
  `clearsWindows_of_sparse_columns` — windows.
* `observedColumn_f150_single_zero_eq_one`, `observedColumn_f218_pair_zero_eq_one`,
  `spacedHeld_f154`, `not_reachesSpaced_f154` — guards on the list of rules, and rule `154`
  against spaced states.
-/

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule Rule18Kinks LocalRuleColumns

open private ko_coe_f18 ko_coe_f18_iterate ko_kinks_settle ko_lift_one_kink from ECA.KinkObserver

open private noThreeAdjacentOnes_iterate_f146 from ECA.ConservedCodeTransfer

open private po_observedColumn_mirror from ECA.ParitySuffixObserver

open private PhaseSpaced phaseSpaced_of_spaced phaseSpaced_iterate leftPhase leftPhase_of_ne
  from ECA.Rule26Fronts

/-! ## Sparse sets of steps -/

/-- A set of steps with at most `C * (k + 1)` members below `2 ^ k`, for some `C`. -/
private def sc_Sparse (P : ℕ → Prop) [DecidablePred P] : Prop :=
  ∃ C, ∀ k : ℕ, ((Finset.range (2 ^ k)).filter P).card ≤ C * (k + 1)

private theorem sc_mono {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ t, P t → Q t) (hQ : sc_Sparse Q) : sc_Sparse P := by
  obtain ⟨C, hC⟩ := hQ
  refine ⟨C, fun k => (Finset.card_le_card fun t ht => ?_).trans (hC k)⟩
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, h t ht.2⟩

private theorem sc_or {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : sc_Sparse P) (hQ : sc_Sparse Q) : sc_Sparse fun t => P t ∨ Q t := by
  obtain ⟨C, hC⟩ := hP
  obtain ⟨D, hD⟩ := hQ
  refine ⟨C + D, fun k => ?_⟩
  rw [Finset.filter_or, add_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hC k) (hD k))

private theorem sc_shift {P : ℕ → Prop} [DecidablePred P] (T : ℕ)
    (h : sc_Sparse fun t => P (T + t)) : sc_Sparse P := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + T, fun k => ?_⟩
  have hsub : (Finset.range (2 ^ k)).filter P
      ⊆ Finset.range T ∪ ((Finset.range (2 ^ k)).filter fun t => P (T + t)).image (T + ·) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    rcases lt_or_ge t T with h | h
    · exact Or.inl h
    · refine Or.inr ⟨t - T, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range, Nat.add_sub_cancel' h]
      exact ⟨by omega, ht.2⟩
  calc ((Finset.range (2 ^ k)).filter P).card ≤ _ := Finset.card_le_card hsub
    _ ≤ T + C * (k + 1) := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · rw [Finset.card_range]
      · exact Finset.card_image_le.trans (hC k)
    _ ≤ (C + T) * (k + 1) := by
      rw [add_mul, add_comm]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ k.succ_pos) _

/-! ## Rule `90` -/

/-- The cell `d` at step `t` of the orbit of the single cell at `0`. -/
private noncomputable def sc_c (t : ℕ) (d : ℤ) : ZMod 2 :=
  (finRule f90 hq90)^[t] (Finsupp.single 0 1) d

private theorem sc_step (s : FiniteConfiguration) (i : ℤ) :
    finRule f90 hq90 s i = s (i - 1) + s (i + 1) := by
  rw [finRule_apply]
  rfl

private theorem sc_two (s : FiniteConfiguration) (i : ℤ) :
    (finRule f90 hq90)^[2] s i = s (i - 2) + s (i + 2) := by
  have key : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, sc_step]
  rw [show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring,
    show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring]
  exact key _ _ _

private theorem sc_c_succ (t : ℕ) (d : ℤ) : sc_c (t + 1) d = sc_c t (d - 1) + sc_c t (d + 1) := by
  unfold sc_c
  rw [Function.iterate_succ_apply', sc_step]

private theorem sc_c_add_two (t : ℕ) (d : ℤ) :
    sc_c (t + 2) d = sc_c t (d - 2) + sc_c t (d + 2) := by
  unfold sc_c
  rw [add_comm, Function.iterate_add_apply, sc_two]

private theorem sc_c_double (t : ℕ) (m : ℤ) :
    sc_c (2 * t) (2 * m) = sc_c t m ∧ sc_c (2 * t) (2 * m + 1) = 0 := by
  induction t generalizing m with
  | zero =>
    have h1 : ∀ d : ℤ, sc_c 0 d = if d = 0 then 1 else 0 := fun d => by
      simp only [sc_c, Function.iterate_zero, id_eq, Finsupp.single_apply]
    simp only [Nat.mul_zero, h1]
    constructor
    · exact if_congr (by omega) rfl rfl
    · rw [ite_eq_right (by omega)]
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 2 by ring]
    constructor
    · rw [sc_c_add_two, sc_c_succ, show 2 * m - 2 = 2 * (m - 1) by ring,
        show 2 * m + 2 = 2 * (m + 1) by ring, (ih _).1, (ih _).1]
    · rw [sc_c_add_two, show 2 * m + 1 - 2 = 2 * (m - 1) + 1 by ring,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, (ih _).2, (ih _).2, add_zero]

private theorem sc_c_double_succ (t : ℕ) (m : ℤ) :
    sc_c (2 * t + 1) (2 * m) = 0 ∧ sc_c (2 * t + 1) (2 * m + 1) = sc_c t m + sc_c t (m + 1) := by
  constructor
  · rw [sc_c_succ, show 2 * m - 1 = 2 * (m - 1) + 1 by ring, (sc_c_double t _).2,
      (sc_c_double t _).2, add_zero]
  · rw [sc_c_succ, show 2 * m + 1 - 1 = 2 * m by ring,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, (sc_c_double t _).1, (sc_c_double t _).1]

private theorem sc_card_two_mul (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range (2 * n)).filter P).card
      = ((Finset.range n).filter fun t => P (2 * t)).card
        + ((Finset.range n).filter fun t => P (2 * t + 1)).card := by
  simp only [Finset.card_filter]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private theorem sc_card_c (k : ℕ) (d : ℤ) :
    ((Finset.range (2 ^ k)).filter fun t => sc_c t d ≠ 0).card ≤ d.natAbs * k + 1 := by
  induction k generalizing d with
  | zero =>
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  | succ k ih =>
    rw [pow_succ', sc_card_two_mul]
    obtain ⟨m, rfl | rfl⟩ : ∃ m, d = 2 * m ∨ d = 2 * m + 1 := ⟨d / 2, by omega⟩
    · have h1 : ((Finset.range (2 ^ k)).filter fun t => sc_c (2 * t) (2 * m) ≠ 0)
          = (Finset.range (2 ^ k)).filter fun t => sc_c t m ≠ 0 :=
        Finset.filter_congr fun t _ => by rw [(sc_c_double t m).1]
      have h2 : ((Finset.range (2 ^ k)).filter fun t => sc_c (2 * t + 1) (2 * m) ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun t _ h => h (sc_c_double_succ t m).1
      rw [h1, h2, Finset.card_empty, add_zero]
      refine (ih m).trans (Nat.add_le_add_right (Nat.mul_le_mul ?_ (by omega)) _)
      omega
    · have h1 : ((Finset.range (2 ^ k)).filter fun t => sc_c (2 * t) (2 * m + 1) ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun t _ h => h (sc_c_double t m).2
      have h2 : ((Finset.range (2 ^ k)).filter fun t => sc_c (2 * t + 1) (2 * m + 1) ≠ 0)
          ⊆ ((Finset.range (2 ^ k)).filter fun t => sc_c t m ≠ 0)
            ∪ (Finset.range (2 ^ k)).filter fun t => sc_c t (m + 1) ≠ 0 := by
        intro t ht
        rw [Finset.mem_filter, (sc_c_double_succ t m).2] at ht
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h : sc_c t m = 0
        · exact Or.inr ⟨ht.1, fun h' => ht.2 (by rw [h, h', add_zero])⟩
        · exact Or.inl ⟨ht.1, h⟩
      rw [h1, Finset.card_empty, zero_add]
      refine ((Finset.card_le_card h2).trans (Finset.card_union_le _ _)).trans
        ((Nat.add_le_add (ih m) (ih (m + 1))).trans ?_)
      have habs : m.natAbs + (m + 1).natAbs = (2 * m + 1).natAbs := by omega
      have hpos : 1 ≤ (2 * m + 1).natAbs := by omega
      rw [← habs] at hpos ⊢
      nlinarith

/-- The orbit of a finite state under rule `90` is the sum of the orbits of its cells. -/
private theorem sc_superpose (s : FiniteConfiguration) (t : ℕ) (i : ℤ) :
    (finRule f90 hq90)^[t] s i = ∑ j ∈ s.support, s j * sc_c t (i - j) := by
  induction t generalizing i with
  | zero =>
    have h1 : ∀ j ∈ s.support, s j * sc_c 0 (i - j) = if i = j then s j else 0 := by
      intro j _
      have h2 : sc_c 0 (i - j) = if i = j then 1 else 0 := by
        simp only [sc_c, Function.iterate_zero, id_eq, Finsupp.single_apply]
        exact if_congr (by omega) rfl rfl
      rw [h2, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply', sc_step, ih, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sc_c_succ, mul_add, show i - 1 - j = i - j - 1 by ring,
      show i + 1 - j = i - j + 1 by ring]

/-- **A column of rule `90` from a finite state is sparse** ([RuleSpace] §4): Pascal's triangle
modulo `2`, read by Lucas' theorem, differs from zero in the column at distance `d` from the single
cell at no more than `|d| * k + 1` of the first `2 ^ k` steps, and a finite state is a sum of single
cells.
The zero stretches behind the count are Jen's (Physica D 45 (1990) 3–18, proof of
Proposition 2): a column of rule `90` from a finite state is zero on a stretch of about `2 ^ k`
steps after each step `2 ^ k`.
The count is this library's. -/
theorem card_observedColumn_f90_ne_zero_le (s : FiniteConfiguration) (i : ℤ) (k : ℕ) :
    ((Finset.range (2 ^ k)).filter fun t =>
        observedColumn (finRule f90 hq90) s i t ≠ 0).card ≤
      ∑ j ∈ s.support, ((i - j).natAbs * k + 1) := by
  have hsub : ((Finset.range (2 ^ k)).filter fun t =>
        observedColumn (finRule f90 hq90) s i t ≠ 0)
      ⊆ s.support.biUnion fun j => (Finset.range (2 ^ k)).filter fun t => sc_c t (i - j) ≠ 0 := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have h : ∑ j ∈ s.support, s j * sc_c t (i - j) ≠ 0 := by
      rw [← sc_superpose]
      exact ht.2
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨ht.1, right_ne_zero_of_mul hne⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => sc_card_c k (i - j)))

private theorem sc_sparse_f90 (s : FiniteConfiguration) (i : ℤ) :
    sc_Sparse fun t => (finRule f90 hq90)^[t] s i ≠ 0 := by
  refine ⟨∑ j ∈ s.support, ((i - j).natAbs + 1), fun k => ?_⟩
  refine (card_observedColumn_f90_ne_zero_le s i k).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [add_mul, one_mul, Nat.mul_succ]
  omega

private theorem sc_c_zero (t : ℕ) : sc_c t 0 = if t = 0 then 1 else 0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    obtain ⟨u, rfl | rfl⟩ : ∃ u, t = 2 * u ∨ t = 2 * u + 1 := ⟨t / 2, by omega⟩
    · rcases Nat.eq_zero_or_pos u with rfl | hu
      · simp [sc_c]
      · have h := (sc_c_double u 0).1
        rw [mul_zero] at h
        rw [h, ih u (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · have h := (sc_c_double_succ u 0).1
      rw [mul_zero] at h
      rw [h, ite_eq_right (by omega)]

private theorem sc_c_one (t : ℕ) : sc_c t 1 ≠ 0 ↔ ∃ m, 0 < m ∧ t + 1 = 2 ^ m := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    obtain ⟨u, rfl | rfl⟩ : ∃ u, t = 2 * u ∨ t = 2 * u + 1 := ⟨t / 2, by omega⟩
    · have h := (sc_c_double u 0).2
      rw [show (2 * (0 : ℤ) + 1) = 1 by ring] at h
      refine iff_of_false (fun h' => h' h) ?_
      rintro ⟨m, hm, e⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ] at e
      omega
    · have h := (sc_c_double_succ u 0).2
      rw [show (2 * (0 : ℤ) + 1) = 1 by ring, zero_add] at h
      rw [h, sc_c_zero]
      rcases Nat.eq_zero_or_pos u with rfl | hu
      · have h0 : sc_c 0 1 = 0 := by simp [sc_c]
        rw [ite_eq_left rfl, h0]
        exact iff_of_true (by decide) ⟨1, one_pos, rfl⟩
      · rw [ite_eq_right (by omega), zero_add, ih u (by omega)]
        constructor
        · rintro ⟨m, _, e⟩
          exact ⟨m + 1, m.succ_pos, by rw [pow_succ]; omega⟩
        · rintro ⟨m, hm, e⟩
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          rw [pow_succ] at e
          refine ⟨m', Nat.pos_of_ne_zero fun h0 => ?_, by omega⟩
          subst h0
          omega

/-- **The column of rule `90` beside one cell** ([RuleSpace] §4): by Lucas' theorem, Pascal's
triangle modulo `2` is nonzero one cell beside the centre exactly at the steps `2 ^ m - 1`,
`m ≥ 1`.
The stretches of zeros between them are those Jen finds in a column from a finite state
(Physica D 45 (1990) 3–18, proof of Proposition 2). -/
theorem observedColumn_f90_single_one_ne_zero_iff (t : ℕ) :
    observedColumn (finRule f90 hq90) (Finsupp.single 0 1) 1 t ≠ 0 ↔
      ∃ m, 0 < m ∧ t + 1 = 2 ^ m :=
  sc_c_one t

/-! ## Eight rules -/

private theorem sc_sparse_suffix {f : LocalRule} {hq : f 0 0 0 = 0}
    (hs : f.EventuallyOneParitySuffix hq) (h : AgreesOffAdjacent f) (x : FiniteConfiguration)
    (i : ℤ) : sc_Sparse fun t => observedColumn (finRule f hq) x i t ≠ 0 := by
  obtain ⟨n, q, hone, hheld⟩ := hs x
  set s := ((finRule f hq)^[n] x).filter (fun i => q ≤ i) with hsdef
  set m₀ := (q - i).toNat with hm₀
  refine sc_shift (n + m₀) (sc_mono (fun t ht => ?_)
    (sc_sparse_f90 ((finRule f90 hq90)^[m₀] s) i))
  have e : (finRule f hq)^[n + (t + m₀)] x i = (finRule f90 hq90)^[t + m₀] s i := by
    rw [hheld (t + m₀) i (by omega),
      FiniteConfiguration.OneParity.iterate_eq_f90 f h s hone (t + m₀)]
  rw [← Function.iterate_add_apply, ← e, show n + (t + m₀) = n + m₀ + t by ring]
  exact ht

/-- **A column of a rule with a held suffix of one parity is sparse** ([RuleSpace] §4): where the
rule agrees with rule `90` off adjacent cells, its column from a finite state differs from zero at
no more than `C * (k + 1)` of the first `2 ^ k` steps.
From some step on the column is a column of rule `90`, Pascal's triangle modulo `2` read by Lucas'
theorem, whose zero stretches are Jen's (Physica D 45 (1990) 3–18, proof of Proposition 2); the
count is this library's. -/
theorem LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le
    {f : LocalRule} {hq : f 0 0 0 = 0} (hs : f.EventuallyOneParitySuffix hq)
    (h : AgreesOffAdjacent f) (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, ∀ k : ℕ, ((Finset.range (2 ^ k)).filter fun t =>
      observedColumn (finRule f hq) x i t ≠ 0).card ≤ C * (k + 1) :=
  sc_sparse_suffix hs h x i

/-- The two hypotheses of
`LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le` are met together, at
rule `26`. -/
theorem LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le_nonvacuous :
    LocalRule.EventuallyOneParitySuffix f26 hq26 ∧ AgreesOffAdjacent f26 :=
  ⟨reachesSpaced_f26.eventuallyOneParitySuffix spacedHeld_f26, agreesOffAdjacent_f26⟩

/-- From some step on a finite state of rule `18` has a lift that runs as rule `90`. -/
private theorem sc_lift_run (x : FiniteConfiguration) :
    ∃ (T : ℕ) (L : FiniteConfiguration),
      (∀ t, kinks ⇑((finRule f18 hq18)^[t] ((finRule f18 hq18)^[T] x)) ≤ 1) ∧
        ∀ t, lift ⇑((finRule f18 hq18)^[t] ((finRule f18 hq18)^[T] x))
          = ⇑((finRule f90 hq90)^[t] L) := by
  classical
  set U := finRule f18 hq18 with hU
  set V := finRule f90 hq90 with hV
  obtain ⟨T, hT⟩ := ko_kinks_settle x
  rw [← hU] at hT
  set y := U^[T] x with hy
  have hLfin : (Function.support (lift ⇑y)).Finite := by
    refine (y.support.image fun i => i + (kinksBelow ⇑y i : ℤ)).finite_toSet.subset fun j hj => ?_
    have : ∃ i, y i ≠ 0 ∧ i + (kinksBelow ⇑y i : ℤ) = j := by
      by_contra h
      exact hj (by unfold Rule18Kinks.lift; exact ite_eq_right h)
    obtain ⟨i, hi, e⟩ := this
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finsupp.mem_support_iff.2 hi, e⟩)
  set L : FiniteConfiguration := Finsupp.ofSupportFinite (lift ⇑y) hLfin with hL
  have hLcoe : ⇑L = lift ⇑y := rfl
  have hlift : ∀ t, lift ⇑(U^[t] y) = ⇑(V^[t] L) := by
    intro t
    induction t with
    | zero => exact hLcoe.symm
    | succ t ih =>
      have hk : kinks (step rule18 ⇑(U^[t] y)) = kinks ⇑(U^[t] y) := by
        rw [← ko_coe_f18, ← hU, ← Function.iterate_succ_apply' U]
        exact (hT (t + 1)).1.trans (hT t).1.symm
      rw [Function.iterate_succ_apply' U, Function.iterate_succ_apply' V, hU, ko_coe_f18, ← hU,
        liftConjugacy _ (Finsupp.hasFiniteSupport _) hk, ih]
      funext c
      rw [hV, finRule_apply]
      rfl
  exact ⟨T, L, fun t => (hT t).1.le.trans (hT t).2, hlift⟩

private theorem sc_sparse_f18 (x : FiniteConfiguration) (i : ℤ) :
    sc_Sparse fun t => (finRule f18 hq18)^[t] x i ≠ 0 := by
  obtain ⟨T, L, hk, hl⟩ := sc_lift_run x
  refine sc_shift T (sc_mono (fun t ht => ?_)
    (sc_or (sc_sparse_f90 L i) (sc_sparse_f90 L (i + 1))))
  rw [add_comm, Function.iterate_add_apply] at ht
  obtain ⟨m, _, _, hm⟩ := ko_lift_one_kink _ (Finsupp.hasFiniteSupport _) (hk t) i i le_rfl
  have e := hm i le_rfl le_rfl
  rw [hl t] at e
  rw [e] at ht
  split_ifs at ht
  · exact Or.inl ht
  · exact Or.inr ht

private theorem sc_sparse_f146 (x : FiniteConfiguration) (i : ℤ) :
    sc_Sparse fun t => (finRule f146 hq146)^[t] x i ≠ 0 := by
  set N := x.support.card with hN
  refine sc_shift N (sc_mono (fun t ht => ?_)
    (sc_sparse_f18 ((finRule f146 hq146)^[N] x) i))
  rw [add_comm, Function.iterate_add_apply,
    iterate_f146_eq_f18_of_noThreeAdjacentOnes _ (noThreeAdjacentOnes_iterate_f146 x)] at ht
  exact ht

/-- The lift of a state with at most one kink: the state itself, or the state with one clear cell
inserted after the kink. -/
private theorem sc_lift_cases (z : ℤ → ZMod 2) (hz : (Function.support z).Finite)
    (hk : kinks z ≤ 1) :
    (∀ j, lift z j = z j) ∨
      ∃ p : ℤ, (∀ j ≤ p, lift z j = z j) ∧ lift z (p + 1) = 0 ∧
        ∀ j, p < j → lift z (j + 1) = z j := by
  classical
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hfin := kinkSet_finite hz
  have val : ∀ j c : ℤ, ((∃ i, z i ≠ 0 ∧ i + (kinksBelow z i : ℤ) = j) ↔ z c ≠ 0) →
      lift z j = z c := by
    intro j c key
    unfold Rule18Kinks.lift
    by_cases hc : z c = 0
    · rw [ite_eq_right fun h => key.1 h hc, hc]
    · rw [ite_eq_left (key.2 hc), one _ hc]
  rcases (kinkSet z).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · have hb : ∀ i, kinksBelow z i = 0 := fun i => by simp [kinksBelow, he]
    exact Or.inl fun j => val j j (by simp [hb])
  · have hsingle : kinkSet z = {p} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq =>
        (Set.ncard_le_one hfin).1 hk q hq p hp⟩
    have hb : ∀ i, kinksBelow z i = if p < i then 1 else 0 := fun i => by
      unfold kinksBelow
      rw [hsingle]
      split_ifs with h
      · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (Set.mem_Iio.2 h)),
          Set.ncard_singleton]
      · rw [Set.singleton_inter_eq_empty.2 (fun h' => h (Set.mem_Iio.1 h')), Set.ncard_empty]
    refine Or.inr ⟨p, fun j hj => val j j ?_, ?_, fun j hj => val (j + 1) j ?_⟩
    · constructor
      · rintro ⟨i, hi, e⟩
        rw [hb] at e
        have : i = j := by split_ifs at e <;> omega
        exact this ▸ hi
      · intro h
        exact ⟨j, h, by rw [hb, ite_eq_right (by omega)]; simp⟩
    · unfold Rule18Kinks.lift
      refine ite_eq_right ?_
      rintro ⟨i, _, e⟩
      rw [hb] at e
      split_ifs at e <;> omega
    · constructor
      · rintro ⟨i, hi, e⟩
        rw [hb] at e
        have : i = j := by split_ifs at e <;> omega
        exact this ▸ hi
      · intro h
        exact ⟨j, h, by rw [hb, ite_eq_left hj]; simp⟩

/-- Downward induction from far right: a function that repeats its right neighbour below `p` and
is zero far to the right is zero. -/
private theorem sc_zero_of_eq_succ (h : ℤ → ZMod 2) (p B : ℤ)
    (hstep : ∀ a, p < a → h a = h (a + 1)) (hfar : ∀ a, B ≤ a → h a = 0) :
    ∀ a, p < a → h a = 0 := by
  intro a ha
  have key : ∀ n : ℕ, h a = h (a + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hstep _ (by omega), Nat.cast_succ, add_assoc]
  rw [key (B - a).toNat]
  exact hfar _ (by omega)

private theorem sc_sparse_f126 (x : FiniteConfiguration) (i : ℤ) :
    sc_Sparse fun t => (finRule f126 hq126)^[t] x i ≠ 0 := by
  obtain ⟨T, L, hk, hl⟩ := sc_lift_run (finRule f102 hq102 x)
  refine sc_shift (T + 1) (sc_mono (fun t ht => ?_)
    (sc_or (sc_sparse_f90 L (i - 1)) (sc_or (sc_sparse_f90 L i) (sc_sparse_f90 L (i + 1)))))
  set z := (finRule f126 hq126)^[T + 1 + t] x with hz
  set w := (finRule f18 hq18)^[t + 1] ((finRule f18 hq18)^[T] (finRule f102 hq102 x)) with hw
  set W := (finRule f90 hq90)^[t] L with hW
  have hwz : ∀ a, w a = z a + z (a + 1) := by
    intro a
    have e : w = finRule f102 hq102 z := by
      rw [hw, ← Function.iterate_add_apply, hz,
        show t + 1 + T = T + 1 + t by ring]
      exact ((semiconj_f102_f126_f18.iterate_right (T + 1 + t)).eq x).symm
    rw [e, finRule_apply]
    rfl
  have hLt : ∀ a, lift ⇑w a = W (a - 1) + W (a + 1) := by
    intro a
    rw [hw, hl (t + 1), Function.iterate_succ_apply', sc_step, hW]
  set u : ℤ → ZMod 2 := fun a => W (a - 1) + W a with hu
  have hurec : ∀ a, u a = lift ⇑w a + u (a + 1) := by
    intro a
    have key : ∀ p q r : ZMod 2, p + q = p + r + (q + r) := by decide
    simp only [hu, hLt, add_sub_cancel_right]
    exact key _ _ _
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ a, B ≤ a → z a = 0 ∧ u a = 0 := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ a ∈ z.support ∪ W.support, a.natAbs ≤ M :=
      ⟨(z.support ∪ W.support).sup Int.natAbs, fun a ha => Finset.le_sup (f := Int.natAbs) ha⟩
    refine ⟨M + 2, fun a ha => ?_⟩
    have h0 : ∀ b : ℤ, (M : ℤ) < b → z b = 0 ∧ W b = 0 := by
      intro b hb
      constructor <;>
      · by_contra h
        have := hM b (Finset.mem_union.2 (by
          first
            | exact Or.inl (Finsupp.mem_support_iff.2 h)
            | exact Or.inr (Finsupp.mem_support_iff.2 h)))
        omega
    refine ⟨(h0 a (by omega)).1, ?_⟩
    simp only [hu]
    rw [(h0 (a - 1) (by omega)).2, (h0 a (by omega)).2, add_zero]
  have hzu : z i = u i ∨ z i = u (i + 1) := by
    have key1 : ∀ a b c d : ZMod 2, a = b + c → b + c + d = d + b + c → a + d = c + (b + d) :=
      by decide
    have heq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    rcases sc_lift_cases ⇑w (Finsupp.hasFiniteSupport _) (by
        rw [hw]; exact hk (t + 1)) with h | ⟨p, hle, hmid, hgt⟩
    · left
      refine heq _ _ (sc_zero_of_eq_succ (fun a => z a + u a) (i - 1) B (fun a _ => ?_)
        (fun a ha => by simp [(hB a ha).1, (hB a ha).2]) i (by omega))
      have h1 : z a + z (a + 1) = lift ⇑w a := by rw [h, hwz]
      change z a + u a = z (a + 1) + u (a + 1)
      rw [hurec a, ← h1]
      have k : ∀ p q r : ZMod 2, p + (p + q + r) = q + r := by decide
      exact k _ _ _
    · have hgtz : ∀ a, p < a → z a = u (a + 1) := by
        intro a ha
        refine heq _ _ (sc_zero_of_eq_succ (fun a => z a + u (a + 1)) p B (fun a ha => ?_)
          (fun a ha => by simp [(hB a ha).1, (hB (a + 1) (by omega)).2]) a ha)
        have h1 : z a + z (a + 1) = lift ⇑w (a + 1) := by rw [hgt a ha, hwz]
        change z a + u (a + 1) = z (a + 1) + u (a + 1 + 1)
        rw [hurec (a + 1), ← h1]
        have k : ∀ p q r : ZMod 2, p + (p + q + r) = q + r := by decide
        exact k _ _ _
      rcases lt_or_ge p i with hi | hi
      · exact Or.inr (hgtz i hi)
      · left
        have hbase : z (p + 1) + u (p + 1) = 0 := by
          rw [hgtz (p + 1) (by omega), hurec (p + 1), hmid, zero_add]
          exact CharTwo.add_self_eq_zero _
        have hstep : ∀ a, a ≤ p → z a + u a = z (a + 1) + u (a + 1) := by
          intro a ha
          have h1 : z a + z (a + 1) = lift ⇑w a := by rw [hle a ha, hwz]
          rw [hurec a, ← h1]
          have k : ∀ p q r : ZMod 2, p + (p + q + r) = q + r := by decide
          exact k _ _ _
        have hall : ∀ n : ℕ, z (p + 1 - n) + u (p + 1 - n) = 0 := by
          intro n
          induction n with
          | zero => simpa using hbase
          | succ n ih =>
            rw [hstep _ (by omega),
              show p + 1 - ((n + 1 : ℕ) : ℤ) + 1 = p + 1 - n by push_cast; ring]
            exact ih
        have h := hall (p + 1 - i).toNat
        rw [show p + 1 - (((p + 1 - i).toNat : ℕ) : ℤ) = i by omega] at h
        exact heq _ _ h
  have hne : z i ≠ 0 := ht
  have hor : ∀ a b : ZMod 2, a + b ≠ 0 → a ≠ 0 ∨ b ≠ 0 := by decide
  change W (i - 1) ≠ 0 ∨ W i ≠ 0 ∨ W (i + 1) ≠ 0
  rcases hzu with h | h
  · rw [h] at hne
    rcases hor _ _ hne with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · rw [h] at hne
    simp only [hu, add_sub_cancel_right] at hne
    exact Or.inr (hor _ _ hne)

private theorem sc_mirror {g : LocalRule} (hg : g 0 0 0 = 0) (f : LocalRule) (hq : f 0 0 0 = 0)
    (e : f = mirrorRule g) (x : FiniteConfiguration) (i : ℤ)
    (h : sc_Sparse fun t => observedColumn (finRule g hg) (reflect x) (-i) t ≠ 0) :
    sc_Sparse fun t => observedColumn (finRule f hq) x i t ≠ 0 := by
  subst e
  refine sc_mono (fun t ht => ?_) h
  rwa [po_observedColumn_mirror g hg] at ht

private theorem sc_sparse_rule (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f26 ∨ f = f82 ∨ f = f90 ∨ f = f126 ∨ f = f146 ∨ f = f154 ∨ f = f210)
    (x : FiniteConfiguration) (i : ℤ) :
    sc_Sparse fun t => observedColumn (finRule f hq) x i t ≠ 0 := by
  have h26 : LocalRule.EventuallyOneParitySuffix f26 hq26 :=
    reachesSpaced_f26.eventuallyOneParitySuffix spacedHeld_f26
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sc_sparse_f18 x i
  · exact sc_sparse_suffix h26 agreesOffAdjacent_f26 x i
  · exact sc_mirror hq26 f82 hq f82_eq_mirror_f26 x i
      (sc_sparse_suffix h26 agreesOffAdjacent_f26 _ _)
  · exact sc_sparse_f90 x i
  · exact sc_sparse_f126 x i
  · exact sc_sparse_f146 x i
  · exact sc_sparse_suffix eventuallyOneParitySuffix_f154 agreesOffAdjacent_f154 x i
  · exact sc_mirror hq154 f210 hq (by
      funext a b c
      revert a b c
      unfold f210 LocalRule.mirrorRule f154
      decide) x i
      (sc_sparse_suffix eventuallyOneParitySuffix_f154 agreesOffAdjacent_f154 _ _)

/-- **A column of rule `18`, `26`, `82`, `90`, `126`, `146`, `154` or `210` from a finite state is
sparse** ([RuleSpace] §4): it differs from zero at no more than `C * (k + 1)` of the first `2 ^ k`
steps.
Each is read from columns of rule `90`, that is from Pascal's triangle modulo `2`, read by Lucas'
theorem.
The zero stretches are Jen's (Physica D 45 (1990) 3–18): a column of rule `90` from a finite state
is zero on a stretch of about `2 ^ k` steps after each step `2 ^ k` (proof of Proposition 2), and
the same at rule `18` (proof of Proposition 5); the count is this library's. -/
theorem exists_card_observedColumn_ne_zero_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f26 ∨ f = f82 ∨ f = f90 ∨ f = f126 ∨ f = f146 ∨ f = f154 ∨ f = f210)
    (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, ∀ k : ℕ, ((Finset.range (2 ^ k)).filter fun t =>
      observedColumn (finRule f hq) x i t ≠ 0).card ≤ C * (k + 1) :=
  sc_sparse_rule f hq hf x i

/-- The hypotheses of `exists_card_observedColumn_ne_zero_le` are met together, at rule `90`. -/
theorem exists_card_observedColumn_ne_zero_le_nonvacuous :
    f90 0 0 0 = 0 ∧
      (f90 = f18 ∨ f90 = f26 ∨ f90 = f82 ∨ f90 = f90 ∨ f90 = f126 ∨ f90 = f146 ∨
        f90 = f154 ∨ f90 = f210) :=
  ⟨hq90, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-! ## The observer with one state -/

/-- **An observer with one state errs logarithmically often** ([RuleSpace] §4): at a column of one
of the eight rules from a finite state, the observer that always predicts `0` errs at no more than
`C * (log₂ t + 2)` of the first `t` letters. -/
theorem exists_observerErrors_observedColumn_zero_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f26 ∨ f = f82 ∨ f = f90 ∨ f = f126 ∨ f = f146 ∨ f = f154 ∨ f = f210)
    (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, ∀ t : ℕ, observerErrors (fun (_ : Unit) (_ : ZMod 2) => ()) (fun _ => 0) ()
      (observedColumn (finRule f hq) x i) t ≤ C * (Nat.log 2 t + 2) := by
  obtain ⟨C, hC⟩ := exists_card_observedColumn_ne_zero_le f hq hf x i
  refine ⟨C, fun t => ?_⟩
  refine le_trans (Finset.card_le_card fun j hj => ?_) (hC (Nat.log 2 t + 1))
  rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨hj.1.trans (Nat.lt_pow_succ_log_self one_lt_two t), Ne.symm hj.2⟩

/-! ## Rule `218` -/

/-- **Rule `218`** ([RuleSpace] §4): from a finite state either every column is sparse, the orbit
being rule `90`'s, or every column is eventually periodic. -/
theorem exists_card_observedColumn_f218_le_or_eventuallyPeriodic (x : FiniteConfiguration) :
    (∀ i : ℤ, ∃ C, ∀ k : ℕ, ((Finset.range (2 ^ k)).filter fun t =>
        observedColumn (finRule f218 hq218) x i t ≠ 0).card ≤ C * (k + 1)) ∨
      ∀ i : ℤ, DrivenColumns.EventuallyPeriodic (observedColumn (finRule f218 hq218) x i) := by
  rcases iterate_f218_eq_f90_or_eventuallyPeriodic x with h | h
  · refine Or.inl fun i => sc_mono (fun t ht => ?_) (sc_sparse_f90 x i)
    rw [← h t]
    exact ht
  · exact Or.inr h

/-! ## The order is exact -/

/-- **Every finite observer errs about `k` times in the first `2 ^ k` letters** ([RuleSpace] §4) of
the column of rule `90` beside one cell, Pascal's triangle modulo `2` there: the column is `0`
except at the steps `2 ^ m - 1`, and an observer with fewer than `2 ^ (m - 1)` states errs between
the steps `2 ^ (m - 1)` and `2 ^ m`. -/
theorem le_observerErrors_observedColumn_f90_single_one {σ : Type*} [Fintype σ]
    (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (k : ℕ) :
    k ≤ observerErrors δ o q (observedColumn (finRule f90 hq90) (Finsupp.single 0 1) 1) (2 ^ k)
      + Nat.clog 2 (Fintype.card σ + 1) := by
  set s := observedColumn (finRule f90 hq90) (Finsupp.single 0 1) 1 with hs
  set c₀ := Nat.clog 2 (Fintype.card σ + 1) with hc₀
  have herr : ∀ m ∈ Finset.Ioc c₀ k, ∃ a, 2 ^ (m - 1) ≤ a ∧ a < 2 ^ m ∧
      o (observerState δ q s a) ≠ s a := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hcard : Fintype.card σ + 1 ≤ 2 ^ n :=
      (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (by omega))
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    set L := 2 ^ n - 1 with hL
    have hpos : 0 < n := by
      have : 0 < Fintype.card σ := Fintype.card_pos_iff.2 ⟨q⟩
      refine Nat.pos_of_ne_zero fun h => ?_
      subst h
      omega
    have hzero : ∀ j, j < L → s (2 ^ n + j) = 0 := by
      intro j hj
      by_contra h
      obtain ⟨m', _, e⟩ := (observedColumn_f90_single_one_ne_zero_iff _).1 h
      have h1 : 2 ^ n < 2 ^ m' := by omega
      have h2 : 2 ^ m' < 2 ^ (n + 1) := by omega
      rw [Nat.pow_lt_pow_iff_right one_lt_two] at h1 h2
      omega
    have hlast : s (2 ^ n + L) ≠ 0 :=
      (observedColumn_f90_single_one_ne_zero_iff _).2 ⟨n + 1, n.succ_pos, by omega⟩
    set g : σ → σ := fun p => δ p 0 with hg
    set p₀ := observerState δ q s (2 ^ n) with hp₀
    have hrun : ∀ j, j ≤ L → observerState δ q s (2 ^ n + j) = g^[j] p₀ := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ← ih (by omega), ← add_assoc]
        change δ (observerState δ q s (2 ^ n + j)) (s (2 ^ n + j)) = _
        rw [hzero j (by omega)]
    obtain ⟨j', hj', hrep⟩ : ∃ j', j' < L ∧ g^[j'] p₀ = g^[L] p₀ := by
      obtain ⟨a, b, hab, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun a : Fin (Fintype.card σ + 1) => g^[a] p₀) (by simp)
      have key : ∀ a b : ℕ, a < b → b ≤ Fintype.card σ → g^[a] p₀ = g^[b] p₀ →
          ∃ j', j' < L ∧ g^[j'] p₀ = g^[L] p₀ := by
        intro a b hab hb e
        refine ⟨L - b + a, by omega, ?_⟩
        rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (by omega)]
      have hne : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
      have ha := a.isLt
      have hb := b.isLt
      rcases hne.lt_or_gt with h | h
      · exact key a b h (by omega) e
      · exact key b a h (by omega) e.symm
    have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    by_cases ho : o (g^[L] p₀) = 0
    · refine ⟨2 ^ n + L, by omega, by omega, ?_⟩
      rw [hrun L le_rfl, ho]
      exact hlast.symm
    · refine ⟨2 ^ n + j', by omega, by omega, ?_⟩
      rw [hrun j' hj'.le, hrep, hzero j' hj']
      exact ho
  choose! e he1 he2 he3 using herr
  have hcard : (Finset.Ioc c₀ k).card ≤ observerErrors δ o q s (2 ^ k) := by
    refine Finset.card_le_card_of_injOn e (fun m hm => ?_) fun m hm m' hm' h => ?_
    · have hm' := Finset.mem_Ioc.1 hm
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2
        ((he2 m hm).trans_le (Nat.pow_le_pow_right two_pos hm'.2)), he3 m hm⟩
    · by_contra hne
      have key : ∀ m ∈ Finset.Ioc c₀ k, ∀ m' ∈ Finset.Ioc c₀ k, m < m' → e m < e m' := by
        intro m hm m' hm' hlt
        exact (he2 m hm).trans_le
          ((Nat.pow_le_pow_right two_pos (by omega)).trans (he1 m' hm'))
      rcases Ne.lt_or_gt hne with hlt | hlt
      · exact absurd h (key m hm m' hm' hlt).ne
      · exact absurd h (key m' hm' m hm hlt).ne'
  rw [Nat.card_Ioc] at hcard
  omega

/-! ## Windows -/

private theorem sc_sparse_window (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f26 ∨ f = f82 ∨ f = f90 ∨ f = f126 ∨ f = f146 ∨ f = f154 ∨ f = f210)
    (x : FiniteConfiguration) (S : Finset ℤ) :
    sc_Sparse fun t => ∃ i ∈ S, ((finRule f hq)^[t] x) i ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun k => by simp⟩
  | insert a S _ ih =>
    refine sc_mono (fun t ht => ?_) (sc_or (sc_sparse_rule f hq hf x a) ih)
    rw [Finset.exists_mem_insert] at ht
    exact ht

/-- **A window is sparse** ([RuleSpace] §4): at the eight rules some cell of a fixed window differs
from zero at no more than `C * (k + 1)` of the first `2 ^ k` steps of the orbit of a finite
state. -/
theorem exists_card_window_ne_zero_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f26 ∨ f = f82 ∨ f = f90 ∨ f = f126 ∨ f = f146 ∨ f = f154 ∨ f = f210)
    (x : FiniteConfiguration) (a b : ℤ) :
    ∃ C, ∀ k : ℕ, ((Finset.range (2 ^ k)).filter fun t =>
      ∃ i ∈ Finset.Icc a b, ((finRule f hq)^[t] x) i ≠ 0).card ≤ C * (k + 1) :=
  sc_sparse_window f hq hf x (Finset.Icc a b)

/-- **A window is clear again and again** ([RuleSpace] §4): past every step there is one at which
the whole window reads zeros. -/
theorem exists_ge_iterate_window_eq_zero (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f26 ∨ f = f82 ∨ f = f90 ∨ f = f126 ∨ f = f146 ∨ f = f154 ∨ f = f210)
    (x : FiniteConfiguration) (a b : ℤ) (n : ℕ) :
    ∃ t, n ≤ t ∧ ∀ i, a ≤ i → i ≤ b → ((finRule f hq)^[t] x) i = 0 := by
  obtain ⟨C, hC⟩ := exists_card_window_ne_zero_le f hq hf x a b
  by_contra hcon
  set A := C + n + 2 with hA
  set k := 3 * A with hk
  have hsub : Finset.Ico n (2 ^ k) ⊆ (Finset.range (2 ^ k)).filter fun t =>
      ∃ i ∈ Finset.Icc a b, ((finRule f hq)^[t] x) i ≠ 0 := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ht.2, ?_⟩
    by_contra h
    refine hcon ⟨t, ht.1, fun i h1 h2 => ?_⟩
    by_contra h3
    exact h ⟨i, Finset.mem_Icc.2 ⟨h1, h2⟩, h3⟩
  have hle := (Finset.card_le_card hsub).trans (hC k)
  rw [Nat.card_Ico] at hle
  have hbig : C * (k + 1) + n < 2 ^ k := by
    have h1 : (A + 1) ^ 3 ≤ 2 ^ k := by
      rw [hk, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) 3
    have h2 : C * (k + 1) + n ≤ A * (k + 1) + A := by
      refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) ?_ <;> omega
    have h3 : A * (k + 1) + A < (A + 1) ^ 3 := by
      have e : (A + 1) ^ 3 = A * A * A + (A * (k + 1) + A) + (A + 1) := by rw [hk]; ring
      omega
    omega
  omega

/-- **The eight rules clear windows** ([RuleSpace] §4): the cells of any finite state on an
interval belong to a finite state, that state itself, whose orbit reads zeros there. -/
theorem clearsWindows_of_sparse_columns (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f26 ∨ f = f82 ∨ f = f90 ∨ f = f126 ∨ f = f146 ∨ f = f154 ∨ f = f210) :
    LocalRule.ClearsWindows f hq := by
  intro a b x
  obtain ⟨t, _, ht⟩ := exists_ge_iterate_window_eq_zero f hq hf x a b 0
  exact ⟨x, fun _ _ _ => rfl, t, ht⟩

/-! ## Guards of the list of rules, and rule `154` against spaced states -/

/-- Rule `150` is not on the list: the column of its single cell is `1` for ever
([RuleSpace] §4). -/
theorem observedColumn_f150_single_zero_eq_one (t : ℕ) :
    observedColumn (finRule f150 hq150) (Finsupp.single 0 1) 0 t = 1 := by
  have main : ∀ t, (∀ i, (finRule f150 hq150)^[t] (Finsupp.single 0 1) (-i)
        = (finRule f150 hq150)^[t] (Finsupp.single 0 1) i) ∧
      (finRule f150 hq150)^[t] (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 0 = 1 := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun i => ?_, by simp⟩
      simp only [Function.iterate_zero, id_eq, Finsupp.single_apply]
      exact if_congr (by omega) rfl rfl
    | succ t ih =>
      obtain ⟨hsym, h0⟩ := ih
      simp only [Function.iterate_succ_apply', finRule_apply]
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := hsym (i + 1)
        have h2 := hsym (i - 1)
        rw [show -(i + 1) = -i - 1 by ring] at h1
        rw [show -(i - 1) = -i + 1 by ring] at h2
        rw [h1, h2, hsym i]
        have key : ∀ a b c : ZMod 2, f150 a b c = f150 c b a := by unfold f150; decide
        exact key _ _ _
      · have h1 := hsym 1
        rw [zero_sub, zero_add, h1, h0]
        have key : ∀ a : ZMod 2, f150 a 1 a = 1 := by unfold f150; decide
        exact key _
  exact (main t).2

/-- Rule `218` is not on the list: from two adjacent cells the column of either is `1` for ever
([RuleSpace] §4). -/
theorem observedColumn_f218_pair_zero_eq_one (t : ℕ) :
    observedColumn (finRule f218 hq218) (Finsupp.single 0 1 + Finsupp.single 1 1) 0 t = 1 := by
  have hr : ∀ a : ZMod 2, f218 a 1 1 = 1 := by unfold f218; decide
  have hl : ∀ a : ZMod 2, f218 1 1 a = 1 := by unfold f218; decide
  set s : FiniteConfiguration := Finsupp.single 0 1 + Finsupp.single 1 1 with hs
  have main : ∀ t, (finRule f218 hq218)^[t] s 0 = 1 ∧ (finRule f218 hq218)^[t] s 1 = 1 := by
    intro t
    induction t with
    | zero => simp [hs]
    | succ t ih =>
      simp only [Function.iterate_succ_apply', finRule_apply]
      rw [zero_add, sub_self, ih.1, ih.2]
      exact ⟨hr _, hl _⟩
  exact (main t).1

private theorem sc_f154_eq_f26 (t : FiniteConfiguration) (ht : PhaseSpaced t) :
    finRule f154 hq154 t = finRule f26 hq26 t := by
  ext i
  rw [finRule_apply, finRule_apply]
  have key : ∀ a b c : ZMod 2, (a ≠ 0 → b ≠ 0 → c = 0) → f154 a b c = f26 a b c := by
    unfold f154 f26
    decide
  refine key _ _ _ fun ha hb => ?_
  have h := ht (i - 1) (by rwa [sub_add_cancel]) (leftPhase_of_ne ha)
  rwa [show i - 1 + 2 = i + 1 by ring] at h

private theorem sc_iterate_f154_eq_f26 (s : FiniteConfiguration) (hs : PhaseSpaced s) (m : ℕ) :
    (finRule f154 hq154)^[m] s = (finRule f26 hq26)^[m] s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    exact sc_f154_eq_f26 _ (phaseSpaced_iterate hs m)

/-- **Rule `154` holds a suffix of one parity from every spaced state** ([RuleSpace] §4): it
differs from rule `26` only at three adjacent set cells, which a spaced state of rule `26` never
holds. -/
theorem spacedHeld_f154 : LocalRule.SpacedHeld f154 hq154 := by
  intro s hs
  obtain ⟨q, hone, hheld⟩ := spacedHeld_f26 s hs
  refine ⟨q, hone, fun m i hi => ?_⟩
  rw [sc_iterate_f154_eq_f26 s (phaseSpaced_of_spaced hs) m, hheld m i hi,
    FiniteConfiguration.OneParity.iterate_eq_f90 f154 agreesOffAdjacent_f154 _ hone,
    FiniteConfiguration.OneParity.iterate_eq_f90 f26 agreesOffAdjacent_f26 _ hone]

/-- **Rule `154` does not reach a spaced state** from three adjacent cells ([RuleSpace] §4): at
step `n` the cells `-n`, `-n + 1` and `-n + 2` are set. -/
theorem not_reachesSpaced_f154 : ¬ LocalRule.ReachesSpaced f154 hq154 := by
  intro h
  set z : FiniteConfiguration :=
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 with hz
  have main : ∀ n : ℕ, (finRule f154 hq154)^[n] z (-n) = 1 ∧
      (finRule f154 hq154)^[n] z (-n + 1) = 1 ∧ (finRule f154 hq154)^[n] z (-n + 2) = 1 ∧
      ∀ i : ℤ, i < -n → (finRule f154 hq154)^[n] z i = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [hz], by simp [hz], by simp [hz], fun i hi => ?_⟩
      have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      have h2 : i ≠ 2 := by omega
      simp [hz, Ne.symm h0, Ne.symm h1, Ne.symm h2]
    | succ n ih =>
      obtain ⟨h0, h1, h2, hl⟩ := ih
      set y := (finRule f154 hq154)^[n] z with hy
      have e : ∀ i, (finRule f154 hq154)^[n + 1] z i = f154 (y (i - 1)) (y i) (y (i + 1)) := by
        intro i
        rw [Function.iterate_succ_apply', finRule_apply]
      have hf : ∀ a b c : ZMod 2, f154 a b c = a + c + a * b := fun _ _ _ => rfl
      refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
      · rw [e, hf, hl (-((n + 1 : ℕ) : ℤ) - 1) (by push_cast; omega),
          hl (-((n + 1 : ℕ) : ℤ)) (by push_cast; omega),
          show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, h0]
        decide
      · rw [e, hf, hl (-((n + 1 : ℕ) : ℤ) + 1 - 1) (by push_cast; omega),
          show -((n + 1 : ℕ) : ℤ) + 1 + 1 = -(n : ℤ) + 1 by push_cast; ring, h1,
          zero_mul, add_zero, zero_add]
      · rw [e, hf, show -((n + 1 : ℕ) : ℤ) + 2 - 1 = -(n : ℤ) by push_cast; ring,
          show -((n + 1 : ℕ) : ℤ) + 2 = -(n : ℤ) + 1 by push_cast; ring,
          show -(n : ℤ) + 1 + 1 = -(n : ℤ) + 2 by ring, h0, h1, h2]
        decide
      · rw [e, hf, hl (i - 1) (by push_cast at hi; omega),
          hl (i + 1) (by push_cast at hi; omega), zero_mul, add_zero, add_zero]
  obtain ⟨n, hn⟩ := h z
  obtain ⟨h0, h1, h2, -⟩ := main n
  have := hn (-n) (-n + 1) (by omega) (by rw [h0]; exact one_ne_zero)
    (by rw [h1]; exact one_ne_zero) ⟨0, by ring⟩ (fun m a b => by omega)
  rw [show -(n : ℤ) + 1 + 1 = -(n : ℤ) + 2 by ring, h2] at this
  exact one_ne_zero this

end ECA

set_option linter.style.longLine false in
/-- info: 'ECA.card_observedColumn_f90_ne_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_observedColumn_f90_ne_zero_le

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f90_single_one_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f90_single_one_ne_zero_iff

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_card_observedColumn_ne_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_card_observedColumn_ne_zero_le

set_option linter.style.longLine false in
/-- info: 'ECA.exists_card_observedColumn_ne_zero_le_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_card_observedColumn_ne_zero_le_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_observerErrors_observedColumn_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_observerErrors_observedColumn_zero_le

set_option linter.style.longLine false in
/-- info: 'ECA.exists_card_observedColumn_f218_le_or_eventuallyPeriodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_card_observedColumn_f218_le_or_eventuallyPeriodic

set_option linter.style.longLine false in
/-- info: 'ECA.le_observerErrors_observedColumn_f90_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.le_observerErrors_observedColumn_f90_single_one

set_option linter.style.longLine false in
/-- info: 'ECA.exists_card_window_ne_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_card_window_ne_zero_le

set_option linter.style.longLine false in
/-- info: 'ECA.exists_ge_iterate_window_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_ge_iterate_window_eq_zero

set_option linter.style.longLine false in
/-- info: 'ECA.clearsWindows_of_sparse_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.clearsWindows_of_sparse_columns

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f150_single_zero_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f150_single_zero_eq_one

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f218_pair_zero_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f218_pair_zero_eq_one

/-- info: 'ECA.spacedHeld_f154' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.spacedHeld_f154

/-- info: 'ECA.not_reachesSpaced_f154' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_reachesSpaced_f154

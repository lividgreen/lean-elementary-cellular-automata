module

public import Batteries.Tactic.OpenPrivate
public import ECA.ReproductionArrival
import all ECA.ReproductionArrival
public import ECA.Rule94Columns
public import ECA.Rule122Columns
public import ECA.NeverCreated
import Mathlib.Data.Finset.Interval

/-!
# Which starts come to reproduce a pattern, at rules `122` and `94`
([RuleSpace] §5 Proposition 5.59, Proposition 5.60)

Rules `94` and `122` reproduce exactly the nonzero translates of doubled patterns. At rule `122`
a finite configuration with two set cells at each end becomes, after at most half its diameter in
steps, a state whose orbit is that of rule `126`, so some iterate is reproduced exactly when the
diameter is even and both ends read two set cells. At rule `94` a start arrives within one step
or never, and which starts arrive is read off the start in blocks of two cells.

## Main results

* `exists_iterate_f122_eq_f126` — from a start with two set cells at each end, rule `122` agrees
  with rule `126` from some step no later than half the diameter.
* `exists_reproduces_iterate_f122_iff` — some iterate is reproduced at rule `122` exactly when the
  diameter is even and both ends read two set cells.
* `ncard_reproduces_iterate_f122` — the number of such configurations on `n` cells.
* `finRule_f94_not_lone` — an image under rule `94` has no set cell between two clear pairs.
* `exists_reproduces_iterate_f94_iff`, `exists_reproduces_iterate_f94_iff_blocks` — at rule `94`
  a start comes to reproduce a pattern exactly when it or its image is one, and this is the case
  exactly when the start is a row of the blocks `00`, `11` and `1001` with no `11` next to a
  `1001`.
-/

open private ofCells ofCells_apply support_ofCells ncard_window width diam_ofCells width_eq
  width_shift card_filter_powerset_insert Ico_one_eq from ECA.ReproductionArrival

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

private theorem eq_one_of_ne_zero_two (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a
  decide

/-! ## Doubled states read in pairs -/

private theorem translate_apply_at (s : FiniteConfiguration) (c y : ℤ) :
    translate c s y = s (y - c) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective c) s (y - c)
  rwa [sub_add_cancel] at h

/-- A configuration with first set cell `p` is a translate of a doubled one exactly when its cells
come in equal pairs from `p`. -/
private theorem exists_translate_dbl_iff {y : FiniteConfiguration} {p : ℤ} (hp : y p ≠ 0)
    (hlo : ∀ i, i < p → y i = 0) :
    (∃ x c, y = translate c (dbl x)) ↔ ∀ k : ℤ, y (p + 2 * k) = y (p + 2 * k + 1) := by
  constructor
  · rintro ⟨x, c, rfl⟩ k
    simp only [translate_apply_at, dbl_apply] at hp hlo ⊢
    have he : (p - c) % 2 = 0 := by
      by_contra h
      apply hp
      have h1 := hlo (p - 1) (by omega)
      rwa [show (p - 1 - c) / 2 = (p - c) / 2 by omega] at h1
    congr 1
    omega
  · intro h
    have hfin : ∀ m : ℤ, y (p + 2 * m) ≠ 0 → m ∈ y.support.image (fun i => (i - p) / 2) := by
      intro m hm
      exact Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hm, by omega⟩
    refine ⟨Finsupp.onFinset _ (fun m => y (p + 2 * m)) hfin, p, ?_⟩
    ext i
    rw [translate_apply_at, dbl_apply, Finsupp.onFinset_apply]
    rcases Int.emod_two_eq_zero_or_one (i - p) with hi | hi
    · congr 1
      omega
    · have e : i = p + 2 * ((i - p) / 2) + 1 := by omega
      rw [h]
      exact congrArg y e

private theorem reproduces_f122_iff_pairs {y : FiniteConfiguration} {p : ℤ} (hp : y p ≠ 0)
    (hlo : ∀ i, i < p → y i = 0) :
    Reproduces (finRule f122 hq122) y ↔ ∀ k : ℤ, y (p + 2 * k) = y (p + 2 * k + 1) := by
  rw [reproduces_iff_dbl_f122, exists_translate_dbl_iff hp hlo]
  refine ⟨fun h => h.2, fun h => ⟨fun h0 => hp ?_, h⟩⟩
  rw [h0]
  rfl

private theorem reproduces_f94_iff_pairs {y : FiniteConfiguration} {p : ℤ} (hp : y p ≠ 0)
    (hlo : ∀ i, i < p → y i = 0) :
    Reproduces (finRule f94 hq94) y ↔ ∀ k : ℤ, y (p + 2 * k) = y (p + 2 * k + 1) := by
  rw [reproduces_iff_dbl_f94, exists_translate_dbl_iff hp hlo]
  refine ⟨fun h => h.2, fun h => ⟨fun h0 => hp ?_, h⟩⟩
  rw [h0]
  rfl

/-! ## Rule `122` becomes rule `126` -/

/-- A set cell with both neighbours clear. -/
private def Lone (x : FiniteConfiguration) (i : ℤ) : Prop :=
  x (i - 1) = 0 ∧ x i ≠ 0 ∧ x (i + 1) = 0

private theorem not_lone_finRule_f126 (x : FiniteConfiguration) (i : ℤ) :
    ¬ Lone (finRule f126 hq126 x) i := by
  unfold Lone
  simp only [finRule_apply]
  rw [show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring,
    show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring]
  generalize x (i - 2) = a
  generalize x (i - 1) = b
  generalize x i = c
  generalize x (i + 1) = d
  generalize x (i + 2) = e
  revert a b c d e
  decide

private theorem f122_eq_f126_of_not_010 : ∀ a b c : ZMod 2, ¬ (a = 0 ∧ b ≠ 0 ∧ c = 0) →
    f122 a b c = f126 a b c := by
  decide

private theorem finRule_f122_eq_of_not_lone {x : FiniteConfiguration} (h : ∀ i, ¬ Lone x i) :
    finRule f122 hq122 x = finRule f126 hq126 x := by
  ext i
  rw [finRule_apply, finRule_apply]
  exact f122_eq_f126_of_not_010 _ _ _ (h i)

private theorem iterate_f122_eq_of_not_lone {x : FiniteConfiguration} (h : ∀ i, ¬ Lone x i)
    (t : ℕ) : (finRule f122 hq122)^[t] x = (finRule f126 hq126)^[t] x ∧
      ∀ i, ¬ Lone ((finRule f126 hq126)^[t] x) i := by
  induction t with
  | zero => exact ⟨rfl, h⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨finRule_f122_eq_of_not_lone ih.2, not_lone_finRule_f126 _⟩

private theorem lone_of_lone_finRule_f122 (x : FiniteConfiguration) (i : ℤ)
    (h : Lone (finRule f122 hq122 x) i) : Lone x (i - 1) ∨ Lone x (i + 1) := by
  unfold Lone at h ⊢
  simp only [finRule_apply] at h
  rw [show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring,
    show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring] at *
  revert h
  generalize x (i - 2) = a
  generalize x (i - 1) = b
  generalize x i = c
  generalize x (i + 1) = d
  generalize x (i + 2) = e
  revert a b c d e
  decide

/-- A pair of set cells left of a lone cell moves right by one in a step. -/
private theorem left_pair_step {x : FiniteConfiguration} {i j q : ℤ}
    (hj : Lone x j) (hij : j = i - 1 ∨ j = i + 1) (hi : Lone (finRule f122 hq122 x) i)
    (hq : x q ≠ 0) (hq1 : x (q + 1) ≠ 0) (hqj : q + 1 < j) :
    ∃ q', q + 1 ≤ q' ∧ q' + 1 < i ∧ finRule f122 hq122 x q' ≠ 0 ∧
      finRule f122 hq122 x (q' + 1) ≠ 0 := by
  obtain ⟨hj0, hj1, hj2⟩ := hj
  set S := (Finset.Icc q (j - 2)).filter (fun m => x m ≠ 0 ∧ x (m + 1) ≠ 0) with hS
  have hne : S.Nonempty :=
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩, hq, hq1⟩⟩
  set m := S.max' hne with hm
  obtain ⟨hmI, hm0, hm1⟩ := Finset.mem_filter.mp (S.max'_mem hne)
  rw [← hm] at hmI hm0 hm1
  rw [Finset.mem_Icc] at hmI
  have h2 : x (m + 2) = 0 := by
    by_contra hc
    by_cases h : m + 2 = j
    · exact hc (by
        have : x (j - 1) = 0 := hj0
        rw [show j - 1 = m + 1 by omega] at this
        exact absurd this hm1)
    by_cases h' : m + 2 = j - 1
    · exact hc (h' ▸ hj0)
    have hmem : m + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm1, ?_⟩
      rwa [show m + 1 + 1 = m + 2 by ring]
    have := S.le_max' _ hmem
    omega
  have hmj : m + 2 ≠ j := fun h => hj1 (h ▸ h2)
  have hA : finRule f122 hq122 x (m + 1) ≠ 0 := by
    rw [finRule_apply, show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring, h2,
      eq_one_of_ne_zero_two _ hm0, eq_one_of_ne_zero_two _ hm1]
    decide
  have hB : finRule f122 hq122 x (m + 2) ≠ 0 := by
    rw [finRule_apply, show m + 2 - 1 = m + 1 by ring, h2, eq_one_of_ne_zero_two _ hm1]
    generalize x (m + 2 + 1) = c
    revert c
    decide
  have hmi : m + 2 ≠ i := fun h => hA (by
    have := hi.1
    rwa [show i - 1 = m + 1 by omega] at this)
  have hqm : q ≤ m := hmI.1
  refine ⟨m + 1, by omega, by omega, hA, ?_⟩
  rwa [show m + 1 + 1 = m + 2 by ring]

/-- A pair of set cells right of a lone cell moves left by one in a step. -/
private theorem right_pair_step {x : FiniteConfiguration} {i j r : ℤ}
    (hj : Lone x j) (hij : j = i - 1 ∨ j = i + 1) (hi : Lone (finRule f122 hq122 x) i)
    (hr : x r ≠ 0) (hr1 : x (r + 1) ≠ 0) (hrj : j < r) :
    ∃ r', r' ≤ r - 1 ∧ i < r' ∧ finRule f122 hq122 x r' ≠ 0 ∧
      finRule f122 hq122 x (r' + 1) ≠ 0 := by
  obtain ⟨hj0, hj1, hj2⟩ := hj
  set S := (Finset.Icc (j + 1) r).filter (fun m => x m ≠ 0 ∧ x (m + 1) ≠ 0) with hS
  have hne : S.Nonempty :=
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩, hr, hr1⟩⟩
  set m := S.min' hne with hm
  obtain ⟨hmI, hm0, hm1⟩ := Finset.mem_filter.mp (S.min'_mem hne)
  rw [← hm] at hmI hm0 hm1
  rw [Finset.mem_Icc] at hmI
  have h2 : x (m - 1) = 0 := by
    by_contra hc
    by_cases h : m - 1 = j
    · exact hm0 (by rw [show m = j + 1 by omega]; exact hj2)
    by_cases h' : m - 1 = j + 1
    · exact hc (h' ▸ hj2)
    have hmem : m - 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc, ?_⟩
      rwa [sub_add_cancel]
    have := S.min'_le _ hmem
    omega
  have hmj : m - 1 ≠ j := fun h => hj1 (h ▸ h2)
  have hA : finRule f122 hq122 x m ≠ 0 := by
    rw [finRule_apply, h2, eq_one_of_ne_zero_two _ hm0, eq_one_of_ne_zero_two _ hm1]
    decide
  have hB : finRule f122 hq122 x (m - 1) ≠ 0 := by
    rw [finRule_apply, sub_add_cancel, h2, eq_one_of_ne_zero_two _ hm0]
    generalize x (m - 1 - 1) = c
    revert c
    decide
  have hmi : m - 1 ≠ i := fun h => hA (by
    have := hi.2.2
    rwa [show i + 1 = m by omega] at this)
  have hmr : m ≤ r := hmI.2
  refine ⟨m - 1, by omega, by omega, hB, ?_⟩
  rwa [sub_add_cancel]

/-- While a lone cell is alive at step `t`, a pair on its left has moved right by at least `t` and
a pair on its right has moved left by at least `t`. -/
private theorem pairs_of_lone_iterate (z : FiniteConfiguration) (a b : ℤ)
    (ha : z a ≠ 0) (hlo : ∀ i, i < a → z i = 0) (hb : z b ≠ 0) (hhi : ∀ i, b < i → z i = 0)
    (ha' : z (a + 1) ≠ 0) (hb' : z (b - 1) ≠ 0) (t : ℕ) :
    ∀ i, Lone ((finRule f122 hq122)^[t] z) i →
      (∃ q, a + t ≤ q ∧ q + 1 < i ∧ (finRule f122 hq122)^[t] z q ≠ 0 ∧
        (finRule f122 hq122)^[t] z (q + 1) ≠ 0) ∧
      (∃ r, r + 1 ≤ b - t ∧ i < r ∧ (finRule f122 hq122)^[t] z r ≠ 0 ∧
        (finRule f122 hq122)^[t] z (r + 1) ≠ 0) := by
  induction t with
  | zero =>
    intro i hi
    simp only [Function.iterate_zero_apply, Nat.cast_zero, add_zero, sub_zero] at hi ⊢
    obtain ⟨h0, h1, h2⟩ := hi
    have hai : a ≤ i := not_lt.mp fun h => h1 (hlo i h)
    have hib : i ≤ b := not_lt.mp fun h => h1 (hhi i h)
    have h3 : i ≠ a := fun h => ha' (h ▸ h2)
    have h4 : i ≠ a + 1 := fun h => ha (by
      rwa [h, add_sub_cancel_right] at h0)
    have h5 : i ≠ b := fun h => hb' (h ▸ h0)
    have h6 : i ≠ b - 1 := fun h => hb (by
      rwa [h, sub_add_cancel] at h2)
    refine ⟨⟨a, le_refl _, by omega, ha, ha'⟩, ⟨b - 1, by omega, by omega, hb', ?_⟩⟩
    rwa [sub_add_cancel]
  | succ t ih =>
    intro i hi
    rw [Function.iterate_succ_apply'] at hi ⊢
    set x := (finRule f122 hq122)^[t] z with hx
    have key : ∀ j, (j = i - 1 ∨ j = i + 1) → Lone x j →
        (∃ q, a + ((t + 1 : ℕ) : ℤ) ≤ q ∧ q + 1 < i ∧ finRule f122 hq122 x q ≠ 0 ∧
          finRule f122 hq122 x (q + 1) ≠ 0) ∧
        (∃ r, r + 1 ≤ b - ((t + 1 : ℕ) : ℤ) ∧ i < r ∧ finRule f122 hq122 x r ≠ 0 ∧
          finRule f122 hq122 x (r + 1) ≠ 0) := by
      intro j hij hj
      obtain ⟨⟨q, hqa, hqj, hq0, hq1⟩, ⟨r, hrb, hrj, hr0, hr1⟩⟩ := ih j hj
      obtain ⟨q', h1, h2, h3, h4⟩ := left_pair_step hj hij hi hq0 hq1 hqj
      obtain ⟨r', k1, k2, k3, k4⟩ := right_pair_step hj hij hi hr0 hr1 hrj
      exact ⟨⟨q', by push_cast; omega, h2, h3, h4⟩, ⟨r', by push_cast; omega, k2, k3, k4⟩⟩
    rcases lone_of_lone_finRule_f122 x i hi with h | h
    · exact key _ (Or.inl rfl) h
    · exact key _ (Or.inr rfl) h

private theorem diam_of_extremes {z : FiniteConfiguration} {a b : ℤ} (ha : z a ≠ 0)
    (hlo : ∀ i, i < a → z i = 0) (hb : z b ≠ 0) (hhi : ∀ i, b < i → z i = 0) :
    FiniteConfiguration.diam z = (b - a).toNat + 1 := by
  have hne : z.support.Nonempty := ⟨a, Finsupp.mem_support_iff.mpr ha⟩
  have h1 : z.support.min' hne = a :=
    le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr ha))
      (Finset.le_min' _ _ _ fun y hy => not_lt.mp fun h =>
        Finsupp.mem_support_iff.mp hy (hlo y h))
  have h2 : z.support.max' hne = b :=
    le_antisymm (Finset.max'_le _ _ _ fun y hy => not_lt.mp fun h =>
        Finsupp.mem_support_iff.mp hy (hhi y h))
      (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hb))
  unfold FiniteConfiguration.diam
  rw [dite_eq_left hne, h1, h2]

/-- **Rule `122` becomes rule `126`** ([RuleSpace] §5 Proposition 5.59): from a finite
configuration with two set cells at each end, after at most half its diameter in steps the orbit
under rule `122` is the orbit under rule `126` of the state reached. -/
theorem exists_iterate_f122_eq_f126 (z : FiniteConfiguration) (a b : ℤ)
    (ha : z a ≠ 0) (hlo : ∀ i, i < a → z i = 0) (hb : z b ≠ 0) (hhi : ∀ i, b < i → z i = 0)
    (ha' : z (a + 1) ≠ 0) (hb' : z (b - 1) ≠ 0) :
    ∃ T, 2 * T ≤ FiniteConfiguration.diam z ∧
      ∀ t, (finRule f122 hq122)^[t] ((finRule f122 hq122)^[T] z) =
        (finRule f126 hq126)^[t] ((finRule f122 hq122)^[T] z) := by
  have hd := diam_of_extremes ha hlo hb hhi
  refine ⟨FiniteConfiguration.diam z / 2, by omega,
    fun t => (iterate_f122_eq_of_not_lone (fun i hi => ?_) t).1⟩
  obtain ⟨⟨q, h1, h2, -⟩, ⟨r, h3, h4, -⟩⟩ :=
    pairs_of_lone_iterate z a b ha hlo hb hhi ha' hb' _ i hi
  omega

/-! ## The starts at rule `122` -/

/-- The left end of an orbit at rule `122`: the first set cell moves left by one a step, and an end
reading `1 0` stays so. -/
private theorem left_end_f122 (z : FiniteConfiguration) (a : ℤ) (ha : z a ≠ 0)
    (hlo : ∀ i, i < a → z i = 0) (t : ℕ) :
    (finRule f122 hq122)^[t] z (a - t) ≠ 0 ∧
      (∀ i, i < a - t → (finRule f122 hq122)^[t] z i = 0) ∧
      (z (a + 1) = 0 → (finRule f122 hq122)^[t] z (a - t + 1) = 0) := by
  induction t with
  | zero => simpa using ⟨ha, hlo⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set x := (finRule f122 hq122)^[t] z with hx
    have e : a - ((t + 1 : ℕ) : ℤ) = a - t - 1 := by push_cast; ring
    rw [Function.iterate_succ_apply', ← hx, e]
    refine ⟨?_, fun i hi => ?_, fun h => ?_⟩
    · rw [finRule_apply, sub_add_cancel, h2 (a - t - 1 - 1) (by omega),
        h2 (a - t - 1) (by omega), eq_one_of_ne_zero_two _ h1]
      decide
    · rw [finRule_apply, h2 (i - 1) (by omega), h2 i (by omega), h2 (i + 1) (by omega)]
      decide
    · rw [sub_add_cancel, finRule_apply, h2 (a - t - 1) (by omega), eq_one_of_ne_zero_two _ h1,
        h3 h]
      decide

private theorem right_end_f122 (z : FiniteConfiguration) (b : ℤ) (hb : z b ≠ 0)
    (hhi : ∀ i, b < i → z i = 0) (t : ℕ) :
    (finRule f122 hq122)^[t] z (b + t) ≠ 0 ∧
      (∀ i, b + t < i → (finRule f122 hq122)^[t] z i = 0) ∧
      (z (b - 1) = 0 → (finRule f122 hq122)^[t] z (b + t - 1) = 0) := by
  induction t with
  | zero => simpa using ⟨hb, hhi⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set x := (finRule f122 hq122)^[t] z with hx
    have e : b + ((t + 1 : ℕ) : ℤ) = b + t + 1 := by push_cast; ring
    rw [Function.iterate_succ_apply', ← hx, e]
    refine ⟨?_, fun i hi => ?_, fun h => ?_⟩
    · rw [finRule_apply, add_sub_cancel_right, h2 (b + t + 1 + 1) (by omega),
        h2 (b + t + 1) (by omega), eq_one_of_ne_zero_two _ h1]
      decide
    · rw [finRule_apply, h2 (i - 1) (by omega), h2 i (by omega), h2 (i + 1) (by omega)]
      decide
    · rw [add_sub_cancel_right, finRule_apply, h2 (b + t + 1) (by omega),
        eq_one_of_ne_zero_two _ h1, h3 h]
      decide

/-- **At rule `122` some iterate of a finite configuration is a reproduced pattern exactly when the
diameter is even and both ends read two set cells** ([RuleSpace] §5 Proposition 5.59). -/
theorem exists_reproduces_iterate_f122_iff (z : FiniteConfiguration) (a b : ℤ)
    (ha : z a ≠ 0) (hlo : ∀ i, i < a → z i = 0) (hb : z b ≠ 0) (hhi : ∀ i, b < i → z i = 0) :
    (∃ t, Reproduces (finRule f122 hq122) ((finRule f122 hq122)^[t] z)) ↔
      Even (FiniteConfiguration.diam z) ∧ z (a + 1) ≠ 0 ∧ z (b - 1) ≠ 0 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact ha rfl
  have hab : a ≤ b := not_lt.mp fun h => hb (hlo b h)
  have hd := diam_of_extremes ha hlo hb hhi
  have hdi : ∀ t, FiniteConfiguration.diam ((finRule f122 hq122)^[t] z) =
      FiniteConfiguration.diam z + 2 * t := fun t =>
    FiniteConfiguration.diam_iterate_finRule (hq := hq122) (by decide) (by decide) hz t
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨l1, l2, l3⟩ := left_end_f122 z a ha hlo t
    obtain ⟨r1, r2, r3⟩ := right_end_f122 z b hb hhi t
    have hpairs := (reproduces_f122_iff_pairs l1 l2).1 ht
    have hodd : (b - a) % 2 = 1 := by
      by_contra h
      have hk := hpairs ((b - a) / 2 + t)
      rw [show a - (t : ℤ) + 2 * ((b - a) / 2 + t) = b + t by omega,
        r2 (b + t + 1) (by omega)] at hk
      exact r1 hk
    refine ⟨by rw [hd, Nat.even_iff]; omega, fun h => ?_, fun h => ?_⟩
    · have hk := hpairs 0
      rw [mul_zero, add_zero, l3 h] at hk
      exact l1 hk
    · have hk := hpairs ((b - a) / 2 + t)
      rw [show a - (t : ℤ) + 2 * ((b - a) / 2 + t) = b + t - 1 by omega, sub_add_cancel,
        r3 h] at hk
      exact r1 hk.symm
  · rintro ⟨he, ha', hb'⟩
    obtain ⟨T, -, hT⟩ := exists_iterate_f122_eq_f126 z a b ha hlo hb hhi ha' hb'
    set y := (finRule f122 hq122)^[T] z with hy
    have hy0 : y ≠ 0 := by
      intro h
      apply (left_end_f122 z a ha hlo T).1
      rw [← hy, h]
      rfl
    have hye : Even (FiniteConfiguration.diam y) := by
      rw [hy, hdi]
      exact he.add (even_two_mul T)
    obtain ⟨t, ht⟩ := (exists_reproduces_iterate_f126_iff y).2 ⟨hy0, hye⟩
    refine ⟨t + T, ?_⟩
    rw [Function.iterate_add_apply, ← hy, hT t]
    rw [reproduces_iff_dbl_f122]
    exact (reproduces_iff_dbl_f126 _).1 ht

/-! ## The count at rule `122` -/

/-- The sets of cells whose configuration comes to reproduce a pattern. -/
private def Good122 (S : Finset ℤ) : Prop :=
  ∃ h : S.Nonempty, Even (width S) ∧ S.min' h + 1 ∈ S ∧ S.max' h - 1 ∈ S

private theorem good122_iff {S : Finset ℤ} {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (hlo : ∀ y ∈ S, a ≤ y) (hhi : ∀ y ∈ S, y ≤ b) :
    Good122 S ↔ Even (width S) ∧ a + 1 ∈ S ∧ b - 1 ∈ S := by
  have h : S.Nonempty := ⟨a, ha⟩
  have h1 : S.min' h = a := le_antisymm (S.min'_le a ha) (S.le_min' h a hlo)
  have h2 : S.max' h = b := le_antisymm (S.max'_le h b hhi) (S.le_max' b hb)
  unfold Good122
  rw [exists_prop_of_true h, h1, h2]

private theorem reproduces_ofCells_iff (S : Finset ℤ) :
    (∃ t, Reproduces (finRule f122 hq122) ((finRule f122 hq122)^[t] (ofCells S))) ↔
      Good122 S := by
  have hm : ∀ i, ofCells S i ≠ 0 ↔ i ∈ S := fun i => by
    rw [← Finsupp.mem_support_iff, support_ofCells]
  have h0 : ∀ i, i ∉ S → ofCells S i = 0 := fun i hi => by
    by_contra h
    exact hi ((hm i).1 h)
  by_cases hS : S.Nonempty
  · rw [exists_reproduces_iterate_f122_iff (ofCells S) (S.min' hS) (S.max' hS)
      ((hm _).2 (S.min'_mem hS)) (fun i hi => h0 i fun h => not_le.mpr hi (S.min'_le i h))
      ((hm _).2 (S.max'_mem hS)) (fun i hi => h0 i fun h => not_le.mpr hi (S.le_max' i h)),
      good122_iff (S.min'_mem hS) (S.max'_mem hS) (fun y hy => S.min'_le y hy)
        (fun y hy => S.le_max' y hy), diam_ofCells, hm, hm]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hz : ofCells ∅ = 0 := by
      ext i
      simp [ofCells_apply]
    constructor
    · rintro ⟨t, ht⟩
      refine absurd ?_ ht.1
      rw [hz]
      exact Function.iterate_fixed (finRule_zero' f122 hq122) t
    · rintro ⟨h, -⟩
      exact absurd h Finset.not_nonempty_empty

private theorem good122_shift (S : Finset ℤ) : Good122 (S.image (· + 1)) ↔ Good122 S := by
  by_cases h : S.Nonempty
  · have hmem : ∀ y, y + 1 ∈ S.image (· + 1) ↔ y ∈ S := fun y =>
      (add_left_injective (1 : ℤ)).mem_finset_image
    rw [good122_iff (S := S) (S.min'_mem h) (S.max'_mem h) (fun y hy => S.min'_le y hy)
      (fun y hy => S.le_max' y hy),
      good122_iff (a := S.min' h + 1) (b := S.max' h + 1) (S := S.image (· + 1))
        ((hmem _).2 (S.min'_mem h)) ((hmem _).2 (S.max'_mem h)), width_shift]
    · rw [hmem, show S.max' h + 1 - 1 = (S.max' h - 1) + 1 by ring, hmem]
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have := S.min'_le w hw
      omega
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have := S.le_max' w hw
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.image_empty]

open Classical in
/-- The number of good sets of cells of `[0, n]` that hold `0`. -/
private noncomputable def firstGood (n : ℕ) : ℕ :=
  ((Finset.Ico 1 ((n : ℤ) + 1)).powerset.filter fun T => Good122 (insert 0 T)).card

open Classical in
/-- The number of good sets of cells of `[0, n)`. -/
private noncomputable def goodCount (n : ℕ) : ℕ :=
  ((Finset.Ico 0 (n : ℤ)).powerset.filter fun S => Good122 S).card

private theorem goodCount_succ (n : ℕ) : goodCount (n + 1) = goodCount n + firstGood n := by
  classical
  have e : Finset.Ico 0 (((n + 1 : ℕ)) : ℤ) = insert 0 (Finset.Ico 1 ((n : ℤ) + 1)) := by
    ext y
    simp only [Finset.mem_Ico, Finset.mem_insert]
    push_cast
    omega
  unfold goodCount firstGood
  rw [e, card_filter_powerset_insert (by simp)]
  congr 1
  rw [Ico_one_eq, Finset.powerset_image, Finset.filter_image, Finset.card_image_of_injective]
  · simp only [good122_shift]
  · exact Finset.image_injective (add_left_injective 1)

private theorem firstGood_succ (n : ℕ) :
    firstGood (n + 1) = firstGood n +
      if n % 2 = 0 then (if n = 0 then 1 else 2 ^ (n - 2)) else 0 := by
  classical
  have e : Finset.Ico 1 ((((n + 1 : ℕ)) : ℤ) + 1) =
      insert ((n : ℤ) + 1) (Finset.Ico 1 ((n : ℤ) + 1)) := by
    ext y
    simp only [Finset.mem_Ico, Finset.mem_insert]
    push_cast
    omega
  unfold firstGood
  rw [e, card_filter_powerset_insert (by simp)]
  congr 1
  have hw : ∀ T ∈ (Finset.Ico 1 ((n : ℤ) + 1)).powerset,
      (Good122 (insert 0 (insert ((n : ℤ) + 1) T)) ↔
        n % 2 = 0 ∧ (n ≠ 0 → {1, (n : ℤ)} ⊆ T)) := by
    intro T hT
    have hT' : ∀ y ∈ T, 1 ≤ y ∧ y < (n : ℤ) + 1 := fun y hy =>
      Finset.mem_Ico.mp (Finset.mem_powerset.mp hT hy)
    have hlo : ∀ y ∈ insert 0 (insert ((n : ℤ) + 1) T), (0 : ℤ) ≤ y := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      have := hT' y hy
      omega
    have hhi : ∀ y ∈ insert 0 (insert ((n : ℤ) + 1) T), y ≤ (n : ℤ) + 1 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      have := hT' y hy
      omega
    have h0 : (0 : ℤ) ∈ insert 0 (insert ((n : ℤ) + 1) T) := Finset.mem_insert_self _ _
    have h1 : (n : ℤ) + 1 ∈ insert 0 (insert ((n : ℤ) + 1) T) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [good122_iff h0 h1 hlo hhi, width_eq h0 h1 hlo hhi,
      show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega, zero_add, add_sub_cancel_right]
    have hev : Even (n + 1 + 1) ↔ n % 2 = 0 := by
      rw [Nat.even_iff]
      omega
    rw [hev]
    refine and_congr_right fun _ => ?_
    simp only [Finset.mem_insert, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨k1, k2⟩ hn
      constructor
      · rcases k1 with k | k | k
        · omega
        · omega
        · exact k
      · rcases k2 with k | k | k
        · omega
        · omega
        · exact k
    · intro k
      by_cases hn : n = 0
      · subst hn
        exact ⟨Or.inr (Or.inl (by simp)), Or.inl (by simp)⟩
      · exact ⟨Or.inr (Or.inr (k hn).1), Or.inr (Or.inr (k hn).2)⟩
  rw [Finset.filter_congr hw]
  split_ifs with hn hn0
  · subst hn0
    rw [Finset.filter_true_of_mem (fun _ _ => ⟨rfl, fun h => absurd rfl h⟩)]
    simp
  · have hsub : ({1, (n : ℤ)} : Finset ℤ) ⊆ Finset.Ico 1 ((n : ℤ) + 1) := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Ico]
      omega
    have e2 : ((Finset.Ico 1 ((n : ℤ) + 1)).powerset.filter
        fun T => n % 2 = 0 ∧ (n ≠ 0 → {1, (n : ℤ)} ⊆ T)) =
        Finset.Icc {1, (n : ℤ)} (Finset.Ico 1 ((n : ℤ) + 1)) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
      exact ⟨fun h => ⟨h.2.2 hn0, h.1⟩, fun h => ⟨h.2, hn, fun _ => h.1⟩⟩
    have h2 : ({1, (n : ℤ)} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
    rw [e2, Finset.card_Icc_finset hsub, h2, Int.card_Ico]
    congr 1
    omega
  · rw [Finset.filter_false_of_mem (fun _ _ h => hn h.1), Finset.card_empty]

private theorem three_mul_firstGood (n : ℕ) : 3 * firstGood (n + 1) = 4 ^ (n / 2) + 2 := by
  induction n with
  | zero =>
    have h0 : firstGood 0 = 0 := by
      classical
      unfold firstGood
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hT
      have : T = ∅ := by simpa using hT
      subst this
      rw [good122_iff (a := 0) (b := 0) (by simp) (by simp) (by simp) (by simp)]
      simp
    rw [firstGood_succ, h0]
    simp
  | succ n ih =>
    rw [firstGood_succ]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [ite_eq_right (by omega), add_zero, ih, show (2 * m + 1) / 2 = 2 * m / 2 by omega]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), mul_add, ih,
        show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show 2 * m + 1 + 1 - 2 = 2 * m by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num,
        pow_succ 4 m]
      ring

private theorem goodCount_one : goodCount 1 = 0 := by
  classical
  unfold goodCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS h
  obtain ⟨hne, -, h1, -⟩ := h
  have hsub := Finset.mem_powerset.mp hS
  have k1 := Finset.mem_Ico.mp (hsub h1)
  have k2 := Finset.mem_Ico.mp (hsub (S.min'_mem hne))
  push_cast at k1 k2
  omega

private theorem thirtysix_mul_goodCount (n : ℕ) :
    36 * goodCount (n + 1) + 32 = (5 - (n + 1) % 2) * 2 ^ (n + 1) + 24 * (n + 1) := by
  induction n with
  | zero =>
    rw [goodCount_one]
    norm_num
  | succ n ih =>
    have hf := three_mul_firstGood n
    rw [goodCount_succ (n + 1)]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 2 * m / 2 = m by omega] at hf
      rw [show (2 * m + 1) % 2 = 1 by omega, pow_succ, pow_mul,
        show (2 : ℕ) ^ 2 = 4 by norm_num] at ih
      rw [show (2 * m + 1 + 1) % 2 = 0 by omega, pow_succ, pow_succ, pow_mul,
        show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega
    · rw [show (2 * m + 1) / 2 = m by omega] at hf
      rw [show (2 * m + 1 + 1) % 2 = 0 by omega, pow_succ, pow_succ, pow_mul,
        show (2 : ℕ) ^ 2 = 4 by norm_num] at ih
      rw [show (2 * m + 1 + 1 + 1) % 2 = 1 by omega, pow_succ, pow_succ, pow_succ, pow_mul,
        show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega

/-- **The number of configurations on `n ≥ 1` cells that come to reproduce a pattern at rule
`122`**, `N`, satisfies `36 N + 32 = (5 - n % 2) 2 ^ n + 24 n` ([RuleSpace] §5 Proposition 5.59). -/
theorem ncard_reproduces_iterate_f122 (n : ℕ) (hn : 1 ≤ n) :
    36 * {z : FiniteConfiguration | z.support ⊆ Finset.Ico 0 (n : ℤ) ∧
        ∃ t, Reproduces (finRule f122 hq122) ((finRule f122 hq122)^[t] z)}.ncard + 32 =
      (5 - n % 2) * 2 ^ n + 24 * n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [ncard_window _ _ Good122 reproduces_ofCells_iff]
  have h := thirtysix_mul_goodCount m
  unfold goodCount at h
  exact h

/-! ## Rule `94` -/

/-- **An image under rule `94` has no set cell between two clear pairs** ([RuleSpace] §5
Proposition 5.60). -/
theorem finRule_f94_not_lone (z : FiniteConfiguration) (i : ℤ) :
    ¬ (finRule f94 hq94 z (i - 2) = 0 ∧ finRule f94 hq94 z (i - 1) = 0 ∧
      finRule f94 hq94 z i ≠ 0 ∧ finRule f94 hq94 z (i + 1) = 0 ∧
      finRule f94 hq94 z (i + 2) = 0) := by
  simp only [finRule_apply]
  rw [show i - 2 - 1 = i - 3 by ring, show i - 2 + 1 = i - 1 by ring,
    show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring,
    show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring,
    show i + 2 - 1 = i + 1 by ring, show i + 2 + 1 = i + 3 by ring]
  generalize z (i - 3) = a
  generalize z (i - 2) = b
  generalize z (i - 1) = c
  generalize z i = d
  generalize z (i + 1) = e
  generalize z (i + 2) = g
  generalize z (i + 3) = h
  revert a b c d e g h
  decide

/-- The condition on two neighbouring blocks of two cells, `a b` and `c d`. -/
private def BlockOk (a b c d : ZMod 2) : Prop :=
  ((a ≠ 0 ∧ b = 0) ↔ (c = 0 ∧ d ≠ 0)) ∧ ¬ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d = 0) ∧
    ¬ (a = 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0)

private instance (a b c d : ZMod 2) : Decidable (BlockOk a b c d) := by
  unfold BlockOk
  infer_instance

private theorem f94_eq_iff_blockOk : ∀ a b c d : ZMod 2,
    f94 a b c = f94 b c d ↔ BlockOk a b c d := by
  decide

/-- The image of a configuration with first set cell `p` is a reproduced pattern exactly when every
two neighbouring blocks from `p` pass the block condition. -/
private theorem reproduces_f94_step_iff (z : FiniteConfiguration) (p : ℤ) (hp : z p ≠ 0)
    (hlo : ∀ i, i < p → z i = 0) :
    Reproduces (finRule f94 hq94) (finRule f94 hq94 z) ↔
      ∀ k : ℤ, BlockOk (z (p + 2 * k)) (z (p + 2 * k + 1)) (z (p + 2 * k + 2))
        (z (p + 2 * k + 3)) := by
  have hfirst : finRule f94 hq94 z (p - 1) ≠ 0 := by
    rw [finRule_apply, sub_add_cancel, hlo (p - 1 - 1) (by omega), hlo (p - 1) (by omega),
      eq_one_of_ne_zero_two _ hp]
    decide
  have hzero : ∀ i, i < p - 1 → finRule f94 hq94 z i = 0 := fun i hi => by
    rw [finRule_apply, hlo (i - 1) (by omega), hlo i (by omega), hlo (i + 1) (by omega)]
    exact hq94
  have key : ∀ k : ℤ, finRule f94 hq94 z (p - 1 + 2 * (k + 1)) =
      finRule f94 hq94 z (p - 1 + 2 * (k + 1) + 1) ↔
      BlockOk (z (p + 2 * k)) (z (p + 2 * k + 1)) (z (p + 2 * k + 2)) (z (p + 2 * k + 3)) := by
    intro k
    rw [finRule_apply, finRule_apply,
      show p - 1 + 2 * (k + 1) - 1 = p + 2 * k by ring,
      show p - 1 + 2 * (k + 1) = p + 2 * k + 1 by ring,
      show p + 2 * k + 1 + 1 = p + 2 * k + 2 by ring,
      show p + 2 * k + 2 - 1 = p + 2 * k + 1 by ring,
      show p + 2 * k + 2 + 1 = p + 2 * k + 3 by ring]
    exact f94_eq_iff_blockOk _ _ _ _
  rw [reproduces_f94_iff_pairs hfirst hzero]
  constructor
  · intro h k
    exact (key k).1 (h (k + 1))
  · intro h k
    have := (key (k - 1)).2 (h (k - 1))
    rwa [sub_add_cancel] at this

private theorem exists_first_cell {y : FiniteConfiguration} (hy : y ≠ 0) :
    ∃ p, y p ≠ 0 ∧ ∀ i, i < p → y i = 0 := by
  have hne : y.support.Nonempty := Finsupp.support_nonempty_iff.mpr hy
  exact ⟨y.support.min' hne, Finsupp.mem_support_iff.mp (y.support.min'_mem hne),
    fun i hi => Finsupp.notMem_support_iff.mp fun h => not_le.mpr hi (y.support.min'_le i h)⟩

/-- An image under rule `94` whose image is a reproduced pattern is one itself. -/
private theorem reproduces_f94_of_step (w : FiniteConfiguration)
    (h : Reproduces (finRule f94 hq94) (finRule f94 hq94 (finRule f94 hq94 w))) :
    Reproduces (finRule f94 hq94) (finRule f94 hq94 w) := by
  set y := finRule f94 hq94 w with hy
  have hy0 : y ≠ 0 := by
    intro h0
    apply h.1
    rw [h0]
    exact finRule_zero' f94 hq94
  obtain ⟨p, hp, hlo⟩ := exists_first_cell hy0
  have hb := (reproduces_f94_step_iff y p hp hlo).1 h
  rw [reproduces_f94_iff_pairs hp hlo]
  have main : ∀ n : ℕ, y (p + 2 * (n : ℤ)) = y (p + 2 * (n : ℤ) + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      -- the block before is equal
      have hprev : y (p + 2 * ((n : ℤ) - 1)) = y (p + 2 * ((n : ℤ) - 1) + 1) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [hlo _ (by omega), hlo _ (by omega)]
        · have := ih (n - 1) (by omega)
          rwa [show (((n - 1 : ℕ)) : ℤ) = (n : ℤ) - 1 by omega] at this
      by_contra hne
      have h1 := hb ((n : ℤ) - 1)
      have h2 := hb (n : ℤ)
      rw [show p + 2 * ((n : ℤ) - 1) + 2 = p + 2 * n by ring,
        show p + 2 * ((n : ℤ) - 1) + 3 = p + 2 * n + 1 by ring,
        ← hprev] at h1
      have h3 : ∀ a b c : ZMod 2, BlockOk a a b c → b ≠ c → a = 0 ∧ b ≠ 0 ∧ c = 0 := by decide
      obtain ⟨ha, hn0, hn1⟩ := h3 _ _ _ h1 hne
      have hn2 := h2.1.1 ⟨hn0, hn1⟩
      refine finRule_f94_not_lone w (p + 2 * n) ⟨?_, ?_, hn0, hn1, hn2.1⟩
      · rw [← hy, show p + 2 * (n : ℤ) - 2 = p + 2 * ((n : ℤ) - 1) by ring]
        exact ha
      · rw [← hy, show p + 2 * (n : ℤ) - 1 = p + 2 * ((n : ℤ) - 1) + 1 by ring, ← hprev]
        exact ha
  intro k
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact main n
  · rw [hlo _ (by omega), hlo _ (by omega)]

/-- **At rule `94` a start comes to reproduce a pattern within one step or never** ([RuleSpace]
§5 Proposition 5.60). -/
theorem exists_reproduces_iterate_f94_iff (z : FiniteConfiguration) :
    (∃ t, Reproduces (finRule f94 hq94) ((finRule f94 hq94)^[t] z)) ↔
      Reproduces (finRule f94 hq94) z ∨
        Reproduces (finRule f94 hq94) (finRule f94 hq94 z) := by
  constructor
  · rintro ⟨t, ht⟩
    induction t with
    | zero => exact Or.inl ht
    | succ t ih =>
      cases t with
      | zero => exact Or.inr ht
      | succ t =>
        apply ih
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at ht
        rw [Function.iterate_succ_apply']
        exact reproduces_f94_of_step _ ht
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- **The starts that come to reproduce a pattern at rule `94`, read off the start** ([RuleSpace]
§5 Proposition 5.60): read in blocks of two cells from its first set cell, the start is a row of
the blocks `00`, `11` and `1001`, no `11` standing next to a `1001`. -/
theorem exists_reproduces_iterate_f94_iff_blocks (z : FiniteConfiguration) (p : ℤ)
    (hp : z p ≠ 0) (hlo : ∀ i, i < p → z i = 0) :
    (∃ t, Reproduces (finRule f94 hq94) ((finRule f94 hq94)^[t] z)) ↔
      ∀ k : ℤ,
        ((z (p + 2 * k) ≠ 0 ∧ z (p + 2 * k + 1) = 0) ↔
          (z (p + 2 * k + 2) = 0 ∧ z (p + 2 * k + 3) ≠ 0)) ∧
        ¬ (z (p + 2 * k) ≠ 0 ∧ z (p + 2 * k + 1) ≠ 0 ∧
          z (p + 2 * k + 2) ≠ 0 ∧ z (p + 2 * k + 3) = 0) ∧
        ¬ (z (p + 2 * k) = 0 ∧ z (p + 2 * k + 1) ≠ 0 ∧
          z (p + 2 * k + 2) ≠ 0 ∧ z (p + 2 * k + 3) ≠ 0) := by
  change _ ↔ ∀ k : ℤ, BlockOk (z (p + 2 * k)) (z (p + 2 * k + 1)) (z (p + 2 * k + 2))
    (z (p + 2 * k + 3))
  rw [exists_reproduces_iterate_f94_iff, ← reproduces_f94_step_iff z p hp hlo]
  refine ⟨?_, Or.inr⟩
  rintro (h | h)
  · rw [reproduces_f94_step_iff z p hp hlo]
    have hpairs := (reproduces_f94_iff_pairs hp hlo).1 h
    intro k
    have h1 := hpairs k
    have h2 := hpairs (k + 1)
    rw [show p + 2 * (k + 1) = p + 2 * k + 2 by ring,
      show p + 2 * k + 2 + 1 = p + 2 * k + 3 by ring] at h2
    rw [← h1, ← h2]
    have h3 : ∀ a c : ZMod 2, BlockOk a a c c := by decide
    exact h3 _ _
  · exact h

/-! ## The hypotheses hold together -/

private theorem ofCells_ne_zero_iff (S : Finset ℤ) (i : ℤ) : ofCells S i ≠ 0 ↔ i ∈ S := by
  rw [← Finsupp.mem_support_iff, support_ofCells]

private theorem ofCells_eq_zero_of_notMem {S : Finset ℤ} {i : ℤ} (h : i ∉ S) :
    ofCells S i = 0 := by
  rw [ofCells_apply, ite_eq_right h]

/-- The start `11011011` on the cells `0, …, 7`, its hypotheses at the two statements about rule
`122`, and that it is not itself reproduced. -/
private theorem witness122 :
    ∃ (z : FiniteConfiguration) (a b : ℤ), z a ≠ 0 ∧ (∀ i, i < a → z i = 0) ∧ z b ≠ 0 ∧
      (∀ i, b < i → z i = 0) ∧ z (a + 1) ≠ 0 ∧ z (b - 1) ≠ 0 ∧
      ¬ Reproduces (finRule f122 hq122) z ∧ z ≠ 0 ∧ Even (FiniteConfiguration.diam z) := by
  set S : Finset ℤ := {0, 1, 3, 4, 6, 7} with hS
  have hm : ∀ i ∈ S, (0 : ℤ) ≤ i ∧ i ≤ 7 := by decide
  have ha : ofCells S 0 ≠ 0 := (ofCells_ne_zero_iff S 0).2 (by decide)
  have hb : ofCells S 7 ≠ 0 := (ofCells_ne_zero_iff S 7).2 (by decide)
  have hlo : ∀ i, i < 0 → ofCells S i = 0 := fun i hi =>
    ofCells_eq_zero_of_notMem fun h => by have := (hm i h).1; omega
  have hhi : ∀ i, 7 < i → ofCells S i = 0 := fun i hi =>
    ofCells_eq_zero_of_notMem fun h => by have := (hm i h).2; omega
  refine ⟨ofCells S, 0, 7, ha, hlo, hb, hhi, (ofCells_ne_zero_iff S _).2 (by decide),
    (ofCells_ne_zero_iff S _).2 (by decide), fun h => ?_, fun h => ha (by rw [h]; rfl), ?_⟩
  · have h1 := (reproduces_f122_iff_pairs ha hlo).1 h 1
    exact (ofCells_ne_zero_iff S 3).2 (by decide)
      (h1.symm.trans (ofCells_eq_zero_of_notMem (by decide)))
  · rw [diam_of_extremes ha hlo hb hhi]
    decide

/-- **The hypotheses of `exists_iterate_f122_eq_f126` hold together** at a start that is not itself
reproduced, `11011011` on the cells `0, …, 7`. -/
theorem exists_iterate_f122_eq_f126_nonvacuous :
    ∃ (z : FiniteConfiguration) (a b : ℤ), z a ≠ 0 ∧ (∀ i, i < a → z i = 0) ∧ z b ≠ 0 ∧
      (∀ i, b < i → z i = 0) ∧ z (a + 1) ≠ 0 ∧ z (b - 1) ≠ 0 ∧
      ¬ Reproduces (finRule f122 hq122) z ∧ z ≠ 0 := by
  obtain ⟨z, a, b, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := witness122
  exact ⟨z, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The hypotheses of `exists_reproduces_iterate_f122_iff` hold together** at a start that is not
itself reproduced and has a reproduced iterate. -/
theorem exists_reproduces_iterate_f122_iff_nonvacuous :
    ∃ (z : FiniteConfiguration) (a b : ℤ), z a ≠ 0 ∧ (∀ i, i < a → z i = 0) ∧ z b ≠ 0 ∧
      (∀ i, b < i → z i = 0) ∧ ¬ Reproduces (finRule f122 hq122) z ∧
      ∃ t, Reproduces (finRule f122 hq122) ((finRule f122 hq122)^[t] z) := by
  obtain ⟨z, a, b, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := witness122
  exact ⟨z, a, b, h1, h2, h3, h4, h7,
    (exists_reproduces_iterate_f122_iff z a b h1 h2 h3 h4).2 ⟨h9, h5, h6⟩⟩

/-- **The hypotheses of `exists_reproduces_iterate_f94_iff_blocks` hold together** at a start that
is not itself reproduced while its image is, `1001` on the cells `0, …, 3`. -/
theorem exists_reproduces_iterate_f94_iff_blocks_nonvacuous :
    ∃ (z : FiniteConfiguration) (p : ℤ), z p ≠ 0 ∧ (∀ i, i < p → z i = 0) ∧
      ¬ Reproduces (finRule f94 hq94) z ∧
      Reproduces (finRule f94 hq94) (finRule f94 hq94 z) := by
  set S : Finset ℤ := {0, 3} with hS
  have hm : ∀ i ∈ S, (0 : ℤ) ≤ i := by decide
  have h0 : ofCells S 0 ≠ 0 := (ofCells_ne_zero_iff S 0).2 (by decide)
  have hlo : ∀ i, i < 0 → ofCells S i = 0 := fun i hi =>
    ofCells_eq_zero_of_notMem fun h => by have := hm i h; omega
  refine ⟨ofCells S, 0, h0, hlo, fun h => ?_, ?_⟩
  · have h1 := (reproduces_f94_iff_pairs h0 hlo).1 h 0
    exact h0 (h1.trans (ofCells_eq_zero_of_notMem (by decide)))
  · rw [reproduces_f94_step_iff _ 0 h0 hlo]
    intro k
    have hc : ∀ i : ℤ, i ≠ 0 → i ≠ 3 → ofCells S i = 0 := fun i h1 h2 =>
      ofCells_eq_zero_of_notMem (by simp [hS, h1, h2])
    have h3 : ofCells S 3 = 1 := by rw [ofCells_apply, ite_eq_left (by decide)]
    have h00 : ofCells S 0 = 1 := by rw [ofCells_apply, ite_eq_left (by decide)]
    rcases (by omega : k < -1 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 1 < k) with h | rfl | rfl | rfl | h
    · rw [hc _ (by omega) (by omega), hc _ (by omega) (by omega), hc _ (by omega) (by omega),
        hc _ (by omega) (by omega)]
      decide
    · norm_num only
      rw [h00, hc (-2) (by omega) (by omega), hc (-1) (by omega) (by omega),
        hc 1 (by omega) (by omega)]
      decide
    · norm_num only
      rw [h00, h3, hc 1 (by omega) (by omega), hc 2 (by omega) (by omega)]
      decide
    · norm_num only
      rw [h3, hc 2 (by omega) (by omega), hc 4 (by omega) (by omega),
        hc 5 (by omega) (by omega)]
      decide
    · rw [hc _ (by omega) (by omega), hc _ (by omega) (by omega), hc _ (by omega) (by omega),
        hc _ (by omega) (by omega)]
      decide

end ECA

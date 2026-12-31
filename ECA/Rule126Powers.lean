module

public import ECA.Rule126Difference
public import ECA.Rule22TwoCells
public import ECA.LocalMargin
public import ECA.ObservedColumn
public import ECA.RationalRaySeeds
public import ECA.ReproductionBracket
public import ECA.StretchColumns
public import ECA.RationalRayRule90
public import ErgodicTheory.DrivenColumns
import all ECA.StretchColumns

/-!
# Rule `126` from the seed `10111` at every power of two, and the two columns it decides
([RuleSpace] §4, the section on columns, windows and rays)

At every step `2 ^ k` with `k ≥ 3`, rule `126` has carried the seed `10111` to two cells at
`-2 ^ k` and `-2 ^ k + 1`, a run of set cells from `-2 ^ k + 6` to `2 ^ k - 2` and four cells from
`2 ^ k + 1` to `2 ^ k + 4` (`iterate_f126_seed10111_two_pow`).
The proof runs through the difference map. One step of rule `102` carries rule `126` onto rule `18`
and is injective on finite configurations ([RuleSpace] §4 Proposition 4.9,
`semiconj_f102_f126_f18` and `finRule_f102_injective`), and it sends the frame at `2 ^ k` to two
triples of cells, one of each parity, `2 ^ k` to the left and to the right of the cell `0`. The
two triples are of one parity each, so until the step `2 ^ k - 4` rule `18` steps on their sum as
rule `90` does on each, the two supports staying more than `2` cells apart. Rule `90` at the step
`2 ^ k - 4` is the single cell's row at the cells congruent to `4` modulo `8`, which is read from
the doubling identity of rule `90` ([RuleSpace] §4 Proposition 4.2(iv)). The last four steps
meet the two triples across a window of sixteen cells, where a finite computation clears the
middle, and outside the window each triple goes on as rule `90` does, so after `2 ^ k` steps the
two triples stand `2 ^ (k + 1)` out.
A run of set cells turns clear inward at one cell a step (`iterate_f126_eq_zero_of_run`). Cell `0`
of the seed `10111` is then set at every step `2 ^ k` and clear on the next `2 ^ k - 6` steps, and
the seed `11101` is the seed `10111` reflected about the cell `2`, so its column at cell `0` is the
column of `10111` at cell `4`; neither column is eventually periodic
(`not_eventuallyPeriodic_observedColumn_f126_powers_census`).

## Main results

* `iterate_f126_seed10111_two_pow` — the state of rule `126` from the seed `10111` at the steps
  `2 ^ k`, `k ≥ 3`.
* `iterate_f126_eq_zero_of_run` and `iterate_f126_eq_zero_of_run_nonvacuous` — **a run of set
  cells turns clear inward.**
* `not_eventuallyPeriodic_observedColumn_f126_powers_census` — **the columns at cell `0` of the
  seeds `10111` and `11101` are not eventually periodic.**
-/

open private coe_iterate_listSeed coe_listSeed from ECA.StretchColumns

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## Rule `90` at the steps one short of four before a power of two -/

/-- (private) the row of rule `90` from a single cell at the step `2 ^ k - 4`, as a function. -/
private theorem iterate_f90_single_row (k : ℕ) (hk : 3 ≤ k) (i : ℤ) :
    ((finRule f90 hq90)^[2 ^ k - 4] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) i =
      if i % 8 = 4 ∧ -((2 : ℤ) ^ k - 4) ≤ i ∧ i ≤ (2 : ℤ) ^ k - 4 then 1 else 0 := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    have h : (2 ^ 3 - 4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h, iterate_two_pow_f90]
    simp only [Finsupp.single_apply]
    norm_num
    split_ifs <;> first | omega | rfl
  | succ k hk ih =>
    have hP : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have e : 2 ^ (k + 1) - 4 = 2 ^ k + (2 ^ k - 4) := by
      rw [pow_succ]; omega
    rw [e, f90_iterate_two_pow_add, ih, ih]
    have h8 : (2 : ℤ) ^ k % 8 = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      subst hm
      rw [pow_add]; norm_num
    have hP' : (8 : ℤ) ≤ 2 ^ k := by exact_mod_cast hP
    rw [pow_succ]
    split_ifs <;> first | omega | rfl

/-- (private) rule `90` is additive. -/
private theorem finRule_f90_add (x y : FiniteConfiguration) :
    finRule f90 hq90 (x + y) = finRule f90 hq90 x + finRule f90 hq90 y := by
  ext i
  simp only [finRule_apply, add_apply, f90]
  ring

private theorem iterate_f90_add_powers (t : ℕ) (x y : FiniteConfiguration) :
    (finRule f90 hq90)^[t] (x + y) = (finRule f90 hq90)^[t] x + (finRule f90 hq90)^[t] y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      finRule_f90_add, ih]

/-- (private) a single cell moved to `c` has the orbit of the single cell at `0`, moved. -/
private theorem iterate_f90_single_apply (t : ℕ) :
    ∀ (c j : ℤ), ((finRule f90 hq90)^[t] (Finsupp.single c (1 : ZMod 2))) j =
      ((finRule f90 hq90)^[t] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) (j - c) := by
  induction t with
  | zero =>
    intro c j
    simp only [Function.iterate_zero, id_eq, Finsupp.single_apply]
    split_ifs <;> first | omega | rfl
  | succ t ih =>
    intro c j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finRule_apply,
      finRule_apply, ih c (j - 1), ih c j, ih c (j + 1), show j - 1 - c = j - c - 1 by ring,
      show j + 1 - c = j - c + 1 by ring]

/-! ## The step before the last four -/

/-- (private) the three cells of one parity at the left. -/
private noncomputable def tripleA (k : ℕ) : FiniteConfiguration :=
  Finsupp.single (-2 ^ k - 1 : ℤ) 1 + Finsupp.single (-2 ^ k + 1 : ℤ) 1 +
    Finsupp.single (-2 ^ k + 5 : ℤ) 1

/-- (private) the three cells of the opposite parity at the right. -/
private noncomputable def tripleB (k : ℕ) : FiniteConfiguration :=
  Finsupp.single (2 ^ k - 2 : ℤ) 1 + Finsupp.single (2 ^ k : ℤ) 1 +
    Finsupp.single (2 ^ k + 4 : ℤ) 1

private theorem tripleA_apply (k : ℕ) (i : ℤ) :
    tripleA k i = (if i = -2 ^ k - 1 then 1 else 0) + (if i = -2 ^ k + 1 then 1 else 0) +
      (if i = -2 ^ k + 5 then 1 else 0) := by
  simp only [tripleA, add_apply, Finsupp.single_apply]

private theorem tripleB_apply (k : ℕ) (i : ℤ) :
    tripleB k i = (if i = 2 ^ k - 2 then 1 else 0) + (if i = 2 ^ k then 1 else 0) +
      (if i = 2 ^ k + 4 then 1 else 0) := by
  simp only [tripleB, add_apply, Finsupp.single_apply]

private theorem even_pow (k : ℕ) (hk : 1 ≤ k) : (2 : ℤ) ^ k % 2 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]; omega

private theorem pow_mod_eight (k : ℕ) (hk : 3 ≤ k) : (2 : ℤ) ^ k % 8 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rw [pow_add]; norm_num

private theorem eight_le_pow (k : ℕ) (hk : 3 ≤ k) : (8 : ℤ) ≤ 2 ^ k := by
  have : (2 : ℤ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  norm_num at this
  exact this

private theorem oneParity_of_parity (s : FiniteConfiguration) (p : ℤ)
    (h : ∀ i, s i ≠ 0 → i % 2 = p) : OneParity s := by
  intro i j hi hj
  have := h i hi
  have := h j hj
  rw [even_iff_two_dvd]
  omega

private theorem oneParity_tripleA (k : ℕ) (hk : 3 ≤ k) : OneParity (tripleA k) := by
  have h2 := even_pow k (by omega)
  refine oneParity_of_parity _ 1 fun i hi => ?_
  rw [tripleA_apply] at hi
  split_ifs at hi <;> first | omega | exact absurd rfl hi

private theorem oneParity_tripleB (k : ℕ) (hk : 3 ≤ k) : OneParity (tripleB k) := by
  have h2 := even_pow k (by omega)
  refine oneParity_of_parity _ 0 fun i hi => ?_
  rw [tripleB_apply] at hi
  split_ifs at hi <;> first | omega | exact absurd rfl hi

/-- (private) the row of rule `90` from a left cell at the step `2 ^ k - 4`. -/
private theorem iterate_f90_tripleA_apply (k : ℕ) (hk : 3 ≤ k) (j : ℤ) :
    ((finRule f90 hq90)^[2 ^ k - 4] (tripleA k)) j =
      (if (j + 2 ^ k + 1) % 8 = 4 ∧ -((2 : ℤ) ^ k - 4) ≤ j + 2 ^ k + 1 ∧
          j + 2 ^ k + 1 ≤ (2 : ℤ) ^ k - 4 then 1 else 0) +
      (if (j + 2 ^ k - 1) % 8 = 4 ∧ -((2 : ℤ) ^ k - 4) ≤ j + 2 ^ k - 1 ∧
          j + 2 ^ k - 1 ≤ (2 : ℤ) ^ k - 4 then 1 else 0) +
      (if (j + 2 ^ k - 5) % 8 = 4 ∧ -((2 : ℤ) ^ k - 4) ≤ j + 2 ^ k - 5 ∧
          j + 2 ^ k - 5 ≤ (2 : ℤ) ^ k - 4 then 1 else 0) := by
  rw [tripleA, iterate_f90_add_powers, iterate_f90_add_powers, add_apply, add_apply,
    iterate_f90_single_apply _ (-2 ^ k - 1) j, iterate_f90_single_apply _ (-2 ^ k + 1) j,
    iterate_f90_single_apply _ (-2 ^ k + 5) j, iterate_f90_single_row k hk (j - (-2 ^ k - 1)),
    iterate_f90_single_row k hk (j - (-2 ^ k + 1)), iterate_f90_single_row k hk (j - (-2 ^ k + 5)),
    show j - (-2 ^ k - 1) = j + 2 ^ k + 1 by ring, show j - (-2 ^ k + 1) = j + 2 ^ k - 1 by ring,
    show j - (-2 ^ k + 5) = j + 2 ^ k - 5 by ring]

private theorem iterate_f90_tripleB_apply (k : ℕ) (hk : 3 ≤ k) (j : ℤ) :
    ((finRule f90 hq90)^[2 ^ k - 4] (tripleB k)) j =
      (if (j - 2 ^ k + 2) % 8 = 4 ∧ -((2 : ℤ) ^ k - 4) ≤ j - 2 ^ k + 2 ∧
          j - 2 ^ k + 2 ≤ (2 : ℤ) ^ k - 4 then 1 else 0) +
      (if (j - 2 ^ k) % 8 = 4 ∧ -((2 : ℤ) ^ k - 4) ≤ j - 2 ^ k ∧
          j - 2 ^ k ≤ (2 : ℤ) ^ k - 4 then 1 else 0) +
      (if (j - 2 ^ k - 4) % 8 = 4 ∧ -((2 : ℤ) ^ k - 4) ≤ j - 2 ^ k - 4 ∧
          j - 2 ^ k - 4 ≤ (2 : ℤ) ^ k - 4 then 1 else 0) := by
  rw [tripleB, iterate_f90_add_powers, iterate_f90_add_powers, add_apply, add_apply,
    iterate_f90_single_apply _ (2 ^ k - 2) j, iterate_f90_single_apply _ (2 ^ k) j,
    iterate_f90_single_apply _ (2 ^ k + 4) j, iterate_f90_single_row k hk (j - (2 ^ k - 2)),
    iterate_f90_single_row k hk (j - 2 ^ k), iterate_f90_single_row k hk (j - (2 ^ k + 4)),
    show j - (2 ^ k - 2) = j - 2 ^ k + 2 by ring, show j - (2 ^ k + 4) = j - 2 ^ k - 4 by ring]

private theorem L_zero (k : ℕ) (hk : 3 ≤ k) (j : ℤ) (hj : 2 ≤ j) :
    ((finRule f90 hq90)^[2 ^ k - 4] (tripleA k)) j = 0 := by
  have := pow_mod_eight k hk
  have := eight_le_pow k hk
  rw [iterate_f90_tripleA_apply k hk]
  split_ifs <;> first | omega | rfl

private theorem L_window (k : ℕ) (hk : 3 ≤ k) (j : ℤ) (h1 : -6 ≤ j) (h2 : j ≤ 1) :
    ((finRule f90 hq90)^[2 ^ k - 4] (tripleA k)) j =
      if j = -5 ∨ j = -3 ∨ j = 1 then 1 else 0 := by
  have := pow_mod_eight k hk
  have := eight_le_pow k hk
  rw [iterate_f90_tripleA_apply k hk]
  split_ifs <;> first | omega | rfl

private theorem R_zero (k : ℕ) (hk : 3 ≤ k) (j : ℤ) (hj : j ≤ 1) :
    ((finRule f90 hq90)^[2 ^ k - 4] (tripleB k)) j = 0 := by
  have := pow_mod_eight k hk
  have := eight_le_pow k hk
  rw [iterate_f90_tripleB_apply k hk]
  split_ifs <;> first | omega | rfl

private theorem R_window (k : ℕ) (hk : 3 ≤ k) (j : ℤ) (h1 : 2 ≤ j) (h2 : j ≤ 9) :
    ((finRule f90 hq90)^[2 ^ k - 4] (tripleB k)) j =
      if j = 2 ∨ j = 4 ∨ j = 8 then 1 else 0 := by
  have := pow_mod_eight k hk
  have := eight_le_pow k hk
  rw [iterate_f90_tripleB_apply k hk]
  split_ifs <;> first | omega | rfl

/-! ## Four steps across the meeting of the two triples -/

/-- (private) rule `18` on a state of one parity is rule `90`. -/
private theorem iterate_f18_eq_f90 (s : FiniteConfiguration) (hs : OneParity s) (t : ℕ) :
    (finRule f18 hq18)^[t] s = (finRule f90 hq90)^[t] s :=
  FiniteConfiguration.OneParity.iterate_eq_f90 f18 agreesOffAdjacent_f18 s hs t

/-- (private) locality of the steps of a local rule on functions. -/
private theorem step_iterate_congr (f : LocalRule) (τ : ℕ) :
    ∀ (i : ℤ) (x y : ℤ → ZMod 2), (∀ j, i - τ ≤ j → j ≤ i + τ → x j = y j) →
      ((LocalRuleColumns.step f)^[τ] x) i = ((LocalRuleColumns.step f)^[τ] y) i := by
  induction τ with
  | zero => intro i x y h; simpa using h i (by simp) (by simp)
  | succ τ ih =>
    intro i x y h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [LocalRuleColumns.step]
    rw [ih (i - 1) x y (fun j hj1 hj2 => h j (by push_cast; omega) (by push_cast; omega)),
      ih i x y (fun j hj1 hj2 => h j (by push_cast; omega) (by push_cast; omega)),
      ih (i + 1) x y (fun j hj1 hj2 => h j (by push_cast; omega) (by push_cast; omega))]

/-- (private) the six cells the two orbits of rule `90` leave in the window about the meeting. -/
private def meetingWindow : ℤ → ZMod 2 :=
  fun i => if i = -5 ∨ i = -3 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8 then 1 else 0

/-- (private) four steps of rule `18` clear the middle of the window. -/
private theorem meetingWindow_clear (i : ℤ) (h1 : -2 ≤ i) (h2 : i ≤ 5) :
    ((LocalRuleColumns.step f18)^[4] meetingWindow) i = 0 := by
  interval_cases i <;> decide +kernel

private theorem tripleA_succ (k : ℕ) (i : ℤ) : tripleA (k + 1) i = tripleA k (i + 2 ^ k) := by
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [tripleA_apply, tripleA_apply, hpow]
  split_ifs <;> first | omega | rfl

private theorem tripleB_succ (k : ℕ) (i : ℤ) : tripleB (k + 1) i = tripleB k (i - 2 ^ k) := by
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [tripleB_apply, tripleB_apply, hpow]
  split_ifs <;> first | omega | rfl

private theorem tripleA_eq_zero (k : ℕ) (i : ℤ) (h : -2 ^ k + 5 < i) : tripleA k i = 0 := by
  rw [tripleA_apply]
  split_ifs <;> first | omega | rfl

private theorem tripleA_eq_zero' (k : ℕ) (i : ℤ) (h : i < -2 ^ k - 1) : tripleA k i = 0 := by
  rw [tripleA_apply]
  split_ifs <;> first | omega | rfl

private theorem tripleB_eq_zero (k : ℕ) (i : ℤ) (h : i < 2 ^ k - 2) : tripleB k i = 0 := by
  rw [tripleB_apply]
  split_ifs <;> first | omega | rfl

private theorem tripleB_eq_zero' (k : ℕ) (i : ℤ) (h : 2 ^ k + 4 < i) : tripleB k i = 0 := by
  rw [tripleB_apply]
  split_ifs <;> first | omega | rfl

/-- (private) `2 ^ k - 4` as an integer. -/
private theorem cast_pow_sub_four (k : ℕ) (hk : 3 ≤ k) :
    (((2 ^ k - 4 : ℕ)) : ℤ) = 2 ^ k - 4 := by
  have h : 4 ≤ 2 ^ k := by
    calc 4 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.cast_sub h]
  norm_num

/-- (private) **`2 ^ k` steps of rule `18` carry the two triples to the two triples one power
further out**: the two orbits of rule `90` agree with rule `18` until the step `2 ^ k - 4`, and
the last four steps clear the cells they leave in the middle. -/
private theorem iterate_f18_two_pow_triples (k : ℕ) (hk : 3 ≤ k) :
    (finRule f18 hq18)^[2 ^ k] (tripleA k + tripleB k) = tripleA (k + 1) + tripleB (k + 1) := by
  have h8 := pow_mod_eight k hk
  have hP := eight_le_pow k hk
  have hc := cast_pow_sub_four k hk
  have hP4 : 4 ≤ 2 ^ k := by
    calc 4 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have e : 2 ^ k = 4 + (2 ^ k - 4) := by omega
  have hsplit : (finRule f18 hq18)^[2 ^ k] (tripleA k + tripleB k) =
      (finRule f18 hq18)^[4] ((finRule f18 hq18)^[2 ^ k - 4] (tripleA k + tripleB k)) := by
    rw [← Function.iterate_add_apply, ← e]
  have hsep : ∀ i j, tripleA k i ≠ 0 → tripleB k j ≠ 0 → i + 2 * ((2 ^ k - 4 : ℕ) : ℤ) < j := by
    intro i j hi hj
    rw [tripleA_apply] at hi
    rw [tripleB_apply] at hj
    rw [hc]
    split_ifs at hi hj <;> first | omega | exact absurd rfl hi | exact absurd rfl hj
  have hX : (finRule f18 hq18)^[2 ^ k - 4] (tripleA k + tripleB k) =
      (finRule f90 hq90)^[2 ^ k - 4] (tripleA k) + (finRule f90 hq90)^[2 ^ k - 4] (tripleB k) := by
    rw [iterate_finRule_add_of_separated f18 hq18 _ _ _ hsep,
      iterate_f18_eq_f90 _ (oneParity_tripleA k hk), iterate_f18_eq_f90 _ (oneParity_tripleB k hk)]
  rw [hsplit, hX]
  have hLpar := oneParity_iterate_finRule_f90 _ (oneParity_tripleA k hk) (2 ^ k - 4)
  have hRpar := oneParity_iterate_finRule_f90 _ (oneParity_tripleB k hk) (2 ^ k - 4)
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  ext i
  rw [add_apply]
  by_cases hl : i ≤ -3
  · have h1 : ((finRule f18 hq18)^[4] ((finRule f90 hq90)^[2 ^ k - 4] (tripleA k) +
        (finRule f90 hq90)^[2 ^ k - 4] (tripleB k))) i =
        ((finRule f18 hq18)^[4] ((finRule f90 hq90)^[2 ^ k - 4] (tripleA k))) i := by
      refine LocalRule.finRule_iterate_apply_congr f18 hq18 4 i _ _ (fun j hj1 hj2 => ?_)
      rw [add_apply, R_zero k hk j (by push_cast at hj2; omega), add_zero]
    rw [h1, iterate_f18_eq_f90 _ hLpar, ← Function.iterate_add_apply, ← e,
      iterate_two_pow_f90, tripleA_eq_zero' k (i - 2 ^ k) (by omega), zero_add, tripleA_succ,
      tripleB_eq_zero (k + 1) i (by rw [hpow]; omega), add_zero]
  by_cases hr : 6 ≤ i
  · have h1 : ((finRule f18 hq18)^[4] ((finRule f90 hq90)^[2 ^ k - 4] (tripleA k) +
        (finRule f90 hq90)^[2 ^ k - 4] (tripleB k))) i =
        ((finRule f18 hq18)^[4] ((finRule f90 hq90)^[2 ^ k - 4] (tripleB k))) i := by
      refine LocalRule.finRule_iterate_apply_congr f18 hq18 4 i _ _ (fun j hj1 hj2 => ?_)
      rw [add_apply, L_zero k hk j (by push_cast at hj1; omega), zero_add]
    rw [h1, iterate_f18_eq_f90 _ hRpar, ← Function.iterate_add_apply, ← e,
      iterate_two_pow_f90, tripleB_eq_zero' k (i + 2 ^ k) (by omega), add_zero, tripleB_succ,
      tripleA_eq_zero (k + 1) i (by rw [hpow]; omega), zero_add]
  · have h1 : ((finRule f18 hq18)^[4] ((finRule f90 hq90)^[2 ^ k - 4] (tripleA k) +
        (finRule f90 hq90)^[2 ^ k - 4] (tripleB k))) i =
        ((LocalRuleColumns.step f18)^[4] meetingWindow) i := by
      rw [show ((finRule f18 hq18)^[4] ((finRule f90 hq90)^[2 ^ k - 4] (tripleA k) +
        (finRule f90 hq90)^[2 ^ k - 4] (tripleB k))) i = ((LocalRuleColumns.step f18)^[4]
          ⇑((finRule f90 hq90)^[2 ^ k - 4] (tripleA k) +
            (finRule f90 hq90)^[2 ^ k - 4] (tripleB k))) i from
        congrFun (coe_finRule_iterate f18 hq18 4 _) i]
      refine step_iterate_congr f18 4 i _ _ (fun j hj1 hj2 => ?_)
      push_cast at hj1 hj2
      simp only [FunLike.coe_add, Pi.add_apply, meetingWindow]
      by_cases hj : j ≤ 1
      · rw [R_zero k hk j hj, add_zero, L_window k hk j (by omega) hj]
        split_ifs <;> first | omega | rfl
      · rw [L_zero k hk j (by omega), zero_add, R_window k hk j (by omega) (by omega)]
        split_ifs <;> first | omega | rfl
    rw [h1, meetingWindow_clear i (by omega) (by omega),
      tripleA_eq_zero (k + 1) i (by rw [hpow]; omega),
      tripleB_eq_zero (k + 1) i (by rw [hpow]; omega), add_zero]

/-! ## The frame of rule `126` at the powers of two -/

/-- (private) the frame: two cells, a long run and four cells. -/
private noncomputable def powerFrame (k : ℕ) : FiniteConfiguration :=
  ∑ i ∈ ({-2 ^ k, -2 ^ k + 1} ∪ Finset.Icc (-2 ^ k + 6) (2 ^ k - 2) ∪
      Finset.Icc (2 ^ k + 1) (2 ^ k + 4) : Finset ℤ), Finsupp.single i 1

private theorem powerFrame_apply (k : ℕ) (j : ℤ) :
    powerFrame k j = if (j = -2 ^ k ∨ j = -2 ^ k + 1) ∨ (-2 ^ k + 6 ≤ j ∧ j ≤ 2 ^ k - 2) ∨
        (2 ^ k + 1 ≤ j ∧ j ≤ 2 ^ k + 4) then 1 else 0 := by
  simp only [powerFrame, FunLike.coe_sum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  split_ifs <;> first | omega | rfl

/-- (private) one step of rule `102` sends the frame to the two triples. -/
private theorem finRule_f102_powerFrame (k : ℕ) (hk : 3 ≤ k) :
    finRule f102 hq102 (powerFrame k) = tripleA k + tripleB k := by
  have h8 := eight_le_pow k hk
  ext i
  rw [finRule_apply, add_apply, tripleA_apply, tripleB_apply]
  simp only [f102, powerFrame_apply]
  split_ifs <;> first | omega | rfl

/-- (private) **the frame at `2 ^ k` carries to the frame at `2 ^ (k + 1)` in `2 ^ k` steps**. -/
private theorem iterate_f126_powerFrame (k : ℕ) (hk : 3 ≤ k) :
    (finRule f126 hq126)^[2 ^ k] (powerFrame k) = powerFrame (k + 1) := by
  apply finRule_f102_injective
  rw [(semiconj_f102_f126_f18.iterate_right (2 ^ k)) (powerFrame k), finRule_f102_powerFrame k hk,
    finRule_f102_powerFrame (k + 1) (by omega), iterate_f18_two_pow_triples k hk]

private theorem listVal_ne_zero_bounds_f126 (L : List (ZMod 2)) (j : ℤ) (h : listVal L j ≠ 0) :
    0 ≤ j ∧ j < L.length := by
  unfold listVal at h
  split_ifs at h with h0
  · refine ⟨h0, ?_⟩
    by_contra hc
    apply h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  · exact absurd rfl h

/-- (private) a state is the orbit of a list seed once it agrees with the list on its window. -/
private theorem iterate_f126_listSeed_eq_of_window (L : List (ZMod 2)) (t n : ℕ)
    (hn : ((simStep f126)^[t] L).length = n) (z : FiniteConfiguration)
    (hz : ∀ i, z i ≠ 0 → -(t : ℤ) ≤ i ∧ i < -(t : ℤ) + n)
    (h : ∀ j : Fin n, listVal ((simStep f126)^[t] L) j = z (-(t : ℤ) + j)) :
    (finRule f126 hq126)^[t] (listSeed L) = z := by
  ext i
  have e : ((finRule f126 hq126)^[t] (listSeed L)) i =
      listVal ((simStep f126)^[t] L) (i + t) := by
    have := congrFun (coe_iterate_listSeed f126 hq126 L t) i
    simpa [listConfig, sub_neg_eq_add] using this
  rw [e]
  by_cases hi : -(t : ℤ) ≤ i ∧ i < -(t : ℤ) + n
  · have h1 := h ⟨(i + t).toNat, by omega⟩
    dsimp only at h1
    have e : -(t : ℤ) + (((i + t).toNat : ℕ) : ℤ) = i := by omega
    rw [e, Int.toNat_of_nonneg (show 0 ≤ i + t by omega)] at h1
    exact h1
  · have h2 : z i = 0 := by
      by_contra hne
      exact hi (hz i hne)
    rw [h2]
    by_contra hne
    have := listVal_ne_zero_bounds_f126 _ _ hne
    rw [hn] at this
    exact hi ⟨by omega, by omega⟩

private theorem iterate_f126_powerFrame_base :
    (finRule f126 hq126)^[2 ^ 3] (listSeed [1, 0, 1, 1, 1]) = powerFrame 3 := by
  refine iterate_f126_listSeed_eq_of_window _ _ 21 (by decide +kernel) _ ?_ ?_
  · intro i hi
    rw [powerFrame_apply] at hi
    push_cast
    split_ifs at hi <;> first | omega | exact absurd rfl hi
  · intro j
    rw [powerFrame_apply]
    revert j
    decide +kernel

/-- **The state of rule `126` from the seed `10111` at every step `2 ^ k`, `k ≥ 3`**: two cells at
`-2 ^ k` and `-2 ^ k + 1`, a run of set cells from `-2 ^ k + 6` to `2 ^ k - 2`, and four cells from
`2 ^ k + 1` to `2 ^ k + 4` ([RuleSpace] §4). -/
theorem iterate_f126_seed10111_two_pow (k : ℕ) (hk : 3 ≤ k) :
    (finRule f126 hq126)^[2 ^ k] (listSeed [1, 0, 1, 1, 1]) =
      ∑ i ∈ ({-2 ^ k, -2 ^ k + 1} ∪ Finset.Icc (-2 ^ k + 6) (2 ^ k - 2) ∪
          Finset.Icc (2 ^ k + 1) (2 ^ k + 4) : Finset ℤ), Finsupp.single i 1 := by
  change _ = powerFrame k
  induction k, hk using Nat.le_induction with
  | base => exact iterate_f126_powerFrame_base
  | succ k hk ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [h2, Function.iterate_add_apply, ih, iterate_f126_powerFrame k hk]

/-! ## A run turns clear inward -/

/-- **A run of set cells turns clear inward at rule `126`**: after `s ≥ 1` steps, every cell at
distance at least `s` inside a run of set cells is clear, since one step sends three set cells to
a clear one and three clear cells stay clear ([RuleSpace] §4). -/
theorem iterate_f126_eq_zero_of_run (x : FiniteConfiguration) (a b : ℤ)
    (hrun : ∀ j, a ≤ j → j ≤ b → x j = 1) (s : ℕ) (hs : 1 ≤ s) (i : ℤ)
    (hi : a + s ≤ i ∧ i ≤ b - s) :
    ((finRule f126 hq126)^[s] x) i = 0 := by
  induction s, hs using Nat.le_induction generalizing i with
  | base =>
    push_cast at hi
    rw [Function.iterate_one, finRule_apply, hrun (i - 1) (by omega) (by omega),
      hrun i (by omega) (by omega), hrun (i + 1) (by omega) (by omega)]
    decide
  | succ s hs ih =>
    push_cast at hi
    rw [Function.iterate_succ_apply', finRule_apply, ih (i - 1) ⟨by omega, by omega⟩,
      ih i ⟨by omega, by omega⟩, ih (i + 1) ⟨by omega, by omega⟩]
    exact hq126

/-- **The hypotheses of the run lemma are met together**: the run `[0, 9]` of ten set cells, two
steps and the cell `4`, where the lemma reads `0`. -/
theorem iterate_f126_eq_zero_of_run_nonvacuous :
    (∀ j : ℤ, 0 ≤ j → j ≤ 9 → listSeed (List.replicate 10 1) j = 1) ∧ 1 ≤ 2 ∧
      (0 + ((2 : ℕ) : ℤ) ≤ 4 ∧ (4 : ℤ) ≤ 9 - ((2 : ℕ) : ℤ)) ∧
      ((finRule f126 hq126)^[2] (listSeed (List.replicate 10 1))) 4 = 0 := by
  have hrun : ∀ j : ℤ, 0 ≤ j → j ≤ 9 → listSeed (List.replicate 10 1) j = 1 := by
    intro j h0 h9
    rw [show listSeed (List.replicate 10 1) j = listConfig (List.replicate 10 1) 0 j from
      congrFun (coe_listSeed _) j]
    interval_cases j <;> decide
  exact ⟨hrun, by norm_num, by norm_num,
    iterate_f126_eq_zero_of_run _ 0 9 hrun 2 (by norm_num) 4 (by norm_num)⟩

/-! ## The two columns -/

private theorem listSeed_10111_cells : listSeed [1, 0, 1, 1, 1] =
    Finsupp.single (0 : ℤ) 1 + Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1 := by
  simp [listSeed, Finset.sum_range_succ]

private theorem listSeed_11101_cells : listSeed [1, 1, 1, 0, 1] =
    Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 4 1 := by
  simp [listSeed, Finset.sum_range_succ]

/-- (private) the seed `11101` is the seed `10111` reflected about the cell `2`. -/
private theorem coe_listSeed_11101 :
    ⇑(listSeed [1, 1, 1, 0, 1]) = fun j => ⇑(listSeed [1, 0, 1, 1, 1]) (4 - j) := by
  funext j
  rw [listSeed_11101_cells, listSeed_10111_cells]
  simp only [add_apply, Finsupp.single_apply]
  split_ifs <;> first | omega | rfl

/-- (private) rule `126` is mirror symmetric, so its steps commute with the reflection about the
cell `2`. -/
private theorem step_iterate_reflect (t : ℕ) : ∀ x : ℤ → ZMod 2,
    (LocalRuleColumns.step f126)^[t] (fun j => x (4 - j)) =
      fun i => ((LocalRuleColumns.step f126)^[t] x) (4 - i) := by
  have hsym : ∀ a b c, f126 a b c = f126 c b a := by decide
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext i
    simp only [LocalRuleColumns.step]
    rw [show 4 - (i - 1) = 4 - i + 1 by ring, show 4 - (i + 1) = 4 - i - 1 by ring]
    exact hsym _ _ _

private theorem iterate_f126_seed11101_apply_zero (t : ℕ) :
    ((finRule f126 hq126)^[t] (listSeed [1, 1, 1, 0, 1])) 0 =
      ((finRule f126 hq126)^[t] (listSeed [1, 0, 1, 1, 1])) 4 := by
  have h1 := congrFun (coe_finRule_iterate f126 hq126 t (listSeed [1, 1, 1, 0, 1])) 0
  have h2 := congrFun (coe_finRule_iterate f126 hq126 t (listSeed [1, 0, 1, 1, 1])) 4
  rw [h2]
  refine h1.trans ?_
  rw [coe_listSeed_11101, step_iterate_reflect]
  simp

/-- (private) the column of the seed `10111` at a cell of its first five is not eventually
periodic. -/
private theorem not_eventuallyPeriodic_column_10111_cell (c : ℤ) (hc0 : 0 ≤ c) (hc4 : c ≤ 4) :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f126 hq126) (listSeed [1, 0, 1, 1, 1]) c) := by
  apply not_eventuallyPeriodic_of_late_one_of_late_zero_runs
  · intro T
    have hlt := Nat.lt_two_pow_self (n := T + 3)
    have h8 := eight_le_pow (T + 3) (by omega)
    refine ⟨2 ^ (T + 3), by omega, ?_⟩
    change ((finRule f126 hq126)^[2 ^ (T + 3)] (listSeed [1, 0, 1, 1, 1])) c = 1
    rw [iterate_f126_seed10111_two_pow (T + 3) (by omega)]
    change powerFrame (T + 3) c = 1
    rw [powerFrame_apply]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro n T
    have hlt := Nat.lt_two_pow_self (n := n + T + 6)
    have hlt' : ((n + T + 6 : ℕ) : ℤ) < (2 : ℤ) ^ (n + T + 6) := by exact_mod_cast hlt
    refine ⟨2 ^ (n + T + 6) + 1, by omega, fun r hr => ?_⟩
    change ((finRule f126 hq126)^[2 ^ (n + T + 6) + 1 + r] (listSeed [1, 0, 1, 1, 1])) c = 0
    rw [show 2 ^ (n + T + 6) + 1 + r = (1 + r) + 2 ^ (n + T + 6) by omega,
      Function.iterate_add_apply, iterate_f126_seed10111_two_pow (n + T + 6) (by omega)]
    change ((finRule f126 hq126)^[1 + r] (powerFrame (n + T + 6))) c = 0
    refine iterate_f126_eq_zero_of_run _ (-2 ^ (n + T + 6) + 6) (2 ^ (n + T + 6) - 2) ?_
      (1 + r) (by omega) c ⟨?_, ?_⟩
    · intro j hj1 hj2
      rw [powerFrame_apply]
      split_ifs <;> first | rfl | (exfalso; omega)
    · push_cast
      omega
    · push_cast
      omega

/-- **Two more leftmost columns of rule `126` that are not eventually periodic**: from each of
the seeds `10111` and `11101`, read from cell `0`, the column is set at every step `2 ^ k`, `k ≥ 3`,
and clear on a run of `2 ^ k - 6` steps after it ([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_f126_powers_census :
    ∀ L ∈ ([[1, 0, 1, 1, 1], [1, 1, 1, 0, 1]] : List (List (ZMod 2))),
      ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f126 hq126) (listSeed L) 0) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact not_eventuallyPeriodic_column_10111_cell 0 le_rfl (by norm_num)
  · have h : observedColumn (finRule f126 hq126) (listSeed [1, 1, 1, 0, 1]) 0 =
        observedColumn (finRule f126 hq126) (listSeed [1, 0, 1, 1, 1]) 4 :=
      funext iterate_f126_seed11101_apply_zero
    rw [h]
    exact not_eventuallyPeriodic_column_10111_cell 4 (by norm_num) le_rfl

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f126_seed10111_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f126_seed10111_two_pow

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f126_eq_zero_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f126_eq_zero_of_run

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f126_eq_zero_of_run_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f126_eq_zero_of_run_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f126_powers_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f126_powers_census

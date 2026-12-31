module

public import ECA.Rule182Domain
public import ECA.Rule126Powers
public import ECA.LocalMargin
public import ECA.ObservedColumn
public import ECA.StretchColumns
public import ECA.RationalRayRule90
public import ECA.ObservedRays
public import ErgodicTheory.DrivenColumns
import all ECA.StretchColumns
import all ECA.Rule126Powers

/-!
# Rule `182` from the seed `1011` at every power of two, and the two columns it decides
([RuleSpace] §4, the section on columns, windows and rays)

At every step `2 ^ k` with `k ≥ 3`, rule `182` has carried the seed `1011` to the state
`1.111.` of cells `-2 ^ k`, `-2 ^ k + 2` to `-2 ^ k + 4`, a run of `2 ^ (k + 1) - 8` set cells from
`-2 ^ k + 6` to `2 ^ k - 3`, the cell `2 ^ k - 1` and the cells `2 ^ k + 1` to `2 ^ k + 3`
(`iterate_f182_seed1011_two_pow`); the run is bounded by the clear cells `-2 ^ k + 5` and
`2 ^ k - 2`.
The proof is an induction on `k`. The state is cut in two, the cells up to `2 ^ k - 4` and the
cells from `-2 ^ k + 7`, and each half is a state of the closed form of rule `182`
(`iterate_f182_eq_of_parity`), one with its even cells set and the other with its odd cells set,
whose source has four cells. The orbit of the whole state agrees with the orbit of each half on the
cells at distance at least the number of steps from the cut
(`LocalRule.finRule_iterate_apply_congr`), and after `2 ^ k` steps rule `90` has sent each source
cell to the two cells `2 ^ k` away (`iterate_two_pow_f90`), which gives the next state outside the
cells `-3` to `6`. Those ten cells are read eight steps earlier, where rule `90` from a single
cell is set at the cells congruent to `8` modulo `16` (one more doubling,
`f90_iterate_two_pow_add`), and the last eight steps are one finite computation.
A run of set cells shrinks inward at one cell a step, whatever lies outside it
(`iterate_f182_of_run`). Cell `0` and cell `3` of the seed `1011` are then set at the steps `2 ^ k`
to `2 ^ (k + 1) - 6` and clear at the step `2 ^ (k + 1) - 5`, and the seed `1101` is the seed
`1011` reflected about the cell `3 / 2`, so its column at cell `0` is the column of `1011` at cell
`3`; neither column is eventually periodic
(`not_eventuallyPeriodic_observedColumn_f182_powers_census`).

## Main results

* `iterate_f182_seed1011_two_pow` — the state of rule `182` from the seed `1011` at the steps
  `2 ^ k`, `k ≥ 3`.
* `iterate_f182_of_run` and `iterate_f182_of_run_nonvacuous` — **a run of set cells shrinks
  inward.**
* `not_eventuallyPeriodic_observedColumn_f182_powers_census` — **the columns at cell `0` of the
  seeds `1011` and `1101` are not eventually periodic.**
-/

open private coe_iterate_listSeed coe_listSeed from ECA.StretchColumns
open private iterate_f90_add_powers iterate_f90_single_apply step_iterate_congr from
  ECA.Rule126Powers

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## The form, and its two halves -/

/-- (private) the state at the step `2 ^ k`. -/
private noncomputable def powerForm (k : ℕ) : FiniteConfiguration :=
  ∑ i ∈ ({-2 ^ k} ∪ Finset.Icc (-2 ^ k + 2) (-2 ^ k + 4) ∪ Finset.Icc (-2 ^ k + 6) (2 ^ k - 3) ∪
      {2 ^ k - 1} ∪ Finset.Icc (2 ^ k + 1) (2 ^ k + 3) : Finset ℤ), Finsupp.single i 1

/-- (private) the cells of the state up to `2 ^ k - 4`. -/
private noncomputable def halfL (k : ℕ) : FiniteConfiguration :=
  ∑ i ∈ ({-2 ^ k} ∪ Finset.Icc (-2 ^ k + 2) (-2 ^ k + 4) ∪ Finset.Icc (-2 ^ k + 6) (2 ^ k - 4) :
      Finset ℤ), Finsupp.single i 1

/-- (private) the cells of the state from `-2 ^ k + 7`. -/
private noncomputable def halfR (k : ℕ) : FiniteConfiguration :=
  ∑ i ∈ (Finset.Icc (-2 ^ k + 7) (2 ^ k - 3) ∪ {2 ^ k - 1} ∪ Finset.Icc (2 ^ k + 1) (2 ^ k + 3) :
      Finset ℤ), Finsupp.single i 1

private theorem powerForm_apply (k : ℕ) (j : ℤ) :
    powerForm k j = if j = -2 ^ k ∨ (-2 ^ k + 2 ≤ j ∧ j ≤ -2 ^ k + 4) ∨
        (-2 ^ k + 6 ≤ j ∧ j ≤ 2 ^ k - 3) ∨ j = 2 ^ k - 1 ∨ (2 ^ k + 1 ≤ j ∧ j ≤ 2 ^ k + 3)
      then 1 else 0 := by
  simp only [powerForm, FunLike.coe_sum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  split_ifs <;> first | omega | rfl

private theorem halfL_apply (k : ℕ) (j : ℤ) :
    halfL k j = if j = -2 ^ k ∨ (-2 ^ k + 2 ≤ j ∧ j ≤ -2 ^ k + 4) ∨
        (-2 ^ k + 6 ≤ j ∧ j ≤ 2 ^ k - 4) then 1 else 0 := by
  simp only [halfL, FunLike.coe_sum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  split_ifs <;> first | omega | rfl

private theorem halfR_apply (k : ℕ) (j : ℤ) :
    halfR k j = if (-2 ^ k + 7 ≤ j ∧ j ≤ 2 ^ k - 3) ∨ j = 2 ^ k - 1 ∨
        (2 ^ k + 1 ≤ j ∧ j ≤ 2 ^ k + 3) then 1 else 0 := by
  simp only [halfR, FunLike.coe_sum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
  split_ifs <;> first | omega | rfl

private theorem halfL_eq (k : ℕ) (j : ℤ) (hj : j ≤ 2 ^ k - 4) : halfL k j = powerForm k j := by
  rw [halfL_apply, powerForm_apply]
  split_ifs <;> first | omega | rfl

private theorem halfR_eq (k : ℕ) (j : ℤ) (hj : -2 ^ k + 7 ≤ j) : halfR k j = powerForm k j := by
  rw [halfR_apply, powerForm_apply]
  split_ifs <;> first | omega | rfl

private theorem pow_mod_sixteen (k : ℕ) (hk : 4 ≤ k) : (2 : ℤ) ^ k % 16 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rw [pow_add]; norm_num

private theorem sixteen_le_pow (k : ℕ) (hk : 4 ≤ k) : (16 : ℤ) ≤ 2 ^ k := by
  have : (2 : ℤ) ^ 4 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  norm_num at this
  exact this

private theorem cast_pow_sub_eight (k : ℕ) (hk : 4 ≤ k) :
    (((2 ^ k - 8 : ℕ)) : ℤ) = 2 ^ k - 8 := by
  have h : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.cast_sub h]
  norm_num

/-- (private) the four cells of the source of the left half. -/
private noncomputable def srcL (k : ℕ) : FiniteConfiguration :=
  Finsupp.single (-2 ^ k - 1 : ℤ) 1 + Finsupp.single (-2 ^ k + 1 : ℤ) 1 +
    Finsupp.single (-2 ^ k + 5 : ℤ) 1 + Finsupp.single (2 ^ k - 3 : ℤ) 1

/-- (private) the four cells of the source of the right half. -/
private noncomputable def srcR (k : ℕ) : FiniteConfiguration :=
  Finsupp.single (-2 ^ k + 6 : ℤ) 1 + Finsupp.single (2 ^ k - 2 : ℤ) 1 +
    Finsupp.single (2 ^ k : ℤ) 1 + Finsupp.single (2 ^ k + 4 : ℤ) 1

private theorem srcL_apply (k : ℕ) (i : ℤ) :
    srcL k i = (if i = -2 ^ k - 1 then 1 else 0) + (if i = -2 ^ k + 1 then 1 else 0) +
      (if i = -2 ^ k + 5 then 1 else 0) + (if i = 2 ^ k - 3 then 1 else 0) := by
  simp only [srcL, add_apply, Finsupp.single_apply]

private theorem srcR_apply (k : ℕ) (i : ℤ) :
    srcR k i = (if i = -2 ^ k + 6 then 1 else 0) + (if i = 2 ^ k - 2 then 1 else 0) +
      (if i = 2 ^ k then 1 else 0) + (if i = 2 ^ k + 4 then 1 else 0) := by
  simp only [srcR, add_apply, Finsupp.single_apply]

private theorem halfL_eq_zero_iff (k : ℕ) (j : ℤ) : halfL k j = 0 ↔
    ¬ (j = -2 ^ k ∨ (-2 ^ k + 2 ≤ j ∧ j ≤ -2 ^ k + 4) ∨ (-2 ^ k + 6 ≤ j ∧ j ≤ 2 ^ k - 4)) := by
  rw [halfL_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

private theorem halfR_eq_zero_iff (k : ℕ) (j : ℤ) : halfR k j = 0 ↔
    ¬ ((-2 ^ k + 7 ≤ j ∧ j ≤ 2 ^ k - 3) ∨ j = 2 ^ k - 1 ∨ (2 ^ k + 1 ≤ j ∧ j ≤ 2 ^ k + 3)) := by
  rw [halfR_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

private theorem halfL_source (k : ℕ) (hk : 3 ≤ k) :
    (halfL k).oneParitySource (-2 ^ k) (2 ^ k - 4) = srcL k := by
  have hP : (8 : ℤ) ≤ 2 ^ k := by
    have : (2 : ℤ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this
    exact this
  ext i
  rw [oneParitySource_apply, srcL_apply]
  simp only [halfL_eq_zero_iff]
  split_ifs <;> first | omega | rfl

private theorem halfR_source (k : ℕ) (hk : 3 ≤ k) :
    (halfR k).oneParitySource (-2 ^ k + 7) (2 ^ k + 3) = srcR k := by
  have hP : (8 : ℤ) ≤ 2 ^ k := by
    have : (2 : ℤ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this
    exact this
  ext i
  rw [oneParitySource_apply, srcR_apply]
  simp only [halfR_eq_zero_iff]
  split_ifs <;> first | omega | rfl

/-! ## Each half through the closed form -/

private theorem halfL_iterate (k : ℕ) (hk : 3 ≤ k) (t : ℕ) (i : ℤ) :
    ((finRule f182 hq182)^[t] (halfL k)) i =
      if -2 ^ k - t ≤ i ∧ i ≤ 2 ^ k - 4 + t then 1 + ((finRule f90 hq90)^[t] (srcL k)) i
      else 0 := by
  have hP : (8 : ℤ) ≤ 2 ^ k := by
    have : (2 : ℤ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this
    exact this
  have h := iterate_f182_eq_of_parity (halfL k) (-2 ^ k) (2 ^ k - 4) (by omega)
    ⟨2 ^ k - 2, by ring⟩
    (fun i hi => by
      rw [halfL_apply] at hi
      split_ifs at hi <;> first | omega | exact absurd rfl hi)
    (fun i h1 h2 h3 => by
      obtain ⟨r, hr⟩ := h3
      rw [halfL_apply]
      split_ifs <;> first | omega | rfl) t i
  rw [halfL_source k hk] at h
  exact h

private theorem halfR_iterate (k : ℕ) (hk : 3 ≤ k) (t : ℕ) (i : ℤ) :
    ((finRule f182 hq182)^[t] (halfR k)) i =
      if -2 ^ k + 7 - t ≤ i ∧ i ≤ 2 ^ k + 3 + t then 1 + ((finRule f90 hq90)^[t] (srcR k)) i
      else 0 := by
  have hP : (8 : ℤ) ≤ 2 ^ k := by
    have : (2 : ℤ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this
    exact this
  have h := iterate_f182_eq_of_parity (halfR k) (-2 ^ k + 7) (2 ^ k + 3) (by omega)
    ⟨2 ^ k - 2, by ring⟩
    (fun i hi => by
      rw [halfR_apply] at hi
      split_ifs at hi <;> first | omega | exact absurd rfl hi)
    (fun i h1 h2 h3 => by
      obtain ⟨r, hr⟩ := h3
      rw [halfR_apply]
      split_ifs <;> first | omega | rfl) t i
  rw [halfR_source k hk] at h
  exact h

/-! ## Rule `90` at the steps `2 ^ k` and `2 ^ k - 8` -/

/-- (private) the row of rule `90` from a single cell at the step `2 ^ k - 8`. -/
private theorem iterate_f90_single_row_eight (k : ℕ) (hk : 4 ≤ k) (i : ℤ) :
    ((finRule f90 hq90)^[2 ^ k - 8] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) i =
      if i % 16 = 8 ∧ -((2 : ℤ) ^ k - 8) ≤ i ∧ i ≤ (2 : ℤ) ^ k - 8 then 1 else 0 := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    have h : (2 ^ 4 - 8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h, iterate_two_pow_f90]
    simp only [Finsupp.single_apply]
    norm_num
    split_ifs <;> first | omega | rfl
  | succ k hk ih =>
    have hP : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have e : 2 ^ (k + 1) - 8 = 2 ^ k + (2 ^ k - 8) := by
      rw [pow_succ]; omega
    rw [e, f90_iterate_two_pow_add, ih, ih]
    have h16 := pow_mod_sixteen k hk
    have hP' := sixteen_le_pow k hk
    rw [pow_succ]
    split_ifs <;> first | omega | rfl

/-- (private) the cells of one orbit of rule `182` at the step `2 ^ k - 8`, read at the cells `-11`
to `14`: clear exactly at the six cells `-9`, `-7`, `-3`, `6`, `8` and `12`. -/
private def meetingForm : ℤ → ZMod 2 :=
  fun j => if j = -9 ∨ j = -7 ∨ j = -3 ∨ j = 6 ∨ j = 8 ∨ j = 12 then 0 else 1

private theorem halfL_window (k : ℕ) (hk : 4 ≤ k) (j : ℤ) (h1 : -11 ≤ j) (h2 : j ≤ 4) :
    ((finRule f182 hq182)^[2 ^ k - 8] (halfL k)) j = meetingForm j := by
  have h16 := pow_mod_sixteen k hk
  have hP := sixteen_le_pow k hk
  have hc := cast_pow_sub_eight k hk
  rw [halfL_iterate k (by omega), hc, srcL, iterate_f90_add_powers, iterate_f90_add_powers,
    iterate_f90_add_powers, add_apply, add_apply, add_apply,
    iterate_f90_single_apply _ (-2 ^ k - 1) j, iterate_f90_single_apply _ (-2 ^ k + 1) j,
    iterate_f90_single_apply _ (-2 ^ k + 5) j, iterate_f90_single_apply _ (2 ^ k - 3) j,
    iterate_f90_single_row_eight k hk, iterate_f90_single_row_eight k hk,
    iterate_f90_single_row_eight k hk, iterate_f90_single_row_eight k hk]
  simp only [meetingForm]
  split_ifs <;> first | omega | rfl

private theorem halfR_window (k : ℕ) (hk : 4 ≤ k) (j : ℤ) (h1 : 5 ≤ j) (h2 : j ≤ 14) :
    ((finRule f182 hq182)^[2 ^ k - 8] (halfR k)) j = meetingForm j := by
  have h16 := pow_mod_sixteen k hk
  have hP := sixteen_le_pow k hk
  have hc := cast_pow_sub_eight k hk
  rw [halfR_iterate k (by omega), hc, srcR, iterate_f90_add_powers, iterate_f90_add_powers,
    iterate_f90_add_powers, add_apply, add_apply, add_apply,
    iterate_f90_single_apply _ (-2 ^ k + 6) j, iterate_f90_single_apply _ (2 ^ k - 2) j,
    iterate_f90_single_apply _ (2 ^ k) j, iterate_f90_single_apply _ (2 ^ k + 4) j,
    iterate_f90_single_row_eight k hk, iterate_f90_single_row_eight k hk,
    iterate_f90_single_row_eight k hk, iterate_f90_single_row_eight k hk]
  simp only [meetingForm]
  split_ifs <;> first | omega | rfl

/-- (private) eight steps of rule `182` set the middle cells of the window. -/
private theorem meetingForm_set (i : ℤ) (h1 : -3 ≤ i) (h2 : i ≤ 6) :
    ((LocalRuleColumns.step f182)^[8] meetingForm) i = 1 := by
  interval_cases i <;> decide +kernel

private theorem powerForm_window (k : ℕ) (hk : 4 ≤ k) (j : ℤ) (h1 : -11 ≤ j) (h2 : j ≤ 14) :
    ((finRule f182 hq182)^[2 ^ k - 8] (powerForm k)) j = meetingForm j := by
  have hP := sixteen_le_pow k hk
  have hc := cast_pow_sub_eight k hk
  by_cases hj : j ≤ 4
  · rw [← halfL_window k hk j h1 hj]
    refine LocalRule.finRule_iterate_apply_congr f182 hq182 _ j _ _ (fun l hl1 hl2 => ?_)
    rw [hc] at hl2
    exact (halfL_eq k l (by omega)).symm
  · rw [← halfR_window k hk j (by omega) h2]
    refine LocalRule.finRule_iterate_apply_congr f182 hq182 _ j _ _ (fun l hl1 hl2 => ?_)
    rw [hc] at hl1
    exact (halfR_eq k l (by omega)).symm

private theorem powerForm_succ_apply (k : ℕ) (i : ℤ) :
    powerForm (k + 1) i = if i = -(2 * 2 ^ k) ∨ (-(2 * 2 ^ k) + 2 ≤ i ∧ i ≤ -(2 * 2 ^ k) + 4) ∨
        (-(2 * 2 ^ k) + 6 ≤ i ∧ i ≤ 2 * 2 ^ k - 3) ∨ i = 2 * 2 ^ k - 1 ∨
        (2 * 2 ^ k + 1 ≤ i ∧ i ≤ 2 * 2 ^ k + 3) then 1 else 0 := by
  rw [powerForm_apply, pow_succ, mul_comm (2 ^ k) 2]

private theorem iterate_f182_powerForm_left (k : ℕ) (hk : 4 ≤ k) (i : ℤ) (hl : i ≤ -4) :
    ((finRule f182 hq182)^[2 ^ k] (powerForm k)) i = powerForm (k + 1) i := by
  have h16 := pow_mod_sixteen k hk
  have hP := sixteen_le_pow k hk
  have hcast : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  have h1 : ((finRule f182 hq182)^[2 ^ k] (powerForm k)) i =
      ((finRule f182 hq182)^[2 ^ k] (halfL k)) i := by
    refine LocalRule.finRule_iterate_apply_congr f182 hq182 _ i _ _ (fun l hl1 hl2 => ?_)
    rw [hcast] at hl2
    exact (halfL_eq k l (by omega)).symm
  have hz : srcL k (i - 2 ^ k) = 0 := by
    rw [srcL_apply]
    split_ifs <;> first | omega | rfl
  rw [h1, halfL_iterate k (by omega), iterate_two_pow_f90, hz, zero_add, srcL_apply,
    powerForm_succ_apply, hcast]
  split_ifs <;> first | omega | rfl

private theorem iterate_f182_powerForm_right (k : ℕ) (hk : 4 ≤ k) (i : ℤ) (hr : 7 ≤ i) :
    ((finRule f182 hq182)^[2 ^ k] (powerForm k)) i = powerForm (k + 1) i := by
  have h16 := pow_mod_sixteen k hk
  have hP := sixteen_le_pow k hk
  have hcast : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  have h1 : ((finRule f182 hq182)^[2 ^ k] (powerForm k)) i =
      ((finRule f182 hq182)^[2 ^ k] (halfR k)) i := by
    refine LocalRule.finRule_iterate_apply_congr f182 hq182 _ i _ _ (fun l hl1 hl2 => ?_)
    rw [hcast] at hl1
    exact (halfR_eq k l (by omega)).symm
  have hz : srcR k (i + 2 ^ k) = 0 := by
    rw [srcR_apply]
    split_ifs <;> first | omega | rfl
  rw [h1, halfR_iterate k (by omega), iterate_two_pow_f90, hz, add_zero, srcR_apply,
    powerForm_succ_apply, hcast]
  split_ifs <;> first | omega | rfl

private theorem iterate_f182_powerForm_middle (k : ℕ) (hk : 4 ≤ k) (i : ℤ) (h1 : -3 ≤ i)
    (h2 : i ≤ 6) :
    ((finRule f182 hq182)^[2 ^ k] (powerForm k)) i = powerForm (k + 1) i := by
  have h16 := pow_mod_sixteen k hk
  have hP := sixteen_le_pow k hk
  have e : 2 ^ k = 8 + (2 ^ k - 8) := by
    have : 16 ≤ 2 ^ k := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hrhs : powerForm (k + 1) i = 1 := by
    rw [powerForm_succ_apply]
    split_ifs <;> first | omega | rfl
  rw [hrhs, e, Function.iterate_add_apply,
    show ((finRule f182 hq182)^[8] ((finRule f182 hq182)^[2 ^ k - 8] (powerForm k))) i =
      ((LocalRuleColumns.step f182)^[8]
        ⇑((finRule f182 hq182)^[2 ^ k - 8] (powerForm k))) i from
      congrFun (coe_finRule_iterate f182 hq182 8 _) i]
  rw [step_iterate_congr f182 8 i _ meetingForm (fun j hj1 hj2 => ?_)]
  · exact meetingForm_set i h1 h2
  · push_cast at hj1 hj2
    exact powerForm_window k hk j (by omega) (by omega)

/-- (private) **`2 ^ k` steps carry the state at `2 ^ k` to the state at `2 ^ (k + 1)`**. -/
private theorem iterate_f182_powerForm_succ (k : ℕ) (hk : 4 ≤ k) :
    (finRule f182 hq182)^[2 ^ k] (powerForm k) = powerForm (k + 1) := by
  ext i
  by_cases hl : i ≤ -4
  · exact iterate_f182_powerForm_left k hk i hl
  by_cases hr : 7 ≤ i
  · exact iterate_f182_powerForm_right k hk i hr
  · exact iterate_f182_powerForm_middle k hk i (by omega) (by omega)

/-! ## The seed, and the induction -/

private theorem listVal_ne_zero_bounds_f182 (L : List (ZMod 2)) (j : ℤ) (h : listVal L j ≠ 0) :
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
private theorem iterate_f182_listSeed_eq_of_window (L : List (ZMod 2)) (t n : ℕ)
    (hn : ((simStep f182)^[t] L).length = n) (z : FiniteConfiguration)
    (hz : ∀ i, z i ≠ 0 → -(t : ℤ) ≤ i ∧ i < -(t : ℤ) + n)
    (h : ∀ j : Fin n, listVal ((simStep f182)^[t] L) j = z (-(t : ℤ) + j)) :
    (finRule f182 hq182)^[t] (listSeed L) = z := by
  ext i
  have e : ((finRule f182 hq182)^[t] (listSeed L)) i =
      listVal ((simStep f182)^[t] L) (i + t) := by
    have := congrFun (coe_iterate_listSeed f182 hq182 L t) i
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
    have := listVal_ne_zero_bounds_f182 _ _ hne
    rw [hn] at this
    exact hi ⟨by omega, by omega⟩

private theorem iterate_f182_powerForm_base_three :
    (finRule f182 hq182)^[2 ^ 3] (listSeed [1, 0, 1, 1]) = powerForm 3 := by
  refine iterate_f182_listSeed_eq_of_window _ _ 20 (by decide +kernel) _ ?_ ?_
  · intro i hi
    rw [powerForm_apply] at hi
    push_cast
    split_ifs at hi <;> first | omega | exact absurd rfl hi
  · intro j
    rw [powerForm_apply]
    revert j
    decide +kernel

private theorem iterate_f182_powerForm_base_four :
    (finRule f182 hq182)^[2 ^ 4] (listSeed [1, 0, 1, 1]) = powerForm 4 := by
  refine iterate_f182_listSeed_eq_of_window _ _ 36 (by decide +kernel) _ ?_ ?_
  · intro i hi
    rw [powerForm_apply] at hi
    push_cast
    split_ifs at hi <;> first | omega | exact absurd rfl hi
  · intro j
    rw [powerForm_apply]
    revert j
    decide +kernel

private theorem iterate_f182_powerForm_four_le (k : ℕ) (hk : 4 ≤ k) :
    (finRule f182 hq182)^[2 ^ k] (listSeed [1, 0, 1, 1]) = powerForm k := by
  induction k, hk using Nat.le_induction with
  | base => exact iterate_f182_powerForm_base_four
  | succ k hk ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [h2, Function.iterate_add_apply, ih, iterate_f182_powerForm_succ k hk]

/-- **The state of rule `182` from the seed `1011` at every step `2 ^ k`, `k ≥ 3`**: the cell
`-2 ^ k`, the cells `-2 ^ k + 2` to `-2 ^ k + 4`, a run of set cells from `-2 ^ k + 6` to
`2 ^ k - 3`, the cell `2 ^ k - 1` and the cells `2 ^ k + 1` to `2 ^ k + 3` ([RuleSpace] §4). -/
theorem iterate_f182_seed1011_two_pow (k : ℕ) (hk : 3 ≤ k) :
    (finRule f182 hq182)^[2 ^ k] (listSeed [1, 0, 1, 1]) =
      ∑ i ∈ ({-2 ^ k} ∪ Finset.Icc (-2 ^ k + 2) (-2 ^ k + 4) ∪ Finset.Icc (-2 ^ k + 6) (2 ^ k - 3) ∪
          {2 ^ k - 1} ∪ Finset.Icc (2 ^ k + 1) (2 ^ k + 3) : Finset ℤ), Finsupp.single i 1 := by
  change _ = powerForm k
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h
    exact iterate_f182_powerForm_base_three
  · exact iterate_f182_powerForm_four_le k h

/-! ## A run shrinks inward -/

/-- **A run of set cells shrinks inward at rule `182`**: between two clear cells `a` and `b`, after
`s` steps with `2 * s ≤ b - a - 1` the cells `a + s` and `b - s` are clear and the cells strictly
between them are set, whatever lies outside `[a, b]`, since the table sends `011` and `110` to `0`,
`111` to `1`, and `001`, `101` and `100` to `1` ([RuleSpace] §4). -/
theorem iterate_f182_of_run (x : FiniteConfiguration) (a b : ℤ) (ha : x a = 0) (hb : x b = 0)
    (hrun : ∀ j, a < j → j < b → x j = 1) (s : ℕ) (hs : 2 * (s : ℤ) ≤ b - a - 1) :
    ((finRule f182 hq182)^[s] x) (a + s) = 0 ∧ ((finRule f182 hq182)^[s] x) (b - s) = 0 ∧
      ∀ j, a + s < j → j < b - s → ((finRule f182 hq182)^[s] x) j = 1 := by
  induction s with
  | zero => simpa using ⟨ha, hb, hrun⟩
  | succ s ih =>
    push_cast at hs ⊢
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hL : f182 (((finRule f182 hq182)^[s] x) (a + s)) (((finRule f182 hq182)^[s] x) (a + s + 1))
        (((finRule f182 hq182)^[s] x) (a + s + 2)) = 0 := by
      rw [h1, h3 (a + s + 1) (by omega) (by omega), h3 (a + s + 2) (by omega) (by omega)]
      decide
    refine ⟨?_, ?_, fun j hj1 hj2 => ?_⟩
    · rw [Function.iterate_succ_apply', finRule_apply,
        show a + ((s : ℤ) + 1) - 1 = a + s by ring, show a + ((s : ℤ) + 1) = a + s + 1 by ring,
        show a + (s : ℤ) + 1 + 1 = a + s + 2 by ring]
      exact hL
    · rw [Function.iterate_succ_apply', finRule_apply,
        show b - ((s : ℤ) + 1) - 1 = b - s - 2 by ring,
        show b - ((s : ℤ) + 1) + 1 = b - s by ring, show b - ((s : ℤ) + 1) = b - s - 1 by ring,
        h2, h3 (b - s - 2) (by omega) (by omega), h3 (b - s - 1) (by omega) (by omega)]
      decide
    · rw [Function.iterate_succ_apply', finRule_apply, h3 (j - 1) (by omega) (by omega),
        h3 j (by omega) (by omega), h3 (j + 1) (by omega) (by omega)]
      decide

/-- **The hypotheses of the run lemma are met together**: the run `[0, 7]` of eight set cells
between the clear cells `-1` and `8`, three steps, where the lemma reads `0` at the cells `2` and
`5` and `1` at the cells `3` and `4`. -/
theorem iterate_f182_of_run_nonvacuous :
    listSeed (List.replicate 8 1) (-1) = 0 ∧ listSeed (List.replicate 8 1) 8 = 0 ∧
      (∀ j : ℤ, -1 < j → j < 8 → listSeed (List.replicate 8 1) j = 1) ∧
      2 * ((3 : ℕ) : ℤ) ≤ 8 - (-1) - 1 ∧
      ((finRule f182 hq182)^[3] (listSeed (List.replicate 8 1))) 2 = 0 ∧
      ((finRule f182 hq182)^[3] (listSeed (List.replicate 8 1))) 5 = 0 ∧
      ((finRule f182 hq182)^[3] (listSeed (List.replicate 8 1))) 3 = 1 ∧
      ((finRule f182 hq182)^[3] (listSeed (List.replicate 8 1))) 4 = 1 := by
  have hval : ∀ j : ℤ, listSeed (List.replicate 8 1) j = listVal (List.replicate 8 1) j := by
    intro j
    rw [show listSeed (List.replicate 8 1) j = listConfig (List.replicate 8 1) 0 j from
      congrFun (coe_listSeed _) j]
    simp [listConfig]
  have h0 : listSeed (List.replicate 8 1) (-1) = 0 := by
    rw [hval]; decide
  have h8 : listSeed (List.replicate 8 1) 8 = 0 := by
    rw [hval]; decide
  have hrun : ∀ j : ℤ, -1 < j → j < 8 → listSeed (List.replicate 8 1) j = 1 := by
    intro j hj1 hj2
    rw [hval]
    interval_cases j <;> decide
  have h := iterate_f182_of_run _ (-1) 8 h0 h8 hrun 3 (by norm_num)
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨h0, h8, hrun, by norm_num, ?_, ?_, e3 3 (by norm_num) (by norm_num),
    e3 4 (by norm_num) (by norm_num)⟩
  · simpa using e1
  · simpa using e2

/-! ## The two columns -/

/-- (private) a sequence with a zero past every step and runs of ones of every length past every
step is not eventually periodic: the complement is the case of the generic step. -/
private theorem not_eventuallyPeriodic_of_late_zero_of_late_one_runs (f : ℕ → ZMod 2)
    (h0 : ∀ T, ∃ t, T ≤ t ∧ f t = 0)
    (h1 : ∀ n T, ∃ t₀, T ≤ t₀ ∧ ∀ r < n, f (t₀ + r) = 1) :
    ¬ DrivenColumns.EventuallyPeriodic f := by
  intro hEP
  obtain ⟨P, N, hP, hper⟩ := hEP
  refine not_eventuallyPeriodic_of_late_one_of_late_zero_runs (fun t => 1 + f t) ?_ ?_
    ⟨P, N, hP, fun t ht => by simp only [hper t ht]⟩
  · intro T
    obtain ⟨t, ht, hft⟩ := h0 T
    exact ⟨t, ht, by simp [hft]⟩
  · intro n T
    obtain ⟨t₀, ht₀, hr⟩ := h1 n T
    exact ⟨t₀, ht₀, fun r hr' => by rw [hr r hr']; decide⟩

private theorem eight_le_pow_f182 (k : ℕ) (hk : 3 ≤ k) : (8 : ℤ) ≤ 2 ^ k := by
  have : (2 : ℤ) ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  norm_num at this
  exact this

private theorem powerForm_eq_zero_five (k : ℕ) (hk : 3 ≤ k) : powerForm k (-2 ^ k + 5) = 0 := by
  have := eight_le_pow_f182 k hk
  rw [powerForm_apply]
  split_ifs with h
  · exfalso; omega
  · rfl

private theorem powerForm_eq_zero_two (k : ℕ) (hk : 3 ≤ k) : powerForm k (2 ^ k - 2) = 0 := by
  have := eight_le_pow_f182 k hk
  rw [powerForm_apply]
  split_ifs with h
  · exfalso; omega
  · rfl

/-- (private) the column of the seed `1011` at the cell `0` or the cell `3` is set on the steps
`2 ^ k` to `2 ^ (k + 1) - 6` and clear at the step `2 ^ (k + 1) - 5`. -/
private theorem iterate_f182_seed1011_run (k : ℕ) (hk : 3 ≤ k) (c : ℤ) (hc : c = 0 ∨ c = 3)
    (s : ℕ) (hs : s + 5 ≤ 2 ^ k) :
    ((finRule f182 hq182)^[s + 2 ^ k] (listSeed [1, 0, 1, 1])) c =
      if s + 5 = 2 ^ k then 0 else 1 := by
  have hP := eight_le_pow_f182 k hk
  have hcast : (((2 ^ k : ℕ)) : ℤ) = 2 ^ k := by push_cast; rfl
  rw [Function.iterate_add_apply, iterate_f182_seed1011_two_pow k hk]
  change ((finRule f182 hq182)^[s] (powerForm k)) c = _
  obtain ⟨h1, h2, h3⟩ := iterate_f182_of_run (powerForm k) (-2 ^ k + 5) (2 ^ k - 2)
    (powerForm_eq_zero_five k hk) (powerForm_eq_zero_two k hk)
    (fun j hj1 hj2 => by
      rw [powerForm_apply]
      split_ifs <;> first | rfl | (exfalso; omega)) s (by omega)
  by_cases hse : s + 5 = 2 ^ k
  · rw [show (if s + 5 = 2 ^ k then (0 : ZMod 2) else 1) = 0 by simp [hse]]
    have hse' : (s : ℤ) + 5 = 2 ^ k := by exact_mod_cast hse
    rcases hc with rfl | rfl
    · rw [show (0 : ℤ) = -2 ^ k + 5 + s by omega]
      exact h1
    · rw [show (3 : ℤ) = 2 ^ k - 2 - s by omega]
      exact h2
  · rw [show (if s + 5 = 2 ^ k then (0 : ZMod 2) else 1) = 1 by simp [hse]]
    have hse' : (s : ℤ) + 5 < 2 ^ k := by
      have : s + 5 < 2 ^ k := by omega
      exact_mod_cast this
    exact h3 c (by rcases hc with rfl | rfl <;> omega) (by rcases hc with rfl | rfl <;> omega)

/-- (private) the column of the seed `1011` at the cell `0` or the cell `3` is not eventually
periodic. -/
private theorem not_eventuallyPeriodic_column_1011_cell (c : ℤ) (hc : c = 0 ∨ c = 3) :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 0, 1, 1]) c) := by
  apply not_eventuallyPeriodic_of_late_zero_of_late_one_runs
  · intro T
    refine ⟨(2 ^ (T + 3) - 5) + 2 ^ (T + 3), ?_, ?_⟩
    · have := Nat.lt_two_pow_self (n := T + 3)
      have h8 : 8 ≤ 2 ^ (T + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (T + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · change ((finRule f182 hq182)^[(2 ^ (T + 3) - 5) + 2 ^ (T + 3)] (listSeed [1, 0, 1, 1])) c = 0
      have h8 : 8 ≤ 2 ^ (T + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (T + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [iterate_f182_seed1011_run (T + 3) (by omega) c hc (2 ^ (T + 3) - 5) (by omega)]
      split_ifs <;> first | rfl | omega
  · intro n T
    have hlt := Nat.lt_two_pow_self (n := n + T + 6)
    refine ⟨2 ^ (n + T + 6), by omega, fun r hr => ?_⟩
    change ((finRule f182 hq182)^[2 ^ (n + T + 6) + r] (listSeed [1, 0, 1, 1])) c = 1
    rw [show 2 ^ (n + T + 6) + r = r + 2 ^ (n + T + 6) by omega,
      iterate_f182_seed1011_run (n + T + 6) (by omega) c hc r (by omega)]
    split_ifs <;> first | rfl | omega

private theorem listSeed_1011_cells : listSeed [1, 0, 1, 1] =
    Finsupp.single (0 : ℤ) 1 + Finsupp.single 2 1 + Finsupp.single 3 1 := by
  simp [listSeed, Finset.sum_range_succ]

private theorem listSeed_1101_cells : listSeed [1, 1, 0, 1] =
    Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1 + Finsupp.single 3 1 := by
  simp [listSeed, Finset.sum_range_succ]

/-- (private) the seed `1101` is the seed `1011` reflected about the cell `3 / 2`. -/
private theorem coe_listSeed_1101 :
    ⇑(listSeed [1, 1, 0, 1]) = fun j => ⇑(listSeed [1, 0, 1, 1]) (3 - j) := by
  funext j
  rw [listSeed_1101_cells, listSeed_1011_cells]
  simp only [add_apply, Finsupp.single_apply]
  split_ifs <;> first | omega | rfl

/-- (private) rule `182` is mirror symmetric, so its steps commute with the reflection about the
cell `3 / 2`. -/
private theorem step_iterate_reflect (t : ℕ) : ∀ x : ℤ → ZMod 2,
    (LocalRuleColumns.step f182)^[t] (fun j => x (3 - j)) =
      fun i => ((LocalRuleColumns.step f182)^[t] x) (3 - i) := by
  have hsym : ∀ a b c, f182 a b c = f182 c b a := by decide
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext i
    simp only [LocalRuleColumns.step]
    rw [show 3 - (i - 1) = 3 - i + 1 by ring, show 3 - (i + 1) = 3 - i - 1 by ring]
    exact hsym _ _ _

private theorem iterate_f182_seed1101_apply_zero (t : ℕ) :
    ((finRule f182 hq182)^[t] (listSeed [1, 1, 0, 1])) 0 =
      ((finRule f182 hq182)^[t] (listSeed [1, 0, 1, 1])) 3 := by
  have h1 := congrFun (coe_finRule_iterate f182 hq182 t (listSeed [1, 1, 0, 1])) 0
  have h2 := congrFun (coe_finRule_iterate f182 hq182 t (listSeed [1, 0, 1, 1])) 3
  rw [h2]
  refine h1.trans ?_
  rw [coe_listSeed_1101, step_iterate_reflect]
  simp

/-- **Two more leftmost columns of rule `182` that are not eventually periodic**: from each of the
seeds `1011` and `1101`, read from cell `0`, the column is set on the steps `2 ^ k` to
`2 ^ (k + 1) - 6` for every `k ≥ 3` and clear at the step `2 ^ (k + 1) - 5` ([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_f182_powers_census :
    ∀ L ∈ ([[1, 0, 1, 1], [1, 1, 0, 1]] : List (List (ZMod 2))),
      ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f182 hq182) (listSeed L) 0) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact not_eventuallyPeriodic_column_1011_cell 0 (Or.inl rfl)
  · have h : observedColumn (finRule f182 hq182) (listSeed [1, 1, 0, 1]) 0 =
        observedColumn (finRule f182 hq182) (listSeed [1, 0, 1, 1]) 3 :=
      funext iterate_f182_seed1101_apply_zero
    rw [h]
    exact not_eventuallyPeriodic_column_1011_cell 3 (Or.inr rfl)

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_seed1011_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_seed1011_two_pow

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_of_run

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_of_run_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_of_run_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f182_powers_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f182_powers_census

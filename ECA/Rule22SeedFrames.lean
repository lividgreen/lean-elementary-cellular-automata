module

public import ECA.Rule22TwoCells
public import ECA.ReproductionBracket
public import ECA.ObservedRays
import all ECA.Rule22TwoCells
import all ECA.StretchColumns
import all ECA.ObservedColumn

/-!
# Rule `22`: the frames of the seeds `10101` and `11101`, and the columns they decide
([RuleSpace] §4, the section on columns, windows and rays)

The seed `11101` is carried, at every step `2 ^ k` with `k ≥ 3`, to its four cells `2 ^ k` to the
left of where they began together with one cell at `2 ^ k + 4` (`iterate_f22_seed11101_two_pow`):
the orbit of the seed moved left and the orbit of the single cell run apart until the last step,
where they meet across one clear cell as the two cells of `iterate_f22_two_cells` do. Cell `0` is
read, between `2 ^ k` and `2 ^ (k + 1)`, only by the seed's orbit moved left, whose right end has
from step `4` on a period-two pattern, and the column is set exactly at `0`, `2`, `4`, `5`, `7`,
`12` and `13` and at `2 ^ k - 4` and `2 ^ k - 3` for `k ≥ 5`
(`observedColumn_f22_seed11101_eq_one_iff`).
The seed `10101` is carried in two steps to the three cells `-2`, `2` and `6`, which lie in one
coset of `4ℤ`, where two steps of rule `22` are two steps of rule `90`; at step `2 ^ k + 2`,
`k ≥ 3`, the state is the three cells moved `2 ^ k` to the left and to the right
(`iterate_f22_seed10101_two_pow_add_two`), and the column at cell `0` is set exactly at `0`, `1`,
`2 ^ k` and `2 ^ k + 1` for `k ≥ 3` and at `2 ^ k - 4` and `2 ^ k - 3` for `k ≥ 4`
(`observedColumn_f22_seed10101_eq_one_iff`). Neither column is eventually periodic
(`not_eventuallyPeriodic_observedColumn_f22_seedFrames`).

## Main results

* `iterate_f22_seed11101_two_pow` — the frame of the seed `11101` at the steps `2 ^ k`, `k ≥ 3`.
* `observedColumn_f22_seed11101_eq_one_iff` — the column at cell `0` from the seed `11101`.
* `iterate_f22_seed10101_two_pow_add_two` — the frame of the seed `10101` at the steps
  `2 ^ k + 2`, `k ≥ 3`.
* `observedColumn_f22_seed10101_eq_one_iff` — the column at cell `0` from the seed `10101`.
* `not_eventuallyPeriodic_observedColumn_f22_seedFrames` — **two more seeds whose columns at
  cell `0` are not eventually periodic**: `10101` and `11101`.
-/

open private zmod2_cases SetExactly.ne_zero setExactly_single iterate_f22_add_weak
  finRule_iterate_support from ECA.Rule22TwoCells
open private coe_iterate_listSeed from ECA.StretchColumns
open private iterate_translate FiniteConfiguration.translate_apply_sub from ECA.ObservedColumn

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

-- Shorthand for `FiniteConfiguration.translate`, which Mathlib's root-level `translate` can
-- make ambiguous.
local notation "τ" => FiniteConfiguration.translate

/-! ## Reading the orbit of a list seed -/

private theorem iterate_listSeed_apply (L : List (ZMod 2)) (t : ℕ) (i : ℤ) :
    ((finRule f22 hq22)^[t] (listSeed L)) i = listVal ((simStep f22)^[t] L) (i + t) := by
  have := congrFun (coe_iterate_listSeed f22 hq22 L t) i
  simpa [listConfig, sub_neg_eq_add] using this

private theorem listVal_ne_zero_bounds (L : List (ZMod 2)) (j : ℤ) (h : listVal L j ≠ 0) :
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
private theorem iterate_listSeed_eq_of_window (L : List (ZMod 2)) (t n : ℕ)
    (hn : ((simStep f22)^[t] L).length = n) (z : FiniteConfiguration)
    (hz : ∀ i, z i ≠ 0 → -(t : ℤ) ≤ i ∧ i < -(t : ℤ) + n)
    (h : ∀ j : Fin n, listVal ((simStep f22)^[t] L) j = z (-(t : ℤ) + j)) :
    (finRule f22 hq22)^[t] (listSeed L) = z := by
  ext i
  rw [iterate_listSeed_apply]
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
    have := listVal_ne_zero_bounds _ _ hne
    rw [hn] at this
    exact hi ⟨by omega, by omega⟩

/-! ## The seed `11101` -/

/-- (private) the four cells of the seed `11101`, placed at `c`. -/
private noncomputable def seedAt (c : ℤ) : FiniteConfiguration :=
  Finsupp.single c 1 + Finsupp.single (c + 1) 1 + Finsupp.single (c + 2) 1 +
    Finsupp.single (c + 4) 1

private theorem listSeed_11101 : listSeed [1, 1, 1, 0, 1] = seedAt 0 := by
  simp [listSeed, seedAt, Finset.sum_range_succ]

private theorem translate_single (d a : ℤ) :
    τ d (Finsupp.single a (1 : ZMod 2)) = Finsupp.single (a + d) 1 := by
  simp [FiniteConfiguration.translate, Finsupp.mapDomain_single]

private theorem translate_add (d : ℤ) (x y : FiniteConfiguration) :
    τ d (x + y) = τ d x + τ d y := by
  simp [FiniteConfiguration.translate, Finsupp.mapDomain_add]

private theorem translate_seedAt (d c : ℤ) : τ d (seedAt c) = seedAt (c + d) := by
  simp only [seedAt, translate_add, translate_single]
  rw [show c + 1 + d = c + d + 1 by ring, show c + 2 + d = c + d + 2 by ring,
    show c + 4 + d = c + d + 4 by ring]

private theorem frame11101_base :
    (finRule f22 hq22)^[2 ^ 3] (seedAt 0) = Finsupp.single (-2 ^ 3) 1 +
      Finsupp.single (-2 ^ 3 + 1) 1 + Finsupp.single (-2 ^ 3 + 2) 1 +
      Finsupp.single (-2 ^ 3 + 4) 1 + Finsupp.single (2 ^ 3 + 4) 1 := by
  rw [← listSeed_11101]
  refine iterate_listSeed_eq_of_window _ _ 21 (by decide +kernel) _ ?_ ?_
  · intro i hi
    by_contra hc
    apply hi
    simp only [add_apply, Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  · simp only [add_apply, Finsupp.single_apply]
    decide +kernel


private theorem single_add_self (a : ℤ) :
    (Finsupp.single a (1 : ZMod 2) : FiniteConfiguration) + Finsupp.single a 1 = 0 := by
  rw [← Finsupp.single_add]
  have : (1 : ZMod 2) + 1 = 0 := by decide
  rw [this, Finsupp.single_zero]

private theorem single_ne_zero_iff (a i : ℤ) :
    (Finsupp.single a (1 : ZMod 2) : FiniteConfiguration) i ≠ 0 ↔ i = a :=
  (setExactly_single a).ne_zero i

private theorem seedAt_ne_zero (c i : ℤ) (h : seedAt c i ≠ 0) :
    i = c ∨ i = c + 1 ∨ i = c + 2 ∨ i = c + 4 := by
  by_contra hc
  apply h
  simp only [seedAt, add_apply, Finsupp.single_apply]
  split_ifs <;> first | (exfalso; omega) | simp

private theorem iterate_single_two_pow (k : ℕ) (hk : 2 ≤ k) (c : ℤ) :
    (finRule f22 hq22)^[2 ^ k] (Finsupp.single c 1) =
      Finsupp.single (c - 2 ^ k) 1 + Finsupp.single (c + 2 ^ k) 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have e : 2 ^ k = 1 + (2 ^ k - 1) := by omega
  rw [e, Function.iterate_add_apply, iterate_f22_single k hk, Function.iterate_one,
    finRule_f22_pattern22 k hk]

private theorem frame11101_succ (k : ℕ) (hk : 3 ≤ k)
    (ih : (finRule f22 hq22)^[2 ^ k] (seedAt 0) =
      seedAt (-2 ^ k) + Finsupp.single (2 ^ k + 4) 1) :
    (finRule f22 hq22)^[2 ^ (k + 1)] (seedAt 0) =
      seedAt (-2 ^ (k + 1)) + Finsupp.single (2 ^ (k + 1) + 4) 1 := by
  have ih' := ih
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [h2, Function.iterate_add_apply, ih]
  have hsep : ∀ i j, seedAt (-2 ^ k) i ≠ 0 → (Finsupp.single (2 ^ k + 4 : ℤ) 1 :
      FiniteConfiguration) j ≠ 0 → i + 2 * ((2 ^ k : ℕ) : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := seedAt_ne_zero _ _ hi
    have h2 := (single_ne_zero_iff _ _).mp hj
    push_cast
    omega
  rw [iterate_f22_add_weak _ _ _ hsep]
  have hX : seedAt (-2 ^ k) = τ (-2 ^ k) (seedAt 0) := by
    rw [translate_seedAt]
    simp
  rw [hX, iterate_translate (fun d s => LocalRule.finRule_translate f22 hq22 d s), ih,
    translate_add, translate_seedAt, translate_single, iterate_single_two_pow k (by omega)]
  have e1' : -(2 : ℤ) ^ k + -2 ^ k = -2 ^ (k + 1) := by ring
  have e2 : (2 : ℤ) ^ k + 4 + -2 ^ k = 4 := by ring
  have e3 : (2 : ℤ) ^ k + 4 - 2 ^ k = 4 := by ring
  have e4 : (2 : ℤ) ^ k + 4 + 2 ^ k = 2 ^ (k + 1) + 4 := by ring
  have e5 : ∀ S T a : FiniteConfiguration, a + a = 0 → S + a + (a + T) = S + T := by
    intro S T a haa
    rw [add_assoc, ← add_assoc a a T, haa, zero_add]
  rw [e1', e2, e3, e4]
  exact e5 _ _ _ (single_add_self 4)

/-- **The frame of the seed `11101`**: at every step `2 ^ k`, `k ≥ 3`, rule `22` has carried the
seed `11101` to its four cells `2 ^ k` to the left of where they began together with one cell at
`2 ^ k + 4`; the seed's orbit moved left and the single cell's orbit run apart until the last
step, where they meet across one clear cell as in `iterate_f22_two_cells` at `e = 0`
([RuleSpace] §4). -/
theorem iterate_f22_seed11101_two_pow (k : ℕ) (hk : 3 ≤ k) :
    (finRule f22 hq22)^[2 ^ k] (listSeed [1, 1, 1, 0, 1]) =
      Finsupp.single (-2 ^ k) 1 + Finsupp.single (-2 ^ k + 1) 1 + Finsupp.single (-2 ^ k + 2) 1 +
        Finsupp.single (-2 ^ k + 4) 1 + Finsupp.single (2 ^ k + 4) 1 := by
  rw [listSeed_11101]
  have key : (finRule f22 hq22)^[2 ^ k] (seedAt 0) =
      seedAt (-2 ^ k) + Finsupp.single (2 ^ k + 4) 1 := by
    induction k, hk using Nat.le_induction with
    | base => exact frame11101_base
    | succ k hk ih => exact frame11101_succ k hk ih
  rw [key]
  rfl


/-! ## The column from the seed `11101` -/

private theorem natCast_zmod2_of_even (r : ℕ) (h : r % 2 = 0) : (r : ZMod 2) = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, r = 2 * q := ⟨r / 2, by omega⟩
  rw [hq]
  push_cast
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_mul]

private theorem natCast_zmod2_of_odd (r : ℕ) (h : r % 2 = 1) : (r : ZMod 2) = 1 := by
  obtain ⟨q, hq⟩ : ∃ q, r = 2 * q + 1 := ⟨r / 2, by omega⟩
  rw [hq]
  push_cast
  have : (2 : ZMod 2) = 0 := by decide
  rw [this, zero_mul, zero_add]

private theorem step_cells (x : FiniteConfiguration) (i p q r : ℤ) (hp : i - 1 = p) (hq : i = q)
    (hr : i + 1 = r) : finRule f22 hq22 x i = f22 (x p) (x q) (x r) := by
  subst hp hq hr
  exact finRule_apply f22 hq22 x _

private theorem support_le_11101 (t : ℕ) (i : ℤ) (h : (finRule f22 hq22)^[t] (seedAt 0) i ≠ 0) :
    i ≤ 4 + t := by
  obtain ⟨j, hj, h1, h2⟩ := finRule_iterate_support f22 hq22 _ t i h
  have := seedAt_ne_zero 0 j hj
  omega

private theorem zero_of_gt_11101 (t : ℕ) (i : ℤ) (h : 4 + (t : ℤ) < i) :
    (finRule f22 hq22)^[t] (seedAt 0) i = 0 := by
  by_contra hne
  have := support_le_11101 t i hne
  omega

/-- The right end of the orbit of the seed `11101`: from step `4` on, the four cells below the
front are set, set, `t` odd, `t` odd, clear read downwards from the front's cell. -/
private theorem edge11101 (t : ℕ) (ht : 4 ≤ t) :
    (finRule f22 hq22)^[t] (seedAt 0) (t + 4) = 1 ∧
    (finRule f22 hq22)^[t] (seedAt 0) (t + 3) = (t : ZMod 2) ∧
    (finRule f22 hq22)^[t] (seedAt 0) (t + 2) = (t : ZMod 2) ∧
    (finRule f22 hq22)^[t] (seedAt 0) (t + 1) = 0 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [← listSeed_11101]
    simp only [iterate_listSeed_apply]
    decide +kernel
  | succ t ht ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have z5 := zero_of_gt_11101 t (t + 5) (by omega)
    have z6 := zero_of_gt_11101 t (t + 6) (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (step_cells _ _ ((t : ℤ) + 4) ((t : ℤ) + 5) ((t : ℤ) + 6) (by push_cast; ring)
        (by push_cast; ring) (by push_cast; ring)).trans ?_
      rw [h0, z5, z6]
      decide
    · refine (step_cells _ _ ((t : ℤ) + 3) ((t : ℤ) + 4) ((t : ℤ) + 5) (by push_cast; ring)
        (by push_cast; ring) (by push_cast; ring)).trans ?_
      rw [h1, h0, z5]
      push_cast
      generalize (t : ZMod 2) = a
      revert a
      decide
    · refine (step_cells _ _ ((t : ℤ) + 2) ((t : ℤ) + 3) ((t : ℤ) + 4) (by push_cast; ring)
        (by push_cast; ring) (by push_cast; ring)).trans ?_
      rw [h2, h1, h0]
      push_cast
      generalize (t : ZMod 2) = a
      revert a
      decide
    · refine (step_cells _ _ ((t : ℤ) + 1) ((t : ℤ) + 2) ((t : ℤ) + 3) (by push_cast; ring)
        (by push_cast; ring) (by push_cast; ring)).trans ?_
      rw [h3, h2, h1]
      generalize (t : ZMod 2) = a
      revert a
      decide

private theorem column11101_block (K r : ℕ) (hK : 3 ≤ K) (hr : r ≤ 2 ^ K) :
    (finRule f22 hq22)^[r + 2 ^ K] (seedAt 0) 0 = (finRule f22 hq22)^[r] (seedAt 0) (2 ^ K) := by
  have hframe : (finRule f22 hq22)^[2 ^ K] (seedAt 0) =
      seedAt (-2 ^ K) + Finsupp.single (2 ^ K + 4) 1 := by
    have := iterate_f22_seed11101_two_pow K hK
    rw [listSeed_11101] at this
    rw [this]
    rfl
  rw [Function.iterate_add_apply, hframe]
  have hsep : ∀ i j, seedAt (-2 ^ K) i ≠ 0 → (Finsupp.single (2 ^ K + 4 : ℤ) 1 :
      FiniteConfiguration) j ≠ 0 → i + 2 * (r : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := seedAt_ne_zero _ _ hi
    have h2 := (single_ne_zero_iff _ _).mp hj
    have hr' : (r : ℤ) ≤ 2 ^ K := by exact_mod_cast hr
    omega
  rw [iterate_f22_add_weak _ _ _ hsep, add_apply]
  have hY : (finRule f22 hq22)^[r] (Finsupp.single (2 ^ K + 4 : ℤ) 1) 0 = 0 := by
    by_contra hne
    obtain ⟨i, hi, h1, h2⟩ := finRule_iterate_support f22 hq22 _ r 0 hne
    have := (single_ne_zero_iff _ _).mp hi
    have hr' : (r : ℤ) ≤ 2 ^ K := by exact_mod_cast hr
    omega
  have hX : seedAt (-2 ^ K) = τ (-2 ^ K) (seedAt 0) := by
    rw [translate_seedAt]
    simp
  rw [hY, add_zero, hX, iterate_translate (fun d s => LocalRule.finRule_translate f22 hq22 d s),
    FiniteConfiguration.translate_apply_sub]
  congr 1
  ring

private theorem column11101_block_iff (K r : ℕ) (hK : 3 ≤ K) (hr : r < 2 ^ K) :
    (finRule f22 hq22)^[r + 2 ^ K] (seedAt 0) 0 = 1 ↔ r + 4 = 2 ^ K ∨ r + 3 = 2 ^ K := by
  rw [column11101_block K r hK hr.le]
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have h2 : 2 ^ (K' + 1) = 2 * 2 ^ K' := by ring
  have h8 : 8 ≤ 2 ^ (K' + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hK
    simpa using this
  by_cases h4 : r + 4 < 2 ^ (K' + 1)
  · have hlt : ((r + 4 : ℕ) : ℤ) < ((2 ^ (K' + 1) : ℕ) : ℤ) := by exact_mod_cast h4
    push_cast at hlt
    rw [zero_of_gt_11101 r _ (by omega)]
    constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      omega
  · have hcases : 2 ^ (K' + 1) = r + 4 ∨ 2 ^ (K' + 1) = r + 3 ∨ 2 ^ (K' + 1) = r + 2 ∨
        2 ^ (K' + 1) = r + 1 := by omega
    obtain ⟨e0, e1, e2, e3⟩ := edge11101 r (by omega)
    rcases hcases with h | h | h | h
    · have hz : (2 : ℤ) ^ (K' + 1) = r + 4 := by exact_mod_cast h
      rw [hz, e0]
      exact ⟨fun _ => Or.inl h.symm, fun _ => rfl⟩
    · have hz : (2 : ℤ) ^ (K' + 1) = r + 3 := by exact_mod_cast h
      rw [hz, e1, natCast_zmod2_of_odd r (by omega)]
      exact ⟨fun _ => Or.inr h.symm, fun _ => rfl⟩
    · have hz : (2 : ℤ) ^ (K' + 1) = r + 2 := by exact_mod_cast h
      rw [hz, e2, natCast_zmod2_of_even r (by omega)]
      exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩
    · have hz : (2 : ℤ) ^ (K' + 1) = r + 1 := by exact_mod_cast h
      rw [hz, e3]
      exact ⟨fun h' => absurd h' (by decide), fun h' => by omega⟩

private theorem pow_trichotomy (K k : ℕ) :
    (k ≤ K ∧ 2 ^ k ≤ 2 ^ K) ∨ k = K + 1 ∨ (K + 2 ≤ k ∧ 4 * 2 ^ K ≤ 2 ^ k) := by
  rcases lt_trichotomy k (K + 1) with h | h | h
  · exact Or.inl ⟨by omega, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
    calc 4 * 2 ^ K = 2 ^ (K + 2) := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem le_two_pow_of_le (a K : ℕ) (h : a ≤ K) : 2 ^ a ≤ 2 ^ K :=
  Nat.pow_le_pow_right (by norm_num) h

private theorem three_le_log_two {t : ℕ} (ht : 8 ≤ t) : 3 ≤ Nat.log 2 t := by
  by_contra hc
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) t
  have h2 := le_two_pow_of_le (Nat.log 2 t + 1) 3 (by omega)
  omega

/-- **The column of the seed `11101` at cell `0`**: set at the steps `0`, `2`, `4`, `5`, `7`, `12`
and `13` and, from `2 ^ 5 - 4` on, at the two steps `2 ^ k - 4` and `2 ^ k - 3`, and nowhere else
([RuleSpace] §4). Between `2 ^ K` and `2 ^ (K + 1)` cell `0` is read only by the seed's orbit moved
`2 ^ K` to the left, until the cell `2 ^ K + 4`'s light cone arrives after `2 ^ (K + 1)`, and the
seed's orbit has at its right end, from step `4` on, the four cells below its front set as
`1`, `t`, `t`, `0` in `ZMod 2`. -/
theorem observedColumn_f22_seed11101_eq_one_iff (t : ℕ) :
    observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 0, 1]) 0 t = 1 ↔
      t ∈ ({0, 2, 4, 5, 7, 12, 13} : Finset ℕ) ∨
        ∃ k, 5 ≤ k ∧ (t + 4 = 2 ^ k ∨ t + 3 = 2 ^ k) := by
  have hobs : observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 0, 1]) 0 t =
      (finRule f22 hq22)^[t] (seedAt 0) 0 := by
    rw [listSeed_11101]
    rfl
  rw [hobs]
  by_cases ht : t < 8
  · have key : ∀ t < 8, listVal ((simStep f22)^[t] [1, 1, 1, 0, 1]) ((0 : ℤ) + t) = 1 ↔
        t ∈ ({0, 2, 4, 5, 7} : Finset ℕ) := by decide +kernel
    have h1 : (finRule f22 hq22)^[t] (seedAt 0) 0 =
        listVal ((simStep f22)^[t] [1, 1, 1, 0, 1]) ((0 : ℤ) + t) := by
      rw [← listSeed_11101, iterate_listSeed_apply]
    rw [h1, key t ht]
    constructor
    · intro h
      left
      revert h
      interval_cases t <;> decide
    · rintro (h | ⟨k, hk, h⟩)
      · revert h
        interval_cases t <;> decide
      · have := le_two_pow_of_le 5 k hk
        omega
  · have ht8 : 8 ≤ t := by omega
    have hK3 := three_le_log_two ht8
    have hk1 : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
    have hk2 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
    generalize Nat.log 2 t = K at hK3 hk1 hk2
    have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    have hP8 : 8 ≤ 2 ^ K := by
      have := le_two_pow_of_le 3 K hK3
      simpa using this
    obtain ⟨r, hr⟩ : ∃ r, t = r + 2 ^ K := ⟨t - 2 ^ K, by omega⟩
    have hrlt : r < 2 ^ K := by omega
    have hb := column11101_block_iff K r hK3 hrlt
    rw [← hr] at hb
    rw [hb]
    constructor
    · intro h
      have h' : t + 4 = 2 ^ (K + 1) ∨ t + 3 = 2 ^ (K + 1) := by omega
      by_cases hK5 : 5 ≤ K + 1
      · exact Or.inr ⟨K + 1, hK5, h'⟩
      · have hK : K = 3 := by omega
        subst hK
        have : t = 12 ∨ t = 13 := by omega
        left
        rcases this with rfl | rfl <;> decide
    · rintro (hm | ⟨k, hk5, hk⟩)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have hK : K = 3 := by
          by_contra hne
          have := le_two_pow_of_le 4 K (by omega)
          omega
        subst hK
        omega
      · rcases pow_trichotomy K k with ⟨h1, h2'⟩ | h1 | ⟨h1, h2'⟩
        · omega
        · subst h1
          omega
        · omega


/-! ## The seed `10101` -/

/-- (private) the three cells `-2`, `2` and `6`, in one coset of `4ℤ`, where the seed `10101`
stands after two steps. -/
private noncomputable def threeCells : FiniteConfiguration :=
  Finsupp.single (-2) 1 + Finsupp.single 2 1 + Finsupp.single 6 1

private theorem threeCells_ne_zero (i : ℤ) (h : threeCells i ≠ 0) : i = -2 ∨ i = 2 ∨ i = 6 := by
  by_contra hc
  apply h
  simp only [threeCells, add_apply, Finsupp.single_apply]
  split_ifs <;> first | (exfalso; omega) | simp

private theorem supportInCoset_threeCells : Rule22Sparse.SupportInCoset 4 ⇑threeCells := by
  intro i j hi hj
  rcases threeCells_ne_zero i hi with h1 | h1 | h1 <;>
    rcases threeCells_ne_zero j hj with h2 | h2 | h2 <;> omega

private theorem iterate_two_listSeed_10101 :
    (finRule f22 hq22)^[2] (listSeed [1, 0, 1, 0, 1]) = threeCells := by
  refine iterate_listSeed_eq_of_window _ _ 9 (by decide +kernel) _ ?_ ?_
  · intro i hi
    by_contra hc
    apply hi
    simp only [threeCells, add_apply, Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  · simp only [threeCells, add_apply, Finsupp.single_apply]
    decide +kernel

private theorem single_apply_sub (c d i : ℤ) :
    (Finsupp.single c (1 : ZMod 2) : FiniteConfiguration) (i - d) =
      Finsupp.single (c + d) 1 i := by
  simp only [Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem single_apply_add (c d i : ℤ) :
    (Finsupp.single c (1 : ZMod 2) : FiniteConfiguration) (i + d) =
      Finsupp.single (c - d) 1 i := by
  simp only [Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **The frame of the seed `10101`**: at step `2 ^ k + 2`, `k ≥ 3`, rule `22` has carried the seed
`10101` to the three cells `-2`, `2` and `6`, each moved `2 ^ k` to the left and `2 ^ k` to the
right. Two steps give the three cells, which lie in one coset of `4ℤ`, so from there rule `22`
is rule `90` at even times, and rule `90`'s `2 ^ k`-th iterate adds the two translates
([RuleSpace] §4). -/
theorem iterate_f22_seed10101_two_pow_add_two (k : ℕ) (hk : 3 ≤ k) :
    (finRule f22 hq22)^[2 ^ k + 2] (listSeed [1, 0, 1, 0, 1]) =
      Finsupp.single (-2 - 2 ^ k) 1 + Finsupp.single (-2 + 2 ^ k) 1 +
        Finsupp.single (2 - 2 ^ k) 1 + Finsupp.single (2 + 2 ^ k) 1 +
        Finsupp.single (6 - 2 ^ k) 1 + Finsupp.single (6 + 2 ^ k) 1 := by
  rw [Function.iterate_add_apply, iterate_two_listSeed_10101]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
  rw [e, finRule_f22_iterate_two_mul_eq_f90 _ supportInCoset_threeCells, ← e]
  ext i
  rw [iterate_two_pow_f90 (k' + 1) threeCells i]
  simp only [threeCells, add_apply, single_apply_sub, single_apply_add]
  abel


/-! ## The column from the seed `10101` -/

/-- (private) rule `90`'s orbit of the three cells. -/
private noncomputable def orbit90 (m : ℕ) : FiniteConfiguration :=
  (finRule f90 hq90)^[m] threeCells

private theorem orbit90_succ_apply (m : ℕ) (i : ℤ) :
    orbit90 (m + 1) i = orbit90 m (i - 1) + orbit90 m (i + 1) := by
  unfold orbit90
  rw [Function.iterate_succ_apply', finRule_apply]
  rfl

private theorem orbit90_zero_apply (i : ℤ) : orbit90 0 i = threeCells i := rfl

private theorem orbit90_support (m : ℕ) (i : ℤ) (h : orbit90 m i ≠ 0) :
    -2 - (m : ℤ) ≤ i ∧ i ≤ 6 + m := by
  induction m generalizing i with
  | zero =>
    rw [orbit90_zero_apply] at h
    have := threeCells_ne_zero i h
    push_cast
    omega
  | succ m ih =>
    rw [orbit90_succ_apply] at h
    by_contra hc
    apply h
    have h1 : orbit90 m (i - 1) = 0 := by
      by_contra hne
      have := ih _ hne
      omega
    have h2 : orbit90 m (i + 1) = 0 := by
      by_contra hne
      have := ih _ hne
      omega
    rw [h1, h2, add_zero]

private theorem orbit90_edges (m : ℕ) :
    orbit90 m (6 + m) = 1 ∧ orbit90 m (4 + m) = (m : ZMod 2) ∧
      orbit90 m (2 + m) = 1 + ((m / 2 : ℕ) : ZMod 2) ∧ orbit90 m (-2 - m) = 1 := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [orbit90_zero_apply, threeCells, add_apply, Finsupp.single_apply]
      decide
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have z1 : orbit90 m (8 + m) = 0 := by
      by_contra hne
      have := orbit90_support m _ hne
      omega
    have z2 : orbit90 m (-4 - m) = 0 := by
      by_contra hne
      have := orbit90_support m _ hne
      omega
    have c : ((m + 1 : ℕ) : ℤ) = m + 1 := by push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [orbit90_succ_apply, c, show (6 : ℤ) + (m + 1) - 1 = 6 + m by ring,
        show (6 : ℤ) + (m + 1) + 1 = 8 + m by ring, h1, z1]
      simp
    · rw [orbit90_succ_apply, c, show (4 : ℤ) + (m + 1) - 1 = 4 + m by ring,
        show (4 : ℤ) + (m + 1) + 1 = 6 + m by ring, h2, h1]
      push_cast
      rfl
    · rw [orbit90_succ_apply, c, show (2 : ℤ) + (m + 1) - 1 = 2 + m by ring,
        show (2 : ℤ) + (m + 1) + 1 = 4 + m by ring, h3, h2]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · rw [natCast_zmod2_of_even m hm, show (m + 1) / 2 = m / 2 by omega]
        simp
      · rw [natCast_zmod2_of_odd m hm, show (m + 1) / 2 = m / 2 + 1 by omega]
        push_cast
        have : ∀ a : ZMod 2, 1 + a + 1 = 1 + (a + 1) := by decide
        exact this _
    · rw [orbit90_succ_apply, c, show -2 - ((m : ℤ) + 1) - 1 = -4 - m by ring,
        show -2 - ((m : ℤ) + 1) + 1 = -2 - m by ring, h4, z2]
      simp

private theorem orbit90_odd (j : ℕ) (i : ℤ) (hi : i % 2 = 1) : orbit90 (2 * j) i = 0 := by
  induction j generalizing i with
  | zero =>
    rw [Nat.mul_zero, orbit90_zero_apply]
    by_contra hne
    have := threeCells_ne_zero i hne
    omega
  | succ j ih =>
    have e : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    rw [e, orbit90_succ_apply, orbit90_succ_apply, orbit90_succ_apply,
      ih (i - 1 - 1) (by omega), ih (i - 1 + 1) (by omega), ih (i + 1 - 1) (by omega),
      ih (i + 1 + 1) (by omega)]
    simp


private theorem supportInCoset_orbit90 (j : ℕ) :
    Rule22Sparse.SupportInCoset 4 ⇑(orbit90 (2 * j)) := by
  have h := Rule22Sparse.supportInCoset_iterate_step_rule22_two_mul
    (x := ⇑threeCells) supportInCoset_threeCells j
  have e : (finRule f22 hq22)^[2 * j] threeCells = orbit90 (2 * j) :=
    finRule_f22_iterate_two_mul_eq_f90 _ supportInCoset_threeCells j
  rw [← e, coe_finRule_iterate, f22_eq_rule22]
  exact h

private theorem column10101_eq_orbit (j : ℕ) :
    ((finRule f22 hq22)^[2 * j + 2] (listSeed [1, 0, 1, 0, 1])) 0 = orbit90 (2 * j) 0 ∧
    ((finRule f22 hq22)^[2 * j + 3] (listSeed [1, 0, 1, 0, 1])) 0 = orbit90 (2 * j) 0 := by
  have e : (finRule f22 hq22)^[2 * j] threeCells = orbit90 (2 * j) :=
    finRule_f22_iterate_two_mul_eq_f90 _ supportInCoset_threeCells j
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_add_apply, iterate_two_listSeed_10101, e]
  · rw [show 2 * j + 3 = (2 * j + 1) + 2 by ring, Function.iterate_add_apply,
      iterate_two_listSeed_10101, Function.iterate_succ_apply', e, finRule_apply, f22_eq_rule22]
    have hz := supportInCoset_orbit90 j
    have h := Rule22Sparse.step_rule22_eq_of_supportInCoset hz 0
    change Rule22Sparse.rule22 _ _ _ = _ at h
    rw [h, orbit90_odd j (0 - 1) (by omega), orbit90_odd j (0 + 1) (by omega)]
    simp

private theorem orbit90_add (K m : ℕ) :
    orbit90 (2 ^ K + m) 0 = orbit90 m (0 - 2 ^ K) + orbit90 m (0 + 2 ^ K) := by
  unfold orbit90
  rw [Function.iterate_add_apply, iterate_two_pow_f90]

private theorem orbit90_even (n : ℕ) (h8 : 8 ≤ n) (he : n % 2 = 0) :
    ∃ K, 3 ≤ K ∧ 2 ^ K ≤ n ∧ n < 2 ^ (K + 1) ∧
      (orbit90 n 0 = 1 ↔ (n + 6 = 2 ^ (K + 1) ∨ n + 2 = 2 ^ (K + 1))) := by
  have hK3 := three_le_log_two h8
  have hk1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  generalize Nat.log 2 n = K at hK3 hk1 hk2
  refine ⟨K, hK3, hk1, hk2, ?_⟩
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 3 := ⟨K - 3, by omega⟩
  have h4 : 2 ^ (K' + 3) = 8 * 2 ^ K' := by ring
  have h2 : 2 ^ (K' + 3 + 1) = 16 * 2 ^ K' := by ring
  have hP : 1 ≤ 2 ^ K' := Nat.one_le_two_pow
  obtain ⟨m, hm⟩ : ∃ m, n = 2 ^ (K' + 3) + m := ⟨n - 2 ^ (K' + 3), by omega⟩
  have hmlt : m < 2 ^ (K' + 3) := by omega
  have hme : m % 2 = 0 := by omega
  rw [hm, orbit90_add]
  have hZ : (2 : ℤ) ^ (K' + 3) = ((2 ^ (K' + 3) : ℕ) : ℤ) := by push_cast; ring
  by_cases hlt : m + 6 < 2 ^ (K' + 3)
  · have hx1 : orbit90 m (0 - 2 ^ (K' + 3)) = 0 := by
      by_contra hne
      have := orbit90_support m _ hne
      omega
    have hx2 : orbit90 m (0 + 2 ^ (K' + 3)) = 0 := by
      by_contra hne
      have := orbit90_support m _ hne
      omega
    rw [hx1, hx2]
    exact ⟨fun h => by simp at h, fun h => by omega⟩
  · have hcases : 2 ^ (K' + 3) = m + 6 ∨ 2 ^ (K' + 3) = m + 4 ∨ 2 ^ (K' + 3) = m + 2 := by
      omega
    obtain ⟨e1, e2, e3, e4⟩ := orbit90_edges m
    rcases hcases with h | h | h
    · have hz : (2 : ℤ) ^ (K' + 3) = m + 6 := by rw [hZ]; exact_mod_cast h
      rw [show (0 : ℤ) - 2 ^ (K' + 3) = -6 - m by omega,
        show (0 : ℤ) + 2 ^ (K' + 3) = 6 + m by omega]
      have hx : orbit90 m (-6 - m) = 0 := by
        by_contra hne
        have := orbit90_support m _ hne
        omega
      rw [hx, e1]
      exact ⟨fun _ => Or.inl (by omega), fun _ => by simp⟩
    · have hz : (2 : ℤ) ^ (K' + 3) = m + 4 := by rw [hZ]; exact_mod_cast h
      rw [show (0 : ℤ) - 2 ^ (K' + 3) = -4 - m by omega,
        show (0 : ℤ) + 2 ^ (K' + 3) = 4 + m by omega]
      have hx : orbit90 m (-4 - m) = 0 := by
        by_contra hne
        have := orbit90_support m _ hne
        omega
      rw [hx, e2, natCast_zmod2_of_even m hme]
      exact ⟨fun h => by simp at h, fun h => by omega⟩
    · have hz : (2 : ℤ) ^ (K' + 3) = m + 2 := by rw [hZ]; exact_mod_cast h
      rw [show (0 : ℤ) - 2 ^ (K' + 3) = -2 - m by omega,
        show (0 : ℤ) + 2 ^ (K' + 3) = 2 + m by omega, e3, e4,
        natCast_zmod2_of_odd (m / 2) (by omega)]
      exact ⟨fun _ => Or.inr (by omega), fun _ => by decide⟩


private theorem column10101_iff_aux (t n K : ℕ) (hn : n % 2 = 0) (ht : t = n + 2 ∨ t = n + 3)
    (hK3 : 3 ≤ K) (h1 : 2 ^ K ≤ n) (h2 : n < 2 ^ (K + 1)) :
    (n + 6 = 2 ^ (K + 1) ∨ n + 2 = 2 ^ (K + 1)) ↔
      (t = 0 ∨ t = 1 ∨ (∃ k, 3 ≤ k ∧ (t = 2 ^ k ∨ t = 2 ^ k + 1)) ∨
        (∃ k, 4 ≤ k ∧ (t + 4 = 2 ^ k ∨ t + 3 = 2 ^ k))) := by
  have h2' : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have hP8 : 8 ≤ 2 ^ K := by
    have := le_two_pow_of_le 3 K hK3
    simpa using this
  constructor
  · intro h
    have hK4 : 4 ≤ K + 1 := by omega
    rcases h with h | h
    · rcases ht with ht | ht
      · exact Or.inr (Or.inr (Or.inr ⟨K + 1, hK4, Or.inl (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨K + 1, hK4, Or.inr (by omega)⟩))
    · rcases ht with ht | ht
      · exact Or.inr (Or.inr (Or.inl ⟨K + 1, by omega, Or.inl (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨K + 1, by omega, Or.inr (by omega)⟩))
  · rintro (h | h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · omega
    · omega
    · rcases pow_trichotomy K k with ⟨a1, a2⟩ | a1 | ⟨a1, a2⟩
      · omega
      · subst a1
        omega
      · omega
    · rcases pow_trichotomy K k with ⟨a1, a2⟩ | a1 | ⟨a1, a2⟩
      · omega
      · subst a1
        omega
      · omega

/-- **The column of the seed `10101` at cell `0`**: set at the steps `0` and `1`, at `2 ^ k` and
`2 ^ k + 1` for `k ≥ 3`, and at `2 ^ k - 4` and `2 ^ k - 3` for `k ≥ 4`, and nowhere else
([RuleSpace] §4). At the even steps `2 + 2 j` the state is rule `90`'s orbit of the three cells
at `-2`, `2` and `6`, and at the next odd step one step of rule `22` on a state supported in one
coset of `4ℤ`, which reads cell `0` through the coset cell at `0` itself; and `2 ^ K` steps of
rule `90` read cell `0` from the two cells `2 ^ K` to either side, whose orbit at the step before
has its two ends known. -/
theorem observedColumn_f22_seed10101_eq_one_iff (t : ℕ) :
    observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 0, 1]) 0 t = 1 ↔
      t = 0 ∨ t = 1 ∨ (∃ k, 3 ≤ k ∧ (t = 2 ^ k ∨ t = 2 ^ k + 1)) ∨
        (∃ k, 4 ≤ k ∧ (t + 4 = 2 ^ k ∨ t + 3 = 2 ^ k)) := by
  change (finRule f22 hq22)^[t] (listSeed [1, 0, 1, 0, 1]) 0 = 1 ↔ _
  by_cases ht : t < 10
  · have key : ∀ t < 10, listVal ((simStep f22)^[t] [1, 0, 1, 0, 1]) ((0 : ℤ) + t) = 1 ↔
        t ∈ ({0, 1, 8, 9} : Finset ℕ) := by decide +kernel
    have h1 : (finRule f22 hq22)^[t] (listSeed [1, 0, 1, 0, 1]) 0 =
        listVal ((simStep f22)^[t] [1, 0, 1, 0, 1]) ((0 : ℤ) + t) := by
      rw [iterate_listSeed_apply]
    rw [h1, key t ht]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨3, le_refl _, Or.inl (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨3, le_refl _, Or.inr (by omega)⟩))
    · rintro (h | h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have : k = 3 := by
          by_contra hne
          have := le_two_pow_of_le 4 k (by omega)
          omega
        subst this
        omega
      · have := le_two_pow_of_le 4 k hk
        omega
  · obtain ⟨j, hj⟩ : ∃ j, t = 2 * j + 2 ∨ t = 2 * j + 3 := ⟨(t - 2) / 2, by omega⟩
    obtain ⟨K, hK3, hk1, hk2, hK⟩ := orbit90_even (2 * j) (by omega) (by omega)
    have hcol : (finRule f22 hq22)^[t] (listSeed [1, 0, 1, 0, 1]) 0 = orbit90 (2 * j) 0 := by
      rcases hj with rfl | rfl
      · exact (column10101_eq_orbit j).1
      · exact (column10101_eq_orbit j).2
    rw [hcol, hK]
    exact column10101_iff_aux t (2 * j) K (by omega) hj hK3 hk1 hk2


/-! ## The two columns are not eventually periodic -/

private theorem not_eventuallyPeriodic_column_10101 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 0, 1]) 0) := by
  apply not_eventuallyPeriodic_of_late_one_of_late_zero_runs
  · intro T
    have hlt := Nat.lt_two_pow_self (n := T + 3)
    refine ⟨2 ^ (T + 3), by omega, ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 0, 1]) 0
      (2 ^ (T + 3))) with h | h
    · exfalso
      have := (observedColumn_f22_seed10101_eq_one_iff (2 ^ (T + 3))).mpr
        (Or.inr (Or.inr (Or.inl ⟨T + 3, by omega, Or.inl rfl⟩)))
      rw [h] at this
      exact absurd this (by decide)
    · exact h
  · intro n T
    have hlt := Nat.lt_two_pow_self (n := n + T + 6)
    refine ⟨2 ^ (n + T + 6) + 2, by omega, fun r hr => ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 0, 1]) 0
      (2 ^ (n + T + 6) + 2 + r)) with h | h
    · exact h
    · exfalso
      have h' := (observedColumn_f22_seed10101_eq_one_iff _).mp h
      rcases h' with h' | h' | ⟨j, hj, h'⟩ | ⟨j, hj, h'⟩
      · omega
      · omega
      · rcases pow_trichotomy (n + T + 6) j with ⟨a1, a2⟩ | a1 | ⟨a1, a2⟩
        · have : 2 ^ (n + T + 6 + 1) = 2 * 2 ^ (n + T + 6) := by ring
          omega
        · subst a1
          have : 2 ^ (n + T + 6 + 1) = 2 * 2 ^ (n + T + 6) := by ring
          omega
        · omega
      · rcases pow_trichotomy (n + T + 6) j with ⟨a1, a2⟩ | a1 | ⟨a1, a2⟩
        · omega
        · subst a1
          have : 2 ^ (n + T + 6 + 1) = 2 * 2 ^ (n + T + 6) := by ring
          omega
        · omega

private theorem not_eventuallyPeriodic_column_11101 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 0, 1]) 0) := by
  apply not_eventuallyPeriodic_of_late_one_of_late_zero_runs
  · intro T
    have hlt := Nat.lt_two_pow_self (n := T + 5)
    refine ⟨2 ^ (T + 5) - 4, by omega, ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 0, 1]) 0
      (2 ^ (T + 5) - 4)) with h | h
    · exfalso
      have := (observedColumn_f22_seed11101_eq_one_iff (2 ^ (T + 5) - 4)).mpr
        (Or.inr ⟨T + 5, le_add_self, Or.inl (by omega)⟩)
      rw [h] at this
      exact absurd this (by decide)
    · exact h
  · intro n T
    have hlt := Nat.lt_two_pow_self (n := n + T + 6)
    have hP : 2 ^ (n + T + 6 + 1) = 2 * 2 ^ (n + T + 6) := by ring
    have hT : T + 2 ≤ 2 ^ (n + T + 6) := by omega
    have h64 : 64 ≤ 2 ^ (n + T + 6) := by
      have := le_two_pow_of_le 6 (n + T + 6) (by omega)
      simpa using this
    refine ⟨2 ^ (n + T + 6) - 2, by omega, fun r hr => ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 0, 1]) 0
      (2 ^ (n + T + 6) - 2 + r)) with h | h
    · exact h
    · exfalso
      have h' := (observedColumn_f22_seed11101_eq_one_iff _).mp h
      rcases h' with h' | ⟨j, hj, h'⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h'
        omega
      · rcases pow_trichotomy (n + T + 6) j with ⟨a1, a2⟩ | a1 | ⟨a1, a2⟩
        · omega
        · subst a1
          omega
        · omega

/-- **Two more columns of rule `22` that are not eventually periodic**: from each of the seeds
`10101` and `11101`, read from cell `0`, the column at cell `0` is not eventually periodic
([RuleSpace] §4). The two columns are set at times that grow without bound and clear on runs of
every length: the first at `2 ^ k`, `2 ^ k + 1`, `2 ^ k - 4` and `2 ^ k - 3`, the second at
`2 ^ k - 4` and `2 ^ k - 3`. -/
theorem not_eventuallyPeriodic_observedColumn_f22_seedFrames :
    ∀ L ∈ ([[1, 0, 1, 0, 1], [1, 1, 1, 0, 1]] : List (List (ZMod 2))),
      ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f22 hq22) (listSeed L) 0) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact not_eventuallyPeriodic_column_10101
  · exact not_eventuallyPeriodic_column_11101

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_seed11101_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_seed11101_two_pow

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f22_seed11101_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f22_seed11101_eq_one_iff

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_seed10101_two_pow_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_seed10101_two_pow_add_two

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f22_seed10101_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f22_seed10101_eq_one_iff

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f22_seedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f22_seedFrames

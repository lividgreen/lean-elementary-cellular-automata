module

public import ECA.Growth
public import ECA.Rule22Seed1101
import all ECA.Growth
import all ECA.Rule22Seed1101
import all ECA.Rule22SeedFrames
import all ECA.Rule22TwoCells
import all ECA.StretchColumns
import all ECA.ObservedColumn

/-!
# Rule `22`: the columns at cell `0` of the seeds `1`, `10111` and `1011`
([RuleSpace] §4, the section on columns, windows and rays)

Three more seeds of diameter at most five follow from what the frames of the seeds `1101` and
`11101` already decide, by the light cone and by the mirror, rule `22` being its own mirror image
(`finRule_f22_reflect`).
The single cell is carried at every step `2 ^ m`, `m ≥ 2`, to the two cells `± 2 ^ m`, and until
the next power of two cell `0` lies outside the light cones of both: its column is set at the steps
`0` and `1` and nowhere else (`observedColumn_f22_single_eq_one_iff`), so it is eventually periodic
(`eventuallyPeriodic_observedColumn_f22_single`).
The seed `10111` is the mirror of `11101` about cell `2`, so its column at cell `0` is the column
of `11101` at cell `4`, which the frame of `11101` at the steps `2 ^ k` leaves clear from step `8`
on: it is set at `0`, `1` and `3` and nowhere else (`observedColumn_f22_seed10111_eq_one_iff`), and
eventually periodic (`eventuallyPeriodic_observedColumn_f22_seed10111`).
The seed `1011` is the mirror of `1101` about the midpoint of cells `1` and `2`, so its column at
cell `0` is the column of `1101` at cell `3`, read off the frame of `1101`: set at thirteen steps
below `2 ^ 5 + 14`, at `2 ^ k + 4`, `2 ^ k + 5`, `2 ^ k + 8`, `2 ^ k + 9`, `2 ^ k + 12` and
`2 ^ k + 13` for `k ≥ 5`, and at `2 ^ k - 1` for `k ≥ 6`
(`observedColumn_f22_seed1011_eq_one_iff`), and not eventually periodic
(`not_eventuallyPeriodic_observedColumn_f22_seed1011`).

## Main results

* `observedColumn_f22_single_eq_one_iff` — the column at cell `0` from the single cell.
* `eventuallyPeriodic_observedColumn_f22_single` — **that column is eventually periodic**.
* `observedColumn_f22_seed10111_eq_one_iff` — the column at cell `0` from the seed `10111`.
* `eventuallyPeriodic_observedColumn_f22_seed10111` — **that column is eventually periodic**.
* `observedColumn_f22_seed1011_eq_one_iff` — the column at cell `0` from the seed `1011`.
* `not_eventuallyPeriodic_observedColumn_f22_seed1011` — **that column is not eventually
  periodic**.
-/

open private zmod2_cases finRule_iterate_support iterate_f22_add_weak from ECA.Rule22TwoCells
open private iterate_translate FiniteConfiguration.translate_apply_sub from ECA.ObservedColumn
open private iterate_listSeed_apply listVal_ne_zero_bounds pow_trichotomy le_two_pow_of_le
  iterate_single_two_pow seedAt seedAt_ne_zero single_ne_zero_iff listSeed_11101
  from ECA.Rule22SeedFrames
open private FiniteConfiguration.reflect_apply from ECA.Growth
open private cfg endA endA' endB mem_endA mem_endA' mem_endB cfg_ne_zero listSeed_apply
  iterate_finRule_congr iterate_finRule_eq_zero_of_le iterate_finRule_eq_zero_of_ge
  listAt iterate_listAt listAt_apply midWord mid_eq Frame frame_all frame_windows
  leftEnd_edge EdgeA from ECA.Rule22Seed1101

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

-- Shorthand for `FiniteConfiguration.translate`, which Mathlib's root-level `translate` can
-- make ambiguous.
local notation "τ" => FiniteConfiguration.translate

local notation "Ω" => finRule f22 hq22

/-! ## Reading a column -/

/-- (private) a column of `ZMod 2` that is never set from a step on is eventually periodic. -/
private theorem eventuallyPeriodic_of_clear (f : ℕ → ZMod 2) (N : ℕ)
    (h : ∀ t, N ≤ t → f t ≠ 1) : DrivenColumns.EventuallyPeriodic f := by
  refine ⟨1, N, one_pos, fun u hu => ?_⟩
  have h1 := h u hu
  have h2 := h (u + 1) (by omega)
  rcases zmod2_cases (f u) with a | a
  · rcases zmod2_cases (f (u + 1)) with b | b
    · rw [a, b]
    · exact absurd b h2
  · exact absurd a h1

/-- (private) a list read from cell `0` is clear outside its cells. -/
private theorem listVal_eq_zero_of_out (L : List (ZMod 2)) (i : ℤ)
    (h : ¬ (0 ≤ i ∧ i < L.length)) : listVal L i = 0 := by
  by_contra hne
  exact h (listVal_ne_zero_bounds L i hne)

/-! ## The single cell -/

/-- (private) from `2 ^ m` to `2 ^ (m + 1) - 1` steps, cell `0` is clear: the two cells at
`± 2 ^ m` run apart, and their light cones reach cell `0` only at the step `2 ^ (m + 1)`. -/
private theorem single_column_clear (m : ℕ) (hm : 2 ≤ m) (s : ℕ) (hs : s < 2 ^ m) :
    (Ω^[s + 2 ^ m] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) 0 = 0 := by
  rw [Function.iterate_add_apply, iterate_single_two_pow m hm 0]
  have hs' : (s : ℤ) < 2 ^ m := by exact_mod_cast hs
  have hsep : ∀ i j, (Finsupp.single (0 - 2 ^ m : ℤ) (1 : ZMod 2) : FiniteConfiguration) i ≠ 0 →
      (Finsupp.single (0 + 2 ^ m : ℤ) (1 : ZMod 2) : FiniteConfiguration) j ≠ 0 →
        i + 2 * (s : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := (single_ne_zero_iff _ _).mp hi
    have h2 := (single_ne_zero_iff _ _).mp hj
    omega
  rw [iterate_f22_add_weak _ _ _ hsep, add_apply]
  have z1 : (Ω^[s] (Finsupp.single (0 - 2 ^ m : ℤ) (1 : ZMod 2))) 0 = 0 := by
    by_contra hne
    obtain ⟨j, hj, h1, h2⟩ := finRule_iterate_support f22 hq22 _ s 0 hne
    have := (single_ne_zero_iff _ _).mp hj
    omega
  have z2 : (Ω^[s] (Finsupp.single (0 + 2 ^ m : ℤ) (1 : ZMod 2))) 0 = 0 := by
    by_contra hne
    obtain ⟨j, hj, h1, h2⟩ := finRule_iterate_support f22 hq22 _ s 0 hne
    have := (single_ne_zero_iff _ _).mp hj
    omega
  rw [z1, z2, add_zero]

/-- **The column of the single cell at cell `0`**: set at the steps `0` and `1` and nowhere else
([RuleSpace] §4). The state at the step `2 ^ m`, `m ≥ 2`, is the two cells `± 2 ^ m`, and until the
step `2 ^ (m + 1)` cell `0` lies outside both light cones; the steps below `4` are read off the
computation. -/
theorem observedColumn_f22_single_eq_one_iff (t : ℕ) :
    observedColumn (finRule f22 hq22) (listSeed [1]) 0 t = 1 ↔ t ≤ 1 := by
  change (Ω^[t] (listSeed [1])) 0 = 1 ↔ t ≤ 1
  by_cases ht : t < 4
  · rw [iterate_listSeed_apply]
    have key : ∀ t < 4, listVal ((simStep f22)^[t] [1]) ((0 : ℤ) + t) = 1 ↔ t ≤ 1 := by
      decide +kernel
    exact key t ht
  · have hK2 : 2 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hk1 : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
    have hk2 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
    generalize Nat.log 2 t = K at hK2 hk1 hk2
    have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    obtain ⟨r, hr⟩ : ∃ r, t = r + 2 ^ K := ⟨t - 2 ^ K, by omega⟩
    have hrlt : r < 2 ^ K := by omega
    have hz := single_column_clear K hK2 r hrlt
    rw [← hr] at hz
    rw [listSeed_one, hz]
    constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      have := le_two_pow_of_le 2 K hK2
      omega

/-- **The column of the single cell at cell `0` is eventually periodic**: it is clear from step
`2` on ([RuleSpace] §4). -/
theorem eventuallyPeriodic_observedColumn_f22_single :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f22 hq22) (listSeed [1]) 0) := by
  refine eventuallyPeriodic_of_clear _ 2 (fun t ht h => ?_)
  have := (observedColumn_f22_single_eq_one_iff t).mp h
  omega

/-! ## Mirror images -/

/-- **Rule `22` is its own mirror image on states**: one step commutes with reflecting the line. -/
theorem finRule_f22_reflect (s : FiniteConfiguration) :
    finRule f22 hq22 (reflect s) = reflect (finRule f22 hq22 s) := by
  have h := LocalRule.finRule_mirrorRule_reflect f22 hq22 s
  have e : ∀ y : FiniteConfiguration, finRule (mirrorRule f22) hq22 y = finRule f22 hq22 y := by
    intro y
    ext x
    have h1 := finRule_apply (mirrorRule f22) hq22 y x
    have h2 := finRule_apply f22 hq22 y x
    have h3 : ∀ a b c : ZMod 2, mirrorRule f22 a b c = f22 a b c := by decide
    exact h1.trans ((h3 _ _ _).trans h2.symm)
  rw [e] at h
  exact h

/-- (private) `n` steps of rule `22` commute with reflecting the line. -/
private theorem iterate_f22_reflect (s : FiniteConfiguration) :
    ∀ n : ℕ, Ω^[n] (reflect s) = reflect (Ω^[n] s)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iterate_f22_reflect s n,
      finRule_f22_reflect]

/-- (private) the column of a mirrored seed at a cell is the column of the seed at the mirrored
cell. -/
private theorem column_mirror (s : FiniteConfiguration) (d : ℤ) (t : ℕ) :
    (Ω^[t] (τ d (reflect s))) 0 = (Ω^[t] s) d := by
  rw [iterate_translate (fun d s => LocalRule.finRule_translate f22 hq22 d s),
    FiniteConfiguration.translate_apply_sub, iterate_f22_reflect, reflect_apply]
  congr 1
  ring

/-- (private) the seed `10111` is the seed `11101` reflected and moved to cell `4`. -/
private theorem listSeed_10111 :
    listSeed [1, 0, 1, 1, 1] = τ 4 (reflect (listSeed [1, 1, 1, 0, 1])) := by
  ext i
  rw [FiniteConfiguration.translate_apply_sub, reflect_apply, listSeed_apply, listSeed_apply]
  by_cases h : 0 ≤ i ∧ i < 5
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide +kernel
  · rw [listVal_eq_zero_of_out _ _ (by simpa using h),
      listVal_eq_zero_of_out _ _ (by simp only [List.length_cons, List.length_nil]; omega)]

/-- (private) the seed `1011` is the seed `1101` reflected and moved to cell `3`. -/
private theorem listSeed_1011 :
    listSeed [1, 0, 1, 1] = τ 3 (reflect (listSeed [1, 1, 0, 1])) := by
  ext i
  rw [FiniteConfiguration.translate_apply_sub, reflect_apply, listSeed_apply, listSeed_apply]
  by_cases h : 0 ≤ i ∧ i < 4
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide +kernel
  · rw [listVal_eq_zero_of_out _ _ (by simpa using h),
      listVal_eq_zero_of_out _ _ (by simp only [List.length_cons, List.length_nil]; omega)]

/-! ## The seed `10111` -/

/-- (private) the column of `11101` at cell `4` is clear from step `8` on: between `2 ^ K` and
`2 ^ (K + 1)` the seed's orbit moved `2 ^ K` to the left lies left of cell `4` and the single cell
at `2 ^ K + 4` has not yet reached it. -/
private theorem column_11101_cell4_clear (t : ℕ) (ht : 8 ≤ t) :
    (Ω^[t] (listSeed [1, 1, 1, 0, 1])) 4 = 0 := by
  have hK3 : 3 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hk1 : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
  have hk2 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  generalize Nat.log 2 t = K at hK3 hk1 hk2
  have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have hP8 : 8 ≤ 2 ^ K := by
    have := le_two_pow_of_le 3 K hK3
    simpa using this
  obtain ⟨r, hr⟩ : ∃ r, t = r + 2 ^ K := ⟨t - 2 ^ K, by omega⟩
  have hrlt : r < 2 ^ K := by omega
  have hr' : (r : ℤ) < 2 ^ K := by exact_mod_cast hrlt
  have hframe : Ω^[2 ^ K] (seedAt 0) = seedAt (-2 ^ K) + Finsupp.single (2 ^ K + 4) 1 := by
    have := iterate_f22_seed11101_two_pow K hK3
    rw [listSeed_11101] at this
    rw [this]
    rfl
  rw [hr, Function.iterate_add_apply, listSeed_11101, hframe]
  have hsep : ∀ i j, seedAt (-2 ^ K) i ≠ 0 → (Finsupp.single (2 ^ K + 4 : ℤ) 1 :
      FiniteConfiguration) j ≠ 0 → i + 2 * (r : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := seedAt_ne_zero _ _ hi
    have h2 := (single_ne_zero_iff _ _).mp hj
    omega
  rw [iterate_f22_add_weak _ _ _ hsep, add_apply]
  have z1 : (Ω^[r] (seedAt (-2 ^ K))) 4 = 0 := by
    by_contra hne
    obtain ⟨j, hj, h1, h2⟩ := finRule_iterate_support f22 hq22 _ r 4 hne
    have := seedAt_ne_zero _ _ hj
    omega
  have z2 : (Ω^[r] (Finsupp.single (2 ^ K + 4 : ℤ) (1 : ZMod 2))) 4 = 0 := by
    by_contra hne
    obtain ⟨j, hj, h1, h2⟩ := finRule_iterate_support f22 hq22 _ r 4 hne
    have := (single_ne_zero_iff _ _).mp hj
    omega
  rw [z1, z2, add_zero]

/-- **The column of the seed `10111` at cell `0`**: set at the steps `0`, `1` and `3` and nowhere
else ([RuleSpace] §4). The seed is the seed `11101` reflected about cell `2`, so the column is the
one of `11101` at cell `4`; the steps below `8` are read off the computation, and between `2 ^ K`
and `2 ^ (K + 1)`, `K ≥ 3`, cell `4` lies right of the seed's orbit moved `2 ^ K` to the left and
left of the light cone of the single cell at `2 ^ K + 4`. -/
theorem observedColumn_f22_seed10111_eq_one_iff (t : ℕ) :
    observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 1, 1]) 0 t = 1 ↔
      t ∈ ({0, 1, 3} : Finset ℕ) := by
  change (Ω^[t] (listSeed [1, 0, 1, 1, 1])) 0 = 1 ↔ _
  rw [listSeed_10111, column_mirror]
  by_cases ht : t < 8
  · rw [iterate_listSeed_apply]
    have key : ∀ t < 8, listVal ((simStep f22)^[t] [1, 1, 1, 0, 1]) ((4 : ℤ) + t) = 1 ↔
        t ∈ ({0, 1, 3} : Finset ℕ) := by decide +kernel
    exact key t ht
  · rw [column_11101_cell4_clear t (by omega)]
    constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega

/-- **The column of the seed `10111` at cell `0` is eventually periodic**: it is clear from step
`4` on ([RuleSpace] §4). -/
theorem eventuallyPeriodic_observedColumn_f22_seed10111 :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 1, 1]) 0) := by
  refine eventuallyPeriodic_of_clear _ 4 (fun t ht h => ?_)
  have := (observedColumn_f22_seed10111_eq_one_iff t).mp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  omega

/-! ## The seed `1011` -/

/-- (private) the times, as the statement of the column theorem gives them. -/
private def ColSet3 (t : ℕ) : Prop :=
  t ∈ ({0, 1, 3, 6, 7, 10, 12, 14, 15, 24, 25, 28, 29} : Finset ℕ) ∨
    (∃ k, 5 ≤ k ∧ (t = 2 ^ k + 4 ∨ t = 2 ^ k + 5 ∨ t = 2 ^ k + 8 ∨ t = 2 ^ k + 9 ∨
      t = 2 ^ k + 12 ∨ t = 2 ^ k + 13)) ∨
        ∃ k, 6 ≤ k ∧ t + 1 = 2 ^ k

/-- The meeting of the two windows of the frame of `1101`, decided at cell `3`: the column there,
read at the steps `q < 32`, is set exactly at `17`, `22`, `23`, `26`, `27`, `30` and `31`. -/
private theorem mid_column3 (q : ℕ) (hq : q < 32) :
    (Ω^[q] (cfg endA' (-32) + cfg endB 32)) 3 = 1 ↔
      q ∈ ({17, 22, 23, 26, 27, 30, 31} : Finset ℕ) := by
  have key : ∀ q < 32, listVal ((simStep f22)^[q] midWord) ((3 : ℤ) + 42 + q) = 1 ↔
      q ∈ ({17, 22, 23, 26, 27, 30, 31} : Finset ℕ) := by decide +kernel
  rw [mid_eq, iterate_listAt, listAt_apply]
  have := key q hq
  convert this using 3
  push_cast
  ring

/-- (private) the column of `1101` at cell `3` below `2 ^ 5 + 14`, decided. -/
private theorem column3_small (t : ℕ) (ht : t < 46) :
    (Ω^[t] (listSeed [1, 1, 0, 1])) 3 = 1 ↔
      t ∈ ({0, 1, 3, 6, 7, 10, 12, 14, 15, 24, 25, 28, 29, 36, 37, 40, 41, 44, 45} :
        Finset ℕ) := by
  have key : ∀ t < 46, listVal ((simStep f22)^[t] [1, 1, 0, 1]) ((3 : ℤ) + t) = 1 ↔
      t ∈ ({0, 1, 3, 6, 7, 10, 12, 14, 15, 24, 25, 28, 29, 36, 37, 40, 41, 44, 45} :
        Finset ℕ) := by decide +kernel
  rw [iterate_listSeed_apply]
  exact key t ht

/-- (private) from `2 ^ k + 14` to the last `32` steps before `2 ^ (k + 1)`, cell `3` is clear:
the two ends of the frame are far apart. -/
private theorem column3_before (k : ℕ) (hk : 5 ≤ k) (n1 : ℕ) (hn : n1 + 32 = 2 ^ k) (r : ℕ)
    (hr : r < n1) : (Ω^[r + (2 ^ k + 14)] (listSeed [1, 1, 0, 1])) 3 = 0 := by
  have hF := frame_all k hk
  unfold Frame at hF
  have hnz : (n1 : ℤ) + 32 = (2 : ℤ) ^ k := by exact_mod_cast hn
  have h32 : 32 ≤ 2 ^ k := le_trans (by norm_num) (le_two_pow_of_le 5 k hk)
  have hsep : ∀ i j, cfg endA (-2 ^ k) i ≠ 0 → cfg endB (2 ^ k) j ≠ 0 → i + 2 * (r : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := mem_endA (cfg_ne_zero hi)
    have h2' := mem_endB (cfg_ne_zero hj)
    omega
  rw [Function.iterate_add_apply, hF, iterate_f22_add_weak _ _ r hsep, add_apply]
  have z1 : (Ω^[r] (cfg endA (-2 ^ k))) 3 = 0 :=
    iterate_finRule_eq_zero_of_le f22 hq22 _ (18 - 2 ^ k)
      (fun j hj => by have := mem_endA (cfg_ne_zero hj); omega) r 3 (by omega)
  have z2 : (Ω^[r] (cfg endB (2 ^ k))) 3 = 0 :=
    iterate_finRule_eq_zero_of_ge f22 hq22 _ (-11 + 2 ^ k)
      (fun j hj => by have := mem_endB (cfg_ne_zero hj); omega) r 3 (by omega)
  rw [z1, z2, add_zero]

/-- (private) in the last `32` steps before `2 ^ (k + 1)`, cell `3` is read through the finite
window the two edges of the frame span. -/
private theorem column3_after (k : ℕ) (hk : 5 ≤ k) (n1 : ℕ) (hn : n1 + 32 = 2 ^ k)
    (hE : EdgeA n1) (q : ℕ) (hq : q < 32) :
    (Ω^[q + n1 + (2 ^ k + 14)] (listSeed [1, 1, 0, 1])) 3 = 1 ↔
      q ∈ ({17, 22, 23, 26, 27, 30, 31} : Finset ℕ) := by
  have hF := frame_all k hk
  unfold Frame at hF
  obtain ⟨hsep, hU, hV, hwU, hwV⟩ := frame_windows k hk n1 hn hE
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hF,
    iterate_f22_add_weak _ _ n1 (fun i j hi hj => hsep i j hi hj)]
  have e : (Ω^[q] (Ω^[n1] (cfg endA (-2 ^ k)) + Ω^[n1] (cfg endB (2 ^ k)))) 3 =
      (Ω^[q] (cfg endA' (-32) + cfg endB 32)) 3 := by
    apply iterate_finRule_congr
    intro j hj1 hj2
    rw [add_apply, add_apply, hwU j (by omega), hwV j (by omega)]
  rw [e]
  exact mid_column3 q hq

private theorem colSet3_iff (k : ℕ) (hk : 5 ≤ k) (t : ℕ) (h1 : 2 ^ k + 14 ≤ t)
    (h2 : t < 2 ^ (k + 1) + 14) :
    ColSet3 t ↔ (t + 1 = 2 ^ (k + 1) ∨ t = 2 ^ (k + 1) + 4 ∨ t = 2 ^ (k + 1) + 5 ∨
      t = 2 ^ (k + 1) + 8 ∨ t = 2 ^ (k + 1) + 9 ∨ t = 2 ^ (k + 1) + 12 ∨
        t = 2 ^ (k + 1) + 13) := by
  have h32 : 32 ≤ 2 ^ k := le_trans (by norm_num) (le_two_pow_of_le 5 k hk)
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  constructor
  · rintro (hS | ⟨k', hk', h⟩ | ⟨k', hk', h⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      omega
    · rcases pow_trichotomy k k' with ⟨a1, a2⟩ | a1 | ⟨a1, a2⟩
      · omega
      · subst a1
        omega
      · omega
    · rcases pow_trichotomy k k' with ⟨a1, a2⟩ | a1 | ⟨a1, a2⟩
      · omega
      · subst a1
        omega
      · omega
  · intro h
    rcases h with h | h | h | h | h | h | h
    · exact Or.inr (Or.inr ⟨k + 1, by omega, h⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inr (Or.inl h)⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inr (Or.inr (Or.inl h))⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩)

private theorem colSet3_small (t : ℕ) (ht : t < 46) :
    ColSet3 t ↔ t ∈ ({0, 1, 3, 6, 7, 10, 12, 14, 15, 24, 25, 28, 29, 36, 37, 40, 41, 44, 45} :
      Finset ℕ) := by
  constructor
  · rintro (hS | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢
      omega
    · rcases Nat.eq_or_lt_of_le hk with rfl | hk6
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have h64 : 2 ^ 6 ≤ 2 ^ k := le_two_pow_of_le 6 k hk6
        omega
    · have h64 : 2 ^ 6 ≤ 2 ^ k := le_two_pow_of_le 6 k hk
      omega
  · intro h
    have h' : t ∈ ({0, 1, 3, 6, 7, 10, 12, 14, 15, 24, 25, 28, 29} : Finset ℕ) ∨ t = 36 ∨
        t = 37 ∨ t = 40 ∨ t = 41 ∨ t = 44 ∨ t = 45 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    rcases h' with h' | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inl (by norm_num)⟩)
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inr (Or.inl (by norm_num))⟩)
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inr (Or.inr (Or.inl (by norm_num)))⟩)
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))⟩)
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by norm_num)))))⟩)
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by norm_num)))))⟩)

private theorem column3_eq_one_iff_colSet3 (t : ℕ) :
    (Ω^[t] (listSeed [1, 1, 0, 1])) 3 = 1 ↔ ColSet3 t := by
  by_cases ht : t < 46
  · rw [column3_small t ht, colSet3_small t ht]
  · have h14 : 32 ≤ t - 14 := by omega
    have hk1 : 2 ^ Nat.log 2 (t - 14) ≤ t - 14 := Nat.pow_log_le_self 2 (by omega)
    have hk2 : t - 14 < 2 ^ (Nat.log 2 (t - 14) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    generalize Nat.log 2 (t - 14) = k at hk1 hk2
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hk5 : 5 ≤ k := by
      by_contra hc
      have : 2 ^ (k + 1) ≤ 2 ^ 5 := le_two_pow_of_le _ _ (by omega)
      omega
    have h32 : 32 ≤ 2 ^ k := le_trans (by norm_num) (le_two_pow_of_le 5 k hk5)
    obtain ⟨n1, hn⟩ : ∃ n1, n1 + 32 = 2 ^ k := ⟨2 ^ k - 32, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, t = r + (2 ^ k + 14) := ⟨t - (2 ^ k + 14), by omega⟩
    rw [colSet3_iff k hk5 t (by omega) (by omega)]
    by_cases hrn : r < n1
    · have hz := column3_before k hk5 n1 hn r hrn
      rw [← hr] at hz
      rw [hz]
      constructor
      · intro h
        exact absurd h (by decide)
      · intro h
        omega
    · obtain ⟨q, hq⟩ : ∃ q, r = q + n1 := ⟨r - n1, by omega⟩
      have hq32 : q < 32 := by omega
      have := column3_after k hk5 n1 hn ((leftEnd_edge k hk5).2 n1 hn) q hq32
      have e : q + n1 + (2 ^ k + 14) = t := by omega
      rw [e] at this
      rw [this]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro h <;> omega

/-- (private) the column of the seed `1011` at cell `0` is the column of `1101` at cell `3`. -/
private theorem column_1011 (t : ℕ) :
    (Ω^[t] (listSeed [1, 0, 1, 1])) 0 = (Ω^[t] (listSeed [1, 1, 0, 1])) 3 := by
  rw [listSeed_1011, column_mirror]

/-- **The column of the seed `1011` at cell `0`**: set at the steps `0`, `1`, `3`, `6`, `7`, `10`,
`12`, `14`, `15`, `24`, `25`, `28` and `29`, at `2 ^ k + 4`, `2 ^ k + 5`, `2 ^ k + 8`,
`2 ^ k + 9`, `2 ^ k + 12` and `2 ^ k + 13` for `k ≥ 5`, and at `2 ^ k - 1` for `k ≥ 6`, and nowhere
else ([RuleSpace] §4). The seed is the seed `1101` reflected about the midpoint of cells `1` and
`2`, so the column is the one of `1101` at cell `3`. Below `2 ^ 5 + 14` it is read off the
computation; between `2 ^ k + 14` and `2 ^ (k + 1) + 14` cell `3` is clear while the two ends of the
frame of `1101` are far apart, and in the last `32` steps before `2 ^ (k + 1)` it is read through
the finite window the two edges span, which gives the seven times. -/
theorem observedColumn_f22_seed1011_eq_one_iff (t : ℕ) :
    observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 1]) 0 t = 1 ↔
      t ∈ ({0, 1, 3, 6, 7, 10, 12, 14, 15, 24, 25, 28, 29} : Finset ℕ) ∨
        (∃ k, 5 ≤ k ∧ (t = 2 ^ k + 4 ∨ t = 2 ^ k + 5 ∨ t = 2 ^ k + 8 ∨ t = 2 ^ k + 9 ∨
          t = 2 ^ k + 12 ∨ t = 2 ^ k + 13)) ∨
          ∃ k, 6 ≤ k ∧ t + 1 = 2 ^ k := by
  change (Ω^[t] (listSeed [1, 0, 1, 1])) 0 = 1 ↔ _
  rw [column_1011]
  exact column3_eq_one_iff_colSet3 t

/-- **The column of the seed `1011` at cell `0` is not eventually periodic** ([RuleSpace] §4): it
is set at times that grow without bound, `2 ^ k - 1`, and clear on runs of every length, from
`2 ^ k + 14` on. -/
theorem not_eventuallyPeriodic_observedColumn_f22_seed1011 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 1]) 0) := by
  apply not_eventuallyPeriodic_of_late_one_of_late_zero_runs
  · intro T
    have hlt := Nat.lt_two_pow_self (n := T + 6)
    refine ⟨2 ^ (T + 6) - 1, by omega, ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 1]) 0
      (2 ^ (T + 6) - 1)) with h | h
    · exfalso
      have := (observedColumn_f22_seed1011_eq_one_iff (2 ^ (T + 6) - 1)).mpr
        (Or.inr (Or.inr ⟨T + 6, le_add_self, by omega⟩))
      rw [h] at this
      exact absurd this (by decide)
    · exact h
  · intro n T
    have hlt := Nat.lt_two_pow_self (n := n + T)
    have hp : 2 ^ (n + T + 6) = 64 * 2 ^ (n + T) := by ring
    have hp1 : 2 ^ (n + T + 6 + 1) = 2 * 2 ^ (n + T + 6) := by ring
    refine ⟨2 ^ (n + T + 6) + 14, by omega, fun r hr => ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 0, 1, 1]) 0
      (2 ^ (n + T + 6) + 14 + r)) with h | h
    · exact h
    · exfalso
      have h' := (observedColumn_f22_seed1011_eq_one_iff (2 ^ (n + T + 6) + 14 + r)).mp h
      change ColSet3 _ at h'
      rw [colSet3_iff (n + T + 6) (by omega) _ (by omega) (by omega)] at h'
      omega

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f22_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f22_reflect

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f22_single_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f22_single_eq_one_iff

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_f22_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_f22_single

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f22_seed10111_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f22_seed10111_eq_one_iff

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_f22_seed10111' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_f22_seed10111

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f22_seed1011_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f22_seed1011_eq_one_iff

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f22_seed1011' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f22_seed1011

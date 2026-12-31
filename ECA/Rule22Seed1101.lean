module

public import ECA.Rule22SeedFrames
public import ECA.Rule22TwoCells
public import ECA.ReproductionBracket
public import ECA.ObservedRays
public import ECA.RationalRayRule90
import all ECA.Rule22SeedFrames
import all ECA.Rule22TwoCells
import all ECA.StretchColumns
import all ECA.ObservedColumn

/-!
# Rule `22`: the frame of the seed `1101`, and the column at cell `0` it decides
([RuleSpace] §4, the section on columns, windows and rays)

Rule `22` carries the seed `1101` at cells `0`, `1` and `3`, at every step `2 ^ k + 14` with
`k ≥ 5`, to two patterns each `2 ^ k` away from where they began: the left end, the block `11101`
at `-14` together with the cells `-10`, `-2`, `2`, `6`, `10`, `14` and `18` on the coset `2` of
`4ℤ`, moved `2 ^ k` to the left, and the right end, the cells `-11`, `-3`, `1`, `5`, `9`, `13`
and `17` on the coset `1`, moved `2 ^ k` to the right
(`iterate_f22_seed1101_two_pow_add_fourteen`). Each end replicates alone: the right end lies in one
coset, where rule `22` is rule `90` at even times, so at `2 ^ k` it is itself moved `2 ^ k` to
either side (`iterate_f22_seed1101_right_end_two_pow`), and the left end at `2 ^ k`, `k ≥ 4`, is
itself moved `2 ^ k` to the left together with its seven coset cells moved `2 ^ k` to the right
(`iterate_f22_seed1101_left_end_two_pow`). The two ends run apart until the last `32` steps before
the next power of two, and a finite window at each edge, the seven coset cells moved `32` to the
left and the seven cells of the right end moved `32` to the right, run together on the cells they
span, leave the cells `-11` to `18` clear while apart they give the seven coset cells and the
right end back.
The column at cell `0` is set exactly at the twelve steps `0`, `2`, `5`, `8`, `10`, `12`, `14`,
`15`, `21`, `23`, `25` and `31`, at `2 ^ k + 7`, `2 ^ k + 9` and `2 ^ k + 13` for `k ≥ 5`, and at
`2 ^ k - 4` and `2 ^ k - 3` for `k ≥ 6` (`observedColumn_f22_seed1101_eq_one_iff`), and is not
eventually periodic (`not_eventuallyPeriodic_observedColumn_f22_seed1101`).

## Main results

* `iterate_f22_seed1101_right_end_two_pow` — the right end at the steps `2 ^ k`, `k ≥ 4`.
* `iterate_f22_seed1101_left_end_two_pow` — the left end at the steps `2 ^ k`, `k ≥ 4`.
* `iterate_f22_seed1101_two_pow_add_fourteen` — the frame of the seed `1101` at the steps
  `2 ^ k + 14`, `k ≥ 5`.
* `observedColumn_f22_seed1101_eq_one_iff` — the column at cell `0` from the seed `1101`.
* `not_eventuallyPeriodic_observedColumn_f22_seed1101` — **that column is not eventually
  periodic**.
-/

open private zmod2_cases finRule_iterate_support iterate_f22_add_weak from ECA.Rule22TwoCells
open private iterate_translate FiniteConfiguration.translate_apply_sub LocalRule.finRule_translate
  from ECA.ObservedColumn
open private iterate_listSeed_apply listVal_ne_zero_bounds pow_trichotomy le_two_pow_of_le
  from ECA.Rule22SeedFrames

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

-- Shorthand for `FiniteConfiguration.translate`, which Mathlib's root-level `translate` can
-- make ambiguous.
local notation "τ" => FiniteConfiguration.translate

/-! ## The states, as sets of cells -/

/-- (private) the state set exactly at the cells `c + d`, `c ∈ P`. -/
private noncomputable def cfg (P : Finset ℤ) (d : ℤ) : FiniteConfiguration :=
  ∑ c ∈ P, Finsupp.single (c + d) 1

private theorem cfg_apply (P : Finset ℤ) (d i : ℤ) : cfg P d i = if i - d ∈ P then 1 else 0 := by
  simp only [cfg, FunLike.coe_sum, Finset.sum_apply, Finsupp.single_apply]
  have h : ∀ c : ℤ, (i = c + d) ↔ (c = i - d) := fun c => by omega
  simp_rw [h]
  rw [Finset.sum_ite_eq' P (i - d) (fun _ => (1 : ZMod 2))]

private theorem cfg_ne_zero {P : Finset ℤ} {d i : ℤ} (h : cfg P d i ≠ 0) : i - d ∈ P := by
  by_contra hc
  apply h
  simp [cfg_apply, hc]

/-- (private) the block `11101` at `-14` with seven cells on the coset `2` of `4ℤ`. -/
private def endA : Finset ℤ := {-14, -13, -12, -10, -2, 2, 6, 10, 14, 18}

/-- (private) the seven cells of `endA` on the coset `2` of `4ℤ`. -/
private def endA' : Finset ℤ := {-10, -2, 2, 6, 10, 14, 18}

/-- (private) seven cells on the coset `1` of `4ℤ`. -/
private def endB : Finset ℤ := {-11, -3, 1, 5, 9, 13, 17}

private theorem mem_endA {x : ℤ} (h : x ∈ endA) : -14 ≤ x ∧ x ≤ 18 := by
  simp only [endA, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem mem_endA' {x : ℤ} (h : x ∈ endA') : -10 ≤ x ∧ x ≤ 18 ∧ x % 4 = 2 := by
  simp only [endA', Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem mem_endB {x : ℤ} (h : x ∈ endB) : -11 ≤ x ∧ x ≤ 17 ∧ x % 4 = 1 := by
  simp only [endB, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem supportInCoset_cfg {P : Finset ℤ} {c : ℤ} (hP : ∀ x ∈ P, x % 4 = c) (d : ℤ)
    (hd : d % 4 = 0) : Rule22Sparse.SupportInCoset 4 ⇑(cfg P d) := by
  intro i j hi hj
  have h1 := hP _ (cfg_ne_zero hi)
  have h2 := hP _ (cfg_ne_zero hj)
  omega

private theorem supportInCoset_cfg_endA' (d : ℤ) (hd : d % 4 = 0) :
    Rule22Sparse.SupportInCoset 4 ⇑(cfg endA' d) :=
  supportInCoset_cfg (c := 2) (fun _ hx => (mem_endA' hx).2.2) d hd

private theorem supportInCoset_cfg_endB (d : ℤ) (hd : d % 4 = 0) :
    Rule22Sparse.SupportInCoset 4 ⇑(cfg endB d) :=
  supportInCoset_cfg (c := 1) (fun _ hx => (mem_endB hx).2.2) d hd

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

/-! ## Locality and supports -/

private theorem iterate_finRule_congr (f : LocalRule) (hq : f 0 0 0 = 0) (n : ℕ) :
    ∀ (x y : FiniteConfiguration) (i : ℤ), (∀ j, i - n ≤ j → j ≤ i + n → x j = y j) →
      ((finRule f hq)^[n] x) i = ((finRule f hq)^[n] y) i := by
  induction n with
  | zero =>
    intro x y i h
    exact h i (by simp) (by simp)
  | succ n ih =>
    intro x y i h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finRule_apply, finRule_apply]
    have hh : ∀ e : ℤ, -1 ≤ e → e ≤ 1 →
        ((finRule f hq)^[n] x) (i + e) = ((finRule f hq)^[n] y) (i + e) := by
      intro e he1 he2
      apply ih
      intro j hj1 hj2
      apply h <;> push_cast <;> omega
    have a1 := hh (-1) (by omega) (by omega)
    have a2 := hh 0 (by omega) (by omega)
    have a3 := hh 1 (by omega) (by omega)
    simp only [← sub_eq_add_neg, add_zero] at a1 a2 a3
    rw [a1, a2, a3]

private theorem iterate_finRule_eq_zero_of_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (s : FiniteConfiguration) (hi : ℤ) (h : ∀ j, s j ≠ 0 → j ≤ hi) (n : ℕ) (i : ℤ)
    (hlt : hi + n < i) : ((finRule f hq)^[n] s) i = 0 := by
  by_contra hne
  obtain ⟨j, hj, h1, h2⟩ := finRule_iterate_support f hq s n i hne
  have := h j hj
  omega

private theorem iterate_finRule_eq_zero_of_ge (f : LocalRule) (hq : f 0 0 0 = 0)
    (s : FiniteConfiguration) (lo : ℤ) (h : ∀ j, s j ≠ 0 → lo ≤ j) (n : ℕ) (i : ℤ)
    (hlt : i < lo - n) : ((finRule f hq)^[n] s) i = 0 := by
  by_contra hne
  obtain ⟨j, hj, h1, h2⟩ := finRule_iterate_support f hq s n i hne
  have := h j hj
  omega

/-! ## Rule `22` on the cosets: rule `90` on each coset -/

local notation "Ω" => finRule f22 hq22

private theorem iterate_cfg_apply (n : ℕ) (P : Finset ℤ) (d i : ℤ) :
    (Ω^[n] (cfg P d)) i = (Ω^[n] (cfg P 0)) (i - d) := by
  have h : cfg P d = τ d (cfg P 0) := by
    ext x
    rw [FiniteConfiguration.translate_apply_sub, cfg_apply, cfg_apply]
    simp
  rw [h, iterate_translate (fun d s => LocalRule.finRule_translate f22 hq22 d s),
    FiniteConfiguration.translate_apply_sub]

/-- (private) `2 ^ k` steps of rule `22` on a state supported in one coset of `4ℤ`. -/
private theorem iterate_two_pow_coset (s : FiniteConfiguration)
    (hs : Rule22Sparse.SupportInCoset 4 ⇑s) (k : ℕ) (hk : 1 ≤ k) (i : ℤ) :
    (Ω^[2 ^ k] s) i = s (i - 2 ^ k) + s (i + 2 ^ k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
  rw [e, finRule_f22_iterate_two_mul_eq_f90 s hs (2 ^ k'), ← e, iterate_two_pow_f90]

/-- (private) an even number of steps on a state supported in one coset of `4ℤ`: rule `22` is
rule `90`. -/
private theorem iterate_even_coset (s : FiniteConfiguration)
    (hs : Rule22Sparse.SupportInCoset 4 ⇑s) (t : ℕ) (ht : t % 2 = 0) :
    Ω^[t] s = (finRule f90 hq90)^[t] s := by
  obtain ⟨j, rfl⟩ : ∃ j, t = 2 * j := ⟨t / 2, by omega⟩
  exact finRule_f22_iterate_two_mul_eq_f90 s hs j

/-- (private) rule `90`'s orbit at `2 ^ K - 32` steps, near the right edge of the support, is
the state moved right by the number of steps: of the `2 ^ (K - 5)` sign choices of the
splitting, only the one moving everything left reaches the edge. -/
private theorem f90_edge_right (s : FiniteConfiguration) (hi : ℤ)
    (hs : ∀ j, s j ≠ 0 → j ≤ hi) :
    ∀ K, 5 ≤ K → ∀ t : ℕ, t + 32 = 2 ^ K → ∀ i : ℤ, hi + t - 63 ≤ i →
      ((finRule f90 hq90)^[t] s) i = s (i - t) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro t ht i _
    have : t = 0 := by norm_num at ht; omega
    subst this
    simp
  | succ K hK ih =>
    intro t' ht' i hi'
    have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    have hK32 : 32 ≤ 2 ^ K := le_trans (by norm_num) (le_two_pow_of_le 5 K hK)
    obtain ⟨t, ht⟩ : ∃ t, t' = 2 ^ K + t := ⟨t' - 2 ^ K, by omega⟩
    have htt : t + 32 = 2 ^ K := by omega
    have hz : ((2 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ K := by push_cast; rfl
    have hz2 : ((2 ^ (K + 1) : ℕ) : ℤ) = 2 * (2 : ℤ) ^ K := by push_cast; ring
    have hc : (t' : ℤ) = (2 : ℤ) ^ K + t := by rw [ht]; push_cast; ring
    rw [ht, f90_iterate_two_pow_add]
    have e1 := ih t htt (i - 2 ^ K) (by omega)
    have e2 : ((finRule f90 hq90)^[t] s) (i + 2 ^ K) = 0 :=
      iterate_finRule_eq_zero_of_le f90 hq90 s hi hs t _ (by omega)
    rw [e1, e2, add_zero]
    congr 1
    omega

/-- (private) the mirror of `f90_edge_right`: near the left edge of the support, the orbit is the
state moved left by the number of steps. -/
private theorem f90_edge_left (s : FiniteConfiguration) (lo : ℤ)
    (hs : ∀ j, s j ≠ 0 → lo ≤ j) :
    ∀ K, 5 ≤ K → ∀ t : ℕ, t + 32 = 2 ^ K → ∀ i : ℤ, i ≤ lo - t + 63 →
      ((finRule f90 hq90)^[t] s) i = s (i + t) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    intro t ht i _
    have : t = 0 := by norm_num at ht; omega
    subst this
    simp
  | succ K hK ih =>
    intro t' ht' i hi'
    have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    have hK32 : 32 ≤ 2 ^ K := le_trans (by norm_num) (le_two_pow_of_le 5 K hK)
    obtain ⟨t, ht⟩ : ∃ t, t' = 2 ^ K + t := ⟨t' - 2 ^ K, by omega⟩
    have htt : t + 32 = 2 ^ K := by omega
    have hz : ((2 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ K := by push_cast; rfl
    have hz2 : ((2 ^ (K + 1) : ℕ) : ℤ) = 2 * (2 : ℤ) ^ K := by push_cast; ring
    have hc : (t' : ℤ) = (2 : ℤ) ^ K + t := by rw [ht]; push_cast; ring
    rw [ht, f90_iterate_two_pow_add]
    have e1 := ih t htt (i + 2 ^ K) (by omega)
    have e2 : ((finRule f90 hq90)^[t] s) (i - 2 ^ K) = 0 :=
      iterate_finRule_eq_zero_of_ge f90 hq90 s lo hs t _ (by omega)
    rw [e1, e2, zero_add]
    congr 1
    omega

/-! ## Two ends meeting -/

/-- (private) outside the cones that reach both words, the correction vanishes. -/
private theorem dfun_out (EU EV : FiniteConfiguration) (m : ℕ) (a b : ℤ)
    (hEU : ∀ j, EU j ≠ 0 → j ≤ a) (hEV : ∀ j, EV j ≠ 0 → b ≤ j) (i : ℤ)
    (h : i + m < b ∨ a < i - m) :
    (Ω^[m] (EU + EV)) i + (Ω^[m] EU) i + (Ω^[m] EV) i = 0 := by
  rcases h with h | h
  · have h1 : (Ω^[m] (EU + EV)) i = (Ω^[m] EU) i := by
      apply iterate_finRule_congr
      intro j hj1 hj2
      rw [add_apply]
      have : EV j = 0 := by
        by_contra hne
        have := hEV j hne
        omega
      rw [this, add_zero]
    have h2 : (Ω^[m] EV) i = 0 :=
      iterate_finRule_eq_zero_of_ge f22 hq22 EV b hEV m i (by omega)
    rw [h1, h2, add_zero]
    exact zmod2_add_self _
  · have h1 : (Ω^[m] (EU + EV)) i = (Ω^[m] EV) i := by
      apply iterate_finRule_congr
      intro j hj1 hj2
      rw [add_apply]
      have : EU j = 0 := by
        by_contra hne
        have := hEU j hne
        omega
      rw [this, zero_add]
    have h2 : (Ω^[m] EU) i = 0 :=
      iterate_finRule_eq_zero_of_le f22 hq22 EU a hEU m i (by omega)
    rw [h1, h2, add_zero, add_comm]
    exact zmod2_add_self _

/-- (private) two states, one supported left of `a` and one right of `b`, each agreeing with a
word on the window the other's cones reach, run for `m` steps as the sum of their orbits and the
correction of the words. -/
private theorem meet_core (U1 V1 EU EV : FiniteConfiguration) (m : ℕ) (a b : ℤ)
    (hU : ∀ j, U1 j ≠ 0 → j ≤ a) (hV : ∀ j, V1 j ≠ 0 → b ≤ j)
    (hEU : ∀ j, EU j ≠ 0 → j ≤ a) (hEV : ∀ j, EV j ≠ 0 → b ≤ j)
    (hwU : ∀ j, b - 2 * m ≤ j → U1 j = EU j) (hwV : ∀ j, j ≤ a + 2 * m → V1 j = EV j) (i : ℤ) :
    (Ω^[m] (U1 + V1)) i = (Ω^[m] U1) i + (Ω^[m] V1) i +
      ((Ω^[m] (EU + EV)) i + (Ω^[m] EU) i + (Ω^[m] EV) i) := by
  by_cases hc1 : i + m < b
  · have h1 : (Ω^[m] (U1 + V1)) i = (Ω^[m] U1) i := by
      apply iterate_finRule_congr
      intro j hj1 hj2
      rw [add_apply]
      have : V1 j = 0 := by
        by_contra hne
        have := hV j hne
        omega
      rw [this, add_zero]
    have h2 : (Ω^[m] V1) i = 0 :=
      iterate_finRule_eq_zero_of_ge f22 hq22 V1 b hV m i (by omega)
    rw [dfun_out EU EV m a b hEU hEV i (Or.inl hc1), h1, h2, add_zero, add_zero]
  by_cases hc2 : a < i - m
  · have h1 : (Ω^[m] (U1 + V1)) i = (Ω^[m] V1) i := by
      apply iterate_finRule_congr
      intro j hj1 hj2
      rw [add_apply]
      have : U1 j = 0 := by
        by_contra hne
        have := hU j hne
        omega
      rw [this, zero_add]
    have h2 : (Ω^[m] U1) i = 0 :=
      iterate_finRule_eq_zero_of_le f22 hq22 U1 a hU m i (by omega)
    rw [dfun_out EU EV m a b hEU hEV i (Or.inr hc2), h1, h2, zero_add, add_zero]
  · have e1 : (Ω^[m] (U1 + V1)) i = (Ω^[m] (EU + EV)) i := by
      apply iterate_finRule_congr
      intro j hj1 hj2
      rw [add_apply, add_apply, hwU j (by omega), hwV j (by omega)]
    have e2 : (Ω^[m] U1) i = (Ω^[m] EU) i := by
      apply iterate_finRule_congr
      intro j hj1 hj2
      exact hwU j (by omega)
    have e3 : (Ω^[m] V1) i = (Ω^[m] EV) i := by
      apply iterate_finRule_congr
      intro j hj1 hj2
      exact hwV j (by omega)
    rw [e1, e2, e3]
    generalize (Ω^[m] (EU + EV)) i = x
    generalize (Ω^[m] EU) i = y
    generalize (Ω^[m] EV) i = z
    revert x y z
    decide

/-- (private) two states run apart for `n1` steps, then `m` steps meeting. -/
private theorem meet (U0 V0 EU EV : FiniteConfiguration) (n1 m : ℕ) (a b : ℤ)
    (hsep : ∀ i j, U0 i ≠ 0 → V0 j ≠ 0 → i + 2 * n1 ≤ j)
    (hU : ∀ j, (Ω^[n1] U0) j ≠ 0 → j ≤ a) (hV : ∀ j, (Ω^[n1] V0) j ≠ 0 → b ≤ j)
    (hEU : ∀ j, EU j ≠ 0 → j ≤ a) (hEV : ∀ j, EV j ≠ 0 → b ≤ j)
    (hwU : ∀ j, b - 2 * m ≤ j → (Ω^[n1] U0) j = EU j)
    (hwV : ∀ j, j ≤ a + 2 * m → (Ω^[n1] V0) j = EV j) (i : ℤ) :
    (Ω^[m + n1] (U0 + V0)) i = (Ω^[m + n1] U0) i + (Ω^[m + n1] V0) i +
      ((Ω^[m] (EU + EV)) i + (Ω^[m] EU) i + (Ω^[m] EV) i) := by
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    iterate_f22_add_weak U0 V0 n1 hsep]
  exact meet_core _ _ EU EV m a b hU hV hEU hEV hwU hwV i

/-! ## Finite words, decided in the kernel -/

/-- (private) the list `L` read from cell `a`, as a finite state. -/
private noncomputable def listAt (L : List (ZMod 2)) (a : ℤ) : FiniteConfiguration :=
  τ a (listSeed L)

/-- (private) the word of `F` on the `n` cells from `lo`. -/
private def wordOf (F : ℤ → ZMod 2) (lo : ℤ) (n : ℕ) : List (ZMod 2) :=
  (List.range n).map fun j => F (lo + j)

private theorem listSeed_apply (L : List (ZMod 2)) (i : ℤ) : listSeed L i = listVal L i := by
  simpa using iterate_listSeed_apply L 0 i

private theorem listAt_apply (L : List (ZMod 2)) (a i : ℤ) : listAt L a i = listVal L (i - a) := by
  rw [listAt, FiniteConfiguration.translate_apply_sub, listSeed_apply]

private theorem iterate_listAt (L : List (ZMod 2)) (a : ℤ) (t : ℕ) :
    Ω^[t] (listAt L a) = listAt ((simStep f22)^[t] L) (a - t) := by
  ext i
  rw [listAt, iterate_translate (fun d s => LocalRule.finRule_translate f22 hq22 d s),
    FiniteConfiguration.translate_apply_sub, iterate_listSeed_apply, listAt_apply]
  congr 1
  ring

private theorem listAt_eq_of (L : List (ZMod 2)) (a : ℤ) (n : ℕ) (Z : FiniteConfiguration)
    (hn : L.length = n) (hz : ∀ i, Z i ≠ 0 → a ≤ i ∧ i < a + n)
    (h : ∀ j : ℕ, j < n → listVal L j = Z (a + j)) : listAt L a = Z := by
  ext i
  rw [listAt_apply]
  by_cases hi : a ≤ i ∧ i < a + n
  · have h1 := h (i - a).toNat (by omega)
    have e : a + (((i - a).toNat : ℕ) : ℤ) = i := by omega
    rw [e, Int.toNat_of_nonneg (show 0 ≤ i - a by omega)] at h1
    exact h1
  · have h2 : Z i = 0 := by
      by_contra hne
      exact hi (hz i hne)
    rw [h2]
    by_contra hne
    have := listVal_ne_zero_bounds _ _ hne
    rw [hn] at this
    exact hi ⟨by omega, by omega⟩

private theorem length_simStep_iterate (L : List (ZMod 2)) (t : ℕ) :
    ((simStep f22)^[t] L).length = L.length + 2 * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := length_simStep f22 ((simStep f22)^[t] L)
    omega

private theorem ne_zero_of_add_ne_zero {x y : FiniteConfiguration} {i : ℤ} (h : (x + y) i ≠ 0) :
    x i ≠ 0 ∨ y i ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [add_apply, hc.1, hc.2, add_zero]

/-- (private) the word of the state `cfg P 0` on the `n` cells from `lo`. -/
private def wordP (P : Finset ℤ) (lo : ℤ) (n : ℕ) : List (ZMod 2) :=
  wordOf (fun i => if i ∈ P then 1 else 0) lo n

private theorem cfg_eq_listAt (P : Finset ℤ) (lo : ℤ) (n : ℕ)
    (hP : ∀ x ∈ P, lo ≤ x ∧ x < lo + n)
    (h : ∀ j : ℕ, j < n → listVal (wordP P lo n) j = if lo + j ∈ P then 1 else 0) :
    cfg P 0 = listAt (wordP P lo n) lo := by
  symm
  apply listAt_eq_of _ _ n _ (by simp [wordP, wordOf])
  · intro i hi
    have := cfg_ne_zero hi
    have := hP _ this
    simpa using this
  · intro j hj
    rw [cfg_apply]
    simpa using h j hj

/-- The base of the left end's replication, at `16` steps. -/
private theorem left_end_base_16 :
    Ω^[16] (cfg endA 0) = cfg endA (-16) + cfg endA' 16 := by
  rw [cfg_eq_listAt endA (-14) 33 (fun x hx => by have := mem_endA hx; omega)
    (by decide +kernel), iterate_listAt]
  apply listAt_eq_of _ _ 65 _ (by rw [length_simStep_iterate]; simp [wordP, wordOf])
  · intro i hi
    rcases ne_zero_of_add_ne_zero hi with h | h
    · have := mem_endA (cfg_ne_zero h)
      omega
    · have := mem_endA' (cfg_ne_zero h)
      omega
  · simp only [add_apply, cfg_apply]
    decide +kernel

/-- The base of the left end's induction, at `32` steps. -/
private theorem left_end_base_32 :
    Ω^[32] (cfg endA 0) = cfg endA (-32) + cfg endA' 32 := by
  rw [cfg_eq_listAt endA (-14) 33 (fun x hx => by have := mem_endA hx; omega)
    (by decide +kernel), iterate_listAt]
  apply listAt_eq_of _ _ 97 _ (by rw [length_simStep_iterate]; simp [wordP, wordOf])
  · intro i hi
    rcases ne_zero_of_add_ne_zero hi with h | h
    · have := mem_endA (cfg_ne_zero h)
      omega
    · have := mem_endA' (cfg_ne_zero h)
      omega
  · simp only [add_apply, cfg_apply]
    decide +kernel

/-- The base of the frame's induction, at `46` steps. -/
private theorem frame_base :
    Ω^[46] (listSeed [1, 1, 0, 1]) = cfg endA (-32) + cfg endB 32 := by
  have h0 : listSeed [1, 1, 0, 1] = listAt [1, 1, 0, 1] 0 := by
    ext i
    rw [listAt_apply, listSeed_apply, sub_zero]
  rw [h0, iterate_listAt]
  apply listAt_eq_of _ _ 96 _ (by rw [length_simStep_iterate]; simp)
  · intro i hi
    rcases ne_zero_of_add_ne_zero hi with h | h
    · have := mem_endA (cfg_ne_zero h)
      omega
    · have := mem_endB (cfg_ne_zero h)
      omega
  · simp only [add_apply, cfg_apply]
    decide +kernel

/-- (private) the two windows at the edges of the ends, as one word: `endA'` moved `32` to the
left and `endB` moved `32` to the right, on the cells `-42` to `53`. -/
private def midWord : List (ZMod 2) :=
  wordOf (fun i => (if i + 32 ∈ endA' then 1 else 0) + (if i - 32 ∈ endB then 1 else 0)) (-42) 96

private theorem mid_eq : cfg endA' (-32) + cfg endB 32 = listAt midWord (-42) := by
  symm
  apply listAt_eq_of _ _ 96 _ (by simp [midWord, wordOf])
  · intro i hi
    rcases ne_zero_of_add_ne_zero hi with h | h
    · have := mem_endA' (cfg_ne_zero h)
      omega
    · have := mem_endB (cfg_ne_zero h)
      omega
  · simp only [add_apply, cfg_apply]
    decide +kernel

/-- The meeting of the two windows, decided: after `32` steps the cells `-11` to `18` are clear. -/
private theorem mid_clear (i : ℤ) (h1 : -11 ≤ i) (h2 : i ≤ 18) :
    (Ω^[32] (cfg endA' (-32) + cfg endB 32)) i = 0 := by
  have key : ∀ j : ℕ, j < 30 →
      listVal ((simStep f22)^[32] midWord) (((-11 : ℤ) + j) + 74) = 0 := by decide +kernel
  rw [mid_eq, iterate_listAt, listAt_apply]
  have := key (i + 11).toNat (by omega)
  have e : (-11 : ℤ) + (((i + 11).toNat : ℕ) : ℤ) = i := by omega
  rw [e] at this
  convert this using 2
  push_cast
  ring

/-- The meeting of the two windows, decided: the column at cell `0` of the windows, read at the
steps `q < 32`, is set exactly at `14`, `15`, `25`, `27` and `31`. -/
private theorem mid_column (q : ℕ) (hq : q < 32) :
    (Ω^[q] (cfg endA' (-32) + cfg endB 32)) 0 = 1 ↔
      q ∈ ({14, 15, 25, 27, 31} : Finset ℕ) := by
  have key : ∀ q < 32, listVal ((simStep f22)^[q] midWord) ((0 : ℤ) + 42 + q) = 1 ↔
      q ∈ ({14, 15, 25, 27, 31} : Finset ℕ) := by decide +kernel
  rw [mid_eq, iterate_listAt, listAt_apply]
  have := key q hq
  convert this using 3
  push_cast
  ring

/-- The column from the seed `1101` below `2 ^ 5 + 14`, decided. -/
private theorem column_small (t : ℕ) (ht : t < 46) :
    (Ω^[t] (listSeed [1, 1, 0, 1])) 0 = 1 ↔
      t ∈ ({0, 2, 5, 8, 10, 12, 14, 15, 21, 23, 25, 31, 39, 41, 45} : Finset ℕ) := by
  have key : ∀ t < 46, listVal ((simStep f22)^[t] [1, 1, 0, 1]) ((0 : ℤ) + t) = 1 ↔
      t ∈ ({0, 2, 5, 8, 10, 12, 14, 15, 21, 23, 25, 31, 39, 41, 45} : Finset ℕ) := by
    decide +kernel
  rw [iterate_listSeed_apply]
  exact key t ht

/-! ## The ends replicate -/

private theorem cfg_zero_sum (P : Finset ℤ) : ∑ c ∈ P, Finsupp.single c (1 : ZMod 2) = cfg P 0 := by
  simp [cfg]

private theorem cfg_sub_sum (P : Finset ℤ) (d : ℤ) :
    ∑ c ∈ P, Finsupp.single (c - d) (1 : ZMod 2) = cfg P (-d) := by
  simp [cfg, sub_eq_add_neg]

private theorem cfg_add_sum (P : Finset ℤ) (d : ℤ) :
    ∑ c ∈ P, Finsupp.single (c + d) (1 : ZMod 2) = cfg P d := rfl

private theorem iterate_two_pow_cfg {P : Finset ℤ} {c : ℤ} (hP : ∀ x ∈ P, x % 4 = c) (k : ℕ)
    (hk : 1 ≤ k) (i : ℤ) :
    (Ω^[2 ^ k] (cfg P 0)) i = cfg P (2 ^ k) i + cfg P (-2 ^ k) i := by
  rw [iterate_two_pow_coset _ (supportInCoset_cfg hP 0 (by norm_num)) k hk]
  simp only [cfg_apply, sub_zero, sub_neg_eq_add]

private theorem even_of_pow {K t : ℕ} (hK : 5 ≤ K) (ht : t + 32 = 2 ^ K) : t % 2 = 0 := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have : 2 ^ (K' + 1) = 2 * 2 ^ K' := by ring
  omega

private theorem edge_right_cfg {P : Finset ℤ} {c : ℤ} (hP : ∀ x ∈ P, x % 4 = c) (hi : ℤ)
    (hPi : ∀ x ∈ P, x ≤ hi) (K : ℕ) (hK : 5 ≤ K) (t : ℕ) (ht : t + 32 = 2 ^ K) (d j : ℤ)
    (hj : hi + d + t - 63 ≤ j) : (Ω^[t] (cfg P d)) j = cfg P (d + t) j := by
  rw [iterate_cfg_apply, iterate_even_coset _ (supportInCoset_cfg hP 0 (by norm_num)) t
    (even_of_pow hK ht),
    f90_edge_right (cfg P 0) hi (fun j hj => by have := hPi _ (cfg_ne_zero hj); omega) K hK t ht
      _ (by omega)]
  simp only [cfg_apply, sub_zero, sub_sub]

private theorem edge_left_cfg {P : Finset ℤ} {c : ℤ} (hP : ∀ x ∈ P, x % 4 = c) (lo : ℤ)
    (hPl : ∀ x ∈ P, lo ≤ x) (K : ℕ) (hK : 5 ≤ K) (t : ℕ) (ht : t + 32 = 2 ^ K) (d j : ℤ)
    (hj : j ≤ lo + d - t + 63) : (Ω^[t] (cfg P d)) j = cfg P (d - t) j := by
  rw [iterate_cfg_apply, iterate_even_coset _ (supportInCoset_cfg hP 0 (by norm_num)) t
    (even_of_pow hK ht),
    f90_edge_left (cfg P 0) lo (fun j hj => by have := hPl _ (cfg_ne_zero hj); omega) K hK t ht
      _ (by omega)]
  simp only [cfg_apply, sub_zero, sub_sub_eq_add_sub, sub_add_eq_add_sub]

/-- (private) the right end `endB`'s replication at the steps `2 ^ k`. -/
private theorem right_end (k : ℕ) (hk : 1 ≤ k) :
    Ω^[2 ^ k] (cfg endB 0) = cfg endB (-2 ^ k) + cfg endB (2 ^ k) := by
  ext i
  rw [iterate_two_pow_cfg (fun x hx => (mem_endB hx).2.2) k hk, add_apply, add_comm]

/-- (private) the left end's replication at the step `2 ^ k`. -/
private def LeftEnd (k : ℕ) : Prop :=
  Ω^[2 ^ k] (cfg endA 0) = cfg endA (-2 ^ k) + cfg endA' (2 ^ k)

/-- (private) the left end's edge after `n1` steps: near the right edge of the support, the orbit
is `endA'` moved right by the steps. -/
private def EdgeA (n1 : ℕ) : Prop :=
  ∀ x : ℤ, (n1 : ℤ) - 11 ≤ x → (Ω^[n1] (cfg endA 0)) x = cfg endA' n1 x

private theorem edgeA_zero : EdgeA 0 := by
  intro x hx
  rw [Function.iterate_zero, id, cfg_apply, cfg_apply]
  have h : x - 0 ∈ endA ↔ x - ((0 : ℕ) : ℤ) ∈ endA' := by
    simp only [endA, endA', Finset.mem_insert, Finset.mem_singleton, Nat.cast_zero, sub_zero]
    omega
  simp only [h]

private theorem dfun_left (i : ℤ) :
    (Ω^[32] (cfg endA' (-32) + cfg endA' 32)) i + (Ω^[32] (cfg endA' (-32))) i +
      (Ω^[32] (cfg endA' 32)) i = 0 := by
  have hc : ∀ d : ℤ, d % 4 = 0 → Rule22Sparse.SupportInCoset 4 ⇑(cfg endA' d) :=
    fun d hd => supportInCoset_cfg_endA' d hd
  have hsum : Rule22Sparse.SupportInCoset 4 ⇑(cfg endA' (-32) + cfg endA' 32) := by
    intro i j hi hj
    have key : ∀ i, (cfg endA' (-32) + cfg endA' 32) i ≠ 0 → i % 4 = 2 := by
      intro i hi
      rcases ne_zero_of_add_ne_zero hi with h | h
      · have := (mem_endA' (cfg_ne_zero h)).2.2
        omega
      · have := (mem_endA' (cfg_ne_zero h)).2.2
        omega
    have := key i hi
    have := key j hj
    omega
  have e : (32 : ℕ) = 2 ^ 5 := by norm_num
  rw [e, iterate_two_pow_coset _ hsum 5 (by norm_num),
    iterate_two_pow_coset _ (hc (-32) (by norm_num)) 5 (by norm_num),
    iterate_two_pow_coset _ (hc 32 (by norm_num)) 5 (by norm_num)]
  simp only [add_apply]
  generalize (cfg endA' (-32)) (i - 2 ^ 5) = a
  generalize (cfg endA' 32) (i - 2 ^ 5) = b
  generalize (cfg endA' (-32)) (i + 2 ^ 5) = c
  generalize (cfg endA' 32) (i + 2 ^ 5) = d
  revert a b c d
  decide

private theorem edgeA_succ (K : ℕ) (hK : 5 ≤ K) (hL : LeftEnd K) (n1 : ℕ)
    (hn : n1 + 32 = 2 ^ (K + 1)) : EdgeA n1 := by
  intro x hx
  have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have h32 : 32 ≤ 2 ^ K := le_trans (by norm_num) (le_two_pow_of_le 5 K hK)
  obtain ⟨n', hn'⟩ : ∃ n', n1 = n' + 2 ^ K := ⟨n1 - 2 ^ K, by omega⟩
  have hn'' : n' + 32 = 2 ^ K := by omega
  have hz : ((2 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ K := by push_cast; rfl
  have hc : (n1 : ℤ) = n' + (2 : ℤ) ^ K := by rw [hn']; push_cast; ring
  have hn'z : ((n' : ℕ) : ℤ) + 32 = (2 : ℤ) ^ K := by exact_mod_cast hn''
  have hit : Ω^[n1] (cfg endA 0) = Ω^[n'] (Ω^[2 ^ K] (cfg endA 0)) := by
    rw [hn', Function.iterate_add_apply]
  unfold LeftEnd at hL
  have hsep : ∀ i j, cfg endA (-2 ^ K) i ≠ 0 → cfg endA' (2 ^ K) j ≠ 0 →
      i + 2 * (n' : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := mem_endA (cfg_ne_zero hi)
    have h2' := mem_endA' (cfg_ne_zero hj)
    omega
  rw [hit, hL, iterate_f22_add_weak _ _ n' hsep, add_apply]
  have z1 : (Ω^[n'] (cfg endA (-2 ^ K))) x = 0 :=
    iterate_finRule_eq_zero_of_le f22 hq22 _ (18 - 2 ^ K)
      (fun j hj => by have := mem_endA (cfg_ne_zero hj); omega) n' x (by omega)
  rw [z1, zero_add,
    edge_right_cfg (c := 2) (fun x hx => (mem_endA' hx).2.2) 18 (fun x hx => (mem_endA' hx).2.1)
      K hK n' hn'' (2 ^ K) x (by omega)]
  have : (2 : ℤ) ^ K + n' = n1 := by omega
  rw [this]

private theorem leftEnd_succ (K : ℕ) (hK : 5 ≤ K) (n1 : ℕ) (hn : n1 + 32 = 2 ^ K)
    (hL : LeftEnd K) (hE : EdgeA n1) : LeftEnd (K + 1) := by
  unfold LeftEnd at hL ⊢
  have h2 : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
  have hz : ((2 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ K := by push_cast; rfl
  have hnz : (n1 : ℤ) + 32 = (2 : ℤ) ^ K := by exact_mod_cast hn
  have h32 : 32 ≤ 2 ^ K := le_trans (by norm_num) (le_two_pow_of_le 5 K hK)
  have hm : 2 ^ K = 32 + n1 := by omega
  have hz2 : (2 : ℤ) ^ (K + 1) = 2 * 2 ^ K := by ring
  have hsep : ∀ i j, cfg endA (-2 ^ K) i ≠ 0 → cfg endA' (2 ^ K) j ≠ 0 →
      i + 2 * (n1 : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := mem_endA (cfg_ne_zero hi)
    have h2' := mem_endA' (cfg_ne_zero hj)
    omega
  have hU : ∀ j, (Ω^[n1] (cfg endA (-2 ^ K))) j ≠ 0 → j ≤ -14 := by
    intro j hj
    by_contra hc
    apply hj
    exact iterate_finRule_eq_zero_of_le f22 hq22 _ (18 - 2 ^ K)
      (fun j hj => by have := mem_endA (cfg_ne_zero hj); omega) n1 j (by omega)
  have hV : ∀ j, (Ω^[n1] (cfg endA' (2 ^ K))) j ≠ 0 → 22 ≤ j := by
    intro j hj
    by_contra hc
    apply hj
    exact iterate_finRule_eq_zero_of_ge f22 hq22 _ (-10 + 2 ^ K)
      (fun j hj => by have := mem_endA' (cfg_ne_zero hj); omega) n1 j (by omega)
  have hEU : ∀ j, cfg endA' (-32) j ≠ 0 → j ≤ -14 := by
    intro j hj
    have := mem_endA' (cfg_ne_zero hj)
    omega
  have hEV : ∀ j, cfg endA' 32 j ≠ 0 → 22 ≤ j := by
    intro j hj
    have := mem_endA' (cfg_ne_zero hj)
    omega
  have hwU : ∀ j : ℤ, 22 - 2 * ((32 : ℕ) : ℤ) ≤ j →
      (Ω^[n1] (cfg endA (-2 ^ K))) j = cfg endA' (-32) j := by
    intro j hj
    rw [iterate_cfg_apply, hE _ (by omega)]
    have e : j - -2 ^ K - (n1 : ℤ) = j - -32 := by omega
    simp only [cfg_apply, e]
  have hwV : ∀ j : ℤ, j ≤ -14 + 2 * ((32 : ℕ) : ℤ) →
      (Ω^[n1] (cfg endA' (2 ^ K))) j = cfg endA' 32 j := by
    intro j hj
    rw [edge_left_cfg (c := 2) (fun x hx => (mem_endA' hx).2.2) (-10)
      (fun x hx => (mem_endA' hx).1) K hK n1 hn (2 ^ K) j (by omega)]
    have e : (2 : ℤ) ^ K - n1 = 32 := by omega
    rw [e]
  rw [h2, Function.iterate_add_apply, hL]
  ext i
  have key := meet (cfg endA (-2 ^ K)) (cfg endA' (2 ^ K)) (cfg endA' (-32)) (cfg endA' 32) n1 32
    (-14) 22 hsep hU hV hEU hEV hwU hwV i
  rw [dfun_left i, add_zero, ← hm] at key
  rw [key, iterate_cfg_apply _ endA (-2 ^ K) i, iterate_cfg_apply _ endA' (2 ^ K) i, hL,
    iterate_two_pow_cfg (c := 2) (fun x hx => (mem_endA' hx).2.2) K (by omega)]
  simp only [add_apply, cfg_apply]
  have e1 : i - -2 ^ K - -2 ^ K = i - -2 ^ (K + 1) := by ring
  have e2 : i - -2 ^ K - 2 ^ K = i := by ring
  have e3 : i - 2 ^ K - 2 ^ K = i - 2 ^ (K + 1) := by ring
  have e4 : i - 2 ^ K - -2 ^ K = i := by ring
  rw [e1, e2, e3, e4]
  generalize (if i - -2 ^ (K + 1) ∈ endA then (1 : ZMod 2) else 0) = a
  generalize (if i ∈ endA' then (1 : ZMod 2) else 0) = b
  generalize (if i - 2 ^ (K + 1) ∈ endA' then (1 : ZMod 2) else 0) = c
  revert a b c
  decide

private theorem leftEnd_edge (k : ℕ) (hk : 5 ≤ k) :
    LeftEnd k ∧ ∀ n1 : ℕ, n1 + 32 = 2 ^ k → EdgeA n1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨?_, fun n1 hn => ?_⟩
    · unfold LeftEnd
      simpa using left_end_base_32
    · have : n1 = 0 := by norm_num at hn; omega
      subst this
      exact edgeA_zero
  | succ K hK ih =>
    obtain ⟨hL, hE⟩ := ih
    refine ⟨?_, fun n1 hn => edgeA_succ K hK hL n1 hn⟩
    obtain ⟨n1, hn⟩ : ∃ n1, n1 + 32 = 2 ^ K :=
      ⟨2 ^ K - 32, by have := le_two_pow_of_le 5 K hK; omega⟩
    exact leftEnd_succ K hK n1 hn hL (hE n1 hn)

private theorem leftEnd_all (k : ℕ) (hk : 4 ≤ k) : LeftEnd k := by
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h
    unfold LeftEnd
    simpa using left_end_base_16
  · exact (leftEnd_edge k h).1

/-! ## The frame -/

/-- (private) the seed `1101`'s state at the step `2 ^ k + 14`. -/
private def Frame (k : ℕ) : Prop :=
  Ω^[2 ^ k + 14] (listSeed [1, 1, 0, 1]) = cfg endA (-2 ^ k) + cfg endB (2 ^ k)

private theorem dfun_frame (i : ℤ) :
    (Ω^[32] (cfg endA' (-32) + cfg endB 32)) i + (Ω^[32] (cfg endA' (-32))) i +
      (Ω^[32] (cfg endB 32)) i = cfg endA' 0 i + cfg endB 0 i := by
  by_cases hmid : -11 ≤ i ∧ i ≤ 18
  · rw [mid_clear i hmid.1 hmid.2, zero_add]
    have e : (32 : ℕ) = 2 ^ 5 := by norm_num
    rw [e, iterate_cfg_apply _ endA' (-32) i, iterate_cfg_apply _ endB 32 i,
      iterate_two_pow_cfg (c := 2) (fun x hx => (mem_endA' hx).2.2) 5 (by norm_num),
      iterate_two_pow_cfg (c := 1) (fun x hx => (mem_endB hx).2.2) 5 (by norm_num)]
    simp only [cfg_apply]
    have n1 : i - -32 - -2 ^ 5 ∉ endA' := fun h => by have := mem_endA' h; omega
    have n2 : i - 32 - 2 ^ 5 ∉ endB := fun h => by have := mem_endB h; omega
    have m1 : i - -32 - 2 ^ 5 = i - 0 := by ring
    have m2 : i - 32 - -2 ^ 5 = i - 0 := by ring
    rw [m1, m2]
    simp only [n1, n2, ↓reduceIte, add_zero, zero_add]
  · have hout : i + ((32 : ℕ) : ℤ) < 21 ∨ -14 < i - ((32 : ℕ) : ℤ) := by omega
    rw [dfun_out (cfg endA' (-32)) (cfg endB 32) 32 (-14) 21
      (fun j hj => by have := mem_endA' (cfg_ne_zero hj); omega)
      (fun j hj => by have := mem_endB (cfg_ne_zero hj); omega) i hout]
    have h1 : cfg endA' 0 i = 0 := by
      have : i - 0 ∉ endA' := fun h => by have := mem_endA' h; omega
      rw [cfg_apply]
      simp only [this, ↓reduceIte]
    have h2 : cfg endB 0 i = 0 := by
      have : i - 0 ∉ endB := fun h => by have := mem_endB h; omega
      rw [cfg_apply]
      simp only [this, ↓reduceIte]
    rw [h1, h2, add_zero]

/-- (private) the facts about the two ends' orbits at `2 ^ k - 32` steps that the meeting needs. -/
private theorem frame_windows (k : ℕ) (hk : 5 ≤ k) (n1 : ℕ) (hn : n1 + 32 = 2 ^ k)
    (hE : EdgeA n1) :
    (∀ i j, cfg endA (-2 ^ k) i ≠ 0 → cfg endB (2 ^ k) j ≠ 0 → i + 2 * (n1 : ℤ) ≤ j) ∧
    (∀ j, (Ω^[n1] (cfg endA (-2 ^ k))) j ≠ 0 → j ≤ -14) ∧
    (∀ j, (Ω^[n1] (cfg endB (2 ^ k))) j ≠ 0 → 21 ≤ j) ∧
    (∀ j : ℤ, -43 ≤ j → (Ω^[n1] (cfg endA (-2 ^ k))) j = cfg endA' (-32) j) ∧
    (∀ j : ℤ, j ≤ 50 → (Ω^[n1] (cfg endB (2 ^ k))) j = cfg endB 32 j) := by
  have hnz : (n1 : ℤ) + 32 = (2 : ℤ) ^ k := by exact_mod_cast hn
  have h32 : 32 ≤ 2 ^ k := le_trans (by norm_num) (le_two_pow_of_le 5 k hk)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    have h1 := mem_endA (cfg_ne_zero hi)
    have h2' := mem_endB (cfg_ne_zero hj)
    omega
  · intro j hj
    by_contra hc
    apply hj
    exact iterate_finRule_eq_zero_of_le f22 hq22 _ (18 - 2 ^ k)
      (fun j hj => by have := mem_endA (cfg_ne_zero hj); omega) n1 j (by omega)
  · intro j hj
    by_contra hc
    apply hj
    exact iterate_finRule_eq_zero_of_ge f22 hq22 _ (-11 + 2 ^ k)
      (fun j hj => by have := mem_endB (cfg_ne_zero hj); omega) n1 j (by omega)
  · intro j hj
    rw [iterate_cfg_apply, hE _ (by omega)]
    have e : j - -2 ^ k - (n1 : ℤ) = j - -32 := by omega
    simp only [cfg_apply, e]
  · intro j hj
    rw [edge_left_cfg (c := 1) (fun x hx => (mem_endB hx).2.2) (-11)
      (fun x hx => (mem_endB hx).1) k hk n1 hn (2 ^ k) j (by omega)]
    have e : (2 : ℤ) ^ k - n1 = 32 := by omega
    rw [e]

private theorem frame_succ (K : ℕ) (hK : 5 ≤ K) (n1 : ℕ) (hn : n1 + 32 = 2 ^ K)
    (hL : LeftEnd K) (hE : EdgeA n1) (hF : Frame K) : Frame (K + 1) := by
  unfold Frame at hF ⊢
  unfold LeftEnd at hL
  have h2 : 2 ^ (K + 1) + 14 = 2 ^ K + (2 ^ K + 14) := by ring
  have hm : 2 ^ K = 32 + n1 := by omega
  obtain ⟨hsep, hU, hV, hwU, hwV⟩ := frame_windows K hK n1 hn hE
  rw [h2, Function.iterate_add_apply, hF]
  ext i
  have key := meet (cfg endA (-2 ^ K)) (cfg endB (2 ^ K)) (cfg endA' (-32)) (cfg endB 32) n1 32
    (-14) 21 hsep hU hV
    (fun j hj => by have := mem_endA' (cfg_ne_zero hj); omega)
    (fun j hj => by have := mem_endB (cfg_ne_zero hj); omega)
    (fun j hj => hwU j (by omega)) (fun j hj => hwV j (by omega)) i
  rw [dfun_frame i, ← hm] at key
  rw [key, iterate_cfg_apply _ endA (-2 ^ K) i, iterate_cfg_apply _ endB (2 ^ K) i, hL,
    right_end K (by omega)]
  simp only [add_apply, cfg_apply, sub_zero]
  have e1 : i - -2 ^ K - -2 ^ K = i - -2 ^ (K + 1) := by ring
  have e2 : i - -2 ^ K - 2 ^ K = i := by ring
  have e3 : i - 2 ^ K - 2 ^ K = i - 2 ^ (K + 1) := by ring
  have e4 : i - 2 ^ K - -2 ^ K = i := by ring
  rw [e1, e2, e3, e4]
  generalize (if i - -2 ^ (K + 1) ∈ endA then (1 : ZMod 2) else 0) = a
  generalize (if i ∈ endA' then (1 : ZMod 2) else 0) = b
  generalize (if i - 2 ^ (K + 1) ∈ endB then (1 : ZMod 2) else 0) = c
  generalize (if i ∈ endB then (1 : ZMod 2) else 0) = d
  revert a b c d
  decide

private theorem frame_all (k : ℕ) (hk : 5 ≤ k) : Frame k := by
  induction k, hk using Nat.le_induction with
  | base =>
    unfold Frame
    simpa using frame_base
  | succ K hK ih =>
    obtain ⟨n1, hn⟩ : ∃ n1, n1 + 32 = 2 ^ K :=
      ⟨2 ^ K - 32, by have := le_two_pow_of_le 5 K hK; omega⟩
    exact frame_succ K hK n1 hn (leftEnd_edge K hK).1 ((leftEnd_edge K hK).2 n1 hn) ih

/-! ## The column -/

private theorem column_before (k : ℕ) (hk : 5 ≤ k) (n1 : ℕ) (hn : n1 + 32 = 2 ^ k) (r : ℕ)
    (hr : r < n1) : (Ω^[r + (2 ^ k + 14)] (listSeed [1, 1, 0, 1])) 0 = 0 := by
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
  have z1 : (Ω^[r] (cfg endA (-2 ^ k))) 0 = 0 :=
    iterate_finRule_eq_zero_of_le f22 hq22 _ (18 - 2 ^ k)
      (fun j hj => by have := mem_endA (cfg_ne_zero hj); omega) r 0 (by omega)
  have z2 : (Ω^[r] (cfg endB (2 ^ k))) 0 = 0 :=
    iterate_finRule_eq_zero_of_ge f22 hq22 _ (-11 + 2 ^ k)
      (fun j hj => by have := mem_endB (cfg_ne_zero hj); omega) r 0 (by omega)
  rw [z1, z2, add_zero]

private theorem column_after (k : ℕ) (hk : 5 ≤ k) (n1 : ℕ) (hn : n1 + 32 = 2 ^ k)
    (hE : EdgeA n1) (q : ℕ) (hq : q < 32) :
    (Ω^[q + n1 + (2 ^ k + 14)] (listSeed [1, 1, 0, 1])) 0 = 1 ↔
      q ∈ ({14, 15, 25, 27, 31} : Finset ℕ) := by
  have hF := frame_all k hk
  unfold Frame at hF
  obtain ⟨hsep, hU, hV, hwU, hwV⟩ := frame_windows k hk n1 hn hE
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hF,
    iterate_f22_add_weak _ _ n1 (fun i j hi hj => hsep i j hi hj)]
  have e : (Ω^[q] (Ω^[n1] (cfg endA (-2 ^ k)) + Ω^[n1] (cfg endB (2 ^ k)))) 0 =
      (Ω^[q] (cfg endA' (-32) + cfg endB 32)) 0 := by
    apply iterate_finRule_congr
    intro j hj1 hj2
    rw [add_apply, add_apply, hwU j (by omega), hwV j (by omega)]
  rw [e]
  exact mid_column q hq

/-- (private) the times the column is set, as the statement of the column theorem gives them. -/
private def ColSet (t : ℕ) : Prop :=
  t ∈ ({0, 2, 5, 8, 10, 12, 14, 15, 21, 23, 25, 31} : Finset ℕ) ∨
    (∃ k, 5 ≤ k ∧ (t = 2 ^ k + 7 ∨ t = 2 ^ k + 9 ∨ t = 2 ^ k + 13)) ∨
      ∃ k, 6 ≤ k ∧ (t + 4 = 2 ^ k ∨ t + 3 = 2 ^ k)

private theorem colSet_iff (k : ℕ) (hk : 5 ≤ k) (t : ℕ) (h1 : 2 ^ k + 14 ≤ t)
    (h2 : t < 2 ^ (k + 1) + 14) :
    ColSet t ↔ (t + 4 = 2 ^ (k + 1) ∨ t + 3 = 2 ^ (k + 1) ∨ t = 2 ^ (k + 1) + 7 ∨
      t = 2 ^ (k + 1) + 9 ∨ t = 2 ^ (k + 1) + 13) := by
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
    rcases h with h | h | h | h | h
    · exact Or.inr (Or.inr ⟨k + 1, by omega, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨k + 1, by omega, Or.inr h⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inr (Or.inl h)⟩)
    · exact Or.inr (Or.inl ⟨k + 1, by omega, Or.inr (Or.inr h)⟩)

private theorem colSet_small (t : ℕ) (ht : t < 46) :
    ColSet t ↔ t ∈ ({0, 2, 5, 8, 10, 12, 14, 15, 21, 23, 25, 31, 39, 41, 45} : Finset ℕ) := by
  constructor
  · rintro (hS | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢
      omega
    · have h32 : 2 ^ 5 ≤ 2 ^ k := le_two_pow_of_le 5 k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hk6
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have h64 : 2 ^ 6 ≤ 2 ^ k := le_two_pow_of_le 6 k hk6
        omega
    · have h64 : 2 ^ 6 ≤ 2 ^ k := le_two_pow_of_le 6 k hk
      omega
  · intro h
    have h' : t ∈ ({0, 2, 5, 8, 10, 12, 14, 15, 21, 23, 25, 31} : Finset ℕ) ∨ t = 39 ∨ t = 41 ∨
        t = 45 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    rcases h' with h' | rfl | rfl | rfl
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inl (by norm_num)⟩)
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inr (Or.inl (by norm_num))⟩)
    · exact Or.inr (Or.inl ⟨5, le_refl _, Or.inr (Or.inr (by norm_num))⟩)

private theorem column_eq_one_iff_colSet (t : ℕ) :
    (Ω^[t] (listSeed [1, 1, 0, 1])) 0 = 1 ↔ ColSet t := by
  by_cases ht : t < 46
  · rw [column_small t ht, colSet_small t ht]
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
    rw [colSet_iff k hk5 t (by omega) (by omega)]
    by_cases hrn : r < n1
    · have hz := column_before k hk5 n1 hn r hrn
      rw [← hr] at hz
      rw [hz]
      constructor
      · intro h
        exact absurd h (by decide)
      · intro h
        omega
    · obtain ⟨q, hq⟩ : ∃ q, r = q + n1 := ⟨r - n1, by omega⟩
      have hq32 : q < 32 := by omega
      have := column_after k hk5 n1 hn ((leftEnd_edge k hk5).2 n1 hn) q hq32
      have e : q + n1 + (2 ^ k + 14) = t := by omega
      rw [e] at this
      rw [this]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro h <;> omega

/-! ## The public statements -/

/-- **The right end of the seed `1101` replicates**: seven cells on the coset `1` of `4ℤ`, `-11`,
`-3`, `1`, `5`, `9`, `13` and `17`, are after `2 ^ k` steps of rule `22`, `k ≥ 4`, those seven cells
moved `2 ^ k` to the left together with those seven cells moved `2 ^ k` to the right
([RuleSpace] §4). On one coset of `4ℤ` rule `22` is rule `90` at even times, and `2 ^ k` steps of
rule `90` add the two translates. -/
theorem iterate_f22_seed1101_right_end_two_pow (k : ℕ) (hk : 4 ≤ k) :
    (finRule f22 hq22)^[2 ^ k]
        (∑ c ∈ ({-11, -3, 1, 5, 9, 13, 17} : Finset ℤ), Finsupp.single c 1) =
      ∑ c ∈ ({-11, -3, 1, 5, 9, 13, 17} : Finset ℤ), Finsupp.single (c - 2 ^ k) 1 +
        ∑ c ∈ ({-11, -3, 1, 5, 9, 13, 17} : Finset ℤ), Finsupp.single (c + 2 ^ k) 1 := by
  have h := right_end k (by omega)
  change (finRule f22 hq22)^[2 ^ k] (∑ c ∈ endB, Finsupp.single c 1) =
    ∑ c ∈ endB, Finsupp.single (c - 2 ^ k) 1 + ∑ c ∈ endB, Finsupp.single (c + 2 ^ k) 1
  rw [cfg_zero_sum, cfg_sub_sum, cfg_add_sum]
  exact h

/-- **The left end of the seed `1101` replicates**: the block `11101` at `-14` with seven cells on
the coset `2` of `4ℤ`, namely `-10`, `-2`, `2`, `6`, `10`, `14` and `18`, is after `2 ^ k` steps of
rule `22`, `k ≥ 4`, itself moved `2 ^ k` to the left together with those seven cells moved `2 ^ k`
to the right ([RuleSpace] §4). The two copies run apart until the last `32` steps before `2 ^ k`,
where the seven cells at the right edge of the left copy and the seven at the left edge of the
right copy lie on the coset `2` of `4ℤ` and rule `22` is rule `90`. -/
theorem iterate_f22_seed1101_left_end_two_pow (k : ℕ) (hk : 4 ≤ k) :
    (finRule f22 hq22)^[2 ^ k]
        (∑ c ∈ ({-14, -13, -12, -10, -2, 2, 6, 10, 14, 18} : Finset ℤ), Finsupp.single c 1) =
      ∑ c ∈ ({-14, -13, -12, -10, -2, 2, 6, 10, 14, 18} : Finset ℤ),
          Finsupp.single (c - 2 ^ k) 1 +
        ∑ c ∈ ({-10, -2, 2, 6, 10, 14, 18} : Finset ℤ), Finsupp.single (c + 2 ^ k) 1 := by
  have h := leftEnd_all k hk
  unfold LeftEnd at h
  change (finRule f22 hq22)^[2 ^ k] (∑ c ∈ endA, Finsupp.single c 1) =
    ∑ c ∈ endA, Finsupp.single (c - 2 ^ k) 1 + ∑ c ∈ endA', Finsupp.single (c + 2 ^ k) 1
  rw [cfg_zero_sum, cfg_sub_sum, cfg_add_sum]
  exact h

/-- **The frame of the seed `1101`**: at every step `2 ^ k + 14`, `k ≥ 5`, rule `22` has carried
the seed `1101` to the left end moved `2 ^ k` to the left and the right end moved `2 ^ k` to the
right, the two ends of the replication theorems above ([RuleSpace] §4). The ends run apart until
`32` steps before the next power, where a finite window at each edge, run together, leaves the
cells between them clear. -/
theorem iterate_f22_seed1101_two_pow_add_fourteen (k : ℕ) (hk : 5 ≤ k) :
    (finRule f22 hq22)^[2 ^ k + 14] (listSeed [1, 1, 0, 1]) =
      ∑ c ∈ ({-14, -13, -12, -10, -2, 2, 6, 10, 14, 18} : Finset ℤ),
          Finsupp.single (c - 2 ^ k) 1 +
        ∑ c ∈ ({-11, -3, 1, 5, 9, 13, 17} : Finset ℤ), Finsupp.single (c + 2 ^ k) 1 := by
  have h := frame_all k hk
  unfold Frame at h
  change (finRule f22 hq22)^[2 ^ k + 14] (listSeed [1, 1, 0, 1]) =
    ∑ c ∈ endA, Finsupp.single (c - 2 ^ k) 1 + ∑ c ∈ endB, Finsupp.single (c + 2 ^ k) 1
  rw [cfg_sub_sum, cfg_add_sum]
  exact h

/-- **The column of the seed `1101` at cell `0`**: set at the twelve steps `0`, `2`, `5`, `8`,
`10`, `12`, `14`, `15`, `21`, `23`, `25` and `31`, at `2 ^ k + 7`, `2 ^ k + 9` and `2 ^ k + 13` for
`k ≥ 5`, and at `2 ^ k - 4` and `2 ^ k - 3` for `k ≥ 6`, and nowhere else ([RuleSpace] §4).
Below `2 ^ 5 + 14` the column is read off the computation; between `2 ^ k + 14` and
`2 ^ (k + 1) + 14` cell `0` is clear while the two ends of the frame are far apart, and in the
last `32` steps before `2 ^ (k + 1)` it is read through the finite window the two edges span,
which gives the five times. -/
theorem observedColumn_f22_seed1101_eq_one_iff (t : ℕ) :
    observedColumn (finRule f22 hq22) (listSeed [1, 1, 0, 1]) 0 t = 1 ↔
      t ∈ ({0, 2, 5, 8, 10, 12, 14, 15, 21, 23, 25, 31} : Finset ℕ) ∨
        (∃ k, 5 ≤ k ∧ (t = 2 ^ k + 7 ∨ t = 2 ^ k + 9 ∨ t = 2 ^ k + 13)) ∨
          ∃ k, 6 ≤ k ∧ (t + 4 = 2 ^ k ∨ t + 3 = 2 ^ k) :=
  column_eq_one_iff_colSet t

/-- **The column of the seed `1101` at cell `0` is not eventually periodic** ([RuleSpace] §4):
it is set at times that grow without bound, `2 ^ k - 4`, and clear on runs of every length, from
`2 ^ k + 14` on. -/
theorem not_eventuallyPeriodic_observedColumn_f22_seed1101 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f22 hq22) (listSeed [1, 1, 0, 1]) 0) := by
  apply not_eventuallyPeriodic_of_late_one_of_late_zero_runs
  · intro T
    have hlt := Nat.lt_two_pow_self (n := T + 6)
    refine ⟨2 ^ (T + 6) - 4, by omega, ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 1, 0, 1]) 0
      (2 ^ (T + 6) - 4)) with h | h
    · exfalso
      have := (column_eq_one_iff_colSet (2 ^ (T + 6) - 4)).mpr
        (Or.inr (Or.inr ⟨T + 6, le_add_self, Or.inl (by omega)⟩))
      change (finRule f22 hq22)^[2 ^ (T + 6) - 4] (listSeed [1, 1, 0, 1]) 0 = 0 at h
      rw [h] at this
      exact absurd this (by decide)
    · exact h
  · intro n T
    have hlt := Nat.lt_two_pow_self (n := n + T)
    have hp : 2 ^ (n + T + 6) = 64 * 2 ^ (n + T) := by ring
    have hp1 : 2 ^ (n + T + 6 + 1) = 2 * 2 ^ (n + T + 6) := by ring
    refine ⟨2 ^ (n + T + 6) + 14, by omega, fun r hr => ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 1, 0, 1]) 0
      (2 ^ (n + T + 6) + 14 + r)) with h | h
    · exact h
    · exfalso
      have h' := (column_eq_one_iff_colSet (2 ^ (n + T + 6) + 14 + r)).mp h
      rw [colSet_iff (n + T + 6) (by omega) _ (by omega) (by omega)] at h'
      omega

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_seed1101_right_end_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_seed1101_right_end_two_pow

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_seed1101_left_end_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_seed1101_left_end_two_pow

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_seed1101_two_pow_add_fourteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_seed1101_two_pow_add_fourteen

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f22_seed1101_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f22_seed1101_eq_one_iff

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f22_seed1101' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f22_seed1101

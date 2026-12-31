module

public import ECA.Rule22Seed1101
public import ECA.Rule22MoreSeeds
import all ECA.Rule22Seed1101
import all ECA.Rule22MoreSeeds
import all ECA.Rule22SeedFrames
import all ECA.Rule22TwoCells
import all ECA.StretchColumns
import all ECA.ObservedColumn
import all ECA.Growth

/-!
# Rule `22`: the frame of the seed `1111`, and the column at cell `0` it decides
([RuleSpace] §4, the section on columns, windows and rays)

Rule `22` carries the seed `1111` at cells `0` to `3`, at every step `2 ^ k + 16` with `k ≥ 5`, to
two patterns each `2 ^ k` away from where they began: the left end, the block `11101` at `-16`
together with the cell `16`, moved `2 ^ k` to the left, and the right end, its mirror image about
`3 / 2`, the cells `-13`, `15`, `17`, `18` and `19`, moved `2 ^ k` to the right
(`iterate_f22_seed1111_two_pow_add_sixteen`). Each end replicates alone: the left end at `2 ^ k`,
`k ≥ 2`, is itself moved `2 ^ k` to the left together with its two cells `-12` and `16`, which lie
on the coset `0` of `4ℤ`, moved `2 ^ k` to the right
(`iterate_f22_seed1111_left_end_two_pow`), and the right end is the left end reflected
(`iterate_f22_seed1111_right_end_two_pow`, by `finRule_f22_reflect`). The two ends run apart until
the last `32` steps before the next power of two, and a finite window at each edge, the two cells
`-12` and `16` moved `32` to the left and the two cells `-13` and `15` moved `32` to the right,
run together on the four cells they span, leave the cells `-13` to `16` clear while apart they give
the pairs back.
The column at cell `0` is set exactly at the eleven steps `0`, `2`, `4`, `5`, `7`, `9`, `10`, `14`,
`15`, `28` and `29`, and at `2 ^ k`, `2 ^ k + 1`, `2 ^ k + 4`, `2 ^ k + 5`, `2 ^ k + 12` and
`2 ^ k + 13` for `k ≥ 5` (`observedColumn_f22_seed1111_eq_one_iff`), and is not eventually
periodic (`not_eventuallyPeriodic_observedColumn_f22_seed1111`).

## Main results

* `iterate_f22_seed1111_left_end_two_pow` — the left end at the steps `2 ^ k`, `k ≥ 2`.
* `iterate_f22_seed1111_right_end_two_pow` — the right end at the steps `2 ^ k`, `k ≥ 2`.
* `iterate_f22_seed1111_two_pow_add_sixteen` — the frame of the seed `1111` at the steps
  `2 ^ k + 16`, `k ≥ 5`.
* `observedColumn_f22_seed1111_eq_one_iff` — the column at cell `0` from the seed `1111`.
* `not_eventuallyPeriodic_observedColumn_f22_seed1111` — **that column is not eventually
  periodic**.
-/

open private zmod2_cases finRule_iterate_support iterate_f22_add_weak from ECA.Rule22TwoCells
open private iterate_translate FiniteConfiguration.translate_apply_sub LocalRule.finRule_translate
  from ECA.ObservedColumn
open private iterate_listSeed_apply listVal_ne_zero_bounds pow_trichotomy le_two_pow_of_le
  from ECA.Rule22SeedFrames
open private FiniteConfiguration.reflect_apply from ECA.Growth
open private iterate_f22_reflect from ECA.Rule22MoreSeeds
open private cfg cfg_apply cfg_ne_zero supportInCoset_cfg iterate_finRule_congr
  iterate_finRule_eq_zero_of_le iterate_finRule_eq_zero_of_ge iterate_cfg_apply
  iterate_two_pow_coset dfun_out meet listAt listAt_apply iterate_listAt listAt_eq_of
  length_simStep_iterate ne_zero_of_add_ne_zero wordP wordOf cfg_eq_listAt listSeed_apply
  cfg_zero_sum cfg_sub_sum cfg_add_sum iterate_two_pow_cfg even_of_pow edge_right_cfg
  edge_left_cfg from ECA.Rule22Seed1101

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

-- Shorthand for `FiniteConfiguration.translate`, which Mathlib's root-level `translate` can
-- make ambiguous.
local notation "τ" => FiniteConfiguration.translate

local notation "Ω" => finRule f22 hq22

/-! ## The ends, as sets of cells -/

/-- (private) the left end: the block `11101` at `-16` with the cell `16`. -/
private def endP : Finset ℤ := {-16, -15, -14, -12, 16}

/-- (private) the two cells of `endP` on the coset `0` of `4ℤ`. -/
private def endP' : Finset ℤ := {-12, 16}

/-- (private) the right end, the left end reflected about `3 / 2`. -/
private def endQ : Finset ℤ := {-13, 15, 17, 18, 19}

/-- (private) the two cells of `endQ` on the coset `3` of `4ℤ`. -/
private def endQ' : Finset ℤ := {-13, 15}

private theorem mem_endP {x : ℤ} (h : x ∈ endP) : -16 ≤ x ∧ x ≤ 16 := by
  simp only [endP, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem mem_endP' {x : ℤ} (h : x ∈ endP') : -12 ≤ x ∧ x ≤ 16 ∧ x % 4 = 0 := by
  simp only [endP', Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem mem_endQ {x : ℤ} (h : x ∈ endQ) : -13 ≤ x ∧ x ≤ 19 := by
  simp only [endQ, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem mem_endQ' {x : ℤ} (h : x ∈ endQ') : -13 ≤ x ∧ x ≤ 15 ∧ x % 4 = 3 := by
  simp only [endQ', Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem mem_endQ_iff (x : ℤ) : x ∈ endQ ↔ 3 - x ∈ endP := by
  simp only [endQ, endP, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem mem_endQ'_iff (x : ℤ) : x ∈ endQ' ↔ 3 - x ∈ endP' := by
  simp only [endQ', endP', Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ## The mirror -/

/-- (private) `n` steps of rule `22` on a reflected and moved state read at a cell. -/
private theorem iterate_mirror (s : FiniteConfiguration) (n : ℕ) (i : ℤ) :
    (Ω^[n] (τ 3 (reflect s))) i = (Ω^[n] s) (3 - i) := by
  rw [iterate_translate (fun d s => LocalRule.finRule_translate f22 hq22 d s),
    FiniteConfiguration.translate_apply_sub, iterate_f22_reflect, reflect_apply]
  congr 1
  ring

private theorem cfg_endQ_eq (d : ℤ) : cfg endQ d = τ 3 (reflect (cfg endP (-d))) := by
  ext i
  rw [FiniteConfiguration.translate_apply_sub, reflect_apply, cfg_apply, cfg_apply]
  have h : i - d ∈ endQ ↔ -(i - 3) - -d ∈ endP := by
    have e : 3 - (i - d) = -(i - 3) - -d := by ring
    rw [mem_endQ_iff, e]
  simp only [h]

/-- (private) the right end's orbit is the left end's, read at the mirrored cell. -/
private theorem iterate_cfg_endQ (n : ℕ) (d i : ℤ) :
    (Ω^[n] (cfg endQ d)) i = (Ω^[n] (cfg endP (-d))) (3 - i) := by
  rw [cfg_endQ_eq, iterate_mirror]

/-! ## The left end replicates -/

private theorem supportInCoset_cfg_endP' (d : ℤ) (hd : d % 4 = 0) :
    Rule22Sparse.SupportInCoset 4 ⇑(cfg endP' d) :=
  supportInCoset_cfg (c := 0) (fun _ hx => (mem_endP' hx).2.2) d hd

/-- (private) a base of the left end's replication, given by a finite check on words. -/
private theorem left_base_aux (t : ℕ)
    (h : ∀ j : ℕ, j < 33 + 2 * t → listVal ((simStep f22)^[t] (wordP endP (-16) 33)) j =
      (cfg endP (-(t : ℤ)) + cfg endP' t) (-16 - (t : ℤ) + j)) :
    Ω^[t] (cfg endP 0) = cfg endP (-(t : ℤ)) + cfg endP' t := by
  rw [cfg_eq_listAt endP (-16) 33 (fun x hx => by have := mem_endP hx; omega)
    (by decide +kernel), iterate_listAt]
  apply listAt_eq_of _ _ (33 + 2 * t) _ (by rw [length_simStep_iterate]; simp [wordP, wordOf])
  · intro i hi
    rcases ne_zero_of_add_ne_zero hi with h | h
    · have := mem_endP (cfg_ne_zero h)
      omega
    · have := mem_endP' (cfg_ne_zero h)
      omega
  · exact h

/-- (private) the left end's replication at the step `2 ^ k`. -/
private def LeftEndRep (k : ℕ) : Prop :=
  Ω^[2 ^ k] (cfg endP 0) = cfg endP (-2 ^ k) + cfg endP' (2 ^ k)

private theorem leftRep_base_two : LeftEndRep 2 := by
  have h := left_base_aux 4 (by simp only [add_apply, cfg_apply]; decide +kernel)
  simpa [LeftEndRep] using h

private theorem leftRep_base_three : LeftEndRep 3 := by
  have h := left_base_aux 8 (by simp only [add_apply, cfg_apply]; decide +kernel)
  simpa [LeftEndRep] using h

private theorem leftRep_base_four : LeftEndRep 4 := by
  have h := left_base_aux 16 (by simp only [add_apply, cfg_apply]; decide +kernel)
  simpa [LeftEndRep] using h

private theorem leftRep_base_five : LeftEndRep 5 := by
  have h := left_base_aux 32 (by simp only [add_apply, cfg_apply]; decide +kernel)
  simpa [LeftEndRep] using h

/-- (private) the left end's edge after `n1` steps: near the right edge of the support, the orbit
is `endP'` moved right by the steps. -/
private def EdgeRep (n1 : ℕ) : Prop :=
  ∀ x : ℤ, (n1 : ℤ) - 13 ≤ x → (Ω^[n1] (cfg endP 0)) x = cfg endP' n1 x

private theorem edgeRep_zero : EdgeRep 0 := by
  intro x hx
  rw [Function.iterate_zero, id, cfg_apply, cfg_apply]
  have h : x - 0 ∈ endP ↔ x - ((0 : ℕ) : ℤ) ∈ endP' := by
    simp only [endP, endP', Finset.mem_insert, Finset.mem_singleton, Nat.cast_zero, sub_zero]
    omega
  simp only [h]

private theorem dfun_left (i : ℤ) :
    (Ω^[32] (cfg endP' (-32) + cfg endP' 32)) i + (Ω^[32] (cfg endP' (-32))) i +
      (Ω^[32] (cfg endP' 32)) i = 0 := by
  have hc : ∀ d : ℤ, d % 4 = 0 → Rule22Sparse.SupportInCoset 4 ⇑(cfg endP' d) :=
    fun d hd => supportInCoset_cfg_endP' d hd
  have hsum : Rule22Sparse.SupportInCoset 4 ⇑(cfg endP' (-32) + cfg endP' 32) := by
    intro i j hi hj
    have key : ∀ i, (cfg endP' (-32) + cfg endP' 32) i ≠ 0 → i % 4 = 0 := by
      intro i hi
      rcases ne_zero_of_add_ne_zero hi with h | h
      · have := (mem_endP' (cfg_ne_zero h)).2.2
        omega
      · have := (mem_endP' (cfg_ne_zero h)).2.2
        omega
    have := key i hi
    have := key j hj
    omega
  have e : (32 : ℕ) = 2 ^ 5 := by norm_num
  rw [e, iterate_two_pow_coset _ hsum 5 (by norm_num),
    iterate_two_pow_coset _ (hc (-32) (by norm_num)) 5 (by norm_num),
    iterate_two_pow_coset _ (hc 32 (by norm_num)) 5 (by norm_num)]
  simp only [add_apply]
  generalize (cfg endP' (-32)) (i - 2 ^ 5) = a
  generalize (cfg endP' 32) (i - 2 ^ 5) = b
  generalize (cfg endP' (-32)) (i + 2 ^ 5) = c
  generalize (cfg endP' 32) (i + 2 ^ 5) = d
  revert a b c d
  decide

private theorem edgeRep_succ (K : ℕ) (hK : 5 ≤ K) (hL : LeftEndRep K) (n1 : ℕ)
    (hn : n1 + 32 = 2 ^ (K + 1)) : EdgeRep n1 := by
  intro x hx
  have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  have h32 : 32 ≤ 2 ^ K := le_trans (by norm_num) (le_two_pow_of_le 5 K hK)
  obtain ⟨n', hn'⟩ : ∃ n', n1 = n' + 2 ^ K := ⟨n1 - 2 ^ K, by omega⟩
  have hn'' : n' + 32 = 2 ^ K := by omega
  have hz : ((2 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ K := by push_cast; rfl
  have hc : (n1 : ℤ) = n' + (2 : ℤ) ^ K := by rw [hn']; push_cast; ring
  have hn'z : ((n' : ℕ) : ℤ) + 32 = (2 : ℤ) ^ K := by exact_mod_cast hn''
  have hit : Ω^[n1] (cfg endP 0) = Ω^[n'] (Ω^[2 ^ K] (cfg endP 0)) := by
    rw [hn', Function.iterate_add_apply]
  unfold LeftEndRep at hL
  have hsep : ∀ i j, cfg endP (-2 ^ K) i ≠ 0 → cfg endP' (2 ^ K) j ≠ 0 →
      i + 2 * (n' : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := mem_endP (cfg_ne_zero hi)
    have h2' := mem_endP' (cfg_ne_zero hj)
    omega
  rw [hit, hL, iterate_f22_add_weak _ _ n' hsep, add_apply]
  have z1 : (Ω^[n'] (cfg endP (-2 ^ K))) x = 0 :=
    iterate_finRule_eq_zero_of_le f22 hq22 _ (16 - 2 ^ K)
      (fun j hj => by have := mem_endP (cfg_ne_zero hj); omega) n' x (by omega)
  rw [z1, zero_add,
    edge_right_cfg (c := 0) (fun x hx => (mem_endP' hx).2.2) 16 (fun x hx => (mem_endP' hx).2.1)
      K hK n' hn'' (2 ^ K) x (by omega)]
  have : (2 : ℤ) ^ K + n' = n1 := by omega
  rw [this]

private theorem leftRep_succ (K : ℕ) (hK : 5 ≤ K) (n1 : ℕ) (hn : n1 + 32 = 2 ^ K)
    (hL : LeftEndRep K) (hE : EdgeRep n1) : LeftEndRep (K + 1) := by
  unfold LeftEndRep at hL ⊢
  have h2 : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by ring
  have hz : ((2 ^ K : ℕ) : ℤ) = (2 : ℤ) ^ K := by push_cast; rfl
  have hnz : (n1 : ℤ) + 32 = (2 : ℤ) ^ K := by exact_mod_cast hn
  have h32 : 32 ≤ 2 ^ K := le_trans (by norm_num) (le_two_pow_of_le 5 K hK)
  have hm : 2 ^ K = 32 + n1 := by omega
  have hz2 : (2 : ℤ) ^ (K + 1) = 2 * 2 ^ K := by ring
  have hsep : ∀ i j, cfg endP (-2 ^ K) i ≠ 0 → cfg endP' (2 ^ K) j ≠ 0 →
      i + 2 * (n1 : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := mem_endP (cfg_ne_zero hi)
    have h2' := mem_endP' (cfg_ne_zero hj)
    omega
  have hU : ∀ j, (Ω^[n1] (cfg endP (-2 ^ K))) j ≠ 0 → j ≤ -16 := by
    intro j hj
    by_contra hc
    apply hj
    exact iterate_finRule_eq_zero_of_le f22 hq22 _ (16 - 2 ^ K)
      (fun j hj => by have := mem_endP (cfg_ne_zero hj); omega) n1 j (by omega)
  have hV : ∀ j, (Ω^[n1] (cfg endP' (2 ^ K))) j ≠ 0 → 20 ≤ j := by
    intro j hj
    by_contra hc
    apply hj
    exact iterate_finRule_eq_zero_of_ge f22 hq22 _ (-12 + 2 ^ K)
      (fun j hj => by have := mem_endP' (cfg_ne_zero hj); omega) n1 j (by omega)
  have hEU : ∀ j, cfg endP' (-32) j ≠ 0 → j ≤ -16 := by
    intro j hj
    have := mem_endP' (cfg_ne_zero hj)
    omega
  have hEV : ∀ j, cfg endP' 32 j ≠ 0 → 20 ≤ j := by
    intro j hj
    have := mem_endP' (cfg_ne_zero hj)
    omega
  have hwU : ∀ j : ℤ, 20 - 2 * ((32 : ℕ) : ℤ) ≤ j →
      (Ω^[n1] (cfg endP (-2 ^ K))) j = cfg endP' (-32) j := by
    intro j hj
    rw [iterate_cfg_apply, hE _ (by omega)]
    have e : j - -2 ^ K - (n1 : ℤ) = j - -32 := by omega
    simp only [cfg_apply, e]
  have hwV : ∀ j : ℤ, j ≤ -16 + 2 * ((32 : ℕ) : ℤ) →
      (Ω^[n1] (cfg endP' (2 ^ K))) j = cfg endP' 32 j := by
    intro j hj
    rw [edge_left_cfg (c := 0) (fun x hx => (mem_endP' hx).2.2) (-12)
      (fun x hx => (mem_endP' hx).1) K hK n1 hn (2 ^ K) j (by omega)]
    have e : (2 : ℤ) ^ K - n1 = 32 := by omega
    rw [e]
  rw [h2, Function.iterate_add_apply, hL]
  ext i
  have key := meet (cfg endP (-2 ^ K)) (cfg endP' (2 ^ K)) (cfg endP' (-32)) (cfg endP' 32) n1 32
    (-16) 20 hsep hU hV hEU hEV hwU hwV i
  rw [dfun_left i, add_zero, ← hm] at key
  rw [key, iterate_cfg_apply _ endP (-2 ^ K) i, iterate_cfg_apply _ endP' (2 ^ K) i, hL,
    iterate_two_pow_cfg (c := 0) (fun x hx => (mem_endP' hx).2.2) K (by omega)]
  simp only [add_apply, cfg_apply]
  have e1 : i - -2 ^ K - -2 ^ K = i - -2 ^ (K + 1) := by ring
  have e2 : i - -2 ^ K - 2 ^ K = i := by ring
  have e3 : i - 2 ^ K - 2 ^ K = i - 2 ^ (K + 1) := by ring
  have e4 : i - 2 ^ K - -2 ^ K = i := by ring
  rw [e1, e2, e3, e4]
  generalize (if i - -2 ^ (K + 1) ∈ endP then (1 : ZMod 2) else 0) = a
  generalize (if i ∈ endP' then (1 : ZMod 2) else 0) = b
  generalize (if i - 2 ^ (K + 1) ∈ endP' then (1 : ZMod 2) else 0) = c
  revert a b c
  decide

private theorem leftRep_edge (k : ℕ) (hk : 5 ≤ k) :
    LeftEndRep k ∧ ∀ n1 : ℕ, n1 + 32 = 2 ^ k → EdgeRep n1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨leftRep_base_five, fun n1 hn => ?_⟩
    have : n1 = 0 := by norm_num at hn; omega
    subst this
    exact edgeRep_zero
  | succ K hK ih =>
    obtain ⟨hL, hE⟩ := ih
    refine ⟨?_, fun n1 hn => edgeRep_succ K hK hL n1 hn⟩
    obtain ⟨n1, hn⟩ : ∃ n1, n1 + 32 = 2 ^ K :=
      ⟨2 ^ K - 32, by have := le_two_pow_of_le 5 K hK; omega⟩
    exact leftRep_succ K hK n1 hn hL (hE n1 hn)

private theorem leftRep_all (k : ℕ) (hk : 2 ≤ k) : LeftEndRep k := by
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k
    · exact leftRep_base_two
    · exact leftRep_base_three
    · exact leftRep_base_four
  · exact (leftRep_edge k h).1

/-! ## The right end replicates, by the mirror -/

/-- (private) the right end's replication at the step `2 ^ k`. -/
private theorem rightRep_all (k : ℕ) (hk : 2 ≤ k) :
    Ω^[2 ^ k] (cfg endQ 0) = cfg endQ (2 ^ k) + cfg endQ' (-2 ^ k) := by
  have h := leftRep_all k hk
  unfold LeftEndRep at h
  ext i
  rw [iterate_cfg_endQ, neg_zero, h]
  simp only [add_apply, cfg_apply]
  have e1 : 3 - i - -2 ^ k ∈ endP ↔ i - 2 ^ k ∈ endQ := by
    have e : 3 - (i - 2 ^ k) = 3 - i - -2 ^ k := by ring
    rw [mem_endQ_iff, e]
  have e2 : 3 - i - 2 ^ k ∈ endP' ↔ i - -2 ^ k ∈ endQ' := by
    have e : 3 - (i - -2 ^ k) = 3 - i - 2 ^ k := by ring
    rw [mem_endQ'_iff, e]
  simp only [e1, e2]

/-! ## Finite words, decided in the kernel -/

/-- (private) the two windows at the edges of the ends, as one word: `endP'` moved `32` to the
left and `endQ'` moved `32` to the right, on the cells `-44` to `47`. -/
private def midWord : List (ZMod 2) :=
  wordOf (fun i => (if i + 32 ∈ endP' then 1 else 0) + (if i - 32 ∈ endQ' then 1 else 0)) (-44) 92

private theorem mid_eq : cfg endP' (-32) + cfg endQ' 32 = listAt midWord (-44) := by
  symm
  apply listAt_eq_of _ _ 92 _ (by simp [midWord, wordOf])
  · intro i hi
    rcases ne_zero_of_add_ne_zero hi with h | h
    · have := mem_endP' (cfg_ne_zero h)
      omega
    · have := mem_endQ' (cfg_ne_zero h)
      omega
  · simp only [add_apply, cfg_apply]
    decide +kernel

/-- The meeting of the two windows, decided: after `32` steps the cells `-13` to `16` are clear. -/
private theorem mid_clear (i : ℤ) (h1 : -13 ≤ i) (h2 : i ≤ 16) :
    (Ω^[32] (cfg endP' (-32) + cfg endQ' 32)) i = 0 := by
  have key : ∀ j : ℕ, j < 30 →
      listVal ((simStep f22)^[32] midWord) (((-13 : ℤ) + j) + 76) = 0 := by decide +kernel
  rw [mid_eq, iterate_listAt, listAt_apply]
  have := key (i + 13).toNat (by omega)
  have e : (-13 : ℤ) + (((i + 13).toNat : ℕ) : ℤ) = i := by omega
  rw [e] at this
  convert this using 2
  push_cast
  ring

/-- The meeting of the two windows, decided: the column at cell `0` of the windows, read at the
steps `q < 32`, is set exactly at `16`, `17`, `20`, `21`, `28` and `29`. -/
private theorem mid_column (q : ℕ) (hq : q < 32) :
    (Ω^[q] (cfg endP' (-32) + cfg endQ' 32)) 0 = 1 ↔
      q ∈ ({16, 17, 20, 21, 28, 29} : Finset ℕ) := by
  have key : ∀ q < 32, listVal ((simStep f22)^[q] midWord) ((0 : ℤ) + 44 + q) = 1 ↔
      q ∈ ({16, 17, 20, 21, 28, 29} : Finset ℕ) := by decide +kernel
  rw [mid_eq, iterate_listAt, listAt_apply]
  have := key q hq
  convert this using 3
  push_cast
  ring

/-- The base of the frame's induction, at `48` steps. -/
private theorem frame_base_seed :
    Ω^[48] (listSeed [1, 1, 1, 1]) = cfg endP (-32) + cfg endQ 32 := by
  have h0 : listSeed [1, 1, 1, 1] = listAt [1, 1, 1, 1] 0 := by
    ext i
    rw [listAt_apply, listSeed_apply, sub_zero]
  rw [h0, iterate_listAt]
  apply listAt_eq_of _ _ 100 _ (by rw [length_simStep_iterate]; simp)
  · intro i hi
    rcases ne_zero_of_add_ne_zero hi with h | h
    · have := mem_endP (cfg_ne_zero h)
      omega
    · have := mem_endQ (cfg_ne_zero h)
      omega
  · simp only [add_apply, cfg_apply]
    decide +kernel

/-- The column from the seed `1111` below `2 ^ 5 + 16`, decided. -/
private theorem column_small_seed (t : ℕ) (ht : t < 48) :
    (Ω^[t] (listSeed [1, 1, 1, 1])) 0 = 1 ↔
      t ∈ ({0, 2, 4, 5, 7, 9, 10, 14, 15, 28, 29, 32, 33, 36, 37, 44, 45} : Finset ℕ) := by
  have key : ∀ t < 48, listVal ((simStep f22)^[t] [1, 1, 1, 1]) ((0 : ℤ) + t) = 1 ↔
      t ∈ ({0, 2, 4, 5, 7, 9, 10, 14, 15, 28, 29, 32, 33, 36, 37, 44, 45} : Finset ℕ) := by
    decide +kernel
  rw [iterate_listSeed_apply]
  exact key t ht

/-! ## The frame -/

/-- (private) the seed `1111`'s state at the step `2 ^ k + 16`. -/
private def FrameRep (k : ℕ) : Prop :=
  Ω^[2 ^ k + 16] (listSeed [1, 1, 1, 1]) = cfg endP (-2 ^ k) + cfg endQ (2 ^ k)

private theorem dfun_frame_seed (i : ℤ) :
    (Ω^[32] (cfg endP' (-32) + cfg endQ' 32)) i + (Ω^[32] (cfg endP' (-32))) i +
      (Ω^[32] (cfg endQ' 32)) i = cfg endP' 0 i + cfg endQ' 0 i := by
  by_cases hmid : -13 ≤ i ∧ i ≤ 16
  · rw [mid_clear i hmid.1 hmid.2, zero_add]
    have e : (32 : ℕ) = 2 ^ 5 := by norm_num
    rw [e, iterate_cfg_apply _ endP' (-32) i, iterate_cfg_apply _ endQ' 32 i,
      iterate_two_pow_cfg (c := 0) (fun x hx => (mem_endP' hx).2.2) 5 (by norm_num),
      iterate_two_pow_cfg (c := 3) (fun x hx => (mem_endQ' hx).2.2) 5 (by norm_num)]
    simp only [cfg_apply]
    have n1 : i - -32 - -2 ^ 5 ∉ endP' := fun h => by have := mem_endP' h; omega
    have n2 : i - 32 - 2 ^ 5 ∉ endQ' := fun h => by have := mem_endQ' h; omega
    have m1 : i - -32 - 2 ^ 5 = i - 0 := by ring
    have m2 : i - 32 - -2 ^ 5 = i - 0 := by ring
    rw [m1, m2]
    simp only [n1, n2, ↓reduceIte, add_zero, zero_add]
  · have hout : i + ((32 : ℕ) : ℤ) < 19 ∨ -16 < i - ((32 : ℕ) : ℤ) := by omega
    rw [dfun_out (cfg endP' (-32)) (cfg endQ' 32) 32 (-16) 19
      (fun j hj => by have := mem_endP' (cfg_ne_zero hj); omega)
      (fun j hj => by have := mem_endQ' (cfg_ne_zero hj); omega) i hout]
    have h1 : cfg endP' 0 i = 0 := by
      have : i - 0 ∉ endP' := fun h => by have := mem_endP' h; omega
      rw [cfg_apply]
      simp only [this, ↓reduceIte]
    have h2 : cfg endQ' 0 i = 0 := by
      have : i - 0 ∉ endQ' := fun h => by have := mem_endQ' h; omega
      rw [cfg_apply]
      simp only [this, ↓reduceIte]
    rw [h1, h2, add_zero]

/-- (private) the facts about the two ends' orbits at `2 ^ k - 32` steps that the meeting needs. -/
private theorem frame_windows_seed (k : ℕ) (hk : 5 ≤ k) (n1 : ℕ) (hn : n1 + 32 = 2 ^ k)
    (hE : EdgeRep n1) :
    (∀ i j, cfg endP (-2 ^ k) i ≠ 0 → cfg endQ (2 ^ k) j ≠ 0 → i + 2 * (n1 : ℤ) ≤ j) ∧
    (∀ j, (Ω^[n1] (cfg endP (-2 ^ k))) j ≠ 0 → j ≤ -16) ∧
    (∀ j, (Ω^[n1] (cfg endQ (2 ^ k))) j ≠ 0 → 19 ≤ j) ∧
    (∀ j : ℤ, -45 ≤ j → (Ω^[n1] (cfg endP (-2 ^ k))) j = cfg endP' (-32) j) ∧
    (∀ j : ℤ, j ≤ 48 → (Ω^[n1] (cfg endQ (2 ^ k))) j = cfg endQ' 32 j) := by
  have hnz : (n1 : ℤ) + 32 = (2 : ℤ) ^ k := by exact_mod_cast hn
  have h32 : 32 ≤ 2 ^ k := le_trans (by norm_num) (le_two_pow_of_le 5 k hk)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    have h1 := mem_endP (cfg_ne_zero hi)
    have h2' := mem_endQ (cfg_ne_zero hj)
    omega
  · intro j hj
    by_contra hc
    apply hj
    exact iterate_finRule_eq_zero_of_le f22 hq22 _ (16 - 2 ^ k)
      (fun j hj => by have := mem_endP (cfg_ne_zero hj); omega) n1 j (by omega)
  · intro j hj
    by_contra hc
    apply hj
    exact iterate_finRule_eq_zero_of_ge f22 hq22 _ (-13 + 2 ^ k)
      (fun j hj => by have := mem_endQ (cfg_ne_zero hj); omega) n1 j (by omega)
  · intro j hj
    rw [iterate_cfg_apply, hE _ (by omega)]
    have e : j - -2 ^ k - (n1 : ℤ) = j - -32 := by omega
    simp only [cfg_apply, e]
  · intro j hj
    rw [iterate_cfg_endQ, iterate_cfg_apply, hE _ (by omega)]
    simp only [cfg_apply]
    have e : (3 - j - -2 ^ k - (n1 : ℤ)) ∈ endP' ↔ j - 32 ∈ endQ' := by
      have e' : 3 - (j - 32) = 3 - j - -2 ^ k - (n1 : ℤ) := by omega
      rw [mem_endQ'_iff, e']
    simp only [e]

private theorem frame_succ_seed (K : ℕ) (hK : 5 ≤ K) (n1 : ℕ) (hn : n1 + 32 = 2 ^ K)
    (hE : EdgeRep n1) (hF : FrameRep K) : FrameRep (K + 1) := by
  unfold FrameRep at hF ⊢
  have h2 : 2 ^ (K + 1) + 16 = 2 ^ K + (2 ^ K + 16) := by ring
  have hm : 2 ^ K = 32 + n1 := by omega
  obtain ⟨hsep, hU, hV, hwU, hwV⟩ := frame_windows_seed K hK n1 hn hE
  rw [h2, Function.iterate_add_apply, hF]
  ext i
  have key := meet (cfg endP (-2 ^ K)) (cfg endQ (2 ^ K)) (cfg endP' (-32)) (cfg endQ' 32) n1 32
    (-16) 19 hsep hU hV
    (fun j hj => by have := mem_endP' (cfg_ne_zero hj); omega)
    (fun j hj => by have := mem_endQ' (cfg_ne_zero hj); omega)
    (fun j hj => hwU j (by omega)) (fun j hj => hwV j (by omega)) i
  rw [dfun_frame_seed i, ← hm] at key
  rw [key, iterate_cfg_apply _ endP (-2 ^ K) i, iterate_cfg_apply _ endQ (2 ^ K) i,
    leftRep_all K (by omega), rightRep_all K (by omega)]
  simp only [add_apply, cfg_apply, sub_zero]
  have e1 : i - -2 ^ K - -2 ^ K = i - -2 ^ (K + 1) := by ring
  have e2 : i - -2 ^ K - 2 ^ K = i := by ring
  have e3 : i - 2 ^ K - 2 ^ K = i - 2 ^ (K + 1) := by ring
  have e4 : i - 2 ^ K - -2 ^ K = i := by ring
  rw [e1, e2, e3, e4]
  generalize (if i - -2 ^ (K + 1) ∈ endP then (1 : ZMod 2) else 0) = a
  generalize (if i ∈ endP' then (1 : ZMod 2) else 0) = b
  generalize (if i - 2 ^ (K + 1) ∈ endQ then (1 : ZMod 2) else 0) = c
  generalize (if i ∈ endQ' then (1 : ZMod 2) else 0) = d
  revert a b c d
  decide

private theorem frame_all_seed (k : ℕ) (hk : 5 ≤ k) : FrameRep k := by
  induction k, hk using Nat.le_induction with
  | base =>
    unfold FrameRep
    simpa using frame_base_seed
  | succ K hK ih =>
    obtain ⟨n1, hn⟩ : ∃ n1, n1 + 32 = 2 ^ K :=
      ⟨2 ^ K - 32, by have := le_two_pow_of_le 5 K hK; omega⟩
    exact frame_succ_seed K hK n1 hn ((leftRep_edge K hK).2 n1 hn) ih

/-! ## The column -/

private theorem column_before_seed (k : ℕ) (hk : 5 ≤ k) (n1 : ℕ) (hn : n1 + 32 = 2 ^ k) (r : ℕ)
    (hr : r < n1) : (Ω^[r + (2 ^ k + 16)] (listSeed [1, 1, 1, 1])) 0 = 0 := by
  have hF := frame_all_seed k hk
  unfold FrameRep at hF
  have hnz : (n1 : ℤ) + 32 = (2 : ℤ) ^ k := by exact_mod_cast hn
  have h32 : 32 ≤ 2 ^ k := le_trans (by norm_num) (le_two_pow_of_le 5 k hk)
  have hsep : ∀ i j, cfg endP (-2 ^ k) i ≠ 0 → cfg endQ (2 ^ k) j ≠ 0 → i + 2 * (r : ℤ) ≤ j := by
    intro i j hi hj
    have h1 := mem_endP (cfg_ne_zero hi)
    have h2' := mem_endQ (cfg_ne_zero hj)
    omega
  rw [Function.iterate_add_apply, hF, iterate_f22_add_weak _ _ r hsep, add_apply]
  have z1 : (Ω^[r] (cfg endP (-2 ^ k))) 0 = 0 :=
    iterate_finRule_eq_zero_of_le f22 hq22 _ (16 - 2 ^ k)
      (fun j hj => by have := mem_endP (cfg_ne_zero hj); omega) r 0 (by omega)
  have z2 : (Ω^[r] (cfg endQ (2 ^ k))) 0 = 0 :=
    iterate_finRule_eq_zero_of_ge f22 hq22 _ (-13 + 2 ^ k)
      (fun j hj => by have := mem_endQ (cfg_ne_zero hj); omega) r 0 (by omega)
  rw [z1, z2, add_zero]

private theorem column_after_seed (k : ℕ) (hk : 5 ≤ k) (n1 : ℕ) (hn : n1 + 32 = 2 ^ k)
    (hE : EdgeRep n1) (q : ℕ) (hq : q < 32) :
    (Ω^[q + n1 + (2 ^ k + 16)] (listSeed [1, 1, 1, 1])) 0 = 1 ↔
      q ∈ ({16, 17, 20, 21, 28, 29} : Finset ℕ) := by
  have hF := frame_all_seed k hk
  unfold FrameRep at hF
  obtain ⟨hsep, hU, hV, hwU, hwV⟩ := frame_windows_seed k hk n1 hn hE
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hF,
    iterate_f22_add_weak _ _ n1 (fun i j hi hj => hsep i j hi hj)]
  have e : (Ω^[q] (Ω^[n1] (cfg endP (-2 ^ k)) + Ω^[n1] (cfg endQ (2 ^ k)))) 0 =
      (Ω^[q] (cfg endP' (-32) + cfg endQ' 32)) 0 := by
    apply iterate_finRule_congr
    intro j hj1 hj2
    rw [add_apply, add_apply, hwU j (by omega), hwV j (by omega)]
  rw [e]
  exact mid_column q hq

/-- (private) the times the column is set, as the statement of the column theorem gives them. -/
private def ColSetSeed (t : ℕ) : Prop :=
  t ∈ ({0, 2, 4, 5, 7, 9, 10, 14, 15, 28, 29} : Finset ℕ) ∨
    ∃ k, 5 ≤ k ∧ (t = 2 ^ k ∨ t = 2 ^ k + 1 ∨ t = 2 ^ k + 4 ∨ t = 2 ^ k + 5 ∨
      t = 2 ^ k + 12 ∨ t = 2 ^ k + 13)

private theorem colSet_iff_seed (k : ℕ) (hk : 5 ≤ k) (t : ℕ) (h1 : 2 ^ k + 16 ≤ t)
    (h2 : t < 2 ^ (k + 1) + 16) :
    ColSetSeed t ↔ (t = 2 ^ (k + 1) ∨ t = 2 ^ (k + 1) + 1 ∨ t = 2 ^ (k + 1) + 4 ∨
      t = 2 ^ (k + 1) + 5 ∨ t = 2 ^ (k + 1) + 12 ∨ t = 2 ^ (k + 1) + 13) := by
  have h32 : 32 ≤ 2 ^ k := le_trans (by norm_num) (le_two_pow_of_le 5 k hk)
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  constructor
  · rintro (hS | ⟨k', hk', h⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      omega
    · rcases pow_trichotomy k k' with ⟨a1, a2⟩ | a1 | ⟨a1, a2⟩
      · omega
      · subst a1
        omega
      · omega
  · intro h
    refine Or.inr ⟨k + 1, by omega, ?_⟩
    omega

private theorem colSet_small_seed (t : ℕ) (ht : t < 48) :
    ColSetSeed t ↔
      t ∈ ({0, 2, 4, 5, 7, 9, 10, 14, 15, 28, 29, 32, 33, 36, 37, 44, 45} : Finset ℕ) := by
  constructor
  · rintro (hS | ⟨k, hk, h⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢
      omega
    · have h32 : 2 ^ 5 ≤ 2 ^ k := le_two_pow_of_le 5 k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hk6
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have h64 : 2 ^ 6 ≤ 2 ^ k := le_two_pow_of_le 6 k hk6
        omega
  · intro h
    have h' : t ∈ ({0, 2, 4, 5, 7, 9, 10, 14, 15, 28, 29} : Finset ℕ) ∨ t = 32 ∨ t = 33 ∨
        t = 36 ∨ t = 37 ∨ t = 44 ∨ t = 45 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    rcases h' with h' | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h'
    all_goals exact Or.inr ⟨5, le_refl _, by norm_num⟩

private theorem column_eq_one_iff_colSet_seed (t : ℕ) :
    (Ω^[t] (listSeed [1, 1, 1, 1])) 0 = 1 ↔ ColSetSeed t := by
  by_cases ht : t < 48
  · rw [column_small_seed t ht, colSet_small_seed t ht]
  · have h16 : 32 ≤ t - 16 := by omega
    have hk1 : 2 ^ Nat.log 2 (t - 16) ≤ t - 16 := Nat.pow_log_le_self 2 (by omega)
    have hk2 : t - 16 < 2 ^ (Nat.log 2 (t - 16) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    generalize Nat.log 2 (t - 16) = k at hk1 hk2
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hk5 : 5 ≤ k := by
      by_contra hc
      have : 2 ^ (k + 1) ≤ 2 ^ 5 := le_two_pow_of_le _ _ (by omega)
      omega
    have h32 : 32 ≤ 2 ^ k := le_trans (by norm_num) (le_two_pow_of_le 5 k hk5)
    obtain ⟨n1, hn⟩ : ∃ n1, n1 + 32 = 2 ^ k := ⟨2 ^ k - 32, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, t = r + (2 ^ k + 16) := ⟨t - (2 ^ k + 16), by omega⟩
    rw [colSet_iff_seed k hk5 t (by omega) (by omega)]
    by_cases hrn : r < n1
    · have hz := column_before_seed k hk5 n1 hn r hrn
      rw [← hr] at hz
      rw [hz]
      constructor
      · intro h
        exact absurd h (by decide)
      · intro h
        omega
    · obtain ⟨q, hq⟩ : ∃ q, r = q + n1 := ⟨r - n1, by omega⟩
      have hq32 : q < 32 := by omega
      have := column_after_seed k hk5 n1 hn ((leftRep_edge k hk5).2 n1 hn) q hq32
      have e : q + n1 + (2 ^ k + 16) = t := by omega
      rw [e] at this
      rw [this]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro h <;> omega

/-! ## The public statements -/

/-- **The left end of the seed `1111` replicates**: the block `11101` at `-16` with the cell `16`,
namely the cells `-16`, `-15`, `-14`, `-12` and `16`, is after `2 ^ k` steps of rule `22`, `k ≥ 2`,
itself moved `2 ^ k` to the left together with the cells `-12` and `16` moved `2 ^ k` to the right
([RuleSpace] §4). The two copies run apart until the last `32` steps before `2 ^ k`, where the two
cells at the right edge of the left copy and the two at the left edge of the right copy lie on the
coset `0` of `4ℤ` and rule `22` is rule `90`. -/
theorem iterate_f22_seed1111_left_end_two_pow (k : ℕ) (hk : 2 ≤ k) :
    (finRule f22 hq22)^[2 ^ k]
        (∑ c ∈ ({-16, -15, -14, -12, 16} : Finset ℤ), Finsupp.single c 1) =
      ∑ c ∈ ({-16, -15, -14, -12, 16} : Finset ℤ), Finsupp.single (c - 2 ^ k) 1 +
        ∑ c ∈ ({-12, 16} : Finset ℤ), Finsupp.single (c + 2 ^ k) 1 := by
  have h := leftRep_all k hk
  unfold LeftEndRep at h
  change (finRule f22 hq22)^[2 ^ k] (∑ c ∈ endP, Finsupp.single c 1) =
    ∑ c ∈ endP, Finsupp.single (c - 2 ^ k) 1 + ∑ c ∈ endP', Finsupp.single (c + 2 ^ k) 1
  rw [cfg_zero_sum, cfg_sub_sum, cfg_add_sum]
  exact h

/-- **The right end of the seed `1111` replicates**: the cells `-13`, `15`, `17`, `18` and `19`,
the left end reflected about `3 / 2`, are after `2 ^ k` steps of rule `22`, `k ≥ 2`, themselves
moved `2 ^ k` to the right together with the cells `-13` and `15` moved `2 ^ k` to the left
([RuleSpace] §4). Rule `22` is its own mirror image on states (`finRule_f22_reflect`), so this is
the replication of the left end read in the mirror. -/
theorem iterate_f22_seed1111_right_end_two_pow (k : ℕ) (hk : 2 ≤ k) :
    (finRule f22 hq22)^[2 ^ k]
        (∑ c ∈ ({-13, 15, 17, 18, 19} : Finset ℤ), Finsupp.single c 1) =
      ∑ c ∈ ({-13, 15, 17, 18, 19} : Finset ℤ), Finsupp.single (c + 2 ^ k) 1 +
        ∑ c ∈ ({-13, 15} : Finset ℤ), Finsupp.single (c - 2 ^ k) 1 := by
  have h := rightRep_all k hk
  change (finRule f22 hq22)^[2 ^ k] (∑ c ∈ endQ, Finsupp.single c 1) =
    ∑ c ∈ endQ, Finsupp.single (c + 2 ^ k) 1 + ∑ c ∈ endQ', Finsupp.single (c - 2 ^ k) 1
  rw [cfg_zero_sum, cfg_sub_sum, cfg_add_sum]
  exact h

/-- **The frame of the seed `1111`**: at every step `2 ^ k + 16`, `k ≥ 5`, rule `22` has carried
the seed `1111` to the left end moved `2 ^ k` to the left and the right end moved `2 ^ k` to the
right, the two ends of the replication theorems above ([RuleSpace] §4). The ends run apart until
`32` steps before the next power, where a finite window at each edge, run together, leaves the
cells between them clear. -/
theorem iterate_f22_seed1111_two_pow_add_sixteen (k : ℕ) (hk : 5 ≤ k) :
    (finRule f22 hq22)^[2 ^ k + 16] (listSeed [1, 1, 1, 1]) =
      ∑ c ∈ ({-16, -15, -14, -12, 16} : Finset ℤ), Finsupp.single (c - 2 ^ k) 1 +
        ∑ c ∈ ({-13, 15, 17, 18, 19} : Finset ℤ), Finsupp.single (c + 2 ^ k) 1 := by
  have h := frame_all_seed k hk
  unfold FrameRep at h
  change (finRule f22 hq22)^[2 ^ k + 16] (listSeed [1, 1, 1, 1]) =
    ∑ c ∈ endP, Finsupp.single (c - 2 ^ k) 1 + ∑ c ∈ endQ, Finsupp.single (c + 2 ^ k) 1
  rw [cfg_sub_sum, cfg_add_sum]
  exact h

/-- **The column of the seed `1111` at cell `0`**: set at the eleven steps `0`, `2`, `4`, `5`, `7`,
`9`, `10`, `14`, `15`, `28` and `29`, and at `2 ^ k`, `2 ^ k + 1`, `2 ^ k + 4`, `2 ^ k + 5`,
`2 ^ k + 12` and `2 ^ k + 13` for `k ≥ 5`, and nowhere else ([RuleSpace] §4). Below `2 ^ 5 + 16`
the column is read off the computation; between `2 ^ k + 16` and `2 ^ (k + 1) + 16` cell `0` is
clear while the two ends of the frame are far apart, and in the last `32` steps before
`2 ^ (k + 1) + 16` it is read through the finite window the two edges span, which gives the six
times about `2 ^ (k + 1)`. -/
theorem observedColumn_f22_seed1111_eq_one_iff (t : ℕ) :
    observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 1]) 0 t = 1 ↔
      t ∈ ({0, 2, 4, 5, 7, 9, 10, 14, 15, 28, 29} : Finset ℕ) ∨
        ∃ k, 5 ≤ k ∧ (t = 2 ^ k ∨ t = 2 ^ k + 1 ∨ t = 2 ^ k + 4 ∨ t = 2 ^ k + 5 ∨
          t = 2 ^ k + 12 ∨ t = 2 ^ k + 13) :=
  column_eq_one_iff_colSet_seed t

/-- **The column of the seed `1111` at cell `0` is not eventually periodic** ([RuleSpace] §4):
it is set at times that grow without bound, `2 ^ k`, and clear on runs of every length, from
`2 ^ k + 16` on. -/
theorem not_eventuallyPeriodic_observedColumn_f22_seed1111 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 1]) 0) := by
  apply not_eventuallyPeriodic_of_late_one_of_late_zero_runs
  · intro T
    have hlt := Nat.lt_two_pow_self (n := T + 5)
    refine ⟨2 ^ (T + 5), by omega, ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 1]) 0
      (2 ^ (T + 5))) with h | h
    · exfalso
      have := (column_eq_one_iff_colSet_seed (2 ^ (T + 5))).mpr
        (Or.inr ⟨T + 5, le_add_self, Or.inl rfl⟩)
      change (finRule f22 hq22)^[2 ^ (T + 5)] (listSeed [1, 1, 1, 1]) 0 = 0 at h
      rw [h] at this
      exact absurd this (by decide)
    · exact h
  · intro n T
    have hlt := Nat.lt_two_pow_self (n := n + T)
    have hp : 2 ^ (n + T + 5) = 32 * 2 ^ (n + T) := by ring
    have hp1 : 2 ^ (n + T + 5 + 1) = 2 * 2 ^ (n + T + 5) := by ring
    refine ⟨2 ^ (n + T + 5) + 16, by omega, fun r hr => ?_⟩
    rcases zmod2_cases (observedColumn (finRule f22 hq22) (listSeed [1, 1, 1, 1]) 0
      (2 ^ (n + T + 5) + 16 + r)) with h | h
    · exact h
    · exfalso
      have h' := (column_eq_one_iff_colSet_seed (2 ^ (n + T + 5) + 16 + r)).mp h
      rw [colSet_iff_seed (n + T + 5) (by omega) _ (by omega) (by omega)] at h'
      omega

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_seed1111_left_end_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_seed1111_left_end_two_pow

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_seed1111_right_end_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_seed1111_right_end_two_pow

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_seed1111_two_pow_add_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_seed1111_two_pow_add_sixteen

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f22_seed1111_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f22_seed1111_eq_one_iff

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f22_seed1111' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f22_seed1111

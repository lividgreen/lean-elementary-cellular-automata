module

public import ECA.BlockFactor
public import ECA.RadiusRuleCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Finite.Sigma

/-!
# A typical rule has a proper block factor ([RuleSpace] §3)

Write `q` for the number of states.  A quiescent rule of radius `r` that is injective on finite
configurations takes every state at exactly `q ^ (2 r)` windows: this is the classical balance of
a surjective rule, read with the Garden of Eden theorem, and it is proved here by counting images.
So the injective rules are at most the fraction `4 / q ^ r` of the quiescent ones, and with the
count of the growing rules the fraction of the quiescent rules of radius `r` with a proper block
factor is at least `1 - 4 / (r + 1) - 4 / q ^ r`, which tends to one.

## Main results

* `RadiusRule.not_injective_finMap_of_lt_card`: a rule taking a state at more than `q ^ (2 r)`
  windows is not injective; `RadiusRule.not_injective_finMap_of_lt_card_nonvacuous`, rule `222`.
* `RadiusRule.fraction_injective_le`: the injective rules are at most the fraction `4 / q ^ r`.
* `RadiusRule.properFactorFraction`, `RadiusRule.one_sub_le_properFactorFraction`,
  `RadiusRule.tendsto_properFactorFraction`.
-/

@[expose] public section

namespace ECA

universe u

variable {α : Type u} {r : ℕ}

/-! ## A rule that is not balanced is not injective -/

/-- Bernoulli's inequality in the natural numbers, cleared of denominators. -/
private theorem pow_mul_add_le (m : ℕ) : ∀ K, m ^ K * (m + K) ≤ (m + 1) ^ K * m
  | 0 => by simp
  | K + 1 => by
    have ih := pow_mul_add_le m K
    calc m ^ (K + 1) * (m + (K + 1)) = m ^ K * (m * (m + K + 1)) := by ring
      _ ≤ m ^ K * ((m + 1) * (m + K)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (m ^ K * (m + K)) * (m + 1) := by ring
      _ ≤ ((m + 1) ^ K * m) * (m + 1) := Nat.mul_le_mul_right _ ih
      _ = (m + 1) ^ (K + 1) * m := by ring

private theorem pow_succ_lt_succ_pow {m : ℕ} (hm : 0 < m) :
    m ^ (m * m + 1) < (m + 1) ^ (m * m) := by
  have h := pow_mul_add_le m (m * m)
  have h1 : m ^ (m * m) * (1 + m) ≤ (m + 1) ^ (m * m) := by
    refine Nat.le_of_mul_le_mul_right ?_ hm
    calc m ^ (m * m) * (1 + m) * m = m ^ (m * m) * (m + m * m) := by ring
      _ ≤ (m + 1) ^ (m * m) * m := h
  have h2 : 0 < m ^ (m * m) := pow_pos hm _
  rw [pow_succ]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) h2) h1

/-- **A rule taking a state at more than `q ^ (2 r)` windows is not injective** on finite
configurations. -/
theorem RadiusRule.not_injective_finMap_of_lt_card [Zero α] [Finite α] (f : RadiusRule r α)
    (hf : f.Quiescent) (a : α)
    (h : Nat.card α ^ (2 * r) < Nat.card {w : Fin (2 * r + 1) → α // f w = a}) :
    ¬ Function.Injective (f.finMap hf) := by
  classical
  intro hinj
  have : Nonempty α := ⟨0⟩
  have hq : 0 < Nat.card α := Nat.card_pos
  set q := Nat.card α with hqdef
  set m := q ^ (2 * r) with hm
  have hm0 : 0 < m := pow_pos hq _
  -- `K` disjoint adjacent windows
  set K := m * m with hK
  set T := K * (2 * r + 1) + 2 * r with hT
  have hcell : ∀ (k : Fin K) (j : Fin (2 * r + 1)),
      (k : ℕ) * (2 * r + 1) + j < K * (2 * r + 1) := by
    intro k j
    calc (k : ℕ) * (2 * r + 1) + j < (k : ℕ) * (2 * r + 1) + (2 * r + 1) := by
          have := j.isLt
          omega
      _ = ((k : ℕ) + 1) * (2 * r + 1) := by ring
      _ ≤ K * (2 * r + 1) := Nat.mul_le_mul_right _ k.isLt
  let e : Fin K × Fin (2 * r + 1) ≃ Fin (K * (2 * r + 1)) := finProdFinEquiv
  have he : ∀ k j, ((e (k, j) : Fin _) : ℕ) = k * (2 * r + 1) + j := by
    intro k j
    simp only [e, finProdFinEquiv_apply_val]
    ring
  let conf : (Fin K → {w : Fin (2 * r + 1) → α // f w = a}) → ℤ →₀ α := fun w =>
    Finsupp.onFinset (Finset.Ico 0 ((K * (2 * r + 1) : ℕ) : ℤ))
      (fun z => if h : 0 ≤ z ∧ z < ((K * (2 * r + 1) : ℕ) : ℤ) then
        (w (e.symm ⟨z.toNat, by omega⟩).1).val (e.symm ⟨z.toNat, by omega⟩).2 else 0)
      (fun z hz => by
        split_ifs at hz with h
        · exact Finset.mem_Ico.mpr h
        · exact absurd rfl hz)
  have hconf : ∀ w k (j : Fin (2 * r + 1)),
      conf w (((k : Fin K) : ℕ) * (2 * r + 1) + j : ℕ) = (w k).val j := by
    intro w k j
    have h0 := hcell k j
    have h1 : (0 : ℤ) ≤ (((k : ℕ) * (2 * r + 1) + j : ℕ) : ℤ) ∧
        (((k : ℕ) * (2 * r + 1) + j : ℕ) : ℤ) < ((K * (2 * r + 1) : ℕ) : ℤ) :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast h0⟩
    have h2 : e.symm ⟨((((k : ℕ) * (2 * r + 1) + j : ℕ) : ℤ)).toNat, by omega⟩ = (k, j) := by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (by rw [he]; exact Int.toNat_natCast _)
    simp only [conf, Finsupp.onFinset_apply, dite_eq_left h1, h2]
  have hout : ∀ w z, ¬ (0 ≤ z ∧ z < ((K * (2 * r + 1) : ℕ) : ℤ)) → conf w z = 0 := by
    intro w z hz
    exact dite_eq_right hz
  -- the image has the value `a` at the centres of the windows
  have hcentre : ∀ w (k : Fin K),
      f.finMap hf (conf w) (((k : ℕ) * (2 * r + 1) + r : ℕ) : ℤ) = a := by
    intro w k
    rw [RadiusRule.finMap_apply]
    have : (fun j : Fin (2 * r + 1) =>
        conf w ((((k : ℕ) * (2 * r + 1) + r : ℕ) : ℤ) - r + j)) = (w k).val := by
      funext j
      rw [← hconf w k j]
      congr 1
      push_cast
      ring
    rw [this]
    exact (w k).property
  have hfar : ∀ w (i : ℤ), ¬ (-(r : ℤ) ≤ i ∧ i < ((K * (2 * r + 1) : ℕ) : ℤ) + r) →
      f.finMap hf (conf w) i = 0 := by
    intro w i hi
    rw [RadiusRule.finMap_apply]
    have : (fun j : Fin (2 * r + 1) => conf w (i - r + j)) = fun _ => 0 := by
      funext j
      have := j.isLt
      exact hout w _ (by omega)
    rw [this]
    exact hf
  -- the other cells determine the image
  let centre : Fin K → Fin T := fun k =>
    ⟨k * (2 * r + 1) + 2 * r, by
      have := hcell k 0
      simp only [Fin.val_zero, add_zero] at this
      omega⟩
  have hcentre_inj : Function.Injective centre := by
    intro k l hkl
    have h := congrArg Fin.val hkl
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (show 0 < 2 * r + 1 by omega)
      (Nat.add_right_cancel h))
  let Free := {c : Fin T // c ∉ Set.range centre}
  have hFree : Nat.card Free + K ≤ T := by
    let g : Free ⊕ Fin K → Fin T := Sum.elim Subtype.val centre
    have hg : Function.Injective g :=
      Function.Injective.sumElim Subtype.val_injective hcentre_inj
        fun c k h => c.property ⟨k, h.symm⟩
    have := Nat.card_le_card_of_injective g hg
    rwa [Nat.card_sum, Nat.card_fin, Nat.card_fin] at this
  let Φ : (Fin K → {w : Fin (2 * r + 1) → α // f w = a}) → (Free → α) := fun w c =>
    f.finMap hf (conf w) (((c.val : Fin T) : ℤ) - r)
  have hΦ : Function.Injective Φ := by
    intro w w' hww
    have himg : f.finMap hf (conf w) = f.finMap hf (conf w') := by
      ext i
      by_cases hi : -(r : ℤ) ≤ i ∧ i < ((K * (2 * r + 1) : ℕ) : ℤ) + r
      · have hc : (i + r).toNat < T := by omega
        by_cases hr : (⟨(i + r).toNat, hc⟩ : Fin T) ∈ Set.range centre
        · obtain ⟨k, hk⟩ := hr
          have hk' := congrArg Fin.val hk
          simp only [centre] at hk'
          have hik : i = (((k : ℕ) * (2 * r + 1) + r : ℕ) : ℤ) := by
            push_cast
            have h : ((k * (2 * r + 1) + 2 * r : ℕ) : ℤ) = i + r := by omega
            push_cast at h
            linear_combination -h
          rw [hik, hcentre, hcentre]
        · have h := congrFun hww ⟨⟨(i + r).toNat, hc⟩, hr⟩
          have e1 : (((i + r).toNat : ℕ) : ℤ) - r = i := by omega
          simpa only [Φ, e1] using h
      · rw [hfar w i hi, hfar w' i hi]
    have hcc := hinj himg
    funext k
    refine Subtype.ext (funext fun j => ?_)
    rw [← hconf w k j, ← hconf w' k j, hcc]
  -- the count
  have hcount := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← hqdef] at hcount
  have h1 : (m + 1) ^ K ≤ Nat.card {w : Fin (2 * r + 1) → α // f w = a} ^ K :=
    Nat.pow_le_pow_left h _
  have h2 : q ^ Nat.card Free ≤ m ^ (K + 1) := by
    rw [hm, ← pow_mul]
    refine Nat.pow_le_pow_right hq ?_
    have e1 : T = 2 * r * K + K + 2 * r := by rw [hT]; ring
    have e2 : 2 * r * (K + 1) = 2 * r * K + 2 * r := by ring
    omega
  exact absurd ((h1.trans hcount).trans h2) (not_le.mpr (pow_succ_lt_succ_pow hm0))

/-- **The hypotheses hold together at rule `222`**: it is quiescent and takes `1` at more than
`2 ^ 2` of the eight windows, so it is not injective on finite configurations. -/
theorem RadiusRule.not_injective_finMap_of_lt_card_nonvacuous :
    ∃ hf : (RadiusRule.ofLocalRule f222).Quiescent,
      Nat.card (ZMod 2) ^ (2 * 1)
          < Nat.card {w : Fin (2 * 1 + 1) → ZMod 2 // RadiusRule.ofLocalRule f222 w = 1} ∧
        ¬ Function.Injective ((RadiusRule.ofLocalRule f222).finMap hf) := by
  have hf : (RadiusRule.ofLocalRule f222).Quiescent := hq222
  have h : Nat.card (ZMod 2) ^ (2 * 1)
      < Nat.card {w : Fin (2 * 1 + 1) → ZMod 2 // RadiusRule.ofLocalRule f222 w = 1} := by
    have : ∀ w : Fin (2 * 1 + 1) → ZMod 2,
        RadiusRule.ofLocalRule f222 w = 1 ↔ f222 (w 0) (w 1) (w 2) = 1 := fun _ => Iff.rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    decide
  exact ⟨hf, h, (RadiusRule.ofLocalRule f222).not_injective_finMap_of_lt_card hf 1 h⟩

/-- An injective rule sends exactly `q ^ (2 r)` windows to `0`. -/
private theorem card_fiber_of_injective [Zero α] [Finite α] {f : RadiusRule r α}
    {hf : f.Quiescent} (hinj : Function.Injective (f.finMap hf)) :
    Nat.card {w : Fin (2 * r + 1) → α // f w = 0} = Nat.card α ^ (2 * r) := by
  classical
  cases nonempty_fintype α
  have hle : ∀ a ∈ (Finset.univ : Finset α),
      Nat.card {w : Fin (2 * r + 1) → α // f w = a} ≤ Nat.card α ^ (2 * r) :=
    fun a _ => not_lt.mp fun h => f.not_injective_finMap_of_lt_card hf a h hinj
  have hsum : ∑ a : α, Nat.card {w : Fin (2 * r + 1) → α // f w = a}
      = ∑ _a : α, Nat.card α ^ (2 * r) := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_fun, Nat.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, pow_succ']
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum 0 (Finset.mem_univ _)

/-! ## The injective rules are few -/

/-- The quiescent rules sending exactly `j` nonzero windows to `0` number at most
`n.choose j * (q - 1) ^ (n - j)`, where `n` counts the nonzero windows. -/
private theorem card_zero_windows_le [Zero α] [Finite α] (j : ℕ) :
    Nat.card {f : RadiusRule r α //
        f.Quiescent ∧ Nat.card {w : Fin (2 * r + 1) → α // w ≠ (fun _ => 0) ∧ f w = 0} = j}
      ≤ (Nat.card α ^ (2 * r + 1) - 1).choose j
        * (Nat.card α - 1) ^ (Nat.card α ^ (2 * r + 1) - 1 - j) := by
  classical
  cases nonempty_fintype α
  set W := {w : Fin (2 * r + 1) → α // w ≠ fun _ => 0} with hW
  have hWc : Fintype.card W = Nat.card α ^ (2 * r + 1) - 1 := by
    have h : Fintype.card {w : Fin (2 * r + 1) → α // w ≠ fun _ => 0}
        = Nat.card α ^ (2 * r + 1) - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
        Fintype.card_fin, Nat.card_eq_fintype_card]
    convert h
  have hNZ : Fintype.card {a : α // a ≠ 0} = Nat.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.card_eq_fintype_card]
  let zeros : RadiusRule r α → Finset W := fun f => Finset.univ.filter fun w => f w.val = 0
  have hzeros : ∀ f : RadiusRule r α,
      Nat.card {w : Fin (2 * r + 1) → α // w ≠ (fun _ => 0) ∧ f w = 0} = (zeros f).card := by
    intro f
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun w : Fin (2 * r + 1) → α => w ≠ fun _ => 0) (fun w => f w = 0)),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  let code : (Σ Z : {Z : Finset W // Z ∈ Finset.univ.powersetCard j},
      ({w : W // w ∉ Z.val} → {a : α // a ≠ 0})) → RadiusRule r α := fun p w =>
    if h : w ≠ fun _ => 0 then
      if h' : (⟨w, h⟩ : W) ∈ p.1.val then 0 else (p.2 ⟨⟨w, h⟩, h'⟩).val
    else 0
  have hsub : {f : RadiusRule r α | f.Quiescent ∧
      Nat.card {w : Fin (2 * r + 1) → α // w ≠ (fun _ => 0) ∧ f w = 0} = j}
        ⊆ Set.range code := by
    rintro f ⟨hf, hj⟩
    have hZ : zeros f ∈ Finset.univ.powersetCard j :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hzeros f).symm.trans hj⟩
    refine ⟨⟨⟨zeros f, hZ⟩, fun w => ⟨f w.val.val, fun h => w.property
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩⟩, funext fun w => ?_⟩
    simp only [code]
    split_ifs with h h'
    · exact (Finset.mem_filter.mp h').2.symm
    · rfl
    · rw [not_not.mp h]
      exact hf.symm
  have h1 := (Nat.card_mono (Set.finite_range code) hsub).trans (Finite.card_range_le code)
  refine le_trans h1 (le_of_eq ?_)
  have hfib : ∀ Z : {Z : Finset W // Z ∈ Finset.univ.powersetCard j},
      Nat.card ({w : W // w ∉ Z.val} → {a : α // a ≠ 0})
        = (Nat.card α - 1) ^ (Nat.card α ^ (2 * r + 1) - 1 - j) := by
    intro Z
    have hZ := (Finset.mem_powersetCard.mp Z.property).2
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hNZ,
      Fintype.card_subtype_compl, Fintype.card_coe, hZ, hWc]
  rw [Nat.card_sigma, Finset.sum_congr rfl fun Z _ => hfib Z, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, hWc]

/-- The central term of the binomial expansion of `(1 + p) ^ n` with `n = (p + 1) m - 1`, at
`j = m - 1`, is at most `4 / J'` of the whole, where `J' ^ 2 = m`. -/
private theorem four_mul_choose_le {p s m : ℕ} (hp : 1 ≤ p) (hs : 2 ≤ s) (hm : m = s ^ 2) :
    (s : ℚ) * (((p + 1) * m - 1).choose (m - 1) * (p : ℚ) ^ ((p + 1) * m - 1 - (m - 1)))
      ≤ 4 * ((p : ℚ) + 1) ^ ((p + 1) * m - 1) := by
  set n := (p + 1) * m - 1 with hn
  set A : ℕ → ℚ := fun j => (n.choose j : ℚ) * (p : ℚ) ^ (n - j) with hA
  have hA0 : ∀ j, 0 ≤ A j := fun j => by positivity
  have hm4 : 4 ≤ m := by
    rw [hm]
    nlinarith
  have hsm : 2 * s ≤ m := by
    rw [hm]
    nlinarith
  have hpm : m ≤ p * m := Nat.le_mul_of_pos_left m hp
  have hnm : n + 1 = p * m + m := by
    have : (p + 1) * m = p * m + m := by ring
    omega
  set J := s / 2 with hJ
  have hJ1 : 1 ≤ J := by omega
  have hJs : s ≤ 3 * J := by omega
  have hJ2 : 2 * J ≤ s := by omega
  have hmq : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  -- the ratio of neighbouring terms
  have hratio : ∀ j, j < n → A (j + 1) * (((j : ℚ) + 1) * p) = A j * ((n : ℚ) - j) := by
    intro j hj
    have h1 := Nat.choose_succ_right_eq n j
    have h2 : (n.choose (j + 1) : ℚ) * ((j : ℚ) + 1) = (n.choose j : ℚ) * ((n : ℚ) - j) := by
      have := congrArg (Nat.cast : ℕ → ℚ) h1
      push_cast [Nat.cast_sub hj.le] at this
      exact this
    have h3 : (p : ℚ) ^ (n - j) = (p : ℚ) ^ (n - (j + 1)) * p := by
      rw [← pow_succ]
      congr 1
      omega
    simp only [hA]
    rw [h3]
    linear_combination (p : ℚ) ^ (n - (j + 1)) * p * h2
  have hlow : ∀ i, i ≤ J → (1 - (i : ℚ) ^ 2 / m) * A (m - 1) ≤ A (m - 1 + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hiJ : i ≤ J := by omega
      have h := ih hiJ
      have hj : m - 1 + i < n := by omega
      have hr := hratio _ hj
      have e1 : ((m - 1 + i : ℕ) : ℚ) + 1 = m + i := by
        push_cast [Nat.cast_sub (show 1 ≤ m by omega)]
        ring
      have e2 : (n : ℚ) - ((m - 1 + i : ℕ) : ℚ) = p * m - i := by
        have h1 : ((n + 1 : ℕ) : ℚ) = ((p * m + m : ℕ) : ℚ) := by rw [hnm]
        push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at h1 ⊢
        linear_combination h1
      rw [e1, e2] at hr
      have hpq : (1 : ℚ) ≤ p := by exact_mod_cast hp
      have hi2 : 2 * (i : ℚ) ≤ m := by exact_mod_cast (show 2 * i ≤ m by omega)
      have hi0 : (0 : ℚ) ≤ i := by positivity
      -- one step loses at most the factor `1 - 2 i / m`
      have hstep : A (m - 1 + i) * (1 - 2 * i / m) ≤ A (m - 1 + i + 1) := by
        refine le_of_mul_le_mul_right ?_ (show (0 : ℚ) < (m + i) * p by positivity)
        rw [hr, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hA0 _)
        have h1 : (1 - 2 * (i : ℚ) / m) * ((m + i) * p) = p * (m - i - 2 * i ^ 2 / m) := by
          field_simp
          ring
        have h2 : 0 ≤ 2 * (i : ℚ) ^ 2 / m := by positivity
        rw [h1]
        nlinarith
      have h2im : 0 ≤ 1 - 2 * (i : ℚ) / m := by
        rw [sub_nonneg, div_le_one hmq]
        exact hi2
      have h3 := mul_le_mul_of_nonneg_right h h2im
      rw [show m - 1 + (i + 1) = m - 1 + i + 1 by ring]
      refine le_trans ?_ (h3.trans hstep)
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hA0 _)
      have h4 : (1 - (i : ℚ) ^ 2 / m) * (1 - 2 * i / m)
          = 1 - ((i : ℚ) ^ 2 + 2 * i) / m + 2 * i ^ 3 / m ^ 2 := by
        field_simp
        ring
      have h5 : ((i + 1 : ℕ) : ℚ) ^ 2 / m = ((i : ℚ) ^ 2 + 2 * i) / m + 1 / m := by
        push_cast
        ring
      have h6 : 0 ≤ 2 * (i : ℚ) ^ 3 / m ^ 2 := by positivity
      have h7 : (0 : ℚ) ≤ 1 / m := by positivity
      rw [h4, h5]
      linarith
  -- the sum of the terms
  have htotal : ∑ j ∈ Finset.range (n + 1), A j = ((p : ℚ) + 1) ^ n := by
    rw [add_comm (p : ℚ) 1, add_pow]
    exact Finset.sum_congr rfl fun j _ => by simp only [hA, one_pow, one_mul]; ring
  have hsum : ∑ i ∈ Finset.range J, A (m - 1 + i) ≤ ((p : ℚ) + 1) ^ n := by
    have hshift : ∑ i ∈ Finset.range J, A (m - 1 + i)
        = ∑ j ∈ Finset.Ico (m - 1) (m - 1 + J), A j := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [← htotal, hshift]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hA0 j
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range]
    omega
  have hJm : (J : ℚ) ^ 2 / m ≤ 1 / 4 := by
    rw [div_le_iff₀ hmq]
    have : 4 * J ^ 2 ≤ m := by
      rw [hm]
      nlinarith
    have : (4 : ℚ) * J ^ 2 ≤ m := by exact_mod_cast this
    linarith
  have hterm : ∀ i ∈ Finset.range J, 3 / 4 * A (m - 1) ≤ A (m - 1 + i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (hA0 _)) (hlow i hi.le)
    have h1 : (i : ℚ) ^ 2 / m ≤ (J : ℚ) ^ 2 / m := by
      refine div_le_div_of_nonneg_right ?_ hmq.le
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi.le) 2
    linarith
  have hfinal := (Finset.sum_le_sum hterm).trans hsum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfinal
  have hsJ : (s : ℚ) ≤ 3 * J := by exact_mod_cast hJs
  have h8 := mul_le_mul_of_nonneg_right hsJ (hA0 (m - 1))
  change (s : ℚ) * A (m - 1) ≤ 4 * ((p : ℚ) + 1) ^ n
  linear_combination h8 + 4 * hfinal

/-- **The injective rules are few**: among the quiescent rules of radius `r` over `q` states, those
injective on finite configurations are at most the fraction `4 / q ^ r`. -/
theorem RadiusRule.fraction_injective_le [Zero α] [Finite α] [Nontrivial α] :
    (Nat.card {f : RadiusRule r α // ∃ hf : f.Quiescent, Function.Injective (f.finMap hf)} : ℚ)
        / Nat.card {f : RadiusRule r α // f.Quiescent}
      ≤ 4 / (Nat.card α : ℚ) ^ r := by
  classical
  cases nonempty_fintype α
  have hq : 1 < Nat.card α := Finite.one_lt_card
  set q := Nat.card α with hqdef
  have hq0 : 0 < q := by omega
  have hc : Nat.card {f : RadiusRule r α // f.Quiescent} = q ^ (q ^ (2 * r + 1) - 1) := by
    rw [RadiusRule.card_quiescent, hqdef, Nat.card_eq_fintype_card]
  have hle : Nat.card {f : RadiusRule r α //
        ∃ hf : f.Quiescent, Function.Injective (f.finMap hf)}
      ≤ Nat.card {f : RadiusRule r α // f.Quiescent} := by
    have hsub : ∀ f : RadiusRule r α,
        (∃ hf : f.Quiescent, Function.Injective (f.finMap hf)) → f.Quiescent := fun _ h => h.1
    exact Nat.card_le_card_of_injective (Subtype.map id hsub)
      (Subtype.map_injective hsub Function.injective_id)
  have hpos : (0 : ℚ) < Nat.card {f : RadiusRule r α // f.Quiescent} := by
    rw [hc]
    exact_mod_cast pow_pos hq0 _
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have h1 : (Nat.card {f : RadiusRule r α //
          ∃ hf : f.Quiescent, Function.Injective (f.finMap hf)} : ℚ)
        / Nat.card {f : RadiusRule r α // f.Quiescent} ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hle) hpos.le
    refine h1.trans ?_
    rw [hr]
    norm_num
  set s := q ^ r with hsdef
  set m := q ^ (2 * r) with hmdef
  have hms : m = s ^ 2 := by rw [hmdef, hsdef, ← pow_mul, mul_comm]
  have hs2 : 2 ≤ s := hq.trans_le (Nat.le_self_pow hr.ne' q)
  have hn : q ^ (2 * r + 1) - 1 = ((q - 1) + 1) * m - 1 := by
    rw [Nat.sub_add_cancel hq0, pow_succ', ← hmdef]
  -- an injective rule sends `m - 1` nonzero windows to `0`
  have hinj : Nat.card {f : RadiusRule r α //
        ∃ hf : f.Quiescent, Function.Injective (f.finMap hf)}
      ≤ (q ^ (2 * r + 1) - 1).choose (m - 1)
        * (q - 1) ^ (q ^ (2 * r + 1) - 1 - (m - 1)) := by
    refine le_trans ?_ (card_zero_windows_le (α := α) (r := r) (m - 1))
    have hsub : ∀ f : RadiusRule r α,
        (∃ hf : f.Quiescent, Function.Injective (f.finMap hf)) →
          f.Quiescent ∧ Nat.card
            {w : Fin (2 * r + 1) → α // w ≠ (fun _ => 0) ∧ f w = 0} = m - 1 := by
      rintro f ⟨hf, hfi⟩
      refine ⟨hf, ?_⟩
      have h1 := card_fiber_of_injective hfi
      rw [← hqdef, ← hmdef] at h1
      have h2 : {w : Fin (2 * r + 1) → α | w ≠ (fun _ => 0) ∧ f w = 0}
          = {w | f w = 0} \ {fun _ => 0} := by
        ext w
        exact and_comm
      change Nat.card ({w : Fin (2 * r + 1) → α | w ≠ (fun _ => 0) ∧ f w = 0}) = m - 1
      rw [Nat.card_coe_set_eq, h2, Set.ncard_sdiff_singleton_of_mem (show _ ∈ _ from hf),
        ← Nat.card_coe_set_eq]
      exact congrArg (· - 1) h1
    exact Nat.card_le_card_of_injective (Subtype.map id hsub)
      (Subtype.map_injective hsub Function.injective_id)
  have hmain := four_mul_choose_le (p := q - 1) (show 1 ≤ q - 1 by omega) hs2 hms
  rw [← hn] at hmain
  have hcast : ((q - 1 : ℕ) : ℚ) + 1 = q := by
    rw [Nat.cast_sub hq0, Nat.cast_one, sub_add_cancel]
  rw [hcast] at hmain
  have hsq : (q : ℚ) ^ r = s := by rw [hsdef, Nat.cast_pow]
  have hcq : (Nat.card {f : RadiusRule r α // f.Quiescent} : ℚ)
      = (q : ℚ) ^ (q ^ (2 * r + 1) - 1) := by rw [hc, Nat.cast_pow]
  rw [hsq, div_le_div_iff₀ hpos (by exact_mod_cast (show 0 < s by omega)), mul_comm, hcq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hmain
  have := Nat.cast_le (α := ℚ) |>.mpr hinj
  rwa [Nat.cast_mul, Nat.cast_pow] at this

/-! ## A typical rule has a proper block factor -/

/-- The fraction, among the quiescent rules of radius `r`, of those with a proper block factor. -/
noncomputable def RadiusRule.properFactorFraction (r : ℕ) (α : Type u) [Zero α] : ℚ :=
  (Nat.card {f : RadiusRule r α // ∃ hf : f.Quiescent, f.HasProperBlockFactor hf} : ℚ)
    / Nat.card {f : RadiusRule r α // f.Quiescent}

/-- **At least the fraction `1 - 4 / (r + 1) - 4 / q ^ r`** of the quiescent rules of radius `r`
have a proper block factor. -/
theorem RadiusRule.one_sub_le_properFactorFraction [Zero α] [Finite α] [Nontrivial α] :
    1 - 4 / ((r : ℚ) + 1) - 4 / (Nat.card α : ℚ) ^ r ≤ RadiusRule.properFactorFraction r α := by
  classical
  set G : Set (RadiusRule r α) := {f | ∃ hf : f.Quiescent,
    (Nonautonomous.GrowingPart (f.finMap hf) supportDiam).Nonempty}
  set P : Set (RadiusRule r α) := {f | ∃ hf : f.Quiescent, f.HasProperBlockFactor hf}
  set I : Set (RadiusRule r α) := {f | ∃ hf : f.Quiescent, Function.Injective (f.finMap hf)}
  have hsub : G ⊆ P ∪ I := by
    rintro f ⟨hf, hg⟩
    by_cases hi : Function.Injective (f.finMap hf)
    · exact Or.inr ⟨hf, hi⟩
    · exact Or.inl ⟨hf, (RadiusRule.hasProperBlockFactor_iff hi).mpr hg⟩
  have hcard : Nat.card G ≤ Nat.card P + Nat.card I := by
    simp only [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  have hg : 1 - 4 / ((r : ℚ) + 1) ≤ (Nat.card G : ℚ)
      / Nat.card {f : RadiusRule r α // f.Quiescent} :=
    RadiusRule.one_sub_le_growingFraction (r := r) (α := α)
  have hi : (Nat.card I : ℚ) / Nat.card {f : RadiusRule r α // f.Quiescent}
      ≤ 4 / (Nat.card α : ℚ) ^ r := RadiusRule.fraction_injective_le
  have h : (Nat.card G : ℚ) / Nat.card {f : RadiusRule r α // f.Quiescent}
      ≤ RadiusRule.properFactorFraction r α
        + (Nat.card I : ℚ) / Nat.card {f : RadiusRule r α // f.Quiescent} := by
    change _ ≤ (Nat.card P : ℚ) / _ + _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  linarith

private theorem properFactorFraction_le_one [Zero α] [Finite α] :
    RadiusRule.properFactorFraction r α ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have hsub : ∀ f : RadiusRule r α,
      (∃ hf : f.Quiescent, f.HasProperBlockFactor hf) → f.Quiescent := fun _ h => h.1
  exact_mod_cast Nat.card_le_card_of_injective (Subtype.map id hsub)
    (Subtype.map_injective hsub Function.injective_id)

/-- **A typical rule has a proper block factor**: the fraction of the quiescent rules of radius
`r` that have one tends to `1` as the radius grows. -/
theorem RadiusRule.tendsto_properFactorFraction [Zero α] [Finite α] [Nontrivial α] :
    Filter.Tendsto (fun r => (RadiusRule.properFactorFraction r α : ℝ)) Filter.atTop
      (nhds 1) := by
  have hq : (1 : ℝ) < Nat.card α := by exact_mod_cast (Finite.one_lt_card (α := α))
  have h1 : Filter.Tendsto (fun r : ℕ => 4 * (1 / ((r : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
  have h2 : Filter.Tendsto (fun r : ℕ => 4 * ((Nat.card α : ℝ)⁻¹) ^ r) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((Nat.card α : ℝ))⁻¹)
      (by positivity) (inv_lt_one_of_one_lt₀ hq)).const_mul (4 : ℝ)
  have hlow : Filter.Tendsto
      (fun r : ℕ => 1 - 4 * (1 / ((r : ℝ) + 1)) - 4 * ((Nat.card α : ℝ)⁻¹) ^ r)
      Filter.atTop (nhds 1) := by
    simpa using (h1.const_sub 1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun r => ?_)
    fun r => ?_
  · have h := Rat.cast_le (K := ℝ) |>.mpr
      (RadiusRule.one_sub_le_properFactorFraction (r := r) (α := α))
    push_cast at h
    simpa only [mul_one_div, inv_pow, ← div_eq_mul_inv] using h
  · exact_mod_cast properFactorFraction_le_one (r := r) (α := α)

end ECA

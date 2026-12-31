module

public import ECA.LocalMargin

/-!
# The supercell rule of an elementary cellular automaton and its congruences

Israeli and Goldenfeld (Phys. Rev. E 73 (2006) 026203) coarse-grain a cellular automaton by
grouping cells into supercells of `N` cells: the value of a supercell after `N` steps is a function
of its own value and its two neighbours' (the supercell rule), and a projection of the supercell
values is a coarse-graining when a coarse rule commutes with it. The kernel of such a projection is
a congruence of the supercell rule, an equivalence relation on the rows of `N` cells that the
supercell rule respects in each of its three slots.

## Main definitions

* `ECA.superConfiguration` — three rows of `N` cells laid on the cells `0 ≤ i < 3 N` of the line,
  `0` elsewhere.
* `ECA.LocalRule.superRule` — the supercell rule: the cells `N ≤ i < 2 N` after `N` steps.
* `ECA.LocalRule.IsSuperCongruence` — a congruence of the supercell rule.
* `ECA.LocalRule.LeftSlotRelationsAreLevel` — the equivalence relations the first-slot maps respect
  are agreements of the last cells.
* `ECA.LocalRule.SecondSlotSeesFirstCell` — the last cell of the image can change with the first
  cell of the second row.

## Main results

* `ECA.LocalRule.superRule_eq_iterate` — the light cone: the padding of the line does not matter.
* `ECA.LocalRule.isSuperCongruence_eq` and `ECA.LocalRule.isSuperCongruence_top` — equality and the
  relation joining all rows are congruences, at every rule and every `N`.
* `ECA.LocalRule.isSuperCongruence_of_projection` — the kernel of a projection that a coarse rule
  commutes with is a congruence.
* `ECA.LocalRule.isSuperCongruence_trivial_of` — from the two properties above taken as
  hypotheses, every congruence is the equality or the relation joining all rows.
* `ECA.LocalRule.projection_injective_or_const_of` — the same for a projection: it is injective
  or constant.

## Scope

The two properties `LeftSlotRelationsAreLevel` and `SecondSlotSeesFirstCell` are definitions here
and hypotheses of the composite theorem; neither is proved at any rule in this module. They are
proved together at every rule permutive at its left end whose quadratic term is nonzero, such as
rule `30`, in `ECA.CoarseGrainingPermutive` and `ECA.CoarseGrainingLevel`, where the conclusion
becomes unconditional.
-/

@[expose] public section

namespace ECA

open LocalRule

/-- Three rows of `N` cells laid on the cells `0 ≤ i < 3 N` of the line, `0` elsewhere. -/
def superConfiguration (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2) : Configuration := fun i =>
  if h : 0 ≤ i ∧ i < 3 * (N : ℤ) then
    if h1 : i.toNat < N then x₁ ⟨i.toNat, h1⟩
    else if h2 : i.toNat < 2 * N then x₂ ⟨i.toNat - N, by omega⟩
    else x₃ ⟨i.toNat - 2 * N, by omega⟩
  else 0

/-- The supercell rule: the cells `N ≤ i < 2 N` after `N` steps. -/
def LocalRule.superRule (f : LocalRule) (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  fun j => (f.lineRule)^[N] (superConfiguration N x₁ x₂ x₃) (N + j)

/-- A congruence of the supercell rule: an equivalence relation on the rows that the rule respects
in each of its three slots. -/
def LocalRule.IsSuperCongruence (f : LocalRule) (N : ℕ)
    (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop) : Prop :=
  Equivalence R ∧ ∀ x₁ x₂ x₃ y₁ y₂ y₃, R x₁ y₁ → R x₂ y₂ → R x₃ y₃ →
    R (f.superRule N x₁ x₂ x₃) (f.superRule N y₁ y₂ y₃)

/-- Relations that the first-slot maps respect are agreements of the last cells. -/
def LocalRule.LeftSlotRelationsAreLevel (f : LocalRule) : Prop :=
  ∀ (N : ℕ) (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop), Equivalence R →
    (∀ x y x₂ x₃, R x y → R (f.superRule N x x₂ x₃) (f.superRule N y x₂ x₃)) →
    ∃ k, k ≤ N ∧ ∀ x y, R x y ↔ ∀ j : Fin N, N ≤ (j : ℕ) + k → x j = y j

/-- The last cell of the image can change with the first cell of the second row. -/
def LocalRule.SecondSlotSeesFirstCell (f : LocalRule) : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N), ∃ x₁ x₂ x₂' x₃ : Fin N → ZMod 2,
    (∀ j : Fin N, (j : ℕ) ≠ 0 → x₂ j = x₂' j) ∧
    f.superRule N x₁ x₂ x₃ ⟨N - 1, by omega⟩ ≠ f.superRule N x₁ x₂' x₃ ⟨N - 1, by omega⟩

/-- The light cone: the supercell rule is read off any configuration that agrees with the three
rows on the cells `0 ≤ i < 3 N`, whatever it holds elsewhere. -/
theorem LocalRule.superRule_eq_iterate (f : LocalRule) (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2)
    (c : Configuration)
    (hc : ∀ i : ℤ, 0 ≤ i → i < 3 * (N : ℤ) → c i = superConfiguration N x₁ x₂ x₃ i)
    (j : Fin N) :
    f.superRule N x₁ x₂ x₃ j = (f.lineRule)^[N] c (N + j) := by
  have hj := j.isLt
  exact lineRule_iterate_apply_congr f N (N + j) _ c
    (fun i h1 h2 => (hc i (by omega) (by omega)).symm)

/-- The equality is a congruence of the supercell rule, at every rule and every `N`. -/
theorem LocalRule.isSuperCongruence_eq (f : LocalRule) (N : ℕ) :
    f.IsSuperCongruence N (fun x y => x = y) :=
  ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, by
    intro _ _ _ _ _ _ h₁ h₂ h₃
    subst h₁ h₂ h₃
    rfl⟩

/-- The relation joining all rows is a congruence of the supercell rule, at every rule and every
`N`. -/
theorem LocalRule.isSuperCongruence_top (f : LocalRule) (N : ℕ) :
    f.IsSuperCongruence N (fun _ _ => True) :=
  ⟨⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, fun _ _ _ _ _ _ _ _ _ => trivial⟩

/-- The kernel of a projection of the rows that a coarse rule `g` commutes with is a congruence of
the supercell rule. -/
theorem LocalRule.isSuperCongruence_of_projection (f : LocalRule) (N : ℕ) {β : Type*}
    (P : (Fin N → ZMod 2) → β) (g : β → β → β → β)
    (h : ∀ x₁ x₂ x₃, P (f.superRule N x₁ x₂ x₃) = g (P x₁) (P x₂) (P x₃)) :
    f.IsSuperCongruence N (fun x y => P x = P y) :=
  ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, by
    intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
    simp only [h, h₁, h₂, h₃]⟩

/-- At a rule whose first-slot relations are level and whose second slot sees the first cell,
every congruence of the supercell rule is the equality or the relation joining all rows. -/
theorem LocalRule.isSuperCongruence_trivial_of (f : LocalRule)
    (h₁ : f.LeftSlotRelationsAreLevel) (h₂ : f.SecondSlotSeesFirstCell) (N : ℕ)
    (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop) (hR : f.IsSuperCongruence N R) :
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y) := by
  obtain ⟨k, hk, hiff⟩ := h₁ N R hR.1
    (fun x y x₂ x₃ hxy => hR.2 x x₂ x₃ y x₂ x₃ hxy (hR.1.refl x₂) (hR.1.refl x₃))
  rcases Nat.lt_or_ge k N with hlt | hge
  · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · refine Or.inr fun x y => (hiff x y).2 fun j hj => ?_
      have := j.isLt
      omega
    · exfalso
      obtain ⟨x₁, x₂, x₂', x₃, hagree, hne⟩ := h₂ N (by omega)
      have hR22 : R x₂ x₂' := (hiff x₂ x₂').2 fun j hj => by
        by_cases h0 : (j : ℕ) = 0
        · omega
        · exact hagree j h0
      have himg := (hiff _ _).1 (hR.2 x₁ x₂ x₃ x₁ x₂' x₃ (hR.1.refl x₁) hR22 (hR.1.refl x₃))
        ⟨N - 1, by omega⟩ (by simp only; omega)
      exact hne himg
  · refine Or.inl fun x y hxy => funext fun j => ?_
    exact (hiff x y).1 hxy j (by omega)

/-- The projection form: under the same two properties, a projection of the rows that a coarse
rule commutes with is injective or constant. -/
theorem LocalRule.projection_injective_or_const_of (f : LocalRule)
    (h₁ : f.LeftSlotRelationsAreLevel) (h₂ : f.SecondSlotSeesFirstCell) (N : ℕ) {β : Type*}
    (P : (Fin N → ZMod 2) → β) (g : β → β → β → β)
    (h : ∀ x₁ x₂ x₃, P (f.superRule N x₁ x₂ x₃) = g (P x₁) (P x₂) (P x₃)) :
    Function.Injective P ∨ (∀ x y, P x = P y) := by
  rcases isSuperCongruence_trivial_of f h₁ h₂ N (fun x y => P x = P y)
    (isSuperCongruence_of_projection f N P g h) with hinj | hall
  · exact Or.inl fun x y hxy => hinj x y hxy
  · exact Or.inr hall

end ECA

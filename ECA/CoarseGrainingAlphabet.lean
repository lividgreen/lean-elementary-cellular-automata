module

public import ECA.CoarseGrainingPermutive
public import Mathlib.GroupTheory.Perm.Closure

/-!
# The supercell rule over any finite alphabet, and rules over three states with a congruence

The supercell rule and its congruences of [RuleSpace] §5 are defined for the radius-one rules over
two states. This module defines them for a local rule `f : α → α → α → α` over any alphabet `α`,
the middle `N` cells after `N` steps of `f` on the three rows of `N` cells laid side by side, each
step losing the two end cells of the row so that no padding is read, and shows the definitions
agree with the two-state ones at a `LocalRule`.

At three states the statement that a rule permutive at its left end with the whole symmetric group
as local group has only the trivial congruences of its supercell rule fails. The rule
`rule3 a b c = (1 + c ^ 2) * a + c` over `ZMod 3`, beside the radius-one rule space of the package,
is a bijection of its first input at every middle and right input, the maps so generated being the
whole symmetric group, and it ignores its middle input, so that at two cells the first cell of the
image reads only the first cells of the three rows and the equality of the first cells is a
congruence that is neither the equality nor the relation joining all rows.

Two more rules over three states, `middleRule2` and `middleRule3`, given by tables, read their
middle input and are not affine. Each is permutive at its left end, being a bijection of its first
input at every middle and right input, with the whole symmetric group as the group those maps
generate, and each has at two cells a congruence of its supercell rule that is neither the equality
nor the relation joining all rows: the one for `middleRule2` joins the rows `00` and `01` and no
other two, the one for `middleRule3` has the three classes `{00, 01, 02}`, `{10, 21, 22}` and
`{11, 12, 20}`. The `N`-th power of a rule, read as a rule of radius `N` on a window of `2 N + 1`
cells, reads its second cell from the left when two windows that agree off that cell can have
different values. The power of `middleRule2` does not read its second cell at two cells, and that of
`middleRule3` does not at three, although the square of `middleRule3` does.
A third rule over three states, `middleRuleEvery`, meets the same conditions and has at two cells a
congruence with two classes, `{00, 01, 12}` and the six other rows together, while its `N`-th power
reads its second cell at every `N ≥ 1`.

## Main definitions

* `ECA.superRuleOn` — the supercell rule of a local rule over any alphabet.
* `ECA.IsSuperCongruenceOn` — a congruence of that supercell rule.
* `ECA.rule3` — the rule over three states.
* `ECA.middleRule2` and `ECA.middleRule3` — two rules over three states given by tables, with
  `ECA.middleRule2Perm` and `ECA.middleRule3Perm` the maps of their first input.
* `ECA.middleRuleEvery` — a third rule over three states given by a table, with
  `ECA.middleRuleEveryPerm` the maps of its first input.
* `ECA.powerRuleOn` — the `N`-th power of a local rule, read as a rule of radius `N`.
* `ECA.ReadsSecondCell` — the `N`-th power of a local rule depends on its second cell from the
  left.

## Main results

* `ECA.superRuleOn_eq_superRule` and `ECA.isSuperCongruenceOn_iff` — at two states these are the
  supercell rule and the congruences of `ECA.LocalRule`.
* `ECA.rule3_counterexample` — `rule3` is a bijection of its first input, generates the whole
  symmetric group, ignores its middle input, and has a congruence of its supercell rule at two
  cells that is neither the equality nor the relation joining all rows.
* `ECA.middleRule2_counterexample` and `ECA.middleRule3_counterexample` — each of the two rules is a
  bijection of its first input, generates the whole symmetric group, reads its middle input, is not
  affine, and has a congruence of its supercell rule at two cells that is neither the equality nor
  the relation joining all rows.
* `ECA.middleRuleEvery_counterexample` — the rule `middleRuleEvery` is a bijection of its first
  input, generates the whole symmetric group, reads its middle input, is not affine, has a power
  that reads its second cell at every size, and has a congruence of its supercell rule at two cells
  that is neither the equality nor the relation joining all rows.
* `ECA.powerRuleOn_one` and `ECA.superRuleOn_eq_powerRuleOn` — the first power is the rule, and a
  cell of the supercell rule is the `N`-th power on a window of the three rows laid side by side.
* `ECA.readsSecondCell_middleRule3_two`, `ECA.not_readsSecondCell_middleRule2` and
  `ECA.not_readsSecondCell_middleRule3` — the square of `middleRule3` reads its second cell, the
  square of `middleRule2` and the cube of `middleRule3` do not.
* `ECA.powerRuleOn_middleRuleEvery_window` and `ECA.readsSecondCell_middleRuleEvery` — on the
  window `0, s, 1, …, 1` the `N`-th power of `middleRuleEvery` takes the value `0` at `s = 0` and
  `1` otherwise, for every `N ≥ 1`, so that every power reads its second cell.
-/

@[expose] public section

namespace ECA

/-- One step of a local rule over any alphabet on a finite row, which loses its two end cells:
cell `i` of the result is `f` of the cells `i`, `i + 1`, `i + 2`. -/
def rowStepOn {α : Type*} (f : α → α → α → α) : List α → List α
  | a :: b :: c :: r => f a b c :: rowStepOn f (b :: c :: r)
  | _ => []

/-- The supercell rule over any alphabet: the middle `N` cells after `N` steps of `f` on the
`3 N` cells of the three rows laid side by side. -/
def superRuleOn {α : Type*} (f : α → α → α → α) (N : ℕ) (x₁ x₂ x₃ : Fin N → α) : Fin N → α :=
  fun j => ((rowStepOn f)^[N] (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃)).getD j
    (x₁ ⟨0, j.pos⟩)

/-- A congruence of the supercell rule over any alphabet: an equivalence relation on the rows that
the rule respects in each of its three slots. -/
def IsSuperCongruenceOn {α : Type*} (f : α → α → α → α) (N : ℕ)
    (R : (Fin N → α) → (Fin N → α) → Prop) : Prop :=
  Equivalence R ∧ ∀ x₁ x₂ x₃ y₁ y₂ y₃, R x₁ y₁ → R x₂ y₂ → R x₃ y₃ →
    R (superRuleOn f N x₁ x₂ x₃) (superRuleOn f N y₁ y₂ y₃)

private theorem rowStepOn_length {α : Type*} (f : α → α → α → α) :
    ∀ l : List α, (rowStepOn f l).length = l.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: r => by
    have := rowStepOn_length f (b :: c :: r)
    simp only [rowStepOn, List.length_cons] at this ⊢
    omega
termination_by l => l.length

private theorem iterate_rowStepOn_length {α : Type*} (f : α → α → α → α) (n : ℕ) :
    ∀ l : List α, ((rowStepOn f)^[n] l).length = l.length - 2 * n := by
  induction n with
  | zero => intro l; simp
  | succ n ih => intro l; rw [Function.iterate_succ_apply, ih, rowStepOn_length]; omega

private theorem rowStepOn_drop_one {α : Type*} (f : α → α → α → α) (l : List α) :
    rowStepOn f (l.drop 1) = (rowStepOn f l).drop 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: r => simp [rowStepOn]

private theorem rowStepOn_drop {α : Type*} (f : α → α → α → α) (j : ℕ) :
    ∀ l : List α, rowStepOn f (l.drop j) = (rowStepOn f l).drop j := by
  induction j with
  | zero => intro l; rfl
  | succ j ih =>
    intro l
    rw [← List.drop_drop, rowStepOn_drop_one, ih]
    simp [List.drop_drop]

private theorem iterate_rowStepOn_drop {α : Type*} (f : α → α → α → α) (j n : ℕ) :
    ∀ l : List α, (rowStepOn f)^[n] (l.drop j) = ((rowStepOn f)^[n] l).drop j := by
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rowStepOn_drop, ih]

private theorem rowStepOn_take {α : Type*} (f : α → α → α → α) :
    ∀ (l : List α) (m : ℕ), rowStepOn f (l.take (m + 2)) = (rowStepOn f l).take m
  | [], m => by simp [rowStepOn]
  | [_], m => by simp [rowStepOn]
  | [_, _], m => by simp [rowStepOn]
  | a :: b :: c :: r, 0 => by simp [rowStepOn]
  | a :: b :: c :: r, m + 1 => by
    have := rowStepOn_take f (b :: c :: r) m
    change f a b c :: rowStepOn f (b :: c :: r.take m) =
      (f a b c :: rowStepOn f (b :: c :: r)).take (m + 1)
    rw [List.take_succ_cons]
    exact congrArg (f a b c :: ·) this
termination_by l => l.length

private theorem iterate_rowStepOn_take {α : Type*} (f : α → α → α → α) (n : ℕ) :
    ∀ (m : ℕ) (l : List α),
      (rowStepOn f)^[n] (l.take (m + 2 * n)) = ((rowStepOn f)^[n] l).take m := by
  induction n with
  | zero => intro m l; simp
  | succ n ih =>
    intro m l
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show m + 2 * (n + 1) = (m + 2 * n) + 2 by ring, rowStepOn_take, ← ih m]

private theorem rowStep_eq_rowStepOn (f : LocalRule) :
    ∀ l : List (ZMod 2), LocalRule.rowStep f l = rowStepOn f l
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: r => by
    rw [LocalRule.rowStep_cons_cons_cons, rowStep_eq_rowStepOn f (b :: c :: r)]
    rfl
termination_by l => l.length

private theorem iterate_rowStep_eq (f : LocalRule) (n : ℕ) :
    ∀ l : List (ZMod 2), (LocalRule.rowStep f)^[n] l = (rowStepOn f)^[n] l := by
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, rowStep_eq_rowStepOn]

/-- At two states the supercell rule over any alphabet is the supercell rule of
`ECA.LocalRule`. -/
theorem superRuleOn_eq_superRule (f : LocalRule) (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2) :
    superRuleOn f N x₁ x₂ x₃ = f.superRule N x₁ x₂ x₃ := by
  funext j
  have hj := j.isLt
  rw [LocalRule.superRule_eq_rowTop]
  unfold superRuleOn LocalRule.rowTop
  rw [iterate_rowStep_eq, show 2 * N + 1 = 1 + 2 * N by ring, iterate_rowStepOn_take,
    iterate_rowStepOn_drop]
  set L := List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃ with hL
  have hlen : L.length = 3 * N := by simp [hL]; ring
  have hX : ((rowStepOn f)^[N] L).length = N := by
    rw [iterate_rowStepOn_length, hlen]; omega
  have hjX : (j : ℕ) < ((rowStepOn f)^[N] L).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjX, Option.getD_some,
    List.drop_eq_getElem_cons hjX]
  rfl

/-- At two states the congruences of the supercell rule over any alphabet are those of
`ECA.LocalRule`. -/
theorem isSuperCongruenceOn_iff (f : LocalRule) (N : ℕ)
    (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop) :
    IsSuperCongruenceOn f N R ↔ f.IsSuperCongruence N R := by
  simp only [IsSuperCongruenceOn, LocalRule.IsSuperCongruence, superRuleOn_eq_superRule]

/-- A rule over three states, `(a, b, c) ↦ (1 + c ^ 2) * a + c`, which ignores its middle input. -/
def rule3 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 := fun a _ c => (1 + c ^ 2) * a + c

/-- The rule `rule3` is a bijection of its first input at every middle and right input. -/
theorem rule3_bijective : ∀ b c : ZMod 3, Function.Bijective fun a => rule3 a b c := by
  decide

/-- The permutation of `ZMod 3` that `rule3` induces on its first input at the middle and right
inputs `b` and `c`. -/
noncomputable def rule3Perm (b c : ZMod 3) : Equiv.Perm (ZMod 3) :=
  Equiv.ofBijective _ (rule3_bijective b c)

/-- The maps of the first input of `rule3` generate the whole symmetric group of `ZMod 3`. -/
theorem rule3_closure_eq_top :
    Subgroup.closure (Set.range fun p : ZMod 3 × ZMod 3 => rule3Perm p.1 p.2) = ⊤ := by
  have h01 : Equiv.swap (0 : ZMod 3) 1 ∈ Subgroup.closure
      (Set.range fun p : ZMod 3 × ZMod 3 => rule3Perm p.1 p.2) :=
    Subgroup.subset_closure ⟨(0, 1), by ext a; revert a; decide⟩
  have h02 : Equiv.swap (0 : ZMod 3) 2 ∈ Subgroup.closure
      (Set.range fun p : ZMod 3 × ZMod 3 => rule3Perm p.1 p.2) :=
    Subgroup.subset_closure ⟨(0, 2), by ext a; revert a; decide⟩
  have h12 : Equiv.swap (1 : ZMod 3) 2 ∈ Subgroup.closure
      (Set.range fun p : ZMod 3 × ZMod 3 => rule3Perm p.1 p.2) := by
    have : Equiv.swap (1 : ZMod 3) 2 =
        Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
    rw [this]
    exact mul_mem (mul_mem h01 h02) h01
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨x, y, hxy, rfl⟩
  have e10 : Equiv.swap (1 : ZMod 3) 0 = Equiv.swap 0 1 := Equiv.swap_comm _ _
  have e20 : Equiv.swap (2 : ZMod 3) 0 = Equiv.swap 0 2 := Equiv.swap_comm _ _
  have e21 : Equiv.swap (2 : ZMod 3) 1 = Equiv.swap 1 2 := Equiv.swap_comm _ _
  change Equiv.swap x y ∈ _
  fin_cases x <;> fin_cases y <;> first
    | exact absurd rfl hxy
    | assumption
    | exact (show Equiv.swap (1 : ZMod 3) 0 ∈ _ by rw [e10]; exact h01)
    | exact (show Equiv.swap (2 : ZMod 3) 0 ∈ _ by rw [e20]; exact h02)
    | exact (show Equiv.swap (2 : ZMod 3) 1 ∈ _ by rw [e21]; exact h12)

/-- The rule `rule3` does not depend on its middle input. -/
theorem rule3_indep_middle : ∀ a b b' c : ZMod 3, rule3 a b c = rule3 a b' c := by
  intro _ _ _ _
  rfl

/-- The supercell rule of `rule3` at two cells reads only the first cell of each row. -/
private theorem rule3_superRule_two (x₁ x₂ x₃ : Fin 2 → ZMod 3) :
    superRuleOn rule3 2 x₁ x₂ x₃ 0 =
      (1 + (((1 + x₃ 0 ^ 2) * x₂ 0 + x₃ 0) ^ 2)) * ((1 + x₂ 0 ^ 2) * x₁ 0 + x₂ 0) +
        ((1 + x₃ 0 ^ 2) * x₂ 0 + x₃ 0) := by
  revert x₁ x₂ x₃
  decide +kernel

/-- The equality of the first cells is a congruence of the supercell rule of `rule3` at two cells
that is neither the equality nor the relation joining all rows. -/
theorem exists_nontrivial_superCongruenceOn_rule3 :
    ∃ R : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → Prop, IsSuperCongruenceOn rule3 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) := by
  refine ⟨fun x y => x 0 = y 0,
    ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, ?_⟩,
    ⟨fun _ => 0, fun i : Fin 2 => ((i : ℕ) : ZMod 3), rfl, by decide⟩,
    ⟨fun _ => 0, fun _ => 1, by decide⟩⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
  rw [rule3_superRule_two, rule3_superRule_two, h₁, h₂, h₃]

/-- **A rule over three states that is a bijection of its first input at every other input, with
the whole symmetric group as local group, and a congruence of its supercell rule at two cells that
is neither the equality nor the relation joining all rows**: the equality of the first cells. -/
theorem rule3_counterexample :
    (∀ b c : ZMod 3, Function.Bijective fun a => rule3 a b c) ∧
    Subgroup.closure (Set.range fun p : ZMod 3 × ZMod 3 => rule3Perm p.1 p.2) = ⊤ ∧
    (∀ a b b' c : ZMod 3, rule3 a b c = rule3 a b' c) ∧
    ∃ R : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → Prop, IsSuperCongruenceOn rule3 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) :=
  ⟨rule3_bijective, rule3_closure_eq_top, rule3_indep_middle,
    exists_nontrivial_superCongruenceOn_rule3⟩

/-! ### Two more rules over three states, which read their middle input -/

/-- A rule over three states, given by its table at index `9 a + 3 b + c`, where `a`, `b`, `c` are
the left, middle and right inputs:
`[0,0,1,1,1,0,2,2,2, 2,2,2,2,2,2,0,0,0, 1,1,0,0,0,1,1,1,1]`. -/
def middleRule2 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 := fun a b c =>
  ([0, 0, 1, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1] :
    List (ZMod 3)).getD (9 * a.val + 3 * b.val + c.val) 0

/-- A rule over three states, given by its table at index `9 a + 3 b + c`, where `a`, `b`, `c` are
the left, middle and right inputs:
`[1,1,1,2,1,1,1,2,2, 0,0,0,1,2,2,2,1,1, 2,2,2,0,0,0,0,0,0]`. -/
def middleRule3 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 := fun a b c =>
  ([1, 1, 1, 2, 1, 1, 1, 2, 2, 0, 0, 0, 1, 2, 2, 2, 1, 1, 2, 2, 2, 0, 0, 0, 0, 0, 0] :
    List (ZMod 3)).getD (9 * a.val + 3 * b.val + c.val) 0

/-- The rule `middleRule2` is a bijection of its first input at every middle and right input. -/
theorem middleRule2_bijective : ∀ b c : ZMod 3, Function.Bijective fun a => middleRule2 a b c := by
  decide

/-- The rule `middleRule3` is a bijection of its first input at every middle and right input. -/
theorem middleRule3_bijective : ∀ b c : ZMod 3, Function.Bijective fun a => middleRule3 a b c := by
  decide

/-- The permutation of `ZMod 3` that `middleRule2` induces on its first input at the middle and
right inputs `b` and `c`. -/
noncomputable def middleRule2Perm (b c : ZMod 3) : Equiv.Perm (ZMod 3) :=
  Equiv.ofBijective _ (middleRule2_bijective b c)

/-- The permutation of `ZMod 3` that `middleRule3` induces on its first input at the middle and
right inputs `b` and `c`. -/
noncomputable def middleRule3Perm (b c : ZMod 3) : Equiv.Perm (ZMod 3) :=
  Equiv.ofBijective _ (middleRule3_bijective b c)

/-- A subgroup of the symmetric group of `ZMod 3` containing an element of order two and an
element of order three is the whole group. -/
private theorem perm_zmod3_eq_top (H : Subgroup (Equiv.Perm (ZMod 3))) (t c : Equiv.Perm (ZMod 3))
    (ht : t ∈ H) (hc : c ∈ H) (ht2 : t * t = 1) (ht1 : t ≠ 1) (hc3 : c * c * c = 1)
    (hc1 : c ≠ 1) : H = ⊤ := by
  have key : ∀ t c : Equiv.Perm (ZMod 3), t * t = 1 → t ≠ 1 → c * c * c = 1 → c ≠ 1 →
      ∀ σ : Equiv.Perm (ZMod 3), σ ∈ [1, t, c, c * c, t * c, t * (c * c)] := by
    decide
  rw [eq_top_iff]
  intro σ _
  have hσ := key t c ht2 ht1 hc3 hc1 σ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with h | h | h | h | h | h <;> rw [h]
  · exact one_mem H
  · exact ht
  · exact hc
  · exact mul_mem hc hc
  · exact mul_mem ht hc
  · exact mul_mem ht (mul_mem hc hc)

/-- The maps of the first input of `middleRule2` generate the whole symmetric group of `ZMod 3`. -/
theorem middleRule2_closure_eq_top :
    Subgroup.closure (Set.range fun p : ZMod 3 × ZMod 3 => middleRule2Perm p.1 p.2) = ⊤ := by
  refine perm_zmod3_eq_top _ (middleRule2Perm 0 0) (middleRule2Perm 0 2)
    (Subgroup.subset_closure ⟨(0, 0), rfl⟩) (Subgroup.subset_closure ⟨(0, 2), rfl⟩) ?_ ?_ ?_ ?_
  · ext a; revert a; decide
  · intro h; have := congrArg (fun p => p 1) h; revert this; decide
  · ext a; revert a; decide
  · intro h; have := congrArg (fun p => p 0) h; revert this; decide

/-- The maps of the first input of `middleRule3` generate the whole symmetric group of `ZMod 3`. -/
theorem middleRule3_closure_eq_top :
    Subgroup.closure (Set.range fun p : ZMod 3 × ZMod 3 => middleRule3Perm p.1 p.2) = ⊤ := by
  refine perm_zmod3_eq_top _ (middleRule3Perm 0 0) (middleRule3Perm 1 1)
    (Subgroup.subset_closure ⟨(0, 0), rfl⟩) (Subgroup.subset_closure ⟨(1, 1), rfl⟩) ?_ ?_ ?_ ?_
  · ext a; revert a; decide
  · intro h; have := congrArg (fun p => p 0) h; revert this; decide
  · ext a; revert a; decide
  · intro h; have := congrArg (fun p => p 0) h; revert this; decide

/-- The rule `middleRule2` reads its middle input. -/
theorem middleRule2_reads_middle : ∃ a b b' c : ZMod 3, middleRule2 a b c ≠ middleRule2 a b' c :=
  ⟨0, 0, 1, 0, by decide⟩

/-- The rule `middleRule3` reads its middle input. -/
theorem middleRule3_reads_middle : ∃ a b b' c : ZMod 3, middleRule3 a b c ≠ middleRule3 a b' c :=
  ⟨0, 0, 1, 0, by decide⟩

/-- The rule `middleRule2` is not an affine function of its three inputs. -/
theorem middleRule2_not_affine :
    ¬ ∃ α β γ δ : ZMod 3, ∀ a b c : ZMod 3, middleRule2 a b c = α * a + β * b + γ * c + δ := by
  decide

/-- The rule `middleRule3` is not an affine function of its three inputs. -/
theorem middleRule3_not_affine :
    ¬ ∃ α β γ δ : ZMod 3, ∀ a b c : ZMod 3, middleRule3 a b c = α * a + β * b + γ * c + δ := by
  decide

/-- The row of two cells with first cell `a` and second cell `b`. -/
private def row2 (a b : ZMod 3) : Fin 2 → ZMod 3 := fun i => if i.val = 0 then a else b

/-- The representative of a row of two cells in its class under the congruence of `middleRule2`:
the rows `00` and `01` are joined, and every other row is alone in its class. -/
private def middleRule2Class (x : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  if x 0 = 0 ∧ x 1 = 1 then row2 0 0 else x

/-- The representative of a row of two cells in its class under the congruence of `middleRule3`:
the classes are `{00, 01, 02}`, `{10, 21, 22}` and `{11, 12, 20}`, with representatives `00`,
`10` and `11`. -/
private def middleRule3Class (x : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  row2 (([0, 0, 0, 1, 1, 1, 1, 1, 1] : List (ZMod 3)).getD (3 * (x 0).val + (x 1).val) 0)
    (([0, 0, 0, 0, 1, 1, 1, 0, 0] : List (ZMod 3)).getD (3 * (x 0).val + (x 1).val) 0)

private theorem middleRule2_class_super : ∀ x₁ x₂ x₃ : Fin 2 → ZMod 3,
    middleRule2Class (superRuleOn middleRule2 2 x₁ x₂ x₃) =
      middleRule2Class (superRuleOn middleRule2 2 (middleRule2Class x₁) (middleRule2Class x₂)
        (middleRule2Class x₃)) := by
  decide +kernel

private theorem middleRule3_class_super : ∀ x₁ x₂ x₃ : Fin 2 → ZMod 3,
    middleRule3Class (superRuleOn middleRule3 2 x₁ x₂ x₃) =
      middleRule3Class (superRuleOn middleRule3 2 (middleRule3Class x₁) (middleRule3Class x₂)
        (middleRule3Class x₃)) := by
  decide +kernel

/-- At two cells the supercell rule of `middleRule2` has a congruence that joins the rows `00` and
`01` and no other two, so it is neither the equality nor the relation joining all rows. -/
theorem exists_nontrivial_superCongruenceOn_middleRule2 :
    ∃ R : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → Prop, IsSuperCongruenceOn middleRule2 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) := by
  refine ⟨fun x y => middleRule2Class x = middleRule2Class y,
    ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, ?_⟩,
    ⟨row2 0 0, row2 0 1, by decide +kernel, by decide +kernel⟩,
    ⟨row2 0 0, row2 0 2, by decide +kernel⟩⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
  rw [middleRule2_class_super, middleRule2_class_super y₁ y₂ y₃, h₁, h₂, h₃]

/-- At two cells the supercell rule of `middleRule3` has a congruence with the three classes
`{00, 01, 02}`, `{10, 21, 22}` and `{11, 12, 20}`, so it is neither the equality nor the relation
joining all rows. -/
theorem exists_nontrivial_superCongruenceOn_middleRule3 :
    ∃ R : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → Prop, IsSuperCongruenceOn middleRule3 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) := by
  refine ⟨fun x y => middleRule3Class x = middleRule3Class y,
    ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, ?_⟩,
    ⟨row2 0 0, row2 0 1, by decide +kernel, by decide +kernel⟩,
    ⟨row2 0 0, row2 1 0, by decide +kernel⟩⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
  rw [middleRule3_class_super, middleRule3_class_super y₁ y₂ y₃, h₁, h₂, h₃]

/-- **A rule over three states that reads its middle input, is a bijection of its first input at
every other input, has the whole symmetric group as local group, is not affine, and has a
congruence of its supercell rule at two cells that is neither the equality nor the relation
joining all rows**: the congruence joining the rows `00` and `01`. -/
theorem middleRule2_counterexample :
    (∀ b c : ZMod 3, Function.Bijective fun a => middleRule2 a b c) ∧
    Subgroup.closure (Set.range fun p : ZMod 3 × ZMod 3 => middleRule2Perm p.1 p.2) = ⊤ ∧
    (∃ a b b' c : ZMod 3, middleRule2 a b c ≠ middleRule2 a b' c) ∧
    (¬ ∃ α β γ δ : ZMod 3, ∀ a b c : ZMod 3, middleRule2 a b c = α * a + β * b + γ * c + δ) ∧
    ∃ R : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → Prop, IsSuperCongruenceOn middleRule2 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) :=
  ⟨middleRule2_bijective, middleRule2_closure_eq_top, middleRule2_reads_middle,
    middleRule2_not_affine, exists_nontrivial_superCongruenceOn_middleRule2⟩

/-- **A rule over three states that reads its middle input, is a bijection of its first input at
every other input, has the whole symmetric group as local group, is not affine, and has a
congruence of its supercell rule at two cells that is neither the equality nor the relation
joining all rows**: the congruence with the three classes `{00, 01, 02}`, `{10, 21, 22}` and
`{11, 12, 20}`. -/
theorem middleRule3_counterexample :
    (∀ b c : ZMod 3, Function.Bijective fun a => middleRule3 a b c) ∧
    Subgroup.closure (Set.range fun p : ZMod 3 × ZMod 3 => middleRule3Perm p.1 p.2) = ⊤ ∧
    (∃ a b b' c : ZMod 3, middleRule3 a b c ≠ middleRule3 a b' c) ∧
    (¬ ∃ α β γ δ : ZMod 3, ∀ a b c : ZMod 3, middleRule3 a b c = α * a + β * b + γ * c + δ) ∧
    ∃ R : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → Prop, IsSuperCongruenceOn middleRule3 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) :=
  ⟨middleRule3_bijective, middleRule3_closure_eq_top, middleRule3_reads_middle,
    middleRule3_not_affine, exists_nontrivial_superCongruenceOn_middleRule3⟩

/-! ### The power of a rule read as a rule of radius `N` -/

/-- The `N`-th power of a local rule over any alphabet, read as a rule of radius `N`: the single
cell left on a window of `2 N + 1` cells after `N` steps of the rule, each step losing the two end
cells of the row. -/
def powerRuleOn {α : Type*} (f : α → α → α → α) (N : ℕ) (x : Fin (2 * N + 1) → α) : α :=
  ((rowStepOn f)^[N] (List.ofFn x)).getD 0 (x ⟨0, Nat.succ_pos _⟩)

/-- The `N`-th power of a local rule reads its second cell: two windows of `2 N + 1` cells that
agree off the cell at index `1`, the second from the left, have different values. Read as a rule
on the window `-N, …, N`, that cell is the cell `-N + 1`. -/
def ReadsSecondCell {α : Type*} (f : α → α → α → α) (N : ℕ) : Prop :=
  ∃ x y : Fin (2 * N + 1) → α, (∀ i : Fin (2 * N + 1), i.val ≠ 1 → x i = y i) ∧
    powerRuleOn f N x ≠ powerRuleOn f N y

/-- The first power of a local rule is the rule on its three cells. -/
theorem powerRuleOn_one {α : Type*} (f : α → α → α → α) (x : Fin (2 * 1 + 1) → α) :
    powerRuleOn f 1 x = f (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩) := by
  rfl

/-- Cell `j` of the supercell rule on three rows of `N` cells is the `N`-th power of the rule on
the window of `2 N + 1` cells that starts at cell `j` of the three rows laid side by side. -/
theorem superRuleOn_eq_powerRuleOn {α : Type*} (f : α → α → α → α) (N : ℕ)
    (x₁ x₂ x₃ : Fin N → α) (j : Fin N) :
    superRuleOn f N x₁ x₂ x₃ j = powerRuleOn f N (fun i : Fin (2 * N + 1) =>
      (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃).getD (j.val + i.val) (x₁ ⟨0, j.pos⟩)) := by
  have hj := j.isLt
  set L := List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃ with hL
  have hlen : L.length = 3 * N := by simp [hL]; ring
  have gd : ∀ (l : List α) (k : ℕ) (d : α) (h : k < l.length), l.getD k d = l[k] := by
    intro l k d h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  have hW : List.ofFn (fun i : Fin (2 * N + 1) => L.getD (j.val + i.val) (x₁ ⟨0, j.pos⟩)) =
      (L.drop j).take (1 + 2 * N) := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_take, List.length_drop, hlen]; omega
    · intro i h1 h2
      rw [List.length_ofFn] at h1
      rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop,
        gd _ _ _ (by omega)]
  unfold powerRuleOn superRuleOn
  rw [hW, iterate_rowStepOn_take, iterate_rowStepOn_drop]
  have hX : ((rowStepOn f)^[N] L).length = N := by
    rw [iterate_rowStepOn_length, hlen]; omega
  have hjX : (j : ℕ) < ((rowStepOn f)^[N] L).length := by omega
  rw [← hL, gd _ _ _ hjX, List.drop_eq_getElem_cons hjX]
  simp only [List.getElem_cons_drop, add_zero, List.getD_eq_getElem?_getD, Order.lt_one_iff,
    List.getElem?_take_of_lt, List.getElem?_drop]
  rw [List.getElem?_eq_getElem hjX]
  rfl

/-- A power that is unchanged when the cell at index `1` is replaced reads no second cell. -/
theorem not_readsSecondCell_of_update {α : Type*} (f : α → α → α → α) (N : ℕ) (hN : 1 < 2 * N + 1)
    (h : ∀ (x : Fin (2 * N + 1) → α) (v : α),
      powerRuleOn f N (Function.update x ⟨1, hN⟩ v) = powerRuleOn f N x) :
    ¬ ReadsSecondCell f N := by
  rintro ⟨x, y, hxy, hne⟩
  apply hne
  have : y = Function.update x ⟨1, hN⟩ (y ⟨1, hN⟩) := by
    funext i
    by_cases hi : i = ⟨1, hN⟩
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      exact (hxy i (fun h => hi (Fin.ext h))).symm
  rw [this, h]

/-- The square of `middleRule3` reads its second cell. -/
theorem readsSecondCell_middleRule3_two : ReadsSecondCell middleRule3 2 := by
  have h : ∃ (x : Fin 5 → ZMod 3) (v : ZMod 3),
      powerRuleOn middleRule3 2 (Function.update x ⟨1, by omega⟩ v) ≠
        powerRuleOn middleRule3 2 x := by
    decide +kernel
  obtain ⟨x, v, hv⟩ := h
  refine ⟨x, Function.update x ⟨1, by omega⟩ v, ?_, fun e => hv e.symm⟩
  intro i hi
  rw [Function.update_of_ne (fun h => hi (by rw [h])) ]

/-- The square of `middleRule2` does not read its second cell. -/
theorem not_readsSecondCell_middleRule2 : ¬ ReadsSecondCell middleRule2 2 := by
  refine not_readsSecondCell_of_update _ 2 (by omega) ?_
  decide +kernel

/-- The cube of `middleRule3` does not read its second cell. -/
theorem not_readsSecondCell_middleRule3 : ¬ ReadsSecondCell middleRule3 3 := by
  refine not_readsSecondCell_of_update _ 3 (by omega) ?_
  decide +kernel

/-! ### A rule over three states whose power reads its second cell at every size -/

/-- A rule over three states, given by its table at index `9 a + 3 b + c`, where `a`, `b`, `c` are
the left, middle and right inputs:
`[0,0,0,0,1,0,0,1,0, 1,1,1,2,2,2,1,0,1, 2,2,2,1,0,1,2,2,2]`. -/
def middleRuleEvery : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 := fun a b c =>
  ([0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 2, 1, 0, 1, 2, 2, 2, 1, 0, 1, 2, 2, 2] :
    List (ZMod 3)).getD (9 * a.val + 3 * b.val + c.val) 0

/-- The rule `middleRuleEvery` is a bijection of its first input at every middle and right input. -/
theorem middleRuleEvery_bijective :
    ∀ b c : ZMod 3, Function.Bijective fun a => middleRuleEvery a b c := by
  decide

/-- The permutation of `ZMod 3` that `middleRuleEvery` induces on its first input at the middle and
right inputs `b` and `c`. -/
noncomputable def middleRuleEveryPerm (b c : ZMod 3) : Equiv.Perm (ZMod 3) :=
  Equiv.ofBijective _ (middleRuleEvery_bijective b c)

/-- The maps of the first input of `middleRuleEvery` generate the whole symmetric group of
`ZMod 3`. -/
theorem middleRuleEvery_closure_eq_top :
    Subgroup.closure (Set.range fun p : ZMod 3 × ZMod 3 => middleRuleEveryPerm p.1 p.2) = ⊤ := by
  refine perm_zmod3_eq_top _ (middleRuleEveryPerm 1 0) (middleRuleEveryPerm 1 1)
    (Subgroup.subset_closure ⟨(1, 0), rfl⟩) (Subgroup.subset_closure ⟨(1, 1), rfl⟩) ?_ ?_ ?_ ?_
  · ext a; revert a; decide
  · intro h; have := congrArg (fun p => p 1) h; revert this; decide
  · ext a; revert a; decide
  · intro h; have := congrArg (fun p => p 0) h; revert this; decide

/-- The rule `middleRuleEvery` reads its middle input. -/
theorem middleRuleEvery_reads_middle :
    ∃ a b b' c : ZMod 3, middleRuleEvery a b c ≠ middleRuleEvery a b' c :=
  ⟨0, 0, 1, 1, by decide⟩

/-- The rule `middleRuleEvery` is not an affine function of its three inputs. -/
theorem middleRuleEvery_not_affine :
    ¬ ∃ α β γ δ : ZMod 3, ∀ a b c : ZMod 3, middleRuleEvery a b c = α * a + β * b + γ * c + δ := by
  decide

/-- The representative of a row of two cells in its class under the congruence of
`middleRuleEvery`: the classes are `{00, 01, 12}` and the six other rows together, with
representatives `00` and `02`. -/
private def middleRuleEveryClass (x : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  row2 0 (([0, 0, 2, 2, 2, 0, 2, 2, 2] : List (ZMod 3)).getD (3 * (x 0).val + (x 1).val) 0)

private theorem middleRuleEvery_class_super : ∀ x₁ x₂ x₃ : Fin 2 → ZMod 3,
    middleRuleEveryClass (superRuleOn middleRuleEvery 2 x₁ x₂ x₃) =
      middleRuleEveryClass (superRuleOn middleRuleEvery 2 (middleRuleEveryClass x₁)
        (middleRuleEveryClass x₂) (middleRuleEveryClass x₃)) := by
  decide +kernel

/-- At two cells the supercell rule of `middleRuleEvery` has a congruence with the two classes
`{00, 01, 12}` and `{02, 10, 11, 20, 21, 22}`, so it is neither the equality nor the relation
joining all rows. -/
theorem exists_nontrivial_superCongruenceOn_middleRuleEvery :
    ∃ R : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → Prop, IsSuperCongruenceOn middleRuleEvery 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) := by
  refine ⟨fun x y => middleRuleEveryClass x = middleRuleEveryClass y,
    ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, ?_⟩,
    ⟨row2 0 0, row2 0 1, by decide +kernel, by decide +kernel⟩,
    ⟨row2 0 0, row2 0 2, by decide +kernel⟩⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
  rw [middleRuleEvery_class_super, middleRuleEvery_class_super y₁ y₂ y₃, h₁, h₂, h₃]

/-- One step of a rule on a row that ends in a run of at least two equal cells: the first two cells
are read with the common value, the next is read with it twice, and the run shortens by two. -/
private theorem rowStepOn_replicate {α : Type*} (f : α → α → α → α) (c : α) :
    ∀ k : ℕ, rowStepOn f (List.replicate (k + 2) c) = List.replicate k (f c c c)
  | 0 => by simp [rowStepOn]
  | k + 1 => by
    have ih := rowStepOn_replicate f c k
    rw [List.replicate_succ, List.replicate_succ, List.replicate_succ]
    simp only [rowStepOn]
    rw [← List.replicate_succ, ← List.replicate_succ]
    simpa [List.replicate_succ] using ih

private theorem rowStepOn_cons_replicate {α : Type*} (f : α → α → α → α) (a b c : α) (k : ℕ) :
    rowStepOn f (a :: b :: List.replicate (k + 2) c) = f a b c :: f b c c :: List.replicate k
      (f c c c) := by
  rw [List.replicate_succ, List.replicate_succ]
  simp only [rowStepOn]
  rw [← List.replicate_succ, ← List.replicate_succ, rowStepOn_replicate]

/-- A row of two cells followed by a run of odd length of a fixed value, in which the three
windows read are fixed, is reduced to its first cell after `j + 1` steps. -/
private theorem iterate_rowStepOn_fixed {α : Type*} (f : α → α → α → α) (p q c : α)
    (hp : f p q c = p) (hq : f q c c = q) (hc : f c c c = c) :
    ∀ j : ℕ, (rowStepOn f)^[j + 1] (p :: q :: List.replicate (2 * j + 1) c) = [p]
  | 0 => by simp [rowStepOn, hp]
  | j + 1 => by
    rw [Function.iterate_succ_apply, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring,
      rowStepOn_cons_replicate, hp, hq, hc]
    exact iterate_rowStepOn_fixed f p q c hp hq hc j

private theorem middleRuleEvery_window_row (M : ℕ) (s : ZMod 3) :
    List.ofFn (fun i : Fin (2 * (M + 1) + 1) => if i.val = 0 then (0 : ZMod 3)
      else if i.val = 1 then s else 1) = 0 :: s :: List.replicate (2 * M + 1) 1 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    match i, h1, h2 with
    | 0, _, _ => simp
    | 1, _, _ => simp
    | k + 2, _, _ => simp

/-- On the window `0, s, 1, …, 1` of `2 N + 1` cells the `N`-th power of `middleRuleEvery` has value
`0` at `s = 0` and `1` at `s = 1` and at `s = 2`, whatever the size `N ≥ 1`. -/
theorem powerRuleOn_middleRuleEvery_window (N : ℕ) (hN : 1 ≤ N) (s : ZMod 3) :
    powerRuleOn middleRuleEvery N
        (fun i : Fin (2 * N + 1) => if i.val = 0 then 0 else if i.val = 1 then s else 1) =
      if s = 0 then 0 else 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hfix : ∀ s : ZMod 3,
      middleRuleEvery (middleRuleEvery 0 s 1) (middleRuleEvery s 1 1) 2 = middleRuleEvery 0 s 1 ∧
      middleRuleEvery (middleRuleEvery s 1 1) 2 2 = middleRuleEvery s 1 1 := by decide
  have h222 : middleRuleEvery 2 2 2 = 2 := by decide
  have h111 : middleRuleEvery 1 1 1 = 2 := by decide
  have hval : middleRuleEvery 0 s 1 = if s = 0 then 0 else 1 := by revert s; decide
  unfold powerRuleOn
  rw [middleRuleEvery_window_row]
  cases M with
  | zero => simpa [rowStepOn] using hval
  | succ j =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, Function.iterate_succ_apply,
      rowStepOn_cons_replicate, h111,
      iterate_rowStepOn_fixed middleRuleEvery _ _ 2 (hfix s).1 (hfix s).2 h222 j]
    simpa using hval

/-- For every `N ≥ 1` the `N`-th power of `middleRuleEvery`, read as a rule of radius `N`, reads its
second cell from the left. -/
theorem readsSecondCell_middleRuleEvery (N : ℕ) (hN : 1 ≤ N) :
    ReadsSecondCell middleRuleEvery N := by
  refine ⟨fun i : Fin (2 * N + 1) => if i.val = 0 then 0 else if i.val = 1 then 0 else 1,
    fun i : Fin (2 * N + 1) => if i.val = 0 then 0 else if i.val = 1 then 1 else 1, ?_, ?_⟩
  · intro i hi
    simp [hi]
  · rw [powerRuleOn_middleRuleEvery_window N hN 0, powerRuleOn_middleRuleEvery_window N hN 1]
    decide

/-- **A rule over three states that reads its middle input, is a bijection of its first input at
every other input, has the whole symmetric group as local group, is not affine, whose `N`-th power
reads its second cell from the left at every `N ≥ 1`, and which has a congruence of its supercell
rule at two cells that is neither the equality nor the relation joining all rows**: the congruence
with the two classes `{00, 01, 12}` and `{02, 10, 11, 20, 21, 22}`. -/
theorem middleRuleEvery_counterexample :
    (∀ b c : ZMod 3, Function.Bijective fun a => middleRuleEvery a b c) ∧
    Subgroup.closure (Set.range fun p : ZMod 3 × ZMod 3 => middleRuleEveryPerm p.1 p.2) = ⊤ ∧
    (∃ a b b' c : ZMod 3, middleRuleEvery a b c ≠ middleRuleEvery a b' c) ∧
    (¬ ∃ α β γ δ : ZMod 3, ∀ a b c : ZMod 3, middleRuleEvery a b c = α * a + β * b + γ * c + δ) ∧
    (∀ N : ℕ, 1 ≤ N → ReadsSecondCell middleRuleEvery N) ∧
    ∃ R : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) → Prop, IsSuperCongruenceOn middleRuleEvery 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) :=
  ⟨middleRuleEvery_bijective, middleRuleEvery_closure_eq_top, middleRuleEvery_reads_middle,
    middleRuleEvery_not_affine, readsSecondCell_middleRuleEvery,
    exists_nontrivial_superCongruenceOn_middleRuleEvery⟩

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.superRuleOn_eq_superRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.superRuleOn_eq_superRule

set_option linter.style.longLine false in
/-- info: 'ECA.isSuperCongruenceOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.isSuperCongruenceOn_iff

set_option linter.style.longLine false in
/-- info: 'ECA.rule3_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.rule3_bijective

set_option linter.style.longLine false in
/-- info: 'ECA.rule3_closure_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.rule3_closure_eq_top

set_option linter.style.longLine false in
/-- info: 'ECA.rule3_indep_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.rule3_indep_middle

set_option linter.style.longLine false in
/-- info: 'ECA.exists_nontrivial_superCongruenceOn_rule3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_nontrivial_superCongruenceOn_rule3

set_option linter.style.longLine false in
/-- info: 'ECA.rule3_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.rule3_counterexample

set_option linter.style.longLine false in
/-- info: 'ECA.middleRule2_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.middleRule2_counterexample

set_option linter.style.longLine false in
/-- info: 'ECA.middleRule3_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.middleRule3_counterexample

set_option linter.style.longLine false in
/-- info: 'ECA.superRuleOn_eq_powerRuleOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.superRuleOn_eq_powerRuleOn

set_option linter.style.longLine false in
/-- info: 'ECA.readsSecondCell_middleRule3_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.readsSecondCell_middleRule3_two

set_option linter.style.longLine false in
/-- info: 'ECA.not_readsSecondCell_middleRule2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_readsSecondCell_middleRule2

set_option linter.style.longLine false in
/-- info: 'ECA.not_readsSecondCell_middleRule3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_readsSecondCell_middleRule3

set_option linter.style.longLine false in
/-- info: 'ECA.middleRuleEvery_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.middleRuleEvery_counterexample

set_option linter.style.longLine false in
/-- info: 'ECA.powerRuleOn_middleRuleEvery_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.powerRuleOn_middleRuleEvery_window

set_option linter.style.longLine false in
/-- info: 'ECA.readsSecondCell_middleRuleEvery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.readsSecondCell_middleRuleEvery

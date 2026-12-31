module

public import ECA.CoarseGrainingFixedState
public import ErgodicTheory.LocalRuleColumns
import Mathlib.Data.Fintype.Powerset
import all ECA.CoarseGrainingAlphabet
import all ECA.CoarseGrainingFixedState

/-!
# Affine rules over `ZMod 3` coarse-grain at every supercell size a power of three

The supercell rule of [RuleSpace] §5 (Propositions 5.48 and 5.50) of a local rule over any
alphabet reads the middle `N` cells after `N` steps on the three rows laid side by side. This
module reads it on the line: the supercell rule of `f` is the `N`-th iterate of the rule on all
configurations of the line, at the cell of the middle row.

For an affine rule `(a, b, c) ↦ α * a + β * b + γ * c + δ` over `ZMod 3` and a number of cells
`3 ^ M`, the Frobenius identity in characteristic three,
`LocalRuleColumns.iterate_three_pow_step_linear`, puts the `3 ^ M`-th iterate of the linear part at
a cell over the cells `3 ^ M` to its left and to its right, which are the same cell of the first
and of the third row, so that cell `j` of the supercell rule is
`α * x₁ j + β * x₂ j + γ * x₃ j + k` for a constant `k`. The agreement at one cell is then a
congruence of the supercell rule, and with `1 ≤ M` that congruence is neither the equality nor the
relation joining all rows. This is the form over three states of the decimation of rule `90`
([RuleSpace] §5, Proposition 5.7), where the identity is the one of characteristic two.

The rule `ECA.addRule3`, `(a, b, c) ↦ a + b`, is permutive at its left end, being a bijection of
its first input at every middle and right input, and reads its middle input. Its first
congruence is at size three: at one and at two cells every congruence of its supercell rule is the
equality or the relation joining all rows, since the supercell rule is `x₁ + x₂` at one cell and
`A x₁ + B x₂` with `A` and `B` invertible at two, and the differences a congruence joins form a
subgroup closed under `A`, `B` and translations, which a nonzero difference generates.

## Main definitions

* `ECA.rowToLine` — the configuration of the line that reads a list at its cells.
* `ECA.affineRule3` — the affine rule `(a, b, c) ↦ α * a + β * b + γ * c + δ` over `ZMod 3`.
* `ECA.addRule3` — the rule `(a, b, c) ↦ a + b` over `ZMod 3`.

## Main results

* `ECA.superRuleOn_eq_iterate_step` — the supercell rule over any alphabet is an iterate of the
  rule on all configurations of the line, at the cell of the middle row.
* `ECA.superRuleOn_affineRule3_three_pow` — at `3 ^ M` cells cell `j` of the supercell rule of an
  affine rule over `ZMod 3` is `α * x₁ j + β * x₂ j + γ * x₃ j + k` for a constant `k`.
* `ECA.isSuperCongruenceOn_cellAgree_affineRule3` — the agreement at one cell is a congruence of
  that supercell rule.
* `ECA.exists_nontrivial_superCongruenceOn_affineRule3` — with `1 ≤ M` it is neither the equality
  nor the relation joining all rows.
* `ECA.isSuperCongruenceOn_trivial_addRule3` — at one and at two cells every congruence of the
  supercell rule of `addRule3` is the equality or the relation joining all rows.
* `ECA.addRule3_counterexample` — `addRule3` is a bijection of its first input at every middle
  and right input, reads its middle input, has only trivial congruences at one and two cells, and
  has a nontrivial one at three.
-/

@[expose] public section

namespace ECA

/-- The configuration of the line that reads a list at the cells `0, 1, …`, and the default value
elsewhere. -/
def rowToLine {α : Type*} (l : List α) (d : α) : ℤ → α := fun i => l.getD i.toNat d

/-- `n` steps of a local rule on a row, each losing its two end cells, read at cell `j`, are `n`
steps of the rule on all configurations of the line, read at cell `j + n`, as long as the cells
read lie in the row. -/
theorem iterate_rowStepOn_getD {α : Type*} (f : α → α → α → α) (d : α) (l : List α) :
    ∀ (n j : ℕ), j + 2 * n < l.length →
      ((rowStepOn f)^[n] l).getD j d =
        ((LocalRuleColumns.step f)^[n] (rowToLine l d)) ((j + n : ℕ) : ℤ) := by
  intro n
  induction n with
  | zero => intro j _; simp [rowToLine]
  | succ n ih =>
    intro j hj
    have hlen := iterate_rowStepOn_length f n l
    have hr : j + 2 < ((rowStepOn f)^[n] l).length := by omega
    rw [Function.iterate_succ_apply', rowStepOn_getD f d _ j hr,
      ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega),
      Function.iterate_succ_apply']
    simp only [LocalRuleColumns.step]
    have e0 : (((j + (n + 1) : ℕ) : ℤ) - 1) = ((j + n : ℕ) : ℤ) := by push_cast; ring
    have e1 : (((j + (n + 1) : ℕ) : ℤ)) = ((j + 1 + n : ℕ) : ℤ) := by push_cast; ring
    have e2 : (((j + (n + 1) : ℕ) : ℤ) + 1) = ((j + 2 + n : ℕ) : ℤ) := by push_cast; ring
    rw [e0, e2, e1]

private theorem getD_cat_first {α : Type*} (N : ℕ) (x₁ x₂ x₃ : Fin N → α) (d : α) (j : Fin N) :
    (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃).getD j d = x₁ j := by
  have := j.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp)]
  simp

private theorem getD_cat_second {α : Type*} (N : ℕ) (x₁ x₂ x₃ : Fin N → α) (d : α) (j : Fin N) :
    (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃).getD (N + j) d = x₂ j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp),
    List.getElem?_append_right (by simp)]
  simp

private theorem getD_cat_third {α : Type*} (N : ℕ) (x₁ x₂ x₃ : Fin N → α) (d : α) (j : Fin N) :
    (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃).getD (N + N + j) d = x₃ j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- **The supercell rule over any alphabet is an iterate of the rule on the line**: cell `j` of the
supercell rule at `N` cells is the `N`-th iterate of the rule on all configurations of the line,
for the configuration reading the three rows laid side by side, at the cell `j` of the middle
row. -/
theorem superRuleOn_eq_iterate_step {α : Type*} (f : α → α → α → α) (N : ℕ)
    (x₁ x₂ x₃ : Fin N → α) (j : Fin N) :
    superRuleOn f N x₁ x₂ x₃ j =
      ((LocalRuleColumns.step f)^[N]
        (rowToLine (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃) (x₁ ⟨0, j.pos⟩)))
          ((N + j : ℕ) : ℤ) := by
  have hj := j.isLt
  unfold superRuleOn
  rw [iterate_rowStepOn_getD f _ _ N j (by simp; omega), Nat.add_comm (j : ℕ) N]

/-- The affine rule `(a, b, c) ↦ α * a + β * b + γ * c + δ` over `ZMod 3`. -/
def affineRule3 (α β γ δ : ZMod 3) : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 :=
  fun a b c => α * a + β * b + γ * c + δ

/-- Iterates of an affine rule on the line are those of its linear part plus a constant. -/
private theorem iterate_step_affineRule3 (α β γ δ : ZMod 3) (n : ℕ) :
    ∃ k : ZMod 3, ∀ (x : ℤ → ZMod 3) (i : ℤ),
      ((LocalRuleColumns.step (affineRule3 α β γ δ))^[n] x) i =
        ((LocalRuleColumns.step fun a b c => α * a + β * b + γ * c)^[n] x) i + k := by
  induction n with
  | zero => exact ⟨0, fun x i => by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨(α + β + γ) * k + δ, fun x i => ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [LocalRuleColumns.step, affineRule3]
    rw [hk x (i - 1), hk x i, hk x (i + 1)]
    ring

/-- **At `3 ^ M` cells the supercell rule of an affine rule over `ZMod 3` is affine, cell by
cell**: cell `j` is `α * x₁ j + β * x₂ j + γ * x₃ j + k`, for a constant `k` that depends on the
rule and `M` only. The `3 ^ M`-th iterate of the linear part reads the cells `3 ^ M` to the left
and to the right, which are the same cell of the first and third rows, by the Frobenius identity
in characteristic three. -/
theorem superRuleOn_affineRule3_three_pow (α β γ δ : ZMod 3) (M : ℕ) :
    ∃ k : ZMod 3, ∀ (x₁ x₂ x₃ : Fin (3 ^ M) → ZMod 3) (j : Fin (3 ^ M)),
      superRuleOn (affineRule3 α β γ δ) (3 ^ M) x₁ x₂ x₃ j =
        α * x₁ j + β * x₂ j + γ * x₃ j + k := by
  obtain ⟨k, hk⟩ := iterate_step_affineRule3 α β γ δ (3 ^ M)
  refine ⟨k, fun x₁ x₂ x₃ j => ?_⟩
  rw [superRuleOn_eq_iterate_step, hk, LocalRuleColumns.iterate_three_pow_step_linear]
  have h1 : (((3 ^ M + j : ℕ) : ℤ) - 3 ^ M) = ((j : ℕ) : ℤ) := by push_cast; ring
  have h3 : (((3 ^ M + j : ℕ) : ℤ) + 3 ^ M) = ((3 ^ M + 3 ^ M + j : ℕ) : ℤ) := by
    push_cast; ring
  rw [h1, h3]
  simp only [rowToLine, Int.toNat_natCast]
  rw [getD_cat_first, getD_cat_second, getD_cat_third]

/-- **Each cell of a row is a congruence of the supercell rule of an affine rule over `ZMod 3` at
`3 ^ M` cells**: two rows agreeing at a cell have images agreeing at that cell. -/
theorem isSuperCongruenceOn_cellAgree_affineRule3 (α β γ δ : ZMod 3) (M : ℕ)
    (j₀ : Fin (3 ^ M)) :
    IsSuperCongruenceOn (affineRule3 α β γ δ) (3 ^ M) (fun x y => x j₀ = y j₀) := by
  obtain ⟨k, hk⟩ := superRuleOn_affineRule3_three_pow α β γ δ M
  refine ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, ?_⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
  rw [hk, hk, h₁, h₂, h₃]

/-- **With at least three cells that congruence is neither the equality nor the relation joining
all rows**: two rows differing only at the second cell are joined, and two rows differing at the
first cell are not. -/
theorem exists_nontrivial_superCongruenceOn_affineRule3 (α β γ δ : ZMod 3) (M : ℕ)
    (hM : 1 ≤ M) :
    ∃ R : (Fin (3 ^ M) → ZMod 3) → (Fin (3 ^ M) → ZMod 3) → Prop,
      IsSuperCongruenceOn (affineRule3 α β γ δ) (3 ^ M) R ∧
        (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) := by
  have h1 : 1 < 3 ^ M := Nat.one_lt_pow (by omega) (by norm_num)
  have h0 : 0 < 3 ^ M := by omega
  refine ⟨_, isSuperCongruenceOn_cellAgree_affineRule3 α β γ δ M ⟨0, h0⟩,
    ⟨fun _ => 0, fun i => if i.val = 1 then 1 else 0, ?_, ?_⟩,
    ⟨fun _ => 0, fun _ => 1, by simp⟩⟩
  · simp
  · intro h
    have := congrFun h ⟨1, h1⟩
    simp at this

/-- The rule `(a, b, c) ↦ a + b` over `ZMod 3`: a bijection of its first input at every middle and
right input, and reading its middle input. -/
def addRule3 : ZMod 3 → ZMod 3 → ZMod 3 → ZMod 3 := fun a b _ => a + b

/-- The rule `addRule3` is the affine rule with coefficients `1, 1, 0` and constant `0`. -/
theorem addRule3_eq : addRule3 = affineRule3 1 1 0 0 := by
  funext a b c
  simp [addRule3, affineRule3]

/-- A relation that is a congruence of a supercell rule of the form `A x₁ + B x₂`, with `A` and
`B` additive bijections of a finite abelian group, is the equality or the relation joining
everything, as soon as the only subsets closed under sums, `A` and `B` and containing a nonzero
element are the whole group. -/
private theorem trivial_of_two_slot {V : Type*} [AddCommGroup V] [Fintype V]
    (A B : V →+ V) (hA : Function.Bijective A) (hB : Function.Bijective B)
    (hgen : ∀ T : Finset V, (∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) → (∀ a ∈ T, A a ∈ T) →
      (∀ a ∈ T, B a ∈ T) → (∃ e ∈ T, e ≠ 0) → T = Finset.univ)
    (R : V → V → Prop) (hRe : Equivalence R)
    (hRc : ∀ x₁ x₂ y₁ y₂, R x₁ y₁ → R x₂ y₂ → R (A x₁ + B x₂) (A y₁ + B y₂)) :
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y) := by
  classical
  by_cases hid : ∀ x y, R x y → x = y
  · exact Or.inl hid
  right
  obtain ⟨u, v, huv, hne⟩ : ∃ u v, R u v ∧ u ≠ v := by
    by_contra h
    exact hid fun x y hxy => by_contra fun hn => h ⟨x, y, hxy, hn⟩
  -- the differences `d` with `R z (z + d)` for every `z`
  let T : Finset V := Finset.univ.filter fun d => ∀ z, R z (z + d)
  have hmem : ∀ d, d ∈ T ↔ ∀ z, R z (z + d) := fun d => by simp [T]
  have hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T := by
    intro a ha b hb
    rw [hmem] at *
    intro z
    have := hRe.trans (ha z) (hb (z + a))
    rwa [add_assoc] at this
  have hAT : ∀ a ∈ T, A a ∈ T := by
    intro a ha
    rw [hmem] at *
    intro z
    obtain ⟨t, ht⟩ := hB.2 z
    have := hRc 0 t a t (by simpa using ha 0) (hRe.refl t)
    simpa [ht, add_comm] using this
  have hBT : ∀ a ∈ T, B a ∈ T := by
    intro a ha
    rw [hmem] at *
    intro z
    obtain ⟨t, ht⟩ := hA.2 z
    have := hRc t 0 t a (hRe.refl t) (by simpa using ha 0)
    simpa [ht] using this
  have hnz : ∃ e ∈ T, e ≠ 0 := by
    refine ⟨B (v - u), ?_, ?_⟩
    · rw [hmem]
      intro z
      obtain ⟨t, ht⟩ := hA.2 (z - B u)
      have := hRc t u t v (hRe.refl t) huv
      rw [ht, sub_add_cancel] at this
      have e : z - B u + B v = z + (B v - B u) := by abel
      rw [e] at this
      simpa only [map_sub] using this
    · intro h0
      apply hne
      have : B (v - u) = B 0 := by rw [map_zero]; exact h0
      exact (sub_eq_zero.mp (hB.1 this)).symm
  have hall := hgen T hadd hAT hBT hnz
  intro x y
  have hy : y - x ∈ T := by rw [hall]; exact Finset.mem_univ _
  have := (hmem _).mp hy x
  rwa [add_sub_cancel] at this

private def affA2 : (Fin 2 → ZMod 3) →+ (Fin 2 → ZMod 3) :=
  AddMonoidHom.mk' (fun x i => if i.val = 0 then x 0 + 2 * x 1 else x 1) (by decide +kernel)

private def affB2 : (Fin 2 → ZMod 3) →+ (Fin 2 → ZMod 3) :=
  AddMonoidHom.mk' (fun x i => if i.val = 0 then x 0 else 2 * x 0 + x 1) (by decide +kernel)

private theorem affA2_bijective : Function.Bijective affA2 := by decide +kernel

private theorem affB2_bijective : Function.Bijective affB2 := by decide +kernel

private theorem superRuleOn_addRule3_two (x₁ x₂ x₃ : Fin 2 → ZMod 3) :
    superRuleOn addRule3 2 x₁ x₂ x₃ = affA2 x₁ + affB2 x₂ := by
  revert x₁ x₂ x₃
  decide +kernel

private theorem superRuleOn_addRule3_one (x₁ x₂ x₃ : Fin 1 → ZMod 3) :
    superRuleOn addRule3 1 x₁ x₂ x₃ = x₁ + x₂ := by
  revert x₁ x₂ x₃
  decide +kernel

-- The default instance-size budget stops the search for the decision procedure of this statement.
set_option synthInstance.maxSize 1024 in
private theorem hgen_two : ∀ T : Finset (Fin 2 → ZMod 3), (∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) →
    (∀ a ∈ T, affA2 a ∈ T) → (∀ a ∈ T, affB2 a ∈ T) → (∃ e ∈ T, e ≠ 0) → T = Finset.univ := by
  decide +kernel

-- The default instance-size budget stops the search for the decision procedure of this statement.
set_option synthInstance.maxSize 1024 in
private theorem hgen_one : ∀ T : Finset (Fin 1 → ZMod 3), (∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) →
    (∀ a ∈ T, (AddMonoidHom.id _) a ∈ T) → (∀ a ∈ T, (AddMonoidHom.id _) a ∈ T) →
    (∃ e ∈ T, e ≠ 0) → T = Finset.univ := by
  decide +kernel

/-- **At one and at two cells every congruence of the supercell rule of `addRule3` is the equality
or the relation joining all rows.** At one cell the supercell rule is `x₁ + x₂` and at two cells
`A x₁ + B x₂` with `A` and `B` invertible two-by-two matrices over `ZMod 3`, so that the
differences a congruence joins form a subgroup closed under `A`, `B` and translations, which a
nonzero difference generates. -/
theorem isSuperCongruenceOn_trivial_addRule3 (N : ℕ) (hN : N = 1 ∨ N = 2)
    (R : (Fin N → ZMod 3) → (Fin N → ZMod 3) → Prop)
    (hR : IsSuperCongruenceOn addRule3 N R) :
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y) := by
  obtain ⟨hRe, hRc⟩ := hR
  rcases hN with rfl | rfl
  · refine trivial_of_two_slot (AddMonoidHom.id _) (AddMonoidHom.id _) Function.bijective_id
      Function.bijective_id hgen_one R hRe ?_
    intro x₁ x₂ y₁ y₂ h₁ h₂
    have := hRc x₁ x₂ x₁ y₁ y₂ x₁ h₁ h₂ (hRe.refl _)
    rwa [superRuleOn_addRule3_one, superRuleOn_addRule3_one] at this
  · refine trivial_of_two_slot affA2 affB2 affA2_bijective affB2_bijective hgen_two R hRe ?_
    intro x₁ x₂ y₁ y₂ h₁ h₂
    have := hRc x₁ x₂ x₁ y₁ y₂ x₁ h₁ h₂ (hRe.refl _)
    rwa [superRuleOn_addRule3_two, superRuleOn_addRule3_two] at this

/-- The rule `addRule3` meets the hypotheses of `isSuperCongruenceOn_trivial_addRule3` at once,
with two cells and the equality. -/
theorem isSuperCongruenceOn_trivial_addRule3_nonvacuous :
    ((2 : ℕ) = 1 ∨ (2 : ℕ) = 2) ∧
      IsSuperCongruenceOn addRule3 2 (fun x y => x = y) := by
  refine ⟨Or.inr rfl, ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, ?_⟩⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
  subst h₁ h₂ h₃
  rfl

/-- **A rule over three states that is a bijection of its first input at every middle and right
input and reads its middle input, with only trivial congruences of its supercell rule at one and
at two cells, and a nontrivial one at three cells**: the equality of the first cells. -/
theorem addRule3_counterexample :
    (∀ b c : ZMod 3, Function.Bijective fun a => addRule3 a b c) ∧
      (∃ a b b' c : ZMod 3, addRule3 a b c ≠ addRule3 a b' c) ∧
      (∀ N, (N = 1 ∨ N = 2) → ∀ R, IsSuperCongruenceOn addRule3 N R →
        (∀ x y, R x y → x = y) ∨ (∀ x y, R x y)) ∧
      ∃ R : (Fin 3 → ZMod 3) → (Fin 3 → ZMod 3) → Prop,
        IsSuperCongruenceOn addRule3 3 R ∧ (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) := by
  refine ⟨by decide, ⟨0, 0, 1, 0, by decide⟩,
    fun N hN R hR => isSuperCongruenceOn_trivial_addRule3 N hN R hR, ?_⟩
  rw [addRule3_eq]
  exact exists_nontrivial_superCongruenceOn_affineRule3 1 1 0 0 1 le_rfl

end ECA

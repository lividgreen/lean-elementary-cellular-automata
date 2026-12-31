module

public import ECA.CoarseGrainingLevel
public import ECA.Doubling
public import ECA.EndRegionClosure
public import ECA.Growth
public import ECA.PermutiveWidth
public import ECA.PersistentWordCount

/-!
# Congruences of the supercell rule at a rule permutive at its right end

Israeli and Goldenfeld's coarse-graining of an elementary cellular automaton groups `N` cells into
a supercell, and a coarse-graining is a congruence of the supercell rule. Reflecting the line
exchanges the two ends: the supercell rule of the mirror rule `LocalRule.mirrorRule f` is the
supercell rule of `f` read on the reflected rows in the opposite order, so the congruences of the
one are the reflected congruences of the other. At a rule permutive at its right end
(`LocalRule.RightPermutive`) whose quadratic term `f 0 0 0 + f 1 0 0 ≠ f 0 1 0 + f 1 1 0` is
nonzero, such as rule `86`, the supercell rule has therefore no congruence but the equality and the
relation joining all rows. The rules of Wolfram numbers `30`, `45`, `75`, `86`, `89`, `101`,
`106`, `120`, `135`, `149`, `154`, `166`, `169`, `180`, `210` and `225` are exactly the radius-one
rules permutive at one end with a nonzero quadratic term, and each of them has only the two trivial
congruences at every supercell size.

## Main results

* `ECA.LocalRule.superRule_mirrorRule` — the supercell rule of the mirror rule is the supercell
  rule on the reflected rows in the opposite order.
* `ECA.LocalRule.isSuperCongruence_mirrorRule` — the congruences of the supercell rule of the
  mirror rule are the reflected congruences.
* `ECA.LocalRule.isSuperCongruence_trivial_of_rightPermutive` — at a rule permutive at its right
  end with a nonzero quadratic term, every congruence of the supercell rule is the equality or the
  relation joining all rows.
* `ECA.LocalRule.projection_injective_or_const_of_rightPermutive` — a projection that a coarse
  rule commutes with is injective or constant.
* `ECA.LocalRule.isSuperCongruence_trivial_of_rightPermutive_nonvacuous` — rule `86` meets the
  hypotheses.
* `ECA.permutive_quadratic_wolframRule_iff` — the sixteen Wolfram numbers.
* `ECA.isSuperCongruence_trivial_wolframRule` and
  `ECA.projection_injective_or_const_wolframRule` — the two conclusions at each of the sixteen
  rules.
-/

@[expose] public section

namespace ECA

open LocalRule

private theorem superConfiguration_rev (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2) (i : ℤ) (h0 : 0 ≤ i)
    (h1 : i < 3 * (N : ℤ)) :
    superConfiguration N x₁ x₂ x₃ (3 * N - 1 - i) =
      superConfiguration N (x₃ ∘ Fin.rev) (x₂ ∘ Fin.rev) (x₁ ∘ Fin.rev) i := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
  have e : (3 * (N : ℤ) - 1 - n) = ((3 * N - 1 - n : ℕ) : ℤ) := by omega
  rw [e]
  unfold superConfiguration
  simp only [Int.toNat_natCast]
  split_ifs <;> first | omega | (simp only [Function.comp]; congr 1; ext; simp [Fin.val_rev]; omega)

/-- **The reflection of the supercell rule.** The supercell rule of the mirror rule, read at a cell,
is the supercell rule of the rule on the reflected rows in the opposite order, read at the
reflected cell. -/
theorem LocalRule.superRule_mirrorRule (f : LocalRule) (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2)
    (j : Fin N) :
    f.mirrorRule.superRule N x₁ x₂ x₃ j =
      f.superRule N (x₃ ∘ Fin.rev) (x₂ ∘ Fin.rev) (x₁ ∘ Fin.rev) (Fin.rev j) := by
  have hj := j.isLt
  have hr : (((Fin.rev j : Fin N) : ℕ) : ℤ) = (N : ℤ) - 1 - (j : ℕ) := by
    have := Fin.val_rev j
    omega
  rw [LocalRule.superRule_eq_iterate f N (x₃ ∘ Fin.rev) (x₂ ∘ Fin.rev) (x₁ ∘ Fin.rev)
    (fun i => superConfiguration N x₁ x₂ x₃ (3 * N - 1 - i))
    (fun i h0 h1 => superConfiguration_rev N x₁ x₂ x₃ i h0 h1) (Fin.rev j)]
  unfold LocalRule.superRule
  rw [LocalRule.lineRule_mirrorRule_iterate]
  have := congrFun (LocalRule.lineRule_iterate_shift f N
    (fun m => superConfiguration N x₁ x₂ x₃ (-m)) (1 - 3 * N)) ((N : ℤ) + (Fin.rev j : Fin N))
  have e1 : (fun m : ℤ => superConfiguration N x₁ x₂ x₃ (-(m + (1 - 3 * (N : ℤ))))) =
      fun i => superConfiguration N x₁ x₂ x₃ (3 * N - 1 - i) := by
    funext m
    rw [show -(m + (1 - 3 * (N : ℤ))) = 3 * N - 1 - m by ring]
  simp only [e1] at this
  rw [this, hr]
  beta_reduce
  rw [show -((N : ℤ) + (j : ℕ)) = N + (N - 1 - (j : ℕ)) + (1 - 3 * N) by ring]

private theorem rev_comp_rev {N : ℕ} (x : Fin N → ZMod 2) : (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext j
  simp

private theorem superRule_comp_rev (f : LocalRule) (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2) :
    f.superRule N x₁ x₂ x₃ ∘ Fin.rev =
      f.mirrorRule.superRule N (x₃ ∘ Fin.rev) (x₂ ∘ Fin.rev) (x₁ ∘ Fin.rev) := by
  funext j
  have := LocalRule.superRule_mirrorRule f N (x₃ ∘ Fin.rev) (x₂ ∘ Fin.rev) (x₁ ∘ Fin.rev) j
  simp only [rev_comp_rev] at this
  exact this.symm

/-- **Congruences transport along the reflection.** A relation is a congruence of the supercell
rule of the mirror rule exactly when its reflection is a congruence of the supercell rule. -/
theorem LocalRule.isSuperCongruence_mirrorRule (f : LocalRule) (N : ℕ)
    (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop) :
    f.mirrorRule.IsSuperCongruence N R ↔
      f.IsSuperCongruence N (fun x y => R (x ∘ Fin.rev) (y ∘ Fin.rev)) := by
  have M : ∀ x₁ x₂ x₃ : Fin N → ZMod 2, f.mirrorRule.superRule N x₁ x₂ x₃ =
      f.superRule N (x₃ ∘ Fin.rev) (x₂ ∘ Fin.rev) (x₁ ∘ Fin.rev) ∘ Fin.rev := fun x₁ x₂ x₃ => by
    funext j
    exact LocalRule.superRule_mirrorRule f N x₁ x₂ x₃ j
  constructor
  · rintro ⟨⟨hr, hs, ht⟩, hres⟩
    refine ⟨⟨fun x => hr _, fun h => hs h, fun h h' => ht h h'⟩, ?_⟩
    intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
    show R (f.superRule N x₁ x₂ x₃ ∘ Fin.rev) (f.superRule N y₁ y₂ y₃ ∘ Fin.rev)
    rw [superRule_comp_rev, superRule_comp_rev]
    exact hres _ _ _ _ _ _ h₃ h₂ h₁
  · rintro ⟨⟨hr, hs, ht⟩, hres⟩
    have up : ∀ x y, R x y → R ((x ∘ Fin.rev) ∘ Fin.rev) ((y ∘ Fin.rev) ∘ Fin.rev) := by
      intro x y h
      rwa [rev_comp_rev, rev_comp_rev]
    refine ⟨⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩, ?_⟩
    · have h0 : R ((x ∘ Fin.rev) ∘ Fin.rev) ((x ∘ Fin.rev) ∘ Fin.rev) := hr _
      rwa [rev_comp_rev] at h0
    · have h1 : R ((y ∘ Fin.rev) ∘ Fin.rev) ((x ∘ Fin.rev) ∘ Fin.rev) := hs (up x y h)
      rwa [rev_comp_rev, rev_comp_rev] at h1
    · have h1 : R ((x ∘ Fin.rev) ∘ Fin.rev) ((z ∘ Fin.rev) ∘ Fin.rev) :=
        ht (up x y h) (up y z h')
      rwa [rev_comp_rev, rev_comp_rev] at h1
    · intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃
      have h4 : R (f.superRule N (x₃ ∘ Fin.rev) (x₂ ∘ Fin.rev) (x₁ ∘ Fin.rev) ∘ Fin.rev)
          (f.superRule N (y₃ ∘ Fin.rev) (y₂ ∘ Fin.rev) (y₁ ∘ Fin.rev) ∘ Fin.rev) :=
        hres _ _ _ _ _ _ (up _ _ h₃) (up _ _ h₂) (up _ _ h₁)
      rw [M, M]
      exact h4

/-- **Congruences of the supercell rule are trivial at the right end.** At a rule permutive at its
right end whose quadratic term `f 0 0 0 + f 1 0 0 ≠ f 0 1 0 + f 1 1 0` is nonzero, every congruence
of the supercell rule is the equality or the relation joining all rows. -/
theorem LocalRule.isSuperCongruence_trivial_of_rightPermutive (f : LocalRule)
    (hf : f.RightPermutive) (hq : f 0 0 0 + f 1 0 0 ≠ f 0 1 0 + f 1 1 0) (N : ℕ)
    (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop) (hR : f.IsSuperCongruence N R) :
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y) := by
  have hR' : f.mirrorRule.IsSuperCongruence N (fun x y => R (x ∘ Fin.rev) (y ∘ Fin.rev)) := by
    rw [LocalRule.isSuperCongruence_mirrorRule]
    simpa only [rev_comp_rev] using hR
  have hf' : f.mirrorRule.LeftPermutive := fun b c => hf c b
  rcases LocalRule.isSuperCongruence_trivial_of_leftPermutive f.mirrorRule hf' hq N _ hR' with
    h | h
  · refine Or.inl fun x y hxy => ?_
    have h1 : R ((x ∘ Fin.rev) ∘ Fin.rev) ((y ∘ Fin.rev) ∘ Fin.rev) := by
      rwa [rev_comp_rev, rev_comp_rev]
    have h2 := h _ _ h1
    have h3 : (x ∘ Fin.rev) ∘ Fin.rev = (y ∘ Fin.rev) ∘ Fin.rev := by rw [h2]
    rwa [rev_comp_rev, rev_comp_rev] at h3
  · refine Or.inr fun x y => ?_
    have h1 := h (x ∘ Fin.rev) (y ∘ Fin.rev)
    rwa [rev_comp_rev, rev_comp_rev] at h1

/-- **Coarse-grainings of the supercell rule are trivial at the right end.** At such a rule, a
projection of the rows of `N` cells that a coarse rule commutes with is injective or constant. -/
theorem LocalRule.projection_injective_or_const_of_rightPermutive (f : LocalRule)
    (hf : f.RightPermutive) (hq : f 0 0 0 + f 1 0 0 ≠ f 0 1 0 + f 1 1 0) (N : ℕ) {β : Type*}
    (P : (Fin N → ZMod 2) → β) (g : β → β → β → β)
    (h : ∀ x₁ x₂ x₃, P (f.superRule N x₁ x₂ x₃) = g (P x₁) (P x₂) (P x₃)) :
    Function.Injective P ∨ (∀ x y, P x = P y) := by
  rcases LocalRule.isSuperCongruence_trivial_of_rightPermutive f hf hq N (fun x y => P x = P y)
      (LocalRule.isSuperCongruence_of_projection f N P g h) with h1 | h1
  · exact Or.inl fun x y hxy => h1 x y hxy
  · exact Or.inr h1

/-- Rule `86` meets both hypotheses, and its supercell rule has the equality as a congruence at
every `N`, so the conclusion is not vacuous. -/
theorem LocalRule.isSuperCongruence_trivial_of_rightPermutive_nonvacuous :
    f86.RightPermutive ∧ f86 0 0 0 + f86 1 0 0 ≠ f86 0 1 0 + f86 1 1 0 ∧
      ∀ N, f86.IsSuperCongruence N (fun x y => x = y) :=
  ⟨by decide, by decide, fun N => isSuperCongruence_eq f86 N⟩

/-- **The sixteen rules.** Of the Wolfram numbers below `256`, those whose rule is permutive at its
left end with `f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1`, or permutive at its right end with
`f 0 0 0 + f 1 0 0 ≠ f 0 1 0 + f 1 1 0`, are exactly `30`, `45`, `75`, `86`, `89`, `101`, `106`,
`120`, `135`, `149`, `154`, `166`, `169`, `180`, `210` and `225`. -/
theorem permutive_quadratic_wolframRule_iff (n : ℕ) (hn : n < 256) :
    (((wolframRule n).LeftPermutive ∧
        wolframRule n 0 0 0 + wolframRule n 0 0 1 ≠ wolframRule n 0 1 0 + wolframRule n 0 1 1) ∨
      ((wolframRule n).RightPermutive ∧
        wolframRule n 0 0 0 + wolframRule n 1 0 0 ≠ wolframRule n 0 1 0 + wolframRule n 1 1 0)) ↔
      n ∈ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
        Finset ℕ) := by
  have key : ∀ m : Fin 256,
      (((wolframRule m).LeftPermutive ∧
        wolframRule m 0 0 0 + wolframRule m 0 0 1 ≠ wolframRule m 0 1 0 + wolframRule m 0 1 1) ∨
      ((wolframRule m).RightPermutive ∧
        wolframRule m 0 0 0 + wolframRule m 1 0 0 ≠ wolframRule m 0 1 0 + wolframRule m 1 1 0)) ↔
      (m : ℕ) ∈ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
        Finset ℕ) := by
    decide +kernel
  exact key ⟨n, hn⟩

/-- **The supercell rule has only the two trivial congruences at the sixteen rules.** At each of
the Wolfram numbers of `permutive_quadratic_wolframRule_iff`, at every supercell size, every
congruence of the supercell rule is the equality or the relation joining all rows. -/
theorem isSuperCongruence_trivial_wolframRule (n : ℕ)
    (hn : n ∈ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
      Finset ℕ))
    (N : ℕ) (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop)
    (hR : (wolframRule n).IsSuperCongruence N R) :
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y) := by
  have hlt : n < 256 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  rcases (permutive_quadratic_wolframRule_iff n hlt).2 hn with h | h
  · exact LocalRule.isSuperCongruence_trivial_of_leftPermutive _ h.1 h.2 N R hR
  · exact LocalRule.isSuperCongruence_trivial_of_rightPermutive _ h.1 h.2 N R hR

/-- **Coarse-grainings are trivial at the sixteen rules.** At each of the Wolfram numbers of
`permutive_quadratic_wolframRule_iff`, a projection of the rows of `N` cells that a coarse rule
commutes with is injective or constant. -/
theorem projection_injective_or_const_wolframRule (n : ℕ)
    (hn : n ∈ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
      Finset ℕ))
    (N : ℕ) {β : Type*} (P : (Fin N → ZMod 2) → β) (g : β → β → β → β)
    (h : ∀ x₁ x₂ x₃, P ((wolframRule n).superRule N x₁ x₂ x₃) = g (P x₁) (P x₂) (P x₃)) :
    Function.Injective P ∨ (∀ x y, P x = P y) := by
  have hlt : n < 256 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  rcases (permutive_quadratic_wolframRule_iff n hlt).2 hn with h' | h'
  · exact LocalRule.projection_injective_or_const_of_leftPermutive _ h'.1 h'.2 N P g h
  · exact LocalRule.projection_injective_or_const_of_rightPermutive _ h'.1 h'.2 N P g h

end ECA

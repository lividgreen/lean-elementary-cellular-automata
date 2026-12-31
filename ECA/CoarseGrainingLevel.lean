module

public import ECA.CoarseGrainingPermutive
public import Mathlib.Data.Set.Finite.List

/-!
# Congruences of the supercell rule at a rule permutive at its left end

Israeli and Goldenfeld's coarse-graining of an elementary cellular automaton groups `N` cells into a
supercell; a coarse-graining is a projection of the rows of `N` cells that the supercell rule
respects, and its kernel is a congruence of that rule. This module proves that at a rule permutive
at its left end (`LocalRule.LeftPermutive`) whose quadratic term
`f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1` is nonzero, such as rule `30` or rule `120`, the supercell
rule has no congruence but the equality and the relation joining all rows.

The first slot of the supercell rule, read on lists of cells, is `LocalRule.slotMap`: the row
followed by the cells of the other two rows, read by the cone of `N` steps. At the rule at hand it
is a bijection of the rows of a given length, built up cell by cell from the last: the relations it
respects at every environment are the agreements of the last `k` cells. A second environment
changes the last cell but one of the image exactly at one colour of the last cell, which rules out
every agreement but the two extreme ones.

## Main results

* `ECA.LocalRule.ofFn_superRule_eq_slotMap` — the supercell rule is the first-slot map of the
  other two rows.
* `ECA.LocalRule.slotMap_injective` — the first-slot map is injective on the rows of a given
  length.
* `ECA.LocalRule.leftSlotRelationsAreLevel_of_leftPermutive` — the equivalence relations that the
  first-slot maps respect are the agreements of the last cells.
* `ECA.LocalRule.isSuperCongruence_trivial_of_leftPermutive` — every congruence of the supercell
  rule is the equality or the relation joining all rows.
* `ECA.LocalRule.projection_injective_or_const_of_leftPermutive` — a projection that a coarse rule
  commutes with is injective or constant.
* `ECA.LocalRule.isSuperCongruence_trivial_of_leftPermutive_nonvacuous` — rule `30` meets the
  hypotheses.
* `ECA.LocalRule.exists_nontrivial_superCongruence_rule90` — the guard: the affine rule `90`, whose
  quadratic term is zero, has the parity of the row as a congruence at two cells.

## Scope

The theorems are sufficient conditions on the rule. Whether a rule outside the class has a
non-trivial congruence is not stated here beyond the guard.
-/

@[expose] public section

namespace ECA

namespace LocalRule

/-- The first-slot map read on finite rows: the row `x` of cells, followed by the environment `E`
of the cells to its right, is read by the cone of `t` steps of the rule. Cell `c` of the result is
`rowTop` of the `2 t + 1` cells of `x ++ E` starting at cell `c`. -/
def slotMap (f : LocalRule) (t : ℕ) (E : List (ZMod 2)) : List (ZMod 2) → List (ZMod 2)
  | [] => []
  | a :: x => rowTop f t (((a :: x) ++ E).take (2 * t + 1)) :: slotMap f t E x

@[simp] private theorem slotMap_nil (f : LocalRule) (t : ℕ) (E : List (ZMod 2)) :
    slotMap f t E [] = [] := rfl

private theorem slotMap_cons (f : LocalRule) (t : ℕ) (E : List (ZMod 2)) (a : ZMod 2)
    (x : List (ZMod 2)) :
    slotMap f t E (a :: x) = rowTop f t (((a :: x) ++ E).take (2 * t + 1)) :: slotMap f t E x :=
  rfl

@[simp] private theorem slotMap_length (f : LocalRule) (t : ℕ) (E x : List (ZMod 2)) :
    (slotMap f t E x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [slotMap_cons, ih]

private theorem slotMap_getElem (f : LocalRule) (t : ℕ) (E x : List (ZMod 2)) (c : ℕ)
    (hc : c < (slotMap f t E x).length) :
    (slotMap f t E x)[c] = rowTop f t (((x ++ E).drop c).take (2 * t + 1)) := by
  induction x generalizing c with
  | nil => simp at hc
  | cons a x ih =>
    cases c with
    | zero => simp [slotMap_cons]
    | succ c =>
      have hc' : c < (slotMap f t E x).length := by simpa using hc
      simp only [slotMap_cons, List.getElem_cons_succ, ih c hc', List.cons_append,
        List.drop_succ_cons]

/-- The supercell rule is the first-slot map of the other two rows. -/
theorem ofFn_superRule_eq_slotMap (f : LocalRule) (N : ℕ) (x x₂ x₃ : Fin N → ZMod 2) :
    List.ofFn (f.superRule N x x₂ x₃) =
      slotMap f N (List.ofFn x₂ ++ List.ofFn x₃) (List.ofFn x) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    rw [slotMap_getElem, List.getElem_ofFn, superRule_eq_rowTop, List.append_assoc]

/-- The first-slot map of a row followed by a row: the second row is part of the environment of
the first. -/
theorem slotMap_append (f : LocalRule) (t : ℕ) (E x s : List (ZMod 2)) :
    slotMap f t E (x ++ s) = slotMap f t (s ++ E) x ++ slotMap f t E s := by
  induction x with
  | nil => simp
  | cons a x ih => simp [slotMap_cons, ih, List.append_assoc]

/-- The cell shift that a single cell receives from the environment `E`. -/
def cellShift (f : LocalRule) (t : ℕ) (E : List (ZMod 2)) : ZMod 2 :=
  rowTop f t (0 :: E.take (2 * t))

private theorem slotMap_single {f : LocalRule} (hf : f.LeftPermutive) (t : ℕ) (E : List (ZMod 2))
    (hE : 2 * t ≤ E.length) (σ : ZMod 2) :
    slotMap f t E [σ] = [σ + cellShift f t E] := by
  have h1 : (([σ] : List (ZMod 2)) ++ E).take (2 * t + 1) = σ :: E.take (2 * t) := by
    simp [List.take_succ_cons]
  simp only [slotMap_cons, slotMap_nil, h1, cellShift]
  rw [hf.rowTop_cons t σ _ (by simp; omega)]

/-- The first-slot map of a row followed by one cell. -/
theorem slotMap_snoc {f : LocalRule} (hf : f.LeftPermutive) (t : ℕ) (E x : List (ZMod 2))
    (hE : 2 * t ≤ E.length) (σ : ZMod 2) :
    slotMap f t E (x ++ [σ]) = slotMap f t (σ :: E) x ++ [σ + cellShift f t E] := by
  rw [slotMap_append, slotMap_single hf t E hE]
  rfl

/-- A row of one cell or more is a row followed by a cell. -/
private theorem exists_snoc {x : List (ZMod 2)} {n : ℕ} (h : x.length = n + 1) :
    ∃ x' σ, x = x' ++ [σ] ∧ x'.length = n := by
  rcases List.eq_nil_or_concat x with rfl | ⟨x', σ, rfl⟩
  · simp at h
  · exact ⟨x', σ, (List.concat_eq_append ..).symm ▸ rfl, by simpa using h⟩

/-- At a rule permutive at its left end, the first-slot map is injective on the rows of a given
length, whenever the environment is long enough. -/
theorem slotMap_injective {f : LocalRule} (hf : f.LeftPermutive) (t : ℕ) :
    ∀ (n : ℕ) (E x y : List (ZMod 2)), 2 * t ≤ E.length → x.length = n → y.length = n →
      slotMap f t E x = slotMap f t E y → x = y := by
  intro n
  induction n with
  | zero =>
    intro E x y _ hx hy _
    rw [List.length_eq_zero_iff.1 hx, List.length_eq_zero_iff.1 hy]
  | succ n ih =>
    intro E x y hE hx hy h
    obtain ⟨x', σ, rfl, hx'⟩ := exists_snoc hx
    obtain ⟨y', τ, rfl, hy'⟩ := exists_snoc hy
    rw [slotMap_snoc hf t E _ hE, slotMap_snoc hf t E _ hE] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hx', hy'])
    have hστ : σ = τ := by
      have := List.singleton_inj.1 h2
      exact add_right_cancel this
    subst hστ
    rw [ih (σ :: E) x' y' (by simp; omega) hx' hy' h1]

private theorem rows_surj {f : LocalRule} (hf : f.LeftPermutive) (t n : ℕ) (E : List (ZMod 2))
    (hE : 2 * t ≤ E.length) {a : List (ZMod 2)} (ha : a.length = n) :
    ∃ z, z.length = n ∧ slotMap f t E z = a := by
  have hfin : {l : List (ZMod 2) | l.length = n}.Finite := List.finite_length_eq _ n
  have hm : Set.MapsTo (slotMap f t E) {l : List (ZMod 2) | l.length = n}
      {l : List (ZMod 2) | l.length = n} := fun l hl => by simpa using hl
  have hi : Set.InjOn (slotMap f t E) {l : List (ZMod 2) | l.length = n} :=
    fun x hx y hy h => slotMap_injective hf t n E x y hE hx hy h
  exact ((hfin.injOn_iff_bijOn_of_mapsTo hm).1 hi).surjOn ha

/-- The relations on rows of `n` cells that are equivalence relations. -/
private def IsRel (n : ℕ) (R : List (ZMod 2) → List (ZMod 2) → Prop) : Prop :=
  (∀ x y, R x y → x.length = n ∧ y.length = n) ∧ (∀ x, x.length = n → R x x) ∧
    (∀ x y, R x y → R y x) ∧ (∀ x y z, R x y → R y z → R x z)

/-- The relations the first-slot maps with environments of `L` cells respect. -/
private def Inv (f : LocalRule) (t L : ℕ) (R : List (ZMod 2) → List (ZMod 2) → Prop) : Prop :=
  ∀ E : List (ZMod 2), E.length = L → ∀ x y, R x y → R (slotMap f t E x) (slotMap f t E y)

/-- Back-invariance: a relation on a finite set of rows that a bijection respects is respected by
its inverse. -/
private theorem back_inv {f : LocalRule} (hf : f.LeftPermutive) {t L n : ℕ} (hL : 2 * t ≤ L)
    {R : List (ZMod 2) → List (ZMod 2) → Prop} (hR : IsRel n R) (hI : Inv f t L R)
    {E : List (ZMod 2)} (hE : E.length = L) {x y : List (ZMod 2)} (hx : x.length = n)
    (hy : y.length = n) (h : R (slotMap f t E x) (slotMap f t E y)) : R x y := by
  let P : Set (List (ZMod 2) × List (ZMod 2)) := {p | R p.1 p.2}
  let ψ : List (ZMod 2) × List (ZMod 2) → List (ZMod 2) × List (ZMod 2) :=
    fun p => (slotMap f t E p.1, slotMap f t E p.2)
  have hfin : P.Finite := by
    refine ((List.finite_length_eq (ZMod 2) n).prod (List.finite_length_eq (ZMod 2) n)).subset ?_
    intro p hp
    exact hR.1 p.1 p.2 hp
  have hm : Set.MapsTo ψ P P := fun p hp => hI E hE p.1 p.2 hp
  have hi : Set.InjOn ψ P := by
    intro p hp q hq hpq
    have h1 := hR.1 _ _ hp
    have h2 := hR.1 _ _ hq
    have e1 := slotMap_injective hf t n E p.1 q.1 (by omega) h1.1 h2.1 (congrArg Prod.fst hpq)
    have e2 := slotMap_injective hf t n E p.2 q.2 (by omega) h1.2 h2.2 (congrArg Prod.snd hpq)
    exact Prod.ext e1 e2
  have hs := ((hfin.injOn_iff_bijOn_of_mapsTo hm).1 hi).surjOn
  obtain ⟨p, hp, hpe⟩ := hs (show (slotMap f t E x, slotMap f t E y) ∈ P from h)
  have h1 := hR.1 _ _ hp
  have e1 := slotMap_injective hf t n E p.1 x (by omega) h1.1 hx (congrArg Prod.fst hpe)
  have e2 := slotMap_injective hf t n E p.2 y (by omega) h1.2 hy (congrArg Prod.snd hpe)
  have hp' : R p.1 p.2 := hp
  rwa [e1, e2] at hp'

/-- Rows that agree on their last `k` cells. -/
private def Agree (k : ℕ) (x y : List (ZMod 2)) : Prop :=
  x.drop (x.length - k) = y.drop (y.length - k)

/-- The slot map is local: the cells of `x` read only the first `2 t` cells of the environment. -/
private theorem slotMap_congr_env (f : LocalRule) (t : ℕ) {F F' : List (ZMod 2)}
    (h : F.take (2 * t) = F'.take (2 * t)) (x : List (ZMod 2)) :
    slotMap f t F x = slotMap f t F' x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [slotMap_cons, slotMap_cons, ih]
    congr 2
    have key : ∀ m, F.take m = F'.take m → ∀ x : List (ZMod 2),
        (x ++ F).take m = (x ++ F').take m := by
      intro m hm x
      rw [List.take_append, List.take_append]
      congr 1
      have := congrArg (List.take (m - x.length)) hm
      rwa [List.take_take, List.take_take, min_eq_left (by omega)] at this
    rw [List.cons_append, List.cons_append, List.take_succ_cons, List.take_succ_cons,
      key (2 * t) h x]

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private theorem z2_two (a b : ZMod 2) : b = a ∨ b = a + 1 := by revert a b; decide

private theorem z2_ne (a : ZMod 2) : a ≠ a + 1 := by revert a; decide

private theorem z2_inv (a : ZMod 2) : a + 1 + 1 = a := by revert a; decide

/-- A row whose first-slot image ends in the cell `σ` is a row followed by a cell. -/
private theorem snoc_decomp {f : LocalRule} (hf : f.LeftPermutive) {t : ℕ} {E : List (ZMod 2)}
    (hE : 2 * t ≤ E.length) {z a : List (ZMod 2)} {σ : ZMod 2}
    (h : slotMap f t E z = a ++ [σ]) :
    ∃ z' ζ, z = z' ++ [ζ] ∧ slotMap f t (ζ :: E) z' = a ∧ σ = ζ + cellShift f t E := by
  have hl : z.length = a.length + 1 := by
    have := congrArg List.length h
    simpa using this
  obtain ⟨z', ζ, rfl, hz'⟩ := exists_snoc hl
  rw [slotMap_snoc hf t E z' hE] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hz'])
  exact ⟨z', ζ, rfl, h1, (List.singleton_inj.1 h2).symm⟩

/-- A row whose first-slot image ends in two cells. -/
private theorem snoc2_decomp {f : LocalRule} (hf : f.LeftPermutive) {t : ℕ} {E : List (ZMod 2)}
    (hE : 2 * t ≤ E.length) {z a : List (ZMod 2)} {α σ : ZMod 2}
    (h : slotMap f t E z = a ++ [α, σ]) :
    ∃ z' ζ₂ ζ₁, z = z' ++ [ζ₂, ζ₁] ∧ slotMap f t (ζ₂ :: ζ₁ :: E) z' = a ∧
      α = ζ₂ + cellShift f t (ζ₁ :: E) ∧ σ = ζ₁ + cellShift f t E := by
  have h' : slotMap f t E z = (a ++ [α]) ++ [σ] := by rw [h]; simp
  obtain ⟨w, ζ₁, rfl, h1, h2⟩ := snoc_decomp hf hE h'
  obtain ⟨z', ζ₂, rfl, h3, h4⟩ := snoc_decomp hf (by simp; omega) h1
  exact ⟨z', ζ₂, ζ₁, by simp, h3, h4, h2⟩

/-- The environments of the last-cell flip: the first-slot maps at the two environments agree
except that the last cell of the image is flipped. -/
private theorem env_flip {f : LocalRule} (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) {t : ℕ} (ht : 1 ≤ t) {L : ℕ} (hL : 2 * t ≤ L) :
    ∃ E E' : List (ZMod 2), E.length = L ∧ E'.length = L ∧
      ∀ (z a : List (ZMod 2)) (σ : ZMod 2), slotMap f t E z = a ++ [σ] →
        slotMap f t E' z = a ++ [σ + 1] := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨β, hβ⟩ := exists_middle hq
  obtain ⟨u, hul, hu⟩ := hf.exists_edge hβ s
  let pad : List (ZMod 2) := List.replicate (L - (2 * s + 2)) 0
  have hE : (u ++ 0 :: pad).length = L := by simp [pad, hul]; omega
  have hE' : (u ++ 1 :: pad).length = L := by simp [pad, hul]; omega
  have hcs : ∀ e : ZMod 2,
      cellShift f (s + 1) (u ++ e :: pad) = rowTop f (s + 1) (0 :: (u ++ [e])) := by
    intro e
    unfold cellShift
    congr 2
    rw [List.take_append, show 2 * (s + 1) - u.length = 1 by omega]
    simp [hul]
  have hshift : cellShift f (s + 1) (u ++ 1 :: pad) = cellShift f (s + 1) (u ++ 0 :: pad) + 1 := by
    rw [hcs, hcs]
    have := hu 0 0
    rw [show (0 : ZMod 2) + 1 = 1 by decide] at this
    exact zmod2_eq_add_one_of_ne this
  have hloc : ∀ (ζ : ZMod 2) (z' : List (ZMod 2)),
      slotMap f (s + 1) (ζ :: (u ++ 1 :: pad)) z' =
        slotMap f (s + 1) (ζ :: (u ++ 0 :: pad)) z' := by
    intro ζ z'
    apply slotMap_congr_env
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by ring, List.take_succ_cons, List.take_succ_cons,
      List.take_append, List.take_append]
    simp [hul]
  refine ⟨u ++ 0 :: pad, u ++ 1 :: pad, hE, hE', fun z a σ h => ?_⟩
  obtain ⟨z', ζ, rfl, h1, h2⟩ := snoc_decomp hf (by omega) h
  rw [slotMap_snoc hf _ _ _ (by omega), hloc, h1, hshift, h2]
  congr 1
  simp only [List.cons.injEq, and_true]
  ring

/-- The one-level edge: for every `s` a row `v` of `2 s` cells and a colour `ys` such that the top
cell of `p, y, v, e` of `2 (s + 1) + 1` cells changes with the last cell `e` exactly when the
second cell `y` is `ys`. -/
private theorem edge_one {f : LocalRule} (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) (s : ℕ) :
    ∃ v : List (ZMod 2), v.length = 2 * s ∧ ∃ ys : ZMod 2, ∀ p y e : ZMod 2,
      (rowTop f (s + 1) (p :: y :: (v ++ [e])) ≠ rowTop f (s + 1) (p :: y :: (v ++ [e + 1])) ↔
        y = ys) := by
  obtain ⟨β, hβ⟩ := exists_middle hq
  have key : ∀ y : ZMod 2, y ≠ β → f 0 y 0 = f 0 y 1 := by
    intro y hy
    rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases β with rfl | rfl
    · exact absurd rfl hy
    · have : ∀ a b c d : ZMod 2, c ≠ d → a + b ≠ c + d → a = b := by decide
      exact this _ _ _ _ hβ hq
    · have : ∀ a b c d : ZMod 2, a ≠ b → a + b ≠ c + d → c = d := by decide
      exact this _ _ _ _ hβ hq
    · exact absurd rfl hy
  induction s with
  | zero =>
    refine ⟨[], rfl, β, fun p y e => ?_⟩
    change f p y e ≠ f p y (e + 1) ↔ y = β
    rw [hf.apply_eq p y e, hf.apply_eq p y (e + 1)]
    constructor
    · intro h
      by_contra hne
      apply h
      have := key y hne
      rcases zmod2_cases e with rfl | rfl
      · rw [show (0 : ZMod 2) + 1 = 1 by decide, this]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, this]
    · rintro rfl h
      exact step_ne hβ e (add_left_cancel h)
  | succ s ih =>
    obtain ⟨v, hvl, ys, hv⟩ := ih
    obtain ⟨u, hul, hu⟩ := hf.exists_preimage v 0 β
    obtain ⟨a, b, rest, hw⟩ := exists_cons_cons u 0 β
    refine ⟨u ++ [0, β], by simp [hul, hvl]; ring, ys + f 0 a b, fun p y e => ?_⟩
    rw [rowTop_succ f (s + 1) (p :: y :: _), rowTop_succ f (s + 1) (p :: y :: _),
      rowStep_cons_cons_snoc f p y hw, rowStep_cons_cons_snoc f p y hw, hu]
    rw [zmod2_eq_add_one_of_ne (step_ne hβ e)]
    rw [hv (f p y a) (f y a b) (f 0 β e), hf.apply_eq y a b]
    exact (by decide : ∀ y c d : ZMod 2, y + c = d ↔ y = d + c) y _ _

private theorem slotMap_snoc2 {f : LocalRule} (hf : f.LeftPermutive) (t : ℕ)
    (E x : List (ZMod 2)) (hE : 2 * t ≤ E.length) (r₂ r₁ : ZMod 2) :
    slotMap f t E (x ++ [r₂, r₁]) =
      slotMap f t (r₂ :: r₁ :: E) x ++ [r₂ + cellShift f t (r₁ :: E), r₁ + cellShift f t E] := by
  have h : x ++ [r₂, r₁] = (x ++ [r₂]) ++ [r₁] := by simp
  rw [h, slotMap_snoc hf t E _ hE, slotMap_snoc hf t (r₁ :: E) _ (by simp; omega)]
  simp

/-- The environments of the second-level change: the first-slot maps at the two environments agree
except that the last cell of the image is changed by `c₀` and the last cell but one by one exactly
when the last cell is `ys`. -/
private theorem env_second {f : LocalRule} (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) {t : ℕ} (ht : 1 ≤ t) {L : ℕ} (hL : 2 * t ≤ L) :
    ∃ E E' : List (ZMod 2), E.length = L ∧ E'.length = L ∧ ∃ ys c₀ : ZMod 2,
      ∀ (z a : List (ZMod 2)) (α σ : ZMod 2), slotMap f t E z = a ++ [α, σ] →
        slotMap f t E' z = a ++ [α + (if σ = ys then 1 else 0), σ + c₀] := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨v, hvl, ys0, hv⟩ := edge_one hf hq s
  let pad : List (ZMod 2) := List.replicate (L - (2 * s + 2) + 1) 0
  have hE : (v ++ 0 :: pad).length = L := by simp [pad, hvl]; omega
  have hE' : (v ++ 1 :: pad).length = L := by simp [pad, hvl]; omega
  have hcs : ∀ (r e : ZMod 2), cellShift f (s + 1) (r :: (v ++ e :: pad)) =
      rowTop f (s + 1) (0 :: r :: (v ++ [e])) := by
    intro r e
    unfold cellShift
    congr 2
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by ring, List.take_succ_cons, List.take_append]
    simp [hvl]
  have hone : ∀ r : ZMod 2, r = ys0 → cellShift f (s + 1) (r :: (v ++ 1 :: pad)) =
      cellShift f (s + 1) (r :: (v ++ 0 :: pad)) + 1 := by
    intro r hr
    rw [hcs, hcs]
    have := (hv 0 r 0).2 hr
    rw [show (0 : ZMod 2) + 1 = 1 by decide] at this
    exact zmod2_eq_add_one_of_ne this
  have hzero : ∀ r : ZMod 2, r ≠ ys0 → cellShift f (s + 1) (r :: (v ++ 1 :: pad)) =
      cellShift f (s + 1) (r :: (v ++ 0 :: pad)) := by
    intro r hr
    rw [hcs, hcs]
    have := mt (hv 0 r 0).1 hr
    rw [show (0 : ZMod 2) + 1 = 1 by decide] at this
    exact not_not.1 this |>.symm
  have hloc : ∀ (r₂ r₁ : ZMod 2) (z' : List (ZMod 2)),
      slotMap f (s + 1) (r₂ :: r₁ :: (v ++ 1 :: pad)) z' =
        slotMap f (s + 1) (r₂ :: r₁ :: (v ++ 0 :: pad)) z' := by
    intro r₂ r₁ z'
    apply slotMap_congr_env
    rw [show 2 * (s + 1) = (2 * s) + 1 + 1 by ring, List.take_succ_cons, List.take_succ_cons,
      List.take_succ_cons, List.take_succ_cons]
    simp [hvl]
  have hlen : 2 * (s + 1) ≤ (v ++ 0 :: pad).length := by omega
  refine ⟨v ++ 0 :: pad, v ++ 1 :: pad, hE, hE', ys0 + cellShift f (s + 1) (v ++ 0 :: pad),
    cellShift f (s + 1) (v ++ 1 :: pad) + cellShift f (s + 1) (v ++ 0 :: pad),
    fun z a α σ h => ?_⟩
  obtain ⟨z', ζ₂, ζ₁, rfl, h1, h2, h3⟩ := snoc2_decomp hf hlen h
  rw [slotMap_snoc2 hf _ _ _ (by omega), hloc, h1]
  subst h2 h3
  have k1 : ∀ x y z : ZMod 2, x + y = x + z + (y + z) := by decide
  by_cases hζ : ζ₁ = ys0
  · have e1 := hone ζ₁ hζ
    have hc : ζ₁ + cellShift f (s + 1) (v ++ 0 :: pad) =
        ys0 + cellShift f (s + 1) (v ++ 0 :: pad) := by
      rw [hζ]
    have hite : (if ζ₁ + cellShift f (s + 1) (v ++ 0 :: pad) =
        ys0 + cellShift f (s + 1) (v ++ 0 :: pad) then (1 : ZMod 2) else 0) = 1 := by
      simp [hc]
    rw [hite, e1, ← add_assoc, k1 ζ₁ (cellShift f (s + 1) (v ++ 1 :: pad))
      (cellShift f (s + 1) (v ++ 0 :: pad))]
  · have hc : ¬ (ζ₁ + cellShift f (s + 1) (v ++ 0 :: pad) =
        ys0 + cellShift f (s + 1) (v ++ 0 :: pad)) := fun h => hζ (add_right_cancel h)
    have hite : (if ζ₁ + cellShift f (s + 1) (v ++ 0 :: pad) =
        ys0 + cellShift f (s + 1) (v ++ 0 :: pad) then (1 : ZMod 2) else 0) = 0 := by
      simp [hc]
    rw [hite, hzero ζ₁ hζ, add_zero, k1 ζ₁ (cellShift f (s + 1) (v ++ 1 :: pad))
      (cellShift f (s + 1) (v ++ 0 :: pad))]

/-- The last cells of the rows of a relation respected by the first-slot maps can be flipped. -/
private theorem rel_flip {f : LocalRule} (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) {t : ℕ} (ht : 1 ≤ t) {L : ℕ} (hL : 2 * t ≤ L)
    {n : ℕ} {R : List (ZMod 2) → List (ZMod 2) → Prop} (hR : IsRel n R) (hI : Inv f t L R)
    {x y : List (ZMod 2)} {ρ ρ' : ZMod 2} (h : R (x ++ [ρ]) (y ++ [ρ'])) :
    R (x ++ [ρ + 1]) (y ++ [ρ' + 1]) := by
  obtain ⟨E, E', hE, hE', hflip⟩ := env_flip hf hq ht hL
  have hl := hR.1 _ _ h
  obtain ⟨z, hz, hzφ⟩ := rows_surj hf t n E (by omega) hl.1
  obtain ⟨w, hw, hwφ⟩ := rows_surj hf t n E (by omega) hl.2
  have hzw : R z w := back_inv hf hL hR hI hE hz hw (by rw [hzφ, hwφ]; exact h)
  have := hI E' hE' z w hzw
  rwa [hflip z x ρ hzφ, hflip w y ρ' hwφ] at this

private theorem rel_flip_add {f : LocalRule} (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) {t : ℕ} (ht : 1 ≤ t) {L : ℕ} (hL : 2 * t ≤ L)
    {n : ℕ} {R : List (ZMod 2) → List (ZMod 2) → Prop} (hR : IsRel n R) (hI : Inv f t L R)
    {x y : List (ZMod 2)} {ρ ρ' : ZMod 2} (h : R (x ++ [ρ]) (y ++ [ρ'])) (c : ZMod 2) :
    R (x ++ [ρ + c]) (y ++ [ρ' + c]) := by
  rcases zmod2_cases c with rfl | rfl
  · simpa using h
  · exact rel_flip hf hq ht hL hR hI h

/-- The one cross pair: a relation respected by the first-slot maps that relates two rows with
different last cells relates a row to its last-but-one flip. -/
private theorem cross_flip {f : LocalRule} (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) {t : ℕ} (ht : 1 ≤ t) {L : ℕ} (hL : 2 * t ≤ L)
    {m : ℕ} {R : List (ZMod 2) → List (ZMod 2) → Prop} (hR : IsRel (m + 1 + 1) R)
    (hI : Inv f t L R) {a' b' : List (ZMod 2)} {α β σ : ZMod 2} (ha : a'.length = m)
    (hb : b'.length = m) (h : R (a' ++ [α, σ]) (b' ++ [β, σ + 1])) :
    ∃ (c : List (ZMod 2)) (ρ τ : ZMod 2), c.length = m ∧ R (c ++ [ρ, τ]) (c ++ [ρ + 1, τ]) := by
  obtain ⟨E, E', hE, hE', ys, c₀, hsec⟩ := env_second hf hq ht hL
  have hl := hR.1 _ _ h
  obtain ⟨z, hz, hzφ⟩ := rows_surj hf t _ E (by omega) hl.1
  obtain ⟨w, hw, hwφ⟩ := rows_surj hf t _ E (by omega) hl.2
  have hzw : R z w := back_inv hf hL hR hI hE hz hw (by rw [hzφ, hwφ]; exact h)
  have h2 := hI E' hE' z w hzw
  rw [hsec z a' α σ hzφ, hsec w b' β (σ + 1) hwφ] at h2
  have hflip : ∀ (d₁ d₂ : ZMod 2), R (a' ++ [α + d₁, σ + c₀]) (b' ++ [β + d₂, σ + 1 + c₀]) →
      R (a' ++ [α + d₁, σ]) (b' ++ [β + d₂, σ + 1]) := by
    intro d₁ d₂ h4
    have h5 := rel_flip_add hf hq ht hL hR hI (x := a' ++ [α + d₁]) (y := b' ++ [β + d₂])
      (by simpa using h4) c₀
    have k3 : ∀ a c : ZMod 2, a + c + c = a := by decide
    simpa [k3] using h5
  have hn : ∀ σ : ZMod 2, ¬ (σ + 1 = σ) := by decide
  have key : ∀ σ ys : ZMod 2, ¬ σ = ys → σ + 1 = ys := by decide
  by_cases hσ : σ = ys
  · have hσ' : ¬ σ + 1 = ys := by rw [← hσ]; exact hn σ
    have h3 := hflip 1 0 (by simpa [hσ, hσ'] using h2)
    refine ⟨a', α, σ, ha, ?_⟩
    exact hR.2.2.2 _ _ _ h (hR.2.2.1 _ _ (by simpa using h3))
  · have hσ' : σ + 1 = ys := key σ ys hσ
    have h3 := hflip 0 1 (by simpa [hσ, hσ'] using h2)
    refine ⟨b', β, σ + 1, hb, ?_⟩
    exact hR.2.2.2 _ _ _ (hR.2.2.1 _ _ h) (by simpa using h3)

private theorem agree_zero (x y : List (ZMod 2)) : Agree 0 x y := by simp [Agree]

private theorem agree_snoc {x y : List (ZMod 2)} {σ σ' : ZMod 2} {k : ℕ}
    (hxy : x.length = y.length) (hk : k ≤ x.length) :
    Agree (k + 1) (x ++ [σ]) (y ++ [σ']) ↔ σ = σ' ∧ Agree k x y := by
  unfold Agree
  simp only [List.length_append, List.length_singleton]
  rw [show x.length + 1 - (k + 1) = x.length - k by omega,
    show y.length + 1 - (k + 1) = y.length - k by omega,
    List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨List.singleton_inj.1 h2, h1⟩
  · rintro ⟨rfl, h⟩
    rw [h]

/-- The relations on rows of `n` cells that are equivalence relations respected by the first-slot
maps at every environment of a length `L` of at least `2 t` cells, `t ≥ 1`, are the agreements of
the last `k` cells, for some `k ≤ n`. -/
private theorem level_induction {f : LocalRule} (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) {t : ℕ} (ht : 1 ≤ t) :
    ∀ (n L : ℕ) (R : List (ZMod 2) → List (ZMod 2) → Prop), 2 * t ≤ L → IsRel n R →
      Inv f t L R → ∃ k, k ≤ n ∧ ∀ x y, R x y ↔ (x.length = n ∧ y.length = n ∧ Agree k x y) := by
  intro n
  induction n with
  | zero =>
    intro L R hL hR hI
    refine ⟨0, le_rfl, fun x y => ⟨fun h => ⟨(hR.1 _ _ h).1, (hR.1 _ _ h).2, agree_zero _ _⟩, ?_⟩⟩
    rintro ⟨hx, hy, -⟩
    rw [List.length_eq_zero_iff.1 hx, List.length_eq_zero_iff.1 hy]
    exact hR.2.1 [] rfl
  | succ n ih =>
    intro L R hL hR hI
    have flipc : ∀ (c : ZMod 2) (x y : List (ZMod 2)) (ρ ρ' : ZMod 2),
        R (x ++ [ρ]) (y ++ [ρ']) → R (x ++ [ρ + c]) (y ++ [ρ' + c]) :=
      fun c x y ρ ρ' h => rel_flip_add hf hq ht hL hR hI h c
    let Rs : ZMod 2 → List (ZMod 2) → List (ZMod 2) → Prop := fun σ x y =>
      x.length = n ∧ y.length = n ∧ R (x ++ [σ]) (y ++ [σ])
    have hRs : ∀ σ, IsRel n (Rs σ) := by
      intro σ
      refine ⟨fun x y h => ⟨h.1, h.2.1⟩, fun x hx => ⟨hx, hx, hR.2.1 _ (by simp [hx])⟩,
        fun x y h => ⟨h.2.1, h.1, hR.2.2.1 _ _ h.2.2⟩,
        fun x y z h h' => ⟨h.1, h'.2.1, hR.2.2.2 _ _ _ h.2.2 h'.2.2⟩⟩
    have k2 : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    have hIs : ∀ σ, Inv f t (L + 1) (Rs σ) := by
      intro σ F hF x y hxy
      obtain ⟨hx, hy, hxy⟩ := hxy
      cases F with
      | nil => simp at hF
      | cons τ E =>
        have hE : E.length = L := by simpa using hF
        refine ⟨by simp [hx], by simp [hy], ?_⟩
        have h1 : R (x ++ [τ]) (y ++ [τ]) := by
          have := flipc (σ + τ) x y σ σ hxy
          rwa [k2] at this
        have h2 := hI E hE _ _ h1
        rw [slotMap_snoc hf t E x (by omega) τ, slotMap_snoc hf t E y (by omega) τ] at h2
        have h3 := flipc (τ + cellShift f t E + σ) _ _ _ _ h2
        rwa [k2] at h3
    have hEq : ∀ x y, Rs 0 x y ↔ Rs 1 x y := by
      intro x y
      constructor
      · rintro ⟨hx, hy, h⟩
        exact ⟨hx, hy, by simpa using flipc 1 _ _ _ _ h⟩
      · rintro ⟨hx, hy, h⟩
        refine ⟨hx, hy, ?_⟩
        have := flipc 1 _ _ _ _ h
        rwa [show (1 : ZMod 2) + 1 = 0 by decide] at this
    obtain ⟨k, hk, hkiff⟩ := ih (L + 1) (Rs 0) (by omega) (hRs 0) (hIs 0)
    have hkσ : ∀ σ x y, Rs σ x y ↔ (x.length = n ∧ y.length = n ∧ Agree k x y) := by
      intro σ x y
      rcases zmod2_cases σ with rfl | rfl
      · exact hkiff x y
      · rw [← hEq]; exact hkiff x y
    by_cases hcross : ∃ (a b : List (ZMod 2)) (σ : ZMod 2), a.length = n ∧ b.length = n ∧
        R (a ++ [σ]) (b ++ [σ + 1])
    · obtain ⟨a, b, σ, ha, hb, hab⟩ := hcross
      have hk0 : k = 0 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · omega
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          obtain ⟨a', α, rfl, ha'⟩ := exists_snoc ha
          obtain ⟨b', β, rfl, hb'⟩ := exists_snoc hb
          obtain ⟨c, ρ, τ, hc, hcr⟩ := cross_flip hf hq ht hL hR hI ha' hb' (by simpa using hab)
          have hag := ((hkσ τ (c ++ [ρ]) (c ++ [ρ + 1])).1
            ⟨by simp [hc], by simp [hc], by simpa using hcr⟩).2.2
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · exact hk0
          · exfalso
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have := ((agree_snoc (σ := ρ) (σ' := ρ + 1) (k := k') (by simp [hc])
              (by simp only [hc]; omega)).1 hag).1
            exact z2_ne ρ this
      subst hk0
      have hRtot : ∀ σ x y, x.length = n → y.length = n → R (x ++ [σ]) (y ++ [σ]) := by
        intro σ x y hx hy
        exact ((hkσ σ x y).2 ⟨hx, hy, agree_zero _ _⟩).2.2
      have T : ∀ x y τ, x.length = n → y.length = n → R (x ++ [τ]) (y ++ [τ + 1]) := by
        intro x y τ hx hy
        rcases z2_two σ τ with hτ | hτ
        · subst hτ
          exact hR.2.2.2 _ _ _ (hRtot _ x a hx ha) (hR.2.2.2 _ _ _ hab (hRtot _ b y hb hy))
        · subst hτ
          refine hR.2.2.2 _ _ _ (hRtot _ x b hx hb) (hR.2.2.2 _ _ _ (hR.2.2.1 _ _ hab) ?_)
          have := hRtot σ a y ha hy
          rwa [z2_inv]
      refine ⟨0, by omega, fun z w =>
        ⟨fun h => ⟨(hR.1 _ _ h).1, (hR.1 _ _ h).2, agree_zero _ _⟩, ?_⟩⟩
      rintro ⟨hz, hw, -⟩
      obtain ⟨x, τ, rfl, hx⟩ := exists_snoc hz
      obtain ⟨y, τ', rfl, hy⟩ := exists_snoc hw
      rcases z2_two τ τ' with hτ | hτ
      · subst hτ
        exact hR.2.2.2 _ _ _ (T x x τ' hx hx) (hR.2.2.1 _ _ (T y x τ' hy hx))
      · subst hτ
        exact T x y τ hx hy
    · refine ⟨k + 1, by omega, fun z w => ⟨fun h => ?_, ?_⟩⟩
      · have hl := hR.1 _ _ h
        obtain ⟨a, σ, rfl, ha⟩ := exists_snoc hl.1
        obtain ⟨b, σ', rfl, hb⟩ := exists_snoc hl.2
        have hσ : σ' = σ := by
          rcases z2_two σ σ' with hσ | hσ
          · exact hσ
          · exfalso
            exact hcross ⟨a, b, σ, ha, hb, by rwa [← hσ]⟩
        subst hσ
        have := (hkσ σ' a b).1 ⟨ha, hb, h⟩
        exact ⟨hl.1, hl.2, (agree_snoc (by omega) (by omega)).2 ⟨rfl, this.2.2⟩⟩
      · rintro ⟨hz, hw, hag⟩
        obtain ⟨a, σ, rfl, ha⟩ := exists_snoc hz
        obtain ⟨b, σ', rfl, hb⟩ := exists_snoc hw
        obtain ⟨rfl, hag'⟩ := (agree_snoc (by omega) (by omega)).1 hag
        exact ((hkσ σ a b).2 ⟨ha, hb, hag'⟩).2.2

private theorem exists_ofFn {N : ℕ} {l : List (ZMod 2)} (hl : l.length = N) :
    ∃ x : Fin N → ZMod 2, l = List.ofFn x := by
  subst hl
  exact ⟨l.get, (List.ofFn_get l).symm⟩

private theorem agree_ofFn {N k : ℕ} (hk : k ≤ N) (x y : Fin N → ZMod 2) :
    Agree k (List.ofFn x) (List.ofFn y) ↔ ∀ j : Fin N, N ≤ (j : ℕ) + k → x j = y j := by
  unfold Agree
  simp only [List.length_ofFn]
  constructor
  · intro h j hj
    have h1 := congrArg (fun l => l[(j : ℕ) - (N - k)]?) h
    simp only [List.getElem?_drop, List.getElem?_ofFn] at h1
    have e : N - k + ((j : ℕ) - (N - k)) = j := by omega
    simp only [e, j.isLt] at h1
    simpa using h1
  · intro h
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_drop, List.getElem_ofFn]
      simp only [List.length_drop, List.length_ofFn] at h1
      exact h ⟨N - k + i, by omega⟩ (by simp; omega)

/-- **Relations that the first-slot maps respect are agreements of the last cells.** At a rule
permutive at its left end whose quadratic term `f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1` is nonzero,
every equivalence relation on the rows of `N` cells that the supercell rule respects in its first
slot is the agreement of the last `k` cells, for some `k ≤ N`. -/
theorem leftSlotRelationsAreLevel_of_leftPermutive (f : LocalRule) (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) : f.LeftSlotRelationsAreLevel := by
  intro N R hR hinv
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, le_rfl, fun x y => ?_⟩
    have hxy : x = y := funext fun j => j.elim0
    subst hxy
    exact ⟨fun _ j _ => j.elim0, fun _ => hR.refl x⟩
  · let R' : List (ZMod 2) → List (ZMod 2) → Prop := fun l₁ l₂ =>
      ∃ x y : Fin N → ZMod 2, l₁ = List.ofFn x ∧ l₂ = List.ofFn y ∧ R x y
    have hR' : IsRel N R' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ _ ⟨x, y, rfl, rfl, -⟩
        simp
      · intro l hl
        obtain ⟨x, rfl⟩ := exists_ofFn hl
        exact ⟨x, x, rfl, rfl, hR.refl x⟩
      · rintro _ _ ⟨x, y, rfl, rfl, h⟩
        exact ⟨y, x, rfl, rfl, hR.symm h⟩
      · rintro _ _ _ ⟨x, y, rfl, rfl, h⟩ ⟨y', z, he, rfl, h'⟩
        cases List.ofFn_injective he
        exact ⟨x, z, rfl, rfl, hR.trans h h'⟩
    have hI' : Inv f N (2 * N) R' := by
      rintro E hE _ _ ⟨x, y, rfl, rfl, h⟩
      obtain ⟨x₂, h2⟩ := exists_ofFn (N := N) (l := E.take N) (by simp; omega)
      obtain ⟨x₃, h3⟩ := exists_ofFn (N := N) (l := E.drop N) (by simp; omega)
      have hE' : E = List.ofFn x₂ ++ List.ofFn x₃ := by
        rw [← h2, ← h3, List.take_append_drop]
      subst hE'
      exact ⟨f.superRule N x x₂ x₃, f.superRule N y x₂ x₃,
        ofFn_superRule_eq_slotMap f N x x₂ x₃ |>.symm,
        ofFn_superRule_eq_slotMap f N y x₂ x₃ |>.symm, hinv x y x₂ x₃ h⟩
    obtain ⟨k, hk, hiff⟩ := level_induction hf hq hN N (2 * N) R' (by omega) hR' hI'
    refine ⟨k, hk, fun x y => ?_⟩
    have h1 : R x y ↔ R' (List.ofFn x) (List.ofFn y) := by
      refine ⟨fun h => ⟨x, y, rfl, rfl, h⟩, ?_⟩
      rintro ⟨x', y', hx, hy, h⟩
      cases List.ofFn_injective hx
      cases List.ofFn_injective hy
      exact h
    rw [h1, hiff, agree_ofFn hk]
    simp

/-- **No non-trivial congruence of the supercell rule.** At a rule permutive at its left end whose
quadratic term `f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1` is nonzero, every congruence of the supercell
rule on the rows of `N` cells is the equality or the relation joining all rows. -/
theorem isSuperCongruence_trivial_of_leftPermutive (f : LocalRule) (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) (N : ℕ)
    (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop) (hR : f.IsSuperCongruence N R) :
    (∀ x y, R x y → x = y) ∨ (∀ x y, R x y) :=
  isSuperCongruence_trivial_of f (leftSlotRelationsAreLevel_of_leftPermutive f hf hq)
    (secondSlotSeesFirstCell_of_leftPermutive f hf hq) N R hR

/-- **Coarse-grainings of the supercell rule are trivial.** At such a rule, a projection of the rows
of `N` cells that a coarse rule commutes with is injective or constant. -/
theorem projection_injective_or_const_of_leftPermutive (f : LocalRule) (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) (N : ℕ) {β : Type*}
    (P : (Fin N → ZMod 2) → β) (g : β → β → β → β)
    (h : ∀ x₁ x₂ x₃, P (f.superRule N x₁ x₂ x₃) = g (P x₁) (P x₂) (P x₃)) :
    Function.Injective P ∨ (∀ x y, P x = P y) :=
  projection_injective_or_const_of f (leftSlotRelationsAreLevel_of_leftPermutive f hf hq)
    (secondSlotSeesFirstCell_of_leftPermutive f hf hq) N P g h

/-- Rule `30` meets both hypotheses, and its supercell rule has the equality as a congruence at
every `N`, so the conclusion is not vacuous. -/
theorem isSuperCongruence_trivial_of_leftPermutive_nonvacuous :
    f30.LeftPermutive ∧ f30 0 0 0 + f30 0 0 1 ≠ f30 0 1 0 + f30 0 1 1 ∧
      ∀ N, f30.IsSuperCongruence N (fun x y => x = y) :=
  ⟨secondSlotSeesFirstCell_of_leftPermutive_nonvacuous.1,
    secondSlotSeesFirstCell_of_leftPermutive_nonvacuous.2, fun N => isSuperCongruence_eq f30 N⟩

/-- **The guard**: the affine rule `90`, whose quadratic term is zero, has a congruence of its
supercell rule at two cells that is neither the equality nor the relation joining all rows: the
parity of the row. -/
theorem exists_nontrivial_superCongruence_rule90 :
    ∃ R : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) → Prop, f90.IsSuperCongruence 2 R ∧
      (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) := by
  have key : ∀ y₁ y₂ y₃ : Fin 2 → ZMod 2,
      f90.superRule 2 y₁ y₂ y₃ 0 + f90.superRule 2 y₁ y₂ y₃ 1 =
        (y₁ 0 + y₁ 1) + (y₃ 0 + y₃ 1) := by
    decide +kernel
  refine ⟨fun x y => x 0 + x 1 = y 0 + y 1,
    ⟨⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩, ?_⟩,
    ⟨fun _ => 0, fun _ => 1, by decide, by decide⟩,
    ⟨fun _ => 0, fun i : Fin 2 => ((i : ℕ) : ZMod 2), by decide⟩⟩
  intro x₁ x₂ x₃ y₁ y₂ y₃ h₁ _ h₃
  rw [key, key, h₁, h₃]

end LocalRule

end ECA

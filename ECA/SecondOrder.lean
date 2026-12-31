module

public import ECA.WolframSymmetries
public import ECA.ObservedColumn
public import ECA.ReproductionArrival

/-!
# The second-order elementary rules: which of them send every finite start apart
([RuleSpace] §5 Proposition 5.57)

The **second-order rule** of an elementary rule `f` is the reversible map
`(x, y) ↦ (y, F y + x)` on pairs of finite rows, `F` the step of `f`; the construction was
apparently first suggested by Fredkin around 1970 (Wolfram, *A New Kind of Science*, note on
p. 1018).

A start **flies apart** (`FliesApart`) when from some step on every row right of some cell is the
row before moved right by one cell, and every row left of it the row before moved left by one.

* `forall_fliesApart_iff` — at exactly five of the `128` quiescent rules, `90`, `94`, `122`, `218`
  and `250`, every finite start flies apart; `forall_fliesApart_two_cells_iff` says that two cells
  already decide it.
* `LocalRule.OuterColumnClear.fliesApart` — the one local condition behind the five, with a bound
  on the step from which the start is apart.
* `exists_fliesApart_iff_eventually_f90` — a start flies apart exactly when from some step on the
  orbit is that of the second-order rule of `90`.
* `SplitsInTwo` — the row is one configuration moving left and another moving right;
  `splitsInTwo_secondOrder_250`, `splitsInTwo_secondOrder_90_iff` and
  `four_mul_ncard_splitsInTwo_90` decide it at rules `250` and `90`.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## The rule -/

/-- **The second-order rule** of a quiescent elementary rule: the new row is the image of the
current row under the rule, added to the row before (apparently first suggested by Fredkin around
1970; Wolfram, *A New Kind of Science*, note on p. 1018). -/
noncomputable def LocalRule.secondOrder (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) : FiniteConfiguration × FiniteConfiguration :=
  (p.2, finRule f hq p.2 + p.1)

/-- **The second-order rule is reversible**, whatever the rule. -/
theorem LocalRule.secondOrder_bijective (f : LocalRule) (hq : f 0 0 0 = 0) :
    Function.Bijective (f.secondOrder hq) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun q => (q.2 - finRule f hq q.1, q.1), fun p => ?_, fun q => ?_⟩
  · simp [LocalRule.secondOrder]
  · simp [LocalRule.secondOrder]

private theorem secondOrder_apply (f : LocalRule) (hq : f 0 0 0 = 0)
    (q : FiniteConfiguration × FiniteConfiguration) :
    f.secondOrder hq q = (q.2, finRule f hq q.2 + q.1) := rfl

/-- Right of `c` every row is the row before moved right by one cell and left of `c` moved left by
one, from step `T` on, both at `c` itself. -/
def FliesApart
    (U : FiniteConfiguration × FiniteConfiguration → FiniteConfiguration × FiniteConfiguration)
    (p : FiniteConfiguration × FiniteConfiguration) (c : ℤ) (T : ℕ) : Prop :=
  ∀ t ≥ T, (∀ i ≥ c, (U^[t] p).2 i = (U^[t] p).1 (i - 1)) ∧
    ∀ i ≤ c, (U^[t] p).2 i = (U^[t] p).1 (i + 1)

/-! ## The rows of an orbit -/

/-- The row of the orbit at step `t`. -/
private noncomputable def soRow (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) : FiniteConfiguration :=
  ((f.secondOrder hq)^[t] p).1

private theorem iterate_fst (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) :
    ((f.secondOrder hq)^[t] p).1 = soRow f hq p t := rfl

private theorem iterate_snd (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) :
    ((f.secondOrder hq)^[t] p).2 = soRow f hq p (t + 1) := by
  unfold soRow
  rw [Function.iterate_succ_apply']
  rfl

private theorem soRow_zero (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) : soRow f hq p 0 = p.1 := rfl

private theorem soRow_one (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) : soRow f hq p 1 = p.2 := rfl

private theorem soRow_succ_succ (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) :
    soRow f hq p (t + 2) = finRule f hq (soRow f hq p (t + 1)) + soRow f hq p t := by
  have h : soRow f hq p (t + 2) = ((f.secondOrder hq)^[t + 1] p).2 :=
    (iterate_snd f hq p (t + 1)).symm
  rw [h, Function.iterate_succ_apply']
  change finRule f hq ((f.secondOrder hq)^[t] p).2 + ((f.secondOrder hq)^[t] p).1 = _
  rw [iterate_snd, iterate_fst]

private theorem soRow_cell (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) (i : ℤ) :
    soRow f hq p (t + 2) i =
      f (soRow f hq p (t + 1) (i - 1)) (soRow f hq p (t + 1) i) (soRow f hq p (t + 1) (i + 1))
        + soRow f hq p t i := by
  rw [soRow_succ_succ, add_apply, LocalRule.finRule_apply]

/-- The row after step `t` is the row before moved right, at the cell `i`. -/
private def MovesRight (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) (i : ℤ) : Prop :=
  soRow f hq p (t + 1) i = soRow f hq p t (i - 1)

/-- The row after step `t` is the row before moved left, at the cell `i`. -/
private def MovesLeft (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) (i : ℤ) : Prop :=
  soRow f hq p (t + 1) i = soRow f hq p t (i + 1)

private theorem fliesApart_iff_moves {f : LocalRule} {hq : f 0 0 0 = 0}
    {p : FiniteConfiguration × FiniteConfiguration} {c : ℤ} {T : ℕ} :
    FliesApart (f.secondOrder hq) p c T ↔
      ∀ t ≥ T, (∀ i ≥ c, MovesRight f hq p t i) ∧ ∀ i ≤ c, MovesLeft f hq p t i := by
  unfold FliesApart MovesRight MovesLeft
  refine forall₂_congr fun t _ => ?_
  simp only [iterate_snd, iterate_fst]

/-! ## The local condition -/

/-- Where the cell right of `p` has only copied its left neighbour in three rows running, the rule
acts as `a + c` at `p`. -/
def LocalRule.OuterColumnClear (f : LocalRule) : Prop :=
  ∀ z₃ y₃ q₂ z₂ y₂ q₁ : ZMod 2,
    let z₁ := f q₂ z₂ y₂ + z₃
    let y₁ := f z₂ y₂ y₃ + y₃
    let z₀ := f q₁ z₁ y₁ + z₂
    let y₀ := f z₁ y₁ y₂ + y₂
    f z₀ y₀ y₁ = z₀ + y₁

namespace LocalRule
instance (f : LocalRule) : Decidable (OuterColumnClear f) := by
  unfold OuterColumnClear; infer_instance
end LocalRule

/-- **The census of the local condition**: it holds at exactly the five quiescent numbers `90`,
`94`, `122`, `218` and `250`. -/
theorem outerColumnClear_ofWolfram_iff (n : Fin 256) (hq : ofWolfram n 0 0 0 = 0) :
    (ofWolfram n).OuterColumnClear ↔ n ∈ ({90, 94, 122, 218, 250} : Finset (Fin 256)) := by
  revert n
  decide +kernel

private theorem five_facts : ∀ n ∈ ({90, 94, 122, 218, 250} : Finset (Fin 256)),
    ofWolfram n 0 0 1 = 1 ∧ ofWolfram n 1 0 0 = 1 ∧
      (mirrorRule (ofWolfram n)).OuterColumnClear ∧ (ofWolfram n).OuterColumnClear ∧
      ofWolfram n 0 0 0 = 0 := by
  decide +kernel

private theorem OuterColumnClear.facts {f : LocalRule} (hq : f 0 0 0 = 0)
    (h : f.OuterColumnClear) :
    f 0 0 1 = 1 ∧ f 1 0 0 = 1 ∧ (mirrorRule f).OuterColumnClear := by
  obtain ⟨n, rfl⟩ := LocalRule.ofWolfram_bijective.2 f
  have h5 := five_facts n ((outerColumnClear_ofWolfram_iff n hq).1 h)
  exact ⟨h5.1, h5.2.1, h5.2.2.1⟩

/-! ## Flying apart under the condition -/

private theorem movesRight_step {f : LocalRule} {hq : f 0 0 0 = 0} (h : f.OuterColumnClear)
    (p : FiniteConfiguration × FiniteConfiguration) (s : ℕ) (q : ℤ)
    (a1 : MovesRight f hq p (s + 2) (q + 1)) (a2 : MovesRight f hq p (s + 1) (q + 1))
    (a3 : MovesRight f hq p s (q + 1)) : MovesRight f hq p (s + 3) q := by
  unfold MovesRight at *
  have e : q + 1 - 1 = q := by ring
  rw [e] at a1 a2 a3
  have e1 : q - 1 - 1 = q - 2 := by ring
  have e2 : q - 1 + 1 = q := by ring
  have r2a := soRow_cell f hq p s (q - 1)
  have r2b := soRow_cell f hq p s q
  have r3a := soRow_cell f hq p (s + 1) (q - 1)
  have r3b := soRow_cell f hq p (s + 1) q
  have r4 := soRow_cell f hq p (s + 2) q
  rw [e1, e2] at r2a r3a
  rw [a3] at r2b
  rw [show s + 1 + 2 = s + 3 by ring, show s + 1 + 1 = s + 2 by ring] at r3a r3b
  rw [show s + 2 + 2 = s + 4 by ring, show s + 2 + 1 = s + 3 by ring] at r4
  rw [a2] at r3b
  rw [a1] at r4
  have key := h (soRow f hq p s (q - 1)) (soRow f hq p s q) (soRow f hq p (s + 1) (q - 2))
    (soRow f hq p (s + 1) (q - 1)) (soRow f hq p (s + 1) q) (soRow f hq p (s + 2) (q - 2))
  simp only [← r2a, ← r2b, ← r3a, ← r3b] at key
  change soRow f hq p (s + 4) q = soRow f hq p (s + 3) (q - 1)
  rw [r4, key, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem support_zero_of_subset {w : ℕ} {x : FiniteConfiguration}
    (hx : x.support ⊆ Finset.Ico 0 (w : ℤ)) (i : ℤ) (hi : i < 0 ∨ (w : ℤ) ≤ i) : x i = 0 := by
  refine Finsupp.notMem_support_iff.1 fun hm => ?_
  have := Finset.mem_Ico.1 (hx hm)
  omega

private theorem movesRight_of_start {f : LocalRule} {hq : f 0 0 0 = 0} (h : f.OuterColumnClear)
    {w : ℕ} {p : FiniteConfiguration × FiniteConfiguration}
    (hp1 : p.1.support ⊆ Finset.Ico 0 (w : ℤ)) (hp2 : p.2.support ⊆ Finset.Ico 0 (w : ℤ)) :
    ∀ (j : ℕ) (i : ℤ), (w : ℤ) + 1 - j ≤ i → ∀ t, 3 * j ≤ t → MovesRight f hq p t i := by
  intro j
  induction j with
  | zero =>
    intro i hi t _
    obtain ⟨h001, h100, -⟩ := OuterColumnClear.facts hq h
    induction t using Nat.strong_induction_on generalizing i with
    | _ t ih =>
      have z1 : ∀ k : ℤ, (w : ℤ) ≤ k → soRow f hq p 1 k = 0 := fun k hk =>
        support_zero_of_subset hp2 k (Or.inr hk)
      have z0 : ∀ k : ℤ, (w : ℤ) ≤ k → soRow f hq p 0 k = 0 := fun k hk =>
        support_zero_of_subset hp1 k (Or.inr hk)
      have z2 : ∀ k : ℤ, (w : ℤ) + 1 ≤ k → soRow f hq p 2 k = 0 := by
        intro k hk
        rw [soRow_cell f hq p 0 k, z0 k (by omega), z1 (k - 1) (by omega), z1 k (by omega),
          z1 (k + 1) (by omega), hq, add_zero]
      match t, ih with
      | 0, _ =>
        unfold MovesRight
        rw [z1 i (by omega), z0 (i - 1) (by omega)]
      | 1, _ =>
        unfold MovesRight
        rw [soRow_cell f hq p 0 i, z0 i (by omega), z1 (i - 1) (by omega), z1 i (by omega),
          z1 (i + 1) (by omega), hq, add_zero]
      | 2, _ =>
        unfold MovesRight
        rw [soRow_cell f hq p 1 i, z1 i (by omega), add_zero]
        rw [show (1 : ℕ) + 1 = 2 from rfl, z2 i (by omega), z2 (i + 1) (by omega)]
        have key : ∀ a : ZMod 2, f a 0 0 = a := by
          intro a
          rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
          · exact hq
          · exact h100
        exact key _
      | s + 3, ih =>
        exact movesRight_step h p s i
          (ih (s + 2) (by omega) (i + 1) (by omega) (by omega))
          (ih (s + 1) (by omega) (i + 1) (by omega) (by omega))
          (ih s (by omega) (i + 1) (by omega) (by omega))
  | succ j ih =>
    intro i hi t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
    push_cast at hi
    exact movesRight_step h p s i (ih (i + 1) (by omega) (s + 2) (by omega))
      (ih (i + 1) (by omega) (s + 1) (by omega)) (ih (i + 1) (by omega) s (by omega))

/-! ## Translations and reflections -/

private theorem so_translate_apply (k x : ℤ) (s : FiniteConfiguration) :
    FiniteConfiguration.translate k s x = s (x - k) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective k) s (x - k)
  rw [sub_add_cancel] at h
  exact h

private theorem so_translate_add (k : ℤ) (s t : FiniteConfiguration) :
    FiniteConfiguration.translate k (s + t) =
      FiniteConfiguration.translate k s + FiniteConfiguration.translate k t :=
  Finsupp.mapDomain_add

private theorem so_translate_translate (a b : ℤ) (s : FiniteConfiguration) :
    FiniteConfiguration.translate a (FiniteConfiguration.translate b s) =
      FiniteConfiguration.translate (a + b) s := by
  ext x
  rw [so_translate_apply, so_translate_apply, so_translate_apply, sub_sub]

private theorem so_reflect_apply (s : FiniteConfiguration) (x : ℤ) :
    FiniteConfiguration.reflect s x = s (-x) := by
  have h := Finsupp.mapDomain_apply_of_injective
    (neg_injective : Function.Injective (Neg.neg : ℤ → ℤ)) s (-x)
  rw [neg_neg] at h
  exact h

private theorem so_reflect_add (s t : FiniteConfiguration) :
    FiniteConfiguration.reflect (s + t) =
      FiniteConfiguration.reflect s + FiniteConfiguration.reflect t :=
  Finsupp.mapDomain_add

private theorem soRow_translate (f : LocalRule) (hq : f 0 0 0 = 0) (k : ℤ)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) :
    soRow f hq (FiniteConfiguration.translate k p.1, FiniteConfiguration.translate k p.2) t
      = FiniteConfiguration.translate k (soRow f hq p t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    match t, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | s + 2, ih =>
      rw [soRow_succ_succ, soRow_succ_succ, ih (s + 1) (by omega), ih s (by omega),
        LocalRule.finRule_translate, so_translate_add]

private theorem soRow_reflect (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) (t : ℕ) :
    soRow (mirrorRule f) hq (FiniteConfiguration.reflect p.1, FiniteConfiguration.reflect p.2) t
      = FiniteConfiguration.reflect (soRow f hq p t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    match t, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | s + 2, ih =>
      rw [soRow_succ_succ (mirrorRule f) hq, soRow_succ_succ f hq, ih (s + 1) (by omega),
        ih s (by omega), LocalRule.finRule_mirrorRule_reflect, so_reflect_add]

/-- **Flying apart is carried by a translation**: the start moved `k` cells flies apart about the
cell `c + k`. -/
private theorem FliesApart.map_translate {f : LocalRule} {hq : f 0 0 0 = 0}
    {p : FiniteConfiguration × FiniteConfiguration} {c : ℤ} {T : ℕ}
    (h : FliesApart (f.secondOrder hq) p c T) (k : ℤ) :
    FliesApart (f.secondOrder hq)
      (FiniteConfiguration.translate k p.1, FiniteConfiguration.translate k p.2) (c + k) T := by
  rw [fliesApart_iff_moves] at h ⊢
  intro t ht
  obtain ⟨hr, hl⟩ := h t ht
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := hr (i - k) (by omega)
    unfold MovesRight at this ⊢
    rw [soRow_translate, soRow_translate, so_translate_apply, so_translate_apply, this]
    congr 1
    ring
  · have := hl (i - k) (by omega)
    unfold MovesLeft at this ⊢
    rw [soRow_translate, soRow_translate, so_translate_apply, so_translate_apply, this]
    congr 1
    ring

/-- **Flying apart is carried by the reflection**: the reflected start flies apart under the mirror
rule, about the reflected cell. -/
private theorem FliesApart.map_reflect {f : LocalRule} {hq : f 0 0 0 = 0}
    {p : FiniteConfiguration × FiniteConfiguration} {c : ℤ} {T : ℕ}
    (h : FliesApart (f.secondOrder hq) p c T) :
    FliesApart ((mirrorRule f).secondOrder hq)
      (FiniteConfiguration.reflect p.1, FiniteConfiguration.reflect p.2) (-c) T := by
  rw [fliesApart_iff_moves] at h
  rw [fliesApart_iff_moves (f := mirrorRule f) (hq := hq)]
  intro t ht
  obtain ⟨hr, hl⟩ := h t ht
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := hl (-i) (by omega)
    unfold MovesLeft at this
    unfold MovesRight
    rw [soRow_reflect, soRow_reflect, so_reflect_apply, so_reflect_apply, this]
    congr 1
    ring
  · have := hr (-i) (by omega)
    unfold MovesRight at this
    unfold MovesLeft
    rw [soRow_reflect, soRow_reflect, so_reflect_apply, so_reflect_apply, this]
    congr 1
    ring

/-! ## The five rules send every finite start apart -/

/-- **The start on `w` cells is apart from step `3 * ((w + 4) / 2)` on**, about its middle cell,
at every rule with the local condition. -/
theorem LocalRule.OuterColumnClear.fliesApart {f : LocalRule} {hq : f 0 0 0 = 0}
    (h : f.OuterColumnClear) {w : ℕ} {p : FiniteConfiguration × FiniteConfiguration}
    (hp1 : p.1.support ⊆ Finset.Ico 0 (w : ℤ)) (hp2 : p.2.support ⊆ Finset.Ico 0 (w : ℤ)) :
    FliesApart (f.secondOrder hq) p (w / 2 : ℕ) (3 * ((w + 4) / 2)) := by
  rw [fliesApart_iff_moves]
  intro t ht
  refine ⟨fun i hi => movesRight_of_start h hp1 hp2 _ i (by omega) t ht, fun i hi => ?_⟩
  -- the mirror image
  set q : FiniteConfiguration × FiniteConfiguration :=
    (FiniteConfiguration.translate ((w : ℤ) - 1) (FiniteConfiguration.reflect p.1),
      FiniteConfiguration.translate ((w : ℤ) - 1) (FiniteConfiguration.reflect p.2)) with hqdef
  have hsupp : ∀ x : FiniteConfiguration, x.support ⊆ Finset.Ico 0 (w : ℤ) →
      (FiniteConfiguration.translate ((w : ℤ) - 1) (FiniteConfiguration.reflect x)).support
        ⊆ Finset.Ico 0 (w : ℤ) := by
    intro x hx k hk
    rw [Finsupp.mem_support_iff, so_translate_apply, so_reflect_apply] at hk
    have := Finset.mem_Ico.1 (hx (Finsupp.mem_support_iff.2 hk))
    exact Finset.mem_Ico.2 (by omega)
  have hmf : (mirrorRule f).OuterColumnClear := (OuterColumnClear.facts hq h).2.2
  have hm := movesRight_of_start (f := mirrorRule f) (hq := hq) hmf (p := q)
    (hsupp _ hp1) (hsupp _ hp2)
    ((w + 4) / 2) ((w : ℤ) - 1 - i) (by omega) t ht
  have hrow : ∀ (s : ℕ) (x : ℤ), soRow (mirrorRule f) hq q s x = soRow f hq p s ((w : ℤ) - 1 - x)
      := by
    intro s x
    rw [hqdef, soRow_translate (mirrorRule f) hq ((w : ℤ) - 1)
        (FiniteConfiguration.reflect p.1, FiniteConfiguration.reflect p.2), so_translate_apply,
      soRow_reflect, so_reflect_apply]
    congr 1
    ring
  unfold MovesRight at hm
  unfold MovesLeft
  rw [hrow, hrow] at hm
  rw [show (w : ℤ) - 1 - ((w : ℤ) - 1 - i) = i by ring,
    show (w : ℤ) - 1 - ((w : ℤ) - 1 - i - 1) = i + 1 by ring] at hm
  exact hm

/-- **The hypotheses of `LocalRule.OuterColumnClear.fliesApart` are met together**: rule `90`, one
cell, and a start that is not zero. -/
theorem LocalRule.OuterColumnClear.fliesApart_nonvacuous :
    ∃ p : FiniteConfiguration × FiniteConfiguration, f90.OuterColumnClear ∧
      p.1.support ⊆ Finset.Ico 0 ((1 : ℕ) : ℤ) ∧ p.2.support ⊆ Finset.Ico 0 ((1 : ℕ) : ℤ) ∧
      p ≠ 0 ∧ FliesApart (f90.secondOrder hq90) p ((1 / 2 : ℕ) : ℤ) (3 * ((1 + 4) / 2)) := by
  have h90 : f90.OuterColumnClear := by decide
  have h1 : ((0 : FiniteConfiguration)).support ⊆ Finset.Ico 0 ((1 : ℕ) : ℤ) := by simp
  have h2 : (Finsupp.single (0 : ℤ) (1 : ZMod 2)).support ⊆ Finset.Ico 0 ((1 : ℕ) : ℤ) :=
    Finsupp.support_single_subset.trans (by simp)
  refine ⟨(0, Finsupp.single 0 1), h90, h1, h2, fun h => ?_,
    LocalRule.OuterColumnClear.fliesApart h90 h1 h2⟩
  exact one_ne_zero (Finsupp.single_eq_zero.1 (congrArg Prod.snd h))

/-- **Every finite start flies apart** at a rule with the local condition. -/
theorem LocalRule.OuterColumnClear.exists_fliesApart {f : LocalRule} {hq : f 0 0 0 = 0}
    (h : f.OuterColumnClear) (p : FiniteConfiguration × FiniteConfiguration) :
    ∃ c T, FliesApart (f.secondOrder hq) p c T := by
  obtain ⟨a, w, hw⟩ : ∃ (a : ℤ) (w : ℕ), ∀ i ∈ p.1.support ∪ p.2.support,
      a ≤ i ∧ i < a + w := by
    set S := p.1.support ∪ p.2.support with hS
    refine ⟨-(S.sup Int.natAbs : ℕ), 2 * S.sup Int.natAbs + 1, fun i hi => ?_⟩
    have : i.natAbs ≤ S.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
    omega
  have hsupp : ∀ x : FiniteConfiguration, x.support ⊆ p.1.support ∪ p.2.support →
      (FiniteConfiguration.translate (-a) x).support ⊆ Finset.Ico 0 (w : ℤ) := by
    intro x hx k hk
    rw [Finsupp.mem_support_iff, so_translate_apply] at hk
    have := hw _ (hx (Finsupp.mem_support_iff.2 hk))
    exact Finset.mem_Ico.2 (by omega)
  have h1 := LocalRule.OuterColumnClear.fliesApart (hq := hq) h
    (p := (FiniteConfiguration.translate (-a) p.1, FiniteConfiguration.translate (-a) p.2))
    (hsupp _ Finset.subset_union_left) (hsupp _ Finset.subset_union_right)
  have h2 := h1.map_translate a
  simp only [so_translate_translate, add_neg_cancel] at h2
  have h0 : ∀ x : FiniteConfiguration, FiniteConfiguration.translate 0 x = x := by
    intro x
    ext i
    rw [so_translate_apply, sub_zero]
  rw [h0, h0] at h2
  exact ⟨_, _, h2⟩

private theorem f90_outerColumnClear : f90.OuterColumnClear := by decide

/-- **Flying apart is becoming rule `90`**: a start flies apart under the second-order rule of `f`
exactly when from some step on its orbit is that of the second-order rule of `90`. -/
theorem exists_fliesApart_iff_eventually_f90 {f : LocalRule} {hq : f 0 0 0 = 0}
    (p : FiniteConfiguration × FiniteConfiguration) :
    (∃ c T, FliesApart (f.secondOrder hq) p c T) ↔ ∃ T : ℕ, ∀ t : ℕ,
      (f.secondOrder hq)^[T + t] p = (f90.secondOrder hq90)^[t] ((f.secondOrder hq)^[T] p) := by
  constructor
  · rintro ⟨c, T, h⟩
    rw [fliesApart_iff_moves] at h
    have hF : ∀ t, T ≤ t → finRule f hq (soRow f hq p (t + 1))
        = finRule f90 hq90 (soRow f hq p (t + 1)) := by
      intro t ht
      ext i
      have hrow : soRow f hq p (t + 2) i
          = soRow f hq p (t + 1) (i - 1) + soRow f hq p (t + 1) (i + 1) + soRow f hq p t i := by
        rcases le_total c i with hci | hci
        · have h1 : MovesRight f hq p (t + 1) i := (h (t + 1) (by omega)).1 i hci
          have h2 : MovesRight f hq p t (i + 1) := (h t ht).1 (i + 1) (by omega)
          unfold MovesRight at h1 h2
          rw [add_sub_cancel_right] at h2
          rw [show t + 2 = t + 1 + 1 by ring, h1, h2, add_assoc, CharTwo.add_self_eq_zero,
            add_zero]
        · have h1 : MovesLeft f hq p (t + 1) i := (h (t + 1) (by omega)).2 i hci
          have h2 : MovesLeft f hq p t (i - 1) := (h t ht).2 (i - 1) (by omega)
          unfold MovesLeft at h1 h2
          rw [sub_add_cancel] at h2
          rw [show t + 2 = t + 1 + 1 by ring, h1, h2, add_comm (soRow f hq p t i), add_assoc,
            CharTwo.add_self_eq_zero, add_zero]
      rw [soRow_cell] at hrow
      rw [LocalRule.finRule_apply, LocalRule.finRule_apply]
      exact add_right_cancel hrow
    refine ⟨T, fun t => ?_⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      have hsnd : ((f.secondOrder hq)^[T + t] p).2 = soRow f hq p (T + t + 1) := iterate_snd ..
      rw [← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply' _ t, ← ih]
      rw [secondOrder_apply, secondOrder_apply, hsnd, hF (T + t) (by omega)]
  · rintro ⟨T, h⟩
    obtain ⟨c, T', h'⟩ := LocalRule.OuterColumnClear.exists_fliesApart (hq := hq90)
      f90_outerColumnClear ((f.secondOrder hq)^[T] p)
    refine ⟨c, T + T', fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
    rw [h s]
    exact h' s (by omega)

/-! ## The background of a start that has flown apart -/

/-- **The background**: where a start has flown apart about `c`, the two cells `a` and `b` of the
column `c` in two successive rows satisfy `f b a b = 0` and `f a b a = 0`, and the column has
period two. -/
theorem FliesApart.background {f : LocalRule} {hq : f 0 0 0 = 0}
    {p : FiniteConfiguration × FiniteConfiguration} {c : ℤ} {T : ℕ}
    (h : FliesApart (f.secondOrder hq) p c T) {t : ℕ} (ht : T ≤ t) :
    let a := ((f.secondOrder hq)^[t] p).1 c
    let b := ((f.secondOrder hq)^[t] p).2 c
    f b a b = 0 ∧ f a b a = 0 ∧ ((f.secondOrder hq)^[t + 1] p).2 c = a := by
  rw [fliesApart_iff_moves] at h
  have period : ∀ s, T ≤ s → soRow f hq p (s + 2) c = soRow f hq p s c := by
    intro s hs
    have h1 : MovesLeft f hq p (s + 1) c := (h (s + 1) (by omega)).2 c le_rfl
    have h2 : MovesRight f hq p s (c + 1) := (h s hs).1 (c + 1) (by omega)
    unfold MovesLeft at h1
    unfold MovesRight at h2
    rw [add_sub_cancel_right] at h2
    exact h1.trans h2
  intro a b
  have ha : a = soRow f hq p t c := rfl
  have hb : b = soRow f hq p (t + 1) c := by
    simp only [b, iterate_snd]
  -- the neighbours in the rows `t + 1` and `t + 2`
  have n1 : soRow f hq p (t + 1) (c + 1) = soRow f hq p t c := by
    have := (h t ht).1 (c + 1) (by omega)
    unfold MovesRight at this
    rwa [add_sub_cancel_right] at this
  have n2 : soRow f hq p (t + 1) (c - 1) = soRow f hq p t c := by
    have := (h t ht).2 (c - 1) (by omega)
    unfold MovesLeft at this
    rwa [sub_add_cancel] at this
  have n3 : soRow f hq p (t + 2) (c + 1) = soRow f hq p (t + 1) c := by
    have := (h (t + 1) (by omega)).1 (c + 1) (by omega)
    unfold MovesRight at this
    rwa [add_sub_cancel_right] at this
  have n4 : soRow f hq p (t + 2) (c - 1) = soRow f hq p (t + 1) c := by
    have := (h (t + 1) (by omega)).2 (c - 1) (by omega)
    unfold MovesLeft at this
    rwa [sub_add_cancel] at this
  have r1 := soRow_cell f hq p t c
  rw [period t ht, n1, n2, ← ha, ← hb] at r1
  have r2 := soRow_cell f hq p (t + 1) c
  rw [show t + 1 + 2 = t + 3 by ring, show t + 1 + 1 = t + 2 by ring,
    show t + 3 = t + 1 + 2 by ring, period (t + 1) (by omega), n3, n4, period t ht, ← ha, ← hb]
    at r2
  refine ⟨?_, ?_, ?_⟩
  · exact add_right_cancel (r2.symm.trans (zero_add b).symm)
  · exact add_right_cancel (r1.symm.trans (zero_add a).symm)
  · rw [iterate_snd]
    exact period t ht

/-- **The backgrounds of the five rules**: the pairs `(a, b)` with `f b a b = 0` and
`f a b a = 0`. -/
theorem background_values (a b : ZMod 2) :
    (ofWolfram 250 b a b = 0 ∧ ofWolfram 250 a b a = 0 ↔ a = 0 ∧ b = 0) ∧
    (ofWolfram 94 b a b = 0 ∧ ofWolfram 94 a b a = 0 ↔ a = b) ∧
    (ofWolfram 122 b a b = 0 ∧ ofWolfram 122 a b a = 0 ↔ a = b) ∧
    (ofWolfram 218 b a b = 0 ∧ ofWolfram 218 a b a = 0 ↔ a = 0 ∨ b = 0) ∧
    (ofWolfram 90 b a b = 0 ∧ ofWolfram 90 a b a = 0) := by
  revert a b
  decide +kernel

/-! ## Splitting in two -/

/-- From some step on the row is `l` moved left and `r` moved right, `l` left of `r`, and nothing
else. -/
def SplitsInTwo
    (U : FiniteConfiguration × FiniteConfiguration → FiniteConfiguration × FiniteConfiguration)
    (p : FiniteConfiguration × FiniteConfiguration) : Prop :=
  ∃ (l r : FiniteConfiguration) (T : ℕ), (∀ i j, l i ≠ 0 → r j ≠ 0 → i < j) ∧
    ∀ t : ℕ, (U^[T + t] p).1 = FiniteConfiguration.translate (-(t : ℤ)) l
      + FiniteConfiguration.translate (t : ℤ) r

/-- **A start splits in two exactly when it flies apart over a clear column**: about some cell
whose column is zero at the step `T` and the next. -/
theorem splitsInTwo_iff_fliesApart_clear {f : LocalRule} {hq : f 0 0 0 = 0}
    {p : FiniteConfiguration × FiniteConfiguration} :
    SplitsInTwo (f.secondOrder hq) p ↔ ∃ c T, FliesApart (f.secondOrder hq) p c T ∧
      ((f.secondOrder hq)^[T] p).1 c = 0 ∧ ((f.secondOrder hq)^[T] p).2 c = 0 := by
  constructor
  · rintro ⟨l, r, T, -, h⟩
    set N := (l.support ∪ r.support).sup Int.natAbs with hN
    have zl : ∀ i : ℤ, N < i.natAbs → l i = 0 := by
      intro i hi
      refine Finsupp.notMem_support_iff.1 fun hm => ?_
      have : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left _ hm)
      omega
    have zr : ∀ i : ℤ, N < i.natAbs → r i = 0 := by
      intro i hi
      refine Finsupp.notMem_support_iff.1 fun hm => ?_
      have : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_right _ hm)
      omega
    have row : ∀ (t : ℕ) (i : ℤ), soRow f hq p (T + t) i = l (i + t) + r (i - t) := by
      intro t i
      rw [← iterate_fst, h t, add_apply, so_translate_apply, so_translate_apply,
        sub_neg_eq_add]
    refine ⟨0, T + (N + 2), ?_, ?_, ?_⟩
    · rw [fliesApart_iff_moves]
      intro s hs
      obtain ⟨t, rfl⟩ : ∃ t, s = T + t := ⟨s - T, by omega⟩
      have ht : N + 2 ≤ t := by omega
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · unfold MovesRight
        rw [add_assoc, row, row, zl (i + ((t + 1 : ℕ) : ℤ)) (by omega),
          zl (i - 1 + (t : ℤ)) (by omega)]
        congr 2
        push_cast
        ring
      · unfold MovesLeft
        rw [add_assoc, row, row, zr (i - ((t + 1 : ℕ) : ℤ)) (by omega),
          zr (i + 1 - (t : ℤ)) (by omega)]
        congr 2
        push_cast
        ring
    · rw [iterate_fst, row, zl _ (by omega), zr _ (by omega), add_zero]
    · rw [iterate_snd, add_assoc, row, zl _ (by omega), zr _ (by omega), add_zero]
  · rintro ⟨c, T, h, hz0, hz1⟩
    have h' := fliesApart_iff_moves.1 h
    rw [iterate_fst] at hz0
    rw [iterate_snd] at hz1
    have col : ∀ t : ℕ, soRow f hq p (T + t) c = 0 ∧ soRow f hq p (T + t + 1) c = 0 := by
      intro t
      induction t with
      | zero => exact ⟨hz0, hz1⟩
      | succ t ih =>
        refine ⟨ih.2, ?_⟩
        have hb := (h.background (t := T + t) (by omega)).2.2
        rw [iterate_snd, iterate_fst] at hb
        exact hb.trans ih.1
    set l := (soRow f hq p T).filter (· < c) with hl
    set r := (soRow f hq p T).filter (c < ·) with hr
    have right : ∀ (t : ℕ) (i : ℤ), c ≤ i → soRow f hq p (T + t) i = r (i - t) := by
      intro t
      induction t with
      | zero =>
        intro i hi
        rw [add_zero, Nat.cast_zero, sub_zero, hr, Finsupp.filter_apply]
        split_ifs with hci
        · rfl
        · obtain rfl : i = c := by omega
          exact hz0
      | succ t ih =>
        intro i hi
        rcases eq_or_lt_of_le hi with rfl | hci
        · rw [(col (t + 1)).1, hr, Finsupp.filter_apply, ite_eq_right (by omega : ¬ (_ : ℤ) < _)]
        · have := (h' (T + t) (by omega)).1 i hi
          unfold MovesRight at this
          rw [← add_assoc, this, ih (i - 1) (by omega)]
          congr 1
          push_cast
          ring
    have left : ∀ (t : ℕ) (i : ℤ), i ≤ c → soRow f hq p (T + t) i = l (i + t) := by
      intro t
      induction t with
      | zero =>
        intro i hi
        rw [add_zero, Nat.cast_zero, add_zero, hl, Finsupp.filter_apply]
        split_ifs with hci
        · rfl
        · obtain rfl : i = c := by omega
          exact hz0
      | succ t ih =>
        intro i hi
        rcases eq_or_lt_of_le hi with rfl | hci
        · rw [(col (t + 1)).1, hl, Finsupp.filter_apply, ite_eq_right (by omega : ¬ (_ : ℤ) < _)]
        · have := (h' (T + t) (by omega)).2 i hi
          unfold MovesLeft at this
          rw [← add_assoc, this, ih (i + 1) (by omega)]
          congr 1
          push_cast
          ring
    refine ⟨l, r, T, fun i j hi hj => ?_, fun t => ?_⟩
    · rw [hl, Finsupp.filter_apply] at hi
      rw [hr, Finsupp.filter_apply] at hj
      split_ifs at hi with h1
      · split_ifs at hj with h2
        · omega
        · exact absurd rfl hj
      · exact absurd rfl hi
    · ext i
      rw [iterate_fst, add_apply, so_translate_apply, so_translate_apply, sub_neg_eq_add]
      rcases le_total c i with hi | hi
      · have : l (i + t) = 0 := by
          rw [hl, Finsupp.filter_apply, ite_eq_right (by omega : ¬ (_ : ℤ) < _)]
        rw [right t i hi, this, zero_add]
      · have : r (i - t) = 0 := by
          rw [hr, Finsupp.filter_apply, ite_eq_right (by omega : ¬ (_ : ℤ) < _)]
        rw [left t i hi, this, add_zero]

/-- **At rule `250` every finite start splits in two.**  Its second-order rule is two independent
copies, one on each colour of the space-time checkerboard, of the automaton that Bobenko,
Bordemann, Gunn and Pinkall solved (1993). -/
theorem splitsInTwo_secondOrder_250 (hq : ofWolfram 250 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) :
    SplitsInTwo ((ofWolfram 250).secondOrder hq) p := by
  have hc : (ofWolfram 250).OuterColumnClear :=
    (outerColumnClear_ofWolfram_iff 250 hq).2 (by decide)
  obtain ⟨c, T, h⟩ := hc.exists_fliesApart (hq := hq) p
  have hb := h.background (le_refl T)
  have := (background_values _ _).1.1 ⟨hb.1, hb.2.1⟩
  exact splitsInTwo_iff_fliesApart_clear.2 ⟨c, T, h, this.1, this.2⟩

/-! ## Rule `90`: two parities -/

/-- The sum, modulo two, of the cells `i` of a row with `i + e` even. -/
private noncomputable def paritySum (e : ℤ) : FiniteConfiguration →+ ZMod 2 :=
  Finsupp.liftAddHom fun i => if Even (i + e) then AddMonoidHom.id (ZMod 2) else 0

private theorem paritySum_single (e i : ℤ) (a : ZMod 2) :
    paritySum e (Finsupp.single i a) = if Even (i + e) then a else 0 := by
  unfold paritySum
  rw [Finsupp.liftAddHom_apply_single]
  split_ifs <;> rfl

private theorem paritySum_congr {e e' : ℤ} (h : Even (e - e')) (x : FiniteConfiguration) :
    paritySum e x = paritySum e' x := by
  have : paritySum e = paritySum e' := by
    refine Finsupp.addHom_ext fun i a => ?_
    rw [paritySum_single, paritySum_single]
    have : Even (i + e) ↔ Even (i + e') := by
      rw [Int.even_iff, Int.even_iff]
      rw [Int.even_iff] at h
      omega
    simp only [this]
  rw [this]

private theorem paritySum_translate (e k : ℤ) (x : FiniteConfiguration) :
    paritySum e (FiniteConfiguration.translate k x) = paritySum (e + k) x := by
  have : (paritySum e).comp (Finsupp.mapDomain.addMonoidHom (· + k)) = paritySum (e + k) := by
    refine Finsupp.addHom_ext fun i a => ?_
    rw [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      paritySum_single, paritySum_single, show i + k + e = i + (e + k) by ring]
  exact DFunLike.congr_fun this x

private theorem finRule_f90_eq (y : FiniteConfiguration) :
    finRule f90 hq90 y = FiniteConfiguration.translate 1 y
      + FiniteConfiguration.translate (-1) y := by
  ext i
  rw [LocalRule.finRule_apply, add_apply, so_translate_apply, so_translate_apply,
    sub_neg_eq_add]
  rfl

private theorem paritySum_finRule_f90 (e : ℤ) (y : FiniteConfiguration) :
    paritySum e (finRule f90 hq90 y) = 0 := by
  rw [finRule_f90_eq, map_add, paritySum_translate, paritySum_translate,
    paritySum_congr (e := e + -1) (e' := e + 1) (by rw [Int.even_iff]; omega),
    CharTwo.add_self_eq_zero]

private theorem paritySum_invariant (p : FiniteConfiguration × FiniteConfiguration) (e : ℤ)
    (t : ℕ) :
    paritySum (e + t) (soRow f90 hq90 p t) + paritySum (e + t + 1) (soRow f90 hq90 p (t + 1))
      = paritySum e (soRow f90 hq90 p 0) + paritySum (e + 1) (soRow f90 hq90 p 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih, show t + 1 + 1 = t + 2 by ring, soRow_succ_succ, map_add, paritySum_finRule_f90,
      zero_add, add_comm]
    congr 1
    · exact paritySum_congr (by push_cast; rw [Int.even_iff]; omega) _
    · exact congrArg (fun k => paritySum k (soRow f90 hq90 p (t + 1))) (by push_cast; ring)

private theorem filter_translate (k : ℤ) (x : FiniteConfiguration) (P Q : ℤ → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q (i - k)) :
    (FiniteConfiguration.translate k x).filter P
      = FiniteConfiguration.translate k (x.filter Q) := by
  ext i
  rw [Finsupp.filter_apply, so_translate_apply, so_translate_apply, Finsupp.filter_apply]
  simp only [h i]

private theorem paritySum_apart (R Q : FiniteConfiguration) (c e : ℤ)
    (hr : ∀ i, c < i → Q i = R (i - 1)) (hl : ∀ i, i < c → Q i = R (i + 1)) :
    paritySum e R + paritySum (e + 1) Q
      = (if Even (c + e) then R c else 0) + (if Even (c + (e + 1)) then Q c else 0) := by
  have hQ : Q = (FiniteConfiguration.translate 1 R).filter (c < ·)
      + (FiniteConfiguration.translate (-1) R).filter (· < c) + Finsupp.single c (Q c) := by
    ext i
    rw [add_apply, add_apply, Finsupp.filter_apply, Finsupp.filter_apply,
      so_translate_apply, so_translate_apply, sub_neg_eq_add, Finsupp.single_apply]
    rcases lt_trichotomy i c with hi | rfl | hi
    · rw [ite_eq_right (by omega : ¬ c < i),
        ite_eq_left hi, ite_eq_right (by omega : ¬ i = c),
        zero_add, add_zero, hl i hi]
    · simp
    · rw [ite_eq_left hi,
        ite_eq_right (by omega : ¬ i < c),
        ite_eq_right (by omega : ¬ i = c), add_zero, add_zero, hr i hi]
  have h1 : (FiniteConfiguration.translate 1 R).filter (c < ·)
      = FiniteConfiguration.translate 1 (R.filter (c ≤ ·)) :=
    filter_translate 1 R _ _ fun i => by omega
  have h2 : (FiniteConfiguration.translate (-1) R).filter (· < c)
      = FiniteConfiguration.translate (-1) (R.filter (· ≤ c)) :=
    filter_translate (-1) R _ _ fun i => by omega
  have hsum : R.filter (c ≤ ·) + R.filter (· ≤ c) = R + Finsupp.single c (R c) := by
    ext i
    rw [add_apply, add_apply, Finsupp.filter_apply, Finsupp.filter_apply,
      Finsupp.single_apply]
    rcases lt_trichotomy i c with hi | rfl | hi
    · rw [ite_eq_right (by omega : ¬ c ≤ i),
        ite_eq_left (by omega : i ≤ c),
        ite_eq_right (by omega : ¬ i = c), zero_add, add_zero]
    · simp
    · rw [ite_eq_left (by omega : c ≤ i),
        ite_eq_right (by omega : ¬ i ≤ c),
        ite_eq_right (by omega : ¬ i = c)]
  conv_lhs => rw [hQ]
  rw [h1, h2, map_add, map_add, paritySum_translate, paritySum_translate,
    paritySum_congr (e := e + 1 + 1) (e' := e) (by rw [Int.even_iff]; omega),
    show e + 1 + -1 = e by ring, ← map_add, hsum, map_add, paritySum_single, paritySum_single,
    ← add_assoc, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private theorem paritySum_eq_card (e : ℤ) (x : FiniteConfiguration) :
    paritySum e x = ((x.support.filter fun i => Even (i + e)).card : ZMod 2) := by
  have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [paritySum_single, h1 _ (Finsupp.mem_support_iff.1 hi)]

private theorem splitsInTwo_90_iff_paritySum (hq : f90 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) :
    SplitsInTwo (f90.secondOrder hq) p ↔
      paritySum 0 p.1 + paritySum 1 p.2 = 0 ∧ paritySum 1 p.1 + paritySum 0 p.2 = 0 := by
  -- at a step where the start has flown apart, the two sums are the two cells of the column
  have key : ∀ (c : ℤ) (T : ℕ), FliesApart (f90.secondOrder hq) p c T →
      ((soRow f90 hq p T c = 0 ∧ soRow f90 hq p (T + 1) c = 0) ↔
        paritySum 0 p.1 + paritySum 1 p.2 = 0 ∧ paritySum 1 p.1 + paritySum 0 p.2 = 0) := by
    intro c T h
    have h' := fliesApart_iff_moves.1 h T le_rfl
    have apart := fun e => paritySum_apart (soRow f90 hq p T) (soRow f90 hq p (T + 1)) c e
      (fun i hi => h'.1 i (by omega)) (fun i hi => h'.2 i (by omega))
    have i0 := paritySum_invariant p 0 T
    have i1 := paritySum_invariant p 1 T
    have z2 : ∀ x : FiniteConfiguration, paritySum (1 + 1) x = paritySum 0 x := fun x =>
      paritySum_congr (by rw [Int.even_iff]; omega) x
    rw [soRow_zero, soRow_one, zero_add, zero_add, apart] at i0
    rw [soRow_zero, soRow_one, apart, z2] at i1
    rw [← i0, ← i1]
    have p1 : Even (c + (T : ℤ) + 1) ↔ ¬ Even (c + (T : ℤ)) := Int.even_add_one
    have p2 : Even (c + (1 + (T : ℤ))) ↔ ¬ Even (c + (T : ℤ)) := by
      rw [show c + (1 + (T : ℤ)) = c + T + 1 by ring]; exact p1
    have p3 : Even (c + (1 + (T : ℤ) + 1)) ↔ Even (c + (T : ℤ)) := by
      rw [Int.even_iff, Int.even_iff]; omega
    have p4 : Even (c + ((T : ℤ) + 1)) ↔ ¬ Even (c + (T : ℤ)) := by
      rw [← add_assoc]; exact p1
    by_cases hp : Even (c + (T : ℤ))
    · simp [hp, p2, p3, p4]
    · simp [hp, p2, p3, p4, and_comm]
  rw [splitsInTwo_iff_fliesApart_clear]
  constructor
  · rintro ⟨c, T, h, h0, h1⟩
    rw [iterate_fst] at h0
    rw [iterate_snd] at h1
    exact (key c T h).1 ⟨h0, h1⟩
  · intro hs
    obtain ⟨c, T, h⟩ := LocalRule.OuterColumnClear.exists_fliesApart (hq := hq)
      f90_outerColumnClear p
    have := (key c T h).2 hs
    exact ⟨c, T, h, by rw [iterate_fst]; exact this.1, by rw [iterate_snd]; exact this.2⟩

private theorem secondOrder_ofWolfram_90 (hq : ofWolfram 90 0 0 0 = 0) :
    (ofWolfram 90).secondOrder hq = f90.secondOrder hq90 := by
  have key : ∀ (g : LocalRule) (hg : g 0 0 0 = 0), g = f90 →
      g.secondOrder hg = f90.secondOrder hq90 := by
    rintro g hg rfl
    rfl
  exact key _ hq LocalRule.ofWolfram_90

private theorem paritySum_eq_zero_iff (p q : FiniteConfiguration) (e e' : ℤ) :
    paritySum e p + paritySum e' q = 0 ↔ Even
      ((p.support.filter fun i => Even (i + e)).card
        + (q.support.filter fun i => Even (i + e')).card) := by
  rw [paritySum_eq_card, paritySum_eq_card, ← Nat.cast_add, ZMod.natCast_eq_zero_iff_even]

/-- **Which starts split in two at rule `90`**: those in which the cells of `p.1` and the cells of
`p.2` of the opposite parity are even in number, at both parities. -/
theorem splitsInTwo_secondOrder_90_iff (hq : ofWolfram 90 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) :
    SplitsInTwo ((ofWolfram 90).secondOrder hq) p ↔
      Even ((p.1.support.filter fun i => Even i).card +
        (p.2.support.filter fun i => ¬ Even i).card) ∧
      Even ((p.1.support.filter fun i => ¬ Even i).card +
        (p.2.support.filter fun i => Even i).card) := by
  rw [secondOrder_ofWolfram_90, splitsInTwo_90_iff_paritySum, paritySum_eq_zero_iff,
    paritySum_eq_zero_iff]
  simp only [add_zero, Int.even_add_one]

/-- **A quarter of the starts on `w` cells split in two at rule `90`.** -/
theorem four_mul_ncard_splitsInTwo_90 (hq : ofWolfram 90 0 0 0 = 0) {w : ℕ} (hw : 1 ≤ w) :
    4 * {p : FiniteConfiguration × FiniteConfiguration | p.1.support ⊆ Finset.Ico 0 (w : ℤ) ∧
      p.2.support ⊆ Finset.Ico 0 (w : ℤ) ∧ SplitsInTwo ((ofWolfram 90).secondOrder hq) p}.ncard =
      4 ^ w := by
  set X := {z : FiniteConfiguration | z.support ⊆ Finset.Ico 0 (w : ℤ)} with hX
  set S := {p : FiniteConfiguration × FiniteConfiguration | p.1.support ⊆ Finset.Ico 0 (w : ℤ) ∧
    p.2.support ⊆ Finset.Ico 0 (w : ℤ) ∧ SplitsInTwo ((ofWolfram 90).secondOrder hq) p} with hS
  have mem : ∀ p : FiniteConfiguration × FiniteConfiguration, p ∈ S ↔ p.1 ∈ X ∧ p.2 ∈ X ∧
      paritySum 0 p.1 + paritySum 1 p.2 = 0 ∧ paritySum 1 p.1 + paritySum 0 p.2 = 0 := by
    intro p
    rw [hS, hX]
    change (_ ∧ _ ∧ _) ↔ _
    rw [secondOrder_ofWolfram_90, splitsInTwo_90_iff_paritySum]
    rfl
  -- toggling the cell `0` of one of the two rows flips one of the two sums
  have single_mem : ∀ (a : ZMod 2) (x : FiniteConfiguration), x ∈ X →
      x + Finsupp.single 0 a ∈ X := by
    intro a x hx
    refine Finsupp.support_add.trans (Finset.union_subset hx ?_)
    refine Finsupp.support_single_subset.trans ?_
    rw [Finset.singleton_subset_iff, Finset.mem_Ico]
    omega
  have s0 : ∀ a : ZMod 2, paritySum 0 (Finsupp.single 0 a) = a := fun a => by
    rw [paritySum_single, ite_eq_left (show Even ((0 : ℤ) + 0) from ⟨0, rfl⟩)]
  have s1 : ∀ a : ZMod 2, paritySum 1 (Finsupp.single 0 a) = 0 := fun a => by
    rw [paritySum_single, ite_eq_right (show ¬ Even ((0 : ℤ) + 1) by decide)]
  let Φ : (ZMod 2 × ZMod 2) × (FiniteConfiguration × FiniteConfiguration) →
      FiniteConfiguration × FiniteConfiguration :=
    fun v => (v.2.1 + Finsupp.single 0 v.1.1, v.2.2 + Finsupp.single 0 v.1.2)
  have two : ∀ (x : FiniteConfiguration) (a : ZMod 2),
      x + Finsupp.single 0 a + Finsupp.single 0 a = x := by
    intro x a
    rw [add_assoc, ← Finsupp.single_add, CharTwo.add_self_eq_zero, Finsupp.single_zero, add_zero]
  have bij : Set.BijOn Φ (Set.univ ×ˢ S) (X ×ˢ X) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨a, b⟩, p⟩ ⟨-, hp⟩
      have hp' := (mem p).1 hp
      exact ⟨single_mem _ _ hp'.1, single_mem _ _ hp'.2.1⟩
    · rintro ⟨⟨a, b⟩, p⟩ ⟨-, hp⟩ ⟨⟨a', b'⟩, p'⟩ ⟨-, hp'⟩ he
      obtain ⟨-, -, e1, e2⟩ := (mem p).1 hp
      obtain ⟨-, -, e1', e2'⟩ := (mem p').1 hp'
      have h1 : p.1 + Finsupp.single 0 a = p'.1 + Finsupp.single 0 a' := congrArg Prod.fst he
      have h2 : p.2 + Finsupp.single 0 b = p'.2 + Finsupp.single 0 b' := congrArg Prod.snd he
      have ha : a = a' := by
        have := congrArg₂ (· + ·) (congrArg (paritySum 0) h1) (congrArg (paritySum 1) h2)
        simp only [map_add, s0, s1, add_zero] at this
        rwa [add_right_comm, e1, zero_add, add_right_comm, e1', zero_add] at this
      have hb : b = b' := by
        have := congrArg₂ (· + ·) (congrArg (paritySum 1) h1) (congrArg (paritySum 0) h2)
        simp only [map_add, s0, s1, add_zero] at this
        rwa [← add_assoc, e2, zero_add, ← add_assoc, e2', zero_add] at this
      subst ha hb
      have q1 := add_right_cancel h1
      have q2 := add_right_cancel h2
      rw [Prod.ext q1 q2]
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      set a := paritySum 0 x + paritySum 1 y with ha
      set b := paritySum 1 x + paritySum 0 y with hb
      refine ⟨((a, b), (x + Finsupp.single 0 a, y + Finsupp.single 0 b)),
        ⟨Set.mem_univ _, (mem _).2 ⟨single_mem _ _ hx, single_mem _ _ hy, ?_, ?_⟩⟩, ?_⟩
      · change paritySum 0 (x + Finsupp.single 0 a) + paritySum 1 (y + Finsupp.single 0 b) = 0
        rw [map_add, map_add, s0, s1, add_zero, add_right_comm, ← ha, CharTwo.add_self_eq_zero]
      · change paritySum 1 (x + Finsupp.single 0 a) + paritySum 0 (y + Finsupp.single 0 b) = 0
        rw [map_add, map_add, s0, s1, add_zero, ← add_assoc, ← hb, CharTwo.add_self_eq_zero]
      · exact Prod.ext (two x a) (two y b)
  have hcard : ((Set.univ : Set (ZMod 2 × ZMod 2)) ×ˢ S).ncard = (X ×ˢ X).ncard := by
    rw [← bij.image_eq, bij.injOn.ncard_image]
  rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_univ, hX, ncard_support_subset_Ico] at hcard
  rw [Nat.card_prod, Nat.card_zmod] at hcard
  rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
  exact hcard

/-! ## The other rules keep a start on two cells together -/

/-- Where a start has flown apart, every column has period two from some step on. -/
private theorem period_of_fliesApart {f : LocalRule} {hq : f 0 0 0 = 0}
    {p : FiniteConfiguration × FiniteConfiguration} {c : ℤ} {T : ℕ}
    (h : FliesApart (f.secondOrder hq) p c T) (i : ℤ) :
    ∃ T', ∀ t ≥ T', soRow f hq p (t + 2) i = soRow f hq p t i := by
  have h' := fliesApart_iff_moves.1 h
  have pc : ∀ s ≥ T, soRow f hq p (s + 2) c = soRow f hq p s c := by
    intro s hs
    have hb := (h.background hs).2.2
    rw [iterate_snd, iterate_fst] at hb
    exact hb
  rcases le_total c i with hi | hi
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = c + d := ⟨(i - c).toNat, by omega⟩
    have go : ∀ d : ℕ, ∀ t ≥ T, soRow f hq p (t + d) (c + d) = soRow f hq p t c := by
      intro d
      induction d with
      | zero => intro t _; simp
      | succ d ih =>
        intro t ht
        have := (h' (t + d) (by omega)).1 (c + ((d + 1 : ℕ) : ℤ)) (by omega)
        unfold MovesRight at this
        rw [← add_assoc, this, show c + ((d + 1 : ℕ) : ℤ) - 1 = c + d by push_cast; ring]
        exact ih t ht
    refine ⟨T + d, fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + d := ⟨t - d, by omega⟩
    rw [show s + d + 2 = s + 2 + d by ring, go d (s + 2) (by omega), go d s (by omega),
      pc s (by omega)]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = c - d := ⟨(c - i).toNat, by omega⟩
    have go : ∀ d : ℕ, ∀ t ≥ T, soRow f hq p (t + d) (c - d) = soRow f hq p t c := by
      intro d
      induction d with
      | zero => intro t _; simp
      | succ d ih =>
        intro t ht
        have := (h' (t + d) (by omega)).2 (c - ((d + 1 : ℕ) : ℤ)) (by omega)
        unfold MovesLeft at this
        rw [← add_assoc, this, show c - ((d + 1 : ℕ) : ℤ) + 1 = c - d by push_cast; ring]
        exact ih t ht
    refine ⟨T + d, fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + d := ⟨t - d, by omega⟩
    rw [show s + d + 2 = s + 2 + d by ring, go d (s + 2) (by omega), go d s (by omega),
      pc s (by omega)]

/-- Where a start has flown apart, every cell from some step on moves both ways. -/
private theorem moves_both_of_fliesApart {f : LocalRule} {hq : f 0 0 0 = 0}
    {p : FiniteConfiguration × FiniteConfiguration} {c : ℤ} {T : ℕ}
    (h : FliesApart (f.secondOrder hq) p c T) (i : ℤ) :
    ∃ T', ∀ t ≥ T', MovesRight f hq p t i ∧ MovesLeft f hq p t i := by
  have h' := fliesApart_iff_moves.1 h
  obtain ⟨Tm, hm⟩ := period_of_fliesApart h (i - 1)
  obtain ⟨Tp, hp⟩ := period_of_fliesApart h (i + 1)
  refine ⟨max T (max Tm Tp), fun t ht => ?_⟩
  rcases le_total c i with hi | hi
  · refine ⟨(h' t (by omega)).1 i hi, ?_⟩
    have := (h' (t + 1) (by omega)).1 (i + 1) (by omega)
    unfold MovesRight at this
    rw [add_sub_cancel_right] at this
    unfold MovesLeft
    rw [← this]
    exact hp t (by omega)
  · refine ⟨?_, (h' t (by omega)).2 i hi⟩
    have := (h' (t + 1) (by omega)).2 (i - 1) (by omega)
    unfold MovesLeft at this
    rw [sub_add_cancel] at this
    unfold MovesRight
    rw [← this]
    exact (hm t (by omega)).symm ▸ rfl

/-! ### Every row stays in the cells of the start -/

private theorem not_fliesApart_still (f : LocalRule) (hq : f 0 0 0 = 0) (h001 : f 0 0 1 = 0)
    (h100 : f 1 0 0 = 0) (c : ℤ) (T : ℕ) :
    ¬ FliesApart (f.secondOrder hq) (0, Finsupp.single 0 1) c T := by
  intro h
  set p : FiniteConfiguration × FiniteConfiguration := (0, Finsupp.single 0 1) with hp
  have h' := fliesApart_iff_moves.1 h
  have stay : ∀ (t : ℕ) (i : ℤ), i ≠ 0 → soRow f hq p t i = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i hi
      match t, ih with
      | 0, _ => rfl
      | 1, _ =>
        change (Finsupp.single (0 : ℤ) (1 : ZMod 2)) i = 0
        rw [Finsupp.single_apply, ite_eq_right hi]
      | s + 2, ih =>
        rw [soRow_cell, ih s (by omega) i hi, add_zero]
        have key : ∀ a : ZMod 2, f a 0 0 = 0 ∧ f 0 0 a = 0 := by
          intro a
          rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
          · exact ⟨hq, hq⟩
          · exact ⟨h100, h001⟩
        rcases lt_trichotomy i 1 with h1 | rfl | h1
        · rcases lt_trichotomy i (-1) with h2 | rfl | h2
          · rw [ih (s + 1) (by omega) (i - 1) (by omega), ih (s + 1) (by omega) i hi,
              ih (s + 1) (by omega) (i + 1) (by omega)]
            exact hq
          · rw [ih (s + 1) (by omega) (-1 - 1) (by omega), ih (s + 1) (by omega) (-1) hi]
            exact (key _).2
          · exact absurd (by omega : i = 0) hi
        · rw [ih (s + 1) (by omega) 1 hi, ih (s + 1) (by omega) (1 + 1) (by omega)]
          exact (key _).1
        · rw [ih (s + 1) (by omega) (i - 1) (by omega), ih (s + 1) (by omega) i hi,
            ih (s + 1) (by omega) (i + 1) (by omega)]
          exact hq
  have zero : ∀ t ≥ T, soRow f hq p (t + 1) = 0 := by
    intro t ht
    ext i
    change soRow f hq p (t + 1) i = 0
    by_cases hi : i = 0
    · subst hi
      rcases le_or_gt c 0 with hc | hc
      · exact ((h' t ht).1 0 hc).trans (stay t (0 - 1) (by omega))
      · exact ((h' t ht).2 0 (by omega)).trans (stay t (0 + 1) (by omega))
    · exact stay _ i hi
  have state : (f.secondOrder hq)^[T + 1] p = 0 :=
    Prod.ext (zero T le_rfl)
      ((iterate_snd f hq p (T + 1)).trans (zero (T + 1) (by omega)))
  have fix : f.secondOrder hq 0 = 0 := by
    have : finRule f hq (0 : FiniteConfiguration) = 0 := by
      ext i
      rw [LocalRule.finRule_apply]
      exact hq
    change ((0 : FiniteConfiguration), finRule f hq 0 + 0) = 0
    rw [this, add_zero]
    rfl
  have : p = 0 :=
    (f.secondOrder_bijective hq).injective.iterate (T + 1)
      (state.trans (Function.iterate_fixed fix _).symm)
  exact one_ne_zero (Finsupp.single_eq_zero.1 (congrArg Prod.snd this))

/-! ### A front -/

/-- One step of the five cells behind the front, for two rows running. -/
private def frontStep (f : LocalRule) (p : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ×
    (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) :
    (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
  match p with
  | ((u0, u1, u2, _, _), (v0, v1, v2, v3, v4)) => ((v0, v1, v2, v3, v4),
      (f v0 0 0, f v1 v0 0, f v2 v1 v0 + u0, f v3 v2 v1 + u1, f v4 v3 v2 + u2))

/-- The front recurs without rest. -/
private def frontRecurs (f : LocalRule) (a : ZMod 2) : Prop :=
  let s := fun k => (frontStep f)^[k] ((a, 0, 0, 0, 0), (0, 1, 0, 0, 0))
  s 10 = s 6 ∧ ∃ k ∈ [6, 7, 8, 9], (s k).1 ≠ (s k).2

private instance (f : LocalRule) (a : ZMod 2) : Decidable (frontRecurs f a) := by
  unfold frontRecurs; infer_instance

/-- The five cells of a row behind the cell `t`. -/
private noncomputable def behind (x : FiniteConfiguration) (t : ℤ) :
    ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  (x t, x (t - 1), x (t - 2), x (t - 3), x (t - 4))

private theorem not_fliesApart_front (f : LocalRule) (hq : f 0 0 0 = 0) (a : ZMod 2)
    (hf : frontRecurs f a) (c : ℤ) (T : ℕ) :
    ¬ FliesApart (f.secondOrder hq) (Finsupp.single 0 a, Finsupp.single 0 1) c T := by
  intro h
  set p : FiniteConfiguration × FiniteConfiguration :=
    (Finsupp.single 0 a, Finsupp.single 0 1) with hp
  have h' := fliesApart_iff_moves.1 h
  have single0 : ∀ (b : ZMod 2) (i : ℤ), i ≠ 0 → (Finsupp.single (0 : ℤ) b) i = 0 := by
    intro b i hi
    rw [Finsupp.single_apply, ite_eq_right hi]
  have front : ∀ (t : ℕ) (i : ℤ), (t : ℤ) < i → soRow f hq p t i = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i hi
      match t, ih, hi with
      | 0, _, hi => exact single0 a i (by omega)
      | 1, _, hi => exact single0 1 i (by omega)
      | s + 2, ih, hi =>
        push_cast at hi
        rw [soRow_cell, ih s (by omega) i (by omega),
          ih (s + 1) (by omega) (i - 1) (by push_cast; omega),
          ih (s + 1) (by omega) i (by push_cast; omega),
          ih (s + 1) (by omega) (i + 1) (by push_cast; omega), hq, add_zero]
  set V : ℕ → _ := fun t => behind (soRow f hq p t) t with hV
  have step : ∀ t, (V (t + 1), V (t + 2)) = frontStep f (V t, V (t + 1)) := by
    intro t
    have z1 : ∀ i : ℤ, (t : ℤ) + 1 < i → soRow f hq p (t + 1) i = 0 := fun i hi =>
      front (t + 1) i (by push_cast; omega)
    have z0 : ∀ i : ℤ, (t : ℤ) < i → soRow f hq p t i = 0 := front t
    have cell : ∀ i l m r : ℤ, i - 1 = l → i = m → i + 1 = r → soRow f hq p (t + 2) i
        = f (soRow f hq p (t + 1) l) (soRow f hq p (t + 1) m) (soRow f hq p (t + 1) r)
          + soRow f hq p t i := by
      rintro i l m r rfl rfl rfl
      exact soRow_cell f hq p t i
    have m0 : soRow f hq p (t + 2) ((t : ℤ) + 2)
        = f (soRow f hq p (t + 1) ((t : ℤ) + 1)) 0 0 := by
      rw [cell _ ((t : ℤ) + 1) ((t : ℤ) + 2) ((t : ℤ) + 3) (by ring) rfl (by ring),
        z1 ((t : ℤ) + 2) (by omega), z1 ((t : ℤ) + 3) (by omega),
        z0 ((t : ℤ) + 2) (by omega), add_zero]
    have m1 : soRow f hq p (t + 2) ((t : ℤ) + 2 - 1)
        = f (soRow f hq p (t + 1) ((t : ℤ) + 1 - 1)) (soRow f hq p (t + 1) ((t : ℤ) + 1)) 0 := by
      rw [cell _ ((t : ℤ) + 1 - 1) ((t : ℤ) + 1) ((t : ℤ) + 2) (by ring) (by ring) (by ring),
        z1 ((t : ℤ) + 2) (by omega), z0 ((t : ℤ) + 2 - 1) (by omega), add_zero]
    have m2 : soRow f hq p (t + 2) ((t : ℤ) + 2 - 2)
        = f (soRow f hq p (t + 1) ((t : ℤ) + 1 - 2)) (soRow f hq p (t + 1) ((t : ℤ) + 1 - 1))
            (soRow f hq p (t + 1) ((t : ℤ) + 1)) + soRow f hq p t (t : ℤ) := by
      rw [cell _ ((t : ℤ) + 1 - 2) ((t : ℤ) + 1 - 1) ((t : ℤ) + 1) (by ring) (by ring) (by ring),
        show (t : ℤ) + 2 - 2 = t by ring]
    have m3 : soRow f hq p (t + 2) ((t : ℤ) + 2 - 3)
        = f (soRow f hq p (t + 1) ((t : ℤ) + 1 - 3)) (soRow f hq p (t + 1) ((t : ℤ) + 1 - 2))
            (soRow f hq p (t + 1) ((t : ℤ) + 1 - 1)) + soRow f hq p t ((t : ℤ) - 1) := by
      rw [cell _ ((t : ℤ) + 1 - 3) ((t : ℤ) + 1 - 2) ((t : ℤ) + 1 - 1) (by ring) (by ring)
        (by ring), show (t : ℤ) + 2 - 3 = t - 1 by ring]
    have m4 : soRow f hq p (t + 2) ((t : ℤ) + 2 - 4)
        = f (soRow f hq p (t + 1) ((t : ℤ) + 1 - 4)) (soRow f hq p (t + 1) ((t : ℤ) + 1 - 3))
            (soRow f hq p (t + 1) ((t : ℤ) + 1 - 2)) + soRow f hq p t ((t : ℤ) - 2) := by
      rw [cell _ ((t : ℤ) + 1 - 4) ((t : ℤ) + 1 - 3) ((t : ℤ) + 1 - 2) (by ring) (by ring)
        (by ring), show (t : ℤ) + 2 - 4 = t - 2 by ring]
    refine Prod.ext rfl ?_
    simp only [hV, behind, frontStep, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    exact Prod.ext m0 (Prod.ext m1 (Prod.ext m2 (Prod.ext m3 m4)))
  set s := fun k => (frontStep f)^[k] ((a, 0, 0, 0, 0), (0, 1, 0, 0, 0)) with hs
  have V0 : V 0 = (a, 0, 0, 0, 0) := by
    change behind (Finsupp.single 0 a) ((0 : ℕ) : ℤ) = _
    simp only [behind, Nat.cast_zero]
    rw [single0 a (0 - 1) (by omega), single0 a (0 - 2) (by omega),
      single0 a (0 - 3) (by omega), single0 a (0 - 4) (by omega), Finsupp.single_eq_same]
  have V1 : V 1 = (0, 1, 0, 0, 0) := by
    change behind (Finsupp.single 0 1) ((1 : ℕ) : ℤ) = _
    simp only [behind, Nat.cast_one]
    rw [single0 1 1 (by omega), single0 1 (1 - 2) (by omega),
      single0 1 (1 - 3) (by omega), single0 1 (1 - 4) (by omega),
      show (1 : ℤ) - 1 = 0 by ring, Finsupp.single_eq_same]
  have sV : ∀ k, s k = (V k, V (k + 1)) := by
    intro k
    induction k with
    | zero => exact (Prod.ext V0 V1).symm
    | succ k ih =>
      simp only [hs] at ih ⊢
      rw [Function.iterate_succ_apply', ih]
      exact (step k).symm
  have still : ∀ t ≥ max T (c.toNat + 5), V t = V (t + 1) := by
    intro t ht
    have e : ∀ j : ℤ, 0 ≤ j → j ≤ 4 →
        soRow f hq p (t + 1) (((t + 1 : ℕ) : ℤ) - j) = soRow f hq p t ((t : ℤ) - j) := by
      intro j _ hj
      have := (h' t (by omega)).1 (((t + 1 : ℕ) : ℤ) - j) (by omega)
      unfold MovesRight at this
      rw [this]
      congr 1
      push_cast
      ring
    have e0 := e 0 (by omega) (by omega)
    rw [sub_zero, sub_zero] at e0
    simp only [hV, behind]
    rw [e0, e 1 (by omega) (by omega), e 2 (by omega) (by omega), e 3 (by omega) (by omega),
      e 4 (by omega) (by omega)]
  obtain ⟨h10, k, hk, hne⟩ := hf
  change s 10 = s 6 at h10
  change (s k).1 ≠ (s k).2 at hne
  have per : ∀ m, s (k + 4 * m) = s k := by
    have hk6 : 6 ≤ k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    have one : ∀ j, 6 ≤ j → s (j + 4) = s j := by
      intro j hj
      obtain ⟨d, rfl⟩ : ∃ d, j = d + 6 := ⟨j - 6, by omega⟩
      have e1 : s (d + 6 + 4) = (frontStep f)^[d] (s 10) := by
        simp only [hs]
        rw [← Function.iterate_add_apply]
      have e2 : s (d + 6) = (frontStep f)^[d] (s 6) := by
        simp only [hs]
        rw [← Function.iterate_add_apply]
      rw [e1, e2, h10]
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [show k + 4 * (m + 1) = k + 4 * m + 4 by ring, one _ (by omega), ih]
  set m := max T (c.toNat + 5)
  have := still (k + 4 * m) (by omega)
  apply hne
  rw [← per m, sV]
  exact this

/-! ### A strip -/

/-- One step of the three cells of the strip, for two rows running. -/
private def stripStep (f : LocalRule)
    (p : (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2)) :
    (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2) :=
  match p with
  | ((u0, u1, u2), (v0, v1, v2)) => ((v0, v1, v2),
      (f u0 v0 v1 + u0, f v0 v1 v2 + u1, f v1 v2 u2 + u2))

/-- The strip recurs: the edges of the strip behave, and the three cells do not move one way. -/
private def stripRecurs (f : LocalRule)
    (p : (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2)) : Prop :=
  let s := fun k => (stripStep f)^[k] p
  (f p.2.2.2 0 0 = p.2.2.2 ∧ f 0 0 p.2.1 = p.2.1) ∧ s 13 = s 1 ∧
  (∀ k ∈ List.range 13,
    f (s (k + 1)).2.2.2 (s k).2.2.2 (s k).1.2.2 = (s (k + 1)).2.2.2 + (s k).1.2.2 ∧
    f (s k).1.1 (s k).2.1 (s (k + 1)).2.1 = (s k).1.1 + (s (k + 1)).2.1) ∧
  ∃ k ∈ List.range 13, k ≠ 0 ∧ ((s k).2.1 ≠ (s k).1.2.1 ∨ (s k).2.2.1 ≠ (s k).1.1 ∨
    (s k).2.2.1 ≠ (s k).1.2.2 ∨ (s k).2.2.2 ≠ (s k).1.2.1)

private instance (f : LocalRule) (p : (ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2)) :
    Decidable (stripRecurs f p) := by unfold stripRecurs; infer_instance

/-- The row holding three given cells at `0`, `1` and `2`. -/
private noncomputable def threeCells (v : ZMod 2 × ZMod 2 × ZMod 2) : FiniteConfiguration :=
  Finsupp.single 0 v.1 + Finsupp.single 1 v.2.1 + Finsupp.single 2 v.2.2

private theorem threeCells_apply (v : ZMod 2 × ZMod 2 × ZMod 2) (i : ℤ) :
    threeCells v i = if i = 0 then v.1 else if i = 1 then v.2.1 else if i = 2 then v.2.2
      else 0 := by
  unfold threeCells
  rw [add_apply, add_apply, Finsupp.single_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs <;> first | (exfalso; omega) | simp

private theorem not_fliesApart_strip (f : LocalRule) (hq : f 0 0 0 = 0)
    (u v : ZMod 2 × ZMod 2 × ZMod 2) (u0 : u.1 = 0) (u2 : u.2.2 = 0)
    (hf : stripRecurs f (u, v)) (c : ℤ) (T : ℕ) :
    ¬ FliesApart (f.secondOrder hq) (threeCells u, threeCells v) c T := by
  intro h
  set p : FiniteConfiguration × FiniteConfiguration := (threeCells u, threeCells v) with hp
  obtain ⟨⟨hr3, hl1⟩, h13, hchk, k, hk, hk0, hbreak⟩ := hf
  set s := fun k => (stripStep f)^[k] (u, v) with hs
  set x := soRow f hq p with hx
  let cells : ℕ → (ZMod 2 × ZMod 2 × ZMod 2) := fun t => (x t 0, x t 1, x t 2)
  have per : ∀ m j, 1 ≤ j → s (j + 12 * m) = s j := by
    have one : ∀ j, 1 ≤ j → s (j + 12) = s j := by
      intro j hj
      obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
      have e1 : s (d + 1 + 12) = (stripStep f)^[d] (s 13) := by
        simp only [hs]
        rw [← Function.iterate_add_apply]
      have e2 : s (d + 1) = (stripStep f)^[d] (s 1) := by
        simp only [hs]
        rw [← Function.iterate_add_apply]
      change s 13 = s 1 at h13
      rw [e1, e2, h13]
    intro m
    induction m with
    | zero => intro j _; rfl
    | succ m ih =>
      intro j hj
      rw [show j + 12 * (m + 1) = j + 12 * m + 12 by ring, one _ (by omega), ih j hj]
  -- the two identities hold at every step
  have chk : ∀ t,
      f (s (t + 1)).2.2.2 (s t).2.2.2 (s t).1.2.2 = (s (t + 1)).2.2.2 + (s t).1.2.2 ∧
      f (s t).1.1 (s t).2.1 (s (t + 1)).2.1 = (s t).1.1 + (s (t + 1)).2.1 := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact hchk 0 (by simp)
    · have hj : 1 + (t - 1) % 12 ∈ List.range 13 := by
        rw [List.mem_range]; omega
      have e : t = 1 + (t - 1) % 12 + 12 * ((t - 1) / 12) := by omega
      have e' : t + 1 = 1 + (t - 1) % 12 + 1 + 12 * ((t - 1) / 12) := by omega
      have r1 : s t = s (1 + (t - 1) % 12) := by
        conv_lhs => rw [e]
        exact per _ _ (by omega)
      have r2 : s (t + 1) = s (1 + (t - 1) % 12 + 1) := by
        rw [e']
        exact per _ _ (by omega)
      rw [r1, r2]
      exact hchk _ hj
  -- the invariant of the strip
  have inv : ∀ t : ℕ,
      ((∀ i : ℤ, 3 ≤ i → x (t + 1) i = x t (i - 1)) ∧
        (∀ i : ℤ, i ≤ -1 → x (t + 1) i = x t (i + 1))) ∧
      ((∀ i : ℤ, 3 ≤ i → f (x (t + 1) (i - 1)) (x (t + 1) i) (x (t + 1) (i + 1))
          = x (t + 1) (i - 1) + x (t + 1) (i + 1)) ∧
        (∀ i : ℤ, i ≤ -1 → f (x (t + 1) (i - 1)) (x (t + 1) i) (x (t + 1) (i + 1))
          = x (t + 1) (i - 1) + x (t + 1) (i + 1))) ∧
      (cells t, cells (t + 1)) = s t := by
    intro t
    induction t with
    | zero =>
      have x0 : ∀ i, x 0 i = threeCells u i := fun _ => rfl
      have x1 : ∀ i, x (0 + 1) i = threeCells v i := fun _ => rfl
      have out : ∀ (w : ZMod 2 × ZMod 2 × ZMod 2) (i : ℤ), i < 0 ∨ 2 < i → threeCells w i = 0 := by
        intro w i hi
        rw [threeCells_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
      have w0 : threeCells u 0 = 0 := by simp [threeCells_apply, u0]
      have w2 : threeCells u 2 = 0 := by simp [threeCells_apply, u2]
      have v0 : threeCells v 0 = v.1 := by simp [threeCells_apply]
      have v2 : threeCells v 2 = v.2.2 := by simp [threeCells_apply]
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
      · rw [x1, x0, out v i (by omega)]
        rcases eq_or_lt_of_le hi with rfl | hi'
        · rw [show (3 : ℤ) - 1 = 2 by ring, w2]
        · rw [out u (i - 1) (by omega)]
      · rw [x1, x0, out v i (by omega)]
        rcases eq_or_lt_of_le hi with rfl | hi'
        · rw [show (-1 : ℤ) + 1 = 0 by ring, w0]
        · rw [out u (i + 1) (by omega)]
      · rw [x1, x1, x1, out v i (by omega), out v (i + 1) (by omega), add_zero]
        rcases eq_or_lt_of_le hi with rfl | hi'
        · rw [show (3 : ℤ) - 1 = 2 by ring, v2]
          exact hr3
        · rw [out v (i - 1) (by omega), hq]
      · rw [x1, x1, x1, out v i (by omega), out v (i - 1) (by omega), zero_add]
        rcases eq_or_lt_of_le hi with rfl | hi'
        · rw [show (-1 : ℤ) + 1 = 0 by ring, v0]
          exact hl1
        · rw [out v (i + 1) (by omega), hq]
      · have c0 : cells 0 = u := by
          simp only [cells, x0, threeCells_apply]
          simp
        have c1 : cells (0 + 1) = v := by
          simp only [cells, x1, threeCells_apply]
          simp
        rw [c0, c1]
        rfl
    | succ t ih =>
      obtain ⟨⟨ir, il⟩, ⟨jr, jl⟩, hst⟩ := ih
      have next : (∀ i : ℤ, 3 ≤ i → x (t + 2) i = x (t + 1) (i - 1)) ∧
          (∀ i : ℤ, i ≤ -1 → x (t + 2) i = x (t + 1) (i + 1)) := by
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have := soRow_cell f hq p t i
          rw [← hx] at this
          have i1 := ir (i + 1) (by omega)
          rw [add_sub_cancel_right] at i1
          rw [this, jr i hi, i1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · have := soRow_cell f hq p t i
          rw [← hx] at this
          have i1 := il (i - 1) (by omega)
          rw [sub_add_cancel] at i1
          rw [this, jl i hi, i1, add_comm (x t i), add_assoc, CharTwo.add_self_eq_zero,
            add_zero]
      have cell : ∀ i : ℤ, x (t + 2) i
          = f (x (t + 1) (i - 1)) (x (t + 1) i) (x (t + 1) (i + 1)) + x t i := fun i =>
        soRow_cell f hq p t i
      have e1 : x (t + 1) 3 = x t 2 := by
        have := ir 3 le_rfl
        rwa [show (3 : ℤ) - 1 = 2 by ring] at this
      have e2 : x (t + 1) (-1) = x t 0 := by
        have := il (-1) le_rfl
        rwa [show (-1 : ℤ) + 1 = 0 by ring] at this
      have hst' : (cells (t + 1), cells (t + 2)) = s (t + 1) := by
        have : s (t + 1) = stripStep f (s t) := by
          simp only [hs]
          rw [Function.iterate_succ_apply']
        rw [this, ← hst]
        have c0 := cell 0
        have c1 := cell 1
        have c2 := cell 2
        norm_num only at c0 c1 c2
        rw [e2] at c0
        rw [e1] at c2
        exact Prod.ext rfl (Prod.ext c0 (Prod.ext c1 c2))
      refine ⟨next, ⟨fun i hi => ?_, fun i hi => ?_⟩, hst'⟩
      · change f (x (t + 2) (i - 1)) (x (t + 2) i) (x (t + 2) (i + 1))
          = x (t + 2) (i - 1) + x (t + 2) (i + 1)
        rcases eq_or_lt_of_le hi with rfl | hi'
        · have a3 := next.1 3 le_rfl
          have a4 := next.1 4 (by omega)
          rw [show (3 : ℤ) - 1 = 2 by ring] at a3 ⊢
          rw [show (4 : ℤ) - 1 = 3 by ring, e1] at a4
          rw [show (3 : ℤ) + 1 = 4 by ring, a3, a4]
          have := (chk t).1
          rw [← hst, ← hst'] at this
          exact this
        · rw [next.1 (i - 1) (by omega), next.1 i hi, next.1 (i + 1) (by omega)]
          have := jr (i - 1) (by omega)
          rw [sub_add_cancel] at this
          rw [add_sub_cancel_right]
          exact this
      · change f (x (t + 2) (i - 1)) (x (t + 2) i) (x (t + 2) (i + 1))
          = x (t + 2) (i - 1) + x (t + 2) (i + 1)
        rcases eq_or_lt_of_le hi with rfl | hi'
        · have a1 := next.2 (-1) le_rfl
          have a2 := next.2 (-2) (by omega)
          rw [show (-1 : ℤ) + 1 = 0 by ring] at a1 ⊢
          rw [show (-2 : ℤ) + 1 = -1 by ring, e2] at a2
          rw [show (-1 : ℤ) - 1 = -2 by ring, a1, a2]
          have := (chk t).2
          rw [← hst, ← hst'] at this
          exact this
        · rw [next.2 (i - 1) (by omega), next.2 i hi, next.2 (i + 1) (by omega)]
          have := jl (i + 1) (by omega)
          rw [add_sub_cancel_right] at this
          rw [sub_add_cancel]
          exact this
  obtain ⟨A0, h0⟩ := moves_both_of_fliesApart h 0
  obtain ⟨A1, h1⟩ := moves_both_of_fliesApart h 1
  obtain ⟨A2, h2⟩ := moves_both_of_fliesApart h 2
  set m := A0 + A1 + A2
  set t := k + 12 * m with ht
  have hk1 : 1 ≤ k := by omega
  have hst : (cells t, cells (t + 1)) = s k := ((inv t).2.2).trans (per m k hk1)
  change (s k).2.1 ≠ (s k).1.2.1 ∨ (s k).2.2.1 ≠ (s k).1.1 ∨
    (s k).2.2.1 ≠ (s k).1.2.2 ∨ (s k).2.2.2 ≠ (s k).1.2.1 at hbreak
  rw [← hst] at hbreak
  rcases hbreak with hb | hb | hb | hb
  · exact hb (h0 t (by omega)).2
  · exact hb (h1 t (by omega)).1
  · exact hb (h1 t (by omega)).2
  · exact hb (h2 t (by omega)).1

/-! ### The cases cover the rules -/

private theorem converse_covers : ∀ n : Fin 256, ofWolfram n 0 0 0 = 0 →
    n ∉ ({90, 94, 122, 218, 250} : Finset (Fin 256)) →
    (ofWolfram n 0 0 1 = 0 ∧ ofWolfram n 1 0 0 = 0) ∨ (∃ a, frontRecurs (ofWolfram n) a) ∨
    (∃ a, frontRecurs (ofWolfram (mirrorNum n)) a) ∨
    ∃ p ∈ ([((0, 0, 0), (0, 1, 0)), ((0, 1, 0), (0, 1, 1)), ((0, 0, 0), (1, 1, 0))] :
      List ((ZMod 2 × ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2 × ZMod 2))),
      stripRecurs (ofWolfram n) p := by
  decide +kernel

/-- **Two cells decide it**: every start on the cells `0` and `1` flies apart exactly at the five
rules `90`, `94`, `122`, `218` and `250`. -/
theorem forall_fliesApart_two_cells_iff (n : Fin 256) (hq : ofWolfram n 0 0 0 = 0) :
    (∀ p : FiniteConfiguration × FiniteConfiguration, p.1.support ⊆ Finset.Ico 0 2 →
      p.2.support ⊆ Finset.Ico 0 2 → ∃ c T, FliesApart ((ofWolfram n).secondOrder hq) p c T) ↔
      n ∈ ({90, 94, 122, 218, 250} : Finset (Fin 256)) := by
  constructor
  swap
  · intro hn p _ _
    exact ((outerColumnClear_ofWolfram_iff n hq).2 hn).exists_fliesApart (hq := hq) p
  intro h
  by_contra hn
  have cells : ∀ x : FiniteConfiguration, (∀ i : ℤ, i ≠ 0 → i ≠ 1 → x i = 0) →
      x.support ⊆ Finset.Ico 0 2 := by
    intro x hx i hi
    rw [Finset.mem_Ico]
    by_contra hc
    exact Finsupp.mem_support_iff.1 hi (hx i (by omega) (by omega))
  have single0 : ∀ b : ZMod 2, (Finsupp.single (0 : ℤ) b).support ⊆ Finset.Ico 0 2 := by
    intro b
    refine cells _ fun i hi _ => ?_
    rw [Finsupp.single_apply, ite_eq_right hi]
  rcases converse_covers n hq hn with ⟨h001, h100⟩ | ⟨a, hf⟩ | ⟨a, hf⟩ | ⟨s, hs, hf⟩
  · obtain ⟨c, T, hfa⟩ := h (0, Finsupp.single 0 1) (by simp) (single0 1)
    exact not_fliesApart_still _ hq h001 h100 c T hfa
  · obtain ⟨c, T, hfa⟩ := h (Finsupp.single 0 a, Finsupp.single 0 1) (single0 a) (single0 1)
    exact not_fliesApart_front _ hq a hf c T hfa
  · obtain ⟨c, T, hfa⟩ := h (Finsupp.single 0 a, Finsupp.single 0 1) (single0 a) (single0 1)
    have hr := hfa.map_reflect
    have fix : ∀ b : ZMod 2, FiniteConfiguration.reflect (Finsupp.single (0 : ℤ) b)
        = Finsupp.single 0 b := by
      intro b
      unfold FiniteConfiguration.reflect
      rw [Finsupp.mapDomain_single, neg_zero]
    rw [fix, fix] at hr
    have key : ∀ (g : LocalRule) (hg : g 0 0 0 = 0), g = mirrorRule (ofWolfram n) →
        frontRecurs g a → False := by
      rintro g hg rfl hfr
      exact not_fliesApart_front _ hg a hfr (-c) T hr
    have hm : ofWolfram (mirrorNum n) 0 0 0 = 0 := by
      rw [LocalRule.ofWolfram_mirrorNum]
      exact hq
    exact key _ hm (LocalRule.ofWolfram_mirrorNum n) hf
  · have strip : ∀ (u v : ZMod 2 × ZMod 2 × ZMod 2), u.1 = 0 → u.2.2 = 0 →
        stripRecurs (ofWolfram n) (u, v) → ∀ (k : ℤ),
        (FiniteConfiguration.translate k (threeCells u)).support ⊆ Finset.Ico 0 2 →
        (FiniteConfiguration.translate k (threeCells v)).support ⊆ Finset.Ico 0 2 → False := by
      intro u v u0 u2 hr k h1 h2
      obtain ⟨c, T, hfa⟩ := h (FiniteConfiguration.translate k (threeCells u),
        FiniteConfiguration.translate k (threeCells v)) h1 h2
      have back : FliesApart ((ofWolfram n).secondOrder hq)
          (FiniteConfiguration.translate (-k) (FiniteConfiguration.translate k (threeCells u)),
            FiniteConfiguration.translate (-k) (FiniteConfiguration.translate k (threeCells v)))
          (c + -k) T := hfa.map_translate (-k)
      have e : ∀ x : FiniteConfiguration,
          FiniteConfiguration.translate (-k) (FiniteConfiguration.translate k x) = x := by
        intro x
        ext i
        rw [so_translate_apply, so_translate_apply]
        congr 1
        ring
      rw [e, e] at back
      exact not_fliesApart_strip _ hq u v u0 u2 hr _ _ back
    have small : ∀ (w : ZMod 2 × ZMod 2 × ZMod 2) (k : ℤ),
        (∀ i : ℤ, i ≠ 0 → i ≠ 1 → threeCells w (i - k) = 0) →
        (FiniteConfiguration.translate k (threeCells w)).support ⊆ Finset.Ico 0 2 := by
      intro w k hw
      refine cells _ fun i h0 h1 => ?_
      rw [so_translate_apply]
      exact hw i h0 h1
    have zero : ∀ (w : ZMod 2 × ZMod 2 × ZMod 2) (i : ℤ),
        (i = 0 → w.1 = 0) → (i = 1 → w.2.1 = 0) → (i = 2 → w.2.2 = 0) → threeCells w i = 0 := by
      intro w i h0 h1 h2
      rw [threeCells_apply]
      split_ifs with a b c
      · exact h0 a
      · exact h1 b
      · exact h2 c
      · rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · refine strip _ _ rfl rfl hf 0 (small _ _ fun i h0 h1 => ?_) (small _ _ fun i h0 h1 => ?_)
      · exact zero _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      · exact zero _ _ (fun _ => rfl) (fun _ => by omega) (fun _ => rfl)
    · refine strip _ _ rfl rfl hf (-1) (small _ _ fun i h0 h1 => ?_) (small _ _ fun i h0 h1 => ?_)
      · exact zero _ _ (fun _ => rfl) (fun _ => by omega) (fun _ => rfl)
      · exact zero _ _ (fun _ => rfl) (fun _ => by omega) (fun _ => by omega)
    · refine strip _ _ rfl rfl hf 0 (small _ _ fun i h0 h1 => ?_) (small _ _ fun i h0 h1 => ?_)
      · exact zero _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      · exact zero _ _ (fun _ => by omega) (fun _ => by omega) (fun _ => rfl)

/-- **Which second-order elementary rules send every finite start apart**: exactly those of the
rules `90`, `94`, `122`, `218` and `250`, among the `128` quiescent ones. -/
theorem forall_fliesApart_iff (n : Fin 256) (hq : ofWolfram n 0 0 0 = 0) :
    (∀ p, ∃ c T, FliesApart ((ofWolfram n).secondOrder hq) p c T) ↔
      n ∈ ({90, 94, 122, 218, 250} : Finset (Fin 256)) :=
  ⟨fun h => (forall_fliesApart_two_cells_iff n hq).1 fun p _ _ => h p,
    fun hn p => ((outerColumnClear_ofWolfram_iff n hq).2 hn).exists_fliesApart (hq := hq) p⟩

end ECA

module

public import ECA.BlockCode
public import ECA.EndpointClasses
public import ECA.LightConeWidth
public import ECA.MergePathsData
public import ECA.StretchNat
public import Nonautonomous.MergeQuotient
import all ECA.StretchColumns
import all ECA.StretchNat

/-!
# Merge paths: a sliding block code with an injective law is zero when every window is reached
([RuleSpace] §2 Proposition 2.6(ii) for the merge invariance)

A sliding block code of window `L` read through a semiconjugacy with an injective law takes one
value on two states of a fiber that some number of steps make equal
(`Nonautonomous.Semiconj.merges_invariant`), so its local rule takes one value on the window of
one state and the window of the other at every place `i`, the cells `i` to `i + L - 1`
(`FiniteConfiguration.windowAt`). A list of steps `(x, y, i)` of states that merge is accepted
(`MergeStepsAccepted`) when, in order, the window of `y` at `i` is the zero window or the window of
`x` at the place of an earlier step, and the windows of `x` over the whole list are all the windows
that are not zero: along the list the local rule is `0` on the window of each `x`, so it is `0`
everywhere.

States held as numbers read from cell `0` on, the bit `j` of a number the cell `j`
(`FiniteConfiguration.ofBits`), make the acceptance decidable. `natMergeStepsCheck` runs a quiescent
rule of Wolfram's number on the numbers (`natRun`), compares the results, reads each window at a
place as a number (`natWindow`) and follows the windows reached.

## Main results

* `FiniteConfiguration.windowAt` and `FiniteConfiguration.blockCode_apply_windowAt` — the window of
  `L` cells of a finite configuration at a place, and the cell of a sliding block code as the local
  rule of that window.
* `MergeStepsAccepted` — the acceptance of a list of steps, from the windows already reached.
* `blockCode_eq_zero_of_mergeSteps` — at a quiescent rule, if every step of an accepted list is a
  pair of states that merge, and a sliding block code whose local rule sends the zero window to zero
  is read through a semiconjugacy with an injective law on positively invariant fibers one of which
  holds every state of the list, the local rule is zero.
* `blockCode_eq_zero_of_mergeSteps_nonvacuous` — the hypotheses of that statement hold together, at
  table `18` with window `1` and the zero local rule.
* `FiniteConfiguration.ofBits`, `natWindow`, `natWindowVec` and
  `FiniteConfiguration.blockCode_ofBits_apply` — a number as a finite configuration, the window of a
  number at a place as a number and as a window, and what a sliding block code reads at a place of
  a number.
* `natMergeStepsCheck` — the check on lists of numbers.
* `blockCode_eq_zero_of_natMergeStepsCheck` — **the decided theorem**: at a quiescent rule of
  Wolfram's number where every nonzero finite configuration is in the growing part under the support
  diameter, if the check accepts a list, every sliding block code with an injective law,
  a semiconjugacy on the light cone of any window restricted to the growing part, is the zero code.
* `blockCode_eq_zero_of_natMergeStepsCheck_nonvacuous` — the check accepts the list of table `18`
  at window `3`, and the hypotheses of the decided theorem hold together there.
-/

open private cellZ_natRun iterate_zero_of_lt listNat_testBit from ECA.StretchNat
open private coe_listSeed from ECA.StretchColumns

@[expose] public section

namespace ECA

/-! ## Windows and the acceptance of a list of steps -/

namespace FiniteConfiguration

/-- **The window of `L` cells of a finite configuration at the place `i`**: the cells `i` to
`i + L - 1`. -/
def windowAt (L : ℕ) (s : FiniteConfiguration) (i : ℤ) : Fin L → ZMod 2 :=
  fun k => s (i + (k : ℕ))

/-- The cell `i` of the sliding block code of a finite configuration is its local rule at the
window at `i`. -/
theorem blockCode_apply_windowAt (L : ℕ) (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (s : FiniteConfiguration) (i : ℤ) : blockCode L g hg s i = g (s.windowAt L i) :=
  blockCode_apply L g hg s i

end FiniteConfiguration

/-- **A list of steps is accepted from the windows already reached**: each step `(x, y, i)` needs
the window of `y` at `i` among the windows reached, and adds the window of `x` at `i`; the empty
list is accepted when every window has been reached. A list is accepted outright when it is
accepted from the set holding the zero window alone. -/
def MergeStepsAccepted (L : ℕ) :
    List (FiniteConfiguration × FiniteConfiguration × ℤ) → Set (Fin L → ZMod 2) → Prop
  | [], known => ∀ w, w ∈ known
  | (x, y, i) :: rest, known =>
      y.windowAt L i ∈ known ∧ MergeStepsAccepted L rest (insert (x.windowAt L i) known)

/-- Along an accepted list, a code that is one value on each pair of the list is zero on every
window that was reached, so on every window when the empty list is accepted. -/
private theorem eq_zero_of_accepted {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0) :
    ∀ (steps : List (FiniteConfiguration × FiniteConfiguration × ℤ))
      (known : Set (Fin L → ZMod 2)),
      (∀ x y i, (x, y, i) ∈ steps →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y) →
      MergeStepsAccepted L steps known → (∀ w ∈ known, g w = 0) → g = 0
  | [], known, _, hacc, hk => funext fun w => hk w (hacc w)
  | (x, y, i) :: rest, known, hc, hacc, hk => by
    obtain ⟨hy, hrest⟩ := hacc
    refine eq_zero_of_accepted g hg rest _
      (fun a b j hj => hc a b j (List.mem_cons_of_mem _ hj)) hrest ?_
    intro w hw
    rcases hw with rfl | hw
    · have h1 := congrArg (fun z : FiniteConfiguration => z i) (hc x y i List.mem_cons_self)
      simp only [FiniteConfiguration.blockCode_apply_windowAt] at h1
      rw [h1]
      exact hk _ hy
    · exact hk w hw

/-- **A sliding block code with an injective law is zero along an accepted list of merging pairs**:
at a quiescent rule, if every step `(x, y, i)` of an accepted list has `x` and `y` merge, and a
sliding block code whose local rule sends the zero window to zero is a semiconjugacy with an
injective law on positively invariant fibers, one of which holds every state of the list, the local
rule is zero. The code takes one value on merged states of a fiber
([RuleSpace] §2 Proposition 2.6(ii), the universality of the merge quotient), so its local rule
takes one value on the window of `x` and the window of `y` at the place `i`. -/
theorem blockCode_eq_zero_of_mergeSteps (f : LocalRule) (hq : f 0 0 0 = 0) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (steps : List (FiniteConfiguration × FiniteConfiguration × ℤ))
    (hmerge : ∀ x y i, (x, y, i) ∈ steps → Nonautonomous.Merges (LocalRule.finRule f hq) x y)
    (hacc : MergeStepsAccepted L steps {0})
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    {Ω : ℕ → Set FiniteConfiguration}
    (hadv : Nonautonomous.PositivelyInvariant (LocalRule.finRule f hq) Ω)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f hq) F
      (fun _ => FiniteConfiguration.blockCode L g hg) Ω)
    (t : ℕ) (hmem : ∀ x y i, (x, y, i) ∈ steps → x ∈ Ω t ∧ y ∈ Ω t) :
    g = 0 := by
  refine eq_zero_of_accepted g hg steps {0} (fun x y i hs => ?_) hacc ?_
  · exact Nonautonomous.Semiconj.merges_invariant hF hadv hsq t x (hmem x y i hs).1 y
      (hmem x y i hs).2 (hmerge x y i hs)
  · intro w hw
    rw [Set.mem_singleton_iff] at hw
    rw [hw]
    exact hg

/-! ## States held as numbers -/

namespace FiniteConfiguration

/-- **A number as a finite configuration**: the cell `j` is the bit `j` of the number for
`0 ≤ j`, and the cells left of `0` are zero. -/
noncomputable def ofBits (x : ℕ) : FiniteConfiguration :=
  Finsupp.onFinset (Finset.Ico (0 : ℤ) (x : ℤ))
    (fun j => if 0 ≤ j ∧ x.testBit j.toNat then 1 else 0) (by
      intro j hj
      by_contra hcon
      rw [Finset.mem_Ico] at hcon
      apply hj
      have h : ¬ (0 ≤ j ∧ x.testBit j.toNat = true) := by
        rintro ⟨h0, hb⟩
        have h1 := Nat.ge_two_pow_of_testBit hb
        have h2 : j.toNat < 2 ^ j.toNat := Nat.lt_two_pow_self
        omega
      simp [h])

/-- The cell `j` of the finite configuration of a number. -/
theorem ofBits_apply (x : ℕ) (j : ℤ) :
    ofBits x j = if 0 ≤ j ∧ x.testBit j.toNat then 1 else 0 := by
  simp [ofBits, Finsupp.onFinset_apply]

/-- A nonzero number is a nonzero finite configuration. -/
private theorem ofBits_ne_zero {x : ℕ} (hx : x ≠ 0) : ofBits x ≠ 0 := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hx
  intro h
  have h1 := congrArg (fun z : FiniteConfiguration => z (i : ℤ)) h
  simp only [ofBits_apply, Int.toNat_natCast, hi, FunLike.coe_zero, Pi.zero_apply] at h1
  simp at h1

end FiniteConfiguration

/-- **The window of a number at a place, as a number**: the bit `k` of it is the bit `i + k` of the
number for `0 ≤ i + k` and `k < L`, and it is `0` at the cells left of `0`. -/
def natWindow (L x : ℕ) (i : ℤ) : ℕ :=
  if 0 ≤ i then (x >>> i.toNat) % 2 ^ L else (x <<< (-i).toNat) % 2 ^ L

/-- **A number below `2 ^ L` as a window of `L` cells**: the cell `k` is the bit `k`. -/
def natWindowVec (L w : ℕ) : Fin L → ZMod 2 := fun k => if w.testBit k then 1 else 0

/-- **The window of a number at a place**: the window of `L` cells at `i` of the finite
configuration of the number `x` is the window of the number `natWindow L x i`. -/
theorem FiniteConfiguration.windowAt_ofBits (L x : ℕ) (i : ℤ) :
    (FiniteConfiguration.ofBits x).windowAt L i = natWindowVec L (natWindow L x i) := by
  funext k
  have hk := k.isLt
  simp only [FiniteConfiguration.windowAt, FiniteConfiguration.ofBits_apply, natWindowVec]
  by_cases hi : 0 ≤ i
  · simp only [natWindow, hi, ↓reduceIte]
    have e : (i + ((k : ℕ) : ℤ)).toNat = i.toNat + (k : ℕ) := by omega
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, e, hk, decide_true,
      Bool.true_and]
    have h0 : 0 ≤ i + ((k : ℕ) : ℤ) := by omega
    simp only [h0, true_and]
  · simp only [natWindow, hi, ↓reduceIte]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hk, decide_true, Bool.true_and]
    by_cases hc : 0 ≤ i + ((k : ℕ) : ℤ)
    · have e : (i + ((k : ℕ) : ℤ)).toNat = (k : ℕ) - (-i).toNat := by omega
      have h1 : decide ((k : ℕ) ≥ (-i).toNat) = true := by simp; omega
      simp only [hc, true_and, h1, Bool.true_and, e]
    · have h1 : decide ((k : ℕ) ≥ (-i).toNat) = false := by simp; omega
      simp only [hc, false_and, ↓reduceIte, h1, Bool.false_and, Bool.false_eq_true]

/-- **What a sliding block code reads at a place of a number**: its local rule at the window of
the number there, read as a window. -/
theorem FiniteConfiguration.blockCode_ofBits_apply (L : ℕ) (g : (Fin L → ZMod 2) → ZMod 2)
    (hg : g 0 = 0) (x : ℕ) (i : ℤ) :
    FiniteConfiguration.blockCode L g hg (FiniteConfiguration.ofBits x) i =
      g (natWindowVec L (natWindow L x i)) := by
  rw [FiniteConfiguration.blockCode_apply_windowAt, FiniteConfiguration.windowAt_ofBits]

/-- The window of the number `0` is the zero window. -/
private theorem natWindowVec_zero (L : ℕ) : natWindowVec L 0 = 0 := by
  funext k
  simp [natWindowVec]

/-- A window of `L` cells is determined by the number below `2 ^ L` that holds it. -/
private theorem natWindowVec_injOn (L : ℕ) {w w' : ℕ} (hw : w < 2 ^ L) (hw' : w' < 2 ^ L)
    (h : natWindowVec L w = natWindowVec L w') : w = w' := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < L
  · have h1 := congrFun h ⟨k, hk⟩
    simp only [natWindowVec] at h1
    cases e1 : w.testBit k <;> cases e2 : w'.testBit k <;> simp_all
  · have hk' : L ≤ k := by omega
    have e1 : w.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) hk'))
    have e2 : w'.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hw' (Nat.pow_le_pow_right (by norm_num) hk'))
    rw [e1, e2]

/-- Every window of `L` cells is held by a number below `2 ^ L`. -/
private theorem natWindowVec_surjective (L : ℕ) (v : Fin L → ZMod 2) :
    ∃ w, w < 2 ^ L ∧ natWindowVec L w = v := by
  let e : Fin (2 ^ L) → (Fin L → ZMod 2) := fun w => natWindowVec L w
  have hinj : Function.Injective e := fun a b h => Fin.ext (natWindowVec_injOn L a.isLt b.isLt h)
  have hbij : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, by simp⟩
  obtain ⟨w, hw⟩ := hbij.2 v
  exact ⟨w, w.isLt, hw⟩

/-! ## A number run by the rule -/

/-- The list of cells that a number holds. -/
private def natList (x : ℕ) : List (ZMod 2) :=
  (List.range x).map fun j => if x.testBit j then 1 else 0

private theorem natList_getD (x j : ℕ) :
    (natList x).getD j 0 = if x.testBit j then 1 else 0 := by
  by_cases hj : j < x
  · simp [natList, List.getD_eq_getElem?_getD, hj]
  · have h1 : x.testBit j = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [natList, List.getD_eq_getElem?_getD, hj, h1]

/-- The number of the list of a number is the number. -/
private theorem listNat_natList (x : ℕ) : listNat (natList x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [listNat_testBit, natList_getD]
  cases x.testBit i <;> simp

/-- The finite configuration of a number is the configuration of its list read from cell `0`. -/
private theorem ofBits_eq_listSeed (x : ℕ) :
    FiniteConfiguration.ofBits x = listSeed (natList x) := by
  apply DFunLike.coe_injective
  funext j
  rw [coe_listSeed, FiniteConfiguration.ofBits_apply]
  simp only [listConfig, listVal, sub_zero, natList_getD]
  by_cases hj : 0 ≤ j <;> simp [hj]

/-- **Two numbers that the rule makes equal after `n` steps, at the offset `n`, are finite
configurations that merge.** -/
private theorem merges_ofBits (r : ℕ) (hq : wolframRule r 0 0 0 = 0) (x y n : ℕ)
    (h : natRun r n (x <<< n) = natRun r n (y <<< n)) :
    Nonautonomous.Merges (LocalRule.finRule (wolframRule r) hq) (FiniteConfiguration.ofBits x)
      (FiniteConfiguration.ofBits y) := by
  refine ⟨n, ?_⟩
  ext j
  rw [ofBits_eq_listSeed, ofBits_eq_listSeed]
  by_cases hj : 0 ≤ j + n
  · have e1 := cellZ_natRun r hq (natList x) n n le_rfl j
    have e2 := cellZ_natRun r hq (natList y) n n le_rfl j
    rw [listNat_natList] at e1 e2
    rw [← e1, ← e2, h]
  · rw [iterate_zero_of_lt (wolframRule r) hq (natList x) n j (by omega),
      iterate_zero_of_lt (wolframRule r) hq (natList y) n j (by omega)]

/-! ## The check on lists of numbers -/

/-- **The check of a list of steps on numbers.** A step `(x, y, n, i)` is accepted when `x` and `y`
are nonzero, `n` steps of the quiescent rule of Wolfram's number `r` make them equal (the check runs
the rule on each number shifted `n` cells, so that no step reads left of the number), and the window
of `y` at `i` is among the windows reached, to which it adds the window of `x` at `i`; the list is
accepted when every window of `L` cells is reached, the zero window from the start. -/
def natMergeStepsCheck (r L : ℕ) (steps : List (ℕ × ℕ × ℕ × ℤ)) : Bool :=
  go [0] steps
where
  /-- The check from the windows already reached, held as numbers. -/
  go (known : List ℕ) : List (ℕ × ℕ × ℕ × ℤ) → Bool
    | [] => (List.range (2 ^ L)).all (known.contains ·)
    | (x, y, n, i) :: rest =>
      (x != 0) && (y != 0) && (natRun r n (x <<< n) == natRun r n (y <<< n)) &&
        known.contains (natWindow L y i) && go (natWindow L x i :: known) rest

/-- What the check says of each step: both numbers nonzero and made equal by the rule. -/
private theorem go_facts (r L : ℕ) :
    ∀ (steps : List (ℕ × ℕ × ℕ × ℤ)) (known : List ℕ),
      natMergeStepsCheck.go r L known steps = true →
      ∀ x y n i, (x, y, n, i) ∈ steps →
        x ≠ 0 ∧ y ≠ 0 ∧ natRun r n (x <<< n) = natRun r n (y <<< n)
  | [], _, _, _, _, _, _, hmem => by simp at hmem
  | (a, b, m, j) :: rest, known, h, x, y, n, i, hmem => by
    simp only [natMergeStepsCheck.go, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, hab⟩, _⟩, hrest⟩ := h
    rcases List.mem_cons.mp hmem with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      exact ⟨ha, hb, hab⟩
    · exact go_facts r L rest _ hrest x y n i h1

/-- The windows reached after a list of numbers, as a set of windows. -/
private def reached (L : ℕ) (known : List ℕ) : Set (Fin L → ZMod 2) :=
  {v | ∃ w ∈ known, natWindowVec L w = v}

private theorem reached_cons (L a : ℕ) (known : List ℕ) :
    reached L (a :: known) = insert (natWindowVec L a) (reached L known) := by
  ext v
  simp only [reached, List.mem_cons, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨w, rfl | hw, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨w, hw, rfl⟩
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨w, Or.inr hw, rfl⟩

/-- **The list of finite configurations of a list of numbers.** -/
private noncomputable def natSteps (steps : List (ℕ × ℕ × ℕ × ℤ)) :
    List (FiniteConfiguration × FiniteConfiguration × ℤ) :=
  steps.map fun st => (FiniteConfiguration.ofBits st.1, FiniteConfiguration.ofBits st.2.1, st.2.2.2)

/-- What the check says of the windows: an accepted list of numbers is an accepted list of finite
configurations, from the windows reached. -/
private theorem go_accepted (r L : ℕ) :
    ∀ (steps : List (ℕ × ℕ × ℕ × ℤ)) (known : List ℕ),
      natMergeStepsCheck.go r L known steps = true →
      MergeStepsAccepted L (natSteps steps) (reached L known)
  | [], known, h => by
    simp only [natMergeStepsCheck.go, List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
    intro v
    obtain ⟨w, hw, rfl⟩ := natWindowVec_surjective L v
    exact ⟨w, h w hw, rfl⟩
  | (x, y, n, i) :: rest, known, h => by
    simp only [natMergeStepsCheck.go, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
      List.contains_iff_mem] at h
    obtain ⟨⟨_, hy⟩, hrest⟩ := h
    have ih := go_accepted r L rest _ hrest
    rw [reached_cons] at ih
    refine ⟨?_, ?_⟩
    · rw [FiniteConfiguration.windowAt_ofBits]
      exact ⟨_, hy, rfl⟩
    · rw [FiniteConfiguration.windowAt_ofBits]
      exact ih

/-- The state of a number lies in the light cone of any window at a stage past its cells. -/
private theorem ofBits_mem_lightCone (m x : ℕ) : FiniteConfiguration.ofBits x ∈ lightCone m x := by
  intro j hj
  have h := Finsupp.support_onFinset_subset hj
  rw [Finset.mem_Ico] at h
  constructor <;> omega

private theorem lightCone_mono {m t t' : ℕ} (h : t ≤ t') : lightCone m t ⊆ lightCone m t' := by
  intro s hs j hj
  have := hs j hj
  constructor <;> omega

/-- **A list of numbers lies in the light cone of any window at some stage.** -/
private theorem exists_mem_lightCone (m : ℕ) :
    ∀ (steps : List (ℕ × ℕ × ℕ × ℤ)), ∃ t, ∀ x y n i, (x, y, n, i) ∈ steps →
      FiniteConfiguration.ofBits x ∈ lightCone m t ∧ FiniteConfiguration.ofBits y ∈ lightCone m t
  | [] => ⟨0, fun _ _ _ _ h => by simp at h⟩
  | (a, b, k, j) :: rest => by
    obtain ⟨t, ht⟩ := exists_mem_lightCone m rest
    refine ⟨max (max a b) t, fun x y n i hmem => ?_⟩
    rcases List.mem_cons.mp hmem with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      exact ⟨lightCone_mono (by omega) (ofBits_mem_lightCone m x),
        lightCone_mono (by omega) (ofBits_mem_lightCone m y)⟩
    · exact ⟨lightCone_mono (by omega) (ht x y n i h1).1,
        lightCone_mono (by omega) (ht x y n i h1).2⟩

/-- **The hypotheses of the merge-steps statement, from an accepted list of numbers**: the pairs
merge, the list is accepted, and every state of the list lies in the fiber at some stage. -/
private theorem natSteps_hyps (r L : ℕ) (steps : List (ℕ × ℕ × ℕ × ℤ))
    (hq : wolframRule r 0 0 0 = 0)
    (hgrow : ∀ s : FiniteConfiguration, s ≠ 0 →
      s ∈ Nonautonomous.GrowingPart (LocalRule.finRule (wolframRule r) hq)
        FiniteConfiguration.diam)
    (hcheck : natMergeStepsCheck r L steps = true) (m : ℕ) :
    ∃ t : ℕ,
      (∀ x y i, (x, y, i) ∈ natSteps steps →
        Nonautonomous.Merges (LocalRule.finRule (wolframRule r) hq) x y) ∧
      MergeStepsAccepted L (natSteps steps) {0} ∧
      (∀ x y i, (x, y, i) ∈ natSteps steps →
        x ∈ lightCone m t ∩ Nonautonomous.GrowingPart (LocalRule.finRule (wolframRule r) hq)
          FiniteConfiguration.diam ∧
        y ∈ lightCone m t ∩ Nonautonomous.GrowingPart (LocalRule.finRule (wolframRule r) hq)
          FiniteConfiguration.diam) := by
  obtain ⟨t, ht⟩ := exists_mem_lightCone m steps
  have hfacts := go_facts r L steps [0] hcheck
  refine ⟨t, ?_, ?_, ?_⟩
  · intro x y i hxy
    simp only [natSteps, List.mem_map, Prod.mk.injEq] at hxy
    obtain ⟨⟨a, b, n, j⟩, hmem, rfl, rfl, rfl⟩ := hxy
    exact merges_ofBits r hq a b n (hfacts a b n j hmem).2.2
  · have h0 := go_accepted r L steps [0] hcheck
    have e : reached L [0] = {0} := by
      ext v
      simp [reached, natWindowVec_zero, eq_comm]
    rwa [e] at h0
  · intro x y i hxy
    simp only [natSteps, List.mem_map, Prod.mk.injEq] at hxy
    obtain ⟨⟨a, b, n, j⟩, hmem, rfl, rfl, rfl⟩ := hxy
    have hf := hfacts a b n j hmem
    exact ⟨⟨(ht a b n j hmem).1, hgrow _ (FiniteConfiguration.ofBits_ne_zero hf.1)⟩,
      ⟨(ht a b n j hmem).2, hgrow _ (FiniteConfiguration.ofBits_ne_zero hf.2.1)⟩⟩

/-- **A sliding block code with an injective law is zero when the check accepts a list of
numbers**: at a quiescent rule of Wolfram's number `r` where every nonzero finite configuration is
in the growing part under the support diameter, if `natMergeStepsCheck` accepts a list, every
sliding block code of window `L` whose local rule sends the zero window to zero, a semiconjugacy
with an injective law on the light cone of any window restricted to the growing part, has the zero
local rule. The states of the list lie in the light cone at a stage past their cells. -/
theorem blockCode_eq_zero_of_natMergeStepsCheck (r L : ℕ) (steps : List (ℕ × ℕ × ℕ × ℤ))
    (hq : wolframRule r 0 0 0 = 0)
    (hgrow : ∀ s : FiniteConfiguration, s ≠ 0 →
      s ∈ Nonautonomous.GrowingPart (LocalRule.finRule (wolframRule r) hq)
        FiniteConfiguration.diam)
    (hcheck : natMergeStepsCheck r L steps = true) (m : ℕ)
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule (wolframRule r) hq) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone m t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule (wolframRule r) hq)
          FiniteConfiguration.diam)) :
    g = 0 := by
  obtain ⟨t, hmerge, hacc, hmem⟩ := natSteps_hyps r L steps hq hgrow hcheck m
  exact blockCode_eq_zero_of_mergeSteps (wolframRule r) hq g hg (natSteps steps) hmerge hacc hF
    (Nonautonomous.positivelyInvariant_growingPart (size := FiniteConfiguration.diam)
      (positivelyInvariant_lightCone_finRule (wolframRule r) hq m)) hsq t hmem

/-! ## The hypotheses hold together -/

/-- The zero local rule is a semiconjugacy from every rule's update to the identity. -/
private theorem semiconj_zero_code (f : LocalRule) (hq : f 0 0 0 = 0) (L : ℕ)
    (Ω : ℕ → Set FiniteConfiguration) :
    Nonautonomous.Semiconj (LocalRule.finRule f hq) id
      (fun _ => FiniteConfiguration.blockCode L (0 : (Fin L → ZMod 2) → ZMod 2)
        (Pi.zero_apply _)) Ω := by
  intro t s _
  ext i
  change FiniteConfiguration.blockCode L (0 : (Fin L → ZMod 2) → ZMod 2) (Pi.zero_apply _)
      (LocalRule.finRule f hq s) i =
    FiniteConfiguration.blockCode L (0 : (Fin L → ZMod 2) → ZMod 2) (Pi.zero_apply _) s i
  rw [FiniteConfiguration.blockCode_apply, FiniteConfiguration.blockCode_apply]
  rfl

/-- **The hypotheses of the merge-steps statement hold together**, at table `18` with window `1`,
the list holding the one step of the numbers `7` and `5` at the place `1`, the zero local rule, the
identity as the law and the light cone of the one-cell window restricted to the growing part at
some stage: the table is quiescent, the pair merges, the list is accepted, the law is injective, the
fibers are positively invariant, the code is a semiconjugacy and the states of the list lie in a
fiber. The conclusion forces the local rule to be zero, so this shows only that the hypotheses are
consistent. -/
theorem blockCode_eq_zero_of_mergeSteps_nonvacuous :
    ∃ (hq : wolframRule 18 0 0 0 = 0) (t : ℕ),
      (∀ x y i, (x, y, i) ∈
          [(FiniteConfiguration.ofBits 7, FiniteConfiguration.ofBits 5, (1 : ℤ))] →
        Nonautonomous.Merges (LocalRule.finRule (wolframRule 18) hq) x y) ∧
      MergeStepsAccepted 1 [(FiniteConfiguration.ofBits 7, FiniteConfiguration.ofBits 5, 1)] {0} ∧
      (0 : (Fin 1 → ZMod 2) → ZMod 2) 0 = 0 ∧
      Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
      Nonautonomous.PositivelyInvariant (LocalRule.finRule (wolframRule 18) hq)
        (fun t => lightCone 1 t ∩ Nonautonomous.GrowingPart
          (LocalRule.finRule (wolframRule 18) hq) FiniteConfiguration.diam) ∧
      Nonautonomous.Semiconj (LocalRule.finRule (wolframRule 18) hq) id
        (fun _ => FiniteConfiguration.blockCode 1 (0 : (Fin 1 → ZMod 2) → ZMod 2)
          (Pi.zero_apply _))
        (fun t => lightCone 1 t ∩ Nonautonomous.GrowingPart
          (LocalRule.finRule (wolframRule 18) hq) FiniteConfiguration.diam) ∧
      ∀ x y i, (x, y, i) ∈
          [(FiniteConfiguration.ofBits 7, FiniteConfiguration.ofBits 5, (1 : ℤ))] →
        x ∈ (fun t => lightCone 1 t ∩ Nonautonomous.GrowingPart
          (LocalRule.finRule (wolframRule 18) hq) FiniteConfiguration.diam) t ∧
        y ∈ (fun t => lightCone 1 t ∩ Nonautonomous.GrowingPart
          (LocalRule.finRule (wolframRule 18) hq) FiniteConfiguration.diam) t := by
  have hq : wolframRule 18 0 0 0 = 0 := by decide
  have hcheck : natMergeStepsCheck 18 1 mergeSteps18w1 = true := by decide +kernel
  have hgrow : ∀ s : FiniteConfiguration, s ≠ 0 →
      s ∈ Nonautonomous.GrowingPart (LocalRule.finRule (wolframRule 18) hq)
        FiniteConfiguration.diam :=
    fun s hs => mem_growingPart_of_ne_zero_of_endTaps (wolframRule 18) hq (by decide) hs
  obtain ⟨t, hmerge, hacc, hmem⟩ := natSteps_hyps 18 1 mergeSteps18w1 hq hgrow hcheck 1
  have hsteps : natSteps mergeSteps18w1 =
      [(FiniteConfiguration.ofBits 7, FiniteConfiguration.ofBits 5, (1 : ℤ))] := rfl
  rw [hsteps] at hmerge hacc hmem
  exact ⟨hq, t, hmerge, hacc, Pi.zero_apply _, Function.injective_id,
    Nonautonomous.positivelyInvariant_growingPart (size := FiniteConfiguration.diam)
      (positivelyInvariant_lightCone_finRule (wolframRule 18) hq 1),
    semiconj_zero_code _ hq 1 _, hmem⟩

/-- **The hypotheses of the decided statement hold together**, at table `18` with window `3`: the
check accepts the list of the table at that window, the table is quiescent and every nonzero finite
configuration is in the growing part, the local rule is zero, the law is the identity and the
code is a semiconjugacy on the light cone of the one-cell window restricted to the growing part.
The conclusion forces the local rule to be zero, so this shows only that the hypotheses are
consistent. -/
theorem blockCode_eq_zero_of_natMergeStepsCheck_nonvacuous :
    natMergeStepsCheck 18 3 mergeSteps18w3 = true ∧
      ∃ hq : wolframRule 18 0 0 0 = 0,
        (∀ s : FiniteConfiguration, s ≠ 0 →
          s ∈ Nonautonomous.GrowingPart (LocalRule.finRule (wolframRule 18) hq)
            FiniteConfiguration.diam) ∧
        (0 : (Fin 3 → ZMod 2) → ZMod 2) 0 = 0 ∧
        Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
        Nonautonomous.Semiconj (LocalRule.finRule (wolframRule 18) hq) id
          (fun _ => FiniteConfiguration.blockCode 3 (0 : (Fin 3 → ZMod 2) → ZMod 2)
            (Pi.zero_apply _))
          (fun t => lightCone 1 t ∩ Nonautonomous.GrowingPart
            (LocalRule.finRule (wolframRule 18) hq) FiniteConfiguration.diam) := by
  have hq : wolframRule 18 0 0 0 = 0 := by decide
  exact ⟨by decide +kernel, hq,
    fun s hs => mem_growingPart_of_ne_zero_of_endTaps (wolframRule 18) hq (by decide) hs,
    Pi.zero_apply _, Function.injective_id, semiconj_zero_code _ hq 3 _⟩

end ECA

/-! ## Axiom audit -/

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_mergeSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_mergeSteps

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_mergeSteps_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_mergeSteps_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.windowAt_ofBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.windowAt_ofBits

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.blockCode_ofBits_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.blockCode_ofBits_apply

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_natMergeStepsCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_natMergeStepsCheck

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_natMergeStepsCheck_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_natMergeStepsCheck_nonvacuous

module

public import ECA.ObservedRays
public import ECA.PersistentWord

/-!
# At most one eventually periodic column, at a rule permutive at an end
([RuleSpace] §4 Proposition 4.19)

At a radius-one rule that is permutive at its left end and sends `001` to `1`, a nonzero finite
initial condition has at most one cell whose column is eventually periodic, and at a rule
permutive at its right end that sends `100` to `1` the same holds (Jen 1990, Proposition 3,
credited there to Jen 1986). The statements are instances, at the finite configurations, of
`LocalRuleColumns.eventuallyPeriodic_column_unique_of_left_injective` and its right form
(lean-classical-upstream), through `observedColumn_finRule_eq_column`.

## Main results

* `LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive` and
  `LocalRule.eventuallyPeriodic_observedColumn_unique_of_rightPermutive` — two cells with
  eventually periodic columns are the same cell;
  `LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive_nonvacuous` meets the
  hypotheses of the first at rule `90` and the single seed.
* `LocalRule.not_eventuallyPeriodic_observedWindow_of_leftPermutive` and
  `LocalRule.not_eventuallyPeriodic_observedWindow_of_rightPermutive` — no window of width at
  least `2` is eventually periodic (through `eventuallyPeriodic_observedWindow_iff`).
* `not_eventuallyPeriodic_observedWindow_f30` and `not_eventuallyPeriodic_observedWindow_f86` —
  the instances at rules `30` and `86`.
-/

@[expose] public section

namespace ECA

open LocalRule

/-- A function on `ZMod 2` that takes different values at `0` and `1` is injective. -/
private theorem injective_zmod_two_of_ne {g : ZMod 2 → ZMod 2} (h : g 0 ≠ g 1) :
    Function.Injective g := by
  intro a a' e
  fin_cases a <;> fin_cases a' <;> first | rfl | exact absurd e h | exact absurd e.symm h

/-- A nonzero finite configuration has a least cell in state `1`, and the cells below it are
quiescent. -/
private theorem exists_min_cell {s₀ : FiniteConfiguration} (hs : s₀ ≠ 0) :
    ∃ m : ℤ, (∀ i : ℤ, i < m → ⇑s₀ i = 0) ∧ ⇑s₀ m ≠ 0 := by
  have hne : s₀.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  refine ⟨s₀.support.min' hne, fun i hi => ?_, ?_⟩
  · by_contra hc
    have := Finset.min'_le s₀.support i (Finsupp.mem_support_iff.mpr hc)
    omega
  · exact Finsupp.mem_support_iff.mp (Finset.min'_mem s₀.support hne)

/-- A nonzero finite configuration has a greatest cell in state `1`, and the cells above it are
quiescent. -/
private theorem exists_max_cell {s₀ : FiniteConfiguration} (hs : s₀ ≠ 0) :
    ∃ m : ℤ, (∀ i : ℤ, m < i → ⇑s₀ i = 0) ∧ ⇑s₀ m ≠ 0 := by
  have hne : s₀.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  refine ⟨s₀.support.max' hne, fun i hi => ?_, ?_⟩
  · by_contra hc
    have := Finset.le_max' s₀.support i (Finsupp.mem_support_iff.mpr hc)
    omega
  · exact Finsupp.mem_support_iff.mp (Finset.max'_mem s₀.support hne)

/-- **At most one eventually periodic column, at a rule permutive at the left end**
([RuleSpace] §4 Proposition 4.19; Jen 1990, Proposition 3): if `f` is injective in its left
variable and sends `001` to `1`, a nonzero finite configuration has at most one cell whose
observed column is eventually periodic. An instance of
`LocalRuleColumns.eventuallyPeriodic_column_unique_of_left_injective` at the least cell in
state `1`, the left border moving by `h001`. -/
theorem LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive {f : LocalRule}
    (hq : f 0 0 0 = 0) (hf : f.LeftPermutive) (h001 : f 0 0 1 = 1)
    {s₀ : FiniteConfiguration} (hs : s₀ ≠ 0) {i j : ℤ}
    (hi : DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) s₀ i))
    (hj : DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) s₀ j)) : i = j := by
  obtain ⟨m, hx, hm⟩ := exists_min_cell hs
  rw [observedColumn_finRule_eq_column] at hi hj
  refine LocalRuleColumns.eventuallyPeriodic_column_unique_of_left_injective f 0 hq
    (fun b c => injective_zmod_two_of_ne (hf b c)) (fun c hc => ?_) ⇑s₀ m hx hm hi hj
  have hc1 : c = 1 := by
    revert c; decide
  rw [hc1, h001]
  decide

/-- **At most one eventually periodic column, at a rule permutive at the right end**
([RuleSpace] §4 Proposition 4.19; Jen 1990, Proposition 3): if `f` is injective in its right
variable and sends `100` to `1`, a nonzero finite configuration has at most one cell whose
observed column is eventually periodic. An instance of
`LocalRuleColumns.eventuallyPeriodic_column_unique_of_right_injective` at the greatest cell in
state `1`. -/
theorem LocalRule.eventuallyPeriodic_observedColumn_unique_of_rightPermutive {f : LocalRule}
    (hq : f 0 0 0 = 0) (hf : f.RightPermutive) (h100 : f 1 0 0 = 1)
    {s₀ : FiniteConfiguration} (hs : s₀ ≠ 0) {i j : ℤ}
    (hi : DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) s₀ i))
    (hj : DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) s₀ j)) : i = j := by
  obtain ⟨m, hx, hm⟩ := exists_max_cell hs
  rw [observedColumn_finRule_eq_column] at hi hj
  refine LocalRuleColumns.eventuallyPeriodic_column_unique_of_right_injective f 0 hq
    (fun a b => injective_zmod_two_of_ne (hf a b)) (fun a ha => ?_) ⇑s₀ m hx hm hi hj
  have ha1 : a = 1 := by
    revert a; decide
  rw [ha1, h100]
  decide

/-- The joint-satisfiability witness for
`LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive`'s hypotheses: the rule `f90`
from the single seed, with `i = j = 0`, the column at the seed's cell being eventually periodic. -/
theorem LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive_nonvacuous :
    f90 0 0 0 = 0 ∧ f90.LeftPermutive ∧ f90 0 0 1 = 1 ∧
      (Finsupp.single (0 : ℤ) (1 : ZMod 2) : FiniteConfiguration) ≠ 0 ∧
      DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f90 hq90) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 0) ∧
      DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f90 hq90) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 0) := by
  have hcol : DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f90 hq90) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 0) := by
    rw [observedColumn_finRule_eq_column, Finsupp.coe_single]
    exact LocalRuleColumns.eventuallyPeriodic_column_unique_of_left_injective_nonvacuous.2.2.2.2.2.1
  refine ⟨hq90, ?_, by decide, ?_, hcol, hcol⟩
  · intro b c
    revert b c
    decide
  · intro h
    have := congrArg (fun s : FiniteConfiguration => s 0) h
    simp at this

/-- **No window of width at least `2` is eventually periodic, at a rule permutive at the left
end** ([RuleSpace] §4 Proposition 4.19): by the window form `eventuallyPeriodic_observedWindow_iff`
the two end columns would both be eventually periodic, at the different cells `a` and
`a + (m + 1)`. -/
theorem LocalRule.not_eventuallyPeriodic_observedWindow_of_leftPermutive {f : LocalRule}
    (hq : f 0 0 0 = 0) (hf : f.LeftPermutive) (h001 : f 0 0 1 = 1)
    {s₀ : FiniteConfiguration} (hs : s₀ ≠ 0) (a : ℤ) (m : ℕ) :
    ¬ DrivenColumns.EventuallyPeriodic (observedWindow (finRule f hq) s₀ a (m + 2)) := by
  intro h
  obtain ⟨h1, h2⟩ := (eventuallyPeriodic_observedWindow_iff f hq s₀ a (m + 1)).mp h
  have := LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive hq hf h001 hs h1 h2
  omega

/-- **No window of width at least `2` is eventually periodic, at a rule permutive at the right
end**, the mirror. -/
theorem LocalRule.not_eventuallyPeriodic_observedWindow_of_rightPermutive {f : LocalRule}
    (hq : f 0 0 0 = 0) (hf : f.RightPermutive) (h100 : f 1 0 0 = 1)
    {s₀ : FiniteConfiguration} (hs : s₀ ≠ 0) (a : ℤ) (m : ℕ) :
    ¬ DrivenColumns.EventuallyPeriodic (observedWindow (finRule f hq) s₀ a (m + 2)) := by
  intro h
  obtain ⟨h1, h2⟩ := (eventuallyPeriodic_observedWindow_iff f hq s₀ a (m + 1)).mp h
  have := LocalRule.eventuallyPeriodic_observedColumn_unique_of_rightPermutive hq hf h100 hs h1 h2
  omega

/-- **No window of width at least `2` of rule `30` is eventually periodic**, from any nonzero
finite configuration (Jen 1990): rule `30` is permutive at the left end and sends `001` to `1`. -/
theorem not_eventuallyPeriodic_observedWindow_f30 {s₀ : FiniteConfiguration} (hs : s₀ ≠ 0)
    (a : ℤ) (m : ℕ) :
    ¬ DrivenColumns.EventuallyPeriodic (observedWindow (finRule f30 hq30) s₀ a (m + 2)) :=
  LocalRule.not_eventuallyPeriodic_observedWindow_of_leftPermutive hq30
    (by intro b c; revert b c; decide) (by decide) hs a m

/-- **No window of width at least `2` of rule `86` is eventually periodic**, from any nonzero
finite configuration (Jen 1990): rule `86` is permutive at the right end and sends `100` to `1`. -/
theorem not_eventuallyPeriodic_observedWindow_f86 {s₀ : FiniteConfiguration} (hs : s₀ ≠ 0)
    (a : ℤ) (m : ℕ) :
    ¬ DrivenColumns.EventuallyPeriodic (observedWindow (finRule f86 hq86) s₀ a (m + 2)) :=
  LocalRule.not_eventuallyPeriodic_observedWindow_of_rightPermutive hq86
    (by intro a b; revert a b; decide) (by decide) hs a m

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.eventuallyPeriodic_observedColumn_unique_of_rightPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.eventuallyPeriodic_observedColumn_unique_of_rightPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.not_eventuallyPeriodic_observedWindow_of_leftPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.not_eventuallyPeriodic_observedWindow_of_leftPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.not_eventuallyPeriodic_observedWindow_of_rightPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.not_eventuallyPeriodic_observedWindow_of_rightPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedWindow_f30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedWindow_f30

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedWindow_f86' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedWindow_f86

end ECA

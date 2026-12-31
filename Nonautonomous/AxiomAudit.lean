module

public import Nonautonomous.MergeQuotient
public import Nonautonomous.GrowingFactor

/-!
# Axiom audit for the `Nonautonomous` library root

Each `#guard_msgs in #print axioms …` below fails the build if the axiom set of the named
declaration of the nonautonomous kernel drifts from the asserted one: the merge quotient, its
injective law, the universality of the quotient map among semiconjugate factor maps, and the
fibers it represents.
-/

@[expose] public section

-- The nonautonomous kernel (`Nonautonomous/MergeQuotient.lean`): the merge quotient carries a
-- factor map with an injective law, built from any update alone with no hypothesis, and every
-- semiconjugate factor map with an injective law factors through it (universality).
set_option linter.style.longLine false in
/-- info: 'Nonautonomous.mergeLaw_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.mergeLaw_injective

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.semiconj_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.semiconj_merge

/-- info: 'Nonautonomous.Semiconj.merges_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.Semiconj.merges_invariant

/-- info: 'Nonautonomous.Semiconj.eq_of_iterate_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.Semiconj.eq_of_iterate_eq

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.Semiconj.eq_of_iterate_eq_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.Semiconj.eq_of_iterate_eq_nonvacuous

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.exists_mergeMk_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.exists_mergeMk_injective

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.positivelyInvariant_mergeFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.positivelyInvariant_mergeFiber

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.mergeFiber_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.mergeFiber_injOn

/-- info: 'Nonautonomous.merges_iff_eq_of_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.merges_iff_eq_of_injective

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.mergeMk_bijective_of_injective' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.mergeMk_bijective_of_injective

-- Proper growing factor maps (`Nonautonomous/GrowingFactor.lean`).

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.IsProperGrowingFactor.mem_growingPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.IsProperGrowingFactor.mem_growingPart

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.IsProperGrowingFactor.growingPart_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.IsProperGrowingFactor.growingPart_nonempty

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.not_isProperGrowingFactor_of_growingPart_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.not_isProperGrowingFactor_of_growingPart_eq_empty

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.not_isProperGrowingFactor_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.not_isProperGrowingFactor_id

/-- info: 'Nonautonomous.not_isProperGrowingFactor_copy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.not_isProperGrowingFactor_copy

set_option linter.style.longLine false in
/-- info: 'Nonautonomous.exists_growing_law_not_sizeControlled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nonautonomous.exists_growing_law_not_sizeControlled

module

public import ECA.WolframNumber
public import ECA.WolframSymmetries
public import ECA.Surjectivity
public import ECA.BlockCode
public import ECA.Rescaling
public import ECA.CheckerboardFront
public import ECA.ForcingTables
public import ECA.HolePairs
public import ECA.WalledTables
public import ECA.EndsDetermine
public import ECA.ConservedReadings
public import ECA.ConservedReadings220
public import ECA.ConservedReadings222
public import ECA.ConservedReadings50
public import ECA.ConservedReadings202
public import ECA.ConservedReadingTuples
public import ECA.TriangleFrame
public import ECA.CoarseGraining
public import ECA.CoarseGrainingLevel
public import ECA.CoarseGrainingAffine
public import ECA.CoarseGrainingPermutive
public import ECA.CoarseGrainingRight
public import ECA.CoarseGrainingWitnesses
public import ECA.RadiusRuleCount
public import ECA.GrowthUndecidable
public import ECA.WalledMachine
public import ECA.TableUndecidable
public import ECA.BlockFactor
public import ECA.BlockFactorCount
public import ECA.ReproductionArrival
public import ECA.LeftEnd
public import ECA.ReproductionArrivalParity
public import ECA.ReproductionArrivalDoubled
public import ECA.ReproductionArrivalRule22
public import ECA.SecondOrder
public import ECA.HitErasure
public import ECA.AdditiveHits
public import ECA.Rule150Hits
public import ECA.ClearingHits
public import ECA.PatchHits
public import ECA.BoundedHits
public import ECA.SeededHits
public import ECA.FixedColumnHits
public import ECA.Rule94Hits
public import ECA.GuardedHits
public import ECA.Rule126Hits
public import ECA.TranslationClasses
public import ECA.ScheduleCount
public import ECA.FiniteObserver
public import ECA.MirrorHits
public import ECA.BlockingHits
public import ECA.FactorCountObserver
public import ECA.BlockingHitsLater
public import ECA.KinkObserver
public import ECA.ParitySuffixObserver

/-!
# Axiom audit for the `ECA` library root

Each `#guard_msgs in #print axioms …` below fails the build if the axiom set of the named
declaration drifts from the asserted one.
-/

@[expose] public section

-- The Wolfram numeral and the growth census (`ECA/WolframNumber.lean`).
/-- info: 'ECA.LocalRule.ofWolfram_eq_ruleOfNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_eq_ruleOfNat

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_eq_wolframRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_eq_wolframRule

/-- info: 'ECA.bitNat_le_one' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.bitNat_le_one

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_mirrorNum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_mirrorNum_apply

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_mirrorNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_mirrorNum

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_complementNum_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_complementNum_apply

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_complementNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_complementNum

/-- info: 'ECA.card_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_additive

/-- info: 'ECA.LocalRule.ofWolfram_94' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_94

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_122' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_122

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_126' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_126

/-- info: 'ECA.LocalRule.ofWolfram_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_22

/-- info: 'ECA.LocalRule.ofWolfram_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_18

/-- info: 'ECA.LocalRule.ofWolfram_90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_90

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_150' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_150

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_202

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_106' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_106

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_166' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_166

/-- info: 'ECA.LocalRule.ofWolfram_38' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_38

/-- info: 'ECA.LocalRule.ofWolfram_46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_46

/-- info: 'ECA.LocalRule.ofWolfram_66' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_66

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_174' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_174

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_226' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_226

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_194' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_194

/-- info: 'ECA.LocalRule.ofWolfram_98' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_98

/-- info: 'ECA.LocalRule.ofWolfram_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_26

/-- info: 'ECA.LocalRule.ofWolfram_60' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_60

/-- info: 'ECA.LocalRule.ofWolfram_82' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_82

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_102' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_102

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_146' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_146

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_218' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_218

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_120' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_120

/-- info: 'ECA.LocalRule.ofWolfram_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_14

/-- info: 'ECA.LocalRule.ofWolfram_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_6

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_142' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_142

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_134' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_134

/-- info: 'ECA.LocalRule.ofWolfram_74' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_74

/-- info: 'ECA.LocalRule.ofWolfram_30' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_30

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_210' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_210

/-- info: 'ECA.LocalRule.ofWolfram_86' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_86

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_154' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_154

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_170' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_170

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofWolfram_240' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_240

set_option linter.style.longLine false in
/-- info: 'ECA.f120_eq_mirrorRule_f106' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.f120_eq_mirrorRule_f106

set_option linter.style.longLine false in
/-- info: 'ECA.growingWidth_lightCone_eq_zero_of_diamBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growingWidth_lightCone_eq_zero_of_diamBounded

/-- info: 'ECA.growth_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growth_census

set_option linter.style.longLine false in
/-- info: 'ECA.growth_census_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growth_census_nonvacuous

-- The symmetries of the elementary rules (`ECA/WolframSymmetries.lean`).
/-- info: 'ECA.card_classes_ofWolfram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_classes_ofWolfram

/-- info: 'ECA.iterate_lineRule_mirrorRule_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_lineRule_mirrorRule_reflect

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_lineRule_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_lineRule_complement

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_lineRule_ofWolfram_mirrorNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_lineRule_ofWolfram_mirrorNum

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_lineRule_ofWolfram_complementNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_lineRule_ofWolfram_complementNum

/-- info: 'ECA.quiescent_complementNum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.quiescent_complementNum_iff

set_option linter.style.longLine false in
/-- info: 'ECA.card_quiescent_complementNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_quiescent_complementNum

/-- info: 'ECA.card_leftPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_leftPermutive

/-- info: 'ECA.card_rightPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_rightPermutive

/-- info: 'ECA.permutive_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.permutive_both

set_option linter.style.longLine false in
/-- info: 'ECA.card_permutiveEnd_ofWolfram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_permutiveEnd_ofWolfram

set_option linter.style.longLine false in
/-- info: 'ECA.rightPermutive_mirrorNum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.rightPermutive_mirrorNum

set_option linter.style.longLine false in
/-- info: 'ECA.card_permutiveEnd_eq_card_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_permutiveEnd_eq_card_numbers

set_option linter.style.longLine false in
/-- info: 'ECA.bijective_lineRule_ofWolfram_204' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.bijective_lineRule_ofWolfram_204

set_option linter.style.longLine false in
/-- info: 'ECA.bijective_lineRule_ofWolfram_170' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.bijective_lineRule_ofWolfram_170

set_option linter.style.longLine false in
/-- info: 'ECA.bijective_lineRule_ofWolfram_240' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.bijective_lineRule_ofWolfram_240

set_option linter.style.longLine false in
/-- info: 'ECA.bijective_lineRule_ofWolfram_51' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.bijective_lineRule_ofWolfram_51

set_option linter.style.longLine false in
/-- info: 'ECA.bijective_lineRule_ofWolfram_85' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.bijective_lineRule_ofWolfram_85

set_option linter.style.longLine false in
/-- info: 'ECA.bijective_lineRule_ofWolfram_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.bijective_lineRule_ofWolfram_15

set_option linter.style.longLine false in
/-- info: 'ECA.growingWidth_lightCone_ofWolfram_204_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growingWidth_lightCone_ofWolfram_204_eq_zero

set_option linter.style.longLine false in
/-- info: 'ECA.not_surjective_of_hasNoPreimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_surjective_of_hasNoPreimage

set_option linter.style.longLine false in
/-- info: 'ECA.not_surjective_lineRule_ofWolfram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_surjective_lineRule_ofWolfram

set_option linter.style.longLine false in
/-- info: 'ECA.not_injective_of_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_injective_of_collision

set_option linter.style.longLine false in
/-- info: 'ECA.injective_lineRule_ofWolfram_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.injective_lineRule_ofWolfram_iff

set_option linter.style.longLine false in
/-- info: 'ECA.bijective_lineRule_ofWolfram_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.bijective_lineRule_ofWolfram_iff

set_option linter.style.longLine false in
/-- info: 'ECA.card_support_finRule_ofWolfram_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_support_finRule_ofWolfram_iff

set_option linter.style.longLine false in
/-- info: 'ECA.card_support_finRule_ofWolfram_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_support_finRule_ofWolfram_le_iff

-- The sliding block code of rule `222`'s holes (`ECA/HolePairs.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.holePairs_finRule_f222' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.holePairs_finRule_f222

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.holePairs_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.holePairs_translate

-- The sliding block codes a step conserves (`ECA/BlockCode.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_finRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_finRule

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_finRule_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_finRule_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_f206' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_f206

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_f220' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_f220

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_f202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_f202

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_f216' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_f216

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_f50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_f50

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_f178' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_f178

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_finRule_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_finRule_carry

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_finRule_carry_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_finRule_carry_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.slipPhases_finRule_f50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.slipPhases_finRule_f50

set_option linter.style.longLine false in
/-- info: 'ECA.slipPhases_finRule_f178' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.slipPhases_finRule_f178

set_option linter.style.longLine false in
/-- info: 'ECA.swap_slipPhases_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.swap_slipPhases_ne

set_option linter.style.longLine false in
/-- info: 'ECA.growingPart_f50_eq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growingPart_f50_eq_ne_zero

set_option linter.style.longLine false in
/-- info: 'ECA.growingPart_f178_eq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growingPart_f178_eq_ne_zero

set_option linter.style.longLine false in
/-- info: 'ECA.growingPart_f206_eq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growingPart_f206_eq_ne_zero

set_option linter.style.longLine false in
/-- info: 'ECA.growingPart_f220_eq_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growingPart_f220_eq_ne_zero

set_option linter.style.longLine false in
/-- info: 'ECA.mem_growingPart_f202_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.mem_growingPart_f202_of_pair

set_option linter.style.longLine false in
/-- info: 'ECA.mem_growingPart_f216_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.mem_growingPart_f216_of_pair

set_option linter.style.longLine false in
/-- info: 'ECA.mem_growingPart_f202_of_pair_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.mem_growingPart_f202_of_pair_nonvacuous

-- Forcing tables conserve no sliding block code but zero (`ECA/ForcingTables.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_leftForcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_leftForcing

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_rightForcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_rightForcing

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_leftForcing_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_leftForcing_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_forcing_load_bearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_forcing_load_bearing

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f242' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f242

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f246' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f246

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f248' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f248

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f250' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f250

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f252' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f252

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f254

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f186' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f186

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f190' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f190

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f234' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f234

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f238' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f238

-- A checkerboard front conserves no sliding block code but zero (`ECA/CheckerboardFront.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_checkerboardFrontLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_checkerboardFrontLeft

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_checkerboardFrontRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_checkerboardFrontRight

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f114' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f114

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_f58' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_f58

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_checkerboardFrontLeft_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_checkerboardFrontLeft_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_checkerboard_load_bearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_checkerboard_load_bearing

-- A wall of two set cells: six tables carry no sliding block code with an injective law
-- (`ECA/WalledTables.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_walled_merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_walled_merges

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_walled_merges_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_walled_merges_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f234' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f234

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f238' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f238

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f248' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f248

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f250' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f250

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f252' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f252

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f254

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_walled_injective_load_bearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_walled_injective_load_bearing

-- Tables `188` and `230` carry no sliding block code with an injective law, given the ends
-- statement.
set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f188' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f188

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f230' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f230

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_window_merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_window_merges

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.blockCode_eq_zero_of_window_merges_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.blockCode_eq_zero_of_window_merges_nonvacuous

-- The ends statement at rule `188`, and tables `188` and `230` carrying no sliding block code with
-- an injective law, with its witnesses.
set_option linter.style.longLine false in
/-- info: 'ECA.endsDetermine_f188' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.endsDetermine_f188

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f188'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f188'

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f230'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f230'

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f188_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f188_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_f230_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_f230_nonvacuous

-- Table `206` fixing every reading of a conserved code under an injective law, with its witness.
set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f206' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f206

set_option linter.style.longLine false in
/-- info: 'ECA.law_apply_blockCode_eq_of_injective_law_f206' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.law_apply_blockCode_eq_of_injective_law_f206

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f206_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f206_nonvacuous

-- Table `220` fixing every reading of a conserved code under an injective law, with its witness.
set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f220' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f220

set_option linter.style.longLine false in
/-- info: 'ECA.law_apply_blockCode_eq_of_injective_law_f220' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.law_apply_blockCode_eq_of_injective_law_f220

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f220_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f220_nonvacuous

-- Table `222` conserving the pattern `10101`, fixing every reading of a conserved code under an
-- injective law, with its witness.
set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_f222' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_f222

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f222' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f222

set_option linter.style.longLine false in
/-- info: 'ECA.law_apply_blockCode_eq_of_injective_law_f222' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.law_apply_blockCode_eq_of_injective_law_f222

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f222_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f222_nonvacuous

-- Tables `50` and `178` fixing every reading of a conserved code under an injective law, at two
-- steps, with their witnesses.
set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_two_eq_of_injective_law_f50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_two_eq_of_injective_law_f50

set_option linter.style.longLine false in
/-- info: 'ECA.law_apply_law_apply_blockCode_eq_of_injective_law_f50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.law_apply_law_apply_blockCode_eq_of_injective_law_f50

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_two_eq_of_injective_law_f50_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_two_eq_of_injective_law_f50_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_two_eq_of_injective_law_f178' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_two_eq_of_injective_law_f178

set_option linter.style.longLine false in
/-- info: 'ECA.law_apply_law_apply_blockCode_eq_of_injective_law_f178' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.law_apply_law_apply_blockCode_eq_of_injective_law_f178

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_two_eq_of_injective_law_f178_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_two_eq_of_injective_law_f178_nonvacuous

-- Tables `202` and `216` fixing every reading of a conserved code under an injective law, with
-- their witnesses.
set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f202

set_option linter.style.longLine false in
/-- info: 'ECA.law_apply_blockCode_eq_of_injective_law_f202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.law_apply_blockCode_eq_of_injective_law_f202

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f202_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f202_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f216' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f216

set_option linter.style.longLine false in
/-- info: 'ECA.law_apply_blockCode_eq_of_injective_law_f216' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.law_apply_blockCode_eq_of_injective_law_f216

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_finRule_eq_of_injective_law_f216_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_finRule_eq_of_injective_law_f216_nonvacuous

-- The readings of a tuple of conserved codes.

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f206' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f206

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f220' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f220

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f222' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f222

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f202

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f216' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f216

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_two_eq_of_injective_law_f50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_two_eq_of_injective_law_f50

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_two_eq_of_injective_law_f178' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_two_eq_of_injective_law_f178

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f206_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f206_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f220_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f220_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f222_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f222_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f202_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f202_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_eq_of_injective_law_f216_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_eq_of_injective_law_f216_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_two_eq_of_injective_law_f50_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_two_eq_of_injective_law_f50_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.blockCodes_finRule_two_eq_of_injective_law_f178_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCodes_finRule_two_eq_of_injective_law_f178_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.slipCodes_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.slipCodes_zero

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.blockCodes_slipCodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.blockCodes_slipCodes

-- The growing part at tables `202` and `216`, a single set cell, and rescalings (`ECA/BlockCode.lean`,
-- `ECA/Rescaling.lean`).

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.not_mem_growingPart_of_noPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.not_mem_growingPart_of_noPair

set_option linter.style.longLine false in
/-- info: 'ECA.growingPart_f202_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growingPart_f202_eq

set_option linter.style.longLine false in
/-- info: 'ECA.growingPart_f216_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.growingPart_f216_eq

set_option linter.style.longLine false in
/-- info: 'ECA.single_not_mem_growingPart_f202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.single_not_mem_growingPart_f202

set_option linter.style.longLine false in
/-- info: 'ECA.single_not_mem_growingPart_f216' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.single_not_mem_growingPart_f216

set_option linter.style.longLine false in
/-- info: 'ECA.single_not_mem_growingPart_f202_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.single_not_mem_growingPart_f202_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.IsLocalMap.support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.IsLocalMap.support_subset

set_option linter.style.longLine false in
/-- info: 'ECA.SimulatedUpToRescaling.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.SimulatedUpToRescaling.refl

set_option linter.style.longLine false in
/-- info: 'ECA.not_rescaling_f222_f254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_rescaling_f222_f254

set_option linter.style.longLine false in
/-- info: 'ECA.not_rescaling_f222_f254_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_rescaling_f222_f254_nonvacuous

-- The triangle of rule `90` and its edge frame.
/-- info: 'ECA.triangleFrame_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.triangleFrame_agrees

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_eq_zero_of_triangleFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_eq_zero_of_triangleFrame

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_eq_zero_of_triangleFrame_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_eq_zero_of_triangleFrame_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror_nonvacuous

/-- info: 'ECA.triangleFrameStep_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.triangleFrameStep_getD

set_option linter.style.longLine false in
/-- info: 'ECA.exists_triangleFrame_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_triangleFrame_of_cert

/-- info: 'ECA.triangleSeed_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.triangleSeed_apply

set_option linter.style.longLine false in
/-- info: 'ECA.exists_triangleFrame_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_triangleFrame_seed

set_option linter.style.longLine false in
/-- info: 'ECA.exists_mirrorFrame_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_mirrorFrame_seed

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_min_f82_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_min_f82_triangle

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_min_f210_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_min_f210_triangle

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_min_f26_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_min_f26_triangle

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_min_f154_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_min_f154_triangle

set_option linter.style.longLine false in
/-- info: 'ECA.triangleFrame_agrees_of_oneParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.triangleFrame_agrees_of_oneParity

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.triangleSeed_eq_listSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.triangleSeed_eq_listSeed

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_triangleSeed_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_triangleSeed_apply

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_min_f82_parityAnchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_min_f82_parityAnchor

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_min_f210_parityAnchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_min_f210_parityAnchor

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_min_f26_parityAnchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_min_f26_parityAnchor

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_min_f154_parityAnchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_min_f154_parityAnchor

set_option linter.style.longLine false in
/-- info: 'ECA.not_triangleFrameCert_f82_zero_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_triangleFrameCert_f82_zero_two

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f82_zero_two_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f82_zero_two_ne_zero

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.superRule_eq_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.superRule_eq_iterate

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_eq

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_top

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_of_projection

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_trivial_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_trivial_of

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.projection_injective_or_const_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.projection_injective_or_const_of

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.lineRule_iterate_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.lineRule_iterate_apply_congr

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.rowStep_cons_cons_cons' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.rowStep_cons_cons_cons

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.rowStep_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.rowStep_length

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.rowTop_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.rowTop_zero

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.rowTop_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.rowTop_succ

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.rowStep_append_three' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.rowStep_append_three

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.superRule_eq_rowTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.superRule_eq_rowTop

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.superRule_last_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.superRule_last_eq

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.LeftPermutive.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.LeftPermutive.apply_eq

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.LeftPermutive.rowTop_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.LeftPermutive.rowTop_cons

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.LeftPermutive.exists_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.LeftPermutive.exists_preimage

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.LeftPermutive.exists_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.LeftPermutive.exists_edge

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.secondSlotSeesFirstCell_of_leftPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.secondSlotSeesFirstCell_of_leftPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.secondSlotSeesFirstCell_of_leftPermutive_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.secondSlotSeesFirstCell_of_leftPermutive_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.not_secondSlotSeesFirstCell_rule90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.not_secondSlotSeesFirstCell_rule90

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.ofFn_superRule_eq_slotMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofFn_superRule_eq_slotMap

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.slotMap_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.slotMap_append

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.slotMap_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.slotMap_snoc

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.slotMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.slotMap_injective

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.leftSlotRelationsAreLevel_of_leftPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.leftSlotRelationsAreLevel_of_leftPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_trivial_of_leftPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_trivial_of_leftPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.projection_injective_or_const_of_leftPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.projection_injective_or_const_of_leftPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_trivial_of_leftPermutive_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_trivial_of_leftPermutive_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.exists_nontrivial_superCongruence_rule90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.exists_nontrivial_superCongruence_rule90

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.superRule_mirrorRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.superRule_mirrorRule

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_mirrorRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_mirrorRule

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_trivial_of_rightPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_trivial_of_rightPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.projection_injective_or_const_of_rightPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.projection_injective_or_const_of_rightPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.isSuperCongruence_trivial_of_rightPermutive_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.isSuperCongruence_trivial_of_rightPermutive_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.permutive_quadratic_wolframRule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.permutive_quadratic_wolframRule_iff

set_option linter.style.longLine false in
/-- info: 'ECA.isSuperCongruence_trivial_wolframRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.isSuperCongruence_trivial_wolframRule

set_option linter.style.longLine false in
/-- info: 'ECA.projection_injective_or_const_wolframRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.projection_injective_or_const_wolframRule

set_option linter.style.longLine false in
/-- info: 'ECA.exists_nontrivial_superCongruence_wolframRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_nontrivial_superCongruence_wolframRule

set_option linter.style.longLine false in
/-- info: 'ECA.exists_nontrivial_superCongruence_wolframRule_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_nontrivial_superCongruence_wolframRule_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_nontrivial_superCongruence_wolframRule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_nontrivial_superCongruence_wolframRule_iff

set_option linter.style.longLine false in
/-- info: 'ECA.exists_coarseGraining_wolframRule_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_coarseGraining_wolframRule_iff

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_rowStepOn_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_rowStepOn_getD

set_option linter.style.longLine false in
/-- info: 'ECA.superRuleOn_eq_iterate_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.superRuleOn_eq_iterate_step

set_option linter.style.longLine false in
/-- info: 'ECA.superRuleOn_affineRule3_three_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.superRuleOn_affineRule3_three_pow

set_option linter.style.longLine false in
/-- info: 'ECA.isSuperCongruenceOn_cellAgree_affineRule3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.isSuperCongruenceOn_cellAgree_affineRule3

set_option linter.style.longLine false in
/-- info: 'ECA.exists_nontrivial_superCongruenceOn_affineRule3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_nontrivial_superCongruenceOn_affineRule3

set_option linter.style.longLine false in
/-- info: 'ECA.addRule3_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.addRule3_eq

set_option linter.style.longLine false in
/-- info: 'ECA.isSuperCongruenceOn_trivial_addRule3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.isSuperCongruenceOn_trivial_addRule3

set_option linter.style.longLine false in
/-- info: 'ECA.isSuperCongruenceOn_trivial_addRule3_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.isSuperCongruenceOn_trivial_addRule3_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.addRule3_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.addRule3_counterexample

-- Local rules of radius `r` (`ECA/RadiusRule.lean`, `ECA/RadiusRuleCount.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.finMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.finMap_apply

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.finMap_ofLocalRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.finMap_ofLocalRule

/-- info: 'ECA.supportDiam_eq_diam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.supportDiam_eq_diam

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.endsMoveOut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.endsMoveOut_iff

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.supportDiam_iterate_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.supportDiam_iterate_ge

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.mem_growingPart_of_endsMoveOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.mem_growingPart_of_endsMoveOut

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.endsMoveOut_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.endsMoveOut_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.not_endsMoveOut_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.not_endsMoveOut_center

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.card_quiescent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.card_quiescent

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.card_endsMoveOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.card_endsMoveOut

/-- info: 'ECA.stallProb_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.stallProb_le

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.one_sub_le_fraction_endsMoveOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.one_sub_le_fraction_endsMoveOut

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.one_sub_le_growingFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.one_sub_le_growingFraction

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.growingFraction_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.growingFraction_le_one

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.tendsto_growingFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.tendsto_growingFraction

-- The rule of a Turing machine and the undecidability of growth (`ECA/MachineRule.lean`,
-- `ECA/GrowthUndecidable.lean`).

/-- info: 'ECA.RadiusRule.quiescent_ofTM0' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.quiescent_ofTM0

/-- info: 'ECA.ofWord_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ofWord_apply

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.mem_growingPart_ofTM0_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.mem_growingPart_ofTM0_iff

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.mem_growingPart_ofTM0_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.mem_growingPart_ofTM0_both

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.not_computablePred_growingPart_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.not_computablePred_growingPart_universal

set_option linter.style.longLine false in
/-- info: 'ECA.exists_not_computablePred_growingPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_not_computablePred_growingPart

-- Proper block factors and their count (`ECA/BlockFactor.lean`, `ECA/BlockFactorCount.lean`).

set_option linter.style.longLine false in
/-- info: 'ECA.blockMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockMap_apply

set_option linter.style.longLine false in
/-- info: 'ECA.supportDiam_blockMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.supportDiam_blockMap_le

set_option linter.style.longLine false in
/-- info: 'ECA.sizeControlled_blockMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.sizeControlled_blockMap

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.growingPart_nonempty_of_hasProperBlockFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.growingPart_nonempty_of_hasProperBlockFactor

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_blockMap_card_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_blockMap_card_add_one

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.hasProperBlockFactor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.hasProperBlockFactor_iff

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.hasProperBlockFactor_iff_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.hasProperBlockFactor_iff_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.isProperGrowingFactor_decim_f90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.isProperGrowingFactor_decim_f90

set_option linter.style.longLine false in
/-- info: 'ECA.isProperGrowingFactor_dilation_f222' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.isProperGrowingFactor_dilation_f222

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.not_injective_finMap_of_lt_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.not_injective_finMap_of_lt_card

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.not_injective_finMap_of_lt_card_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.not_injective_finMap_of_lt_card_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.fraction_injective_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.fraction_injective_le

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.one_sub_le_properFactorFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.one_sub_le_properFactorFraction

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.tendsto_properFactorFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.tendsto_properFactorFraction

set_option linter.style.longLine false in
/-- info: 'ECA.not_isProperGrowingFactor_f170' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_isProperGrowingFactor_f170

set_option linter.style.longLine false in
/-- info: 'ECA.not_isProperGrowingFactor_f240' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_isProperGrowingFactor_f240

-- Which starts come to reproduce a pattern, and the translation classes.

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f18_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f18_iff

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f146_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f146_iff

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f126_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f126_iff

set_option linter.style.longLine false in
/-- info: 'ECA.ncard_support_subset_Ico' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ncard_support_subset_Ico

/-- info: 'ECA.ncard_odd_diam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ncard_odd_diam

/-- info: 'ECA.ncard_oneParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ncard_oneParity

set_option linter.style.longLine false in
/-- info: 'ECA.exists_odd_diam_not_reproduces_iterate_f154' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_odd_diam_not_reproduces_iterate_f154

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.classRule_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.classRule_injective

-- The second-order elementary rules (`ECA/SecondOrder.lean`).

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.secondOrder_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.secondOrder_bijective

set_option linter.style.longLine false in
/-- info: 'ECA.outerColumnClear_ofWolfram_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.outerColumnClear_ofWolfram_iff

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.OuterColumnClear.fliesApart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.OuterColumnClear.fliesApart

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.OuterColumnClear.fliesApart_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.OuterColumnClear.fliesApart_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.OuterColumnClear.exists_fliesApart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.OuterColumnClear.exists_fliesApart

set_option linter.style.longLine false in
/-- info: 'ECA.exists_fliesApart_iff_eventually_f90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_fliesApart_iff_eventually_f90

set_option linter.style.longLine false in
/-- info: 'ECA.forall_fliesApart_two_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.forall_fliesApart_two_cells_iff

/-- info: 'ECA.forall_fliesApart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.forall_fliesApart_iff

/-- info: 'ECA.FliesApart.background' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FliesApart.background

/-- info: 'ECA.background_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.background_values

set_option linter.style.longLine false in
/-- info: 'ECA.splitsInTwo_iff_fliesApart_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.splitsInTwo_iff_fliesApart_clear

set_option linter.style.longLine false in
/-- info: 'ECA.splitsInTwo_secondOrder_250' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.splitsInTwo_secondOrder_250

set_option linter.style.longLine false in
/-- info: 'ECA.splitsInTwo_secondOrder_90_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.splitsInTwo_secondOrder_90_iff

set_option linter.style.longLine false in
/-- info: 'ECA.four_mul_ncard_splitsInTwo_90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.four_mul_ncard_splitsInTwo_90

-- One state for every start under a flip a step (`ECA/HitErasure.lean`).

set_option linter.style.longLine false in
/-- info: 'ECA.reachesWithHits_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesWithHits_iterate

set_option linter.style.longLine false in
/-- info: 'ECA.reachesWithHits_add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesWithHits_add_iff

/-- info: 'ECA.reachesWithHits_id_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesWithHits_id_iff

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_mem_reachesWithHits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_mem_reachesWithHits

set_option linter.style.longLine false in
/-- info: 'ECA.not_exists_reading_of_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_exists_reading_of_hits

-- Additive rules with two neighbours under a flip after every `g`-th step
-- (`ECA/AdditiveHits.lean`).

/-- info: 'ECA.twoNeighbourRule_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.twoNeighbourRule_apply

/-- info: 'ECA.twoNeighbourRule_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.twoNeighbourRule_add

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_twoNeighbourRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_twoNeighbourRule

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_translate

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_additive

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_additive_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_additive_nonvacuous

-- Additive maps: one pair of starts, the odd part of a rate, and rule `150`
-- (`ECA/AdditiveHits.lean` and the module of rule `150` above it).

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_single

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_single_two_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_single_two_pow_mul

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_single_f150' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_single_f150

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_f150' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_f150

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_single_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_single_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_pair

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_finset

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_finset_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_finset_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_single_two_pow_mul_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_single_two_pow_mul_nonvacuous

-- Rules that reach the clear state under a flip after every `g`-th step
-- (`ECA/ClearingHits.lean`).

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_of_still' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_of_still

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_of_still_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_of_still_nonvacuous

/-- info: 'ECA.card_still_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_still_rules

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_of_card_le

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_of_card_le_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_of_card_le_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_ofWolfram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_ofWolfram

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_ofWolfram_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_ofWolfram_nonvacuous

/-- info: 'ECA.card_clearing_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_clearing_rules

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_nonvacuous

/-- info: 'ECA.card_common_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_common_rules

-- Two starts brought to one state under rare flips, by patches that grow.

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_solid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_solid

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_solid_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_solid_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_checkerboard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_checkerboard

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_checkerboard_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_checkerboard_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_columns

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_columns_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_columns_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_standing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_standing

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_standing_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_standing_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_mirrorRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_mirrorRule

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_oneParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_oneParity

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_oneParity_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_oneParity_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_f18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_f18

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_f146' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_f146

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_of_mem

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_of_mem_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_of_mem_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.card_common_rules_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_common_rules_of_mem

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_of_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_of_removal

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_of_removal_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_of_removal_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_f166' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_f166

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_matching

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_matching_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_matching_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.card_common_rules_of_mem_or_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_common_rules_of_mem_or_bounded

/-- info: 'ECA.hq78' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.hq78

/-- info: 'ECA.f78_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.f78_values

/-- info: 'ECA.LocalRule.ofWolfram_78' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.ofWolfram_78

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_f78' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_f78

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.card_common_rules_of_mem_or_seeded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_common_rules_of_mem_or_seeded

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_parity_of_fixedColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_parity_of_fixedColumns

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_parity_of_fixedColumns_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_parity_of_fixedColumns_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_fixedColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_fixedColumns

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_of_fixedColumns_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_of_fixedColumns_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithHits_zero_f74' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithHits_zero_f74

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_f246' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_f246

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_f230' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_f230

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.card_common_rules_of_mem_or_fixedColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_common_rules_of_mem_or_fixedColumn

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_changedRun_eq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_changedRun_eq_of_lt

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_changedRun_eq_of_lt_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_changedRun_eq_of_lt_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_changedRun_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_changedRun_eq

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_changedRun_eq_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_changedRun_eq_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_ne_reachesWithChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_ne_reachesWithChange

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_ne_reachesWithChange_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_ne_reachesWithChange_nonvacuous

-- One step keeps mixed parity at rules `26`, `82` and `218` (`ECA/ReproductionArrivalParity.lean`).
/-- info: 'ECA.not_oneParity_step_f26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_oneParity_step_f26

/-- info: 'ECA.not_oneParity_step_f82' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_oneParity_step_f82

set_option linter.style.longLine false in
/-- info: 'ECA.not_oneParity_step_f218' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_oneParity_step_f218

set_option linter.style.longLine false in
/-- info: 'ECA.not_oneParity_step_f26_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_oneParity_step_f26_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_oneParity_step_f82_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_oneParity_step_f82_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_oneParity_step_f218_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_oneParity_step_f218_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f26_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f26_iff

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f82_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f82_iff

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f218_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f218_iff

-- Which starts come to reproduce a pattern at rules `122` and `94`.
set_option linter.style.longLine false in
/-- info: 'ECA.exists_iterate_f122_eq_f126' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_iterate_f122_eq_f126

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f122_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f122_iff

set_option linter.style.longLine false in
/-- info: 'ECA.ncard_reproduces_iterate_f122' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ncard_reproduces_iterate_f122

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f94_not_lone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f94_not_lone

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f94_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f94_iff

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f94_iff_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f94_iff_blocks

set_option linter.style.longLine false in
/-- info: 'ECA.exists_iterate_f122_eq_f126_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_iterate_f122_eq_f126_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f122_iff_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f122_iff_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f94_iff_blocks_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f94_iff_blocks_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_image_single_of_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_image_single_of_single

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_image_single_of_single_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_image_single_of_single_nonvacuous

-- Which starts of one parity come to a pattern at rule `22`.
set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f22_iff_of_oneParity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f22_iff_of_oneParity

set_option linter.style.longLine false in
/-- info: 'ECA.ends_of_reproduces_iterate_f22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ends_of_reproduces_iterate_f22

set_option linter.style.longLine false in
/-- info: 'ECA.not_oneParity_iterate_f22_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_oneParity_iterate_f22_of_reads

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reproduces_iterate_f22_iff_of_oneParity_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reproduces_iterate_f22_iff_of_oneParity_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.ends_of_reproduces_iterate_f22_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ends_of_reproduces_iterate_f22_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_oneParity_iterate_f22_of_reads_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_oneParity_iterate_f22_of_reads_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_odd_offset_eq_zero_f18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_odd_offset_eq_zero_f18

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_odd_offset_eq_zero_f146' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_odd_offset_eq_zero_f146

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_off_four_eq_zero_f22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_off_four_eq_zero_f22

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_odd_offset_eq_zero_f18_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_odd_offset_eq_zero_f18_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_odd_offset_eq_zero_f146_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_odd_offset_eq_zero_f146_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_off_four_eq_zero_f22_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_off_four_eq_zero_f22_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_f94' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_f94

set_option linter.style.longLine false in
/-- info: 'ECA.exists_apart_iff_exists_apart_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_apart_iff_exists_apart_runs

set_option linter.style.longLine false in
/-- info: 'ECA.exists_apart_iff_exists_apart_runs_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_apart_iff_exists_apart_runs_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.quiescent_ofWalled' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.quiescent_ofWalled

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_walledStart_mem_growingPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_walledStart_mem_growingPart

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.growingPart_ofWalled_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.growingPart_ofWalled_nonempty_iff

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.growingPart_ofWalled_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.growingPart_ofWalled_both

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.exists_ofTable_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.exists_ofTable_eq

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.not_computablePred_growingPart_ofTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.not_computablePred_growingPart_ofTable

-- A finite-state observer at a linearly recurrent word (`ECA/FiniteObserver.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.div_le_observerErrors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.div_le_observerErrors

set_option linter.style.longLine false in
/-- info: 'ECA.exists_observerErrors_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_observerErrors_mul_le

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f150_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f150_single_one

set_option linter.style.longLine false in
/-- info: 'ECA.linearlyRecurrent_observedColumn_f150_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.linearlyRecurrent_observedColumn_f150_single_one

set_option linter.style.longLine false in
/-- info: 'ECA.not_periodic_observedColumn_f150_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_periodic_observedColumn_f150_single_one

set_option linter.style.longLine false in
/-- info: 'ECA.observerErrors_observedColumn_f150_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observerErrors_observedColumn_f150_single_one

-- Changes read backwards, and a count that never rises (`ECA/MirrorHits.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.reachesBy_iff_mirror' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesBy_iff_mirror

set_option linter.style.longLine false in
/-- info: 'ECA.secondOrder_reachesBy_iff_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.secondOrder_reachesBy_iff_mirror

set_option linter.style.longLine false in
/-- info: 'ECA.secondOrder_forall_made_iff_forall_cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.secondOrder_forall_made_iff_forall_cleared

set_option linter.style.longLine false in
/-- info: 'ECA.reachesWithChange_zero_of_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesWithChange_zero_of_count

set_option linter.style.longLine false in
/-- info: 'ECA.reachesWithChange_zero_of_count_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesWithChange_zero_of_count_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.RadiusRule.reachesWithChange_zero_of_card_support_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.RadiusRule.reachesWithChange_zero_of_card_support_le

-- Rare changes that make a blocking word (`ECA/BlockingHits.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithChange_common_of_isBlocking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithChange_common_of_isBlocking

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithChange_common_of_isBlocking_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithChange_common_of_isBlocking_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesBy_common_secondOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesBy_common_secondOrder

-- An observer at a word with few factors (`ECA/FactorCountObserver.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.exists_observerErrors_le_of_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_observerErrors_le_of_factors

set_option linter.style.longLine false in
/-- info: 'ECA.exists_ncard_factors_observedColumn_additive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_ncard_factors_observedColumn_additive_le

set_option linter.style.longLine false in
/-- info: 'ECA.exists_observerErrors_observedColumn_additive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_observerErrors_observedColumn_additive_le

-- Blocking words that several rare changes make (`ECA/BlockingHitsLater.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesBy_common_secondOrder_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesBy_common_secondOrder_later

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithChange_word_of_leftPermutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithChange_word_of_leftPermutive

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithChange_word_of_leftPermutive_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithChange_word_of_leftPermutive_nonvacuous

-- Columns of rules `18`, `146` and `126` (`ECA/KinkObserver.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.exists_ncard_factors_observedColumn_kink_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_ncard_factors_observedColumn_kink_le

set_option linter.style.longLine false in
/-- info: 'ECA.exists_observerErrors_observedColumn_kink_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_observerErrors_observedColumn_kink_le

-- Columns of the rules agreeing with rule `90` off adjacent cells (`ECA/ParitySuffixObserver.lean`).
set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.EventuallyOneParitySuffix.exists_ncard_factors_observedColumn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.EventuallyOneParitySuffix.exists_ncard_factors_observedColumn_le

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.EventuallyOneParitySuffix.exists_ncard_factors_observedColumn_le_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.EventuallyOneParitySuffix.exists_ncard_factors_observedColumn_le_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyOneParitySuffix_f154' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyOneParitySuffix_f154

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f218_eq_f90_or_eventuallyPeriodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f218_eq_f90_or_eventuallyPeriodic

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f218_ne_f90_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f218_ne_f90_pair

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f218_single_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f218_single_one

set_option linter.style.longLine false in
/-- info: 'ECA.exists_ncard_factors_observedColumn_offAdjacent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_ncard_factors_observedColumn_offAdjacent_le

set_option linter.style.longLine false in
/-- info: 'ECA.exists_observerErrors_observedColumn_offAdjacent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_observerErrors_observedColumn_offAdjacent_le

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.AgreesOffAdjacent.exists_ncard_factors_observedColumn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.AgreesOffAdjacent.exists_ncard_factors_observedColumn_le

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.AgreesOffAdjacent.exists_observerErrors_observedColumn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.AgreesOffAdjacent.exists_observerErrors_observedColumn_le

-- Runs with guarded settings, and two starts brought to one state at rule `126`
-- (the modules of guarded settings and of rule `126` under rare flips).

set_option linter.style.longLine false in
/-- info: 'ECA.ReachesWithSets.reachesWithHits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ReachesWithSets.reachesWithHits

set_option linter.style.longLine false in
/-- info: 'ECA.reachesWithSets_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesWithSets_iterate

set_option linter.style.longLine false in
/-- info: 'ECA.reachesWithSets_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesWithSets_zero_iff

set_option linter.style.longLine false in
/-- info: 'ECA.reachesWithSets_add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reachesWithSets_add_iff

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithSets_twoNeighbourRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithSets_twoNeighbourRule

set_option linter.style.longLine false in
/-- info: 'ECA.exists_forall_reachesWithSets_twoNeighbourRule_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_forall_reachesWithSets_twoNeighbourRule_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_exists_reachesWithSets_common_zero_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_exists_reachesWithSets_common_zero_single

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithSets_common_twoNeighbourRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithSets_common_twoNeighbourRule

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithSets_common_twoNeighbourRule_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithSets_common_twoNeighbourRule_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.finRule_dbl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.finRule_dbl

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.finRule_dbl_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.finRule_dbl_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f126_add_single_of_ne_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f126_add_single_of_ne_left

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f126_add_single_of_ne_left_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f126_add_single_of_ne_left_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f126_add_single_of_ne_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f126_add_single_of_ne_right

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f126_add_single_of_ne_right_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f126_add_single_of_ne_right_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f126_add_single_load_bearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f126_add_single_load_bearing

set_option linter.style.longLine false in
/-- info: 'ECA.exists_finRule_f126_dbl_add_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_finRule_f126_dbl_add_single

set_option linter.style.longLine false in
/-- info: 'ECA.exists_finRule_f126_dbl_add_single_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_finRule_f126_dbl_add_single_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.ReachesWithSets.exists_reachesWithHits_f126' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ReachesWithSets.exists_reachesWithHits_f126

set_option linter.style.longLine false in
/-- info: 'ECA.ReachesWithSets.exists_reachesWithHits_f126_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.ReachesWithSets.exists_reachesWithHits_f126_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.exists_reachesWithHits_common_f126' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.exists_reachesWithHits_common_f126

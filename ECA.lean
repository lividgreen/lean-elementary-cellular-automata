module

public import ECA.Basic
public import ECA.Growth
public import ECA.BlockCount
public import ECA.BoundedGaps
public import ECA.Decimation
public import ECA.DecimationFactor
public import ECA.DefectCounts
public import ECA.Dilation
public import ECA.Doubling
public import ECA.EdgeColumns
public import ECA.EdgeFamilies
public import ECA.EdgeWindow
public import ECA.EmulationTower
public import ECA.EndRegionCert
public import ECA.EndRegionClosure
public import ECA.EndsDetermine
public import ECA.FactorCountObserver
public import ECA.FiniteObserver
public import ECA.EndpointClasses
public import ECA.BlockCode
public import ECA.CheckerboardFront
public import ECA.ForcingTables
public import ECA.HolePairs
public import ECA.MarkovErrorCount
public import ECA.KinkMonotone
public import ECA.LeftEnd
public import ECA.LevelHits
public import ECA.LightConeWidth
public import ECA.LocalMargin
public import ECA.CoarseGraining
public import ECA.CoarseGrainingLevel
public import ECA.CoarseGrainingAlphabet
public import ECA.CoarseGrainingFixedState
public import ECA.CoarseGrainingAffine
public import ECA.CoarseGrainingPermutive
public import ECA.CoarseGrainingRight
public import ECA.CoarseGrainingWitnesses
public import ECA.MirrorColumns
public import ECA.MirrorHits
public import ECA.BlockingHits
public import ECA.BlockingHitsLater
public import ECA.KinkObserver
public import ECA.NeverCreated
public import ECA.ObservedColumn
public import ECA.ObservedColumnClasses
public import ECA.ObservedRays
public import ECA.OddRunMonotone
public import ECA.ParityEmulation
public import ECA.ParityRays
public import ECA.ParitySuffixObserver
public import ECA.PermutiveColumns
public import ECA.PermutiveWidth
public import ECA.PersistentWord
public import ECA.PersistentWordCount
public import ECA.Pieces
public import ECA.PiecesNat
public import ECA.PotentialCount
public import ECA.RationalRayBound
public import ECA.RationalRayLines
public import ECA.RationalRayMax
public import ECA.RationalRayPairs
public import ECA.RationalRayRate
public import ECA.RationalRayRule90
public import ECA.RationalRaySeeds
public import ECA.RationalRayZero
public import ECA.Rescaling
public import ECA.ReproducedPatterns
public import ECA.ReproductionArrival
public import ECA.ReproductionArrivalParity
public import ECA.ReproductionArrivalDoubled
public import ECA.ReproductionArrivalRule22
public import ECA.ReproductionBracket
public import ECA.ReproductionClassification
public import ECA.Rule106
public import ECA.Rule106Level
public import ECA.Rule106Hits
public import ECA.Rule106Sight
public import ECA.Rule106Patterns
public import ECA.Rule106Roots
public import ECA.Rule106Leftmost
public import ECA.Rule106Shadow
public import ECA.Rule106Splice
public import ECA.Rule106Lattices
public import ECA.Rule106Odometer
public import ECA.Rule110Bound
public import ECA.Rule110Families
public import ECA.Rule110Pieces
public import ECA.Rule110PiecesData
public import ECA.Rule218Columns
public import ECA.Rule94Columns
public import ECA.Rule122Columns
public import ECA.ShearRays
public import ECA.Rule22Rays
public import ECA.Rule22Parity
public import ECA.Rule22TwoCells
public import ECA.Rule182Domain
public import ECA.CensusClosedForms
public import ECA.Rule22SeedFrames
public import ECA.Rule22Seed1101
public import ECA.Rule22MoreSeeds
public import ECA.Rule22Seed1111
public import ECA.Rule126Rays
public import ECA.Rule126Difference
public import ECA.Rule126Powers
public import ECA.Rule182Powers
public import ECA.Rule146AsRule18
public import ECA.ConservedCodeTransfer
public import ECA.ConservedReadings
public import ECA.ConservedReadings220
public import ECA.ConservedReadings222
public import ECA.ConservedReadings50
public import ECA.ConservedReadings202
public import ECA.ConservedReadingTuples
public import ECA.Rule18Clearing
public import ECA.Rule26Clearing
public import ECA.Rule26Fronts
public import ECA.Rule150Rays
public import ECA.Rule150Hits
public import ECA.BlockingWindow
public import ECA.StretchCensus
public import ECA.StretchCensusData
public import ECA.StretchColumns
public import ECA.StretchNat
public import ECA.Surjectivity
public import ECA.SurjectivityCert
public import ECA.ScheduleCount
public import ECA.SparseColumns
public import ECA.DyadicStretches
public import ECA.SecondOrder
public import ECA.HitErasure
public import ECA.AdditiveHits
public import ECA.GuardedHits
public import ECA.ClearingHits
public import ECA.PatchHits
public import ECA.BoundedHits
public import ECA.SeededHits
public import ECA.FixedColumnHits
public import ECA.Rule94Hits
public import ECA.Rule126Hits
public import ECA.TranslationClasses
public import ECA.TriangleFrame
public import ECA.WalledTables
public import ECA.WindowCount
public import ECA.WolframNumber
public import ECA.WolframSymmetries
public import ECA.MergePathsData
public import ECA.MergePaths
public import ECA.MergePathsTables
public import ECA.LeftmostColumnCensus
public import ECA.RadiusRule
public import ECA.RadiusRuleCount
public import ECA.MachineRule
public import ECA.GrowthUndecidable
public import ECA.WalledMachine
public import ECA.TableUndecidable
public import ECA.BlockFactor
public import ECA.BlockFactorCount
public import ECA.AxiomAudit

/-!
# `ECA`

Elementary cellular automata: the tap widths of the 256 local rules, the observed columns, the
Markov error counts and the window counts, the rational-ray facts for rule `90`, and the count of
the local rules of radius `r` whose ends move out, the rule of radius two of a Turing machine,
for which growth is not decidable, the rule of radius one of a Turing machine that grows exactly
when the machine halts, so that growth is not decidable from a rule's table, and the block maps
that are proper growing factor maps, with
the fraction of the rules of radius `r` that have one; the errors of a finite-state observer at a
linearly recurrent word, at a column of rule `150` and at a word with few factors, with the columns
of the additive rules and of rules `18`, `146` and `126`; and runs with a change after every block,
read backwards, under a count that never rises, and at a one-to-one rule on which a blocking word
can be made, by one change or by several; the words written at a permutive rule; and the sparse
columns of eight rules from a finite state, at which an observer with one state errs
logarithmically often.

This root module imports every module of the library root, including its axiom audit.
-/

module

public import ECA.PiecesNat
public import ECA.Rule110PiecesData
public import ECA.StretchNat
public import ECA.StretchCensusData

/-!
# Every column of rule `110` from the sixteen small seeds is eventually periodic
([RuleSpace] §4)

The decided form of the conditional theorem on pieces (`natPiecesCheck`) accepts, at rule `110`,
a certificate read off the state of each of the thirteen nonzero seeds of diameter at most five
that no stretch at one period decides, from cell `0` on, at a step between `2500` and `8000`:
a front moving left at the speed of one cell a step, followed by the structures it leaves, each
with its own period and shift, and a right end that stays in place. The data is generated, in
`ECA.rule110PiecesSeed1` and its siblings. Together with the three seeds `101`, `1111` and `11001`
that a stretch at two seams decides (`ECA.StretchNat`), this covers every seed of `smallSeeds`.

## Main results

* `eventuallyPeriodic_observedColumn_wolframRule110_seed1` and its twelve siblings, named by the
  seed's list from cell `0` — **every column of rule `110` from the seed is eventually periodic.**
* `eventuallyPeriodic_observedColumn_wolframRule110_smallSeeds` — **every column of rule `110` from
  each of the sixteen nonzero seeds of diameter at most five**, set at both ends, is eventually
  periodic.
* `natPiecesCheck_wolframRule110_seed1_raised_shift` — the check rejects the certificate of the
  seed `1` with the shift of its middle structure raised by one.
-/

@[expose] public section

namespace ECA

open LocalRule

/-- **Every column of rule `110` from the seed `1` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed1
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1] rule110PiecesSeed1.1
    rule110PiecesSeed1.2.1 rule110PiecesSeed1.2.2.1 rule110PiecesSeed1.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `11` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed11
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 1] rule110PiecesSeed11.1
    rule110PiecesSeed11.2.1 rule110PiecesSeed11.2.2.1 rule110PiecesSeed11.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `111` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed111
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 1, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 1, 1] rule110PiecesSeed111.1
    rule110PiecesSeed111.2.1 rule110PiecesSeed111.2.2.1 rule110PiecesSeed111.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `1001` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed1001
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 0, 0, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 0, 0, 1] rule110PiecesSeed1001.1
    rule110PiecesSeed1001.2.1 rule110PiecesSeed1001.2.2.1 rule110PiecesSeed1001.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `1011` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed1011
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 0, 1, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 0, 1, 1] rule110PiecesSeed1011.1
    rule110PiecesSeed1011.2.1 rule110PiecesSeed1011.2.2.1 rule110PiecesSeed1011.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `1101` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed1101
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 1, 0, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 1, 0, 1] rule110PiecesSeed1101.1
    rule110PiecesSeed1101.2.1 rule110PiecesSeed1101.2.2.1 rule110PiecesSeed1101.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `10001` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed10001
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 0, 0, 0, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 0, 0, 0, 1]
    rule110PiecesSeed10001.1
    rule110PiecesSeed10001.2.1 rule110PiecesSeed10001.2.2.1 rule110PiecesSeed10001.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `10011` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed10011
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 0, 0, 1, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 0, 0, 1, 1]
    rule110PiecesSeed10011.1
    rule110PiecesSeed10011.2.1 rule110PiecesSeed10011.2.2.1 rule110PiecesSeed10011.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `10101` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed10101
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 0, 1, 0, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 0, 1, 0, 1]
    rule110PiecesSeed10101.1
    rule110PiecesSeed10101.2.1 rule110PiecesSeed10101.2.2.1 rule110PiecesSeed10101.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `10111` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed10111
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 0, 1, 1, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 0, 1, 1, 1]
    rule110PiecesSeed10111.1
    rule110PiecesSeed10111.2.1 rule110PiecesSeed10111.2.2.1 rule110PiecesSeed10111.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `11011` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed11011
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 1, 0, 1, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 1, 0, 1, 1]
    rule110PiecesSeed11011.1
    rule110PiecesSeed11011.2.1 rule110PiecesSeed11011.2.2.1 rule110PiecesSeed11011.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `11101` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed11101
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 1, 1, 0, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 1, 1, 0, 1]
    rule110PiecesSeed11101.1
    rule110PiecesSeed11101.2.1 rule110PiecesSeed11101.2.2.1 rule110PiecesSeed11101.2.2.2
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `11111` is eventually periodic**, by the decided
check of a certificate by pieces at the step `T` of the data. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed11111
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 1, 1, 1, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natPiecesCheck 110 hq [1, 1, 1, 1, 1]
    rule110PiecesSeed11111.1
    rule110PiecesSeed11111.2.1 rule110PiecesSeed11111.2.2.1 rule110PiecesSeed11111.2.2.2
    (by decide +kernel) i

/-- **The check rejects**: the certificate of the seed `1` with the shift of the middle structure
raised from `18` to `19`. -/
theorem natPiecesCheck_wolframRule110_seed1_raised_shift :
    natPiecesCheck 110 [1] rule110PiecesSeed1.1 rule110PiecesSeed1.2.1 rule110PiecesSeed1.2.2.1
      [(32, 32), (213, 19), (240, 0)] = false := by
  decide +kernel

/-- **Every column of rule `110` from each of the sixteen nonzero seeds of diameter at most five**,
set at both ends, is eventually periodic: the thirteen seeds decided by a certificate by pieces
and the three decided by a stretch at two seams. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_smallSeeds
    (hq : wolframRule 110 0 0 0 = 0) (seed : List (ZMod 2)) (hseed : seed ∈ smallSeeds) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed seed) i) := by
  simp only [smallSeeds, List.mem_cons, List.not_mem_nil, or_false] at hseed
  rcases hseed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed1 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed11 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed101 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed111 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed1001 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed1101 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed1011 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed1111 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed10001 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed11001 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed10101 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed11101 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed10011 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed11011 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed10111 hq i
  · exact eventuallyPeriodic_observedColumn_wolframRule110_seed11111 hq i

end ECA

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed111' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed111

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1001' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1001

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1011' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1011

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1101' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1101

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed10001' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed10001

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed10011' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed10011

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed10101' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed10101

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed10111' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed10111

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11011' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11011

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11101' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11101

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11111' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11111

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_smallSeeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_smallSeeds

set_option linter.style.longLine false in
/-- info: 'ECA.natPiecesCheck_wolframRule110_seed1_raised_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.natPiecesCheck_wolframRule110_seed1_raised_shift

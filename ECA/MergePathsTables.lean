module

public import ECA.EndpointClasses
public import ECA.MergePaths
public import ECA.MergePathsData
public import Mathlib.Tactic.IntervalCases

/-!
# Twenty-nine tables carry no sliding block code of window up to seven with an injective law
([RuleSpace] §2 Proposition 2.6(ii) for the merge invariance)

At each of the tables of `openMergingTables`, a sliding block code of any window of at most seven
cells whose local rule sends the zero window to zero, read through a semiconjugacy with an injective
law on the light cone of any window restricted to the growing part, is the zero code. At each table
and each window the data of `mergeCertificates` is a list of pairs of states that some number of
steps make equal, with the places at which the windows of the two are read; `natMergeStepsCheck`
accepts it, a kernel decision for each table and window, and
`blockCode_eq_zero_of_natMergeStepsCheck` concludes. Every nonzero finite configuration is in the
growing part at each of the tables, which has a tap at an end of the state
(`mem_growingPart_of_ne_zero_of_endTaps`).

## Main results

* `openMergingTables` — the twenty-nine tables.
* `blockCode_eq_zero_of_injective_law_of_mem_openMergingTables` — **the exclusion**: at each of the
  tables, a sliding block code of window at most seven with an injective law, a semiconjugacy on the
  light cone of any window restricted to the growing part, is the zero code.
* `blockCode_eq_zero_of_injective_law_of_mem_openMergingTables_nonvacuous` — the hypotheses of that
  statement hold together, at table `18` with window `1`, the zero local rule and the identity as
  the law.
* `mergeCertificates_tables` — the tables of the data are the tables of the list.
-/

@[expose] public section

namespace ECA

/-- The 29 tables. -/
def openMergingTables : List ℕ :=
  [18, 22, 26, 28, 54, 58, 62, 70, 78, 82, 92, 94, 110, 114, 118, 122, 124, 126, 146, 156, 158,
   182, 186, 190, 198, 214, 218, 242, 246]

/-- The tables of the certificate data are the tables of the list, in order. -/
theorem mergeCertificates_tables : mergeCertificates.map Prod.fst = openMergingTables := rfl

/-! ## One kernel decision for each table and window -/


private theorem check18w1 : natMergeStepsCheck 18 1 mergeSteps18w1 = true := by
  decide +kernel

private theorem check18w2 : natMergeStepsCheck 18 2 mergeSteps18w2 = true := by
  decide +kernel

private theorem check18w3 : natMergeStepsCheck 18 3 mergeSteps18w3 = true := by
  decide +kernel

private theorem check18w4 : natMergeStepsCheck 18 4 mergeSteps18w4 = true := by
  decide +kernel

private theorem check18w5 : natMergeStepsCheck 18 5 mergeSteps18w5 = true := by
  decide +kernel

private theorem check18w6 : natMergeStepsCheck 18 6 mergeSteps18w6 = true := by
  decide +kernel

private theorem check18w7 : natMergeStepsCheck 18 7 mergeSteps18w7 = true := by
  decide +kernel


private theorem check22w1 : natMergeStepsCheck 22 1 mergeSteps22w1 = true := by
  decide +kernel

private theorem check22w2 : natMergeStepsCheck 22 2 mergeSteps22w2 = true := by
  decide +kernel

private theorem check22w3 : natMergeStepsCheck 22 3 mergeSteps22w3 = true := by
  decide +kernel

private theorem check22w4 : natMergeStepsCheck 22 4 mergeSteps22w4 = true := by
  decide +kernel

private theorem check22w5 : natMergeStepsCheck 22 5 mergeSteps22w5 = true := by
  decide +kernel

private theorem check22w6 : natMergeStepsCheck 22 6 mergeSteps22w6 = true := by
  decide +kernel

private theorem check22w7 : natMergeStepsCheck 22 7 mergeSteps22w7 = true := by
  decide +kernel


private theorem check26w1 : natMergeStepsCheck 26 1 mergeSteps26w1 = true := by
  decide +kernel

private theorem check26w2 : natMergeStepsCheck 26 2 mergeSteps26w2 = true := by
  decide +kernel

private theorem check26w3 : natMergeStepsCheck 26 3 mergeSteps26w3 = true := by
  decide +kernel

private theorem check26w4 : natMergeStepsCheck 26 4 mergeSteps26w4 = true := by
  decide +kernel

private theorem check26w5 : natMergeStepsCheck 26 5 mergeSteps26w5 = true := by
  decide +kernel

private theorem check26w6 : natMergeStepsCheck 26 6 mergeSteps26w6 = true := by
  decide +kernel

private theorem check26w7 : natMergeStepsCheck 26 7 mergeSteps26w7 = true := by
  decide +kernel


private theorem check28w1 : natMergeStepsCheck 28 1 mergeSteps28w1 = true := by
  decide +kernel

private theorem check28w2 : natMergeStepsCheck 28 2 mergeSteps28w2 = true := by
  decide +kernel

private theorem check28w3 : natMergeStepsCheck 28 3 mergeSteps28w3 = true := by
  decide +kernel

private theorem check28w4 : natMergeStepsCheck 28 4 mergeSteps28w4 = true := by
  decide +kernel

private theorem check28w5 : natMergeStepsCheck 28 5 mergeSteps28w5 = true := by
  decide +kernel

private theorem check28w6 : natMergeStepsCheck 28 6 mergeSteps28w6 = true := by
  decide +kernel

private theorem check28w7 : natMergeStepsCheck 28 7 mergeSteps28w7 = true := by
  decide +kernel


private theorem check54w1 : natMergeStepsCheck 54 1 mergeSteps54w1 = true := by
  decide +kernel

private theorem check54w2 : natMergeStepsCheck 54 2 mergeSteps54w2 = true := by
  decide +kernel

private theorem check54w3 : natMergeStepsCheck 54 3 mergeSteps54w3 = true := by
  decide +kernel

private theorem check54w4 : natMergeStepsCheck 54 4 mergeSteps54w4 = true := by
  decide +kernel

private theorem check54w5 : natMergeStepsCheck 54 5 mergeSteps54w5 = true := by
  decide +kernel

private theorem check54w6 : natMergeStepsCheck 54 6 mergeSteps54w6 = true := by
  decide +kernel

private theorem check54w7 : natMergeStepsCheck 54 7 mergeSteps54w7 = true := by
  decide +kernel


private theorem check58w1 : natMergeStepsCheck 58 1 mergeSteps58w1 = true := by
  decide +kernel

private theorem check58w2 : natMergeStepsCheck 58 2 mergeSteps58w2 = true := by
  decide +kernel

private theorem check58w3 : natMergeStepsCheck 58 3 mergeSteps58w3 = true := by
  decide +kernel

private theorem check58w4 : natMergeStepsCheck 58 4 mergeSteps58w4 = true := by
  decide +kernel

private theorem check58w5 : natMergeStepsCheck 58 5 mergeSteps58w5 = true := by
  decide +kernel

private theorem check58w6 : natMergeStepsCheck 58 6 mergeSteps58w6 = true := by
  decide +kernel

private theorem check58w7 : natMergeStepsCheck 58 7 mergeSteps58w7 = true := by
  decide +kernel


private theorem check62w1 : natMergeStepsCheck 62 1 mergeSteps62w1 = true := by
  decide +kernel

private theorem check62w2 : natMergeStepsCheck 62 2 mergeSteps62w2 = true := by
  decide +kernel

private theorem check62w3 : natMergeStepsCheck 62 3 mergeSteps62w3 = true := by
  decide +kernel

private theorem check62w4 : natMergeStepsCheck 62 4 mergeSteps62w4 = true := by
  decide +kernel

private theorem check62w5 : natMergeStepsCheck 62 5 mergeSteps62w5 = true := by
  decide +kernel

private theorem check62w6 : natMergeStepsCheck 62 6 mergeSteps62w6 = true := by
  decide +kernel

private theorem check62w7 : natMergeStepsCheck 62 7 mergeSteps62w7 = true := by
  decide +kernel


private theorem check70w1 : natMergeStepsCheck 70 1 mergeSteps70w1 = true := by
  decide +kernel

private theorem check70w2 : natMergeStepsCheck 70 2 mergeSteps70w2 = true := by
  decide +kernel

private theorem check70w3 : natMergeStepsCheck 70 3 mergeSteps70w3 = true := by
  decide +kernel

private theorem check70w4 : natMergeStepsCheck 70 4 mergeSteps70w4 = true := by
  decide +kernel

private theorem check70w5 : natMergeStepsCheck 70 5 mergeSteps70w5 = true := by
  decide +kernel

private theorem check70w6 : natMergeStepsCheck 70 6 mergeSteps70w6 = true := by
  decide +kernel

private theorem check70w7 : natMergeStepsCheck 70 7 mergeSteps70w7 = true := by
  decide +kernel


private theorem check78w1 : natMergeStepsCheck 78 1 mergeSteps78w1 = true := by
  decide +kernel

private theorem check78w2 : natMergeStepsCheck 78 2 mergeSteps78w2 = true := by
  decide +kernel

private theorem check78w3 : natMergeStepsCheck 78 3 mergeSteps78w3 = true := by
  decide +kernel

private theorem check78w4 : natMergeStepsCheck 78 4 mergeSteps78w4 = true := by
  decide +kernel

private theorem check78w5 : natMergeStepsCheck 78 5 mergeSteps78w5 = true := by
  decide +kernel

private theorem check78w6 : natMergeStepsCheck 78 6 mergeSteps78w6 = true := by
  decide +kernel

private theorem check78w7 : natMergeStepsCheck 78 7 mergeSteps78w7 = true := by
  decide +kernel


private theorem check82w1 : natMergeStepsCheck 82 1 mergeSteps82w1 = true := by
  decide +kernel

private theorem check82w2 : natMergeStepsCheck 82 2 mergeSteps82w2 = true := by
  decide +kernel

private theorem check82w3 : natMergeStepsCheck 82 3 mergeSteps82w3 = true := by
  decide +kernel

private theorem check82w4 : natMergeStepsCheck 82 4 mergeSteps82w4 = true := by
  decide +kernel

private theorem check82w5 : natMergeStepsCheck 82 5 mergeSteps82w5 = true := by
  decide +kernel

private theorem check82w6 : natMergeStepsCheck 82 6 mergeSteps82w6 = true := by
  decide +kernel

private theorem check82w7 : natMergeStepsCheck 82 7 mergeSteps82w7 = true := by
  decide +kernel


private theorem check92w1 : natMergeStepsCheck 92 1 mergeSteps92w1 = true := by
  decide +kernel

private theorem check92w2 : natMergeStepsCheck 92 2 mergeSteps92w2 = true := by
  decide +kernel

private theorem check92w3 : natMergeStepsCheck 92 3 mergeSteps92w3 = true := by
  decide +kernel

private theorem check92w4 : natMergeStepsCheck 92 4 mergeSteps92w4 = true := by
  decide +kernel

private theorem check92w5 : natMergeStepsCheck 92 5 mergeSteps92w5 = true := by
  decide +kernel

private theorem check92w6 : natMergeStepsCheck 92 6 mergeSteps92w6 = true := by
  decide +kernel

private theorem check92w7 : natMergeStepsCheck 92 7 mergeSteps92w7 = true := by
  decide +kernel


private theorem check94w1 : natMergeStepsCheck 94 1 mergeSteps94w1 = true := by
  decide +kernel

private theorem check94w2 : natMergeStepsCheck 94 2 mergeSteps94w2 = true := by
  decide +kernel

private theorem check94w3 : natMergeStepsCheck 94 3 mergeSteps94w3 = true := by
  decide +kernel

private theorem check94w4 : natMergeStepsCheck 94 4 mergeSteps94w4 = true := by
  decide +kernel

private theorem check94w5 : natMergeStepsCheck 94 5 mergeSteps94w5 = true := by
  decide +kernel

private theorem check94w6 : natMergeStepsCheck 94 6 mergeSteps94w6 = true := by
  decide +kernel

private theorem check94w7 : natMergeStepsCheck 94 7 mergeSteps94w7 = true := by
  decide +kernel


private theorem check110w1 : natMergeStepsCheck 110 1 mergeSteps110w1 = true := by
  decide +kernel

private theorem check110w2 : natMergeStepsCheck 110 2 mergeSteps110w2 = true := by
  decide +kernel

private theorem check110w3 : natMergeStepsCheck 110 3 mergeSteps110w3 = true := by
  decide +kernel

private theorem check110w4 : natMergeStepsCheck 110 4 mergeSteps110w4 = true := by
  decide +kernel

private theorem check110w5 : natMergeStepsCheck 110 5 mergeSteps110w5 = true := by
  decide +kernel

private theorem check110w6 : natMergeStepsCheck 110 6 mergeSteps110w6 = true := by
  decide +kernel

private theorem check110w7 : natMergeStepsCheck 110 7 mergeSteps110w7 = true := by
  decide +kernel


private theorem check114w1 : natMergeStepsCheck 114 1 mergeSteps114w1 = true := by
  decide +kernel

private theorem check114w2 : natMergeStepsCheck 114 2 mergeSteps114w2 = true := by
  decide +kernel

private theorem check114w3 : natMergeStepsCheck 114 3 mergeSteps114w3 = true := by
  decide +kernel

private theorem check114w4 : natMergeStepsCheck 114 4 mergeSteps114w4 = true := by
  decide +kernel

private theorem check114w5 : natMergeStepsCheck 114 5 mergeSteps114w5 = true := by
  decide +kernel

private theorem check114w6 : natMergeStepsCheck 114 6 mergeSteps114w6 = true := by
  decide +kernel

private theorem check114w7 : natMergeStepsCheck 114 7 mergeSteps114w7 = true := by
  decide +kernel


private theorem check118w1 : natMergeStepsCheck 118 1 mergeSteps118w1 = true := by
  decide +kernel

private theorem check118w2 : natMergeStepsCheck 118 2 mergeSteps118w2 = true := by
  decide +kernel

private theorem check118w3 : natMergeStepsCheck 118 3 mergeSteps118w3 = true := by
  decide +kernel

private theorem check118w4 : natMergeStepsCheck 118 4 mergeSteps118w4 = true := by
  decide +kernel

private theorem check118w5 : natMergeStepsCheck 118 5 mergeSteps118w5 = true := by
  decide +kernel

private theorem check118w6 : natMergeStepsCheck 118 6 mergeSteps118w6 = true := by
  decide +kernel

private theorem check118w7 : natMergeStepsCheck 118 7 mergeSteps118w7 = true := by
  decide +kernel


private theorem check122w1 : natMergeStepsCheck 122 1 mergeSteps122w1 = true := by
  decide +kernel

private theorem check122w2 : natMergeStepsCheck 122 2 mergeSteps122w2 = true := by
  decide +kernel

private theorem check122w3 : natMergeStepsCheck 122 3 mergeSteps122w3 = true := by
  decide +kernel

private theorem check122w4 : natMergeStepsCheck 122 4 mergeSteps122w4 = true := by
  decide +kernel

private theorem check122w5 : natMergeStepsCheck 122 5 mergeSteps122w5 = true := by
  decide +kernel

private theorem check122w6 : natMergeStepsCheck 122 6 mergeSteps122w6 = true := by
  decide +kernel

private theorem check122w7 : natMergeStepsCheck 122 7 mergeSteps122w7 = true := by
  decide +kernel


private theorem check124w1 : natMergeStepsCheck 124 1 mergeSteps124w1 = true := by
  decide +kernel

private theorem check124w2 : natMergeStepsCheck 124 2 mergeSteps124w2 = true := by
  decide +kernel

private theorem check124w3 : natMergeStepsCheck 124 3 mergeSteps124w3 = true := by
  decide +kernel

private theorem check124w4 : natMergeStepsCheck 124 4 mergeSteps124w4 = true := by
  decide +kernel

private theorem check124w5 : natMergeStepsCheck 124 5 mergeSteps124w5 = true := by
  decide +kernel

private theorem check124w6 : natMergeStepsCheck 124 6 mergeSteps124w6 = true := by
  decide +kernel

private theorem check124w7 : natMergeStepsCheck 124 7 mergeSteps124w7 = true := by
  decide +kernel


private theorem check126w1 : natMergeStepsCheck 126 1 mergeSteps126w1 = true := by
  decide +kernel

private theorem check126w2 : natMergeStepsCheck 126 2 mergeSteps126w2 = true := by
  decide +kernel

private theorem check126w3 : natMergeStepsCheck 126 3 mergeSteps126w3 = true := by
  decide +kernel

private theorem check126w4 : natMergeStepsCheck 126 4 mergeSteps126w4 = true := by
  decide +kernel

private theorem check126w5 : natMergeStepsCheck 126 5 mergeSteps126w5 = true := by
  decide +kernel

private theorem check126w6 : natMergeStepsCheck 126 6 mergeSteps126w6 = true := by
  decide +kernel

private theorem check126w7 : natMergeStepsCheck 126 7 mergeSteps126w7 = true := by
  decide +kernel


private theorem check146w1 : natMergeStepsCheck 146 1 mergeSteps146w1 = true := by
  decide +kernel

private theorem check146w2 : natMergeStepsCheck 146 2 mergeSteps146w2 = true := by
  decide +kernel

private theorem check146w3 : natMergeStepsCheck 146 3 mergeSteps146w3 = true := by
  decide +kernel

private theorem check146w4 : natMergeStepsCheck 146 4 mergeSteps146w4 = true := by
  decide +kernel

private theorem check146w5 : natMergeStepsCheck 146 5 mergeSteps146w5 = true := by
  decide +kernel

private theorem check146w6 : natMergeStepsCheck 146 6 mergeSteps146w6 = true := by
  decide +kernel

private theorem check146w7 : natMergeStepsCheck 146 7 mergeSteps146w7 = true := by
  decide +kernel


private theorem check156w1 : natMergeStepsCheck 156 1 mergeSteps156w1 = true := by
  decide +kernel

private theorem check156w2 : natMergeStepsCheck 156 2 mergeSteps156w2 = true := by
  decide +kernel

private theorem check156w3 : natMergeStepsCheck 156 3 mergeSteps156w3 = true := by
  decide +kernel

private theorem check156w4 : natMergeStepsCheck 156 4 mergeSteps156w4 = true := by
  decide +kernel

private theorem check156w5 : natMergeStepsCheck 156 5 mergeSteps156w5 = true := by
  decide +kernel

private theorem check156w6 : natMergeStepsCheck 156 6 mergeSteps156w6 = true := by
  decide +kernel

private theorem check156w7 : natMergeStepsCheck 156 7 mergeSteps156w7 = true := by
  decide +kernel


private theorem check158w1 : natMergeStepsCheck 158 1 mergeSteps158w1 = true := by
  decide +kernel

private theorem check158w2 : natMergeStepsCheck 158 2 mergeSteps158w2 = true := by
  decide +kernel

private theorem check158w3 : natMergeStepsCheck 158 3 mergeSteps158w3 = true := by
  decide +kernel

private theorem check158w4 : natMergeStepsCheck 158 4 mergeSteps158w4 = true := by
  decide +kernel

private theorem check158w5 : natMergeStepsCheck 158 5 mergeSteps158w5 = true := by
  decide +kernel

private theorem check158w6 : natMergeStepsCheck 158 6 mergeSteps158w6 = true := by
  decide +kernel

private theorem check158w7 : natMergeStepsCheck 158 7 mergeSteps158w7 = true := by
  decide +kernel


private theorem check182w1 : natMergeStepsCheck 182 1 mergeSteps182w1 = true := by
  decide +kernel

private theorem check182w2 : natMergeStepsCheck 182 2 mergeSteps182w2 = true := by
  decide +kernel

private theorem check182w3 : natMergeStepsCheck 182 3 mergeSteps182w3 = true := by
  decide +kernel

private theorem check182w4 : natMergeStepsCheck 182 4 mergeSteps182w4 = true := by
  decide +kernel

private theorem check182w5 : natMergeStepsCheck 182 5 mergeSteps182w5 = true := by
  decide +kernel

private theorem check182w6 : natMergeStepsCheck 182 6 mergeSteps182w6 = true := by
  decide +kernel

private theorem check182w7 : natMergeStepsCheck 182 7 mergeSteps182w7 = true := by
  decide +kernel


private theorem check186w1 : natMergeStepsCheck 186 1 mergeSteps186w1 = true := by
  decide +kernel

private theorem check186w2 : natMergeStepsCheck 186 2 mergeSteps186w2 = true := by
  decide +kernel

private theorem check186w3 : natMergeStepsCheck 186 3 mergeSteps186w3 = true := by
  decide +kernel

private theorem check186w4 : natMergeStepsCheck 186 4 mergeSteps186w4 = true := by
  decide +kernel

private theorem check186w5 : natMergeStepsCheck 186 5 mergeSteps186w5 = true := by
  decide +kernel

private theorem check186w6 : natMergeStepsCheck 186 6 mergeSteps186w6 = true := by
  decide +kernel

private theorem check186w7 : natMergeStepsCheck 186 7 mergeSteps186w7 = true := by
  decide +kernel


private theorem check190w1 : natMergeStepsCheck 190 1 mergeSteps190w1 = true := by
  decide +kernel

private theorem check190w2 : natMergeStepsCheck 190 2 mergeSteps190w2 = true := by
  decide +kernel

private theorem check190w3 : natMergeStepsCheck 190 3 mergeSteps190w3 = true := by
  decide +kernel

private theorem check190w4 : natMergeStepsCheck 190 4 mergeSteps190w4 = true := by
  decide +kernel

private theorem check190w5 : natMergeStepsCheck 190 5 mergeSteps190w5 = true := by
  decide +kernel

private theorem check190w6 : natMergeStepsCheck 190 6 mergeSteps190w6 = true := by
  decide +kernel

private theorem check190w7 : natMergeStepsCheck 190 7 mergeSteps190w7 = true := by
  decide +kernel


private theorem check198w1 : natMergeStepsCheck 198 1 mergeSteps198w1 = true := by
  decide +kernel

private theorem check198w2 : natMergeStepsCheck 198 2 mergeSteps198w2 = true := by
  decide +kernel

private theorem check198w3 : natMergeStepsCheck 198 3 mergeSteps198w3 = true := by
  decide +kernel

private theorem check198w4 : natMergeStepsCheck 198 4 mergeSteps198w4 = true := by
  decide +kernel

private theorem check198w5 : natMergeStepsCheck 198 5 mergeSteps198w5 = true := by
  decide +kernel

private theorem check198w6 : natMergeStepsCheck 198 6 mergeSteps198w6 = true := by
  decide +kernel

private theorem check198w7 : natMergeStepsCheck 198 7 mergeSteps198w7 = true := by
  decide +kernel


private theorem check214w1 : natMergeStepsCheck 214 1 mergeSteps214w1 = true := by
  decide +kernel

private theorem check214w2 : natMergeStepsCheck 214 2 mergeSteps214w2 = true := by
  decide +kernel

private theorem check214w3 : natMergeStepsCheck 214 3 mergeSteps214w3 = true := by
  decide +kernel

private theorem check214w4 : natMergeStepsCheck 214 4 mergeSteps214w4 = true := by
  decide +kernel

private theorem check214w5 : natMergeStepsCheck 214 5 mergeSteps214w5 = true := by
  decide +kernel

private theorem check214w6 : natMergeStepsCheck 214 6 mergeSteps214w6 = true := by
  decide +kernel

private theorem check214w7 : natMergeStepsCheck 214 7 mergeSteps214w7 = true := by
  decide +kernel


private theorem check218w1 : natMergeStepsCheck 218 1 mergeSteps218w1 = true := by
  decide +kernel

private theorem check218w2 : natMergeStepsCheck 218 2 mergeSteps218w2 = true := by
  decide +kernel

private theorem check218w3 : natMergeStepsCheck 218 3 mergeSteps218w3 = true := by
  decide +kernel

private theorem check218w4 : natMergeStepsCheck 218 4 mergeSteps218w4 = true := by
  decide +kernel

private theorem check218w5 : natMergeStepsCheck 218 5 mergeSteps218w5 = true := by
  decide +kernel

private theorem check218w6 : natMergeStepsCheck 218 6 mergeSteps218w6 = true := by
  decide +kernel

private theorem check218w7 : natMergeStepsCheck 218 7 mergeSteps218w7 = true := by
  decide +kernel


private theorem check242w1 : natMergeStepsCheck 242 1 mergeSteps242w1 = true := by
  decide +kernel

private theorem check242w2 : natMergeStepsCheck 242 2 mergeSteps242w2 = true := by
  decide +kernel

private theorem check242w3 : natMergeStepsCheck 242 3 mergeSteps242w3 = true := by
  decide +kernel

private theorem check242w4 : natMergeStepsCheck 242 4 mergeSteps242w4 = true := by
  decide +kernel

private theorem check242w5 : natMergeStepsCheck 242 5 mergeSteps242w5 = true := by
  decide +kernel

private theorem check242w6 : natMergeStepsCheck 242 6 mergeSteps242w6 = true := by
  decide +kernel

private theorem check242w7 : natMergeStepsCheck 242 7 mergeSteps242w7 = true := by
  decide +kernel


private theorem check246w1 : natMergeStepsCheck 246 1 mergeSteps246w1 = true := by
  decide +kernel

private theorem check246w2 : natMergeStepsCheck 246 2 mergeSteps246w2 = true := by
  decide +kernel

private theorem check246w3 : natMergeStepsCheck 246 3 mergeSteps246w3 = true := by
  decide +kernel

private theorem check246w4 : natMergeStepsCheck 246 4 mergeSteps246w4 = true := by
  decide +kernel

private theorem check246w5 : natMergeStepsCheck 246 5 mergeSteps246w5 = true := by
  decide +kernel

private theorem check246w6 : natMergeStepsCheck 246 6 mergeSteps246w6 = true := by
  decide +kernel

private theorem check246w7 : natMergeStepsCheck 246 7 mergeSteps246w7 = true := by
  decide +kernel

/-! ## Gathered by cases on the table and the window -/

private theorem exists_check18 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 18 L steps = true := by
  interval_cases L
  · exact ⟨_, check18w1⟩
  · exact ⟨_, check18w2⟩
  · exact ⟨_, check18w3⟩
  · exact ⟨_, check18w4⟩
  · exact ⟨_, check18w5⟩
  · exact ⟨_, check18w6⟩
  · exact ⟨_, check18w7⟩

private theorem exists_check22 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 22 L steps = true := by
  interval_cases L
  · exact ⟨_, check22w1⟩
  · exact ⟨_, check22w2⟩
  · exact ⟨_, check22w3⟩
  · exact ⟨_, check22w4⟩
  · exact ⟨_, check22w5⟩
  · exact ⟨_, check22w6⟩
  · exact ⟨_, check22w7⟩

private theorem exists_check26 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 26 L steps = true := by
  interval_cases L
  · exact ⟨_, check26w1⟩
  · exact ⟨_, check26w2⟩
  · exact ⟨_, check26w3⟩
  · exact ⟨_, check26w4⟩
  · exact ⟨_, check26w5⟩
  · exact ⟨_, check26w6⟩
  · exact ⟨_, check26w7⟩

private theorem exists_check28 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 28 L steps = true := by
  interval_cases L
  · exact ⟨_, check28w1⟩
  · exact ⟨_, check28w2⟩
  · exact ⟨_, check28w3⟩
  · exact ⟨_, check28w4⟩
  · exact ⟨_, check28w5⟩
  · exact ⟨_, check28w6⟩
  · exact ⟨_, check28w7⟩

private theorem exists_check54 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 54 L steps = true := by
  interval_cases L
  · exact ⟨_, check54w1⟩
  · exact ⟨_, check54w2⟩
  · exact ⟨_, check54w3⟩
  · exact ⟨_, check54w4⟩
  · exact ⟨_, check54w5⟩
  · exact ⟨_, check54w6⟩
  · exact ⟨_, check54w7⟩

private theorem exists_check58 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 58 L steps = true := by
  interval_cases L
  · exact ⟨_, check58w1⟩
  · exact ⟨_, check58w2⟩
  · exact ⟨_, check58w3⟩
  · exact ⟨_, check58w4⟩
  · exact ⟨_, check58w5⟩
  · exact ⟨_, check58w6⟩
  · exact ⟨_, check58w7⟩

private theorem exists_check62 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 62 L steps = true := by
  interval_cases L
  · exact ⟨_, check62w1⟩
  · exact ⟨_, check62w2⟩
  · exact ⟨_, check62w3⟩
  · exact ⟨_, check62w4⟩
  · exact ⟨_, check62w5⟩
  · exact ⟨_, check62w6⟩
  · exact ⟨_, check62w7⟩

private theorem exists_check70 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 70 L steps = true := by
  interval_cases L
  · exact ⟨_, check70w1⟩
  · exact ⟨_, check70w2⟩
  · exact ⟨_, check70w3⟩
  · exact ⟨_, check70w4⟩
  · exact ⟨_, check70w5⟩
  · exact ⟨_, check70w6⟩
  · exact ⟨_, check70w7⟩

private theorem exists_check78 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 78 L steps = true := by
  interval_cases L
  · exact ⟨_, check78w1⟩
  · exact ⟨_, check78w2⟩
  · exact ⟨_, check78w3⟩
  · exact ⟨_, check78w4⟩
  · exact ⟨_, check78w5⟩
  · exact ⟨_, check78w6⟩
  · exact ⟨_, check78w7⟩

private theorem exists_check82 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 82 L steps = true := by
  interval_cases L
  · exact ⟨_, check82w1⟩
  · exact ⟨_, check82w2⟩
  · exact ⟨_, check82w3⟩
  · exact ⟨_, check82w4⟩
  · exact ⟨_, check82w5⟩
  · exact ⟨_, check82w6⟩
  · exact ⟨_, check82w7⟩

private theorem exists_check92 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 92 L steps = true := by
  interval_cases L
  · exact ⟨_, check92w1⟩
  · exact ⟨_, check92w2⟩
  · exact ⟨_, check92w3⟩
  · exact ⟨_, check92w4⟩
  · exact ⟨_, check92w5⟩
  · exact ⟨_, check92w6⟩
  · exact ⟨_, check92w7⟩

private theorem exists_check94 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 94 L steps = true := by
  interval_cases L
  · exact ⟨_, check94w1⟩
  · exact ⟨_, check94w2⟩
  · exact ⟨_, check94w3⟩
  · exact ⟨_, check94w4⟩
  · exact ⟨_, check94w5⟩
  · exact ⟨_, check94w6⟩
  · exact ⟨_, check94w7⟩

private theorem exists_check110 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 110 L steps = true := by
  interval_cases L
  · exact ⟨_, check110w1⟩
  · exact ⟨_, check110w2⟩
  · exact ⟨_, check110w3⟩
  · exact ⟨_, check110w4⟩
  · exact ⟨_, check110w5⟩
  · exact ⟨_, check110w6⟩
  · exact ⟨_, check110w7⟩

private theorem exists_check114 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 114 L steps = true := by
  interval_cases L
  · exact ⟨_, check114w1⟩
  · exact ⟨_, check114w2⟩
  · exact ⟨_, check114w3⟩
  · exact ⟨_, check114w4⟩
  · exact ⟨_, check114w5⟩
  · exact ⟨_, check114w6⟩
  · exact ⟨_, check114w7⟩

private theorem exists_check118 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 118 L steps = true := by
  interval_cases L
  · exact ⟨_, check118w1⟩
  · exact ⟨_, check118w2⟩
  · exact ⟨_, check118w3⟩
  · exact ⟨_, check118w4⟩
  · exact ⟨_, check118w5⟩
  · exact ⟨_, check118w6⟩
  · exact ⟨_, check118w7⟩

private theorem exists_check122 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 122 L steps = true := by
  interval_cases L
  · exact ⟨_, check122w1⟩
  · exact ⟨_, check122w2⟩
  · exact ⟨_, check122w3⟩
  · exact ⟨_, check122w4⟩
  · exact ⟨_, check122w5⟩
  · exact ⟨_, check122w6⟩
  · exact ⟨_, check122w7⟩

private theorem exists_check124 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 124 L steps = true := by
  interval_cases L
  · exact ⟨_, check124w1⟩
  · exact ⟨_, check124w2⟩
  · exact ⟨_, check124w3⟩
  · exact ⟨_, check124w4⟩
  · exact ⟨_, check124w5⟩
  · exact ⟨_, check124w6⟩
  · exact ⟨_, check124w7⟩

private theorem exists_check126 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 126 L steps = true := by
  interval_cases L
  · exact ⟨_, check126w1⟩
  · exact ⟨_, check126w2⟩
  · exact ⟨_, check126w3⟩
  · exact ⟨_, check126w4⟩
  · exact ⟨_, check126w5⟩
  · exact ⟨_, check126w6⟩
  · exact ⟨_, check126w7⟩

private theorem exists_check146 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 146 L steps = true := by
  interval_cases L
  · exact ⟨_, check146w1⟩
  · exact ⟨_, check146w2⟩
  · exact ⟨_, check146w3⟩
  · exact ⟨_, check146w4⟩
  · exact ⟨_, check146w5⟩
  · exact ⟨_, check146w6⟩
  · exact ⟨_, check146w7⟩

private theorem exists_check156 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 156 L steps = true := by
  interval_cases L
  · exact ⟨_, check156w1⟩
  · exact ⟨_, check156w2⟩
  · exact ⟨_, check156w3⟩
  · exact ⟨_, check156w4⟩
  · exact ⟨_, check156w5⟩
  · exact ⟨_, check156w6⟩
  · exact ⟨_, check156w7⟩

private theorem exists_check158 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 158 L steps = true := by
  interval_cases L
  · exact ⟨_, check158w1⟩
  · exact ⟨_, check158w2⟩
  · exact ⟨_, check158w3⟩
  · exact ⟨_, check158w4⟩
  · exact ⟨_, check158w5⟩
  · exact ⟨_, check158w6⟩
  · exact ⟨_, check158w7⟩

private theorem exists_check182 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 182 L steps = true := by
  interval_cases L
  · exact ⟨_, check182w1⟩
  · exact ⟨_, check182w2⟩
  · exact ⟨_, check182w3⟩
  · exact ⟨_, check182w4⟩
  · exact ⟨_, check182w5⟩
  · exact ⟨_, check182w6⟩
  · exact ⟨_, check182w7⟩

private theorem exists_check186 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 186 L steps = true := by
  interval_cases L
  · exact ⟨_, check186w1⟩
  · exact ⟨_, check186w2⟩
  · exact ⟨_, check186w3⟩
  · exact ⟨_, check186w4⟩
  · exact ⟨_, check186w5⟩
  · exact ⟨_, check186w6⟩
  · exact ⟨_, check186w7⟩

private theorem exists_check190 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 190 L steps = true := by
  interval_cases L
  · exact ⟨_, check190w1⟩
  · exact ⟨_, check190w2⟩
  · exact ⟨_, check190w3⟩
  · exact ⟨_, check190w4⟩
  · exact ⟨_, check190w5⟩
  · exact ⟨_, check190w6⟩
  · exact ⟨_, check190w7⟩

private theorem exists_check198 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 198 L steps = true := by
  interval_cases L
  · exact ⟨_, check198w1⟩
  · exact ⟨_, check198w2⟩
  · exact ⟨_, check198w3⟩
  · exact ⟨_, check198w4⟩
  · exact ⟨_, check198w5⟩
  · exact ⟨_, check198w6⟩
  · exact ⟨_, check198w7⟩

private theorem exists_check214 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 214 L steps = true := by
  interval_cases L
  · exact ⟨_, check214w1⟩
  · exact ⟨_, check214w2⟩
  · exact ⟨_, check214w3⟩
  · exact ⟨_, check214w4⟩
  · exact ⟨_, check214w5⟩
  · exact ⟨_, check214w6⟩
  · exact ⟨_, check214w7⟩

private theorem exists_check218 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 218 L steps = true := by
  interval_cases L
  · exact ⟨_, check218w1⟩
  · exact ⟨_, check218w2⟩
  · exact ⟨_, check218w3⟩
  · exact ⟨_, check218w4⟩
  · exact ⟨_, check218w5⟩
  · exact ⟨_, check218w6⟩
  · exact ⟨_, check218w7⟩

private theorem exists_check242 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 242 L steps = true := by
  interval_cases L
  · exact ⟨_, check242w1⟩
  · exact ⟨_, check242w2⟩
  · exact ⟨_, check242w3⟩
  · exact ⟨_, check242w4⟩
  · exact ⟨_, check242w5⟩
  · exact ⟨_, check242w6⟩
  · exact ⟨_, check242w7⟩

private theorem exists_check246 (L : ℕ) (h1 : 1 ≤ L) (h7 : L ≤ 7) :
    ∃ steps, natMergeStepsCheck 246 L steps = true := by
  interval_cases L
  · exact ⟨_, check246w1⟩
  · exact ⟨_, check246w2⟩
  · exact ⟨_, check246w3⟩
  · exact ⟨_, check246w4⟩
  · exact ⟨_, check246w5⟩
  · exact ⟨_, check246w6⟩
  · exact ⟨_, check246w7⟩

/-- Each table of the list has a list that the check accepts at each window of one to seven
cells. -/
private theorem exists_check (r : ℕ) (hr : r ∈ openMergingTables) (L : ℕ) (h1 : 1 ≤ L)
    (h7 : L ≤ 7) : ∃ steps, natMergeStepsCheck r L steps = true := by
  simp only [openMergingTables, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [exists_check18 L h1 h7,
    exists_check22 L h1 h7,
    exists_check26 L h1 h7,
    exists_check28 L h1 h7,
    exists_check54 L h1 h7,
    exists_check58 L h1 h7,
    exists_check62 L h1 h7,
    exists_check70 L h1 h7,
    exists_check78 L h1 h7,
    exists_check82 L h1 h7,
    exists_check92 L h1 h7,
    exists_check94 L h1 h7,
    exists_check110 L h1 h7,
    exists_check114 L h1 h7,
    exists_check118 L h1 h7,
    exists_check122 L h1 h7,
    exists_check124 L h1 h7,
    exists_check126 L h1 h7,
    exists_check146 L h1 h7,
    exists_check156 L h1 h7,
    exists_check158 L h1 h7,
    exists_check182 L h1 h7,
    exists_check186 L h1 h7,
    exists_check190 L h1 h7,
    exists_check198 L h1 h7,
    exists_check214 L h1 h7,
    exists_check218 L h1 h7,
    exists_check242 L h1 h7,
    exists_check246 L h1 h7]

/-- Each table of the list has an end tap, so every nonzero finite configuration is in the growing
part there. -/
private theorem endTaps_of_mem : ∀ r ∈ openMergingTables,
    (wolframRule r 0 0 1 = 1 ∧ wolframRule r 1 0 0 = 1) ∨
      (wolframRule r 0 0 1 = 1 ∧ wolframRule r 1 0 0 = 0 ∧ wolframRule r 0 1 0 = 1 ∧
        wolframRule r 1 1 0 = 1) ∨
      (wolframRule r 1 0 0 = 1 ∧ wolframRule r 0 0 1 = 0 ∧ wolframRule r 0 1 0 = 1 ∧
        wolframRule r 0 1 1 = 1) := by
  decide

/-- **Twenty-nine tables carry no sliding block code of window up to seven with an injective law
but zero**: at each table of `openMergingTables`, a sliding block code of a window of at most seven
cells whose local rule sends the zero window to zero, a semiconjugacy from the table's update on the
light cone of any window restricted to the growing part to an injective law, is the zero code. The
code takes one value on merged states of a
fiber ([RuleSpace] §2 Proposition 2.6(ii)), and a finite list of pairs of states that merge reaches
every window from the zero window. -/
theorem blockCode_eq_zero_of_injective_law_of_mem_openMergingTables (r : ℕ)
    (hr : r ∈ openMergingTables) (hq : wolframRule r 0 0 0 = 0) (m : ℕ) {L : ℕ} (hL : L ≤ 7)
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule (wolframRule r) hq) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone m t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule (wolframRule r) hq)
          FiniteConfiguration.diam)) :
    g = 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · funext w
    rw [Subsingleton.elim w 0]
    exact hg
  · obtain ⟨steps, hsteps⟩ := exists_check r hr L hpos hL
    exact blockCode_eq_zero_of_natMergeStepsCheck r L steps hq
      (fun s hs => mem_growingPart_of_ne_zero_of_endTaps (wolframRule r) hq
        (endTaps_of_mem r hr) hs)
      hsteps m g hg hF hsq

/-- **The hypotheses of the exclusion hold together**, at table `18` with window `1`, the zero local
rule, the identity as the law and the light cone of the one-cell window restricted to the growing
part: the table is in the list and quiescent, the window is at most seven, the local rule sends the
zero window to zero, the law is injective and the code is a semiconjugacy. The conclusion forces the
code to be zero, so this shows only that the hypotheses are consistent. -/
theorem blockCode_eq_zero_of_injective_law_of_mem_openMergingTables_nonvacuous :
    18 ∈ openMergingTables ∧ ∃ hq : wolframRule 18 0 0 0 = 0, 1 ≤ 7 ∧
      (0 : (Fin 1 → ZMod 2) → ZMod 2) 0 = 0 ∧
      Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
      Nonautonomous.Semiconj (LocalRule.finRule (wolframRule 18) hq) id
        (fun _ => FiniteConfiguration.blockCode 1 (0 : (Fin 1 → ZMod 2) → ZMod 2)
          (Pi.zero_apply _))
        (fun t => lightCone 1 t ∩ Nonautonomous.GrowingPart
          (LocalRule.finRule (wolframRule 18) hq) FiniteConfiguration.diam) := by
  refine ⟨by decide, by decide, by norm_num, Pi.zero_apply _, Function.injective_id, ?_⟩
  intro t s _
  ext i
  change FiniteConfiguration.blockCode 1 (0 : (Fin 1 → ZMod 2) → ZMod 2) (Pi.zero_apply _)
      (LocalRule.finRule (wolframRule 18) _ s) i =
    FiniteConfiguration.blockCode 1 (0 : (Fin 1 → ZMod 2) → ZMod 2) (Pi.zero_apply _) s i
  rw [FiniteConfiguration.blockCode_apply, FiniteConfiguration.blockCode_apply]
  rfl

end ECA

/-! ## Axiom audit -/

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_of_mem_openMergingTables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_of_mem_openMergingTables

set_option linter.style.longLine false in
/-- info: 'ECA.blockCode_eq_zero_of_injective_law_of_mem_openMergingTables_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.blockCode_eq_zero_of_injective_law_of_mem_openMergingTables_nonvacuous

/-- info: 'ECA.mergeCertificates_tables' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.mergeCertificates_tables

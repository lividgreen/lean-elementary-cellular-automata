module

public import ECA.StretchCensus
public import ECA.EndpointClasses
public import ECA.BlockingWindow
public import ECA.CensusClosedForms
public import ECA.Doubling
public import ECA.KinkMonotone
public import ECA.MirrorColumns
public import ECA.ObservedColumnClasses
public import ECA.ParityEmulation
public import ECA.ReproductionBracket
public import ECA.Rule110Pieces
public import ECA.Rule126Difference
public import ECA.Rule126Powers
public import ECA.Rule126Rays
public import ECA.Rule146AsRule18
public import ECA.Rule182Domain
public import ECA.Rule182Powers
public import ECA.Rule22MoreSeeds
public import ECA.Rule22Seed1101
public import ECA.Rule22Seed1111
public import ECA.Rule22SeedFrames
public import ECA.Rule22TwoCells
public import ECA.TriangleFrame
public import ErgodicTheory.DrivenColumns
import all ECA.StretchColumns

/-!
# The census of leftmost columns as one statement
([RuleSpace] §4 Proposition 4.7)

The census of Proposition 4.7 runs over the quiescent tables growing by their endpoints and the
sixteen nonzero seeds of diameter at most five read from cell `0`; the propositions that follow it
decide its pairs one table at a time. This module gathers them: for each of the fifty-two tables
growing by their endpoints and each seed of `smallSeeds`, the column at the seed's leftmost cell
is eventually periodic exactly at a listed answer, at every pair but those of tables `30` and `86`
and two seeds of table `22`.

## Main results

* `leftmostCensusTables` — the fifty-two tables, `mem_leftmostCensusTables_iff` and
  `length_leftmostCensusTables` saying they are exactly the quiescent tables growing by their
  endpoints.
* `leftmostPeriodic` — the census's answer at a table and a seed.
* `leftmostCensusExcepted` — the pairs the census leaves undecided.
* `eventuallyPeriodic_observedColumn_leftmost_census` — **the census**: at each table growing by
  its endpoints and each seed of `smallSeeds` not excepted, the column at cell `0` is eventually
  periodic exactly when `leftmostPeriodic` says so.
* `leftmost_census_counts` — `798` pairs are decided, and the column is eventually periodic at
  `632` of them.
* `eventuallyPeriodic_observedColumn_leftmost_census_nonvacuous` — the census meets both answers.
-/

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

open private coe_listSeed from ECA.StretchColumns

/-- The twenty tables of the census beside the thirty-two of `stretchTables`, the rules that
grow by their endpoints and whose leftmost columns are decided one table at a time. -/
def leftmostCensusOtherTables : List ℕ :=
  [60, 102, 124, 18, 22, 26, 30, 82, 86, 90, 94, 110, 122, 126, 146, 150, 154, 182, 210, 218]

/-- The fifty-two tables growing by their endpoints that are quiescent. -/
def leftmostCensusTables : List ℕ := stretchTables ++ leftmostCensusOtherTables

/-- **The census's answer** at a table and a seed: whether the column at the seed's leftmost cell
is eventually periodic. At every table of `stretchTables` and at `60`, `102`, `124` and `110` it is
at every seed; at `18`, `26`, `90`, `146`, `150`, `154` and `182` at the single cell alone; and at
the other tables at the seeds the cases below list. -/
def leftmostPeriodic (N : ℕ) (s : List (ZMod 2)) : Bool :=
  if N ∈ stretchTables ++ [60, 102, 124, 110] then true
  else if N ∈ [18, 26, 90, 146, 150, 154, 182] then decide (s = [1])
  else if N = 22 then decide (s ∈ [[1], [1, 0, 1, 1, 1]])
  else if N = 82 then
    decide (s ∈ [[1], [1, 1], [1, 0, 0, 1], [1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 1, 0, 1, 1]])
  else if N = 94 then decide (s ∉ [[1, 1], [1, 0, 0, 1], [1, 1, 1, 1]])
  else if N = 122 then decide (s ∈ [[1], [1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]])
  else if N = 210 then
    decide (s ∉ [[1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1], [1, 0, 1, 1, 1]])
  else if N = 218 then decide (s ∉ [[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]])
  else false

/-- **The pairs the census leaves undecided**: tables `30` and `86` at every seed, where a seed has
at most one eventually periodic column (`[RuleSpace] §4` Proposition 4.19), and the seeds `11001`
and `10011` at table `22`. -/
def leftmostCensusExcepted (N : ℕ) (s : List (ZMod 2)) : Prop :=
  N = 30 ∨ N = 86 ∨ (N = 22 ∧ (s = [1, 1, 0, 0, 1] ∨ s = [1, 0, 0, 1, 1]))

instance (N : ℕ) (s : List (ZMod 2)) : Decidable (leftmostCensusExcepted N s) := by
  unfold leftmostCensusExcepted; infer_instance

/-- The pairs of the fifty-two tables and `smallSeeds` that are not excepted. -/
def leftmostCensusPairs : List (ℕ × List (ZMod 2)) :=
  leftmostCensusTables.flatMap fun N =>
    (smallSeeds.filter fun s => !decide (leftmostCensusExcepted N s)).map fun s => (N, s)

/-- The tables of the census are exactly the quiescent tables below `256` growing by their
endpoints. -/
theorem mem_leftmostCensusTables_iff :
    ∀ N < 256, (wolframRule N 0 0 0 = 0 ∧ LocalRule.GrowsByEndpoints (wolframRule N)) ↔
      N ∈ leftmostCensusTables := by
  decide +kernel

theorem length_leftmostCensusTables : leftmostCensusTables.length = 52 := by
  decide +kernel

private theorem mem_leftmostCensusTables {N : ℕ} (hN : N < 256) (hq : wolframRule N 0 0 0 = 0)
    (hg : LocalRule.GrowsByEndpoints (wolframRule N)) : N ∈ leftmostCensusTables :=
  (mem_leftmostCensusTables_iff N hN).mp ⟨hq, hg⟩

/-- **The counts**: `798` pairs of the census are decided, `632` of them with an eventually
periodic column. -/
theorem leftmost_census_counts :
    ((leftmostCensusPairs).length = 798) ∧
      ((leftmostCensusPairs).filter (fun p => leftmostPeriodic p.1 p.2)).length = 632 := by
  decide +kernel

/-! ## The column at cell `0`, the seeds and the named rules -/

/-- The column at cell `0` of the state `x` under the table `N` is eventually periodic. -/
private abbrev ColAt (N : ℕ) (hq : wolframRule N 0 0 0 = 0) (x : FiniteConfiguration) : Prop :=
  DrivenColumns.EventuallyPeriodic (observedColumn (finRule (wolframRule N) hq) x 0)

/-- The column at cell `0` of the seed `s` under the table `N` is eventually periodic. -/
private abbrev Col (N : ℕ) (hq : wolframRule N 0 0 0 = 0) (s : List (ZMod 2)) : Prop :=
  ColAt N hq (listSeed s)

private theorem col_congr {f g : LocalRule} (h : f = g) {hf : f 0 0 0 = 0} {hg : g 0 0 0 = 0}
    (s : FiniteConfiguration) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hf) s 0) ↔
      DrivenColumns.EventuallyPeriodic (observedColumn (finRule g hg) s 0) := by
  subst h
  exact Iff.rfl

private theorem f18_eq : f18 = wolframRule 18 := by funext a b c; revert a b c; decide
private theorem f26_eq : f26 = wolframRule 26 := by funext a b c; revert a b c; decide
private theorem f60_eq : f60 = wolframRule 60 := by funext a b c; revert a b c; decide
private theorem f82_eq : f82 = wolframRule 82 := by funext a b c; revert a b c; decide
private theorem f90_eq : f90 = wolframRule 90 := by funext a b c; revert a b c; decide
private theorem f102_eq : f102 = wolframRule 102 := by funext a b c; revert a b c; decide
private theorem f146_eq : f146 = wolframRule 146 := by funext a b c; revert a b c; decide
private theorem f150_eq : f150 = wolframRule 150 := by funext a b c; revert a b c; decide
private theorem f154_eq : f154 = wolframRule 154 := by funext a b c; revert a b c; decide
private theorem f210_eq : f210 = wolframRule 210 := by funext a b c; revert a b c; decide

private theorem listSeed_apply (L : List (ZMod 2)) (i : ℤ) :
    listSeed L i = if 0 ≤ i then L.getD i.toNat 0 else 0 := by
  have h : listSeed L i = (⇑(listSeed L)) i := rfl
  rw [h, coe_listSeed]
  simp [listConfig, listVal]

private theorem getD_of_length_le {L : List (ZMod 2)} {n : ℕ} (h : L.length ≤ n) :
    L.getD n 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

private theorem lt_length_of_getD_ne {L : List (ZMod 2)} {n : ℕ} (h : L.getD n 0 ≠ 0) :
    n < L.length := by
  by_contra hn
  apply h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- A seed whose cell `0` is set and which has a second set cell. -/
private def TwoCells (L : List (ZMod 2)) : Prop :=
  L.getD 0 0 = 1 ∧ ∃ k < L.length, 0 < k ∧ L.getD k 0 = 1

private instance (L : List (ZMod 2)) : Decidable (TwoCells L) := by
  unfold TwoCells; infer_instance

/-- All set cells of the seed are at even places. -/
private def EvenCells (L : List (ZMod 2)) : Prop :=
  ∀ n < L.length, L.getD n 0 ≠ 0 → n % 2 = 0

private instance (L : List (ZMod 2)) : Decidable (EvenCells L) := by
  unfold EvenCells; infer_instance

private theorem listSeed_support_min (L : List (ZMod 2)) (h0 : L.getD 0 0 = 1) :
    ∃ hs : (listSeed L).support.Nonempty, (listSeed L).support.min' hs = 0 := by
  have hmem : (0 : ℤ) ∈ (listSeed L).support := by
    rw [Finsupp.mem_support_iff, listSeed_apply, ite_eq_left le_rfl, Int.toNat_zero, h0]
    exact one_ne_zero
  refine ⟨⟨0, hmem⟩, le_antisymm (Finset.min'_le _ _ hmem) ?_⟩
  apply Finset.le_min'
  intro y hy
  rw [Finsupp.mem_support_iff, listSeed_apply] at hy
  by_contra hlt
  exact hy (by simp [not_le.mpr (not_le.mp hlt)])

private theorem one_lt_card_support {L : List (ZMod 2)} (h : TwoCells L) :
    1 < (listSeed L).support.card := by
  obtain ⟨h0, k, hkL, hk0, hk⟩ := h
  rw [Finset.one_lt_card]
  refine ⟨0, ?_, (k : ℤ), ?_, by omega⟩
  · rw [Finsupp.mem_support_iff, listSeed_apply, ite_eq_left le_rfl, Int.toNat_zero, h0]
    exact one_ne_zero
  · rw [Finsupp.mem_support_iff, listSeed_apply, ite_eq_left (Int.natCast_nonneg k),
      Int.toNat_natCast, hk]
    exact one_ne_zero

private theorem oneParity_listSeed {L : List (ZMod 2)} (h : EvenCells L) :
    (listSeed L).OneParity := by
  intro i j hi hj
  rw [listSeed_apply] at hi hj
  have hi0 : 0 ≤ i := by
    by_contra hc
    exact hi (by simp [hc])
  have hj0 : 0 ≤ j := by
    by_contra hc
    exact hj (by simp [hc])
  simp only [hi0, hj0, ite_true] at hi hj
  have h1 := h _ (lt_length_of_getD_ne hi) hi
  have h2 := h _ (lt_length_of_getD_ne hj) hj
  rw [Int.even_iff]
  omega

private theorem not_ep_min_f90 {L : List (ZMod 2)} (h : TwoCells L) (hq : f90 0 0 0 = 0) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f90 hq) (listSeed L) 0) := by
  obtain ⟨hs, hmin⟩ := listSeed_support_min L h.1
  have := not_eventuallyPeriodic_observedColumn_min_f90 (listSeed L) hs (one_lt_card_support h)
  rwa [hmin] at this

private theorem not_ep_min_f150 {L : List (ZMod 2)} (h : TwoCells L) (hq : f150 0 0 0 = 0) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f150 hq) (listSeed L) 0) := by
  obtain ⟨hs, hmin⟩ := listSeed_support_min L h.1
  have := not_eventuallyPeriodic_observedColumn_min_f150 (listSeed L) hs (one_lt_card_support h)
  rwa [hmin] at this

private theorem not_ep_min_oneParity {f : LocalRule} (hf : LocalRule.AgreesOffAdjacent f)
    {L : List (ZMod 2)} (h : TwoCells L) (hp : EvenCells L) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hf.1) (listSeed L) 0) := by
  obtain ⟨hs, hmin⟩ := listSeed_support_min L h.1
  have := not_eventuallyPeriodic_observedColumn_min_of_oneParity f hf (listSeed L)
    (oneParity_listSeed hp) hs (one_lt_card_support h)
  rwa [hmin] at this

/-- The single cell is mirror symmetric about cell `0`. -/
private theorem mirror_single : ∀ i, listSeed [1] (0 + i) = listSeed [1] (0 - i) := by
  intro i
  rw [listSeed_one, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : i = 0
  · subst h; simp
  · have h1 : ¬ 0 + i = (0 : ℤ) := fun hh => h (by omega)
    have h2 : ¬ 0 - i = (0 : ℤ) := fun hh => h (by omega)
    rw [ite_eq_right h1, ite_eq_right h2]

private theorem ep_single_oneParity {f : LocalRule} (hf : LocalRule.AgreesOffAdjacent f) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hf.1) (listSeed [1]) 0) := by
  refine (eventuallyPeriodic_observedColumn_iff_of_oneParity f hf (listSeed [1]) ?_ 0).mpr
    mirror_single
  exact oneParity_listSeed (by decide)

/-! ## Seeds as sets of cells, and the doubled seed `1111` -/

/-- The set cells of a seed read as a list from cell `0`. -/
private def seedCells (L : List (ZMod 2)) : Finset ℤ :=
  ((List.range L.length).filter (fun n => decide (L.getD n 0 ≠ 0))).toFinset.image
    (fun n : ℕ => (n : ℤ))

private theorem listSeed_eq_triangleSeed (L : List (ZMod 2)) :
    listSeed L = triangleSeed (seedCells L) := by
  ext i
  rw [listSeed_apply, triangleSeed_apply]
  by_cases hi : 0 ≤ i
  · have hmem : i ∈ seedCells L ↔ L.getD i.toNat 0 ≠ 0 := by
      simp only [seedCells, Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      constructor
      · rintro ⟨n, ⟨_, hn⟩, rfl⟩
        simpa using hn
      · intro h
        exact ⟨i.toNat, ⟨lt_length_of_getD_ne h, h⟩, by omega⟩
    rw [ite_eq_left hi]
    by_cases h : L.getD i.toNat 0 = 0
    · rw [h, ite_eq_right (fun hh => (hmem.mp hh) h)]
    · rw [ite_eq_left (hmem.mpr h)]
      revert h
      generalize L.getD i.toNat 0 = x
      revert x
      decide
  · have : i ∉ seedCells L := by
      simp only [seedCells, Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_range,
        decide_eq_true_eq, not_exists, not_and]
      intro n _ hn
      omega
    rw [ite_eq_right hi, ite_eq_right this]

/-- A family of seeds given as sets of cells, with the property of the seed read from them,
holds for the same family read as lists. -/
private theorem triangle_transfer {P : FiniteConfiguration → Prop} {SF : Finset (Finset ℤ)}
    {LF : List (List (ZMod 2))} (hP : ∀ S ∈ SF, P (triangleSeed S))
    (hc : ∀ L ∈ LF, seedCells L ∈ SF) : ∀ L ∈ LF, P (listSeed L) := by
  intro L hL
  rw [listSeed_eq_triangleSeed]
  exact hP _ (hc L hL)

private theorem listSeed_1111_eq_dbl : listSeed [1, 1, 1, 1] = dbl (listSeed [1, 1]) := by
  ext j
  rw [dbl_apply, listSeed_apply, listSeed_apply]
  by_cases hj : 0 ≤ j
  · have hj2 : 0 ≤ j / 2 := by omega
    rw [ite_eq_left hj, ite_eq_left hj2]
    lift j to ℕ using hj
    have h : ((j : ℤ) / 2).toNat = j / 2 := by omega
    rw [h, Int.toNat_natCast]
    by_cases h4 : j < 4
    · interval_cases j <;> rfl
    · rw [getD_of_length_le (by simp; omega), getD_of_length_le (by simp; omega)]
  · have hj2 : ¬ 0 ≤ j / 2 := by omega
    rw [ite_eq_right hj, ite_eq_right hj2]

private theorem listSeed_eleven_ne_zero : listSeed [1, 1] ≠ 0 := by
  intro h
  have := congrArg (fun x : FiniteConfiguration => x 0) h
  simp only [listSeed_apply] at this
  revert this
  decide

/-- The seed `1111` is the doubled state of the seed `11`, so at tables `94`, `122` and `126` its
column is not eventually periodic. -/
private theorem not_col_1111 (N : ℕ) (hq : wolframRule N 0 0 0 = 0)
    (hA : DoubledAgree (wolframRule N)) : ¬ Col N hq [1, 1, 1, 1] := by
  have := not_eventuallyPeriodic_observedColumn_dbl_of_ne_zero (wolframRule N) hq hA
    (listSeed [1, 1]) listSeed_eleven_ne_zero 0
  rwa [← listSeed_1111_eq_dbl] at this

/-! ## One table at a time -/

/-- **Rule `126`: the column from the single cell is not eventually periodic**
([RuleSpace] §5 Proposition 5.34), the center column read as the observed column at cell `0`. -/
private theorem not_ep_single_126 (hq : wolframRule 126 0 0 0 = 0) : ¬ Col 126 hq [1] := by
  have h := not_eventuallyPeriodic_observedRationalRay_f126_single_zero
  rw [observedRationalRay_zero, ← listSeed_one] at h
  exact h

/-- A table is decided when its seeds of `smallSeeds` are covered by two lists, one at which the
column is eventually periodic and one at which it is not, agreeing with the answer. -/
private theorem census_of_lists {N : ℕ} {hq : wolframRule N 0 0 0 = 0}
    (A B : List (List (ZMod 2))) (hA : ∀ s ∈ A, Col N hq s) (hB : ∀ s ∈ B, ¬ Col N hq s)
    (hcov : smallSeeds.all (fun s => decide (leftmostCensusExcepted N s) ||
      (decide (s ∈ A) && leftmostPeriodic N s) ||
      (decide (s ∈ B) && !leftmostPeriodic N s)) = true) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted N s →
      (Col N hq s ↔ leftmostPeriodic N s = true) := by
  intro s hs hx
  have h := List.all_eq_true.mp hcov s hs
  simp only [hx, decide_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with ⟨hsA, hl⟩ | ⟨hsB, hl⟩
  · exact iff_of_true (hA s hsA) hl
  · exact iff_of_false (hB s hsB) (by simp [hl])

private theorem head_one : ∀ s ∈ smallSeeds, s.getD 0 0 = 1 := by decide

private theorem tbl_trueTable (N : ℕ) (hq : wolframRule N 0 0 0 = 0)
    (hN : N ∈ stretchTables ++ [60, 102, 124, 110])
    (hA : ∀ s ∈ smallSeeds, Col N hq s) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted N s →
      (Col N hq s ↔ leftmostPeriodic N s = true) := by
  intro s hs _
  refine iff_of_true (hA s hs) ?_
  simp only [leftmostPeriodic, hN, ite_true]

private theorem tbl_stretch (N : ℕ) (hq : wolframRule N 0 0 0 = 0) (hN : N ∈ stretchTables) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted N s →
      (Col N hq s ↔ leftmostPeriodic N s = true) :=
  tbl_trueTable N hq (List.mem_append_left _ hN)
    (fun s hs => eventuallyPeriodic_observedColumn_stretchCensus N hN hq s hs 0)

private theorem tbl_60 (hq : wolframRule 60 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 60 s →
      (Col 60 hq s ↔ leftmostPeriodic 60 s = true) :=
  tbl_trueTable 60 hq (by decide)
    (fun s _ => (col_congr f60_eq _).mp (eventuallyPeriodic_observedColumn_f60 _ 0))

private theorem tbl_102 (hq : wolframRule 102 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 102 s →
      (Col 102 hq s ↔ leftmostPeriodic 102 s = true) :=
  tbl_trueTable 102 hq (by decide)
    (fun s _ => (col_congr f102_eq _).mp (eventuallyPeriodic_observedColumn_f102 _ 0))

private theorem tbl_124 (hq : wolframRule 124 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 124 s →
      (Col 124 hq s ↔ leftmostPeriodic 124 s = true) :=
  tbl_trueTable 124 hq (by decide) (fun s hs => by
    obtain ⟨hmem, hmin⟩ := listSeed_support_min s (head_one s hs)
    have := eventuallyPeriodic_observedColumn_min_of_frozenLeftEdge (wolframRule 124) hq
      (by decide) (by decide) (by decide) (listSeed s) hmem
    rwa [hmin] at this)

private theorem tbl_110 (hq : wolframRule 110 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 110 s →
      (Col 110 hq s ↔ leftmostPeriodic 110 s = true) :=
  tbl_trueTable 110 hq (by decide)
    (fun s hs => eventuallyPeriodic_observedColumn_wolframRule110_smallSeeds hq s hs 0)

/-- Tables `30` and `86` are excepted at every seed. -/
private theorem tbl_30 (hq : wolframRule 30 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 30 s →
      (Col 30 hq s ↔ leftmostPeriodic 30 s = true) :=
  census_of_lists [] [] (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) (by decide +kernel)

private theorem tbl_86 (hq : wolframRule 86 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 86 s →
      (Col 86 hq s ↔ leftmostPeriodic 86 s = true) :=
  census_of_lists [] [] (fun _ h => absurd h List.not_mem_nil)
    (fun _ h => absurd h List.not_mem_nil) (by decide +kernel)

private theorem twoCells_tail : ∀ s ∈ smallSeeds.tail, TwoCells s := by decide

private theorem tbl_90 (hq : wolframRule 90 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 90 s →
      (Col 90 hq s ↔ leftmostPeriodic 90 s = true) :=
  census_of_lists [[1]] smallSeeds.tail
    (fun s hs => by
      obtain rfl : s = [1] := by simpa using hs
      exact (col_congr f90_eq _).mp
        (eventuallyPeriodic_observedColumn_f90_of_mirror _ 0 mirror_single))
    (fun s hs h => not_ep_min_f90 (twoCells_tail s hs) hq90 ((col_congr f90_eq _).mpr h))
    (by decide +kernel)

private theorem tbl_150 (hq : wolframRule 150 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 150 s →
      (Col 150 hq s ↔ leftmostPeriodic 150 s = true) :=
  census_of_lists [[1]] smallSeeds.tail
    (fun s hs => by
      obtain rfl : s = [1] := by simpa using hs
      refine (col_congr f150_eq _).mp
        ((eventuallyPeriodic_observedColumn_f150_iff _ 0).mpr mirror_single))
    (fun s hs h => not_ep_min_f150 (twoCells_tail s hs) hq150 ((col_congr f150_eq _).mpr h))
    (by decide +kernel)

private theorem evenCells_ep : ∀ s ∈ ([[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]] :
    List (List (ZMod 2))), TwoCells s ∧ EvenCells s := by decide

private theorem tbl_22 (hq : wolframRule 22 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 22 s →
      (Col 22 hq s ↔ leftmostPeriodic 22 s = true) :=
  census_of_lists [[1], [1, 0, 1, 1, 1]]
    ([[1, 1], [1, 1, 1], [1, 0, 1], [1, 0, 0, 1], [1, 0, 0, 0, 1], [1, 1, 0, 1, 1],
      [1, 1, 1, 1, 1]] ++ [[1, 0, 1, 0, 1], [1, 1, 1, 0, 1]] ++
      [[1, 1, 0, 1], [1, 1, 1, 1], [1, 0, 1, 1]])
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact eventuallyPeriodic_observedColumn_f22_single
      · exact eventuallyPeriodic_observedColumn_f22_seed10111)
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨not_eventuallyPeriodic_observedColumn_f22_twoCells,
        not_eventuallyPeriodic_observedColumn_f22_seedFrames⟩, fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact not_eventuallyPeriodic_observedColumn_f22_seed1101
      · exact not_eventuallyPeriodic_observedColumn_f22_seed1111
      · exact not_eventuallyPeriodic_observedColumn_f22_seed1011⟩)
    (by decide +kernel)

private theorem tbl_18 (hq : wolframRule 18 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 18 s →
      (Col 18 hq s ↔ leftmostPeriodic 18 s = true) :=
  census_of_lists [[1]]
    ([[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]] ++ [[1, 1], [1, 0, 0, 1]] ++ [[1, 1, 1, 1]] ++
      [[1, 1, 0, 1], [1, 0, 1, 1]] ++
      [[1, 1, 1], [1, 1, 0, 0, 1], [1, 1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 1, 0, 1, 1],
        [1, 0, 1, 1, 1], [1, 1, 1, 1, 1]])
    (fun s hs => by
      obtain rfl : s = [1] := by simpa using hs
      exact ep_single_oneParity (f := wolframRule 18) (by decide))
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨List.forall_mem_append.2
        ⟨fun s hs => not_ep_min_oneParity (f := wolframRule 18) (by decide)
          (evenCells_ep s hs).1 (evenCells_ep s hs).2,
        fun s hs h => not_eventuallyPeriodic_observedColumn_f18_of_f126 s hs
          ((col_congr f18_eq _).mpr h)⟩, fun s hs h => by
          obtain rfl : s = [1, 1, 1, 1] := by simpa using hs
          exact not_eventuallyPeriodic_observedColumn_f18_one_one_one_one
            ((col_congr f18_eq _).mpr h)⟩, fun s hs h =>
        not_eventuallyPeriodic_observedColumn_f18_odd_weight s hs ((col_congr f18_eq _).mpr h)⟩,
      fun s hs h => not_eventuallyPeriodic_observedColumn_f18_reaches_oneParity s hs
        ((col_congr f18_eq _).mpr h)⟩)
    (by decide +kernel)

private theorem tbl_146 (hq : wolframRule 146 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 146 s →
      (Col 146 hq s ↔ leftmostPeriodic 146 s = true) :=
  census_of_lists [[1]]
    ([[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]] ++
      [[1, 1], [1, 0, 0, 1], [1, 1, 0, 1], [1, 0, 1, 1]] ++ [[1, 1, 1, 1]] ++
      [[1, 1, 1], [1, 1, 0, 0, 1], [1, 1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 1, 0, 1, 1],
        [1, 0, 1, 1, 1], [1, 1, 1, 1, 1]])
    (fun s hs => by
      obtain rfl : s = [1] := by simpa using hs
      exact ep_single_oneParity (f := wolframRule 146) (by decide))
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨fun s hs => not_ep_min_oneParity (f := wolframRule 146) (by decide)
          (evenCells_ep s hs).1 (evenCells_ep s hs).2,
        fun s hs h => not_eventuallyPeriodic_observedColumn_f146 s hs
          ((col_congr f146_eq _).mpr h)⟩, fun s hs h => by
          obtain rfl : s = [1, 1, 1, 1] := by simpa using hs
          exact not_eventuallyPeriodic_observedColumn_f146_one_one_one_one
            ((col_congr f146_eq _).mpr h)⟩, fun s hs h =>
        not_eventuallyPeriodic_observedColumn_f146_reaches_oneParity s hs
          ((col_congr f146_eq _).mpr h)⟩)
    (by decide +kernel)

private theorem tbl_82 (hq : wolframRule 82 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 82 s →
      (Col 82 hq s ↔ leftmostPeriodic 82 s = true) :=
  census_of_lists
    ([[1]] ++ [[1, 1], [1, 0, 0, 1], [1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 1, 0, 1, 1]])
    ([[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]] ++
      [[1, 1, 1], [1, 0, 1, 1], [1, 1, 1, 1], [1, 0, 1, 1, 1], [1, 1, 0, 0, 1], [1, 1, 1, 0, 1],
        [1, 1, 1, 1, 1]])
    (List.forall_mem_append.2 ⟨fun s hs => by
        obtain rfl : s = [1] := by simpa using hs
        exact ep_single_oneParity (f := wolframRule 82) (by decide),
      triangle_transfer (P := ColAt 82 hq)
        (fun S hS => (col_congr f82_eq _).mp
          (eventuallyPeriodic_observedColumn_min_f82_triangle S hS).2)
        (by decide +kernel)⟩)
    (List.forall_mem_append.2 ⟨fun s hs => not_ep_min_oneParity (f := wolframRule 82)
        (by decide) (evenCells_ep s hs).1 (evenCells_ep s hs).2,
      triangle_transfer (P := fun x => ¬ ColAt 82 hq x)
        (fun S hS h => (not_eventuallyPeriodic_observedColumn_min_f82_parityAnchor S hS).2
          ((col_congr f82_eq _).mpr h))
        (by decide +kernel)⟩)
    (by decide +kernel)

private theorem tbl_210 (hq : wolframRule 210 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 210 s →
      (Col 210 hq s ↔ leftmostPeriodic 210 s = true) :=
  census_of_lists
    ([[1]] ++ [[1, 1], [1, 1, 1], [1, 0, 0, 1], [1, 1, 0, 1], [1, 1, 1, 1], [1, 0, 0, 1, 1],
      [1, 1, 0, 0, 1], [1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 1, 1, 1, 1]])
    ([[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]] ++ [[1, 0, 1, 1], [1, 0, 1, 1, 1]])
    (List.forall_mem_append.2 ⟨fun s hs => by
        obtain rfl : s = [1] := by simpa using hs
        exact ep_single_oneParity (f := wolframRule 210) (by decide),
      triangle_transfer (P := ColAt 210 hq)
        (fun S hS => (col_congr f210_eq _).mp
          (eventuallyPeriodic_observedColumn_min_f210_triangle S hS).2)
        (by decide +kernel)⟩)
    (List.forall_mem_append.2 ⟨fun s hs => not_ep_min_oneParity (f := wolframRule 210)
        (by decide) (evenCells_ep s hs).1 (evenCells_ep s hs).2,
      triangle_transfer (P := fun x => ¬ ColAt 210 hq x)
        (fun S hS h => (not_eventuallyPeriodic_observedColumn_min_f210_parityAnchor S hS).2
          ((col_congr f210_eq _).mpr h))
        (by decide +kernel)⟩)
    (by decide +kernel)

private theorem tbl_26 (hq : wolframRule 26 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 26 s →
      (Col 26 hq s ↔ leftmostPeriodic 26 s = true) :=
  census_of_lists [[1]]
    ([[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]] ++
      [[1, 1], [1, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 1, 0, 1, 1]] ++
      [[1, 1, 1], [1, 1, 0, 1], [1, 1, 1, 1], [1, 0, 0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1],
        [1, 1, 1, 1, 1]])
    (fun s hs => by
      obtain rfl : s = [1] := by simpa using hs
      exact ep_single_oneParity (f := wolframRule 26) (by decide))
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun s hs =>
        not_ep_min_oneParity (f := wolframRule 26) (by decide)
          (evenCells_ep s hs).1 (evenCells_ep s hs).2,
      triangle_transfer (P := fun x => ¬ ColAt 26 hq x)
        (fun S hS h => (not_eventuallyPeriodic_observedColumn_min_f26_triangle S hS).2
          ((col_congr f26_eq _).mpr h))
        (by decide +kernel)⟩,
      triangle_transfer (P := fun x => ¬ ColAt 26 hq x)
        (fun S hS h => (not_eventuallyPeriodic_observedColumn_min_f26_parityAnchor S hS).2
          ((col_congr f26_eq _).mpr h))
        (by decide +kernel)⟩)
    (by decide +kernel)

private theorem tbl_154 (hq : wolframRule 154 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 154 s →
      (Col 154 hq s ↔ leftmostPeriodic 154 s = true) :=
  census_of_lists [[1]]
    ([[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]] ++
      [[1, 1], [1, 0, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 0, 0, 1],
        [1, 1, 0, 1, 1], [1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1]] ++
      [[1, 1, 0, 1], [1, 1, 1, 0, 1]])
    (fun s hs => by
      obtain rfl : s = [1] := by simpa using hs
      exact ep_single_oneParity (f := wolframRule 154) (by decide))
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun s hs =>
        not_ep_min_oneParity (f := wolframRule 154) (by decide)
          (evenCells_ep s hs).1 (evenCells_ep s hs).2,
      triangle_transfer (P := fun x => ¬ ColAt 154 hq x)
        (fun S hS h => (not_eventuallyPeriodic_observedColumn_min_f154_triangle S hS).2
          ((col_congr f154_eq _).mpr h))
        (by decide +kernel)⟩,
      triangle_transfer (P := fun x => ¬ ColAt 154 hq x)
        (fun S hS h => (not_eventuallyPeriodic_observedColumn_min_f154_parityAnchor S hS).2
          ((col_congr f154_eq _).mpr h))
        (by decide +kernel)⟩)
    (by decide +kernel)

private theorem agreesOffAdjacent_218 : LocalRule.AgreesOffAdjacent (wolframRule 218) := by
  decide

private theorem tbl_218 (hq : wolframRule 218 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 218 s →
      (Col 218 hq s ↔ leftmostPeriodic 218 s = true) :=
  census_of_lists
    ([[1]] ++ [[1, 1], [1, 1, 1], [1, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 1],
      [1, 0, 0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 0, 0, 1], [1, 1, 0, 1, 1], [1, 1, 1, 0, 1],
      [1, 1, 1, 1, 1]])
    [[1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]]
    (List.forall_mem_append.2 ⟨fun s hs => by
        obtain rfl : s = [1] := by simpa using hs
        exact ep_single_oneParity (f := wolframRule 218) agreesOffAdjacent_218, fun s hs =>
      eventuallyPeriodic_observedColumn_blockingCensus (218, s) (by
        revert s; decide +kernel) hq⟩)
    (fun s hs => not_ep_min_oneParity (f := wolframRule 218) agreesOffAdjacent_218
      (evenCells_ep s hs).1 (evenCells_ep s hs).2)
    (by decide +kernel)

private theorem tbl_94 (hq : wolframRule 94 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 94 s →
      (Col 94 hq s ↔ leftmostPeriodic 94 s = true) :=
  census_of_lists
    [[1], [1, 0, 1], [1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 0, 1, 1],
      [1, 0, 1, 0, 1], [1, 0, 1, 1, 1], [1, 1, 0, 0, 1], [1, 1, 0, 1, 1], [1, 1, 1, 0, 1],
      [1, 1, 1, 1, 1]]
    ([[1, 1], [1, 0, 0, 1]] ++ [[1, 1, 1, 1]])
    (fun s hs => eventuallyPeriodic_observedColumn_blockingCensus (94, s) (by
        revert s; decide +kernel) hq)
    (List.forall_mem_append.2 ⟨fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact not_eventuallyPeriodic_observedColumn_f94_eleven
        · exact not_eventuallyPeriodic_observedColumn_doubled_census.1, fun s hs => by
        obtain rfl : s = [1, 1, 1, 1] := by simpa using hs
        exact not_col_1111 94 hq (by decide)⟩)
    (by decide +kernel)

private theorem tbl_122 (hq : wolframRule 122 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 122 s →
      (Col 122 hq s ↔ leftmostPeriodic 122 s = true) :=
  census_of_lists [[1], [1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]]
    ([[1, 1]] ++ [[1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 1, 1, 1]] ++
      [[1, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 0, 1, 1, 1],
        [1, 1, 0, 0, 1], [1, 1, 1, 0, 1]] ++ [[1, 1, 1, 1]])
    eventuallyPeriodic_observedColumn_f122_census
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨fun s hs => by
        obtain rfl : s = [1, 1] := by simpa using hs
        exact not_eventuallyPeriodic_observedColumn_f122_eleven,
      not_eventuallyPeriodic_observedColumn_dblCenter_census.2⟩,
      not_eventuallyPeriodic_observedColumn_f122_lone_census⟩, fun s hs => by
        obtain rfl : s = [1, 1, 1, 1] := by simpa using hs
        exact not_col_1111 122 hq (by decide)⟩)
    (by decide +kernel)

private theorem tbl_126 (hq : wolframRule 126 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 126 s →
      (Col 126 hq s ↔ leftmostPeriodic 126 s = true) :=
  census_of_lists []
    ([[1], [1, 1]] ++ [[1, 0, 1], [1, 1, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1], [1, 1, 0, 1, 1],
      [1, 1, 1, 1, 1]] ++ [[1, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 1]] ++
      [[1, 0, 0, 1, 1], [1, 1, 0, 0, 1]] ++ [[1, 0, 1, 1, 1], [1, 1, 1, 0, 1]] ++ [[1, 1, 1, 1]])
    (fun s hs => absurd hs List.not_mem_nil)
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2
      ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact not_ep_single_126 hq
        · exact not_eventuallyPeriodic_observedColumn_f126_eleven,
      not_eventuallyPeriodic_observedColumn_dblCenter_census.1⟩,
      fun s hs => not_eventuallyPeriodic_observedColumn_doubled_census.2 s hs⟩,
      not_eventuallyPeriodic_observedColumn_f126_merged_census⟩,
      not_eventuallyPeriodic_observedColumn_f126_powers_census⟩, fun s hs => by
        obtain rfl : s = [1, 1, 1, 1] := by simpa using hs
        exact not_col_1111 126 hq (by decide)⟩)
    (by decide +kernel)

private theorem tbl_182 (hq : wolframRule 182 0 0 0 = 0) :
    ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted 182 s →
      (Col 182 hq s ↔ leftmostPeriodic 182 s = true) := by
  intro s hs hx
  have h1 : s ∈ ([[1], [1, 1], [1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 0, 1], [1, 0, 0, 1],
        [1, 0, 0, 0, 1], [1, 0, 1, 0, 1], [1, 1, 0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1],
        [1, 0, 0, 1, 1], [1, 1, 0, 0, 1]] : List (List (ZMod 2))) ∨
      s ∈ ([[1, 0, 1, 1], [1, 1, 0, 1]] : List (List (ZMod 2))) := by
    revert s; decide +kernel
  have h2 : (s = [1] ↔ leftmostPeriodic 182 s = true) := by
    revert s; decide +kernel
  rcases h1 with h1 | h1
  · exact (eventuallyPeriodic_observedColumn_f182_census s h1).trans h2
  · refine iff_of_false (not_eventuallyPeriodic_observedColumn_f182_powers_census s h1) ?_
    intro hl
    have := h2.mpr hl
    subst this
    simp at h1

/-- **The census of leftmost columns** ([RuleSpace] §4 Proposition 4.7's census, decided one table
at a time by Propositions 4.5, 4.8 to 4.18 and 4.20 to 4.29): at each of the fifty-two quiescent
tables growing by their endpoints and each seed of `smallSeeds` not excepted, the column at cell
`0` is eventually periodic exactly when `leftmostPeriodic` says so. The excepted pairs are tables
`30` and `86`, where Proposition 4.19 leaves a seed at most one eventually periodic column and
none is decided here, and the seeds `11001` and `10011` at table `22`, which are undecided. -/
theorem eventuallyPeriodic_observedColumn_leftmost_census :
    ∀ N < 256, ∀ (hq : wolframRule N 0 0 0 = 0), LocalRule.GrowsByEndpoints (wolframRule N) →
      ∀ s ∈ smallSeeds, ¬ leftmostCensusExcepted N s →
        (DrivenColumns.EventuallyPeriodic
            (observedColumn (finRule (wolframRule N) hq) (listSeed s) 0) ↔
          leftmostPeriodic N s = true) := by
  intro N hN hq hg
  have hm := mem_leftmostCensusTables hN hq hg
  simp only [leftmostCensusTables, leftmostCensusOtherTables, List.mem_append] at hm
  rcases hm with hm | hm
  · exact tbl_stretch N hq hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [tbl_60 hq, tbl_102 hq, tbl_124 hq, tbl_18 hq, tbl_22 hq, tbl_26 hq, tbl_30 hq,
      tbl_82 hq, tbl_86 hq, tbl_90 hq, tbl_94 hq, tbl_110 hq, tbl_122 hq, tbl_126 hq, tbl_146 hq,
      tbl_150 hq, tbl_154 hq, tbl_182 hq, tbl_210 hq, tbl_218 hq]

/-- **The census meets both answers**: at table `110` the column from the seed `11` is eventually
periodic and `leftmostPeriodic` says so, and at table `90` it is not and `leftmostPeriodic` says
so, the two tables being quiescent and growing by their endpoints and the seed in `smallSeeds` and
not excepted at both. -/
theorem eventuallyPeriodic_observedColumn_leftmost_census_nonvacuous :
    ∃ (h110 : wolframRule 110 0 0 0 = 0) (h90 : wolframRule 90 0 0 0 = 0),
      110 < 256 ∧ 90 < 256 ∧ LocalRule.GrowsByEndpoints (wolframRule 110) ∧
        LocalRule.GrowsByEndpoints (wolframRule 90) ∧
        [1, 1] ∈ smallSeeds ∧ ¬ leftmostCensusExcepted 110 [1, 1] ∧
        ¬ leftmostCensusExcepted 90 [1, 1] ∧
        (DrivenColumns.EventuallyPeriodic
            (observedColumn (finRule (wolframRule 110) h110) (listSeed [1, 1]) 0) ∧
          leftmostPeriodic 110 [1, 1] = true) ∧
        (¬ DrivenColumns.EventuallyPeriodic
            (observedColumn (finRule (wolframRule 90) h90) (listSeed [1, 1]) 0) ∧
          leftmostPeriodic 90 [1, 1] = false) := by
  have h110 : wolframRule 110 0 0 0 = 0 := by decide
  have h90 : wolframRule 90 0 0 0 = 0 := by decide
  have hs : [1, 1] ∈ smallSeeds := by decide
  have hx110 : ¬ leftmostCensusExcepted 110 [1, 1] := by decide
  have hx90 : ¬ leftmostCensusExcepted 90 [1, 1] := by decide
  have hg110 : LocalRule.GrowsByEndpoints (wolframRule 110) := by decide
  have hg90 : LocalRule.GrowsByEndpoints (wolframRule 90) := by decide
  have c110 := eventuallyPeriodic_observedColumn_leftmost_census 110 (by decide) h110 hg110 [1, 1]
    hs hx110
  have c90 := eventuallyPeriodic_observedColumn_leftmost_census 90 (by decide) h90 hg90 [1, 1]
    hs hx90
  have l110 : leftmostPeriodic 110 [1, 1] = true := by decide
  have l90 : leftmostPeriodic 90 [1, 1] = false := by decide
  refine ⟨h110, h90, by decide, by decide, hg110, hg90, hs, hx110, hx90,
    ⟨c110.mpr l110, l110⟩, ⟨fun h => ?_, l90⟩⟩
  have := c90.mp h
  rw [l90] at this
  exact Bool.false_ne_true this

end ECA

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_leftmost_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_leftmost_census

set_option linter.style.longLine false in
/-- info: 'ECA.mem_leftmostCensusTables_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.mem_leftmostCensusTables_iff

set_option linter.style.longLine false in
/-- info: 'ECA.length_leftmostCensusTables' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.length_leftmostCensusTables

set_option linter.style.longLine false in
/-- info: 'ECA.leftmost_census_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.leftmost_census_counts

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_leftmost_census_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_leftmost_census_nonvacuous

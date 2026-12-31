module

public import ECA.Doubling
public import ECA.StretchColumns
public import ECA.MirrorColumns
public import ECA.ParityEmulation
public import ECA.ReproductionBracket
public import ECA.Rule126Rays
import all ECA.StretchColumns
import all ECA.MirrorColumns
import all ECA.Rule126Rays

/-!
# Closed forms on elementary rules and the leftmost columns of the seeds they decide
([RuleSpace] §4, the section on columns, windows and rays)

The leftmost column of a seed of small diameter is, from some step on, a column of rule `90` read
from a state the seed reaches. Four closed forms reduce eighteen further seeds to that column.
Each rests on a table that agrees with rule `90` off a few neighbourhoods; the mechanism, rule `90`
on the cells of one parity and the wall between the two parities of rule `18`, is classical
(Grassberger 1984), and rules `94`, `122` and `126` as rule `90` on doubled states are
`[RuleSpace] §5` Proposition 5.8. The wall pinned by a mirror symmetry, the dilation of a state of
one parity and the doubling toward the centre at a general symmetric row are stated here, with no
novelty claimed.

* **The pinned wall** (`iterate_kinkFold`). A state `y` of even cells that is mirror symmetric
  about the cell `2` has its image `y.kinkFold` that reads `y` up to the cell `1` and its mirror
  image about `3 / 2` beyond. A rule that sends `(a, 0, c)` to `a + c`, `(0, 1, 0)`, `(0, 1, 1)`
  and `(1, 1, 0)` to `0` (rules `18` and `146` alike) carries `y.kinkFold` at step `t` to the
  `t`-th image of `y` under rule `90` read the same way. The seed `1111` of rule `146` reaches
  such a state in two steps, and its column at its leftmost cell is then a column of rule `90`
  that is not mirror symmetric about the cell
  (`not_eventuallyPeriodic_observedColumn_f146_one_one_one_one`).
* **A doubled state moved one cell** (`not_eventuallyPeriodic_observedColumn_doubled_census`).
  After one step the seed `1001` of table `94`, and the seeds `1001`, `1011` and `1101` of table
  `126`, are the doubled state of the seed `111` moved one cell to the left.
* **The dilation** (`iterate_apply_of_oneParity_dilation`). A rule that sends `(a, 0, c)` to
  `a + c + a * c` and `(0, 1, 0)` to `0` carries a state of one parity at step `t` to the cells
  at distance at most `t` from a set cell at the parity of `t`. Rule `122` is one, and the columns
  of four seeds at their leftmost cell are eventually periodic
  (`eventuallyPeriodic_observedColumn_f122_census`).
* **Doubling toward the centre** (`iterate_f126_two_mul_dblCenter`,
  `iterate_f122_two_mul_dblCenter`). The state `r.dblCenter` reads `r` at `⌈y / 2⌉` for `y ≥ 0`
  and at `⌊y / 2⌋` for `y < 0`. For a mirror symmetric `r`, two steps of rule `126` on it are rule
  `90`'s step on `r` doubled the same way, and so are two steps of rule `122` where `r` is clear
  at `0`. Nine seeds reach such a state, and their columns at their leftmost cell are not
  eventually periodic (`not_eventuallyPeriodic_observedColumn_dblCenter_census`).
* **A lone cell beside a finite body** (`iterate_finRule_add_single_left`,
  `iterate_finRule_add_single_right`). A quiescent rule that sends `001` and `101` to `1` and `010`
  to `0` leaves a lone cell two cells left of a body's leftmost set cell going left one cell a
  step, the body's orbit unchanged, and the mirror rule sends `100` and `101` to `1` and `010` to
  `0` on the right. Seven seeds of rule `122` reach such a state at some step, with a body whose
  column at the cell `0` is not eventually periodic, so their columns at their leftmost cell are not
  (`not_eventuallyPeriodic_observedColumn_f122_lone_census`).

## Main results

* `FiniteConfiguration.kinkFold`, `FiniteConfiguration.kinkFold_apply`, `iterate_kinkFold` and
  `iterate_kinkFold_nonvacuous` — **the pinned wall**;
  `not_eventuallyPeriodic_observedColumn_f146_one_one_one_one` — its seed.
* `not_eventuallyPeriodic_observedColumn_doubled_census` — **the four doubled seeds**.
* `iterate_apply_of_oneParity_dilation`, with its `_nonvacuous` witness — **the dilation**;
  `eventuallyPeriodic_observedColumn_f122_census` — **its four seeds**.
* `FiniteConfiguration.dblCenter`, `FiniteConfiguration.dblCenter_apply`,
  `iterate_f126_two_mul_dblCenter`, `iterate_f122_two_mul_dblCenter` and its `_nonvacuous`
  witness — **the doubling toward the centre**;
  `not_eventuallyPeriodic_observedColumn_dblCenter_census` — **its nine seeds**;
  `not_eventuallyPeriodic_observedColumn_f126_merged_census` — **two more seeds at rule `126`**.
* `iterate_finRule_add_single_left` and `iterate_finRule_add_single_right`, each with its
  `_nonvacuous` witness — **the lone cell beside a body**;
  `not_eventuallyPeriodic_observedColumn_f122_lone_census` — **its seven seeds**.
-/

open private eventuallyPeriodic_add_iff observedColumn_iterate_add from ECA.MirrorColumns
open private coe_iterate_listSeed coe_listSeed from ECA.StretchColumns
open private halfIndex f126_two_steps_one f126_two_steps_two from ECA.Rule126Rays

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## Shared steps -/

private theorem cf_ite_pos {p : Prop} [Decidable p] {α : Type*} {u v : α} (h : p) :
    (if p then u else v) = u := by simp [h]

private theorem cf_ite_neg {p : Prop} [Decidable p] {α : Type*} {u v : α} (h : ¬ p) :
    (if p then u else v) = v := by simp [h]

private theorem cf_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private theorem cf_zmod2_add_self (u : ZMod 2) : u + u = 0 := by revert u; decide

private theorem cf_finRule_f90_apply (s : FiniteConfiguration) (i : ℤ) :
    finRule f90 hq90 s i = s (i - 1) + s (i + 1) := by
  rw [finRule_apply]
  rfl

private theorem cf_iterate_f90_succ (s : FiniteConfiguration) (t : ℕ) (i : ℤ) :
    ((finRule f90 hq90)^[t + 1] s) i = ((finRule f90 hq90)^[t] s) (i - 1) +
      ((finRule f90 hq90)^[t] s) (i + 1) := by
  rw [Function.iterate_succ_apply', cf_finRule_f90_apply]

/-- Rule `90` keeps a mirror symmetry about the cell `m`. -/
private theorem cf_f90_symm (s : FiniteConfiguration) (m : ℤ)
    (hs : ∀ j, s (m + j) = s (m - j)) :
    ∀ (t : ℕ) (j : ℤ), ((finRule f90 hq90)^[t] s) (m + j) = ((finRule f90 hq90)^[t] s) (m - j) := by
  intro t
  induction t with
  | zero => intro j; simpa using hs j
  | succ t ih =>
    intro j
    rw [cf_iterate_f90_succ, cf_iterate_f90_succ]
    have e1 := ih (j - 1)
    have e2 := ih (j + 1)
    rw [show m + j - 1 = m + (j - 1) by ring, show m + j + 1 = m + (j + 1) by ring,
      show m - j - 1 = m - (j + 1) by ring, show m - j + 1 = m - (j - 1) by ring, e1, e2, add_comm]

/-- Rule `90` on a state of even cells: the `t`-th image is supported at the parity of `t`. -/
private theorem cf_f90_parity (s : FiniteConfiguration) (hs : ∀ i, s i ≠ 0 → i % 2 = 0) :
    ∀ (t : ℕ) (i : ℤ), ((finRule f90 hq90)^[t] s) i ≠ 0 → (i + t) % 2 = 0 := by
  intro t
  induction t with
  | zero => intro i h; simpa using hs i h
  | succ t ih =>
    intro i h
    rw [cf_iterate_f90_succ] at h
    have : ((finRule f90 hq90)^[t] s) (i - 1) ≠ 0 ∨ ((finRule f90 hq90)^[t] s) (i + 1) ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at h
      exact h (by simp)
    push_cast
    rcases this with h1 | h1
    · have := ih _ h1; omega
    · have := ih _ h1; omega

/-- The orbit of a list seed read from the list that the list simulation gives. -/
private theorem cf_iterate_listSeed_apply (f : LocalRule) (hq : f 0 0 0 = 0) (L : List (ZMod 2))
    (T : ℕ) (M : List (ZMod 2)) (hM : (simStep f)^[T] L = M) (x : ℤ) :
    ((finRule f hq)^[T] (listSeed L)) x = listVal M (x + T) := by
  have := congrFun (coe_iterate_listSeed f hq L T) x
  rw [show ((finRule f hq)^[T] (listSeed L)) x = ⇑((finRule f hq)^[T] (listSeed L)) x from rfl,
    this, hM]
  unfold listConfig
  congr 1
  ring

private theorem cf_listSeed_apply (L : List (ZMod 2)) (i : ℤ) : listSeed L i = listVal L i := by
  have := congrFun (coe_listSeed L) i
  rw [show listSeed L i = ⇑(listSeed L) i from rfl, this]
  simp [listConfig]

/-- An eventually periodic column of a seed is one of its image, shifted in time. -/
private theorem cf_not_ep_of_iterate (f : LocalRule) (hq : f 0 0 0 = 0) (s₀ X : FiniteConfiguration)
    (T : ℕ) (c : ℤ) (h : (finRule f hq)^[T] s₀ = X)
    (hX : ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) X c)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) s₀ c) := by
  intro hEP
  apply hX
  rw [← h, observedColumn_iterate_add]
  exact (eventuallyPeriodic_add_iff _ T).mpr hEP

/-- Eventual periodicity passes to the values along an arithmetic progression of steps. -/
private theorem cf_ep_progression (u : ℕ → ZMod 2) (a : ℕ)
    (h : DrivenColumns.EventuallyPeriodic u) :
    DrivenColumns.EventuallyPeriodic (fun v => u (a + 2 * v)) := by
  obtain ⟨P, N, hP, hper⟩ := h
  refine ⟨P, N, hP, fun v hv => ?_⟩
  change u (a + 2 * (v + P)) = u (a + 2 * v)
  rw [show a + 2 * (v + P) = (a + 2 * v + P) + P by ring, hper _ (by omega),
    hper _ (by omega)]

/-- A step that moves the state by `k` cells moves every later state by `k` cells. -/
private theorem cf_iterate_shift (f : LocalRule) (hq : f 0 0 0 = 0) (S D : FiniteConfiguration)
    (k : ℤ) (h : ∀ x, S x = D (x + k)) (t : ℕ) :
    ∀ x, ((finRule f hq)^[t] S) x = ((finRule f hq)^[t] D) (x + k) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finRule_apply, finRule_apply,
      ih, ih, ih, show x - 1 + k = x + k - 1 by ring, show x + 1 + k = x + k + 1 by ring]

/-! ## The pinned wall: rules `18` and `146` -/

/-- **The state that reads `y` up to the cell `1` and its mirror image about `3 / 2` beyond**: the
cell `i` is `y i` for `i ≤ 1` and `y (3 - i)` for `i ≥ 2`. -/
noncomputable def FiniteConfiguration.kinkFold (y : FiniteConfiguration) : FiniteConfiguration :=
  Finsupp.onFinset (y.support ∪ y.support.image (fun j => 3 - j))
    (fun i => y (if i ≤ 1 then i else 3 - i))
    (fun i hi => by
      have hi' : y (if i ≤ 1 then i else 3 - i) ≠ 0 := hi
      rw [Finset.mem_union, Finset.mem_image]
      by_cases h : i ≤ 1
      · left
        rw [cf_ite_pos h] at hi'
        exact Finsupp.mem_support_iff.mpr hi'
      · right
        rw [cf_ite_neg h] at hi'
        exact ⟨3 - i, Finsupp.mem_support_iff.mpr hi', by ring⟩)

/-- The value of `y.kinkFold` at a cell. -/
theorem FiniteConfiguration.kinkFold_apply (y : FiniteConfiguration) (i : ℤ) :
    y.kinkFold i = y (if i ≤ 1 then i else 3 - i) :=
  Finsupp.onFinset_apply

/-- **Rules `18` and `146` pin a wall by a mirror symmetry** ([RuleSpace] §4): let a rule send
`(a, 0, c)` to `a + c`, and `(0, 1, 0)`, `(0, 1, 1)` and `(1, 1, 0)` to `0` (the table of rule `18`
and the table of rule `146` alike). Then for a state `y` of even cells, mirror symmetric about the
cell `2` and clear there, the `t`-th image of `y.kinkFold` is rule `90`'s `t`-th image of `y` read
at the cell `i` for `i ≤ 1` and at the cell `3 - i` beyond. Rule `90`'s orbit of `y` keeps the
parity of the step and the symmetry, so its cell `2` is clear at every step and its cell `1` at an
odd step is its cell `0` at the step before. The four hypotheses on the table hold at rule `18` and
at rule `146` alike. -/
theorem iterate_kinkFold (f : LocalRule) (hq : f 0 0 0 = 0) (h0 : ∀ a c, f a 0 c = a + c)
    (h1 : f 0 1 0 = 0) (h2 : f 0 1 1 = 0) (h3 : f 1 1 0 = 0) (y : FiniteConfiguration)
    (hpar : ∀ i, y i ≠ 0 → Even i) (hsym : ∀ j, y (2 + j) = y (2 - j)) (hy2 : y 2 = 0)
    (t : ℕ) (i : ℤ) :
    ((finRule f hq)^[t] y.kinkFold) i =
      ((finRule f90 hq90)^[t] y) (if i ≤ 1 then i else 3 - i) := by
  have hpV := cf_f90_parity y (fun i hi => Int.even_iff.mp (hpar i hi))
  have hsV := cf_f90_symm y 2 hsym
  have h2V : ∀ t : ℕ, ((finRule f90 hq90)^[t] y) 2 = 0 := by
    intro t
    cases t with
    | zero => simpa using hy2
    | succ t =>
      rw [cf_iterate_f90_succ, hsV t 1]
      exact cf_zmod2_add_self _
  have key : ∀ a b c : ZMod 2, (b = 0 ∨ (a = 0 ∧ c = 0)) → f a b c = a + c := by
    rintro a b c (hb | ⟨ha, hc⟩)
    · rw [hb, h0]
    · rw [ha, hc]
      rcases cf_zmod2_cases b with rfl | rfl
      · rw [hq]; simp
      · rw [h1]; simp
  induction t generalizing i with
  | zero => simp [kinkFold_apply]
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRule_apply, ih, ih, ih, cf_iterate_f90_succ]
    by_cases hi0 : i ≤ 0
    · rw [cf_ite_pos (show i - 1 ≤ 1 by omega), cf_ite_pos (show i ≤ 1 by omega),
        cf_ite_pos (show i + 1 ≤ 1 by omega)]
      apply key
      by_cases hb : ((finRule f90 hq90)^[t] y) i = 0
      · exact Or.inl hb
      · right
        have hb' := hpV t i hb
        constructor
        · by_contra hne
          have := hpV t _ hne
          omega
        · by_contra hne
          have := hpV t _ hne
          omega
    by_cases hi1 : i = 1
    · subst hi1
      rw [cf_ite_pos (show (1 : ℤ) - 1 ≤ 1 by norm_num), cf_ite_pos (show (1 : ℤ) ≤ 1 by norm_num),
        cf_ite_neg (show ¬ ((1 : ℤ) + 1 ≤ 1) by norm_num),
        show (3 : ℤ) - (1 + 1) = 1 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
        show (1 : ℤ) - 1 = 0 by norm_num, h2V t, add_zero]
      by_cases hp : (t : ℤ) % 2 = 0
      · have hz : ((finRule f90 hq90)^[t] y) 1 = 0 := by
          by_contra hne
          have := hpV t 1 hne
          omega
        rw [hz, h0, add_zero]
      · have hz : ((finRule f90 hq90)^[t] y) 0 = 0 := by
          by_contra hne
          have := hpV t 0 hne
          omega
        rw [hz]
        rcases cf_zmod2_cases (((finRule f90 hq90)^[t] y) 1) with hv | hv
        · rw [hv, hq]
        · rw [hv, h2]
    by_cases hi2 : i = 2
    · subst hi2
      rw [cf_ite_pos (show (2 : ℤ) - 1 ≤ 1 by norm_num),
        cf_ite_neg (show ¬ ((2 : ℤ) ≤ 1) by norm_num),
        cf_ite_neg (show ¬ ((2 : ℤ) + 1 ≤ 1) by norm_num),
        show (3 : ℤ) - 2 - 1 = 0 by norm_num, show (3 : ℤ) - 2 + 1 = 2 by norm_num,
        show (3 : ℤ) - (2 + 1) = 0 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num,
        show (2 : ℤ) - 1 = 1 by norm_num, h2V t, add_zero]
      by_cases hp : (t : ℤ) % 2 = 0
      · have hz : ((finRule f90 hq90)^[t] y) 1 = 0 := by
          by_contra hne
          have := hpV t 1 hne
          omega
        rw [hz, h0, zero_add]
      · have hz : ((finRule f90 hq90)^[t] y) 0 = 0 := by
          by_contra hne
          have := hpV t 0 hne
          omega
        rw [hz]
        rcases cf_zmod2_cases (((finRule f90 hq90)^[t] y) 1) with hv | hv
        · rw [hv, hq]
        · rw [hv, h3]
    · have hi3 : 3 ≤ i := by omega
      rw [cf_ite_neg (show ¬ (i - 1 ≤ 1) by omega), cf_ite_neg (show ¬ (i ≤ 1) by omega),
        cf_ite_neg (show ¬ (i + 1 ≤ 1) by omega),
        show 3 - (i - 1) = 3 - i + 1 by ring, show 3 - (i + 1) = 3 - i - 1 by ring]
      refine (key _ _ _ ?_).trans (add_comm _ _)
      by_cases hb : ((finRule f90 hq90)^[t] y) (3 - i) = 0
      · exact Or.inl hb
      · right
        have hb' := hpV t _ hb
        constructor
        · by_contra hne
          have := hpV t _ hne
          omega
        · by_contra hne
          have := hpV t _ hne
          omega

private theorem cf_f146_hyps : f146 0 0 0 = 0 ∧ (∀ a c, f146 a 0 c = a + c) ∧ f146 0 1 0 = 0 ∧
    f146 0 1 1 = 0 ∧ f146 1 1 0 = 0 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  decide

private theorem cf_f18_hyps : f18 0 0 0 = 0 ∧ (∀ a c, f18 a 0 c = a + c) ∧ f18 0 1 0 = 0 ∧
    f18 0 1 1 = 0 ∧ f18 1 1 0 = 0 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  decide

/-- The cells `-2` and `6`. -/
private noncomputable def cfPlantY : FiniteConfiguration :=
  Finsupp.single (-2) 1 + Finsupp.single 6 1

private theorem cfPlantY_apply (i : ℤ) : cfPlantY i = if i = -2 ∨ i = 6 then 1 else 0 := by
  simp only [cfPlantY, add_apply, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem cfPlantY_par : ∀ i, cfPlantY i ≠ 0 → Even i := by
  intro i hi
  rw [cfPlantY_apply] at hi
  by_cases h : i = -2 ∨ i = 6
  · rcases h with rfl | rfl <;> decide
  · exact absurd (by rw [cf_ite_neg h]) hi

private theorem cfPlantY_sym : ∀ j, cfPlantY (2 + j) = cfPlantY (2 - j) := by
  intro j
  rw [cfPlantY_apply, cfPlantY_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem cfPlantY_two : cfPlantY 2 = 0 := by
  rw [cfPlantY_apply, cf_ite_neg (by omega)]

/-- **The hypotheses of the pinned wall are met together**: rule `146` and the cells `-2` and `6`,
and the closed form holds. -/
theorem iterate_kinkFold_nonvacuous :
    ∃ y : FiniteConfiguration, y = Finsupp.single (-2) 1 + Finsupp.single 6 1 ∧
      f146 0 0 0 = 0 ∧ (∀ a c, f146 a 0 c = a + c) ∧ f146 0 1 0 = 0 ∧ f146 0 1 1 = 0 ∧
      f146 1 1 0 = 0 ∧ (∀ i, y i ≠ 0 → Even i) ∧ (∀ j, y (2 + j) = y (2 - j)) ∧ y 2 = 0 ∧
      ∀ (t : ℕ) (i : ℤ), ((finRule f146 hq146)^[t] y.kinkFold) i =
        ((finRule f90 hq90)^[t] y) (if i ≤ 1 then i else 3 - i) := by
  obtain ⟨hq, h0, h1, h2, h3⟩ := cf_f146_hyps
  exact ⟨cfPlantY, rfl, hq, h0, h1, h2, h3, cfPlantY_par, cfPlantY_sym, cfPlantY_two,
    iterate_kinkFold f146 hq146 h0 h1 h2 h3 cfPlantY cfPlantY_par cfPlantY_sym cfPlantY_two⟩

private theorem cf_f146_1111_two :
    (finRule f146 hq146)^[2] (listSeed [1, 1, 1, 1]) = cfPlantY.kinkFold := by
  ext x
  rw [cf_iterate_listSeed_apply f146 hq146 [1, 1, 1, 1] 2 [1, 0, 0, 0, 0, 0, 0, 1] (by decide),
    kinkFold_apply, cfPlantY_apply]
  by_cases hx : -2 ≤ x ∧ x ≤ 5
  · obtain ⟨h1, h2⟩ := hx
    interval_cases x <;> decide
  · rw [cf_ite_neg (by omega)]
    by_cases h : x + 2 < 0
    · rw [listVal_of_neg _ (by push_cast; omega)]
    · rw [listVal_of_ge _ (by simp only [List.length_cons, List.length_nil]; push_cast; omega)]

/-- **The seed `1111` of rule `146`**: its column at its leftmost cell is not eventually periodic.
After two steps the state is `y.kinkFold` for `y` the cells `-2` and `6`, so from then on the
column is rule `90`'s column of `y` at the cell `0`, and `y 2 ≠ y (-2)` ([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_f146_one_one_one_one :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f146 hq146) (listSeed [1, 1, 1, 1]) 0) := by
  obtain ⟨hq, h0, h1, h2, h3⟩ := cf_f146_hyps
  refine cf_not_ep_of_iterate f146 hq146 _ _ 2 0 cf_f146_1111_two ?_
  have hcol : observedColumn (finRule f146 hq146) cfPlantY.kinkFold 0 =
      observedColumn (finRule f90 hq90) cfPlantY 0 := by
    funext t
    unfold observedColumn
    rw [iterate_kinkFold f146 hq146 h0 h1 h2 h3 cfPlantY cfPlantY_par cfPlantY_sym cfPlantY_two,
      cf_ite_pos (by norm_num)]
  rw [hcol, eventuallyPeriodic_observedColumn_f90_iff]
  intro hs
  have := hs 2
  rw [zero_add, zero_sub, cfPlantY_apply, cfPlantY_apply] at this
  revert this
  decide

/-! ## A doubled state moved one cell: tables `94` and `126` -/

private theorem cf_doubled_step (f : LocalRule) (hq : f 0 0 0 = 0) (L : List (ZMod 2))
    (hM : (simStep f)^[1] L = [1, 1, 1, 1, 1, 1]) (x : ℤ) :
    ((finRule f hq)^[1] (listSeed L)) x = dbl (listSeed [1, 1, 1]) (x + 1) := by
  rw [cf_iterate_listSeed_apply f hq L 1 _ hM, dbl_apply, cf_listSeed_apply]
  by_cases hx : -1 ≤ x ∧ x ≤ 4
  · obtain ⟨h1, h2⟩ := hx
    interval_cases x <;> decide
  · by_cases h : x + 1 < 0
    · rw [listVal_of_neg _ (by push_cast; omega), listVal_of_neg _ (by omega)]
    · rw [listVal_of_ge _ (by simp only [List.length_cons, List.length_nil]; push_cast; omega),
        listVal_of_ge _ (by simp only [List.length_cons, List.length_nil]; omega)]

private theorem cf_listSeed_111_ne_zero : listSeed [1, 1, 1] ≠ 0 := by
  intro h
  have h0 : listSeed [1, 1, 1] 0 = 1 := by
    rw [cf_listSeed_apply]
    decide
  rw [h] at h0
  simp at h0

private theorem cf_not_ep_doubled (f : LocalRule) (hq : f 0 0 0 = 0) (hA : DoubledAgree f)
    (L : List (ZMod 2)) (hM : (simStep f)^[1] L = [1, 1, 1, 1, 1, 1]) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) (listSeed L) 0) := by
  refine cf_not_ep_of_iterate f hq _ _ 1 0 rfl ?_
  have hcol : observedColumn (finRule f hq) ((finRule f hq)^[1] (listSeed L)) 0 =
      observedColumn (finRule f hq) (dbl (listSeed [1, 1, 1])) 1 := by
    funext t
    unfold observedColumn
    rw [cf_iterate_shift f hq _ (dbl (listSeed [1, 1, 1])) 1 (cf_doubled_step f hq L hM) t 0,
      zero_add]
  rw [hcol]
  exact not_eventuallyPeriodic_observedColumn_dbl_of_ne_zero f hq hA _ cf_listSeed_111_ne_zero 1

/-- **Four seeds that are a doubled state moved one cell**: the column at the leftmost cell of
the seed `1001` under table `94`, and of each of the seeds `1001`, `1011` and `1101` under table
`126`, is not eventually periodic. After one step each is the cells `-1` to `4`, the doubled state
of the seed `111` moved one cell to the left, so the column is the doubled orbit's column at the
cell `1` after one step, and a doubled state has no eventually periodic column
([RuleSpace] §4 Proposition 4.15). -/
theorem not_eventuallyPeriodic_observedColumn_doubled_census :
    ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f94 hq94) (listSeed [1, 0, 0, 1]) 0) ∧
      ∀ L ∈ ([[1, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 1]] : List (List (ZMod 2))),
        ¬ DrivenColumns.EventuallyPeriodic
          (observedColumn (finRule f126 hq126) (listSeed L) 0) := by
  refine ⟨cf_not_ep_doubled f94 hq94 doubledAgree_f94 _ (by decide), ?_⟩
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl <;>
    exact cf_not_ep_doubled f126 hq126 doubledAgree_f126 _ (by decide)

/-! ## A dilation on states of one parity -/

private abbrev CfDil (x : FiniteConfiguration) (t : ℕ) (i : ℤ) : Prop :=
  ∃ j ∈ x.support, |i - j| ≤ (t : ℤ) ∧ Even (i - j - (t : ℤ))

/-- **A dilation on states of one parity**: let a rule send `(a, 0, c)` to `a + c + a * c` and
`(0, 1, 0)` to `0`. Then the `t`-th image of a state of one parity is set exactly at the cells
`i` at distance at most `t` from a set cell `j` with `i - j - t` even ([RuleSpace] §4). The image
stays of one parity, so every neighbourhood is `(a, 0, c)` or `(0, b, 0)`. -/
theorem iterate_apply_of_oneParity_dilation (f : LocalRule) (hq : f 0 0 0 = 0)
    (h0 : ∀ a c, f a 0 c = a + c + a * c) (h1 : f 0 1 0 = 0) (x : FiniteConfiguration)
    (hx : x.OneParity) (t : ℕ) (i : ℤ) :
    ((finRule f hq)^[t] x) i =
      if ∃ j ∈ x.support, |i - j| ≤ t ∧ Even (i - j - t) then 1 else 0 := by
  change _ = if CfDil x t i then 1 else 0
  have hpar : ∀ j ∈ x.support, ∀ j' ∈ x.support, Even (j - j') := fun j hj j' hj' =>
    hx j j' (Finsupp.mem_support_iff.mp hj) (Finsupp.mem_support_iff.mp hj')
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    by_cases hxi : x i = 0
    · rw [cf_ite_neg, hxi]
      rintro ⟨j, hj, h1, h2⟩
      have := abs_le.mp h1
      have hj' : j = i := by push_cast at this; omega
      subst hj'
      exact (Finsupp.mem_support_iff.mp hj) hxi
    · rw [cf_ite_pos ⟨i, Finsupp.mem_support_iff.mpr hxi, by simp, by simp⟩]
      rcases cf_zmod2_cases (x i) with h | h
      · exact absurd h hxi
      · exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRule_apply, ih, ih, ih]
    have hStp : CfDil x (t + 1) i ↔ CfDil x t (i - 1) ∨ CfDil x t (i + 1) := by
      constructor
      · rintro ⟨j, hj, h1, h2⟩
        obtain ⟨a1, a2⟩ := abs_le.mp h1
        have h2' := Int.even_iff.mp h2
        push_cast at a1 a2 h2'
        rcases (show 1 ≤ i - j ∨ i - j ≤ -1 ∨ i - j = 0 by omega) with h | h | h
        · exact Or.inl ⟨j, hj, abs_le.mpr ⟨by omega, by omega⟩, Int.even_iff.mpr (by omega)⟩
        · exact Or.inr ⟨j, hj, abs_le.mpr ⟨by omega, by omega⟩, Int.even_iff.mpr (by omega)⟩
        · exact Or.inl ⟨j, hj, abs_le.mpr ⟨by omega, by omega⟩, Int.even_iff.mpr (by omega)⟩
      · rintro (⟨j, hj, h1, h2⟩ | ⟨j, hj, h1, h2⟩)
        · obtain ⟨a1, a2⟩ := abs_le.mp h1
          have h2' := Int.even_iff.mp h2
          exact ⟨j, hj, abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩,
            Int.even_iff.mpr (by push_cast; omega)⟩
        · obtain ⟨a1, a2⟩ := abs_le.mp h1
          have h2' := Int.even_iff.mp h2
          exact ⟨j, hj, abs_le.mpr ⟨by push_cast; omega, by push_cast; omega⟩,
            Int.even_iff.mpr (by push_cast; omega)⟩
    have hSep : CfDil x t i → ¬ CfDil x t (i - 1) ∧ ¬ CfDil x t (i + 1) := by
      rintro ⟨j, hj, -, h2⟩
      constructor
      · rintro ⟨j', hj', -, h2'⟩
        have h3 := hpar j hj j' hj'
        rw [Int.even_iff] at h3 h2 h2'
        omega
      · rintro ⟨j', hj', -, h2'⟩
        have h3 := hpar j hj j' hj'
        rw [Int.even_iff] at h3 h2 h2'
        omega
    by_cases hP : CfDil x t i
    · rw [cf_ite_pos hP, cf_ite_neg (hSep hP).1, cf_ite_neg (hSep hP).2,
        cf_ite_neg (fun h => (hStp.mp h).elim (hSep hP).1 (hSep hP).2), h1]
    · rw [cf_ite_neg hP, h0]
      by_cases hl : CfDil x t (i - 1) <;> by_cases hr : CfDil x t (i + 1)
      · rw [cf_ite_pos hl, cf_ite_pos hr, cf_ite_pos (hStp.mpr (Or.inl hl))]
        decide
      · rw [cf_ite_pos hl, cf_ite_neg hr, cf_ite_pos (hStp.mpr (Or.inl hl))]
        decide
      · rw [cf_ite_neg hl, cf_ite_pos hr, cf_ite_pos (hStp.mpr (Or.inr hr))]
        decide
      · rw [cf_ite_neg hl, cf_ite_neg hr, cf_ite_neg (fun h => (hStp.mp h).elim hl hr)]
        decide

/-- **The hypotheses of the dilation are met together**: rule `122` and the single cell. -/
theorem iterate_apply_of_oneParity_dilation_nonvacuous :
    ∃ x : FiniteConfiguration, x = Finsupp.single 0 1 ∧ f122 0 0 0 = 0 ∧
      (∀ a c, f122 a 0 c = a + c + a * c) ∧ f122 0 1 0 = 0 ∧ x.OneParity ∧
      ∀ (t : ℕ) (i : ℤ), ((finRule f122 hq122)^[t] x) i =
        if ∃ j ∈ x.support, |i - j| ≤ t ∧ Even (i - j - t) then 1 else 0 := by
  have h0 : ∀ a c, f122 a 0 c = a + c + a * c := by decide
  have h1 : f122 0 1 0 = 0 := by decide
  have hx : FiniteConfiguration.OneParity (Finsupp.single (0 : ℤ) (1 : ZMod 2)) := by
    intro i j hi hj
    rw [Finsupp.single_apply] at hi hj
    by_cases hi' : i = (0 : ℤ)
    · by_cases hj' : j = (0 : ℤ)
      · rw [hi', hj']
        exact ⟨0, by norm_num⟩
      · exact absurd (by rw [cf_ite_neg hj']) hj
    · exact absurd (by rw [cf_ite_neg hi']) hi
  exact ⟨_, rfl, hq122, h0, h1, hx, iterate_apply_of_oneParity_dilation f122 hq122 h0 h1 _ hx⟩

private theorem cf_listVal_ne_zero (M : List (ZMod 2)) (j : ℤ) (h : listVal M j ≠ 0) :
    0 ≤ j ∧ j.toNat < M.length ∧ M.getD j.toNat 0 ≠ 0 := by
  have h0 : 0 ≤ j := by
    by_contra hneg
    exact h (listVal_of_neg M (by omega))
  have h1 : M.getD j.toNat 0 ≠ 0 := by
    simpa only [listVal, h0, ite_true] using h
  refine ⟨h0, ?_, h1⟩
  by_contra hlen
  apply h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

private theorem cf_oneParity_listSeed (L : List (ZMod 2))
    (h : ∀ n < L.length, L.getD n 0 ≠ 0 → n % 2 = 0) : (listSeed L).OneParity := by
  intro i j hi hj
  rw [cf_listSeed_apply] at hi hj
  obtain ⟨h1, h2, h3⟩ := cf_listVal_ne_zero L i hi
  obtain ⟨h4, h5, h6⟩ := cf_listVal_ne_zero L j hj
  have := h _ h2 h3
  have := h _ h5 h6
  rw [Int.even_iff]
  omega

/-- The column at a set cell of a state of one parity under rule `122` is set at the even steps. -/
private theorem cf_f122_column (x : FiniteConfiguration) (hx : x.OneParity) (h0 : x 0 ≠ 0) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) x 0) := by
  have hd0 : ∀ a c, f122 a 0 c = a + c + a * c := by decide
  have hd1 : f122 0 1 0 = 0 := by decide
  have hcol : ∀ t : ℕ, observedColumn (finRule f122 hq122) x 0 t =
      if (t : ℤ) % 2 = 0 then 1 else 0 := by
    intro t
    unfold observedColumn
    rw [iterate_apply_of_oneParity_dilation f122 hq122 hd0 hd1 x hx]
    by_cases ht : (t : ℤ) % 2 = 0
    · rw [cf_ite_pos ht, cf_ite_pos]
      exact ⟨0, Finsupp.mem_support_iff.mpr h0, by simp, by
        rw [Int.even_iff]; omega⟩
    · rw [cf_ite_neg ht, cf_ite_neg]
      rintro ⟨j, hj, -, h2⟩
      have h3 := hx j 0 (Finsupp.mem_support_iff.mp hj) h0
      rw [Int.even_iff] at h2 h3
      omega
  refine ⟨2, 0, by norm_num, fun u _ => ?_⟩
  rw [hcol, hcol]
  by_cases hu : (u : ℤ) % 2 = 0
  · rw [cf_ite_pos hu, cf_ite_pos (by push_cast; omega)]
  · rw [cf_ite_neg hu, cf_ite_neg (by push_cast; omega)]

/-- **Four seeds of rule `122` with an eventually periodic leftmost column**: the column at the cell
`0` of each of `1`, `101`, `10001` and `10101` under rule `122` is eventually periodic. By the
dilation, the column at a set cell of a state of one parity is set exactly at the even steps
([RuleSpace] §4). -/
theorem eventuallyPeriodic_observedColumn_f122_census :
    ∀ L ∈ ([[1], [1, 0, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1]] : List (List (ZMod 2))),
      DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (listSeed L) 0) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl <;>
    exact cf_f122_column _ (cf_oneParity_listSeed _ (by decide))
      (by rw [cf_listSeed_apply]; decide)

/-! ## Doubling toward the centre: rules `126` and `122` -/

/-- **The state doubled toward its centre**: the cell `y` reads `r` at `⌈y / 2⌉` for `y ≥ 0` and
at `⌊y / 2⌋` for `y < 0`, so each cell of `r` away from `0` is read by two adjacent cells, the pair
nearer the centre than the doubled state `dbl` would put it, and the cell `0` by one. -/
noncomputable def FiniteConfiguration.dblCenter (r : FiniteConfiguration) : FiniteConfiguration :=
  Finsupp.onFinset
    (r.support.image (fun m : ℤ => 2 * m - 1) ∪ r.support.image (fun m : ℤ => 2 * m) ∪
      r.support.image (fun m : ℤ => 2 * m + 1))
    (fun y => r (if 0 ≤ y then (y + 1) / 2 else y / 2))
    (fun y hy => by
      have hy' : r (if 0 ≤ y then (y + 1) / 2 else y / 2) ≠ 0 := hy
      have hm : (if 0 ≤ y then (y + 1) / 2 else y / 2) ∈ r.support :=
        Finsupp.mem_support_iff.mpr hy'
      simp only [Finset.mem_union, Finset.mem_image]
      generalize hmdef : (if 0 ≤ y then (y + 1) / 2 else y / 2) = m at hm
      have hrel : y = 2 * m - 1 ∨ y = 2 * m ∨ y = 2 * m + 1 := by
        rw [← hmdef]
        split_ifs <;> omega
      rcases hrel with h | h | h
      · exact Or.inl (Or.inl ⟨m, hm, by omega⟩)
      · exact Or.inl (Or.inr ⟨m, hm, by omega⟩)
      · exact Or.inr ⟨m, hm, by omega⟩)

/-- The value of `r.dblCenter` at a cell. -/
theorem FiniteConfiguration.dblCenter_apply (r : FiniteConfiguration) (y : ℤ) :
    r.dblCenter y = r (if 0 ≤ y then (y + 1) / 2 else y / 2) :=
  Finsupp.onFinset_apply

private theorem cf_dblCenter_eq (r : FiniteConfiguration) (y : ℤ) :
    r.dblCenter y = r (halfIndex y) :=
  dblCenter_apply r y

private theorem cf_pat_one (f : LocalRule) (hA : DoubledAgree f) (a b c : ZMod 2) :
    f (f a b b) (f b b c) (f b c c) = a + c := by
  have e : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
  rw [(hA a b).2, (hA b c).1, (hA b c).2, (hA (a + b) (b + c)).2, e]

private theorem cf_pat_two (f : LocalRule) (hA : DoubledAgree f) (a b c : ZMod 2) :
    f (f a a b) (f a b b) (f b b c) = a + c := by
  have e : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
  rw [(hA a b).1, (hA a b).2, (hA b c).1, (hA (a + b) (b + c)).1, e]

/-- **Two steps on a doubled-toward-the-centre state, cell by cell**: for a rule that agrees with
rule `90` where two adjacent cells are equal, the five cells that two steps read at the cell `y` of
a state read through `halfIndex` from a mirror symmetric row `v` give `v (h - 1) + v (h + 1)`,
`h = halfIndex y`, provided the three cells nearest the centre meet the rule's own check `hsm`. -/
private theorem cf_two_steps (f : LocalRule) (hA : DoubledAgree f) (Q : ZMod 2 → Prop)
    (hsm : ∀ v : ℤ → ZMod 2, (∀ k, v (-k) = v k) → Q (v 0) →
      f (f (v (-2)) (v (-1)) (v (-1))) (f (v (-1)) (v (-1)) (v 0)) (f (v (-1)) (v 0) (v 1)) =
        v (-2) + v 0 ∧
      f (f (v (-1)) (v (-1)) (v 0)) (f (v (-1)) (v 0) (v 1)) (f (v 0) (v 1) (v 1)) =
        v (-1) + v 1 ∧
      f (f (v (-1)) (v 0) (v 1)) (f (v 0) (v 1) (v 1)) (f (v 1) (v 1) (v 2)) = v 0 + v 2)
    (v : ℤ → ZMod 2) (hs : ∀ k, v (-k) = v k) (hQ : Q (v 0)) (y : ℤ) :
    f (f (v (halfIndex (y - 2))) (v (halfIndex (y - 1))) (v (halfIndex y)))
        (f (v (halfIndex (y - 1))) (v (halfIndex y)) (v (halfIndex (y + 1))))
        (f (v (halfIndex y)) (v (halfIndex (y + 1))) (v (halfIndex (y + 2))))
      = v (halfIndex y - 1) + v (halfIndex y + 1) := by
  by_cases h2 : 2 ≤ y
  · obtain ⟨m, hm | hm⟩ := Int.even_or_odd' y
    · have e1 : halfIndex (y - 2) = m - 1 := by unfold halfIndex; split_ifs <;> omega
      have e2 : halfIndex (y - 1) = m := by unfold halfIndex; split_ifs <;> omega
      have e3 : halfIndex y = m := by unfold halfIndex; split_ifs <;> omega
      have e4 : halfIndex (y + 1) = m + 1 := by unfold halfIndex; split_ifs <;> omega
      have e5 : halfIndex (y + 2) = m + 1 := by unfold halfIndex; split_ifs <;> omega
      rw [e1, e2, e3, e4, e5]
      exact cf_pat_one f hA _ _ _
    · have e1 : halfIndex (y - 2) = m := by unfold halfIndex; split_ifs <;> omega
      have e2 : halfIndex (y - 1) = m := by unfold halfIndex; split_ifs <;> omega
      have e3 : halfIndex y = m + 1 := by unfold halfIndex; split_ifs <;> omega
      have e4 : halfIndex (y + 1) = m + 1 := by unfold halfIndex; split_ifs <;> omega
      have e5 : halfIndex (y + 2) = m + 2 := by unfold halfIndex; split_ifs <;> omega
      rw [e1, e2, e3, e4, e5, show m + 1 - 1 = m by ring, show m + 1 + 1 = m + 2 by ring]
      exact cf_pat_two f hA _ _ _
  · by_cases h3 : y ≤ -2
    · obtain ⟨m, hm | hm⟩ := Int.even_or_odd' y
      · have e1 : halfIndex (y - 2) = m - 1 := by unfold halfIndex; split_ifs <;> omega
        have e2 : halfIndex (y - 1) = m - 1 := by unfold halfIndex; split_ifs <;> omega
        have e3 : halfIndex y = m := by unfold halfIndex; split_ifs <;> omega
        have e4 : halfIndex (y + 1) = m := by unfold halfIndex; split_ifs <;> omega
        have e5 : halfIndex (y + 2) = m + 1 := by unfold halfIndex; split_ifs <;> omega
        rw [e1, e2, e3, e4, e5]
        exact cf_pat_two f hA _ _ _
      · have e1 : halfIndex (y - 2) = m - 1 := by unfold halfIndex; split_ifs <;> omega
        have e2 : halfIndex (y - 1) = m := by unfold halfIndex; split_ifs <;> omega
        have e3 : halfIndex y = m := by unfold halfIndex; split_ifs <;> omega
        have e4 : halfIndex (y + 1) = m + 1 := by unfold halfIndex; split_ifs <;> omega
        have e5 : halfIndex (y + 2) = m + 1 := by unfold halfIndex; split_ifs <;> omega
        rw [e1, e2, e3, e4, e5]
        exact cf_pat_one f hA _ _ _
    · have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
      obtain ⟨c1, c2, c3⟩ := hsm v hs hQ
      rcases hy with hy | hy | hy
      · have e1 : halfIndex (y - 2) = -2 := by unfold halfIndex; split_ifs <;> omega
        have e2 : halfIndex (y - 1) = -1 := by unfold halfIndex; split_ifs <;> omega
        have e3 : halfIndex y = -1 := by unfold halfIndex; split_ifs <;> omega
        have e4 : halfIndex (y + 1) = 0 := by unfold halfIndex; split_ifs <;> omega
        have e5 : halfIndex (y + 2) = 1 := by unfold halfIndex; split_ifs <;> omega
        rw [e1, e2, e3, e4, e5, show (-1 : ℤ) - 1 = -2 by norm_num,
          show (-1 : ℤ) + 1 = 0 by norm_num]
        exact c1
      · have e1 : halfIndex (y - 2) = -1 := by unfold halfIndex; split_ifs <;> omega
        have e2 : halfIndex (y - 1) = -1 := by unfold halfIndex; split_ifs <;> omega
        have e3 : halfIndex y = 0 := by unfold halfIndex; split_ifs <;> omega
        have e4 : halfIndex (y + 1) = 1 := by unfold halfIndex; split_ifs <;> omega
        have e5 : halfIndex (y + 2) = 1 := by unfold halfIndex; split_ifs <;> omega
        rw [e1, e2, e3, e4, e5, show (0 : ℤ) - 1 = -1 by norm_num,
          show (0 : ℤ) + 1 = 1 by norm_num]
        exact c2
      · have e1 : halfIndex (y - 2) = -1 := by unfold halfIndex; split_ifs <;> omega
        have e2 : halfIndex (y - 1) = 0 := by unfold halfIndex; split_ifs <;> omega
        have e3 : halfIndex y = 1 := by unfold halfIndex; split_ifs <;> omega
        have e4 : halfIndex (y + 1) = 1 := by unfold halfIndex; split_ifs <;> omega
        have e5 : halfIndex (y + 2) = 2 := by unfold halfIndex; split_ifs <;> omega
        rw [e1, e2, e3, e4, e5, show (1 : ℤ) - 1 = 0 by norm_num,
          show (1 : ℤ) + 1 = 2 by norm_num]
        exact c3

private theorem cf_hsm_126 : ∀ v : ℤ → ZMod 2, (∀ k, v (-k) = v k) → True →
    f126 (f126 (v (-2)) (v (-1)) (v (-1))) (f126 (v (-1)) (v (-1)) (v 0))
        (f126 (v (-1)) (v 0) (v 1)) = v (-2) + v 0 ∧
      f126 (f126 (v (-1)) (v (-1)) (v 0)) (f126 (v (-1)) (v 0) (v 1))
        (f126 (v 0) (v 1) (v 1)) = v (-1) + v 1 ∧
      f126 (f126 (v (-1)) (v 0) (v 1)) (f126 (v 0) (v 1) (v 1)) (f126 (v 1) (v 1) (v 2)) =
        v 0 + v 2 := by
  intro v hs _
  have s1 : v (-1) = v 1 := hs 1
  have s2 : v (-2) = v 2 := hs 2
  rw [s1, s2]
  generalize v 0 = b
  generalize v 1 = s
  generalize v 2 = e
  revert b s e
  decide

private theorem cf_hsm_122 : ∀ v : ℤ → ZMod 2, (∀ k, v (-k) = v k) → v 0 = 0 →
    f122 (f122 (v (-2)) (v (-1)) (v (-1))) (f122 (v (-1)) (v (-1)) (v 0))
        (f122 (v (-1)) (v 0) (v 1)) = v (-2) + v 0 ∧
      f122 (f122 (v (-1)) (v (-1)) (v 0)) (f122 (v (-1)) (v 0) (v 1))
        (f122 (v 0) (v 1) (v 1)) = v (-1) + v 1 ∧
      f122 (f122 (v (-1)) (v 0) (v 1)) (f122 (v 0) (v 1) (v 1)) (f122 (v 1) (v 1) (v 2)) =
        v 0 + v 2 := by
  intro v hs hq
  have s1 : v (-1) = v 1 := hs 1
  have s2 : v (-2) = v 2 := hs 2
  rw [s1, s2]
  revert hq
  generalize v 0 = b
  generalize v 1 = s
  generalize v 2 = e
  revert b s e
  decide

/-- Rule `90` keeps a mirror symmetry about `0`. -/
private theorem cf_f90_symm_zero (r : FiniteConfiguration) (hs : ∀ k, r (-k) = r k) (t : ℕ) :
    ∀ k, ((finRule f90 hq90)^[t] r) (-k) = ((finRule f90 hq90)^[t] r) k := by
  intro k
  have := cf_f90_symm r 0 (fun j => by simpa using (hs j).symm) t k
  simpa using this.symm

/-- **Two steps of rule `126` on a state doubled toward the centre are rule `90`'s step doubled
the same way** ([RuleSpace] §4): for `r` mirror symmetric about `0`, the `2 * t`-th image of
`r.dblCenter` under rule `126` is `((finRule f90 hq90)^[t] r).dblCenter`. It is the cell identity
of two steps read through the index `⌈y / 2⌉` or `⌊y / 2⌋`, and rule `90` keeping the symmetry. -/
theorem iterate_f126_two_mul_dblCenter (r : FiniteConfiguration) (hs : ∀ k, r (-k) = r k)
    (t : ℕ) :
    (finRule f126 hq126)^[2 * t] r.dblCenter = ((finRule f90 hq90)^[t] r).dblCenter := by
  induction t with
  | zero => simp
  | succ t ih =>
    ext y
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring,
      Function.iterate_succ_apply' (finRule f126 hq126),
      Function.iterate_succ_apply' (finRule f126 hq126), ih,
      Function.iterate_succ_apply' (finRule f90 hq90), cf_dblCenter_eq,
      cf_finRule_f90_apply]
    simp only [finRule_apply, cf_dblCenter_eq, sub_add_cancel, add_sub_cancel_right,
      show y - 1 - 1 = y - 2 by ring, show y + 1 + 1 = y + 2 by ring]
    exact cf_two_steps f126 doubledAgree_f126 (fun _ => True) cf_hsm_126 _
      (cf_f90_symm_zero r hs t) trivial y

/-- **The same for rule `122` where `r` is clear at `0`** ([RuleSpace] §4): the five-cell
identity of two steps holds at rule `122` only with the cell `0` clear, and rule `90` keeps that on
a symmetric row, the cell `0` of its image being the sum of two equal cells. -/
theorem iterate_f122_two_mul_dblCenter (r : FiniteConfiguration) (hs : ∀ k, r (-k) = r k)
    (h0 : r 0 = 0) (t : ℕ) :
    (finRule f122 hq122)^[2 * t] r.dblCenter = ((finRule f90 hq90)^[t] r).dblCenter := by
  have hz : ∀ t : ℕ, ((finRule f90 hq90)^[t] r) 0 = 0 := by
    intro t
    cases t with
    | zero => simpa using h0
    | succ t =>
      rw [cf_iterate_f90_succ, show (0 : ℤ) - 1 = -1 by norm_num,
        show (0 : ℤ) + 1 = 1 by norm_num, cf_f90_symm_zero r hs t 1]
      exact cf_zmod2_add_self _
  induction t with
  | zero => simp
  | succ t ih =>
    ext y
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring,
      Function.iterate_succ_apply' (finRule f122 hq122),
      Function.iterate_succ_apply' (finRule f122 hq122), ih,
      Function.iterate_succ_apply' (finRule f90 hq90), cf_dblCenter_eq,
      cf_finRule_f90_apply]
    simp only [finRule_apply, cf_dblCenter_eq, sub_add_cancel, add_sub_cancel_right,
      show y - 1 - 1 = y - 2 by ring, show y + 1 + 1 = y + 2 by ring]
    exact cf_two_steps f122 doubledAgree_f122 (fun b => b = 0) cf_hsm_122 _
      (cf_f90_symm_zero r hs t) (hz t) y

/-- **The hypotheses of the doubling toward the centre at rule `122` are met together**: the cells
`-1` and `1`, which are mirror symmetric and clear at `0`. -/
theorem iterate_f122_two_mul_dblCenter_nonvacuous :
    ∃ r : FiniteConfiguration, r = Finsupp.single (-1) 1 + Finsupp.single 1 1 ∧
      (∀ k, r (-k) = r k) ∧ r 0 = 0 ∧
      ∀ t : ℕ, (finRule f122 hq122)^[2 * t] r.dblCenter =
        ((finRule f90 hq90)^[t] r).dblCenter := by
  have hs : ∀ k, (Finsupp.single (-1 : ℤ) (1 : ZMod 2) + Finsupp.single 1 1 :
      FiniteConfiguration) (-k) = (Finsupp.single (-1 : ℤ) (1 : ZMod 2) + Finsupp.single 1 1 :
      FiniteConfiguration) k := by
    intro k
    simp only [add_apply, Finsupp.single_apply]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h0 : (Finsupp.single (-1 : ℤ) (1 : ZMod 2) + Finsupp.single 1 1 :
      FiniteConfiguration) 0 = 0 := by
    simp only [add_apply, Finsupp.single_apply]
    split_ifs <;> first | rfl | (exfalso; omega)
  exact ⟨_, rfl, hs, h0, iterate_f122_two_mul_dblCenter _ hs h0⟩

/-! ## The census of the doubling toward the centre -/

/-- The row that is set at the cells of a finite set. -/
private noncomputable def cfRow (S : Finset ℤ) : FiniteConfiguration :=
  ∑ i ∈ S, Finsupp.single i 1

private theorem cfRow_apply (S : Finset ℤ) (i : ℤ) : cfRow S i = if i ∈ S then 1 else 0 := by
  simp [cfRow, Finsupp.single_apply]

/-- A seed at step `t0` is the state doubled toward the centre of a row, moved to the centre
cell `c`, when the list the simulation gives agrees with the row at every position it covers and
the row's set cells all lie inside it. -/
private theorem cf_state_dblCenter (f : LocalRule) (hq : f 0 0 0 = 0) (L : List (ZMod 2))
    (t0 : ℕ) (M : List (ZMod 2)) (hM : (simStep f)^[t0] L = M) (S : Finset ℤ) (c : ℤ)
    (hin : ∀ n : ℕ, n < M.length →
      M.getD n 0 = if halfIndex ((n : ℤ) - t0 - c) ∈ S then 1 else 0)
    (hout : ∀ y : ℤ, halfIndex y ∈ S → 0 ≤ y + c + t0 ∧ y + c + t0 < M.length) (x : ℤ) :
    ((finRule f hq)^[t0] (listSeed L)) x = (cfRow S).dblCenter (x - c) := by
  rw [cf_iterate_listSeed_apply f hq L t0 M hM, cf_dblCenter_eq, cfRow_apply]
  by_cases hr : 0 ≤ x + t0 ∧ x + t0 < M.length
  · obtain ⟨h1, h2⟩ := hr
    have := hin (x + t0).toNat (by omega)
    rw [show (((x + t0).toNat : ℕ) : ℤ) = x + t0 from Int.toNat_of_nonneg h1,
      show x + t0 - t0 - c = x - c by ring] at this
    rw [← this]
    simp [listVal, h1]
  · rw [cf_ite_neg]
    · by_cases h : x + t0 < 0
      · exact listVal_of_neg _ h
      · exact listVal_of_ge _ (by omega)
    · intro hmem
      have := hout _ hmem
      omega

private theorem cfRow_symm (S : Finset ℤ) (hS : ∀ k, -k ∈ S ↔ k ∈ S) (k : ℤ) :
    cfRow S (-k) = cfRow S k := by
  rw [cfRow_apply, cfRow_apply]
  by_cases h : k ∈ S
  · rw [cf_ite_pos h, cf_ite_pos ((hS k).mpr h)]
  · rw [cf_ite_neg h, cf_ite_neg (fun h' => h ((hS k).mp h'))]

/-- **A seed that reaches a state doubled toward the centre has a column that is not eventually
periodic**: if at step `t0` the seed is the state doubled toward the centre of a row `r`, moved to
the centre cell `c ∈ {1, 2}`, two steps of the rule being rule `90`'s step on `r` doubled the same
way, then at the steps `t0 + 2 v` the column at the cell `0` is rule `90`'s column of `r` at the
cell `-1`, which is not eventually periodic where `r` is not mirror symmetric about it. -/
private theorem cf_not_ep_dblCenter (f : LocalRule) (hq : f 0 0 0 = 0) (L : List (ZMod 2))
    (t0 : ℕ) (S : Finset ℤ) (c : ℤ) (hc : c = 1 ∨ c = 2)
    (hid : ∀ v : ℕ, (finRule f hq)^[2 * v] (cfRow S).dblCenter =
      ((finRule f90 hq90)^[v] (cfRow S)).dblCenter)
    (hasym : ∃ i, cfRow S (-1 + i) ≠ cfRow S (-1 - i))
    (hstate : ∀ x, ((finRule f hq)^[t0] (listSeed L)) x = (cfRow S).dblCenter (x - c)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) (listSeed L) 0) := by
  intro hEP
  have h1 := cf_ep_progression _ t0 hEP
  have hcol : (fun v => observedColumn (finRule f hq) (listSeed L) 0 (t0 + 2 * v)) =
      observedColumn (finRule f90 hq90) (cfRow S) (-1) := by
    funext v
    unfold observedColumn
    rw [add_comm t0 (2 * v), Function.iterate_add_apply,
      cf_iterate_shift f hq ((finRule f hq)^[t0] (listSeed L)) (cfRow S).dblCenter (-c)
        (fun x => by rw [hstate, sub_eq_add_neg]) (2 * v) 0, hid v, cf_dblCenter_eq, zero_add]
    congr 1
    rcases hc with rfl | rfl <;> decide
  rw [hcol, eventuallyPeriodic_observedColumn_f90_iff] at h1
  obtain ⟨i, hi⟩ := hasym
  exact hi (h1 i)

private theorem cf_census_126 (L : List (ZMod 2)) (t0 : ℕ) (M : List (ZMod 2))
    (S : Finset ℤ) (c : ℤ) (hc : c = 1 ∨ c = 2) (i : ℤ)
    (hS : ∀ k, -k ∈ S ↔ k ∈ S := by
      intro k; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    (hM : (simStep f126)^[t0] L = M := by decide)
    (hin : ∀ n : ℕ, n < M.length →
      M.getD n 0 = if halfIndex ((n : ℤ) - t0 - c) ∈ S then 1 else 0 := by decide)
    (hout : ∀ y : ℤ, halfIndex y ∈ S → 0 ≤ y + c + t0 ∧ y + c + t0 < M.length := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      unfold halfIndex at hy; simp only [List.length_cons, List.length_nil]; push_cast
      split_ifs at hy <;> omega)
    (hasym : cfRow S (-1 + i) ≠ cfRow S (-1 - i) := by
      rw [cfRow_apply, cfRow_apply]; decide) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f126 hq126) (listSeed L) 0) :=
  cf_not_ep_dblCenter f126 hq126 L t0 S c hc
    (fun v => iterate_f126_two_mul_dblCenter _ (cfRow_symm S hS) v) ⟨i, hasym⟩
    (cf_state_dblCenter f126 hq126 L t0 M hM S c hin hout)

private theorem cf_census_122 (L : List (ZMod 2)) (t0 : ℕ) (M : List (ZMod 2))
    (S : Finset ℤ) (c : ℤ) (hc : c = 1 ∨ c = 2) (i : ℤ)
    (hS : ∀ k, -k ∈ S ↔ k ∈ S := by
      intro k; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    (h0 : (0 : ℤ) ∉ S := by decide)
    (hM : (simStep f122)^[t0] L = M := by decide)
    (hin : ∀ n : ℕ, n < M.length →
      M.getD n 0 = if halfIndex ((n : ℤ) - t0 - c) ∈ S then 1 else 0 := by decide)
    (hout : ∀ y : ℤ, halfIndex y ∈ S → 0 ≤ y + c + t0 ∧ y + c + t0 < M.length := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      unfold halfIndex at hy; simp only [List.length_cons, List.length_nil]; push_cast
      split_ifs at hy <;> omega)
    (hasym : cfRow S (-1 + i) ≠ cfRow S (-1 - i) := by
      rw [cfRow_apply, cfRow_apply]; decide) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (listSeed L) 0) :=
  cf_not_ep_dblCenter f122 hq122 L t0 S c hc
    (fun v => iterate_f122_two_mul_dblCenter _ (cfRow_symm S hS)
      (by rw [cfRow_apply, cf_ite_neg h0]) v) ⟨i, hasym⟩
    (cf_state_dblCenter f122 hq122 L t0 M hM S c hin hout)

/-- **Nine seeds that reach a state doubled toward the centre**: the column at the leftmost cell
is not eventually periodic under rule `126` from each of `101`, `111`, `10001`, `10101`, `11011`
and `11111`, and under rule `122` from each of `111`, `11011` and `11111`. Each seed of width
`2 c + 1` is at a step `t0` the state doubled toward the centre of a symmetric row, moved by `c`
(clear at `0` at rule `122`), after which the column at its leftmost cell at the steps
`t0 + 2 v` is rule `90`'s column of the row at the cell `-1`, which is not mirror symmetric about
the cell `-1` ([RuleSpace] §4 Proposition 4.8); an eventually periodic column has eventually
periodic values along every arithmetic progression of steps. -/
theorem not_eventuallyPeriodic_observedColumn_dblCenter_census :
    (∀ L ∈ ([[1, 0, 1], [1, 1, 1], [1, 0, 0, 0, 1], [1, 0, 1, 0, 1], [1, 1, 0, 1, 1],
        [1, 1, 1, 1, 1]] : List (List (ZMod 2))),
      ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f126 hq126) (listSeed L) 0)) ∧
    (∀ L ∈ ([[1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 1, 1, 1]] : List (List (ZMod 2))),
      ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f122 hq122) (listSeed L) 0)) := by
  refine ⟨?_, ?_⟩
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cf_census_126 _ 1 [1, 1, 1, 1, 1] {-1, 0, 1} 1 (Or.inl rfl) 2
    · exact cf_census_126 _ 1 [1, 1, 0, 1, 1] {-1, 1} 1 (Or.inl rfl) 2
    · exact cf_census_126 _ 6 [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1]
        {-4, -2, -1, 0, 1, 2, 4} 2 (Or.inr rfl) 2
    · exact cf_census_126 _ 2 [1, 1, 0, 0, 0, 0, 0, 1, 1] {-2, 2} 2 (Or.inr rfl) 3
    · exact cf_census_126 _ 0 [1, 1, 0, 1, 1] {-1, 1} 2 (Or.inr rfl) 2
    · exact cf_census_126 _ 0 [1, 1, 1, 1, 1] {-1, 0, 1} 2 (Or.inr rfl) 2
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · exact cf_census_122 _ 1 [1, 1, 0, 1, 1] {-1, 1} 1 (Or.inl rfl) 2
    · exact cf_census_122 _ 0 [1, 1, 0, 1, 1] {-1, 1} 2 (Or.inr rfl) 2
    · exact cf_census_122 _ 2 [1, 1, 1, 1, 0, 1, 1, 1, 1] {-2, -1, 1, 2} 2 (Or.inr rfl) 2

/-- **Two more seeds at rule `126` that reach a state doubled toward the centre**: the column at
the leftmost cell is not eventually periodic under rule `126` from each of `10011` and `11001`.
Both seeds reach at step `2` the state that the seed `10101` reaches there, the translate by `2`
of the state doubled toward the centre of the row set at the cells `-2` and `2`, so the column at
its leftmost cell at the steps `2 + 2 v` is rule `90`'s column of that row at the cell `-1`
([RuleSpace] §4 Proposition 4.8). -/
theorem not_eventuallyPeriodic_observedColumn_f126_merged_census :
    ∀ L ∈ ([[1, 0, 0, 1, 1], [1, 1, 0, 0, 1]] : List (List (ZMod 2))),
      ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f126 hq126) (listSeed L) 0) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact cf_census_126 _ 2 [1, 1, 0, 0, 0, 0, 0, 1, 1] {-2, 2} 2 (Or.inr rfl) 3
  · exact cf_census_126 _ 2 [1, 1, 0, 0, 0, 0, 0, 1, 1] {-2, 2} 2 (Or.inr rfl) 3

/-! ## A lone cell beside a finite body -/

/-- One step with a lone cell left of a body: the body's leftmost set cell is two cells right of
the lone cell, so the lone cell reads `001` at its left neighbour, `010` at itself, and `101` at
its right neighbour, and the step is the body's step with the lone cell moved one cell left. -/
private theorem cf_lone_left_step (f : LocalRule) (hq : f 0 0 0 = 0) (h010 : f 0 1 0 = 0)
    (h001 : f 0 0 1 = 1) (h101 : f 1 0 1 = 1) (B : FiniteConfiguration) (L : ℤ)
    (hL : B (L + 2) = 1) (hlt : ∀ i < L + 2, B i = 0) :
    finRule f hq (B + Finsupp.single L 1) = finRule f hq B + Finsupp.single (L - 1) 1 := by
  ext i
  simp only [finRule_apply, add_apply, Finsupp.single_apply]
  by_cases h1 : i ≤ L
  · rw [hlt (i - 1) (by omega), hlt i (by omega), hlt (i + 1) (by omega)]
    split_ifs <;> first | (exfalso; omega) | simp [hq, h010, h001]
  · by_cases h2 : i = L + 1
    · subst h2
      rw [hlt (L + 1 - 1) (by omega), hlt (L + 1) (by omega),
        show L + 1 + 1 = L + 2 by ring, hL, show L + 1 - 1 = L by ring]
      split_ifs <;> first | (exfalso; omega) | simp [h101, h001]
    · split_ifs <;> first | (exfalso; omega) | simp

/-- A step moves the leftmost set cell of a body one cell left. -/
private theorem cf_lone_left_body (f : LocalRule) (hq : f 0 0 0 = 0) (h001 : f 0 0 1 = 1)
    (B : FiniteConfiguration) (L : ℤ) (hL : B (L + 2) = 1) (hlt : ∀ i < L + 2, B i = 0) :
    finRule f hq B (L + 1) = 1 ∧ ∀ i < L + 1, finRule f hq B i = 0 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [finRule_apply, show L + 1 - 1 = L by ring, show L + 1 + 1 = L + 2 by ring, hL,
      hlt L (by omega), hlt (L + 1) (by omega), h001]
  · rw [finRule_apply, hlt (i - 1) (by omega), hlt i (by omega), hlt (i + 1) (by omega), hq]

/-- **A lone cell beside a finite body, on the left** ([RuleSpace] §4): let a quiescent rule send
`001` and `101` to `1` and `010` to `0`, and let `B` have its leftmost set cell at `L + 2`. Then
the `t`-th image of `B` with a lone cell at `L` added is the `t`-th image of `B` with a lone cell
at `L - t` added, the lone cell leaving the body behind at one cell a step. -/
theorem iterate_finRule_add_single_left (f : LocalRule) (hq : f 0 0 0 = 0)
    (h010 : f 0 1 0 = 0) (h001 : f 0 0 1 = 1) (h101 : f 1 0 1 = 1)
    (B : FiniteConfiguration) (L : ℤ) (hL : B (L + 2) = 1) (hlt : ∀ i < L + 2, B i = 0)
    (t : ℕ) :
    (finRule f hq)^[t] (B + Finsupp.single L 1) =
      (finRule f hq)^[t] B + Finsupp.single (L - t) 1 := by
  induction t generalizing B L with
  | zero => simp
  | succ t ih =>
    obtain ⟨hB1, hB2⟩ := cf_lone_left_body f hq h001 B L hL hlt
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      cf_lone_left_step f hq h010 h001 h101 B L hL hlt,
      ih (finRule f hq B) (L - 1) (by rw [show L - 1 + 2 = L + 1 by ring]; exact hB1)
        (fun i hi => hB2 i (by omega))]
    congr 2
    push_cast
    ring

/-- **The hypotheses of the lone cell on the left are met together**: rule `122`, the body set at
the cells `2` and `3`, and the lone cell at `0`. -/
theorem iterate_finRule_add_single_left_nonvacuous :
    f122 0 0 0 = 0 ∧ f122 0 1 0 = 0 ∧ f122 0 0 1 = 1 ∧ f122 1 0 1 = 1 ∧
      listSeed [0, 0, 1, 1] (0 + 2) = 1 ∧ (∀ i < 0 + 2, listSeed [0, 0, 1, 1] i = 0) ∧
      ∀ t : ℕ, (finRule f122 hq122)^[t] (listSeed [0, 0, 1, 1] + Finsupp.single 0 1) =
        (finRule f122 hq122)^[t] (listSeed [0, 0, 1, 1]) + Finsupp.single (0 - (t : ℤ)) 1 := by
  have hL : listSeed [0, 0, 1, 1] (0 + 2) = 1 := by
    rw [cf_listSeed_apply]
    decide
  have hlt : ∀ i < 0 + 2, listSeed [0, 0, 1, 1] i = 0 := by
    intro i hi
    rw [cf_listSeed_apply]
    by_cases h : 0 ≤ i
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · exact listVal_of_neg _ (by omega)
  exact ⟨hq122, by decide, by decide, by decide, hL, hlt,
    iterate_finRule_add_single_left f122 hq122 (by decide) (by decide) (by decide) _ 0 hL hlt⟩

/-- One step with a lone cell right of a body: the mirror of the step with a lone cell on the
left, the rule sending `100` and `101` to `1` and `010` to `0`. -/
private theorem cf_lone_right_step (f : LocalRule) (hq : f 0 0 0 = 0) (h010 : f 0 1 0 = 0)
    (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) (B : FiniteConfiguration) (R : ℤ)
    (hR : B (R - 2) = 1) (hgt : ∀ i > R - 2, B i = 0) :
    finRule f hq (B + Finsupp.single R 1) = finRule f hq B + Finsupp.single (R + 1) 1 := by
  ext i
  simp only [finRule_apply, add_apply, Finsupp.single_apply]
  by_cases h1 : R ≤ i
  · rw [hgt (i - 1) (by omega), hgt i (by omega), hgt (i + 1) (by omega)]
    split_ifs <;> first | (exfalso; omega) | simp [hq, h010, h100]
  · by_cases h2 : i = R - 1
    · subst h2
      rw [hgt (R - 1) (by omega), hgt (R - 1 + 1) (by omega),
        show R - 1 - 1 = R - 2 by ring, hR, show R - 1 + 1 = R by ring]
      split_ifs <;> first | (exfalso; omega) | simp [h101, h100]
    · split_ifs <;> first | (exfalso; omega) | simp

/-- A step moves the rightmost set cell of a body one cell right. -/
private theorem cf_lone_right_body (f : LocalRule) (hq : f 0 0 0 = 0) (h100 : f 1 0 0 = 1)
    (B : FiniteConfiguration) (R : ℤ) (hR : B (R - 2) = 1) (hgt : ∀ i > R - 2, B i = 0) :
    finRule f hq B (R - 1) = 1 ∧ ∀ i > R - 1, finRule f hq B i = 0 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [finRule_apply, show R - 1 - 1 = R - 2 by ring, show R - 1 + 1 = R by ring, hR,
      hgt (R - 1) (by omega), hgt R (by omega), h100]
  · rw [finRule_apply, hgt (i - 1) (by omega), hgt i (by omega), hgt (i + 1) (by omega), hq]

/-- **A lone cell beside a finite body, on the right** ([RuleSpace] §4): let a quiescent rule
send `100` and `101` to `1` and `010` to `0`, and let `B` have its rightmost set cell at `R - 2`.
Then the `t`-th image of `B` with a lone cell at `R` added is the `t`-th image of `B` with a lone
cell at `R + t` added. -/
theorem iterate_finRule_add_single_right (f : LocalRule) (hq : f 0 0 0 = 0)
    (h010 : f 0 1 0 = 0) (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1)
    (B : FiniteConfiguration) (R : ℤ) (hR : B (R - 2) = 1) (hgt : ∀ i > R - 2, B i = 0)
    (t : ℕ) :
    (finRule f hq)^[t] (B + Finsupp.single R 1) =
      (finRule f hq)^[t] B + Finsupp.single (R + t) 1 := by
  induction t generalizing B R with
  | zero => simp
  | succ t ih =>
    obtain ⟨hB1, hB2⟩ := cf_lone_right_body f hq h100 B R hR hgt
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      cf_lone_right_step f hq h010 h100 h101 B R hR hgt,
      ih (finRule f hq B) (R + 1) (by rw [show R + 1 - 2 = R - 1 by ring]; exact hB1)
        (fun i hi => hB2 i (by omega))]
    congr 2
    push_cast
    ring

/-- **The hypotheses of the lone cell on the right are met together**: rule `122`, the body set
at the cells `0` and `1`, and the lone cell at `3`. -/
theorem iterate_finRule_add_single_right_nonvacuous :
    f122 0 0 0 = 0 ∧ f122 0 1 0 = 0 ∧ f122 1 0 0 = 1 ∧ f122 1 0 1 = 1 ∧
      listSeed [1, 1] (3 - 2) = 1 ∧ (∀ i > 3 - 2, listSeed [1, 1] i = 0) ∧
      ∀ t : ℕ, (finRule f122 hq122)^[t] (listSeed [1, 1] + Finsupp.single 3 1) =
        (finRule f122 hq122)^[t] (listSeed [1, 1]) + Finsupp.single (3 + (t : ℤ)) 1 := by
  have hR : listSeed [1, 1] (3 - 2) = 1 := by
    rw [cf_listSeed_apply]
    decide
  have hgt : ∀ i > 3 - 2, listSeed [1, 1] i = 0 := by
    intro i hi
    rw [cf_listSeed_apply]
    exact listVal_of_ge _ (by simp only [List.length_cons, List.length_nil]; omega)
  exact ⟨hq122, by decide, by decide, by decide, hR, hgt,
    iterate_finRule_add_single_right f122 hq122 (by decide) (by decide) (by decide) _ 3 hR hgt⟩

/-- A seed at step `t1` is the row set at a finite set of cells when the list the simulation gives
agrees with the row at every position it covers and the set's cells all lie inside it. -/
private theorem cf_state_row (f : LocalRule) (hq : f 0 0 0 = 0) (L : List (ZMod 2))
    (t1 : ℕ) (M : List (ZMod 2)) (hM : (simStep f)^[t1] L = M) (Z : Finset ℤ)
    (hin : ∀ n : ℕ, n < M.length → M.getD n 0 = if ((n : ℤ) - t1) ∈ Z then 1 else 0)
    (hout : ∀ y ∈ Z, 0 ≤ y + t1 ∧ y + t1 < M.length) (x : ℤ) :
    ((finRule f hq)^[t1] (listSeed L)) x = cfRow Z x := by
  rw [cf_iterate_listSeed_apply f hq L t1 M hM, cfRow_apply]
  by_cases hr : 0 ≤ x + t1 ∧ x + t1 < M.length
  · obtain ⟨h1, h2⟩ := hr
    have := hin (x + t1).toNat (by omega)
    rw [show (((x + t1).toNat : ℕ) : ℤ) = x + t1 from Int.toNat_of_nonneg h1,
      show x + t1 - t1 = x by ring] at this
    rw [← this]
    simp [listVal, h1]
  · rw [cf_ite_neg]
    · by_cases h : x + t1 < 0
      · exact listVal_of_neg _ h
      · exact listVal_of_ge _ (by omega)
    · intro hmem
      have := hout _ hmem
      omega

/-- The column of the seed at its leftmost cell is the column of a body that its state at a step
`t1` carries, when the two orbits agree at the cell `0`. -/
private theorem cf_not_ep_of_body (f : LocalRule) (hq : f 0 0 0 = 0) (L : List (ZMod 2))
    (t1 : ℕ) (X B : FiniteConfiguration)
    (hX : ∀ x, ((finRule f hq)^[t1] (listSeed L)) x = X x)
    (hcol : ∀ u, ((finRule f hq)^[u] X) 0 = ((finRule f hq)^[u] B) 0)
    (hB : ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) B 0)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) (listSeed L) 0) := by
  refine cf_not_ep_of_iterate f hq _ X t1 0 (Finsupp.ext hX) ?_
  have : observedColumn (finRule f hq) X 0 = observedColumn (finRule f hq) B 0 :=
    funext hcol
  rw [this]
  exact hB

/-- **A state doubled toward the centre has a column that is not eventually periodic**: for a
state `s₀` that is the state doubled toward the centre of a row `S`, moved by `c`, two steps of the
rule being rule `90`'s step on `S` doubled the same way, the column at the cell `0` is rule `90`'s
column of `S` at the cell `e` that the index of the cell `-c` gives, which is not eventually
periodic where `S` is not mirror symmetric about `e`. -/
private theorem cf_not_ep_dblCenter_gen (f : LocalRule) (hq : f 0 0 0 = 0)
    (s₀ : FiniteConfiguration) (S : Finset ℤ) (c e : ℤ) (he : halfIndex (-c) = e)
    (hid : ∀ v : ℕ, (finRule f hq)^[2 * v] (cfRow S).dblCenter =
      ((finRule f90 hq90)^[v] (cfRow S)).dblCenter)
    (hasym : ∃ i, cfRow S (e + i) ≠ cfRow S (e - i))
    (hstate : ∀ x, s₀ x = (cfRow S).dblCenter (x - c)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) s₀ 0) := by
  intro hEP
  have h1 := cf_ep_progression _ 0 hEP
  have hcol : (fun v => observedColumn (finRule f hq) s₀ 0 (0 + 2 * v)) =
      observedColumn (finRule f90 hq90) (cfRow S) e := by
    funext v
    unfold observedColumn
    rw [zero_add,
      cf_iterate_shift f hq s₀ (cfRow S).dblCenter (-c)
        (fun x => by rw [hstate, sub_eq_add_neg]) (2 * v) 0, hid v, cf_dblCenter_eq, zero_add]
    congr 1
  rw [hcol, eventuallyPeriodic_observedColumn_f90_iff] at h1
  obtain ⟨i, hi⟩ := hasym
  exact hi (h1 i)

/-- The column at the cell `0` of a body that is a translate of a doubled state of a nonzero row
is not eventually periodic at rule `122`. -/
private theorem cf_body_dbl (Sb Sy : Finset ℤ) (k : ℤ)
    (hk : ∀ x, cfRow Sb x = cfRow Sy ((x + k) / 2)) (hy : Sy.Nonempty) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (cfRow Sb) 0) := by
  have hy0 : cfRow Sy ≠ 0 := by
    obtain ⟨j, hj⟩ := hy
    intro h
    have := cfRow_apply Sy j
    rw [h, cf_ite_pos hj] at this
    simp at this
  have hcol : observedColumn (finRule f122 hq122) (cfRow Sb) 0 =
      observedColumn (finRule f122 hq122) (dbl (cfRow Sy)) k := by
    funext t
    unfold observedColumn
    rw [cf_iterate_shift f122 hq122 _ (dbl (cfRow Sy)) k (fun x => by rw [hk x, dbl_apply]) t 0,
      zero_add]
  rw [hcol]
  exact not_eventuallyPeriodic_observedColumn_dbl_of_ne_zero f122 hq122 doubledAgree_f122 _ hy0 k

/-- The column at the cell `0` of a body that is a translate of the state doubled toward the
centre of a symmetric row, clear at `0`, is not eventually periodic at rule `122`, where the row
is not mirror symmetric about the cell `e`. -/
private theorem cf_body_dblCenter (Sb S : Finset ℤ) (c e : ℤ)
    (hB : ∀ x, cfRow Sb x = cfRow S (halfIndex (x - c)))
    (hS : ∀ k, -k ∈ S ↔ k ∈ S) (h0 : (0 : ℤ) ∉ S) (he : halfIndex (-c) = e)
    (hasym : ∃ i, cfRow S (e + i) ≠ cfRow S (e - i)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (cfRow Sb) 0) :=
  cf_not_ep_dblCenter_gen f122 hq122 (cfRow Sb) S c e he
    (fun v => iterate_f122_two_mul_dblCenter _ (cfRow_symm S hS)
      (by rw [cfRow_apply, cf_ite_neg h0]) v) hasym
    (fun x => by rw [cf_dblCenter_eq, hB])

/-- A lone cell left of the cell `0` leaves the column at the cell `0` that of the body. -/
private theorem cf_col_left (f : LocalRule) (hq : f 0 0 0 = 0) (h010 : f 0 1 0 = 0)
    (h001 : f 0 0 1 = 1) (h101 : f 1 0 1 = 1) (B : FiniteConfiguration) (L : ℤ)
    (hL : B (L + 2) = 1) (hlt : ∀ i < L + 2, B i = 0) (hneg : L < 0) (u : ℕ) :
    ((finRule f hq)^[u] (B + Finsupp.single L 1)) 0 = ((finRule f hq)^[u] B) 0 := by
  rw [iterate_finRule_add_single_left f hq h010 h001 h101 B L hL hlt u, add_apply,
    Finsupp.single_apply, cf_ite_neg (by omega), add_zero]

/-- A lone cell right of the cell `0` leaves the column at the cell `0` that of the body. -/
private theorem cf_col_right (f : LocalRule) (hq : f 0 0 0 = 0) (h010 : f 0 1 0 = 0)
    (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) (B : FiniteConfiguration) (R : ℤ)
    (hR : B (R - 2) = 1) (hgt : ∀ i > R - 2, B i = 0) (hpos : 0 < R) (u : ℕ) :
    ((finRule f hq)^[u] (B + Finsupp.single R 1)) 0 = ((finRule f hq)^[u] B) 0 := by
  rw [iterate_finRule_add_single_right f hq h010 h100 h101 B R hR hgt u, add_apply,
    Finsupp.single_apply, cf_ite_neg (by omega), add_zero]

/-- Lone cells on both sides of the cell `0` leave the column at the cell `0` that of the body. -/
private theorem cf_col_both (f : LocalRule) (hq : f 0 0 0 = 0) (h010 : f 0 1 0 = 0)
    (h001 : f 0 0 1 = 1) (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) (B : FiniteConfiguration)
    (L R : ℤ) (hL : B (L + 2) = 1) (hlt : ∀ i < L + 2, B i = 0) (hR : B (R - 2) = 1)
    (hgt : ∀ i > R - 2, B i = 0) (hneg : L < 0) (hpos : 0 < R) (hLR : L + 2 < R) (u : ℕ) :
    ((finRule f hq)^[u] (B + Finsupp.single R 1 + Finsupp.single L 1)) 0 =
      ((finRule f hq)^[u] B) 0 := by
  have hcl : ∀ i < L + 2, (B + Finsupp.single R 1 : FiniteConfiguration) i = 0 := by
    intro i hi
    rw [add_apply, hlt i hi, Finsupp.single_apply, cf_ite_neg (by omega), add_zero]
  have hcL : (B + Finsupp.single R 1 : FiniteConfiguration) (L + 2) = 1 := by
    rw [add_apply, hL, Finsupp.single_apply, cf_ite_neg (by omega), add_zero]
  rw [cf_col_left f hq h010 h001 h101 _ L hcL hcl hneg u,
    iterate_finRule_add_single_right f hq h010 h100 h101 B R hR hgt u, add_apply,
    Finsupp.single_apply, cf_ite_neg (by omega), add_zero]

private theorem cf_row_insert (S : Finset ℤ) (a : ℤ) (h : a ∉ S) :
    cfRow (insert a S) = cfRow S + Finsupp.single a 1 := by
  unfold cfRow
  rw [Finset.sum_insert h, add_comm]

private theorem cf_row_left (Sb : Finset ℤ) (a : ℤ) (h2 : a + 2 ∈ Sb)
    (hlt : ∀ i ∈ Sb, a + 2 ≤ i) :
    cfRow Sb (a + 2) = 1 ∧ ∀ i < a + 2, cfRow Sb i = 0 :=
  ⟨by rw [cfRow_apply, cf_ite_pos h2], fun i hi => by
    rw [cfRow_apply, cf_ite_neg (fun h => by have := hlt i h; omega)]⟩

private theorem cf_row_right (Sb : Finset ℤ) (b : ℤ) (h2 : b - 2 ∈ Sb)
    (hgt : ∀ i ∈ Sb, i ≤ b - 2) :
    cfRow Sb (b - 2) = 1 ∧ ∀ i > b - 2, cfRow Sb i = 0 :=
  ⟨by rw [cfRow_apply, cf_ite_pos h2], fun i hi => by
    rw [cfRow_apply, cf_ite_neg (fun h => by have := hgt i h; omega)]⟩

/-- A seed whose state at the step `t1` is a body with a lone cell on its left has the column
of the body. -/
private theorem cf_lone_left_census (L : List (ZMod 2)) (t1 : ℕ) (M : List (ZMod 2))
    (hM : (simStep f122)^[t1] L = M) (Sb : Finset ℤ) (a : ℤ) (ha : a < 0) (h2 : a + 2 ∈ Sb)
    (hlt : ∀ i ∈ Sb, a + 2 ≤ i)
    (hin : ∀ n : ℕ, n < M.length →
      M.getD n 0 = if ((n : ℤ) - t1) ∈ insert a Sb then 1 else 0)
    (hout : ∀ y ∈ insert a Sb, 0 ≤ y + t1 ∧ y + t1 < M.length)
    (hB : ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (cfRow Sb) 0)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (listSeed L) 0) := by
  have hnot : a ∉ Sb := fun h => by have := hlt a h; omega
  obtain ⟨hL, hlt'⟩ := cf_row_left Sb a h2 hlt
  refine cf_not_ep_of_body f122 hq122 L t1 (cfRow (insert a Sb)) (cfRow Sb)
    (cf_state_row f122 hq122 L t1 M hM _ hin hout) (fun u => ?_) hB
  rw [cf_row_insert Sb a hnot]
  exact cf_col_left f122 hq122 (by decide) (by decide) (by decide) _ a hL hlt' ha u

/-- A seed whose state at the step `t1` is a body with a lone cell on its right has the column
of the body. -/
private theorem cf_lone_right_census (L : List (ZMod 2)) (t1 : ℕ) (M : List (ZMod 2))
    (hM : (simStep f122)^[t1] L = M) (Sb : Finset ℤ) (b : ℤ) (hb : 0 < b) (h2 : b - 2 ∈ Sb)
    (hgt : ∀ i ∈ Sb, i ≤ b - 2)
    (hin : ∀ n : ℕ, n < M.length →
      M.getD n 0 = if ((n : ℤ) - t1) ∈ insert b Sb then 1 else 0)
    (hout : ∀ y ∈ insert b Sb, 0 ≤ y + t1 ∧ y + t1 < M.length)
    (hB : ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (cfRow Sb) 0)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (listSeed L) 0) := by
  have hnot : b ∉ Sb := fun h => by have := hgt b h; omega
  obtain ⟨hR, hgt'⟩ := cf_row_right Sb b h2 hgt
  refine cf_not_ep_of_body f122 hq122 L t1 (cfRow (insert b Sb)) (cfRow Sb)
    (cf_state_row f122 hq122 L t1 M hM _ hin hout) (fun u => ?_) hB
  rw [cf_row_insert Sb b hnot]
  exact cf_col_right f122 hq122 (by decide) (by decide) (by decide) _ b hR hgt' hb u

/-- A seed whose state at the step `t1` is a body with a lone cell on each side has the column
of the body. -/
private theorem cf_lone_both_census (L : List (ZMod 2)) (t1 : ℕ) (M : List (ZMod 2))
    (hM : (simStep f122)^[t1] L = M) (Sb : Finset ℤ) (a b : ℤ) (ha : a < 0) (hb : 0 < b)
    (hab : a + 2 < b) (h2 : a + 2 ∈ Sb) (h3 : b - 2 ∈ Sb) (hlt : ∀ i ∈ Sb, a + 2 ≤ i)
    (hgt : ∀ i ∈ Sb, i ≤ b - 2)
    (hin : ∀ n : ℕ, n < M.length →
      M.getD n 0 = if ((n : ℤ) - t1) ∈ insert a (insert b Sb) then 1 else 0)
    (hout : ∀ y ∈ insert a (insert b Sb), 0 ≤ y + t1 ∧ y + t1 < M.length)
    (hB : ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (cfRow Sb) 0)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f122 hq122) (listSeed L) 0) := by
  have hnotb : b ∉ Sb := fun h => by have := hgt b h; omega
  have hnota : a ∉ insert b Sb := by
    intro h
    rw [Finset.mem_insert] at h
    rcases h with h | h
    · omega
    · have := hlt a h; omega
  obtain ⟨hL, hlt'⟩ := cf_row_left Sb a h2 hlt
  obtain ⟨hR, hgt'⟩ := cf_row_right Sb b h3 hgt
  refine cf_not_ep_of_body f122 hq122 L t1 (cfRow (insert a (insert b Sb))) (cfRow Sb)
    (cf_state_row f122 hq122 L t1 M hM _ hin hout) (fun u => ?_) hB
  rw [cf_row_insert _ a hnota, cf_row_insert Sb b hnotb]
  exact cf_col_both f122 hq122 (by decide) (by decide) (by decide) (by decide) _ a b hL hlt' hR
    hgt' ha hb hab u

/-- **Seven seeds of rule `122` that reach a lone cell beside a body that is not periodic**: the
column at the leftmost cell is not eventually periodic under rule `122` from each of `1001`,
`1011`, `1101`, `10011`, `10111`, `11001` and `11101`. Each seed is at a step `t1` a finite body
with lone cells left of it or right of it, a lone cell leaving the body behind at one cell a step,
so the column at the cell `0` from `t1` on is the body's. The body is the doubled state of a
nonzero row moved some cells for the first three seeds, whose column is not eventually periodic at
any cell ([RuleSpace] §4 Propositions 4.8 and 4.15), and the state doubled toward the centre of a
symmetric row moved some cells for the other four, whose column is rule `90`'s column of the row at
a cell about which the row is not symmetric ([RuleSpace] §4 Proposition 4.8). -/
theorem not_eventuallyPeriodic_observedColumn_f122_lone_census :
    ∀ L ∈ ([[1, 0, 0, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 0, 0, 1, 1], [1, 0, 1, 1, 1],
        [1, 1, 0, 0, 1], [1, 1, 1, 0, 1]] : List (List (ZMod 2))),
      ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f122 hq122) (listSeed L) 0) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cf_lone_both_census _ 1 [1, 0, 1, 1, 0, 1] (by decide) {1, 2} (-1) 4 (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
      (cf_body_dbl _ {1} 1 (fun x => by
        rw [cfRow_apply, cfRow_apply]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> first | rfl | (exfalso; omega)) ⟨1, by decide⟩)
  · exact cf_lone_left_census _ 1 [1, 0, 1, 1, 1, 1] (by decide) {1, 2, 3, 4} (-1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (cf_body_dbl _ {0, 1} (-1) (fun x => by
        rw [cfRow_apply, cfRow_apply]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> first | rfl | (exfalso; omega)) ⟨0, by decide⟩)
  · exact cf_lone_right_census _ 0 [1, 1, 0, 1] (by decide) {0, 1} 3 (by norm_num)
      (by decide) (by decide) (by decide) (by decide)
      (cf_body_dbl _ {0} 0 (fun x => by
        rw [cfRow_apply, cfRow_apply]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> first | rfl | (exfalso; omega)) ⟨0, by decide⟩)
  · exact cf_lone_left_census _ 3 [1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1] (by decide)
      {-1, 0, 1, 2, 4, 5, 6, 7} (-3) (by norm_num) (by decide) (by decide) (by decide)
      (by decide)
      (cf_body_dblCenter _ {-2, -1, 1, 2} 3 (-2) (fun x => by
        rw [cfRow_apply, cfRow_apply]
        unfold halfIndex
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> first | rfl | (exfalso; omega))
        (fun k => by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by decide)
        (by decide) ⟨1, by rw [cfRow_apply, cfRow_apply]; decide⟩)
  · exact cf_lone_left_census _ 1 [1, 0, 1, 1, 0, 1, 1] (by decide) {1, 2, 4, 5} (-1)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (cf_body_dblCenter _ {-1, 1} 3 (-2) (fun x => by
        rw [cfRow_apply, cfRow_apply]
        unfold halfIndex
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> first | rfl | (exfalso; omega))
        (fun k => by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by decide)
        (by decide) ⟨1, by rw [cfRow_apply, cfRow_apply]; decide⟩)
  · exact cf_lone_right_census _ 3 [1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1] (by decide)
      {-3, -2, -1, 0, 2, 3, 4, 5} 7 (by norm_num) (by decide) (by decide) (by decide)
      (by decide)
      (cf_body_dblCenter _ {-2, -1, 1, 2} 1 (-1) (fun x => by
        rw [cfRow_apply, cfRow_apply]
        unfold halfIndex
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> first | rfl | (exfalso; omega))
        (fun k => by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by decide)
        (by decide) ⟨1, by rw [cfRow_apply, cfRow_apply]; decide⟩)
  · exact cf_lone_right_census _ 1 [1, 1, 0, 1, 1, 0, 1] (by decide) {-1, 0, 2, 3} 5
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (cf_body_dblCenter _ {-1, 1} 1 (-1) (fun x => by
        rw [cfRow_apply, cfRow_apply]
        unfold halfIndex
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> first | rfl | (exfalso; omega))
        (fun k => by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by decide)
        (by decide) ⟨2, by rw [cfRow_apply, cfRow_apply]; decide⟩)

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.kinkFold_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.kinkFold_apply

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_kinkFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_kinkFold

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_kinkFold_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_kinkFold_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f146_one_one_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f146_one_one_one_one

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_doubled_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_doubled_census

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_apply_of_oneParity_dilation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_apply_of_oneParity_dilation

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_apply_of_oneParity_dilation_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_apply_of_oneParity_dilation_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_f122_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_f122_census

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.dblCenter_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.dblCenter_apply

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f126_two_mul_dblCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f126_two_mul_dblCenter

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f122_two_mul_dblCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f122_two_mul_dblCenter

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f122_two_mul_dblCenter_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f122_two_mul_dblCenter_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_dblCenter_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_dblCenter_census

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f126_merged_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f126_merged_census

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_finRule_add_single_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_finRule_add_single_left

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_finRule_add_single_left_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_finRule_add_single_left_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_finRule_add_single_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_finRule_add_single_right

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_finRule_add_single_right_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_finRule_add_single_right_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f122_lone_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f122_lone_census

module

public import ECA.Doubling
public import ECA.StretchColumns
public import ECA.RationalRayRule90
public import ECA.MirrorColumns
public import ECA.ObservedRays
import all ECA.StretchColumns
import all ECA.MirrorColumns

/-!
# Rule `182` on states whose cells of one parity are all set
([RuleSpace] §4, the section on columns, windows and rays)

Rule `182` is `f (a, b, c) = a + b + c + a * c + a * b * c` over `ZMod 2` (`f182_apply`), so a
cell between two set cells is set and a set cell takes the value `1 + a + c`. Let a finite state
`x` be supported in `[a, b]`, with `b - a` even and every cell `i` of `[a, b]` with `i - a` even
set. Its source `x.oneParitySource a b` is the state set at the cells `a - 1` and `b + 1` and at
the cells of `[a, b]` where `x` is clear, all of one parity. Then the `t`-th image of `x` under
rule `182` is clear outside `[a - t, b + t]` and is `1 +` the `t`-th image of the source under rule
`90` at every cell of that interval (`iterate_f182_eq_of_parity`). The mechanism, rule `90` on the
cells of one parity at a table that agrees with it off adjacent set cells, is classical (Grassberger
1984; Letourneau 2010, who names rule `182` beside rules `146` and `18`); the closed form for rule
`182`, the deletion and the census below are stated here.

A column of such a state is therefore, from the first step at which its cell lies in the cone,
the complement of a column of rule `90`, eventually periodic exactly when the source is mirror
symmetric about the cell (`eventuallyPeriodic_observedColumn_f182_iff`).
When `b - a ≥ 2`, `m = (a + b) / 2`, the cell `m` is set and the source is mirror symmetric about
`m`, deleting the column `m` (`FiniteConfiguration.deleteColumn`) commutes with every step of
rule `182` (`iterate_f182_deleteColumn`), so no column of the deleted state is eventually periodic
(`not_eventuallyPeriodic_observedColumn_f182_deleteColumn`). A block of ones of width `2 ^ m - e`,
`e ∈ {1, 2}`, is after `2 ^ (m - 1)` steps the block `2 ^ (m - 1)` cells wider on each side
(`iterate_f182_block`), the even width through the deletion of the block one cell wider at its
centre. Fourteen seeds of diameter at most five reach one of the two kinds of state, and only the
single cell has a column at its leftmost cell that is eventually periodic
(`eventuallyPeriodic_observedColumn_f182_census`).

## Main results

* `f182`, `hq182`, `f182_apply` — the rule and its polynomial form;
  `FiniteConfiguration.oneParitySource` and `FiniteConfiguration.deleteColumn`, with their
  applications.
* `iterate_f182_eq_of_parity` — **the closed form**, with `iterate_f182_eq_of_parity_nonvacuous`.
* `eventuallyPeriodic_observedColumn_f182_iff` — the column at a cell is eventually periodic
  exactly when the source is mirror symmetric about it, with its `_nonvacuous` witness.
* `finRule_f182_deleteColumn`, `iterate_f182_deleteColumn`,
  `not_eventuallyPeriodic_observedColumn_f182_deleteColumn` — **the deletion**, one step, every
  step, and the columns of the deleted state, each with a `_nonvacuous` witness.
* `iterate_f182_block` — **the law of blocks**, with `iterate_f182_block_nonvacuous`.
* `eventuallyPeriodic_observedColumn_f182_census` — **the fourteen seeds**.
-/

open private eventuallyPeriodic_add_iff observedColumn_iterate_add from ECA.MirrorColumns
open private coe_iterate_listSeed coe_listSeed listVal_of_neg listVal_of_ge from ECA.StretchColumns

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## The rule, the source and the deletion -/

/-- Rule `182`. -/
def f182 : LocalRule := wolframRule 182

/-- Rule `182` is quiescent. -/
theorem hq182 : f182 0 0 0 = 0 := by decide

/-- **Rule `182` as a polynomial**: `f a b c = a + b + c + a * c + a * b * c` over `ZMod 2`. -/
theorem f182_apply (a b c : ZMod 2) : f182 a b c = a + b + c + a * c + a * b * c := by
  revert a b c
  decide

/-- The cells `a - 1` and `b + 1` together with the cells of `[a, b]` where `x` is clear. -/
noncomputable def FiniteConfiguration.oneParitySource (x : FiniteConfiguration) (a b : ℤ) :
    FiniteConfiguration :=
  Finsupp.onFinset (insert (a - 1) (insert (b + 1) (Finset.Icc a b)))
    (fun i => if i = a - 1 ∨ i = b + 1 ∨ (a ≤ i ∧ i ≤ b ∧ x i = 0) then 1 else 0)
    (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      by_contra hc
      apply hi
      have : ¬ (i = a - 1 ∨ i = b + 1 ∨ (a ≤ i ∧ i ≤ b ∧ x i = 0)) := by
        rintro (h | h | ⟨h1, h2, _⟩) <;> exact hc (by omega)
      simp [this])

/-- The value of `x.oneParitySource a b` at a cell. -/
@[simp]
theorem FiniteConfiguration.oneParitySource_apply (x : FiniteConfiguration) (a b i : ℤ) :
    x.oneParitySource a b i =
      if i = a - 1 ∨ i = b + 1 ∨ (a ≤ i ∧ i ≤ b ∧ x i = 0) then 1 else 0 :=
  Finsupp.onFinset_apply

/-- A finite state with the column `m` removed: the cells to the left of `m` stay, and the cells to
the right of `m` move one to the left. -/
noncomputable def FiniteConfiguration.deleteColumn (y : FiniteConfiguration) (m : ℤ) :
    FiniteConfiguration :=
  Finsupp.onFinset (y.support.image (fun j => if j < m then j else j - 1))
    (fun i => if i < m then y i else y (i + 1))
    (fun i hi => by
      rw [Finset.mem_image]
      by_cases him : i < m
      · refine ⟨i, ?_, by simp [him]⟩
        rw [Finsupp.mem_support_iff]
        simpa [him] using hi
      · have h2 : ¬ i + 1 < m := by omega
        refine ⟨i + 1, ?_, by simp [h2]⟩
        rw [Finsupp.mem_support_iff]
        simpa [him] using hi)

/-- The value of `y.deleteColumn m` at a cell. -/
@[simp]
theorem FiniteConfiguration.deleteColumn_apply (y : FiniteConfiguration) (m i : ℤ) :
    y.deleteColumn m i = if i < m then y i else y (i + 1) :=
  Finsupp.onFinset_apply

private theorem ite_eq_of_pos {p : Prop} [Decidable p] {α : Type*} {u v : α} (h : p) :
    (if p then u else v) = u := by simp [h]

private theorem ite_eq_of_neg {p : Prop} [Decidable p] {α : Type*} {u v : α} (h : ¬ p) :
    (if p then u else v) = v := by simp [h]

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private theorem finRule_f90_apply (s : FiniteConfiguration) (i : ℤ) :
    finRule f90 hq90 s i = s (i - 1) + s (i + 1) := by
  rw [finRule_apply]
  rfl

private theorem iterate_f90_succ (s : FiniteConfiguration) (t : ℕ) (i : ℤ) :
    ((finRule f90 hq90)^[t + 1] s) i = ((finRule f90 hq90)^[t] s) (i - 1) +
      ((finRule f90 hq90)^[t] s) (i + 1) := by
  rw [Function.iterate_succ_apply', finRule_f90_apply]

private theorem iterate_f182_succ (s : FiniteConfiguration) (t : ℕ) (i : ℤ) :
    ((finRule f182 hq182)^[t + 1] s) i =
      f182 (((finRule f182 hq182)^[t] s) (i - 1)) (((finRule f182 hq182)^[t] s) i)
        (((finRule f182 hq182)^[t] s) (i + 1)) := by
  rw [Function.iterate_succ_apply', finRule_apply]

/-! ## Rule `90` on a state of one parity -/

private theorem f90_support (s : FiniteConfiguration) (lo hi : ℤ)
    (hs : ∀ i, s i ≠ 0 → lo ≤ i ∧ i ≤ hi) :
    ∀ (t : ℕ) (i : ℤ), ((finRule f90 hq90)^[t] s) i ≠ 0 → lo - t ≤ i ∧ i ≤ hi + t := by
  intro t
  induction t with
  | zero => intro i h; simpa using hs i h
  | succ t ih =>
    intro i h
    rw [iterate_f90_succ] at h
    have : ((finRule f90 hq90)^[t] s) (i - 1) ≠ 0 ∨ ((finRule f90 hq90)^[t] s) (i + 1) ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at h
      exact h (by simp)
    push_cast
    rcases this with h1 | h1
    · have := ih _ h1; omega
    · have := ih _ h1; omega

private theorem f90_parity (s : FiniteConfiguration) (p : ℤ)
    (hs : ∀ i, s i ≠ 0 → (i - p) % 2 = 0) :
    ∀ (t : ℕ) (i : ℤ), ((finRule f90 hq90)^[t] s) i ≠ 0 → (i - p - t) % 2 = 0 := by
  intro t
  induction t with
  | zero => intro i h; simpa using hs i h
  | succ t ih =>
    intro i h
    rw [iterate_f90_succ] at h
    have : ((finRule f90 hq90)^[t] s) (i - 1) ≠ 0 ∨ ((finRule f90 hq90)^[t] s) (i + 1) ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at h
      exact h (by simp)
    push_cast
    rcases this with h1 | h1
    · have := ih _ h1; omega
    · have := ih _ h1; omega

private theorem f90_edge_left (s : FiniteConfiguration) (lo hi : ℤ)
    (hs : ∀ i, s i ≠ 0 → lo ≤ i ∧ i ≤ hi) :
    ∀ t : ℕ, ((finRule f90 hq90)^[t] s) (lo - t) = s lo := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_f90_succ]
    have h1 : ((finRule f90 hq90)^[t] s) (lo - ((t + 1 : ℕ) : ℤ) - 1) = 0 := by
      by_contra h
      have := f90_support s lo hi hs t _ h
      push_cast at this
      omega
    rw [h1, zero_add, show lo - ((t + 1 : ℕ) : ℤ) + 1 = lo - t by push_cast; ring, ih]

private theorem f90_edge_right (s : FiniteConfiguration) (lo hi : ℤ)
    (hs : ∀ i, s i ≠ 0 → lo ≤ i ∧ i ≤ hi) :
    ∀ t : ℕ, ((finRule f90 hq90)^[t] s) (hi + t) = s hi := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_f90_succ]
    have h1 : ((finRule f90 hq90)^[t] s) (hi + ((t + 1 : ℕ) : ℤ) + 1) = 0 := by
      by_contra h
      have := f90_support s lo hi hs t _ h
      push_cast at this
      omega
    rw [h1, add_zero, show hi + ((t + 1 : ℕ) : ℤ) - 1 = hi + t by push_cast; ring, ih]

private theorem f90_symm (s : FiniteConfiguration) (m : ℤ)
    (hs : ∀ j, s (m + j) = s (m - j)) :
    ∀ (t : ℕ) (j : ℤ), ((finRule f90 hq90)^[t] s) (m + j) = ((finRule f90 hq90)^[t] s) (m - j) := by
  intro t
  induction t with
  | zero => intro j; simpa using hs j
  | succ t ih =>
    intro j
    rw [iterate_f90_succ, iterate_f90_succ]
    have e1 := ih (j - 1)
    have e2 := ih (j + 1)
    rw [show m + j - 1 = m + (j - 1) by ring, show m + j + 1 = m + (j + 1) by ring,
      show m - j - 1 = m - (j + 1) by ring, show m - j + 1 = m - (j - 1) by ring, e1, e2, add_comm]

/-! ## The closed form -/

private theorem f182_set_mid (b : ZMod 2) : f182 1 b 1 = 1 := by revert b; decide

private theorem f182_set_cell (u w : ZMod 2) : f182 (1 + u) 1 (1 + w) = 1 + (u + w) := by
  revert u w; decide

private theorem oneParitySource_support (x : FiniteConfiguration) (a b : ℤ) (hab : a ≤ b) :
    ∀ i, x.oneParitySource a b i ≠ 0 → a - 1 ≤ i ∧ i ≤ b + 1 := by
  intro i hi
  rw [oneParitySource_apply] at hi
  by_contra hc
  apply hi
  rw [ite_eq_of_neg]
  rintro (h | h | ⟨h1, h2, _⟩) <;> exact hc (by omega)

private theorem oneParitySource_parity (x : FiniteConfiguration) (a b : ℤ)
    (heven : Even (b - a)) (hset : ∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) :
    ∀ i, x.oneParitySource a b i ≠ 0 → (i - (a + 1)) % 2 = 0 := by
  intro i hi
  have heven' : (b - a) % 2 = 0 := Int.even_iff.mp heven
  rw [oneParitySource_apply] at hi
  by_cases hc : i = a - 1 ∨ i = b + 1 ∨ (a ≤ i ∧ i ≤ b ∧ x i = 0)
  · rcases hc with h | h | ⟨h1, h2, h3⟩
    · omega
    · omega
    · by_contra hne
      have hev : Even (i - a) := Int.even_iff.mpr (by omega)
      have := hset i h1 h2 hev
      rw [this] at h3
      exact absurd h3 (by decide)
  · exact absurd (by rw [ite_eq_of_neg hc]) hi

private theorem oneParitySource_of_full (x : FiniteConfiguration) (a b : ℤ)
    (hfull : ∀ i, a ≤ i → i ≤ b → x i = 1) (i : ℤ) :
    x.oneParitySource a b i = if i = a - 1 ∨ i = b + 1 then 1 else 0 := by
  rw [oneParitySource_apply]
  by_cases h : i = a - 1 ∨ i = b + 1
  · have h' : i = a - 1 ∨ i = b + 1 ∨ (a ≤ i ∧ i ≤ b ∧ x i = 0) := by
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    rw [ite_eq_of_pos h', ite_eq_of_pos h]
  · rw [ite_eq_of_neg h, ite_eq_of_neg]
    rintro (h1 | h1 | ⟨h3, h4, h5⟩)
    · exact h (Or.inl h1)
    · exact h (Or.inr h1)
    · rw [hfull i h3 h4] at h5
      exact absurd h5 (by decide)

/-- **Rule `182` on a state whose cells of one parity are all set, through rule `90`**: if `x` is
supported in `[a, b]`, `b - a` is even and every cell `i` of `[a, b]` with `i - a` even is set,
the `t`-th image of `x` under rule `182` is clear outside `[a - t, b + t]` and equals `1 +` the
`t`-th image of `x.oneParitySource a b` under rule `90` on that interval ([RuleSpace] §4). -/
theorem iterate_f182_eq_of_parity (x : FiniteConfiguration) (a b : ℤ) (hab : a ≤ b)
    (heven : Even (b - a)) (hsupp : ∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b)
    (hset : ∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) (t : ℕ) (i : ℤ) :
    ((finRule f182 hq182)^[t] x) i =
      if a - t ≤ i ∧ i ≤ b + t then 1 + ((finRule f90 hq90)^[t] (x.oneParitySource a b)) i
      else 0 := by
  have heven' : (b - a) % 2 = 0 := Int.even_iff.mp heven
  set σ := x.oneParitySource a b with hσ
  have hσsupp : ∀ i, σ i ≠ 0 → a - 1 ≤ i ∧ i ≤ b + 1 := oneParitySource_support x a b hab
  have hσpar : ∀ i, σ i ≠ 0 → (i - (a + 1)) % 2 = 0 := oneParitySource_parity x a b heven hset
  have hσl : σ (a - 1) = 1 := by rw [hσ, oneParitySource_apply, ite_eq_of_pos (Or.inl rfl)]
  have hσr : σ (b + 1) = 1 := by rw [hσ, oneParitySource_apply, ite_eq_of_pos (Or.inr (Or.inl rfl))]
  have hVpar := f90_parity σ (a + 1) hσpar
  have hVz : ∀ (t : ℕ) (j : ℤ), (j - (a + 1) - t) % 2 ≠ 0 → ((finRule f90 hq90)^[t] σ) j = 0 := by
    intro t j hj
    by_contra h
    exact hj (hVpar t j h)
  have hEL := f90_edge_left σ (a - 1) (b + 1) hσsupp
  have hER := f90_edge_right σ (a - 1) (b + 1) hσsupp
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero, add_zero]
    by_cases hi : a ≤ i ∧ i ≤ b
    · rw [ite_eq_of_pos hi]
      have hσi : σ i = if x i = 0 then 1 else 0 := by
        rw [hσ, oneParitySource_apply]
        by_cases h0 : x i = 0
        · rw [ite_eq_of_pos (Or.inr (Or.inr ⟨hi.1, hi.2, h0⟩)), ite_eq_of_pos h0]
        · rw [ite_eq_of_neg h0, ite_eq_of_neg]
          rintro (h | h | ⟨_, _, h⟩)
          · omega
          · omega
          · exact h0 h
      rw [hσi]
      rcases zmod2_cases (x i) with h0 | h0
      · rw [h0]; decide
      · rw [h0]; decide
    · rw [ite_eq_of_neg hi]
      by_contra h
      exact hi (hsupp i h)
  | succ t ih =>
    rw [iterate_f182_succ]
    by_cases hout : i < a - t - 1 ∨ b + t + 1 < i
    · rw [ite_eq_of_neg (by push_cast; omega), ih (i - 1), ih i, ih (i + 1),
        ite_eq_of_neg (by omega), ite_eq_of_neg (by omega), ite_eq_of_neg (by omega)]
      exact hq182
    by_cases hL : i = a - t - 1
    · subst hL
      have h1 : (finRule f182 hq182)^[t] x (a - t - 1 + 1) = 1 := by
        rw [ih, ite_eq_of_pos (by omega), hVz t _ (by omega), add_zero]
      rw [h1, ih (a - t - 1 - 1), ih (a - t - 1), ite_eq_of_neg (by omega),
        ite_eq_of_neg (by omega), ite_eq_of_pos (by push_cast; omega), iterate_f90_succ,
        hVz t _ (by omega), hVz t _ (by omega)]
      decide
    by_cases hR : i = b + t + 1
    · subst hR
      have h1 : (finRule f182 hq182)^[t] x (b + t + 1 - 1) = 1 := by
        rw [ih, ite_eq_of_pos (by omega), hVz t _ (by omega), add_zero]
      rw [h1, ih (b + t + 1 + 1), ih (b + t + 1), ite_eq_of_neg (by omega),
        ite_eq_of_neg (by omega), ite_eq_of_pos (by push_cast; omega), iterate_f90_succ,
        hVz t _ (by omega), hVz t _ (by omega)]
      decide
    have hcone : a - ((t + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ b + ((t + 1 : ℕ) : ℤ) := by
      push_cast; omega
    rw [ite_eq_of_pos hcone, iterate_f90_succ]
    have hXl : (finRule f182 hq182)^[t] x (i - 1) = 1 + ((finRule f90 hq90)^[t] σ) (i - 1) := by
      rw [ih (i - 1)]
      by_cases hj : a - t ≤ i - 1 ∧ i - 1 ≤ b + t
      · rw [ite_eq_of_pos hj]
      · rw [ite_eq_of_neg hj]
        have h := hEL t
        rw [show (a - 1) - (t : ℤ) = i - 1 by omega, hσl] at h
        rw [h]; decide
    have hXr : (finRule f182 hq182)^[t] x (i + 1) = 1 + ((finRule f90 hq90)^[t] σ) (i + 1) := by
      rw [ih (i + 1)]
      by_cases hj : a - t ≤ i + 1 ∧ i + 1 ≤ b + t
      · rw [ite_eq_of_pos hj]
      · rw [ite_eq_of_neg hj]
        have h := hER t
        rw [show (b + 1) + (t : ℤ) = i + 1 by omega, hσr] at h
        rw [h]; decide
    have hXi : (finRule f182 hq182)^[t] x i = 1 + ((finRule f90 hq90)^[t] σ) i := by
      rw [ih i, ite_eq_of_pos (by omega)]
    rw [hXl, hXr, hXi]
    by_cases hpar : (i - a - t) % 2 = 0
    · rw [hVz t i (by omega), add_zero, f182_set_cell]
    · rw [hVz t (i - 1) (by omega), hVz t (i + 1) (by omega), add_zero, f182_set_mid]
      rw [add_zero]
      decide

/-! ## A witness for the closed form -/

private theorem listSeed_apply (L : List (ZMod 2)) (i : ℤ) : listSeed L i = listVal L i := by
  have := congrFun (coe_listSeed L) i
  rw [show listSeed L i = ⇑(listSeed L) i from rfl, this]
  simp [listConfig]

private theorem listSeed_10111_supp :
    ∀ i, listSeed [1, 0, 1, 1, 1] i ≠ 0 → 0 ≤ i ∧ i ≤ 4 := by
  intro i hi
  rw [listSeed_apply] at hi
  by_contra hc
  apply hi
  by_cases h : i < 0
  · exact listVal_of_neg _ h
  · exact listVal_of_ge _ (by simp only [List.length_cons, List.length_nil]; omega)

private theorem listSeed_10111_set :
    ∀ i, 0 ≤ i → i ≤ 4 → Even (i - 0) → listSeed [1, 0, 1, 1, 1] i = 1 := by
  intro i h0 h4 hev
  rw [listSeed_apply, Int.even_iff] at *
  interval_cases i <;> first | decide | (exfalso; revert hev; decide)

/-- **The hypotheses of the closed form are met together**: the seed `10111` at `a = 0`, `b = 4`
satisfies every hypothesis, and the closed form holds. -/
theorem iterate_f182_eq_of_parity_nonvacuous :
    ∃ (x : FiniteConfiguration) (a b : ℤ), x = listSeed [1, 0, 1, 1, 1] ∧ a = 0 ∧ b = 4 ∧
      a ≤ b ∧ Even (b - a) ∧ (∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b) ∧
      (∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) ∧
      ∀ (t : ℕ) (i : ℤ), ((finRule f182 hq182)^[t] x) i =
        if a - t ≤ i ∧ i ≤ b + t then 1 + ((finRule f90 hq90)^[t] (x.oneParitySource a b)) i
        else 0 :=
  ⟨listSeed [1, 0, 1, 1, 1], 0, 4, rfl, rfl, rfl, by norm_num, ⟨2, by norm_num⟩,
    listSeed_10111_supp, listSeed_10111_set,
    iterate_f182_eq_of_parity _ 0 4 (by norm_num) ⟨2, by norm_num⟩ listSeed_10111_supp
      listSeed_10111_set⟩

/-! ## The column -/

private theorem eventuallyPeriodic_one_add (u : ℕ → ZMod 2) :
    DrivenColumns.EventuallyPeriodic (fun t => 1 + u t) ↔ DrivenColumns.EventuallyPeriodic u := by
  constructor
  · rintro ⟨P, N, hP, h⟩
    exact ⟨P, N, hP, fun t ht => add_left_cancel (h t ht)⟩
  · rintro ⟨P, N, hP, h⟩
    exact ⟨P, N, hP, fun t ht => by simp only [h t ht]⟩

/-- **The column of a state whose cells of one parity are all set**: at a cell `c`, the column of
rule `182` is eventually periodic exactly when the source `x.oneParitySource a b` is mirror
symmetric about `c` ([RuleSpace] §4 Proposition 4.8). From the first step at which `c` lies in the
cone the column is `1 +` the column of rule `90` from the source. -/
theorem eventuallyPeriodic_observedColumn_f182_iff (x : FiniteConfiguration) (a b : ℤ)
    (hab : a ≤ b) (heven : Even (b - a)) (hsupp : ∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b)
    (hset : ∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) (c : ℤ) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f182 hq182) x c) ↔
      ∀ j, x.oneParitySource a b (c + j) = x.oneParitySource a b (c - j) := by
  set k : ℕ := (a - c).toNat + (c - b).toNat with hk
  have hcol : ∀ t : ℕ, observedColumn (finRule f182 hq182) x c (t + k) =
      1 + observedColumn (finRule f90 hq90) (x.oneParitySource a b) c (t + k) := by
    intro t
    unfold observedColumn
    rw [iterate_f182_eq_of_parity x a b hab heven hsupp hset, ite_eq_of_pos]
    push_cast
    omega
  have h1 := (eventuallyPeriodic_add_iff (observedColumn (finRule f182 hq182) x c) k).symm
  have h2 : (fun t => observedColumn (finRule f182 hq182) x c (t + k)) =
      fun t => 1 + observedColumn (finRule f90 hq90) (x.oneParitySource a b) c (t + k) :=
    funext hcol
  rw [h2, eventuallyPeriodic_one_add,
    eventuallyPeriodic_add_iff (observedColumn (finRule f90 hq90) (x.oneParitySource a b) c) k]
    at h1
  rw [h1, eventuallyPeriodic_observedColumn_f90_iff]

/-- **The hypotheses of the column law are met together**: the seed `10111` at `a = 0`, `b = 4`
and the cell `0`. -/
theorem eventuallyPeriodic_observedColumn_f182_iff_nonvacuous :
    ∃ (x : FiniteConfiguration) (a b c : ℤ), x = listSeed [1, 0, 1, 1, 1] ∧ a = 0 ∧ b = 4 ∧
      c = 0 ∧ a ≤ b ∧ Even (b - a) ∧ (∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b) ∧
      (∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) ∧
      (DrivenColumns.EventuallyPeriodic (observedColumn (finRule f182 hq182) x c) ↔
        ∀ j, x.oneParitySource a b (c + j) = x.oneParitySource a b (c - j)) :=
  ⟨listSeed [1, 0, 1, 1, 1], 0, 4, 0, rfl, rfl, rfl, rfl, by norm_num, ⟨2, by norm_num⟩,
    listSeed_10111_supp, listSeed_10111_set,
    eventuallyPeriodic_observedColumn_f182_iff _ 0 4 (by norm_num) ⟨2, by norm_num⟩
      listSeed_10111_supp listSeed_10111_set 0⟩

/-! ## Deleting a column -/

private theorem deleteColumn_of_lt (y : FiniteConfiguration) (m j : ℤ) (h : j < m) :
    y.deleteColumn m j = y j := by
  rw [deleteColumn_apply, ite_eq_of_pos h]

private theorem deleteColumn_of_ge (y : FiniteConfiguration) (m j : ℤ) (h : m ≤ j) :
    y.deleteColumn m j = y (j + 1) := by
  rw [deleteColumn_apply, ite_eq_of_neg (by omega)]

private theorem f182_delete_left (A B C : ZMod 2) (h2 : B = C) (h3 : A = 1 ∨ B = 1) :
    f182 A B C = f182 A B 1 := by
  revert A B C; decide

private theorem f182_delete_right (A B C : ZMod 2) (h2 : A = B) (h4 : B = 1 ∨ C = 1) :
    f182 A B C = f182 1 B C := by
  revert A B C; decide

/-- **Deleting a column commutes with one step of rule `182`** when the cell `m` is set, the two
cells beside it agree, and each of the two pairs of cells just outside has a set cell: only the
cells `m - 1` and `m` of the deleted state read a changed neighbourhood, and rule `182` gives the
same value on the two ([RuleSpace] §4). -/
theorem finRule_f182_deleteColumn (y : FiniteConfiguration) (m : ℤ) (h1 : y m = 1)
    (h2 : y (m - 1) = y (m + 1)) (h3 : y (m - 2) = 1 ∨ y (m - 1) = 1)
    (h4 : y (m + 1) = 1 ∨ y (m + 2) = 1) :
    finRule f182 hq182 (y.deleteColumn m) = (finRule f182 hq182 y).deleteColumn m := by
  ext i
  rw [finRule_apply]
  by_cases hi1 : i < m - 1
  · rw [deleteColumn_of_lt _ _ _ (by omega : i - 1 < m),
      deleteColumn_of_lt _ _ _ (by omega : i < m),
      deleteColumn_of_lt _ _ _ (by omega : i + 1 < m), deleteColumn_of_lt _ _ _ (by omega : i < m),
      finRule_apply]
  by_cases hi2 : i = m - 1
  · have e1 : y (i + 1) = 1 := by rw [show i + 1 = m by omega]; exact h1
    have e2 : y (i + 1 + 1) = y (m + 1) := by rw [show i + 1 + 1 = m + 1 by omega]
    have e3 : y (i - 1) = y (m - 2) := by rw [show i - 1 = m - 2 by omega]
    have e4 : y i = y (m - 1) := by rw [hi2]
    rw [deleteColumn_of_lt _ _ _ (by omega : i - 1 < m),
      deleteColumn_of_lt _ _ _ (by omega : i < m),
      deleteColumn_of_ge _ _ _ (by omega : m ≤ i + 1), deleteColumn_of_lt _ _ _ (by omega : i < m),
      finRule_apply, e1, e2, e3, e4]
    rw [e4, e3] at *
    exact f182_delete_left _ _ _ h2 h3
  by_cases hi3 : i = m
  · have e1 : y (i + 1 - 1) = 1 := by rw [show i + 1 - 1 = m by omega]; exact h1
    have e2 : y (i - 1) = y (m - 1) := by rw [show i - 1 = m - 1 by omega]
    have e3 : y (i + 1) = y (m + 1) := by rw [show i + 1 = m + 1 by omega]
    have e4 : y (i + 1 + 1) = y (m + 2) := by rw [show i + 1 + 1 = m + 2 by omega]
    rw [deleteColumn_of_lt _ _ _ (by omega : i - 1 < m),
      deleteColumn_of_ge _ _ _ (by omega : m ≤ i),
      deleteColumn_of_ge _ _ _ (by omega : m ≤ i + 1), deleteColumn_of_ge _ _ _ (by omega : m ≤ i),
      finRule_apply, e1, e2, e3, e4]
    exact f182_delete_right _ _ _ h2 h4
  · rw [deleteColumn_of_ge _ _ _ (by omega : m ≤ i - 1),
      deleteColumn_of_ge _ _ _ (by omega : m ≤ i),
      deleteColumn_of_ge _ _ _ (by omega : m ≤ i + 1), deleteColumn_of_ge _ _ _ (by omega : m ≤ i),
      finRule_apply, show i - 1 + 1 = i + 1 - 1 by ring]

/-- **Two mirror axes of a nonzero finite state coincide**: a finite state with a set cell,
mirror symmetric about `m` and about `c`, has `c = m`. -/
private theorem eq_of_mirror_symm (s : FiniteConfiguration) (lo hi : ℤ)
    (hsupp : ∀ i, s i ≠ 0 → lo ≤ i ∧ i ≤ hi) (hlo : s lo = 1) (m c : ℤ)
    (hm : ∀ j, s (m + j) = s (m - j)) (hc : ∀ j, s (c + j) = s (c - j)) : c = m := by
  by_contra hne
  have key : ∀ i, s i = s (i - 2 * (c - m)) := by
    intro i
    have e1 := hc (i - c)
    have e2 := hm (2 * c - i - m)
    rw [show c + (i - c) = i by ring, show c - (i - c) = 2 * c - i by ring] at e1
    rw [show m + (2 * c - i - m) = 2 * c - i by ring,
      show m - (2 * c - i - m) = i - 2 * (c - m) by ring] at e2
    exact e1.trans e2
  have hper : ∀ k : ℕ, s (lo + 2 * (c - m) * k) = 1 := by
    intro k
    induction k with
    | zero => simpa using hlo
    | succ k ih =>
      rw [key, ← ih]
      congr 1
      push_cast
      ring
  have hk := hper (hi - lo).toNat.succ
  have hne' : s (lo + 2 * (c - m) * ((hi - lo).toNat.succ : ℕ)) ≠ 0 := by
    rw [hk]; decide
  have hb := hsupp _ hne'
  push_cast at hb
  have hd : c - m ≠ 0 := sub_ne_zero.mpr hne
  have hlo' : s lo ≠ 0 := by rw [hlo]; decide
  have hlohi := hsupp lo hlo'
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · nlinarith [Int.toNat_of_nonneg (show 0 ≤ hi - lo by omega)]
  · nlinarith [Int.toNat_of_nonneg (show 0 ≤ hi - lo by omega)]

/-- At every step the cells of the set parity inside the cone are set. -/
private theorem iterate_f182_set_cell (x : FiniteConfiguration) (a b : ℤ) (hab : a ≤ b)
    (heven : Even (b - a)) (hsupp : ∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b)
    (hset : ∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) (t : ℕ) (j : ℤ) (h1 : a - 1 ≤ j)
    (h2 : j ≤ b + 1) (h3 : (j - a - t) % 2 = 0) : ((finRule f182 hq182)^[t] x) j = 1 := by
  have heven' := Int.even_iff.mp heven
  rw [iterate_f182_eq_of_parity x a b hab heven hsupp hset, ite_eq_of_pos (by omega)]
  have : ((finRule f90 hq90)^[t] (x.oneParitySource a b)) j = 0 := by
    by_contra h
    have := f90_parity _ (a + 1) (oneParitySource_parity x a b heven hset) t j h
    omega
  rw [this]
  decide

private theorem zmod2_add_self (u : ZMod 2) : u + u = 0 := by revert u; decide

/-- **Deleting the centre column commutes with every step**: for a state of the class with
`a + 2 ≤ b`, centre `m = (a + b) / 2` set and source mirror symmetric about `m`, deleting the
column `m` of the `t`-th image of `x` gives the `t`-th image of the state with the column `m`
deleted ([RuleSpace] §4). The four hypotheses of the one-step law hold at every step: rule `90`
keeps the source's symmetry, so its image vanishes at `m` after the first step, and of any two
adjacent cells inside the cone one is of the set parity. -/
theorem iterate_f182_deleteColumn (x : FiniteConfiguration) (a b : ℤ) (hab : a ≤ b)
    (heven : Even (b - a)) (hsupp : ∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b)
    (hset : ∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) (m : ℤ) (hm : a + b = 2 * m)
    (hab2 : a + 2 ≤ b) (hxm : x m = 1)
    (hsym : ∀ j, x.oneParitySource a b (m + j) = x.oneParitySource a b (m - j)) (t : ℕ) :
    (finRule f182 hq182)^[t] (x.deleteColumn m) = ((finRule f182 hq182)^[t] x).deleteColumn m := by
  have hσsymm := f90_symm _ m hsym
  have hVm : ∀ t : ℕ, ((finRule f90 hq90)^[t] (x.oneParitySource a b)) m = 0 := by
    intro t
    cases t with
    | zero =>
      simp only [Function.iterate_zero, id_eq, oneParitySource_apply]
      rw [ite_eq_of_neg]
      rintro (h | h | ⟨_, _, h⟩)
      · omega
      · omega
      · rw [hxm] at h
        exact absurd h (by decide)
    | succ t =>
      rw [iterate_f90_succ, ← hσsymm t 1]
      exact zmod2_add_self _
  have hcl := iterate_f182_eq_of_parity x a b hab heven hsupp hset
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : ((finRule f182 hq182)^[t] x) m = 1 := by
      rw [hcl t m, ite_eq_of_pos (by omega), hVm t, add_zero]
    have h2 : ((finRule f182 hq182)^[t] x) (m - 1) = ((finRule f182 hq182)^[t] x) (m + 1) := by
      rw [hcl t (m - 1), hcl t (m + 1), ite_eq_of_pos (by omega), ite_eq_of_pos (by omega),
        hσsymm t 1]
    have h3 : ((finRule f182 hq182)^[t] x) (m - 2) = 1 ∨
        ((finRule f182 hq182)^[t] x) (m - 1) = 1 := by
      by_cases hp : (m - 2 - a - t) % 2 = 0
      · exact Or.inl (iterate_f182_set_cell x a b hab heven hsupp hset t _ (by omega) (by omega) hp)
      · exact Or.inr (iterate_f182_set_cell x a b hab heven hsupp hset t _ (by omega) (by omega)
          (by omega))
    have h4 : ((finRule f182 hq182)^[t] x) (m + 1) = 1 ∨
        ((finRule f182 hq182)^[t] x) (m + 2) = 1 := by
      by_cases hp : (m + 1 - a - t) % 2 = 0
      · exact Or.inl (iterate_f182_set_cell x a b hab heven hsupp hset t _ (by omega) (by omega) hp)
      · exact Or.inr (iterate_f182_set_cell x a b hab heven hsupp hset t _ (by omega) (by omega)
          (by omega))
    rw [Function.iterate_succ_apply', ih, finRule_f182_deleteColumn _ m h1 h2 h3 h4,
      ← Function.iterate_succ_apply' (finRule f182 hq182)]

/-- **No column of the deleted state is eventually periodic**: under the hypotheses of the
deletion, at every cell `c`, the column of rule `182` from `x.deleteColumn m` is a column of `x`
at a cell other than `m`, and a nonzero finite state is mirror symmetric about at most one cell
([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_f182_deleteColumn (x : FiniteConfiguration)
    (a b : ℤ) (hab : a ≤ b) (heven : Even (b - a)) (hsupp : ∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b)
    (hset : ∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) (m : ℤ) (hm : a + b = 2 * m)
    (hab2 : a + 2 ≤ b) (hxm : x m = 1)
    (hsym : ∀ j, x.oneParitySource a b (m + j) = x.oneParitySource a b (m - j)) (c : ℤ) :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (x.deleteColumn m) c) := by
  have hcol : observedColumn (finRule f182 hq182) (x.deleteColumn m) c =
      observedColumn (finRule f182 hq182) x (if c < m then c else c + 1) := by
    funext t
    unfold observedColumn
    rw [iterate_f182_deleteColumn x a b hab heven hsupp hset m hm hab2 hxm hsym t,
      deleteColumn_apply]
    split_ifs <;> rfl
  rw [hcol, eventuallyPeriodic_observedColumn_f182_iff x a b hab heven hsupp hset]
  intro hs
  have hne : (if c < m then c else c + 1) ≠ m := by
    split_ifs <;> omega
  exact hne (eq_of_mirror_symm _ (a - 1) (b + 1) (oneParitySource_support x a b hab)
    (by rw [oneParitySource_apply, ite_eq_of_pos (Or.inl rfl)]) m _ hsym hs)

/-! ## Blocks of ones -/

private theorem listSeed_replicate_apply (n : ℕ) (i : ℤ) :
    listSeed (List.replicate n 1) i = if 0 ≤ i ∧ i < n then 1 else 0 := by
  rw [listSeed_apply, listVal]
  by_cases h0 : 0 ≤ i
  · rw [ite_eq_of_pos h0]
    by_cases hn : i < n
    · rw [ite_eq_of_pos ⟨h0, hn⟩, List.getD_eq_getElem?_getD,
        List.getElem?_replicate_of_lt (by omega)]
      rfl
    · rw [ite_eq_of_neg (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega)]
      rfl
  · rw [ite_eq_of_neg h0, ite_eq_of_neg (by omega)]

private theorem listSeed_replicate_full (n : ℕ) :
    ∀ i, 0 ≤ i → i ≤ (n : ℤ) - 1 → listSeed (List.replicate n 1) i = 1 := by
  intro i h0 h1
  rw [listSeed_replicate_apply, ite_eq_of_pos ⟨h0, by omega⟩]

private theorem listSeed_replicate_supp (n : ℕ) :
    ∀ i, listSeed (List.replicate n 1) i ≠ 0 → 0 ≤ i ∧ i ≤ (n : ℤ) - 1 := by
  intro i hi
  rw [listSeed_replicate_apply] at hi
  by_contra hc
  apply hi
  rw [ite_eq_of_neg (by omega)]

private theorem deleteColumn_block (n : ℕ) (m : ℤ) (h0 : 0 ≤ m) (h1 : m ≤ n) :
    (listSeed (List.replicate (n + 1) 1)).deleteColumn m = listSeed (List.replicate n 1) := by
  ext i
  rw [deleteColumn_apply, listSeed_replicate_apply, listSeed_replicate_apply,
    listSeed_replicate_apply]
  push_cast
  split_ifs <;> first | rfl | (exfalso; omega)

/-! ## The deletion at the block `111` -/

private theorem listSeed_111_apply (i : ℤ) :
    listSeed [1, 1, 1] i = if 0 ≤ i ∧ i < 3 then 1 else 0 := by
  have := listSeed_replicate_apply 3 i
  simpa using this

private theorem listSeed_11_apply (i : ℤ) :
    listSeed [1, 1] i = if 0 ≤ i ∧ i < 2 then 1 else 0 := by
  have := listSeed_replicate_apply 2 i
  simpa using this

private theorem listSeed_111_supp : ∀ i, listSeed [1, 1, 1] i ≠ 0 → 0 ≤ i ∧ i ≤ 2 := by
  intro i hi
  rw [listSeed_111_apply] at hi
  by_contra hc
  apply hi
  rw [ite_eq_of_neg (by omega)]

private theorem listSeed_111_full : ∀ i, 0 ≤ i → i ≤ 2 → listSeed [1, 1, 1] i = 1 := by
  intro i h0 h2
  rw [listSeed_111_apply, ite_eq_of_pos ⟨h0, by omega⟩]

private theorem listSeed_111_set :
    ∀ i, 0 ≤ i → i ≤ 2 → Even (i - 0) → listSeed [1, 1, 1] i = 1 :=
  fun i h0 h2 _ => listSeed_111_full i h0 h2

private theorem listSeed_111_sym (j : ℤ) :
    (listSeed [1, 1, 1]).oneParitySource 0 2 (1 + j) =
      (listSeed [1, 1, 1]).oneParitySource 0 2 (1 - j) := by
  rw [oneParitySource_of_full _ 0 2 listSeed_111_full, oneParitySource_of_full _ 0 2
    listSeed_111_full]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem listSeed_111_delete : (listSeed [1, 1, 1]).deleteColumn 1 = listSeed [1, 1] := by
  ext i
  rw [deleteColumn_apply, listSeed_111_apply, listSeed_111_apply, listSeed_11_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **The hypotheses of the one-step deletion are met together**: the seed `111` at its centre
`1`, whose deletion is the seed `11`. -/
theorem finRule_f182_deleteColumn_nonvacuous :
    ∃ (y : FiniteConfiguration) (m : ℤ), y = listSeed [1, 1, 1] ∧ m = 1 ∧ y m = 1 ∧
      y (m - 1) = y (m + 1) ∧ (y (m - 2) = 1 ∨ y (m - 1) = 1) ∧ (y (m + 1) = 1 ∨ y (m + 2) = 1) ∧
      y.deleteColumn m = listSeed [1, 1] ∧
      finRule f182 hq182 (y.deleteColumn m) = (finRule f182 hq182 y).deleteColumn m := by
  have h := listSeed_111_apply
  refine ⟨listSeed [1, 1, 1], 1, rfl, rfl, ?_, ?_, ?_, ?_, listSeed_111_delete, ?_⟩
  · rw [h]; norm_num
  · rw [h, h]; norm_num
  · right; rw [h]; norm_num
  · left; rw [h]; norm_num
  · apply finRule_f182_deleteColumn
    · rw [h]; norm_num
    · rw [h, h]; norm_num
    · right; rw [h]; norm_num
    · left; rw [h]; norm_num

/-- **The hypotheses of the deletion along the orbit are met together**: the seed `111` with
`a = 0`, `b = 2` and the centre `m = 1`, whose deletion is the seed `11`. -/
theorem iterate_f182_deleteColumn_nonvacuous :
    ∃ (x : FiniteConfiguration) (a b m : ℤ), x = listSeed [1, 1, 1] ∧ a = 0 ∧ b = 2 ∧ m = 1 ∧
      a ≤ b ∧ Even (b - a) ∧ (∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b) ∧
      (∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) ∧ a + b = 2 * m ∧ a + 2 ≤ b ∧ x m = 1 ∧
      (∀ j, x.oneParitySource a b (m + j) = x.oneParitySource a b (m - j)) ∧
      x.deleteColumn m = listSeed [1, 1] ∧
      ∀ t : ℕ, (finRule f182 hq182)^[t] (x.deleteColumn m) =
        ((finRule f182 hq182)^[t] x).deleteColumn m :=
  ⟨listSeed [1, 1, 1], 0, 2, 1, rfl, rfl, rfl, rfl, by norm_num, ⟨1, by norm_num⟩,
    listSeed_111_supp, listSeed_111_set, by norm_num, by norm_num,
    listSeed_111_full 1 (by norm_num) (by norm_num), listSeed_111_sym, listSeed_111_delete,
    iterate_f182_deleteColumn _ 0 2 (by norm_num) ⟨1, by norm_num⟩ listSeed_111_supp
      listSeed_111_set 1 (by norm_num) (by norm_num)
      (listSeed_111_full 1 (by norm_num) (by norm_num)) listSeed_111_sym⟩

/-- **The hypotheses of the deleted columns' law are met together**: the same seed, and the
conclusion at every cell. -/
theorem not_eventuallyPeriodic_observedColumn_f182_deleteColumn_nonvacuous :
    ∃ (x : FiniteConfiguration) (a b m : ℤ), x = listSeed [1, 1, 1] ∧ a = 0 ∧ b = 2 ∧ m = 1 ∧
      a ≤ b ∧ Even (b - a) ∧ (∀ i, x i ≠ 0 → a ≤ i ∧ i ≤ b) ∧
      (∀ i, a ≤ i → i ≤ b → Even (i - a) → x i = 1) ∧ a + b = 2 * m ∧ a + 2 ≤ b ∧ x m = 1 ∧
      (∀ j, x.oneParitySource a b (m + j) = x.oneParitySource a b (m - j)) ∧
      x.deleteColumn m = listSeed [1, 1] ∧
      ∀ c : ℤ, ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f182 hq182) (x.deleteColumn m) c) :=
  ⟨listSeed [1, 1, 1], 0, 2, 1, rfl, rfl, rfl, rfl, by norm_num, ⟨1, by norm_num⟩,
    listSeed_111_supp, listSeed_111_set, by norm_num, by norm_num,
    listSeed_111_full 1 (by norm_num) (by norm_num), listSeed_111_sym, listSeed_111_delete,
    not_eventuallyPeriodic_observedColumn_f182_deleteColumn _ 0 2 (by norm_num) ⟨1, by norm_num⟩
      listSeed_111_supp listSeed_111_set 1 (by norm_num) (by norm_num)
      (listSeed_111_full 1 (by norm_num) (by norm_num)) listSeed_111_sym⟩

/-! ## The law of blocks -/

private theorem iterate_f182_block_odd (m : ℕ) (hm : 1 ≤ m) (i : ℤ) :
    ((finRule f182 hq182)^[2 ^ (m - 1)] (listSeed (List.replicate (2 ^ m - 1) 1))) i =
      if -(2 ^ (m - 1) : ℤ) ≤ i ∧ i < ((2 ^ m - 1 : ℕ) : ℤ) + 2 ^ (m - 1) then 1 else 0 := by
  have hT : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hTpos : (1 : ℤ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
  have hn : ((2 ^ m - 1 : ℕ) : ℤ) = 2 ^ m - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hfull := listSeed_replicate_full (2 ^ m - 1)
  have hsupp := listSeed_replicate_supp (2 ^ m - 1)
  rw [hn] at hfull hsupp
  rw [iterate_f182_eq_of_parity _ 0 (2 ^ m - 1 - 1) (by omega) ⟨2 ^ (m - 1) - 1, by omega⟩ hsupp
    (fun i h0 h1 _ => hfull i h0 h1)]
  rw [iterate_two_pow_f90, hn]
  push_cast
  by_cases hc : -(2 : ℤ) ^ (m - 1) ≤ i ∧ i < 2 ^ m - 1 + 2 ^ (m - 1)
  · rw [ite_eq_of_pos hc, ite_eq_of_pos (by omega),
      oneParitySource_of_full _ 0 (2 ^ m - 1 - 1) hfull,
      oneParitySource_of_full _ 0 (2 ^ m - 1 - 1) hfull]
    split_ifs <;> first | decide | (exfalso; omega)
  · rw [ite_eq_of_neg hc, ite_eq_of_neg (by omega)]

private theorem iterate_f182_block_even (m : ℕ) (hm : 2 ≤ m) (i : ℤ) :
    ((finRule f182 hq182)^[2 ^ (m - 1)] (listSeed (List.replicate (2 ^ m - 2) 1))) i =
      if -(2 ^ (m - 1) : ℤ) ≤ i ∧ i < ((2 ^ m - 2 : ℕ) : ℤ) + 2 ^ (m - 1) then 1 else 0 := by
  have hT : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h4 : (4 : ℤ) ≤ 2 ^ m := by
    have : (2 : ℤ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    norm_num at this
    exact this
  have h4n : 4 ≤ 2 ^ m := by exact_mod_cast h4
  have hTpos : (2 : ℤ) ≤ 2 ^ (m - 1) := by omega
  have hn1 : ((2 ^ m - 1 : ℕ) : ℤ) = 2 ^ m - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hn2 : ((2 ^ m - 2 : ℕ) : ℤ) = 2 ^ m - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlen : 2 ^ m - 2 + 1 = 2 ^ m - 1 := by omega
  have hfull := listSeed_replicate_full (2 ^ m - 1)
  have hsupp := listSeed_replicate_supp (2 ^ m - 1)
  rw [hn1] at hfull hsupp
  have hdel : listSeed (List.replicate (2 ^ m - 2) 1) =
      (listSeed (List.replicate (2 ^ m - 1) 1)).deleteColumn (2 ^ (m - 1) - 1) := by
    rw [← hlen, deleteColumn_block (2 ^ m - 2) _ (by omega) (by omega)]
  have hmc : (2 : ℤ) ^ (m - 1) - 1 ≤ ((2 ^ m - 1 : ℕ) : ℤ) - 1 := by omega
  have hx := iterate_f182_deleteColumn (listSeed (List.replicate (2 ^ m - 1) 1)) 0
    (2 ^ m - 1 - 1) (by omega) ⟨2 ^ (m - 1) - 1, by omega⟩ hsupp
    (fun i h0 h1 _ => hfull i h0 h1) (2 ^ (m - 1) - 1) (by omega) (by omega)
    (hfull _ (by omega) (by omega))
    (fun j => by
      rw [oneParitySource_of_full _ 0 (2 ^ m - 1 - 1) hfull,
        oneParitySource_of_full _ 0 (2 ^ m - 1 - 1) hfull]
      split_ifs <;> first | rfl | (exfalso; omega))
    (2 ^ (m - 1))
  rw [hdel, hx, deleteColumn_apply, iterate_f182_block_odd m (by omega),
    iterate_f182_block_odd m (by omega), hn1, hn2]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **The law of blocks**: a block of `2 ^ m - e` ones, `e ∈ {1, 2}`, is after `2 ^ (m - 1)` steps
of rule `182` the block of ones on the cells from `-2 ^ (m - 1)` up to `2 ^ (m - 1)` past its end
([RuleSpace] §4). For `e = 1` the source of the block is its two outer neighbours, and rule `90`
sends each to two cells at distance `2 ^ (m - 1)`, the two inner ones meeting and cancelling; for
`e = 2` the block is the deletion of the block one cell wider at its centre. -/
theorem iterate_f182_block (m e : ℕ) (hm : 1 ≤ m) (he1 : 1 ≤ e) (he2 : e ≤ 2)
    (hw : e + 1 ≤ 2 ^ m) (i : ℤ) :
    ((finRule f182 hq182)^[2 ^ (m - 1)] (listSeed (List.replicate (2 ^ m - e) 1))) i =
      if -(2 ^ (m - 1) : ℤ) ≤ i ∧ i < ((2 ^ m - e : ℕ) : ℤ) + 2 ^ (m - 1) then 1 else 0 := by
  interval_cases e
  · exact iterate_f182_block_odd m hm i
  · have hm2 : 2 ≤ m := by
      by_contra h
      have : m = 1 := by omega
      subst this
      norm_num at hw
    exact iterate_f182_block_even m hm2 i

/-- **The hypotheses of the law of blocks are met together**: `m = 3`, `e = 2`, a block of six. -/
theorem iterate_f182_block_nonvacuous :
    ∃ m e : ℕ, m = 3 ∧ e = 2 ∧ 1 ≤ m ∧ 1 ≤ e ∧ e ≤ 2 ∧ e + 1 ≤ 2 ^ m ∧
      ∀ i : ℤ, ((finRule f182 hq182)^[2 ^ (m - 1)] (listSeed (List.replicate (2 ^ m - e) 1))) i =
        if -(2 ^ (m - 1) : ℤ) ≤ i ∧ i < ((2 ^ m - e : ℕ) : ℤ) + 2 ^ (m - 1) then 1 else 0 :=
  ⟨3, 2, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    iterate_f182_block 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ## The census -/

private theorem not_eventuallyPeriodic_of_iterate (s₀ X : FiniteConfiguration) (T : ℕ) (c : ℤ)
    (h : (finRule f182 hq182)^[T] s₀ = X)
    (hX : ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f182 hq182) X c)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f182 hq182) s₀ c) := by
  intro hEP
  apply hX
  rw [← h, observedColumn_iterate_add]
  exact (eventuallyPeriodic_add_iff _ T).mpr hEP

private theorem listVal_ne_zero (M : List (ZMod 2)) (j : ℤ) (h : listVal M j ≠ 0) :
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

private theorem listVal_of_nonneg' (M : List (ZMod 2)) (j : ℤ) (h : 0 ≤ j) :
    listVal M j = M.getD j.toNat 0 := by
  simp [listVal, h]

/-- The source of the `T`-th image of a list seed, read from the list `M` that the list
simulation gives, the state's set cells lying in the positions `p` to `q` of `M`. -/
private def censusSource (M : List (ZMod 2)) (T p q : ℕ) (i : ℤ) : ZMod 2 :=
  if i = (p : ℤ) - T - 1 ∨ i = (q : ℤ) - T + 1 ∨
      ((p : ℤ) - T ≤ i ∧ i ≤ (q : ℤ) - T ∧ listVal M (i + T) = 0) then 1 else 0

private theorem census_iff (L : List (ZMod 2)) (T : ℕ) (M : List (ZMod 2))
    (hM : (simStep f182)^[T] L = M) (p q : ℕ) (hpq : p ≤ q) (hev : (q - p) % 2 = 0)
    (hsupp : ∀ n < M.length, M.getD n 0 ≠ 0 → p ≤ n ∧ n ≤ q)
    (hset : ∀ n < q + 1, p ≤ n → (n - p) % 2 = 0 → M.getD n 0 = 1) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f182 hq182) (listSeed L) 0) ↔
      ∀ j : ℤ, censusSource M T p q (0 + j) = censusSource M T p q (0 - j) := by
  set X := (finRule f182 hq182)^[T] (listSeed L) with hX
  have hXe : ∀ x : ℤ, X x = listVal M (x + T) := by
    intro x
    have := congrFun (coe_iterate_listSeed f182 hq182 L T) x
    rw [show X x = ⇑X x from rfl, hX, this, hM]
    unfold listConfig
    congr 1
    ring
  have hsupp' : ∀ i, X i ≠ 0 → (p : ℤ) - T ≤ i ∧ i ≤ (q : ℤ) - T := by
    intro i hi
    rw [hXe] at hi
    obtain ⟨h0, h1, h2⟩ := listVal_ne_zero M _ hi
    have := hsupp _ h1 h2
    omega
  have hset' : ∀ i, (p : ℤ) - T ≤ i → i ≤ (q : ℤ) - T → Even (i - ((p : ℤ) - T)) → X i = 1 := by
    intro i h1 h2 hev'
    rw [hXe, listVal_of_nonneg' _ _ (by omega)]
    have := Int.even_iff.mp hev'
    exact hset _ (by omega) (by omega) (by omega)
  have key := eventuallyPeriodic_observedColumn_f182_iff X ((p : ℤ) - T) ((q : ℤ) - T)
    (by omega) ⟨((q : ℤ) - p) / 2, by omega⟩ hsupp' hset' 0
  rw [observedColumn_iterate_add, eventuallyPeriodic_add_iff] at key
  rw [key]
  have hS : ∀ i, X.oneParitySource ((p : ℤ) - T) ((q : ℤ) - T) i = censusSource M T p q i := by
    intro i
    rw [oneParitySource_apply, censusSource, hXe]
  simp only [hS]

private theorem iterate_listSeed_apply (L : List (ZMod 2)) (T : ℕ) (M : List (ZMod 2))
    (hM : (simStep f182)^[T] L = M) (x : ℤ) :
    ((finRule f182 hq182)^[T] (listSeed L)) x = listVal M (x + T) := by
  have := congrFun (coe_iterate_listSeed f182 hq182 L T) x
  rw [show ((finRule f182 hq182)^[T] (listSeed L)) x =
    ⇑((finRule f182 hq182)^[T] (listSeed L)) x from rfl, this, hM]
  unfold listConfig
  congr 1
  ring

private theorem listVal_replicate_one (n : ℕ) (i : ℤ) :
    listVal (List.replicate n 1) i = if 0 ≤ i ∧ i < n then 1 else 0 := by
  rw [← listSeed_apply, listSeed_replicate_apply]

/-- The block of `n` ones from the cell `lo`. -/
private noncomputable def blockAt (lo : ℤ) (n : ℕ) : FiniteConfiguration :=
  Finsupp.onFinset (Finset.Ico lo (lo + n)) (fun i => if lo ≤ i ∧ i < lo + n then 1 else 0)
    (fun i hi => by
      rw [Finset.mem_Ico]
      by_contra hc
      apply hi
      rw [ite_eq_of_neg hc])

private theorem blockAt_apply (lo : ℤ) (n : ℕ) (i : ℤ) :
    blockAt lo n i = if lo ≤ i ∧ i < lo + n then 1 else 0 :=
  Finsupp.onFinset_apply

private theorem blockAt_full (lo : ℤ) (n : ℕ) (a b : ℤ) (ha : lo ≤ a) (hb : b < lo + n) :
    ∀ i, a ≤ i → i ≤ b → blockAt lo n i = 1 := by
  intro i h1 h2
  rw [blockAt_apply, ite_eq_of_pos ⟨by omega, by omega⟩]

private theorem blockAt_supp (lo : ℤ) (n : ℕ) :
    ∀ i, blockAt lo n i ≠ 0 → lo ≤ i ∧ i ≤ lo + n - 1 := by
  intro i hi
  rw [blockAt_apply] at hi
  by_contra hc
  apply hi
  rw [ite_eq_of_neg (by omega)]

/-- The seed `1001` reaches, in one step, the block of six ones from `-1`, which is the deletion
of the block of seven at its centre `2`. -/
private theorem census_not_1001 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 0, 0, 1]) 0) := by
  have hX : (finRule f182 hq182)^[1] (listSeed [1, 0, 0, 1]) = (blockAt (-1) 7).deleteColumn 2 := by
    ext i
    rw [iterate_listSeed_apply [1, 0, 0, 1] 1 (List.replicate 6 1) (by decide),
      deleteColumn_apply, blockAt_apply, blockAt_apply, listVal_replicate_one]
    push_cast
    split_ifs <;> first | rfl | (exfalso; omega)
  have hfull := blockAt_full (-1) 7 (-1) 5 (by norm_num) (by norm_num)
  have hsupp : ∀ i, blockAt (-1) 7 i ≠ 0 → -1 ≤ i ∧ i ≤ 5 := fun i hi => by
    have := blockAt_supp (-1) 7 i hi
    push_cast at this
    omega
  refine not_eventuallyPeriodic_of_iterate _ _ 1 0 hX ?_
  exact not_eventuallyPeriodic_observedColumn_f182_deleteColumn _ (-1) 5 (by norm_num)
    ⟨3, by norm_num⟩ hsupp (fun i h1 h2 _ => hfull i h1 h2) 2 (by norm_num) (by norm_num)
    (hfull 2 (by norm_num) (by norm_num))
    (fun j => by
      rw [oneParitySource_of_full _ (-1) 5 hfull, oneParitySource_of_full _ (-1) 5 hfull]
      split_ifs <;> first | rfl | (exfalso; omega)) 0

/-- The seed `11`, the deletion of `111` at its centre. -/
private theorem census_not_11 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 1]) 0) := by
  rw [← listSeed_111_delete]
  exact not_eventuallyPeriodic_observedColumn_f182_deleteColumn _ 0 2 (by norm_num)
    ⟨1, by norm_num⟩ listSeed_111_supp listSeed_111_set 1 (by norm_num) (by norm_num)
    (listSeed_111_full 1 (by norm_num) (by norm_num)) listSeed_111_sym 0

/-- The seed `1111`, the deletion of `11111` at its centre. -/
private theorem census_not_1111 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 1, 1, 1]) 0) := by
  have hfull := listSeed_replicate_full 5
  have hsupp : ∀ i, listSeed (List.replicate 5 1) i ≠ 0 → 0 ≤ i ∧ i ≤ 4 := fun i hi => by
    have := listSeed_replicate_supp 5 i hi
    push_cast at this
    omega
  have hfull' : ∀ i, 0 ≤ i → i ≤ 4 → listSeed (List.replicate 5 1) i = 1 := fun i h1 h2 =>
    hfull i h1 (by push_cast; omega)
  have hdel : listSeed [1, 1, 1, 1] = (listSeed (List.replicate 5 1)).deleteColumn 2 :=
    (deleteColumn_block 4 2 (by norm_num) (by norm_num)).symm
  rw [hdel]
  exact not_eventuallyPeriodic_observedColumn_f182_deleteColumn _ 0 4 (by norm_num)
    ⟨2, by norm_num⟩ hsupp (fun i h1 h2 _ => hfull' i h1 h2) 2 (by norm_num) (by norm_num)
    (hfull' 2 (by norm_num) (by norm_num))
    (fun j => by
      rw [oneParitySource_of_full _ 0 4 hfull', oneParitySource_of_full _ 0 4 hfull']
      split_ifs <;> first | rfl | (exfalso; omega)) 0

/-- The single cell's column at its cell is eventually periodic. -/
private theorem census_ep_one :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1]) 0) := by
  have hfull := listSeed_replicate_full 1
  have hsupp : ∀ i, listSeed (List.replicate 1 1) i ≠ 0 → 0 ≤ i ∧ i ≤ 0 := fun i hi => by
    have := listSeed_replicate_supp 1 i hi
    push_cast at this
    omega
  have hfull' : ∀ i, 0 ≤ i → i ≤ 0 → listSeed (List.replicate 1 1) i = 1 := fun i h1 h2 =>
    hfull i h1 (by push_cast; omega)
  refine (eventuallyPeriodic_observedColumn_f182_iff (listSeed (List.replicate 1 1)) 0 0
    le_rfl ⟨0, by norm_num⟩ hsupp (fun i h1 h2 _ => hfull' i h1 h2) 0).mpr ?_
  intro j
  rw [oneParitySource_of_full _ 0 0 hfull', oneParitySource_of_full _ 0 0 hfull']
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem census_not_101 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 0, 1]) 0) := by
  rw [census_iff [1, 0, 1] 0
    [1, 0, 1]
    (by decide) 0 2 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 3) (by decide)

private theorem census_not_111 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 1, 1]) 0) := by
  rw [census_iff [1, 1, 1] 0
    [1, 1, 1]
    (by decide) 0 2 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 1) (by decide)

private theorem census_not_11111 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 1, 1, 1, 1]) 0) := by
  rw [census_iff [1, 1, 1, 1, 1] 0
    [1, 1, 1, 1, 1]
    (by decide) 0 4 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 1) (by decide)

private theorem census_not_10101 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 0, 1, 0, 1]) 0) := by
  rw [census_iff [1, 0, 1, 0, 1] 0
    [1, 0, 1, 0, 1]
    (by decide) 0 4 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 3) (by decide)

private theorem census_not_10111 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 0, 1, 1, 1]) 0) := by
  rw [census_iff [1, 0, 1, 1, 1] 0
    [1, 0, 1, 1, 1]
    (by decide) 0 4 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 5) (by decide)

private theorem census_not_11101 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 1, 1, 0, 1]) 0) := by
  rw [census_iff [1, 1, 1, 0, 1] 0
    [1, 1, 1, 0, 1]
    (by decide) 0 4 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 1) (by decide)

private theorem census_not_10001 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 0, 0, 0, 1]) 0) := by
  rw [census_iff [1, 0, 0, 0, 1] 1
    [1, 1, 1, 0, 1, 1, 1]
    (by decide) 0 6 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 6) (by decide)

private theorem census_not_11011 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 1, 0, 1, 1]) 0) := by
  rw [census_iff [1, 1, 0, 1, 1] 2
    [1, 1, 1, 1, 1, 1, 1, 1, 1]
    (by decide) 0 8 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 3) (by decide)

private theorem census_not_10011 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 0, 0, 1, 1]) 0) := by
  rw [census_iff [1, 0, 0, 1, 1] 7
    [1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1]
    (by decide) 0 18 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 2) (by decide)

private theorem census_not_11001 :
    ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f182 hq182) (listSeed [1, 1, 0, 0, 1]) 0) := by
  rw [census_iff [1, 1, 0, 0, 1] 7
    [1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1]
    (by decide) 0 18 (by norm_num) (by norm_num) (by decide) (by decide)]
  intro h
  exact absurd (h 2) (by decide)


/-- **Fourteen seeds, one eventually periodic column**: of the seeds of diameter at most five
that reach one of the two kinds of state, the column of rule `182` at the leftmost cell is
eventually periodic exactly for the single cell ([RuleSpace] §4). Each seed reaches a state to
which the closed form applies, or the deletion of one, after the number of steps the case
analysis lists, and eventual periodicity does not see a finite shift in time; the source of the
single cell, the cells `-1` and `1`, is symmetric about `0`, and no other seed's source is. -/
theorem eventuallyPeriodic_observedColumn_f182_census :
    ∀ L ∈ ([[1], [1, 1], [1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 0, 1], [1, 0, 0, 1],
        [1, 0, 0, 0, 1], [1, 0, 1, 0, 1], [1, 1, 0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 1, 0, 1],
        [1, 0, 0, 1, 1], [1, 1, 0, 0, 1]] : List (List (ZMod 2))),
      (DrivenColumns.EventuallyPeriodic (observedColumn (finRule f182 hq182) (listSeed L) 0) ↔
        L = [1]) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => census_ep_one⟩
  · exact iff_of_false census_not_11 (by decide)
  · exact iff_of_false census_not_111 (by decide)
  · exact iff_of_false census_not_1111 (by decide)
  · exact iff_of_false census_not_11111 (by decide)
  · exact iff_of_false census_not_101 (by decide)
  · exact iff_of_false census_not_1001 (by decide)
  · exact iff_of_false census_not_10001 (by decide)
  · exact iff_of_false census_not_10101 (by decide)
  · exact iff_of_false census_not_11011 (by decide)
  · exact iff_of_false census_not_10111 (by decide)
  · exact iff_of_false census_not_11101 (by decide)
  · exact iff_of_false census_not_10011 (by decide)
  · exact iff_of_false census_not_11001 (by decide)

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.hq182' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.hq182

set_option linter.style.longLine false in
/-- info: 'ECA.f182_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.f182_apply

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.oneParitySource_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.oneParitySource_apply

set_option linter.style.longLine false in
/-- info: 'ECA.FiniteConfiguration.deleteColumn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.FiniteConfiguration.deleteColumn_apply

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_eq_of_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_eq_of_parity

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_eq_of_parity_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_eq_of_parity_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_f182_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_f182_iff

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_f182_iff_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_f182_iff_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f182_deleteColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f182_deleteColumn

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f182_deleteColumn_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f182_deleteColumn_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_deleteColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_deleteColumn

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_deleteColumn_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_deleteColumn_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f182_deleteColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f182_deleteColumn

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f182_deleteColumn_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f182_deleteColumn_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_block

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f182_block_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f182_block_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_f182_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_f182_census

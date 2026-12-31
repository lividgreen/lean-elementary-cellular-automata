module

public import ECA.Doubling
public import ECA.StretchColumns
public import ECA.RationalRayRule90
public import ECA.MirrorColumns
import all ECA.StretchColumns
import all ECA.MirrorColumns

/-!
# Rule `22`: a pattern that splits into two cells, and columns that are not eventually periodic
([RuleSpace] §4, the section on columns, windows and rays)

Rule `22` sends a neighbourhood to `1` exactly when one of its three cells is set. A finite state
whose set cells span an interval, set at the two cells at each end, with no two adjacent clear
cells and no isolated set cell inside, is sent to the two cells just outside the interval
(`finRule_f22_eq_ends`). From a single cell, the state at step `2 ^ m - 1`, `m ≥ 2`, is set exactly
where the distance to the cell is at most `2 ^ m - 1` and `4` does not divide it (`pattern22`,
`iterate_f22_single`), and one more step splits it into the two cells `2 ^ m` to either side
(`finRule_f22_pattern22`). Two cells at distance `2 ^ j - e`, `e ≤ 2`, `j ≥ 2`, are after
`2 ^ (j - 1)` steps two cells `2 ^ (j - 1)` further out each (`iterate_f22_two_cells`), and so
again at distance `2 ^ (j + n) - e` after `2 ^ (j - 1) * (2 ^ n - 1)` steps
(`iterate_f22_two_cells_pow`). The column at cell `0` from the seed `11` is set exactly at `0` and
at the steps `2 ^ k - 2`, `k ≥ 2` (`observedColumn_f22_eleven_eq_one_iff`), and the columns at
cell `0` from seven seeds of diameter at most five are not eventually periodic
(`not_eventuallyPeriodic_observedColumn_f22_twoCells`).

## Main results

* `finRule_f22_eq_ends` — the split of a block pattern into two cells;
  `finRule_f22_eq_ends_nonvacuous` meets its nine hypotheses at the seed `111111`.
* `pattern22`, `pattern22_apply`, `finRule_f22_pattern22`, `iterate_f22_single` — the single
  cell's pattern, its value at a cell, its split, and the pattern as the state at step
  `2 ^ m - 1`.
* `iterate_finRule_add_of_separated` — at a quiescent radius-one rule, the orbit of a sum of two
  finite states whose supports stay out of each other's light cones is the sum of the orbits;
  `iterate_finRule_add_of_separated_nonvacuous` meets its hypotheses at rule `22`.
* `iterate_f22_two_cells`, `iterate_f22_two_cells_pow` — **the two-cell law**, with
  `iterate_f22_two_cells_nonvacuous` and `iterate_f22_two_cells_pow_nonvacuous`.
* `observedColumn_f22_eleven_eq_one_iff` — the column at cell `0` from the seed `11` is set
  exactly at the steps `t` with `t + 2` a power of two.
* `not_eventuallyPeriodic_observedColumn_f22_twoCells` — **seven seeds whose columns at cell `0`
  are not eventually periodic**: `11`, `111`, `101`, `1001`, `10001`, `11011` and `11111`.
-/

open private eventuallyPeriodic_add_iff observedColumn_iterate_add from ECA.MirrorColumns
open private coe_iterate_listSeed coe_listSeed from ECA.StretchColumns

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule


private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- **Rule `22` splits a block pattern into its two outer neighbours**: a finite state supported
in `[lo, hi]`, set at `lo`, `lo + 1`, `hi - 1` and `hi`, with no two adjacent clear cells and no
isolated set cell inside, is sent to the two cells `lo - 1` and `hi + 1` ([RuleSpace] §4). -/
theorem finRule_f22_eq_ends (x : FiniteConfiguration) (lo hi : ℤ) (hlt : lo < hi)
    (hsupp : ∀ i, x i ≠ 0 → lo ≤ i ∧ i ≤ hi)
    (hlo : x lo = 1 ∧ x (lo + 1) = 1) (hhi : x (hi - 1) = 1 ∧ x hi = 1)
    (hno00 : ∀ i, lo ≤ i → i < hi → x i = 1 ∨ x (i + 1) = 1)
    (hno010 : ∀ i, lo < i → i < hi → x i = 1 → x (i - 1) = 1 ∨ x (i + 1) = 1) :
    finRule f22 hq22 x = Finsupp.single (lo - 1) 1 + Finsupp.single (hi + 1) 1 := by
  ext i
  rw [finRule_apply, add_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hz : ∀ k, (k < lo ∨ hi < k) → x k = 0 := fun k hk => by
    by_contra h
    have := hsupp k h
    omega
  by_cases h1 : i < lo - 1
  · rw [hz (i - 1) (by omega), hz i (by omega), hz (i + 1) (by omega)]
    have a1 : ¬ i = lo - 1 := by omega
    have a2 : ¬ i = hi + 1 := by omega
    simp only [a1, a2, ite_false]
    exact hq22
  by_cases h2 : i = lo - 1
  · subst h2
    have e1 := hz (lo - 1 - 1) (by omega)
    have e2 := hz (lo - 1) (by omega)
    have e3 : x (lo - 1 + 1) = 1 := by rw [show lo - 1 + 1 = lo by ring]; exact hlo.1
    have a2 : ¬ lo - 1 = hi + 1 := by omega
    simp only [e1, e2, e3, a2, ite_true, ite_false]
    decide
  by_cases h3 : i = lo
  · subst h3
    have e1 := hz (i - 1) (by omega)
    have a1 : ¬ i = i - 1 := by omega
    have a2 : ¬ i = hi + 1 := by omega
    simp only [e1, hlo.1, hlo.2, a1, a2, ite_false]
    decide
  by_cases h4 : hi < i - 1
  · rw [hz (i - 1) (by omega), hz i (by omega), hz (i + 1) (by omega)]
    have a1 : ¬ i = lo - 1 := by omega
    have a2 : ¬ i = hi + 1 := by omega
    simp only [a1, a2, ite_false]
    exact hq22
  by_cases h5 : i = hi + 1
  · subst h5
    have e1 := hz (hi + 1 + 1) (by omega)
    have e2 := hz (hi + 1) (by omega)
    have e3 : x (hi + 1 - 1) = 1 := by rw [show hi + 1 - 1 = hi by ring]; exact hhi.2
    have a1 : ¬ hi + 1 = lo - 1 := by omega
    simp only [e1, e2, e3, a1, ite_true, ite_false]
    decide
  by_cases h6 : i = hi
  · subst h6
    have e1 := hz (i + 1) (by omega)
    have a1 : ¬ i = lo - 1 := by omega
    have a2 : ¬ i = i + 1 := by omega
    simp only [e1, hhi.1, hhi.2, a1, a2, ite_false]
    decide
  -- lo < i < hi
  have a1 : ¬ i = lo - 1 := by omega
  have a2 : ¬ i = hi + 1 := by omega
  simp only [a1, a2, ite_false]
  have n1 := hno00 (i - 1) (by omega) (by omega)
  have n2 := hno00 i (by omega) (by omega)
  rw [show i - 1 + 1 = i by ring] at n1
  rcases zmod2_cases (x i) with hx | hx
  · rcases n1 with h | h
    · rcases n2 with h' | h'
      · rw [hx] at h'; exact absurd h' (by decide)
      · rw [h, hx, h']; decide
    · rw [hx] at h; exact absurd h (by decide)
  · rcases hno010 i (by omega) (by omega) hx with h | h
    · rw [h, hx]
      rcases zmod2_cases (x (i + 1)) with h' | h' <;> rw [h'] <;> decide
    · rw [h, hx]
      rcases zmod2_cases (x (i - 1)) with h' | h' <;> rw [h'] <;> decide


private theorem finRule_support_step (f : LocalRule) (hq : f 0 0 0 = 0)
    (x : FiniteConfiguration) (k : ℤ) (h : finRule f hq x k ≠ 0) :
    ∃ i, x i ≠ 0 ∧ k - 1 ≤ i ∧ i ≤ k + 1 := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [finRule_apply]
  have a1 : x (k - 1) = 0 := by
    by_contra hh
    have := hcon (k - 1) hh (le_refl _)
    omega
  have a2 : x k = 0 := by
    by_contra hh
    have := hcon k hh (by omega)
    omega
  have a3 : x (k + 1) = 0 := by
    by_contra hh
    have := hcon (k + 1) hh (by omega)
    omega
  rw [a1, a2, a3]
  exact hq

private theorem finRule_iterate_support (f : LocalRule) (hq : f 0 0 0 = 0)
    (x : FiniteConfiguration) :
    ∀ (s : ℕ) (k : ℤ), ((finRule f hq)^[s] x) k ≠ 0 → ∃ i, x i ≠ 0 ∧ k - s ≤ i ∧ i ≤ k + s := by
  intro s
  induction s with
  | zero => intro k h; exact ⟨k, h, by simp, by simp⟩
  | succ s ih =>
    intro k h
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨i', hi', h1, h2⟩ := finRule_support_step f hq _ k h
    obtain ⟨i, hi, h3, h4⟩ := ih i' hi'
    exact ⟨i, hi, by push_cast; omega, by push_cast; omega⟩

private theorem finRule_add_of_separated (f : LocalRule) (hq : f 0 0 0 = 0) (δ : ℕ)
    (hmeet : δ = 0 → ∀ a c : ZMod 2, f a 0 c = f a 0 0 + f 0 0 c)
    (x y : FiniteConfiguration) (hsep : ∀ i j, x i ≠ 0 → y j ≠ 0 → i + 2 + δ ≤ j) :
    finRule f hq (x + y) = finRule f hq x + finRule f hq y := by
  ext k
  simp only [finRule_apply, add_apply]
  by_cases hy : y (k - 1) = 0 ∧ y k = 0 ∧ y (k + 1) = 0
  · obtain ⟨h1, h2, h3⟩ := hy
    rw [h1, h2, h3, add_zero, add_zero, add_zero, hq, add_zero]
  by_cases hx : x (k - 1) = 0 ∧ x k = 0 ∧ x (k + 1) = 0
  · obtain ⟨h1, h2, h3⟩ := hx
    rw [h1, h2, h3, zero_add, zero_add, zero_add, hq, zero_add]
  have hyne : y (k - 1) ≠ 0 ∨ y k ≠ 0 ∨ y (k + 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy ⟨hc.1, hc.2.1, hc.2.2⟩
  have hxne : x (k - 1) ≠ 0 ∨ x k ≠ 0 ∨ x (k + 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx ⟨hc.1, hc.2.1, hc.2.2⟩
  have hxk : x k = 0 := by
    by_contra h
    rcases hyne with h' | h' | h' <;> have := hsep _ _ h h' <;> omega
  have hxk1 : x (k + 1) = 0 := by
    by_contra h
    rcases hyne with h' | h' | h' <;> have := hsep _ _ h h' <;> omega
  have hyk : y k = 0 := by
    by_contra h
    rcases hxne with h' | h' | h' <;> have := hsep _ _ h' h <;> omega
  have hyk1 : y (k - 1) = 0 := by
    by_contra h
    rcases hxne with h' | h' | h' <;> have := hsep _ _ h' h <;> omega
  have hxa : x (k - 1) ≠ 0 := by
    rcases hxne with h | h | h
    · exact h
    · exact absurd hxk h
    · exact absurd hxk1 h
  have hyc : y (k + 1) ≠ 0 := by
    rcases hyne with h | h | h
    · exact absurd hyk1 h
    · exact absurd hyk h
    · exact h
  have hδ : δ = 0 := by
    have := hsep _ _ hxa hyc
    omega
  rw [hxk, hxk1, hyk, hyk1]
  simp only [add_zero, zero_add]
  exact hmeet hδ _ _

private theorem iterate_finRule_add_aux (f : LocalRule) (hq : f 0 0 0 = 0) (δ : ℕ)
    (hmeet : δ = 0 → ∀ a c : ZMod 2, f a 0 c = f a 0 0 + f 0 0 c) :
    ∀ (t : ℕ) (x y : FiniteConfiguration),
      (∀ i j, x i ≠ 0 → y j ≠ 0 → i + 2 * t + δ ≤ j) →
      (finRule f hq)^[t] (x + y) = (finRule f hq)^[t] x + (finRule f hq)^[t] y := by
  intro t
  induction t with
  | zero => intro x y _; rfl
  | succ t ih =>
    intro x y hsep
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      finRule_add_of_separated f hq δ hmeet x y (fun i j hi hj => by
        have := hsep i j hi hj
        push_cast at this
        omega)]
    apply ih
    intro i' j' hi' hj'
    obtain ⟨i, hi, h1, h2⟩ := finRule_support_step f hq x i' hi'
    obtain ⟨j, hj, h3, h4⟩ := finRule_support_step f hq y j' hj'
    have := hsep i j hi hj
    push_cast at this
    omega

/-- **Separated orbits add**: at a quiescent radius-one rule, if every cell of `y` lies more than
`2 * t` to the right of every cell of `x`, the `t`-th iterate of `x + y` is the sum of the `t`-th
iterates ([RuleSpace] §4). The proof is locality: after `s ≤ t` steps each orbit stays within `s`
of its support, so no cell reads both. -/
theorem iterate_finRule_add_of_separated (f : LocalRule) (hq : f 0 0 0 = 0)
    (x y : FiniteConfiguration) (t : ℕ)
    (hsep : ∀ i j, x i ≠ 0 → y j ≠ 0 → i + 2 * t < j) :
    (finRule f hq)^[t] (x + y) = (finRule f hq)^[t] x + (finRule f hq)^[t] y :=
  iterate_finRule_add_aux f hq 1 (fun h => absurd h (by norm_num)) t x y
    (fun i j hi hj => by have := hsep i j hi hj; omega)

/-- **The hypotheses of the separation law are met together**: rule `22`, the cells `0` and `3`
and one step. -/
theorem iterate_finRule_add_of_separated_nonvacuous :
    ∃ (x y : FiniteConfiguration) (t : ℕ),
      x = Finsupp.single 0 1 ∧ y = Finsupp.single 3 1 ∧ t = 1 ∧ f22 0 0 0 = 0 ∧
      (∀ i j, x i ≠ 0 → y j ≠ 0 → i + 2 * t < j) ∧
      (finRule f22 hq22)^[t] (x + y) = (finRule f22 hq22)^[t] x + (finRule f22 hq22)^[t] y := by
  refine ⟨Finsupp.single 0 1, Finsupp.single 3 1, 1, rfl, rfl, rfl, hq22, ?_, ?_⟩
  · intro i j hi hj
    have h1 : i = 0 := by
      by_contra h
      exact hi (by simp [Ne.symm h])
    have h2 : j = 3 := by
      by_contra h
      exact hj (by simp [Ne.symm h])
    omega
  · apply iterate_finRule_add_of_separated
    intro i j hi hj
    have h1 : i = 0 := by
      by_contra h
      exact hi (by simp [Ne.symm h])
    have h2 : j = 3 := by
      by_contra h
      exact hj (by simp [Ne.symm h])
    omega

/-- (private) the weak form at rule 22 -/
private theorem iterate_f22_add_weak (x y : FiniteConfiguration) (t : ℕ)
    (hsep : ∀ i j, x i ≠ 0 → y j ≠ 0 → i + 2 * t ≤ j) :
    (finRule f22 hq22)^[t] (x + y) = (finRule f22 hq22)^[t] x + (finRule f22 hq22)^[t] y :=
  iterate_finRule_add_aux f22 hq22 0 (fun _ => by decide) t x y
    (fun i j hi hj => by have := hsep i j hi hj; omega)

/-! ## Cells as predicates -/

private theorem zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by revert a; decide

/-- The state `x` is set exactly where `Q` holds. -/
private def SetExactly (x : FiniteConfiguration) (Q : ℤ → Prop) : Prop :=
  ∀ i, x i = 1 ↔ Q i

private theorem SetExactly.ext {x y : FiniteConfiguration} {Q Q' : ℤ → Prop}
    (hx : SetExactly x Q) (hy : SetExactly y Q') (h : ∀ i, Q i ↔ Q' i) : x = y := by
  ext i
  have h1 := hx i
  have h2 := hy i
  have h3 := h i
  rcases zmod2_cases (x i) with e | e <;> rcases zmod2_cases (y i) with e' | e' <;>
    simp_all

private theorem setExactly_single (c : ℤ) : SetExactly (Finsupp.single c (1 : ZMod 2)) (· = c) := by
  intro i
  rw [Finsupp.single_apply]
  split_ifs with h
  · simp [h.symm]
  · constructor
    · intro h'
      exact absurd h' (by decide)
    · intro h'
      exact absurd h' h

private theorem SetExactly.add {x y : FiniteConfiguration} {A B : ℤ → Prop}
    (hx : SetExactly x A) (hy : SetExactly y B) :
    SetExactly (x + y) (fun i => (A i ∧ ¬ B i) ∨ (B i ∧ ¬ A i)) := by
  intro i
  rw [add_apply]
  have h1 := hx i
  have h2 := hy i
  rcases zmod2_cases (x i) with e | e <;> rcases zmod2_cases (y i) with e' | e' <;>
    simp_all

private theorem SetExactly.ne_zero {x : FiniteConfiguration} {Q : ℤ → Prop} (hx : SetExactly x Q)
    (i : ℤ) : x i ≠ 0 ↔ Q i := by
  rw [zmod2_ne_zero_iff]
  exact hx i

private theorem finRule_f22_eq_ends_of_prop (x : FiniteConfiguration) (lo hi : ℤ) (Q : ℤ → Prop)
    (hQ : SetExactly x Q) (hlt : lo < hi) (hsupp : ∀ i, Q i → lo ≤ i ∧ i ≤ hi)
    (hlo : Q lo ∧ Q (lo + 1)) (hhi : Q (hi - 1) ∧ Q hi)
    (hno00 : ∀ i, lo ≤ i → i < hi → Q i ∨ Q (i + 1))
    (hno010 : ∀ i, lo < i → i < hi → Q i → Q (i - 1) ∨ Q (i + 1)) :
    finRule f22 hq22 x = Finsupp.single (lo - 1) 1 + Finsupp.single (hi + 1) 1 :=
  finRule_f22_eq_ends x lo hi hlt (fun i hi' => hsupp i ((hQ.ne_zero i).mp hi'))
    ⟨(hQ _).mpr hlo.1, (hQ _).mpr hlo.2⟩ ⟨(hQ _).mpr hhi.1, (hQ _).mpr hhi.2⟩
    (fun i h1 h2 => (hno00 i h1 h2).imp (hQ _).mpr (hQ _).mpr)
    (fun i h1 h2 h3 => (hno010 i h1 h2 ((hQ i).mp h3)).imp (hQ _).mpr (hQ _).mpr)

/-! ## The single cell's pattern -/

/-- Set exactly where `|i − c| ≤ 2 ^ m − 1` and `4` does not divide `i − c`. -/
noncomputable def pattern22 (m : ℕ) (c : ℤ) : FiniteConfiguration :=
  Finsupp.onFinset (Finset.Icc (c - (2 ^ m - 1)) (c + (2 ^ m - 1)))
    (fun i => if |i - c| ≤ 2 ^ m - 1 ∧ ¬ (4 : ℤ) ∣ (i - c) then 1 else 0)
    (fun i hi => by
      rw [Finset.mem_Icc]
      by_contra hc
      apply hi
      have : ¬ |i - c| ≤ 2 ^ m - 1 := by rw [abs_le]; omega
      simp [this])

/-- The value of `pattern22 m c` at a cell. -/
theorem pattern22_apply (m : ℕ) (c i : ℤ) :
    pattern22 m c i = if |i - c| ≤ 2 ^ m - 1 ∧ ¬ (4 : ℤ) ∣ (i - c) then 1 else 0 :=
  Finsupp.onFinset_apply

private theorem setExactly_pattern22 (m : ℕ) (c : ℤ) :
    SetExactly (pattern22 m c)
      (fun i => c - (2 ^ m - 1) ≤ i ∧ i ≤ c + (2 ^ m - 1) ∧ ¬ (4 : ℤ) ∣ (i - c)) := by
  intro i
  rw [pattern22_apply]
  split_ifs with h
  · rw [abs_le] at h
    simp only [true_iff]
    omega
  · constructor
    · intro h'
      exact absurd h' (by decide)
    · intro h'
      exfalso
      apply h
      rw [abs_le]
      omega

private theorem four_dvd_two_pow (m : ℕ) (hm : 2 ≤ m) : (4 : ℤ) ∣ 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨2 ^ k, by rw [pow_add]; ring⟩

private theorem four_le_two_pow (m : ℕ) (hm : 2 ≤ m) : (4 : ℤ) ≤ 2 ^ m :=
  Int.le_of_dvd (by positivity) (four_dvd_two_pow m hm)

/-- **The pattern splits into two cells**: one step of rule `22` takes `pattern22 m c`, `m ≥ 2`, to
the two cells `c - 2 ^ m` and `c + 2 ^ m` ([RuleSpace] §4). -/
theorem finRule_f22_pattern22 (m : ℕ) (hm : 2 ≤ m) (c : ℤ) :
    finRule f22 hq22 (pattern22 m c) =
      Finsupp.single (c - 2 ^ m) 1 + Finsupp.single (c + 2 ^ m) 1 := by
  have h4 := four_dvd_two_pow m hm
  have h5 := four_le_two_pow m hm
  have := finRule_f22_eq_ends_of_prop (pattern22 m c) (c - 2 ^ m + 1) (c + 2 ^ m - 1) _
    (setExactly_pattern22 m c) (by omega) (fun i hi => by omega) ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ (fun i h1 h2 => by omega) (fun i h1 h2 h3 => by omega)
  rw [this, show c - 2 ^ m + 1 - 1 = c - 2 ^ m by ring, show c + 2 ^ m - 1 + 1 = c + 2 ^ m by ring]

private theorem f22_eq_one_iff (a b c : ZMod 2) :
    f22 a b c = 1 ↔
      (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
  revert a b c
  decide

private theorem zmod2_eq_zero_iff (a : ZMod 2) : a = 0 ↔ ¬ a = 1 := by revert a; decide

private theorem SetExactly.finRule_f22 {x : FiniteConfiguration} {Q : ℤ → Prop}
    (hx : SetExactly x Q) :
    SetExactly (finRule f22 hq22 x) (fun i =>
      (Q (i - 1) ∧ ¬ Q i ∧ ¬ Q (i + 1)) ∨ (¬ Q (i - 1) ∧ Q i ∧ ¬ Q (i + 1)) ∨
        (¬ Q (i - 1) ∧ ¬ Q i ∧ Q (i + 1))) := by
  intro i
  rw [finRule_apply, f22_eq_one_iff]
  have h1 := hx (i - 1)
  have h2 := hx i
  have h3 := hx (i + 1)
  simp only [zmod2_eq_zero_iff, h1, h2, h3]

private theorem sep_single_lt (a b : ℤ) (t : ℕ) (h : a + 2 * t < b) :
    ∀ i j, Finsupp.single a (1 : ZMod 2) i ≠ 0 → Finsupp.single b (1 : ZMod 2) j ≠ 0 →
      i + 2 * t < j := by
  intro i j hi hj
  have h1 := (setExactly_single a).ne_zero i |>.mp hi
  have h2 := (setExactly_single b).ne_zero j |>.mp hj
  omega

private theorem sep_single_le (a b : ℤ) (t : ℕ) (h : a + 2 * t ≤ b) :
    ∀ i j, Finsupp.single a (1 : ZMod 2) i ≠ 0 → Finsupp.single b (1 : ZMod 2) j ≠ 0 →
      i + 2 * t ≤ j := by
  intro i j hi hj
  have h1 := (setExactly_single a).ne_zero i |>.mp hi
  have h2 := (setExactly_single b).ne_zero j |>.mp hj
  omega

private theorem setExactly_f22_single (c : ℤ) :
    SetExactly (finRule f22 hq22 (Finsupp.single c 1)) (fun i => c - 1 ≤ i ∧ i ≤ c + 1) := by
  intro i
  rw [(setExactly_single c).finRule_f22 i]
  omega

/-- **The single cell's pattern**: `2 ^ m - 1` steps of rule `22` from the cell `c`, `m ≥ 2`, give
`pattern22 m c` ([RuleSpace] §4). -/
theorem iterate_f22_single (m : ℕ) (hm : 2 ≤ m) (c : ℤ) :
    (finRule f22 hq22)^[2 ^ m - 1] (Finsupp.single c 1) = pattern22 m c := by
  induction m, hm using Nat.le_induction generalizing c with
  | base =>
    have e : 2 ^ 2 - 1 = 1 + 1 + 1 := by norm_num
    rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    have h2 := finRule_f22_eq_ends_of_prop (finRule f22 hq22 (Finsupp.single c 1)) (c - 1) (c + 1)
      _ (setExactly_f22_single c) (by omega) (fun i hi => by omega) ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ (fun i h1 h2 => by omega) (fun i h1 h2 h3 => by omega)
    rw [h2]
    have h3 := iterate_finRule_add_of_separated f22 hq22 (Finsupp.single (c - 1 - 1) 1)
      (Finsupp.single (c + 1 + 1) 1) 1 (sep_single_lt _ _ 1 (by push_cast; omega))
    rw [Function.iterate_one] at h3
    rw [h3]
    refine SetExactly.ext ((setExactly_f22_single _).add (setExactly_f22_single _))
      (setExactly_pattern22 2 c) (fun i => ?_)
    norm_num
    omega
  | succ m hm ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have e : 2 ^ (m + 1) - 1 = ((2 ^ m - 1) + 1) + (2 ^ m - 1) := by rw [pow_succ]; omega
    have hc : ((2 ^ m - 1 : ℕ) : ℤ) = 2 ^ m - 1 := by
      rw [Nat.cast_sub h1]; push_cast; ring
    have h4 := four_dvd_two_pow m hm
    have h5 := four_le_two_pow m hm
    have h6 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [e, Function.iterate_add_apply, Function.iterate_add_apply, ih c, Function.iterate_one,
      finRule_f22_pattern22 m hm c,
      iterate_finRule_add_of_separated f22 hq22 _ _ _
        (sep_single_lt _ _ _ (by rw [hc]; omega)), ih, ih]
    refine SetExactly.ext ((setExactly_pattern22 _ _).add (setExactly_pattern22 _ _))
      (setExactly_pattern22 _ _) (fun i => ?_)
    rw [h6]
    omega

private theorem SetExactly.congr {x : FiniteConfiguration} {Q Q' : ℤ → Prop}
    (hx : SetExactly x Q) (h : ∀ i, Q i ↔ Q' i) : SetExactly x Q' :=
  fun i => (hx i).trans (h i)

/-- **The hypotheses of the split are met together**: the seed `111111` with `lo = 0` and
`hi = 5` satisfies every hypothesis of `finRule_f22_eq_ends`, and the conclusion holds. -/
theorem finRule_f22_eq_ends_nonvacuous :
    ∃ (x : FiniteConfiguration) (lo hi : ℤ), x = listSeed [1, 1, 1, 1, 1, 1] ∧ lo = 0 ∧ hi = 5 ∧
      lo < hi ∧ (∀ i, x i ≠ 0 → lo ≤ i ∧ i ≤ hi) ∧ (x lo = 1 ∧ x (lo + 1) = 1) ∧
      (x (hi - 1) = 1 ∧ x hi = 1) ∧ (∀ i, lo ≤ i → i < hi → x i = 1 ∨ x (i + 1) = 1) ∧
      (∀ i, lo < i → i < hi → x i = 1 → x (i - 1) = 1 ∨ x (i + 1) = 1) ∧
      finRule f22 hq22 x = Finsupp.single (lo - 1) 1 + Finsupp.single (hi + 1) 1 := by
  have hs : listSeed [1, 1, 1, 1, 1, 1] = Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1 +
      Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1 + Finsupp.single 5 1 := by
    simp [listSeed, Finset.sum_range_succ]
  have hx : SetExactly (listSeed [1, 1, 1, 1, 1, 1]) (fun i => 0 ≤ i ∧ i ≤ 5) := by
    rw [hs]
    refine ((((((setExactly_single 0).add (setExactly_single 1)).add (setExactly_single 2)).add
      (setExactly_single 3)).add (setExactly_single 4)).add (setExactly_single 5)).congr
      (fun i => ?_)
    omega
  refine ⟨_, 0, 5, rfl, rfl, rfl, by norm_num, fun i hi => (hx.ne_zero i).mp hi,
    ⟨(hx _).mpr (by omega), (hx _).mpr (by omega)⟩, ⟨(hx _).mpr (by omega), (hx _).mpr (by omega)⟩,
    fun i h1 h2 => Or.inl ((hx _).mpr (by omega)),
    fun i h1 h2 _ => Or.inl ((hx _).mpr (by omega)), ?_⟩
  exact finRule_f22_eq_ends_of_prop _ 0 5 _ hx (by norm_num) (fun i hi => by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun i h1 h2 => by omega)
    (fun i h1 h2 h3 => by omega)

/-! ## Two cells -/

private theorem iterate_f22_two_pattern (m : ℕ) (hm : 2 ≤ m) (a b : ℤ)
    (hab : a + 2 * (2 ^ m - 1) ≤ b) :
    (finRule f22 hq22)^[2 ^ m - 1] (Finsupp.single a 1 + Finsupp.single b 1) =
      pattern22 m a + pattern22 m b := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hc : ((2 ^ m - 1 : ℕ) : ℤ) = 2 ^ m - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [iterate_f22_add_weak _ _ _ (sep_single_le _ _ _ (by rw [hc]; exact hab)),
    iterate_f22_single m hm, iterate_f22_single m hm]

private theorem iterate_f22_two_cells_of_ge (m : ℕ) (hm : 2 ≤ m) (e : ℕ) (he : e ≤ 2) (L : ℤ) :
    (finRule f22 hq22)^[2 ^ m]
        (Finsupp.single L 1 + Finsupp.single (L + 2 ^ (m + 1) - e) 1) =
      Finsupp.single (L - 2 ^ m) 1 + Finsupp.single (L + 2 ^ (m + 1) - e + 2 ^ m) 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 := four_dvd_two_pow m hm
  have h5 := four_le_two_pow m hm
  have h6 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hn : 2 ^ m = 1 + (2 ^ m - 1) := by omega
  rw [h6, hn, Function.iterate_add_apply, Function.iterate_one,
    iterate_f22_two_pattern m hm _ _ (by omega)]
  have := finRule_f22_eq_ends_of_prop (pattern22 m L + pattern22 m (L + 2 * 2 ^ m - e))
    (L - (2 ^ m - 1)) (L + 2 * 2 ^ m - e + (2 ^ m - 1)) _
    ((setExactly_pattern22 m L).add (setExactly_pattern22 m _)) (by omega)
    (fun i hi => by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (fun i h1 h2 => by omega) (fun i h1 h2 h3 => by omega)
  rw [this, show L - (2 ^ m - 1) - 1 = L - 2 ^ m by ring,
    show L + 2 * 2 ^ m - e + (2 ^ m - 1) + 1 = L + 2 * 2 ^ m - e + 2 ^ m by ring]

private theorem iterate_f22_two_cells_two (e : ℕ) (he : e ≤ 2) (L : ℤ) :
    (finRule f22 hq22)^[2 ^ (2 - 1)]
        (Finsupp.single L 1 + Finsupp.single (L + 2 ^ 2 - e) 1) =
      Finsupp.single (L - 2 ^ (2 - 1)) 1 + Finsupp.single (L + 2 ^ 2 - e + 2 ^ (2 - 1)) 1 := by
  have h1 : (2 : ℤ) ^ (2 - 1) = 2 := by norm_num
  have h2 : (2 : ℤ) ^ 2 = 4 := by norm_num
  have h3 : 2 ^ (2 - 1) = 1 + 1 := by norm_num
  have hw := iterate_f22_add_weak (Finsupp.single L 1) (Finsupp.single (L + 4 - e) 1) 1
    (sep_single_le _ _ 1 (by push_cast; omega))
  rw [Function.iterate_one] at hw
  rw [h1, h2, h3, Function.iterate_add_apply, Function.iterate_one, hw]
  have := finRule_f22_eq_ends_of_prop
    (finRule f22 hq22 (Finsupp.single L 1) + finRule f22 hq22 (Finsupp.single (L + 4 - e) 1))
    (L - 1) (L + 4 - e + 1) _ ((setExactly_f22_single L).add (setExactly_f22_single _))
    (by omega) (fun i hi => by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (fun i h1 h2 => by omega) (fun i h1 h2 h3 => by omega)
  rw [this, show L - 1 - 1 = L - 2 by ring, show L + 4 - e + 1 + 1 = L + 4 - e + 2 by ring]

/-- **The two-cell law**: two cells at distance `2 ^ j - e`, `e ≤ 2`, `j ≥ 2`, are after
`2 ^ (j - 1)` steps of rule `22` the two cells `2 ^ (j - 1)` further out each
([RuleSpace] §4). -/
theorem iterate_f22_two_cells (j : ℕ) (hj : 2 ≤ j) (e : ℕ) (he : e ≤ 2) (L : ℤ) :
    (finRule f22 hq22)^[2 ^ (j - 1)]
        (Finsupp.single L 1 + Finsupp.single (L + 2 ^ j - e) 1) =
      Finsupp.single (L - 2 ^ (j - 1)) 1 + Finsupp.single (L + 2 ^ j - e + 2 ^ (j - 1)) 1 := by
  rcases Nat.eq_or_lt_of_le hj with h | h
  · subst h
    exact iterate_f22_two_cells_two e he L
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have := iterate_f22_two_cells_of_ge m (by omega) e he L
    simpa only [Nat.add_sub_cancel] using this

/-- **The two-cell law, repeated**: after `2 ^ (j - 1) * (2 ^ n - 1)` steps the two cells are at
distance `2 ^ (j + n) - e`, each `2 ^ (j - 1) * (2 ^ n - 1)` further out ([RuleSpace] §4). -/
theorem iterate_f22_two_cells_pow (j : ℕ) (hj : 2 ≤ j) (e : ℕ) (he : e ≤ 2) (L : ℤ) (n : ℕ) :
    (finRule f22 hq22)^[2 ^ (j - 1) * (2 ^ n - 1)]
        (Finsupp.single L 1 + Finsupp.single (L + 2 ^ j - e) 1) =
      Finsupp.single (L - 2 ^ (j - 1) * (2 ^ n - 1)) 1 +
        Finsupp.single (L + 2 ^ j - e + 2 ^ (j - 1) * (2 ^ n - 1)) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hs : 2 ^ k * (2 ^ (n + 1) - 1) = 2 ^ (k + 1 + n - 1) + 2 ^ k * (2 ^ n - 1) := by
      rw [hn, mul_add, show k + 1 + n - 1 = k + n by omega, pow_add]
    have h2 := iterate_f22_two_cells (k + 1 + n) (by omega) e he (L - 2 ^ k * (2 ^ n - 1))
    have c1 : (L - 2 ^ k * (2 ^ n - 1)) + 2 ^ (k + 1 + n) - e =
        L + 2 ^ (k + 1) - e + 2 ^ k * (2 ^ n - 1) := by
      rw [pow_add, pow_succ]; ring
    rw [c1] at h2
    have c2 : (2 : ℤ) ^ (k + 1 + n - 1) = 2 ^ k * 2 ^ n := by
      rw [show k + 1 + n - 1 = k + n by omega, pow_add]
    rw [c2] at h2
    rw [hs, Function.iterate_add_apply, ih, h2]
    have c3 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    have e1 : L - 2 ^ k * (2 ^ n - 1) - 2 ^ k * 2 ^ n = L - 2 ^ k * (2 ^ (n + 1) - 1) := by
      rw [c3]; ring
    have e2 : L + 2 ^ (k + 1) - e + 2 ^ k * (2 ^ n - 1) + 2 ^ k * 2 ^ n =
        L + 2 ^ (k + 1) - e + 2 ^ k * (2 ^ (n + 1) - 1) := by
      rw [c3]; ring
    rw [e1, e2]

/-- **The hypotheses of the two-cell law are met together**: `j = 2`, `e = 1`, `L = 0`. -/
theorem iterate_f22_two_cells_nonvacuous :
    ∃ (j e : ℕ) (L : ℤ), j = 2 ∧ e = 1 ∧ L = 0 ∧ 2 ≤ j ∧ e ≤ 2 ∧
      (finRule f22 hq22)^[2 ^ (j - 1)]
          (Finsupp.single L 1 + Finsupp.single (L + 2 ^ j - e) 1) =
        Finsupp.single (L - 2 ^ (j - 1)) 1 + Finsupp.single (L + 2 ^ j - e + 2 ^ (j - 1)) 1 :=
  ⟨2, 1, 0, rfl, rfl, rfl, le_refl _, by norm_num, iterate_f22_two_cells 2 (le_refl _) 1
    (by norm_num) 0⟩

/-- **The hypotheses of the repeated two-cell law are met together**: `j = 2`, `e = 1`, `L = 0`,
`n = 1`. -/
theorem iterate_f22_two_cells_pow_nonvacuous :
    ∃ (j e n : ℕ) (L : ℤ), j = 2 ∧ e = 1 ∧ L = 0 ∧ n = 1 ∧ 2 ≤ j ∧ e ≤ 2 ∧
      (finRule f22 hq22)^[2 ^ (j - 1) * (2 ^ n - 1)]
          (Finsupp.single L 1 + Finsupp.single (L + 2 ^ j - e) 1) =
        Finsupp.single (L - 2 ^ (j - 1) * (2 ^ n - 1)) 1 +
          Finsupp.single (L + 2 ^ j - e + 2 ^ (j - 1) * (2 ^ n - 1)) 1 :=
  ⟨2, 1, 1, 0, rfl, rfl, rfl, rfl, le_refl _, by norm_num,
    iterate_f22_two_cells_pow 2 (le_refl _) 1 (by norm_num) 0 1⟩

/-! ## The column of two cells -/

private theorem not_eventuallyPeriodic_column_twoCells (j : ℕ) (hj : 2 ≤ j) (e : ℕ) (he : e ≤ 2)
    (L : ℤ) (hL0 : L ≤ 0) (hL1 : 1 ≤ L + 2 ^ (j - 1)) (hL2 : (e : ℤ) ≤ L + 2 ^ (j - 1))
    (hres : ∀ n : ℕ, 2 ≤ n → ¬ (4 : ℤ) ∣ (2 ^ (j - 1) * (2 ^ n - 1) - L)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f22 hq22)
      (Finsupp.single L 1 + Finsupp.single (L + 2 ^ j - e) 1) 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hL1 hL2 hres
  have hk1 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2k : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hbig : ∀ n : ℕ, (n : ℤ) ≤ 2 ^ k * (2 ^ n - 1) := by
    intro n
    have h1 : (n : ℤ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (1 : ℤ) * (2 ^ n - 1) ≤ 2 ^ k * (2 ^ n - 1) :=
      mul_le_mul_of_nonneg_right hk1 (by omega)
    omega
  have hbigN : ∀ n : ℕ, n ≤ 2 ^ k * (2 ^ n - 1) := by
    intro n
    have := hbig n
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : ((2 ^ k * (2 ^ n - 1) : ℕ) : ℤ) = 2 ^ k * (2 ^ n - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub h1]; push_cast; ring
    omega
  have hpow := fun n => iterate_f22_two_cells_pow (k + 1) (by omega) e he L n
  simp only [Nat.add_sub_cancel] at hpow
  apply not_eventuallyPeriodic_of_late_one_of_late_zero_runs
  · intro T
    set n := T + 2 with hn
    have hm : 2 ≤ k + n := by omega
    have h1 : 1 ≤ 2 ^ (k + n) := Nat.one_le_two_pow
    refine ⟨(2 ^ (k + n) - 1) + 2 ^ k * (2 ^ n - 1), ?_, ?_⟩
    · have := hbigN n
      omega
    · change ((finRule f22 hq22)^[(2 ^ (k + n) - 1) + 2 ^ k * (2 ^ n - 1)] _) 0 = 1
      rw [Function.iterate_add_apply, hpow n]
      have hc : (2 : ℤ) ^ (k + n) = 2 ^ k * 2 ^ n := pow_add _ _ _
      have hr := hres n (by omega)
      rw [iterate_f22_two_pattern (k + n) hm _ _
        (by rw [hc, h2k]; simp only [mul_sub, mul_one]; omega)]
      refine (((setExactly_pattern22 (k + n) _).add (setExactly_pattern22 (k + n) _)) 0).mpr ?_
      rw [hc, h2k]
      rw [mul_sub, mul_one] at hr ⊢
      have hP : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hHP : (2 : ℤ) ^ k * 1 ≤ 2 ^ k * 2 ^ n := mul_le_mul_of_nonneg_left hP (by positivity)
      omega
  · intro N T
    set n := N + T + L.natAbs + 2 with hn
    have hb := hbig n
    have hbN := hbigN n
    refine ⟨2 ^ k * (2 ^ n - 1), by omega, fun r hr => ?_⟩
    change ((finRule f22 hq22)^[2 ^ k * (2 ^ n - 1) + r] _) 0 = 0
    rw [add_comm, Function.iterate_add_apply, hpow n]
    by_contra hne
    obtain ⟨i, hi, h1, h2⟩ := finRule_iterate_support f22 hq22 _ r 0 hne
    have := (((setExactly_single _).add (setExactly_single _)).ne_zero i).mp hi
    omega

/-! ## The column from the seed `11` -/

private theorem finRule_listSeed_eleven :
    finRule f22 hq22 (listSeed [1, 1]) = Finsupp.single (-1) 1 + Finsupp.single 2 1 := by
  have hs : listSeed [1, 1] = Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1 := by
    simp [listSeed, Finset.sum_range_succ]
  have hx : SetExactly (listSeed [1, 1]) (fun i => i = 0 ∨ i = 1) := by
    rw [hs]
    exact ((setExactly_single 0).add (setExactly_single 1)).congr (fun i => by omega)
  have := finRule_f22_eq_ends_of_prop _ 0 1 _ hx (by norm_num) (fun i hi => by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun i h1 h2 => by omega)
    (fun i h1 h2 h3 => by omega)
  rw [this]
  norm_num

private theorem iterate_f22_listSeed_eleven (k : ℕ) (hk : 1 ≤ k) :
    (finRule f22 hq22)^[2 ^ k - 1] (listSeed [1, 1]) =
      Finsupp.single (1 - 2 ^ k) 1 + Finsupp.single (2 ^ k) 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hp := iterate_f22_two_cells_pow 2 (le_refl 2) 1 (by norm_num) (-1) n
  have e1 : (2 : ℕ) ^ (2 - 1) = 2 := by norm_num
  have e2 : (2 : ℤ) ^ (2 - 1) = 2 := by norm_num
  have e3 : (-1 : ℤ) + 2 ^ 2 - ((1 : ℕ) : ℤ) = 2 := by norm_num
  rw [e1, e2, e3] at hp
  rw [hn, Function.iterate_add_apply, Function.iterate_one, finRule_listSeed_eleven, hp]
  have h2 : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  rw [h2, show (-1 : ℤ) - 2 * (2 ^ n - 1) = 1 - 2 * 2 ^ n by ring,
    show (2 : ℤ) + 2 * (2 ^ n - 1) = 2 * 2 ^ n by ring]

/-- **The column from the seed `11`**: the value at cell `0` at step `t` is `1` exactly when
`t + 2` is a power of two (`2 ^ k` with `k ≥ 1`), so at `0`, `2`, `6`, `14`, … ([RuleSpace] §4). -/
theorem observedColumn_f22_eleven_eq_one_iff (t : ℕ) :
    observedColumn (finRule f22 hq22) (listSeed [1, 1]) 0 t = 1 ↔
      ∃ k, 1 ≤ k ∧ t + 2 = 2 ^ k := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hs : listSeed [1, 1] = Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1 := by
      simp [listSeed, Finset.sum_range_succ]
    have hx : SetExactly (listSeed [1, 1]) (fun i => i = 0 ∨ i = 1) := by
      rw [hs]
      exact ((setExactly_single 0).add (setExactly_single 1)).congr (fun i => by omega)
    constructor
    · intro _
      exact ⟨1, le_refl _, by norm_num⟩
    · intro _
      exact (hx 0).mpr (by omega)
  · have hk1 : 2 ^ Nat.log 2 (t + 1) ≤ t + 1 := Nat.pow_log_le_self 2 (by omega)
    have hk2 : t + 1 < 2 ^ (Nat.log 2 (t + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    generalize Nat.log 2 (t + 1) = k at hk1 hk2
    have hk : 1 ≤ k := by
      by_contra h
      have : k = 0 := by omega
      subst this
      norm_num at hk2
      omega
    have hpk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hkpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨r, hr⟩ : ∃ r, t = (2 ^ k - 1) + r := ⟨t + 1 - 2 ^ k, by omega⟩
    have hW := iterate_f22_listSeed_eleven k hk
    have hcol : observedColumn (finRule f22 hq22) (listSeed [1, 1]) 0 t =
        ((finRule f22 hq22)^[r] (Finsupp.single (1 - 2 ^ k) 1 + Finsupp.single (2 ^ k) 1)) 0 := by
      change ((finRule f22 hq22)^[t] _) 0 = _
      rw [hr, add_comm, Function.iterate_add_apply, hW]
    rw [hcol]
    have hc : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; ring
    by_cases hrk : r + 1 < 2 ^ k
    · have h0 : ((finRule f22 hq22)^[r]
          (Finsupp.single (1 - 2 ^ k) 1 + Finsupp.single (2 ^ k) 1)) 0 = 0 := by
        by_contra hne
        obtain ⟨i, hi, h1, h2⟩ := finRule_iterate_support f22 hq22 _ r 0 hne
        have := (((setExactly_single _).add (setExactly_single _)).ne_zero i).mp hi
        omega
      rw [h0]
      constructor
      · intro h
        exact absurd h (by decide)
      · rintro ⟨k', hk', h⟩
        have a1 : 2 ^ k < 2 ^ k' := by omega
        have a2 : 2 ^ k' < 2 ^ (k + 1) := by omega
        have b1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a1
        have b2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a2
        omega
    · have hrk' : r = 2 ^ k - 1 := by omega
      subst hrk'
      constructor
      · intro _
        exact ⟨k + 1, by omega, by omega⟩
      · intro _
        rcases Nat.eq_or_lt_of_le hk with h | h
        · subst h
          rw [show 2 ^ 1 - 1 = 1 by norm_num, Function.iterate_one]
          refine (((setExactly_single _).add (setExactly_single _)).finRule_f22 0).mpr ?_
          norm_num
        · have h4 := four_dvd_two_pow k (by omega)
          have h5 := four_le_two_pow k (by omega)
          rw [iterate_f22_two_pattern k (by omega) _ _ (by omega)]
          refine (((setExactly_pattern22 k _).add (setExactly_pattern22 k _)) 0).mpr ?_
          omega

/-! ## The seven seeds -/

private theorem not_eventuallyPeriodic_of_iterate (s₀ X : FiniteConfiguration) (T : ℕ)
    (h : (finRule f22 hq22)^[T] s₀ = X)
    (hX : ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f22 hq22) X 0)) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f22 hq22) s₀ 0) := by
  intro hEP
  apply hX
  rw [← h, observedColumn_iterate_add]
  exact (eventuallyPeriodic_add_iff _ T).mpr hEP

private theorem finRule_listSeed_one_one_one :
    finRule f22 hq22 (listSeed [1, 1, 1]) = Finsupp.single (-1) 1 + Finsupp.single 3 1 := by
  have hs : listSeed [1, 1, 1] = Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1 +
      Finsupp.single 2 1 := by
    simp [listSeed, Finset.sum_range_succ]
  have hx : SetExactly (listSeed [1, 1, 1]) (fun i => 0 ≤ i ∧ i ≤ 2) := by
    rw [hs]
    exact (((setExactly_single 0).add (setExactly_single 1)).add (setExactly_single 2)).congr
      (fun i => by omega)
  have := finRule_f22_eq_ends_of_prop _ 0 2 _ hx (by norm_num) (fun i hi => by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun i h1 h2 => by omega)
    (fun i h1 h2 h3 => by omega)
  rw [this]
  norm_num

private theorem finRule_listSeed_11011 :
    finRule f22 hq22 (listSeed [1, 1, 0, 1, 1]) = Finsupp.single (-1) 1 + Finsupp.single 5 1 := by
  have hs : listSeed [1, 1, 0, 1, 1] = Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1 +
      Finsupp.single 3 1 + Finsupp.single 4 1 := by
    simp [listSeed, Finset.sum_range_succ]
  have hx : SetExactly (listSeed [1, 1, 0, 1, 1]) (fun i => i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4) := by
    rw [hs]
    exact ((((setExactly_single 0).add (setExactly_single 1)).add (setExactly_single 3)).add
      (setExactly_single 4)).congr (fun i => by omega)
  have := finRule_f22_eq_ends_of_prop _ 0 4 _ hx (by norm_num) (fun i hi => by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun i h1 h2 => by omega)
    (fun i h1 h2 h3 => by omega)
  rw [this]
  norm_num

private theorem finRule_listSeed_11111 :
    finRule f22 hq22 (listSeed [1, 1, 1, 1, 1]) = Finsupp.single (-1) 1 + Finsupp.single 5 1 := by
  have hs : listSeed [1, 1, 1, 1, 1] = Finsupp.single (0 : ℤ) 1 + Finsupp.single 1 1 +
      Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 4 1 := by
    simp [listSeed, Finset.sum_range_succ]
  have hx : SetExactly (listSeed [1, 1, 1, 1, 1]) (fun i => 0 ≤ i ∧ i ≤ 4) := by
    rw [hs]
    exact ((((setExactly_single 0).add (setExactly_single 1)).add (setExactly_single 2)).add
      (setExactly_single 3)).add (setExactly_single 4) |>.congr (fun i => by omega)
  have := finRule_f22_eq_ends_of_prop _ 0 4 _ hx (by norm_num) (fun i hi => by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (fun i h1 h2 => by omega)
    (fun i h1 h2 h3 => by omega)
  rw [this]
  norm_num

private theorem hres_two_neg_one (n : ℕ) (hn : 2 ≤ n) :
    ¬ (4 : ℤ) ∣ (2 ^ (2 - 1) * (2 ^ n - 1) - (-1)) := by
  have := four_dvd_two_pow n hn
  norm_num
  omega

private theorem hres_two_zero (n : ℕ) (hn : 2 ≤ n) :
    ¬ (4 : ℤ) ∣ (2 ^ (2 - 1) * (2 ^ n - 1) - 0) := by
  have := four_dvd_two_pow n hn
  norm_num
  omega

private theorem hres_three_neg_one (n : ℕ) (hn : 2 ≤ n) :
    ¬ (4 : ℤ) ∣ (2 ^ (3 - 1) * (2 ^ n - 1) - (-1)) := by
  have := four_dvd_two_pow n hn
  norm_num

/-- **Seven columns of rule `22` that are not eventually periodic**: from each of the seeds
`11`, `111`, `101`, `1001`, `10001`, `11011` and `11111`, read from cell `0`, the column at cell `0`
is not eventually periodic ([RuleSpace] §4). Each seed reaches, within one step, two cells of the
two-cell law, and the column has a one before every later split and zero runs of every length after
each return to two cells. -/
theorem not_eventuallyPeriodic_observedColumn_f22_twoCells :
    ∀ L ∈ ([[1, 1], [1, 1, 1], [1, 0, 1], [1, 0, 0, 1], [1, 0, 0, 0, 1], [1, 1, 0, 1, 1],
        [1, 1, 1, 1, 1]] : List (List (ZMod 2))),
      ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f22 hq22) (listSeed L) 0) := by
  intro L hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 : (finRule f22 hq22)^[1] (listSeed [1, 1]) =
        Finsupp.single (-1) 1 + Finsupp.single (-1 + 2 ^ 2 - ((1 : ℕ) : ℤ)) 1 := by
      rw [Function.iterate_one, finRule_listSeed_eleven]
      norm_num
    exact not_eventuallyPeriodic_of_iterate _ _ 1 h1
      (not_eventuallyPeriodic_column_twoCells 2 (le_refl _) 1 (by norm_num) (-1) (by norm_num)
        (by norm_num) (by norm_num) hres_two_neg_one)
  · have h1 : (finRule f22 hq22)^[1] (listSeed [1, 1, 1]) =
        Finsupp.single (-1) 1 + Finsupp.single (-1 + 2 ^ 2 - ((0 : ℕ) : ℤ)) 1 := by
      rw [Function.iterate_one, finRule_listSeed_one_one_one]
      norm_num
    exact not_eventuallyPeriodic_of_iterate _ _ 1 h1
      (not_eventuallyPeriodic_column_twoCells 2 (le_refl _) 0 (by norm_num) (-1) (by norm_num)
        (by norm_num) (by norm_num) hres_two_neg_one)
  · have h1 : (finRule f22 hq22)^[0] (listSeed [1, 0, 1]) =
        Finsupp.single 0 1 + Finsupp.single (0 + 2 ^ 2 - ((2 : ℕ) : ℤ)) 1 := by
      simp [listSeed, Finset.sum_range_succ]
    exact not_eventuallyPeriodic_of_iterate _ _ 0 h1
      (not_eventuallyPeriodic_column_twoCells 2 (le_refl _) 2 (by norm_num) 0 (by norm_num)
        (by norm_num) (by norm_num) hres_two_zero)
  · have h1 : (finRule f22 hq22)^[0] (listSeed [1, 0, 0, 1]) =
        Finsupp.single 0 1 + Finsupp.single (0 + 2 ^ 2 - ((1 : ℕ) : ℤ)) 1 := by
      simp [listSeed, Finset.sum_range_succ]
    exact not_eventuallyPeriodic_of_iterate _ _ 0 h1
      (not_eventuallyPeriodic_column_twoCells 2 (le_refl _) 1 (by norm_num) 0 (by norm_num)
        (by norm_num) (by norm_num) hres_two_zero)
  · have h1 : (finRule f22 hq22)^[0] (listSeed [1, 0, 0, 0, 1]) =
        Finsupp.single 0 1 + Finsupp.single (0 + 2 ^ 2 - ((0 : ℕ) : ℤ)) 1 := by
      simp [listSeed, Finset.sum_range_succ]
    exact not_eventuallyPeriodic_of_iterate _ _ 0 h1
      (not_eventuallyPeriodic_column_twoCells 2 (le_refl _) 0 (by norm_num) 0 (by norm_num)
        (by norm_num) (by norm_num) hres_two_zero)
  · have h1 : (finRule f22 hq22)^[1] (listSeed [1, 1, 0, 1, 1]) =
        Finsupp.single (-1) 1 + Finsupp.single (-1 + 2 ^ 3 - ((2 : ℕ) : ℤ)) 1 := by
      rw [Function.iterate_one, finRule_listSeed_11011]
      norm_num
    exact not_eventuallyPeriodic_of_iterate _ _ 1 h1
      (not_eventuallyPeriodic_column_twoCells 3 (by norm_num) 2 (by norm_num) (-1)
        (by norm_num) (by norm_num) (by norm_num) hres_three_neg_one)
  · have h1 : (finRule f22 hq22)^[1] (listSeed [1, 1, 1, 1, 1]) =
        Finsupp.single (-1) 1 + Finsupp.single (-1 + 2 ^ 3 - ((2 : ℕ) : ℤ)) 1 := by
      rw [Function.iterate_one, finRule_listSeed_11111]
      norm_num
    exact not_eventuallyPeriodic_of_iterate _ _ 1 h1
      (not_eventuallyPeriodic_column_twoCells 3 (by norm_num) 2 (by norm_num) (-1)
        (by norm_num) (by norm_num) (by norm_num) hres_three_neg_one)

end ECA

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f22_eq_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f22_eq_ends

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f22_eq_ends_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f22_eq_ends_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.pattern22_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.pattern22_apply

set_option linter.style.longLine false in
/-- info: 'ECA.finRule_f22_pattern22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f22_pattern22

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_single

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_finRule_add_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_finRule_add_of_separated

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_finRule_add_of_separated_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_finRule_add_of_separated_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_two_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_two_cells

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_two_cells_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_two_cells_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_two_cells_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_two_cells_pow

set_option linter.style.longLine false in
/-- info: 'ECA.iterate_f22_two_cells_pow_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_f22_two_cells_pow_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f22_eleven_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f22_eleven_eq_one_iff

set_option linter.style.longLine false in
/-- info: 'ECA.not_eventuallyPeriodic_observedColumn_f22_twoCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_eventuallyPeriodic_observedColumn_f22_twoCells

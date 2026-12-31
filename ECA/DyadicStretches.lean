module

public import ECA.SparseColumns
public import ECA.RationalRayRule90
public import ECA.MirrorColumns
public import ECA.ObservedColumnClasses
public import Batteries.Tactic.OpenPrivate
import all ECA.ParitySuffixObserver

/-!
# Every finite observer errs about `k` times before step `2^k` ([RuleSpace] §4)

A column of rule `90` from a finite state is zero on a stretch of about `2 ^ n` steps after each
step `2 ^ n`: E. Jen, *Aperiodicity in one-dimensional cellular automata*, Physica D 45 (1990)
3–18, shows it in the proof of its Proposition 2.
Here the second half of the block of steps after `2 ^ n` is also a copy of the block before it,
so a block that is clear stays clear, and a column that is not zero from some step on has a set
letter in every block.
A finite observer pumped on the zero stretch before that letter errs in every block.
The copied half-block and the bounds for an observer are this library's.

The same bounds, up to a constant, hold at the rules whose columns are rule `90`'s from some step:
rules `26`, `82`, `154`, `210` and `218`, unless the column is eventually periodic.

## Main results

* `le_observerErrors_of_dyadic_zero_stretches` — the bound for a word with a zero stretch after
  each power of two, each followed by a set letter.
* `observedColumn_f90_two_pow_add_eq_zero`, `observedColumn_f90_three_mul_two_pow_add` — the zero
  stretch and the copied half-block at rule `90`.
* `le_observerErrors_observedColumn_f90`, `le_observerErrors_observedColumn_f90_of_not_mirror` —
  every column of rule `90` from a finite state that is not zero from some step on.
* `LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors` — the rules holding
  a suffix of one parity.
* `eventuallyPeriodic_or_le_observerErrors_observedColumn` — rules `26`, `82`, `90`, `154`, `210`
  and `218`.
* `not_exists_le_observerErrors_observedColumn_f90_single_zero` — a guard: the eventually periodic
  alternative is needed.
-/

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

open private po_observedColumn_mirror from ECA.ParitySuffixObserver

/-! ## Zero stretches after the powers of two -/

/-- On a stretch of zeros at least as long as the number of states, followed by a set letter, the
observer errs. -/
private theorem ds_exists_error_of_zero_stretch {σ : Type*} [Fintype σ]
    (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (u : ℕ → ZMod 2) (a L : ℕ)
    (hcard : Fintype.card σ ≤ L) (hzero : ∀ j, j < L → u (a + j) = 0) (hlast : u (a + L) ≠ 0) :
    ∃ e, a ≤ e ∧ e ≤ a + L ∧ o (observerState δ q u e) ≠ u e := by
  set g : σ → σ := fun p => δ p 0 with hg
  set p₀ := observerState δ q u a with hp₀
  have hrun : ∀ j, j ≤ L → observerState δ q u (a + j) = g^[j] p₀ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ← ih (by omega), ← add_assoc]
      change δ (observerState δ q u (a + j)) (u (a + j)) = _
      rw [hzero j (by omega)]
  obtain ⟨j', hj', hrep⟩ : ∃ j', j' < L ∧ g^[j'] p₀ = g^[L] p₀ := by
    obtain ⟨b, c, hbc, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun b : Fin (Fintype.card σ + 1) => g^[b] p₀) (by simp)
    have key : ∀ b c : ℕ, b < c → c ≤ Fintype.card σ → g^[b] p₀ = g^[c] p₀ →
        ∃ j', j' < L ∧ g^[j'] p₀ = g^[L] p₀ := by
      intro b c hbc hc e
      refine ⟨L - c + b, by omega, ?_⟩
      rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega)]
    have hne : (b : ℕ) ≠ c := fun h => hbc (Fin.ext h)
    have hb := b.isLt
    have hc := c.isLt
    rcases hne.lt_or_gt with h | h
    · exact key b c h (by omega) e
    · exact key c b h (by omega) e.symm
  by_cases ho : o (g^[L] p₀) = 0
  · refine ⟨a + L, by omega, le_rfl, ?_⟩
    rw [hrun L le_rfl, ho]
    exact hlast.symm
  · refine ⟨a + j', by omega, by omega, ?_⟩
    rw [hrun j' hj'.le, hrep, hzero j' hj']
    exact ho

/-- **Zero stretches after the powers of two cost a logarithm** ([RuleSpace] §4): if a word is zero
on the first `2 ^ n - W` letters from `2 ^ n` and has a set letter in the block `[2^n, 2^(n+1))`,
for every `n` with `card σ + W ≤ 2 ^ n`, then an observer on the set of states `σ` errs at least
`k - ⌈log₂ (card σ + W)⌉` times before step `2 ^ k`. -/
theorem le_observerErrors_of_dyadic_zero_stretches {σ : Type*} [Fintype σ]
    (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (u : ℕ → ZMod 2) (W : ℕ)
    (hzero : ∀ n r : ℕ, Fintype.card σ + W ≤ 2 ^ n → r + W < 2 ^ n → u (2 ^ n + r) = 0)
    (hone : ∀ n : ℕ, Fintype.card σ + W ≤ 2 ^ n → ∃ r, r < 2 ^ n ∧ u (2 ^ n + r) ≠ 0) (k : ℕ) :
    k ≤ observerErrors δ o q u (2 ^ k) + Nat.clog 2 (Fintype.card σ + W) := by
  classical
  set c₀ := Nat.clog 2 (Fintype.card σ + W) with hc₀
  have herr : ∀ m ∈ Finset.Ioc c₀ k, ∃ a, 2 ^ (m - 1) ≤ a ∧ a < 2 ^ m ∧
      o (observerState δ q u a) ≠ u a := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have hcard : Fintype.card σ + W ≤ 2 ^ n :=
      (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_right two_pos (by omega))
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hex := hone n hcard
    set L := Nat.find hex with hL
    have hspec : L < 2 ^ n ∧ u (2 ^ n + L) ≠ 0 := Nat.find_spec hex
    have hmin : ∀ j, j < L → u (2 ^ n + j) = 0 := by
      intro j hj
      by_contra h
      exact Nat.find_min hex hj ⟨by omega, h⟩
    have hlong : Fintype.card σ ≤ L := by
      have : ¬ L + W < 2 ^ n := fun h => hspec.2 (hzero n L hcard h)
      omega
    obtain ⟨e, he1, he2, he3⟩ :=
      ds_exists_error_of_zero_stretch δ o q u (2 ^ n) L hlong hmin hspec.2
    have := hspec.1
    exact ⟨e, he1, by omega, he3⟩
  choose! e he1 he2 he3 using herr
  have hcard : (Finset.Ioc c₀ k).card ≤ observerErrors δ o q u (2 ^ k) := by
    refine Finset.card_le_card_of_injOn e (fun m hm => ?_) fun m hm m' hm' h => ?_
    · have hm' := Finset.mem_Ioc.1 hm
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2
        ((he2 m hm).trans_le (Nat.pow_le_pow_right two_pos hm'.2)), he3 m hm⟩
    · by_contra hne
      have key : ∀ m ∈ Finset.Ioc c₀ k, ∀ m' ∈ Finset.Ioc c₀ k, m < m' → e m < e m' := by
        intro m hm m' hm' hlt
        exact (he2 m hm).trans_le
          ((Nat.pow_le_pow_right two_pos (by omega)).trans (he1 m' hm'))
      rcases Ne.lt_or_gt hne with hlt | hlt
      · exact absurd h (key m hm m' hm' hlt).ne
      · exact absurd h (key m' hm' m hm hlt).ne'
  rw [Nat.card_Ioc] at hcard
  omega

/-! ## Rule `90` -/

/-- A cell farther than `t` from every set cell is clear at step `t`. -/
private theorem ds_iterate_eq_zero_of_far (f : LocalRule) (hq : f 0 0 0 = 0)
    (s : FiniteConfiguration) (t : ℕ) (i : ℤ) (h : ∀ j ∈ s.support, (t : ℤ) < |i - j|) :
    ((finRule f hq)^[t] s) i = 0 := by
  induction t generalizing i with
  | zero =>
    by_contra hne
    have := h i (Finsupp.mem_support_iff.2 hne)
    simp at this
  | succ t ih =>
    rw [Function.iterate_succ_apply', finRule_apply]
    have key : ∀ i' : ℤ, (i' - i).natAbs ≤ 1 → ((finRule f hq)^[t] s) i' = 0 := by
      intro i' hi'
      refine ih i' fun j hj => ?_
      have := h j hj
      rw [Int.abs_eq_natAbs] at this ⊢
      omega
    rw [key (i - 1) (by omega), key i (by omega), key (i + 1) (by omega), hq]

/-- **The zero stretch of a column of rule `90`** ([RuleSpace] §4): from a finite state with its
set cells within `W` of the cell `i`, the column at `i` is `0` at the steps `2 ^ n + r` with
`r + W < 2 ^ n`.
The zero stretches are Jen's (Physica D 45 (1990) 3–18, proof of Proposition 2). -/
theorem observedColumn_f90_two_pow_add_eq_zero (s : FiniteConfiguration) (i : ℤ) (W n r : ℕ)
    (hW : ∀ j ∈ s.support, (i - j).natAbs ≤ W) (hr : r + W < 2 ^ n) :
    observedColumn (finRule f90 hq90) s i (2 ^ n + r) = 0 := by
  have hpow : ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) := by push_cast; rfl
  change ((finRule f90 hq90)^[2 ^ n + r] s) i = 0
  rw [f90_iterate_two_pow_add n r s i, ds_iterate_eq_zero_of_far f90 hq90 s r (i - 2 ^ n),
    ds_iterate_eq_zero_of_far f90 hq90 s r (i + 2 ^ n), add_zero]
  all_goals
    intro j hj
    have := hW j hj
    rw [Int.abs_eq_natAbs, hpow]
    omega

/-- The hypotheses of `observedColumn_f90_two_pow_add_eq_zero` are met together. -/
theorem observedColumn_f90_two_pow_add_eq_zero_nonvacuous :
    (∀ j ∈ (Finsupp.single (0 : ℤ) (1 : ZMod 2)).support, ((1 : ℤ) - j).natAbs ≤ 1) ∧
      0 + 1 < 2 ^ 1 := by
  refine ⟨fun j hj => ?_, by norm_num⟩
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hj
  subst hj
  simp

/-- **The second half of a block of steps is the block before** ([RuleSpace] §4): from a finite
state with its set cells within `W < 2 ^ n` of the cell `i`, the column of rule `90` at `i` reads at
the steps `3 * 2 ^ n + r` what it reads at the steps `2 ^ n + r`, for `r < 2 ^ n`. -/
theorem observedColumn_f90_three_mul_two_pow_add (s : FiniteConfiguration) (i : ℤ) (W n r : ℕ)
    (hW : ∀ j ∈ s.support, (i - j).natAbs ≤ W) (hn : W < 2 ^ n) (hr : r < 2 ^ n) :
    observedColumn (finRule f90 hq90) s i (3 * 2 ^ n + r)
      = observedColumn (finRule f90 hq90) s i (2 ^ n + r) := by
  have hpow : ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) := by push_cast; rfl
  have hpow' : ((2 : ℤ) ^ (n + 1)) = ((2 ^ n : ℕ) : ℤ) + ((2 ^ n : ℕ) : ℤ) := by
    rw [pow_succ, hpow]; ring
  have e : 3 * 2 ^ n + r = 2 ^ (n + 1) + (2 ^ n + r) := by rw [pow_succ]; omega
  change ((finRule f90 hq90)^[3 * 2 ^ n + r] s) i = ((finRule f90 hq90)^[2 ^ n + r] s) i
  rw [e, f90_iterate_two_pow_add (n + 1) (2 ^ n + r) s i,
    f90_iterate_two_pow_add n r s (i - 2 ^ (n + 1)),
    f90_iterate_two_pow_add n r s (i + 2 ^ (n + 1)),
    f90_iterate_two_pow_add n r s i,
    ds_iterate_eq_zero_of_far f90 hq90 s r (i - 2 ^ (n + 1) - 2 ^ n),
    ds_iterate_eq_zero_of_far f90 hq90 s r (i + 2 ^ (n + 1) + 2 ^ n), zero_add, add_zero,
    show i - 2 ^ (n + 1) + 2 ^ n = i - 2 ^ n by rw [pow_succ]; ring,
    show i + 2 ^ (n + 1) - 2 ^ n = i + 2 ^ n by rw [pow_succ]; ring]
  all_goals
    intro j hj
    have := hW j hj
    rw [Int.abs_eq_natAbs, hpow', hpow]
    omega

/-- The hypotheses of `observedColumn_f90_three_mul_two_pow_add` are met together. -/
theorem observedColumn_f90_three_mul_two_pow_add_nonvacuous :
    (∀ j ∈ (Finsupp.single (0 : ℤ) (1 : ZMod 2)).support, ((1 : ℤ) - j).natAbs ≤ 1) ∧
      1 < 2 ^ 1 ∧ 0 < 2 ^ 1 :=
  ⟨observedColumn_f90_two_pow_add_eq_zero_nonvacuous.1, by norm_num, by norm_num⟩

/-- A block of steps that is clear stays clear. -/
private theorem ds_eq_zero_of_block_eq_zero (s : FiniteConfiguration) (i : ℤ) (W n : ℕ)
    (hW : ∀ j ∈ s.support, (i - j).natAbs ≤ W) (hn : W < 2 ^ n)
    (hblock : ∀ r, r < 2 ^ n → observedColumn (finRule f90 hq90) s i (2 ^ n + r) = 0) (t : ℕ)
    (ht : 2 ^ n ≤ t) : observedColumn (finRule f90 hq90) s i t = 0 := by
  have main : ∀ m, n ≤ m → ∀ r, r < 2 ^ m →
      observedColumn (finRule f90 hq90) s i (2 ^ m + r) = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hblock
    | succ m hm ih =>
      intro r hr
      have hWm : W < 2 ^ m := hn.trans_le (Nat.pow_le_pow_right two_pos hm)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      by_cases h : r < 2 ^ m
      · exact observedColumn_f90_two_pow_add_eq_zero s i W (m + 1) r hW (by omega)
      · obtain ⟨r', rfl⟩ : ∃ r', r = 2 ^ m + r' := ⟨r - 2 ^ m, by omega⟩
        rw [show 2 ^ (m + 1) + (2 ^ m + r') = 3 * 2 ^ m + r' by omega,
          observedColumn_f90_three_mul_two_pow_add s i W m r' hW hWm (by omega)]
        exact ih r' (by omega)
  have h0 : t ≠ 0 := by
    have := Nat.one_le_two_pow (n := n)
    omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self one_lt_two t
  have h3 : n ≤ Nat.log 2 t := Nat.le_log_of_pow_le one_lt_two ht
  rw [pow_succ] at h2
  have := main (Nat.log 2 t) h3 (t - 2 ^ Nat.log 2 t) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

/-- **Every finite observer errs about `k` times in the first `2 ^ k` letters of a column of rule
`90`** ([RuleSpace] §4): from a finite state with its set cells within `W` of the cell `i`, whose
column at `i` is not zero from some step on, an observer on the set of states `σ` errs at least
`k - ⌈log₂ (card σ + W)⌉` times before step `2 ^ k`.
The zero stretches are Jen's (Physica D 45 (1990) 3–18, proof of Proposition 2); the copied
half-block and the bound are this library's. -/
theorem le_observerErrors_observedColumn_f90 {σ : Type*} [Fintype σ]
    (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (s : FiniteConfiguration) (i : ℤ) (W : ℕ)
    (hW : ∀ j ∈ s.support, (i - j).natAbs ≤ W)
    (hne : ∀ N : ℕ, ∃ t, N ≤ t ∧ observedColumn (finRule f90 hq90) s i t ≠ 0) (k : ℕ) :
    k ≤ observerErrors δ o q (observedColumn (finRule f90 hq90) s i) (2 ^ k)
      + Nat.clog 2 (Fintype.card σ + W) := by
  refine le_observerErrors_of_dyadic_zero_stretches δ o q _ W
    (fun n r _ hr => observedColumn_f90_two_pow_add_eq_zero s i W n r hW hr) (fun n hn => ?_) k
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.2 ⟨q⟩
  by_contra hcon
  obtain ⟨t, ht, hft⟩ := hne (2 ^ n)
  refine hft (ds_eq_zero_of_block_eq_zero s i W n hW (by omega) (fun r hr => ?_) t ht)
  by_contra h
  exact hcon ⟨r, hr, h⟩

/-- The hypotheses of `le_observerErrors_observedColumn_f90` are met together, at the column of
rule `90` beside one cell. -/
theorem le_observerErrors_observedColumn_f90_nonvacuous :
    (∀ j ∈ (Finsupp.single (0 : ℤ) (1 : ZMod 2)).support, ((1 : ℤ) - j).natAbs ≤ 1) ∧
      ∀ N : ℕ, ∃ t, N ≤ t ∧
        observedColumn (finRule f90 hq90) (Finsupp.single 0 1) 1 t ≠ 0 := by
  refine ⟨observedColumn_f90_two_pow_add_eq_zero_nonvacuous.1, fun N => ?_⟩
  have := Nat.lt_two_pow_self (n := N + 1)
  refine ⟨2 ^ (N + 1) - 1, by omega, ?_⟩
  exact (observedColumn_f90_single_one_ne_zero_iff _).2 ⟨N + 1, N.succ_pos, by omega⟩

/-- The hypotheses of `le_observerErrors_of_dyadic_zero_stretches` are met together, by the column
of rule `90` beside one cell, at an observer with one state and `W = 1`. -/
theorem le_observerErrors_of_dyadic_zero_stretches_nonvacuous :
    (∀ n r : ℕ, Fintype.card Unit + 1 ≤ 2 ^ n → r + 1 < 2 ^ n →
        observedColumn (finRule f90 hq90) (Finsupp.single 0 1) 1 (2 ^ n + r) = 0) ∧
      ∀ n : ℕ, Fintype.card Unit + 1 ≤ 2 ^ n → ∃ r, r < 2 ^ n ∧
        observedColumn (finRule f90 hq90) (Finsupp.single 0 1) 1 (2 ^ n + r) ≠ 0 := by
  refine ⟨fun n r _ hr => observedColumn_f90_two_pow_add_eq_zero _ 1 1 n r
    observedColumn_f90_two_pow_add_eq_zero_nonvacuous.1 hr, fun n _ => ?_⟩
  have := Nat.one_le_two_pow (n := n)
  refine ⟨2 ^ n - 1, by omega, ?_⟩
  refine (observedColumn_f90_single_one_ne_zero_iff _).2 ⟨n + 1, n.succ_pos, ?_⟩
  rw [pow_succ]
  omega

/-- **A column of rule `90` at a cell about which the state is not mirror symmetric**
([RuleSpace] §4): an observer on the set of states `σ` errs at least `k - ⌈log₂ (card σ + W)⌉`
times before step `2 ^ k`. -/
theorem le_observerErrors_observedColumn_f90_of_not_mirror {σ : Type*} [Fintype σ]
    (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (s : FiniteConfiguration) (i : ℤ) (W : ℕ)
    (hW : ∀ j ∈ s.support, (i - j).natAbs ≤ W)
    (hs : ¬ ∀ d : ℤ, s (i + d) = s (i - d)) (k : ℕ) :
    k ≤ observerErrors δ o q (observedColumn (finRule f90 hq90) s i) (2 ^ k)
      + Nat.clog 2 (Fintype.card σ + W) := by
  refine le_observerErrors_observedColumn_f90 δ o q s i W hW (fun N => ?_) k
  by_contra hcon
  have h0 : ∀ t, N ≤ t → observedColumn (finRule f90 hq90) s i t = 0 := by
    intro t ht
    by_contra h
    exact hcon ⟨t, ht, h⟩
  refine hs ((eventuallyPeriodic_observedColumn_f90_iff s i).1 ⟨1, N, one_pos, fun u hu => ?_⟩)
  rw [h0 (u + 1) (by omega), h0 u hu]

/-- The hypotheses of `le_observerErrors_observedColumn_f90_of_not_mirror` are met together. -/
theorem le_observerErrors_observedColumn_f90_of_not_mirror_nonvacuous :
    (∀ j ∈ (Finsupp.single (0 : ℤ) (1 : ZMod 2)).support, ((1 : ℤ) - j).natAbs ≤ 1) ∧
      ¬ ∀ d : ℤ, (Finsupp.single (0 : ℤ) (1 : ZMod 2)) (1 + d)
        = (Finsupp.single (0 : ℤ) (1 : ZMod 2)) (1 - d) := by
  refine ⟨observedColumn_f90_two_pow_add_eq_zero_nonvacuous.1, fun h => ?_⟩
  have := h 1
  simp at this

/-! ## Rules whose columns are rule `90`'s from some step -/

/-- An observer at the tail of a word, started in the state it has reached, errs no more often than
the observer at the word. -/
private theorem ds_observerErrors_tail_le {σ : Type*} (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2)
    (q : σ) (u v : ℕ → ZMod 2) (N T : ℕ) (h : ∀ t, u (N + t) = v t) :
    observerErrors δ o (observerState δ q u N) v T ≤ observerErrors δ o q u (N + T) := by
  have hst : ∀ t, observerState δ q u (N + t) = observerState δ (observerState δ q u N) v t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change δ (observerState δ q u (N + t)) (u (N + t))
        = δ (observerState δ (observerState δ q u N) v t) (v t)
      rw [ih, h t]
  refine Finset.card_le_card_of_injOn (fun t => N + t) (fun t ht => ?_)
    (fun a _ b _ e => by simpa using e)
  have ht' := Finset.mem_filter.1 ht
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
  · have := Finset.mem_range.1 ht'.1
    change N + t < N + T
    omega
  · rw [hst, h t]
    exact ht'.2

/-- **A rule with a held suffix of one parity** ([RuleSpace] §4): where the rule agrees with rule
`90` off adjacent cells, a column from a finite state is zero from some step on, or every observer
on a set of states `σ` errs at least `k - ⌈log₂ (card σ + c)⌉ - c` times before step `2 ^ k`, the
constant `c` depending on the rule, the state and the cell alone.
From some step on the column is a column of rule `90`, whose zero stretches are Jen's (Physica D 45
(1990) 3–18, proof of Proposition 2); the bound is this library's. -/
theorem LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors
    {f : LocalRule} {hq : f 0 0 0 = 0} (hs : f.EventuallyOneParitySuffix hq)
    (h : AgreesOffAdjacent f) (x : FiniteConfiguration) (i : ℤ) :
    (∃ N : ℕ, ∀ t, N ≤ t → observedColumn (finRule f hq) x i t = 0) ∨
      ∃ c : ℕ, ∀ (σ : Type*) [Fintype σ] (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (k : ℕ),
        k ≤ observerErrors δ o q (observedColumn (finRule f hq) x i) (2 ^ k)
          + Nat.clog 2 (Fintype.card σ + c) + c := by
  obtain ⟨n, p, hone, hheld⟩ := hs x
  set s := ((finRule f hq)^[n] x).filter (fun i => p ≤ i) with hsdef
  set m₀ := (p - i).toNat with hm₀
  set s' := (finRule f90 hq90)^[m₀] s with hs'
  set N := n + m₀ with hN
  have e : ∀ t, observedColumn (finRule f hq) x i (N + t)
      = observedColumn (finRule f90 hq90) s' i t := by
    intro t
    have e' : (finRule f hq)^[n + (t + m₀)] x i = (finRule f90 hq90)^[t + m₀] s i := by
      rw [hheld (t + m₀) i (by omega),
        FiniteConfiguration.OneParity.iterate_eq_f90 f h s hone (t + m₀)]
    change (finRule f hq)^[N + t] x i = (finRule f90 hq90)^[t] s' i
    rw [show N + t = n + (t + m₀) by omega, e', hs', ← Function.iterate_add_apply]
  by_cases hz : ∃ M : ℕ, ∀ t, M ≤ t → observedColumn (finRule f90 hq90) s' i t = 0
  · obtain ⟨M, hM⟩ := hz
    refine Or.inl ⟨N + M, fun t ht => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, t = N + d := ⟨t - N, by omega⟩
    rw [e]
    exact hM d (by omega)
  · have hne : ∀ M : ℕ, ∃ t, M ≤ t ∧ observedColumn (finRule f90 hq90) s' i t ≠ 0 := by
      intro M
      by_contra hcon
      refine hz ⟨M, fun t ht => ?_⟩
      by_contra h'
      exact hcon ⟨t, ht, h'⟩
    set W := s'.support.sup fun j => (i - j).natAbs with hWdef
    have hW : ∀ j ∈ s'.support, (i - j).natAbs ≤ W := fun j hj =>
      Finset.le_sup (f := fun j => (i - j).natAbs) hj
    refine Or.inr ⟨W + N, fun σ _ δ o q k => ?_⟩
    rcases lt_or_ge k N with hk | hk
    · omega
    · have hle : N + 2 ^ (k - N) ≤ 2 ^ k := by
        have h1 : 2 ^ k = 2 ^ (k - N) * 2 ^ N := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        have h2 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
        have h3 : 1 ≤ 2 ^ (k - N) := Nat.one_le_two_pow
        have h4 := Nat.mul_le_mul_left (2 ^ (k - N)) h2
        have h5 : N ≤ 2 ^ (k - N) * N := Nat.le_mul_of_pos_left _ h3
        rw [Nat.mul_add, Nat.mul_one] at h4
        omega
      have hmono : observerErrors δ o q (observedColumn (finRule f hq) x i) (N + 2 ^ (k - N))
          ≤ observerErrors δ o q (observedColumn (finRule f hq) x i) (2 ^ k) :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))
      have htail := ds_observerErrors_tail_le δ o q _ _ N (2 ^ (k - N)) e
      have hmain := le_observerErrors_observedColumn_f90 δ o
        (observerState δ q (observedColumn (finRule f hq) x i) N) s' i W hW hne (k - N)
      have hclog : Nat.clog 2 (Fintype.card σ + W) ≤ Nat.clog 2 (Fintype.card σ + (W + N)) :=
        Nat.clog_mono_right 2 (by omega)
      omega

/-- The two hypotheses of
`LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors` are met together, at
rule `26`. -/
theorem LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors_nonvacuous :
    LocalRule.EventuallyOneParitySuffix f26 hq26 ∧ AgreesOffAdjacent f26 :=
  LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le_nonvacuous

/-! ## Six rules -/

/-- A word that is zero from some step on is eventually periodic. -/
private theorem ds_eventuallyPeriodic_of_eventually_zero {u : ℕ → ZMod 2}
    (h : ∃ N : ℕ, ∀ t, N ≤ t → u t = 0) : DrivenColumns.EventuallyPeriodic u := by
  obtain ⟨N, hN⟩ := h
  exact ⟨1, N, one_pos, fun t ht => by rw [hN (t + 1) (by omega), hN t ht]⟩

/-- A column of rule `90` from a finite state is eventually periodic, or costs every finite observer
the logarithm of the time. -/
private theorem ds_f90 (x : FiniteConfiguration) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f90 hq90) x i) ∨
      ∃ c : ℕ, ∀ (σ : Type*) [Fintype σ] (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (k : ℕ),
        k ≤ observerErrors δ o q (observedColumn (finRule f90 hq90) x i) (2 ^ k)
          + Nat.clog 2 (Fintype.card σ + c) + c := by
  by_cases hz : ∃ N : ℕ, ∀ t, N ≤ t → observedColumn (finRule f90 hq90) x i t = 0
  · exact Or.inl (ds_eventuallyPeriodic_of_eventually_zero hz)
  · have hne : ∀ M : ℕ, ∃ t, M ≤ t ∧ observedColumn (finRule f90 hq90) x i t ≠ 0 := by
      intro M
      by_contra hcon
      refine hz ⟨M, fun t ht => ?_⟩
      by_contra h'
      exact hcon ⟨t, ht, h'⟩
    refine Or.inr ⟨x.support.sup fun j => (i - j).natAbs, fun σ _ δ o q k => ?_⟩
    exact (le_observerErrors_observedColumn_f90 δ o q x i _
      (fun j hj => Finset.le_sup (f := fun j => (i - j).natAbs) hj) hne k).trans
      (Nat.le_add_right _ _)

/-- A column of a rule holding a suffix of one parity, agreeing with rule `90` off adjacent cells,
is eventually periodic, or costs every finite observer the logarithm of the time. -/
private theorem ds_suffix {f : LocalRule} {hq : f 0 0 0 = 0} (hs : f.EventuallyOneParitySuffix hq)
    (h : AgreesOffAdjacent f) (x : FiniteConfiguration) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) x i) ∨
      ∃ c : ℕ, ∀ (σ : Type*) [Fintype σ] (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (k : ℕ),
        k ≤ observerErrors δ o q (observedColumn (finRule f hq) x i) (2 ^ k)
          + Nat.clog 2 (Fintype.card σ + c) + c :=
  (hs.eventually_zero_or_le_observerErrors h x i).imp_left ds_eventuallyPeriodic_of_eventually_zero

/-- **Rules `26`, `82`, `90`, `154`, `210` and `218`** ([RuleSpace] §4): a column from a finite
state is eventually periodic, or every observer on a set of states `σ` errs at least
`k - ⌈log₂ (card σ + c)⌉ - c` times before step `2 ^ k`, the constant `c` depending on the rule,
the state and the cell alone.
The columns are read from columns of rule `90`, whose zero stretches are Jen's (Physica D 45 (1990)
3–18, proof of Proposition 2); the bound is this library's. -/
theorem eventuallyPeriodic_or_le_observerErrors_observedColumn (f : LocalRule)
    (hq : f 0 0 0 = 0)
    (hf : f = f26 ∨ f = f82 ∨ f = f90 ∨ f = f154 ∨ f = f210 ∨ f = f218)
    (x : FiniteConfiguration) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f hq) x i) ∨
      ∃ c : ℕ, ∀ (σ : Type*) [Fintype σ] (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (k : ℕ),
        k ≤ observerErrors δ o q (observedColumn (finRule f hq) x i) (2 ^ k)
          + Nat.clog 2 (Fintype.card σ + c) + c := by
  have h26 : LocalRule.EventuallyOneParitySuffix f26 hq26 :=
    reachesSpaced_f26.eventuallyOneParitySuffix spacedHeld_f26
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ds_suffix h26 agreesOffAdjacent_f26 x i
  · have hm : (f82 : LocalRule) = mirrorRule f26 := f82_eq_mirror_f26
    revert hq
    rw [hm]
    intro hq
    rw [po_observedColumn_mirror f26 hq26]
    exact ds_suffix h26 agreesOffAdjacent_f26 _ _
  · exact ds_f90 x i
  · exact ds_suffix eventuallyOneParitySuffix_f154 agreesOffAdjacent_f154 x i
  · have hm : f210 = mirrorRule f154 := by
      funext a b c
      revert a b c
      unfold f210 LocalRule.mirrorRule f154
      decide
    revert hq
    rw [hm]
    intro hq
    rw [po_observedColumn_mirror f154 hq154]
    exact ds_suffix eventuallyOneParitySuffix_f154 agreesOffAdjacent_f154 _ _
  · rcases iterate_f218_eq_f90_or_eventuallyPeriodic x with h | h
    · have e : observedColumn (finRule f218 hq) x i = observedColumn (finRule f90 hq90) x i := by
        funext t
        exact DFunLike.congr_fun (h t) i
      rw [e]
      exact ds_f90 x i
    · exact Or.inl (h i)

/-- The hypotheses of `eventuallyPeriodic_or_le_observerErrors_observedColumn` are met together, at
rule `90`. -/
theorem eventuallyPeriodic_or_le_observerErrors_observedColumn_nonvacuous :
    f90 0 0 0 = 0 ∧
      (f90 = f26 ∨ f90 = f82 ∨ f90 = f90 ∨ f90 = f154 ∨ f90 = f210 ∨ f90 = f218) :=
  ⟨hq90, Or.inr (Or.inr (Or.inl rfl))⟩

/-- **The eventually periodic alternative is needed** ([RuleSpace] §4): at the column of rule `90`
through the single set cell no constant gives the bound, the observer that always predicts `0`
erring at most once. -/
theorem not_exists_le_observerErrors_observedColumn_f90_single_zero :
    ¬ ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (δ : σ → ZMod 2 → σ) (o : σ → ZMod 2) (q : σ) (k : ℕ),
      k ≤ observerErrors δ o q (observedColumn (finRule f90 hq90) (Finsupp.single 0 1) 0) (2 ^ k)
        + Nat.clog 2 (Fintype.card σ + c) + c := by
  rintro ⟨c, hc⟩
  set k := c + Nat.clog 2 (1 + c) + 2 with hk
  have h := hc Unit (fun _ _ => ()) (fun _ => 0) () k
  rw [Fintype.card_unit] at h
  have herr : observerErrors (fun (_ : Unit) (_ : ZMod 2) => ()) (fun _ => 0) ()
      (observedColumn (finRule f90 hq90) (Finsupp.single 0 1) 0) (2 ^ k) ≤ 1 := by
    refine le_trans (le_of_eq ?_)
      ((card_observedColumn_f90_ne_zero_le (Finsupp.single 0 1) 0 k).trans (le_of_eq ?_))
    · exact congrArg Finset.card (Finset.filter_congr fun _ _ => ne_comm)
    · rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton]
      simp
  omega

/-! ## Axiom guards -/

set_option linter.style.longLine false in
/-- info: 'ECA.le_observerErrors_of_dyadic_zero_stretches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.le_observerErrors_of_dyadic_zero_stretches

set_option linter.style.longLine false in
/-- info: 'ECA.le_observerErrors_of_dyadic_zero_stretches_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.le_observerErrors_of_dyadic_zero_stretches_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f90_two_pow_add_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f90_two_pow_add_eq_zero

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f90_two_pow_add_eq_zero_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f90_two_pow_add_eq_zero_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f90_three_mul_two_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f90_three_mul_two_pow_add

set_option linter.style.longLine false in
/-- info: 'ECA.observedColumn_f90_three_mul_two_pow_add_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.observedColumn_f90_three_mul_two_pow_add_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.le_observerErrors_observedColumn_f90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.le_observerErrors_observedColumn_f90

set_option linter.style.longLine false in
/-- info: 'ECA.le_observerErrors_observedColumn_f90_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.le_observerErrors_observedColumn_f90_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.le_observerErrors_observedColumn_f90_of_not_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.le_observerErrors_observedColumn_f90_of_not_mirror

set_option linter.style.longLine false in
/-- info: 'ECA.le_observerErrors_observedColumn_f90_of_not_mirror_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.le_observerErrors_observedColumn_f90_of_not_mirror_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors

set_option linter.style.longLine false in
/-- info: 'ECA.LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_or_le_observerErrors_observedColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_or_le_observerErrors_observedColumn

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_or_le_observerErrors_observedColumn_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_or_le_observerErrors_observedColumn_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.not_exists_le_observerErrors_observedColumn_f90_single_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_exists_le_observerErrors_observedColumn_f90_single_zero

end ECA

module

public import ECA.FiniteObserver
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination

/-!
# An observer at a word with few factors ([RuleSpace] §4)

A word with at most `P` factors of length `n` is predicted by an observer with at most `n * P`
states that makes at most `log₂ P` errors in every block of `n` letters: it remembers what it has
read of the present block and predicts the letter by which the most factors go on. A column of an
additive elementary rule from a finite state has at most `C * n` factors of length `n`, so the two
together bound the errors at such a column.

## Main results

* `exists_observerErrors_le_of_factors` — the observer at a word with few factors.
* `exists_ncard_factors_observedColumn_additive_le` — a column of an additive elementary rule has
  at most linearly many factors.
* `exists_observerErrors_observedColumn_additive_le` — the two together.
-/

@[expose] public section

namespace ECA

open LocalRule

/-! ## The observer of a word with few factors -/

/-- **An observer at a word with few factors** ([RuleSpace] §4): with at most `P` factors of
length `n` some observer with at most `n * P` states has, at every time `t`, at most
`(t / n + 1) * log₂ P` errors. -/
theorem exists_observerErrors_le_of_factors {α : Type*} [DecidableEq α] {s : ℕ → α} {n P : ℕ}
    (hn : 0 < n)
    (hfin : {v : Fin n → α | ∃ i, ∀ m : Fin n, v m = s (i + m)}.Finite)
    (hP : {v : Fin n → α | ∃ i, ∀ m : Fin n, v m = s (i + m)}.ncard ≤ P) :
    ∃ k, k ≤ n * P ∧ ∃ (δ : Fin k → α → Fin k) (o : Fin k → α) (q : Fin k),
      ∀ t, observerErrors δ o q s t ≤ (t / n + 1) * Nat.log 2 P := by
  classical
  set F := hfin.toFinset with hF
  have hFP : F.card ≤ P := by
    rwa [hF, ← Set.ncard_eq_toFinset_card _ hfin]
  -- the factor of length `n` that starts block `b`
  set blk : ℕ → Fin n → α := fun b m => s (b * n + m) with hblk
  have hmem : ∀ b, blk b ∈ F := fun b => by
    rw [hF, Set.Finite.mem_toFinset]
    exact ⟨b * n, fun _ => rfl⟩
  -- what has been read of block `b` after `m` letters
  set rd : ℕ → ℕ → List α := fun b m => (List.range m).map fun j => s (b * n + j) with hrd
  have hrd_succ : ∀ b m, rd b (m + 1) = rd b m ++ [s (b * n + m)] := fun b m => by
    simp [hrd, List.range_succ]
  have hrd_len : ∀ b m, (rd b m).length = m := fun b m => by simp [hrd]
  have hrd_take : ∀ b m, m ≤ n → rd b m = (List.ofFn (blk b)).take m := fun b m hm => by
    refine List.ext_getElem (by simp [hrd_len, hm]) fun j h1 h2 => ?_
    simp [hrd, hblk]
  set Q : Finset (List α) :=
    (Finset.range n).biUnion fun l => F.image fun v => (List.ofFn v).take l with hQ
  have hQlen : ∀ u ∈ Q, u.length < n := by
    intro u hu
    rw [hQ, Finset.mem_biUnion] at hu
    obtain ⟨l, hl, hu⟩ := hu
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range] at hl
    rw [List.length_take, List.length_ofFn]
    omega
  have hQmem : ∀ b m, m < n → rd b m ∈ Q := fun b m hm => by
    rw [hQ, Finset.mem_biUnion]
    exact ⟨m, Finset.mem_range.2 hm,
      Finset.mem_image.2 ⟨blk b, hmem b, (hrd_take b m hm.le).symm⟩⟩
  have hnil : [] ∈ Q := hQmem 0 0 hn
  have hQcard : Q.card ≤ n * P := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun l _ => Finset.card_image_le.trans hFP).trans ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- the number of factors that go on from `u`
  set N : List α → ℕ := fun u => (F.filter fun v => u <+: List.ofFn v).card with hN
  have hguess : ∀ u : List α, ∃ a : α, ∀ b : α, N (u ++ [b]) ≤ N (u ++ [a]) := by
    intro u
    set L : Finset α :=
      F.biUnion fun v => ((List.ofFn v)[u.length]?).toFinset with hL
    have hzero : ∀ b, b ∉ L → N (u ++ [b]) = 0 := by
      intro b hb
      rw [hN]
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v hv h => hb ?_)
      rw [hL, Finset.mem_biUnion]
      refine ⟨v, hv, ?_⟩
      rw [Option.mem_toFinset]
      obtain ⟨w, hw⟩ := h
      rw [← hw]
      simp
    by_cases hne : L.Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image L (fun a => N (u ++ [a])) hne
      refine ⟨a, fun b => ?_⟩
      by_cases hb : b ∈ L
      · exact ha b hb
      · rw [hzero b hb]
        exact Nat.zero_le _
    · exact ⟨s 0, fun b => by
        rw [hzero b fun h => hne ⟨b, h⟩]
        exact Nat.zero_le _⟩
  choose guess hmax using hguess
  -- the observer
  set e := Q.equivFin with he
  set δ : Fin Q.card → α → Fin Q.card := fun x a =>
    if h : (e.symm x).val ++ [a] ∈ Q then e ⟨_, h⟩ else e ⟨[], hnil⟩ with hδ
  set o : Fin Q.card → α := fun x => guess (e.symm x).val with ho
  set q : Fin Q.card := e ⟨[], hnil⟩ with hq
  have hδin : ∀ x a, (e.symm x).val ++ [a] ∈ Q → (e.symm (δ x a)).val = (e.symm x).val ++ [a] :=
    fun x a h => by simp only [hδ, dite_eq_left h, Equiv.symm_apply_apply]
  have hδout : ∀ x a, (e.symm x).val ++ [a] ∉ Q → (e.symm (δ x a)).val = [] :=
    fun x a h => by simp only [hδ, dite_eq_right h, hq, Equiv.symm_apply_apply]
  have hstate : ∀ t, (e.symm (observerState δ q s t)).val = rd (t / n) (t % n) := by
    intro t
    induction t with
    | zero => simp [observerState, hq, hrd]
    | succ t ih =>
      have hdm := Nat.div_add_mod' t n
      have hlt := Nat.mod_lt t hn
      have happ : (e.symm (observerState δ q s t)).val ++ [s t] = rd (t / n) (t % n + 1) := by
        rw [ih, hrd_succ, hdm]
      change (e.symm (δ (observerState δ q s t) (s t))).val = _
      by_cases h : t % n + 1 < n
      · have e1 : (t + 1) / n = t / n ∧ (t + 1) % n = t % n + 1 := by
          rw [Nat.div_mod_unique hn, Nat.mul_comm n]
          omega
        have hQ1 : (e.symm (observerState δ q s t)).val ++ [s t] ∈ Q := by
          rw [happ]
          exact hQmem _ _ h
        rw [e1.1, e1.2, ← happ]
        exact hδin _ _ hQ1
      · have e1 : (t + 1) / n = t / n + 1 ∧ (t + 1) % n = 0 := by
          rw [Nat.div_mod_unique hn, Nat.mul_comm n, Nat.add_mul, one_mul]
          omega
        have hQ1 : (e.symm (observerState δ q s t)).val ++ [s t] ∉ Q := fun hm => by
          have := hQlen _ hm
          rw [happ, hrd_len] at this
          omega
        rw [e1.2, hδout _ _ hQ1]
        rfl
  refine ⟨Q.card, hQcard, δ, o, q, fun t => ?_⟩
  set E := observerErrors δ o q s with hE
  have hEsucc : ∀ i, E (i + 1) = E i + if o (observerState δ q s i) ≠ s i then 1 else 0 := by
    intro i
    simp only [hE, observerErrors, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  have hEmono : Monotone E := monotone_nat_of_le_succ fun i => by
    rw [hEsucc]
    exact Nat.le_add_right _ _
  -- the factors left are at least halved by an error
  have hpos : ∀ b m, m ≤ n → 0 < N (rd b m) := fun b m hm => by
    refine Finset.card_pos.2 ⟨blk b, Finset.mem_filter.2 ⟨hmem b, ?_⟩⟩
    rw [hrd_take b m hm]
    exact List.take_prefix _ _
  have hNmono : ∀ (u : List α) (a : α), N (u ++ [a]) ≤ N u := fun u a =>
    Finset.card_le_card fun v hv => by
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, (List.prefix_append u [a]).trans hv.2⟩
  have hhalf : ∀ (u : List α) (a : α), guess u ≠ a → 2 * N (u ++ [a]) ≤ N u := by
    intro u a hne
    have hsum : N (u ++ [a]) + N (u ++ [guess u]) ≤ N u := by
      simp only [hN]
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card (Finset.union_subset ?_ ?_) <;> intro v hv <;>
          rw [Finset.mem_filter] at hv ⊢ <;>
          exact ⟨hv.1, (List.prefix_append u _).trans hv.2⟩
      · refine Finset.disjoint_filter.2 fun v _ h1 h2 => hne ?_
        rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
        · have := h3.eq_of_length (by simp)
          exact (List.cons_eq_cons.1 (List.append_cancel_left this)).1.symm
        · have := h3.eq_of_length (by simp)
          exact (List.cons_eq_cons.1 (List.append_cancel_left this)).1
    have := hmax u a
    omega
  have hblock : ∀ b m, m ≤ n → E (b * n) ≤ E (b * n + m) ∧
      2 ^ (E (b * n + m) - E (b * n)) * N (rd b m) ≤ N (rd b 0) := by
    intro b m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      obtain ⟨hle, hpow⟩ := ih (by omega)
      have hdm : (b * n + m) / n = b ∧ (b * n + m) % n = m := by
        rw [Nat.div_mod_unique hn, Nat.mul_comm n]
        omega
      have hst : o (observerState δ q s (b * n + m)) = guess (rd b m) := by
        simp only [ho]
        rw [hstate, hdm.1, hdm.2]
      refine ⟨hEmono (by omega), ?_⟩
      rw [show b * n + (m + 1) = b * n + m + 1 by omega, hEsucc, hst, hrd_succ]
      split_ifs with h
      · have h2 := hhalf (rd b m) (s (b * n + m)) h
        rw [show E (b * n + m) + 1 - E (b * n) = E (b * n + m) - E (b * n) + 1 by omega,
          pow_succ, mul_assoc]
        exact (Nat.mul_le_mul_left _ h2).trans hpow
      · rw [add_zero]
        exact (Nat.mul_le_mul_left _ (hNmono _ _)).trans hpow
  have hper : ∀ b, E ((b + 1) * n) ≤ E (b * n) + Nat.log 2 P := by
    intro b
    obtain ⟨hle, hpow⟩ := hblock b n le_rfl
    have h0 : N (rd b 0) ≤ P := (Finset.card_filter_le _ _).trans hFP
    have h2 : 2 ^ (E (b * n + n) - E (b * n)) ≤ P :=
      (Nat.le_mul_of_pos_right _ (hpos b n le_rfl)).trans (hpow.trans h0)
    have := Nat.le_log_of_pow_le one_lt_two h2
    rw [Nat.add_mul, one_mul]
    omega
  have hall : ∀ b, E (b * n) ≤ b * Nat.log 2 P := by
    intro b
    induction b with
    | zero => simp [hE, observerErrors]
    | succ b ih =>
      refine (hper b).trans ?_
      rw [Nat.add_mul b 1 (Nat.log 2 P), one_mul]
      exact Nat.add_le_add_right ih _
  refine (hEmono ?_).trans (hall (t / n + 1))
  have := Nat.lt_div_mul_add (a := t) hn
  rw [Nat.add_mul, one_mul]
  omega

/-! ## The columns of the additive rules -/

/-- `2 ^ k` steps of an additive rule read the cells at distance `2 ^ k`. -/
private theorem fc_iterate_two_pow (f : LocalRule) (hq : f 0 0 0 = 0) (p q r : ZMod 2)
    (hf : ∀ a b c, f a b c = p * a + q * b + r * c) (k : ℕ) (x : FiniteConfiguration) (i : ℤ) :
    (finRule f hq)^[2 ^ k] x i = p * x (i - 2 ^ k) + q * x i + r * x (i + 2 ^ k) := by
  induction k generalizing x i with
  | zero => simp [finRule_apply, hf]
  | succ k ih =>
    have h2 : ∀ a : ZMod 2, a * a = a := by decide
    have h0 : (2 : ZMod 2) = 0 := rfl
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply, ih, ih, ih, ih,
      show i - (2 : ℤ) ^ (k + 1) = i - 2 ^ k - 2 ^ k by ring,
      show i + (2 : ℤ) ^ (k + 1) = i + 2 ^ k + 2 ^ k by ring,
      sub_add_cancel, add_sub_cancel_right]
    linear_combination
      (x (i - 2 ^ k - 2 ^ k) * h2 p) + (x i * h2 q) + (x (i + 2 ^ k + 2 ^ k) * h2 r)
        + (p * q * x (i - 2 ^ k) + p * r * x i + q * r * x (i + 2 ^ k)) * h0

/-- The light cone of a rule of radius one. -/
private theorem fc_cone (f : LocalRule) (hq : f 0 0 0 = 0) (m : ℕ) (y z : FiniteConfiguration)
    (i : ℤ) (h : ∀ j, i - m ≤ j → j ≤ i + m → y j = z j) :
    (finRule f hq)^[m] y i = (finRule f hq)^[m] z i := by
  induction m generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finRule_apply, finRule_apply,
      ih (i - 1) fun j a b => h j (by omega) (by omega),
      ih i fun j a b => h j (by omega) (by omega),
      ih (i + 1) fun j a b => h j (by omega) (by omega)]

/-- **A column of an additive elementary rule has at most linearly many factors**
([RuleSpace] §4), from any finite state and at any cell. -/
theorem exists_ncard_factors_observedColumn_additive_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hadd : ∃ p q r : ZMod 2, ∀ a b c, f a b c = p * a + q * b + r * c)
    (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n →
      {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
        v m = observedColumn (LocalRule.finRule f hq) x i (j + m)}.ncard ≤ C * n := by
  obtain ⟨p, q, r, hf⟩ := hadd
  set U := finRule f hq with hU
  -- every cell of the start and the observed cell are within `M` of `0`
  obtain ⟨M, hMi, hMx⟩ : ∃ M : ℕ, i.natAbs ≤ M ∧ ∀ a ∈ x.support, a.natAbs ≤ M :=
    ⟨max i.natAbs (x.support.sup Int.natAbs), le_max_left _ _, fun a ha =>
      (Finset.le_sup (f := Int.natAbs) ha).trans (le_max_right _ _)⟩
  refine ⟨1024 + 2 ^ M, by positivity, fun n hn => ?_⟩
  set s := observedColumn U x i with hs
  set fac : ℕ → Fin n → ZMod 2 := fun t m => s (t + m) with hfac
  have hset : {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n, v m = s (j + m)}
      = Set.range fac := by
    ext v
    exact ⟨fun ⟨j, h⟩ => ⟨j, funext fun m => (h m).symm⟩,
      fun ⟨j, h⟩ => ⟨j, fun m => (congrFun h m).symm⟩⟩
  rw [hset]
  rcases lt_or_ge n M with hnM | hnM
  · have h1 : (Set.range fac).ncard ≤ 2 ^ n := by
      refine (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    calc (Set.range fac).ncard ≤ 2 ^ n := h1
      _ ≤ 2 ^ M := Nat.pow_le_pow_right two_pos hnM.le
      _ ≤ (1024 + 2 ^ M) * n :=
        (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hn)
  obtain ⟨k, hnk, hk⟩ : ∃ k, n ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * n := by
    refine ⟨Nat.clog 2 n, Nat.le_pow_clog one_lt_two n, ?_⟩
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hn.ne') with h | h
    · simp [← h]
    · have h1 := Nat.pow_pred_clog_lt_self 2 h
      have h2 : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h2, pow_succ]
      omega
  set P := 2 ^ k with hP
  have hPpos : 0 < P := by positivity
  have hPZ : ((2 : ℤ) ^ k) = (P : ℤ) := by rw [hP]; push_cast; ring
  -- the row of the single cell at step `t`, and the row of `x` at step `P * t`
  set c : ℕ → ℤ → ZMod 2 := fun t m => U^[t] (Finsupp.single 0 1) m with hc
  set T : ℕ → ℤ → ZMod 2 := fun t y => if (P : ℤ) ∣ y then c t (y / P) else 0 with hT
  have hcstep : ∀ t m, c (t + 1) m = p * c t (m - 1) + q * c t m + r * c t (m + 1) := by
    intro t m
    simp only [hc]
    rw [Function.iterate_succ_apply', hU, finRule_apply, hf]
  have hTstep : ∀ t y, T (t + 1) y = p * T t (y - P) + q * T t y + r * T t (y + P) := by
    intro t y
    have h1 : (P : ℤ) ∣ y - P ↔ (P : ℤ) ∣ y := dvd_sub_left dvd_rfl
    have h2 : (P : ℤ) ∣ y + P ↔ (P : ℤ) ∣ y := dvd_add_left dvd_rfl
    have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hPpos.ne'
    simp only [hT, h1, h2]
    split_ifs with h
    · rw [Int.sub_ediv_of_dvd _ dvd_rfl, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hP0]
      exact hcstep _ _
    · simp
  have hrow : ∀ t y, U^[P * t] x y = ∑ a ∈ x.support, x a * T t (y - a) := by
    intro t
    induction t with
    | zero =>
      intro y
      have h1 : ∀ a ∈ x.support, x a * T 0 (y - a) = if y = a then x a else 0 := by
        intro a _
        have h2 : T 0 (y - a) = if y = a then 1 else 0 := by
          simp only [hT, hc, Function.iterate_zero, id_eq]
          by_cases h : y = a
          · simp [h]
          rw [ite_eq_right h]
          split_ifs with hd
          · rw [Finsupp.single_eq_of_ne]
            intro h0
            have h3 := Int.ediv_mul_cancel hd
            rw [h0, zero_mul] at h3
            omega
          · rfl
        rw [h2, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · simpa using h
    | succ t ih =>
      intro y
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, hP, hU,
        fc_iterate_two_pow f hq p q r hf, ← hU, ← hP, hPZ, ih, ih, ih, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hTstep, show y - (P : ℤ) - a = y - a - P by ring,
        show y + (P : ℤ) - a = y - a + P by ring]
      ring
  -- the factors of length `P`
  set big : ℕ → Fin P → ZMod 2 := fun t l => s (t + l) with hbig
  set key : ℕ → Fin P × (Finset.Icc (-4 : ℤ) 4 → ZMod 2) := fun t =>
    (⟨t % P, Nat.mod_lt _ hPpos⟩, fun m => c (t / P) m) with hkey
  have hdet : ∀ t t', key t = key t' → big t = big t' := by
    intro t t' h
    simp only [hkey, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨hmod, hcc⟩ := h
    funext l
    have hjP := Nat.mod_lt t hPpos
    have hl := l.isLt
    have key' : ∀ u : ℕ, s (u + l) = U^[u % P + l] (U^[P * (u / P)] x) i := by
      intro u
      rw [← Function.iterate_add_apply]
      have h : u % P + l + P * (u / P) = u + l := by
        rw [Nat.add_right_comm, Nat.mod_add_div]
      rw [h]
      rfl
    change s (t + l) = s (t' + l)
    rw [key' t, key' t', hmod]
    refine fc_cone f hq _ _ _ i fun y h1 h2 => ?_
    rw [hrow, hrow]
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    simp only [hT]
    split_ifs with hd
    · have haM := hMx a ha
      have hm : (y - a) / (P : ℤ) ∈ Finset.Icc (-4 : ℤ) 4 := by
        have h3 := Int.ediv_mul_cancel hd
        have hP' : (0 : ℤ) < P := by exact_mod_cast hPpos
        have hMP : M ≤ P := hnM.trans hnk
        have hj' : t' % P < P := Nat.mod_lt _ hPpos
        have hlo : -4 * (P : ℤ) ≤ y - a := by omega
        have hhi : y - a ≤ 4 * (P : ℤ) := by omega
        rw [Finset.mem_Icc]
        exact ⟨le_of_mul_le_mul_right (by rw [h3]; exact hlo) hP',
          le_of_mul_le_mul_right (by rw [h3]; exact hhi) hP'⟩
      exact congrFun hcc ⟨_, hm⟩
    · rfl
  have hbigcard : (Set.range big).ncard ≤ P * 512 := by
    have hchoose : ∀ v : Set.range big, ∃ t, big t = v.val := fun v => v.property
    choose τ hτ using hchoose
    have hinj : Function.Injective fun v => key (τ v) := fun v w h =>
      Subtype.ext (by rw [← hτ v, ← hτ w]; exact hdet _ _ h)
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_coe_set_eq] at this
    refine this.trans_eq ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      ZMod.card, Fintype.card_coe]
    rfl
  have hsub : Set.range fac
      ⊆ (fun v : Fin P → ZMod 2 => fun m : Fin n => v (Fin.castLE hnk m)) '' Set.range big := by
    rintro _ ⟨t, rfl⟩
    exact ⟨big t, ⟨t, rfl⟩, rfl⟩
  calc (Set.range fac).ncard ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.range big).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ P * 512 := hbigcard
    _ ≤ 2 * n * 512 := Nat.mul_le_mul_right _ hk
    _ = 1024 * n := by ring
    _ ≤ (1024 + 2 ^ M) * n := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- **An observer at a column of an additive elementary rule** ([RuleSpace] §4): for every `n`
some observer with at most `C * n ^ 2` states has, at every time `t`, at most
`(t / n + 1) * log₂ (C * n)` errors. -/
theorem exists_observerErrors_observedColumn_additive_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hadd : ∃ p q r : ZMod 2, ∀ a b c, f a b c = p * a + q * b + r * c)
    (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n → ∃ k, k ≤ C * n ^ 2 ∧
      ∃ (δ : Fin k → ZMod 2 → Fin k) (o : Fin k → ZMod 2) (q : Fin k),
        ∀ t, observerErrors δ o q (observedColumn (LocalRule.finRule f hq) x i) t
          ≤ (t / n + 1) * Nat.log 2 (C * n) := by
  obtain ⟨C, hC, h⟩ := exists_ncard_factors_observedColumn_additive_le f hq hadd x i
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨k, hk, hobs⟩ := exists_observerErrors_le_of_factors hn (Set.toFinite _) (h n hn)
  exact ⟨k, hk.trans_eq (by ring), hobs⟩

end ECA

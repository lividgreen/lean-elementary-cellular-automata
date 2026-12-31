module

public import ECA.FactorCountObserver
public import ECA.Rule146AsRule18
public import ECA.Rule126Difference
public import ECA.ConservedCodeTransfer
public import ErgodicTheory.Rule18Lift
public import Batteries.Tactic.OpenPrivate
import all ECA.FactorCountObserver
import all ECA.ConservedCodeTransfer
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Columns of rules `18`, `146` and `126` with few factors ([RuleSpace] §4)

A column of rule `18`, `146` or `126` from a finite state has at most `C * n ^ 2` factors of length
`n`, so an observer's errors at it are as rare as wanted.

At rule `18` the number of kinks never rises and is at most one after finitely many steps, from
where the lift of the state runs as rule `90`. With at most one kink the state is its lift with one
clear cell taken out, so a window of the state is given by a window of the lift and the place of
that cell. A window of rule `90` is read, by the squaring identity, from a bounded number of cells
of the row of a single cell. Rule `146` runs as rule `18` once no three adjacent cells are set, and
one step of rule `102` carries rule `126` onto rule `18`.

## Main results

* `exists_ncard_factors_observedColumn_kink_le` — a column of rule `18`, `146` or `126` from a
  finite state has at most quadratically many factors.
* `exists_observerErrors_observedColumn_kink_le` — so more memory makes an observer's errors there
  as rare as wanted.
-/

@[expose] public section

namespace ECA

open LocalRule Rule18Kinks LocalRuleColumns

open private fc_iterate_two_pow fc_cone from ECA.FactorCountObserver

open private noThreeAdjacentOnes_iterate_f146 from ECA.ConservedCodeTransfer

/-! ## Counting through a key -/

/-- A map that factors through another takes at most as many values. -/
private theorem ko_ncard_range_le {α β γ : Type*} (g : α → β) (h : α → γ)
    (hg : (Set.range g).Finite) (hd : ∀ a a', g a = g a' → h a = h a') :
    (Set.range h).ncard ≤ (Set.range g).ncard := by
  set G : α → β × γ := fun a => (g a, h a) with hG
  have hinj : Set.InjOn Prod.fst (Set.range G) := by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ e
    exact Prod.ext e (hd _ _ e)
  have h1 : Prod.fst '' Set.range G = Set.range g := by
    rw [← Set.range_comp]
    rfl
  have h2 : Prod.snd '' Set.range G = Set.range h := by
    rw [← Set.range_comp]
    rfl
  have hfin : (Set.range G).Finite := Set.Finite.of_finite_image (h1 ▸ hg) hinj
  rw [← h2, ← h1, hinj.ncard_image]
  exact Set.ncard_image_le hfin

/-! ## Windows -/

/-- The cells of a finite state within `n` of the cell `i`. -/
private def ko_win (i : ℤ) (n : ℕ) (s : FiniteConfiguration) : Fin (2 * n + 1) → ZMod 2 :=
  fun m => s (i - n + m)

private theorem ko_win_eq {i : ℤ} {n : ℕ} {s t : FiniteConfiguration}
    (h : ko_win i n s = ko_win i n t) (c : ℤ) (h1 : i - n ≤ c) (h2 : c ≤ i + n) : s c = t c := by
  have := congrFun h ⟨(c - (i - n)).toNat, by omega⟩
  simp only [ko_win] at this
  rwa [show i - (n : ℤ) + ((c - (i - n)).toNat : ℕ) = c by omega] at this

/-- A column has at most as many factors of length `n` as the orbit has windows of radius `n`. -/
private theorem ko_column_le (f : LocalRule) (hq : f 0 0 0 = 0) (x : FiniteConfiguration)
    (i : ℤ) (n : ℕ) :
    {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
        v m = observedColumn (finRule f hq) x i (j + m)}.ncard
      ≤ (Set.range fun j => ko_win i n ((finRule f hq)^[j] x)).ncard := by
  have hset : {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
        v m = observedColumn (finRule f hq) x i (j + m)}
      = Set.range fun (j : ℕ) (m : Fin n) => observedColumn (finRule f hq) x i (j + m) := by
    ext v
    exact ⟨fun ⟨j, h⟩ => ⟨j, funext fun m => (h m).symm⟩,
      fun ⟨j, h⟩ => ⟨j, fun m => (congrFun h m).symm⟩⟩
  rw [hset]
  refine ko_ncard_range_le _ _ (Set.toFinite _) fun j j' h => ?_
  funext m
  have key : ∀ j : ℕ, observedColumn (finRule f hq) x i (j + m)
      = (finRule f hq)^[m] ((finRule f hq)^[j] x) i := fun j => by
    rw [← Function.iterate_add_apply, Nat.add_comm (m : ℕ)]
    rfl
  rw [key, key]
  have := m.isLt
  exact fc_cone f hq _ _ _ i fun c h1 h2 => ko_win_eq h c (by omega) (by omega)

/-! ## The windows of an additive rule far out -/

/-- With `P = 2 ^ k` beyond the reach of the state and of the cell `i`, the cells within `2 P` of
`i` at step `P * q + r`, `r < P`, are read from `r` and eleven cells of the row of a single cell at
step `q`. -/
private theorem ko_additive_window (f : LocalRule) (hq : f 0 0 0 = 0) (p q' s' : ZMod 2)
    (hf : ∀ a b c, f a b c = p * a + q' * b + s' * c) (x : FiniteConfiguration) (i : ℤ)
    (M k : ℕ) (hMi : i.natAbs ≤ M) (hMx : ∀ a ∈ x.support, a.natAbs ≤ M) (hMk : M ≤ 2 ^ k)
    (r t t' : ℕ) (hr : r < 2 ^ k)
    (hc : ∀ m ∈ Finset.Icc (-5 : ℤ) 5,
      (finRule f hq)^[t] (Finsupp.single 0 1) m = (finRule f hq)^[t'] (Finsupp.single 0 1) m)
    (y : ℤ) (hy1 : i - 2 * 2 ^ k ≤ y) (hy2 : y ≤ i + 2 * 2 ^ k) :
    (finRule f hq)^[r + 2 ^ k * t] x y = (finRule f hq)^[r + 2 ^ k * t'] x y := by
  set U := finRule f hq with hU
  set P := 2 ^ k with hP
  have hPpos : 0 < P := by positivity
  have hPZ : ((2 : ℤ) ^ k) = (P : ℤ) := by rw [hP]; push_cast; ring
  rw [hPZ] at hy1 hy2
  set c : ℕ → ℤ → ZMod 2 := fun t m => U^[t] (Finsupp.single 0 1) m with hcdef
  set T : ℕ → ℤ → ZMod 2 := fun t y => if (P : ℤ) ∣ y then c t (y / P) else 0 with hT
  have hcstep : ∀ t m, c (t + 1) m = p * c t (m - 1) + q' * c t m + s' * c t (m + 1) := by
    intro t m
    simp only [hcdef]
    rw [Function.iterate_succ_apply', hU, finRule_apply, hf]
  have hTstep : ∀ t y, T (t + 1) y = p * T t (y - P) + q' * T t y + s' * T t (y + P) := by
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
          simp only [hT, hcdef, Function.iterate_zero, id_eq]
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
        fc_iterate_two_pow f hq p q' s' hf, ← hU, ← hP, hPZ, ih, ih, ih, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hTstep, show y - (P : ℤ) - a = y - a - P by ring,
        show y + (P : ℤ) - a = y - a + P by ring]
      ring
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  refine fc_cone f hq _ _ _ y fun z h1 h2 => ?_
  rw [hrow, hrow]
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 1
  simp only [hT]
  split_ifs with hd
  · have haM := hMx a ha
    have hm : (z - a) / (P : ℤ) ∈ Finset.Icc (-5 : ℤ) 5 := by
      have h3 := Int.ediv_mul_cancel hd
      have hP' : (0 : ℤ) < P := by exact_mod_cast hPpos
      have hlo : -5 * (P : ℤ) ≤ z - a := by omega
      have hhi : z - a ≤ 5 * (P : ℤ) := by omega
      rw [Finset.mem_Icc]
      exact ⟨le_of_mul_le_mul_right (by rw [h3]; exact hlo) hP',
        le_of_mul_le_mul_right (by rw [h3]; exact hhi) hP'⟩
    exact hc _ hm
  · rfl

/-! ## The state as its lift with one cell taken out -/

/-- A state with at most one kink is, on any stretch of cells, its lift with the cell after some
`m` taken out. -/
private theorem ko_lift_one_kink (z : ℤ → ZMod 2) (hz : (Function.support z).Finite)
    (hk : kinks z ≤ 1) (lo hi : ℤ) (h : lo ≤ hi) :
    ∃ m, lo - 1 ≤ m ∧ m ≤ hi ∧
      ∀ j, lo ≤ j → j ≤ hi → z j = lift z (if j ≤ m then j else j + 1) := by
  classical
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hfin := kinkSet_finite hz
  have main : ∀ p : ℤ, (∀ i, kinksBelow z i = if p < i then 1 else 0) →
      ∀ j, z j = lift z (if j ≤ p then j else j + 1) := by
    intro p hp j
    have key : (∃ i, z i ≠ 0 ∧ i + (kinksBelow z i : ℤ) = if j ≤ p then j else j + 1) ↔
        z j ≠ 0 := by
      constructor
      · rintro ⟨i, hi, e⟩
        rw [hp] at e
        have : i = j := by split_ifs at e <;> omega
        exact this ▸ hi
      · intro hj
        refine ⟨j, hj, ?_⟩
        rw [hp]
        split_ifs <;> omega
    unfold Rule18Kinks.lift
    by_cases hj : z j = 0
    · rw [ite_eq_right fun h => key.1 h hj, hj]
    · rw [ite_eq_left (key.2 hj), one _ hj]
  rcases (kinkSet z).eq_empty_or_nonempty with he | ⟨p, hp⟩
  · refine ⟨hi, by omega, le_rfl, fun j _ hj => ?_⟩
    have hb : ∀ i, kinksBelow z i = 0 := fun i => by simp [kinksBelow, he]
    have hl : ∀ j, lift z j = z j := fun j => by
      have key : (∃ i, z i ≠ 0 ∧ i + (kinksBelow z i : ℤ) = j) ↔ z j ≠ 0 := by
        simp [hb]
      unfold Rule18Kinks.lift
      by_cases hj : z j = 0
      · rw [ite_eq_right fun h => key.1 h hj, hj]
      · rw [ite_eq_left (key.2 hj), one _ hj]
    rw [ite_eq_left hj, hl]
  · have hsingle : kinkSet z = {p} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun q hq =>
        (Set.ncard_le_one hfin).1 hk q hq p hp⟩
    have hb : ∀ i, kinksBelow z i = if p < i then 1 else 0 := fun i => by
      unfold kinksBelow
      rw [hsingle]
      split_ifs with h
      · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (Set.mem_Iio.2 h)),
          Set.ncard_singleton]
      · rw [Set.singleton_inter_eq_empty.2 (fun h' => h (Set.mem_Iio.1 h')), Set.ncard_empty]
    refine ⟨max (lo - 1) (min p hi), le_max_left _ _, by omega, fun j h1 h2 => ?_⟩
    have : j ≤ max (lo - 1) (min p hi) ↔ j ≤ p := by omega
    simp only [this]
    exact main p hb j

/-! ## Rule `18` -/

private theorem ko_coe_f18 (s : FiniteConfiguration) :
    ⇑(finRule f18 hq18 s) = step rule18 ⇑s := by
  funext i
  rw [finRule_apply]
  rfl

private theorem ko_coe_f18_iterate (s : FiniteConfiguration) (t : ℕ) :
    ⇑((finRule f18 hq18)^[t] s) = (step rule18)^[t] ⇑s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ko_coe_f18, ih]

/-- From some step on a finite state has at most one kink, and as many at every later step. -/
private theorem ko_kinks_settle (x : FiniteConfiguration) :
    ∃ T, ∀ t, kinks ⇑((finRule f18 hq18)^[t] ((finRule f18 hq18)^[T] x))
        = kinks ⇑((finRule f18 hq18)^[T] x) ∧ kinks ⇑((finRule f18 hq18)^[T] x) ≤ 1 := by
  set U := finRule f18 hq18 with hU
  set κ : ℕ → ℕ := fun t => kinks ⇑(U^[t] x) with hκ
  have hanti : Antitone κ := antitone_nat_of_succ_le fun t => by
    simp only [hκ]
    rw [Function.iterate_succ_apply', hU, ko_coe_f18]
    exact kinks_step_rule18_le _ (Finsupp.hasFiniteSupport _)
  obtain ⟨N, hN⟩ := jenAnnihilation ⇑x (Finsupp.hasFiniteSupport _)
  have hN' : κ N ≤ 1 := by
    simp only [hκ, hU, ko_coe_f18_iterate]
    exact hN
  obtain ⟨T, hT⟩ : ∃ T, κ T = sInf (Set.range κ) := Nat.sInf_mem (Set.range_nonempty κ)
  refine ⟨T, fun t => ⟨?_, ?_⟩⟩
  · have h1 : κ (t + T) ≤ κ T := hanti (Nat.le_add_left _ _)
    have h2 : κ T ≤ κ (t + T) := hT ▸ Nat.sInf_le ⟨_, rfl⟩
    have := le_antisymm h1 h2
    simpa only [hκ, Function.iterate_add_apply] using this
  · exact (hT ▸ Nat.sInf_le (⟨N, rfl⟩ : κ N ∈ Set.range κ) : κ T ≤ κ N).trans hN'

/-- **The windows of rule `18`** from a finite state: at most quadratically many of radius `n`. -/
private theorem ko_windows_f18 (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n →
      (Set.range fun j => ko_win i n ((finRule f18 hq18)^[j] x)).ncard ≤ C * n ^ 2 := by
  classical
  set U := finRule f18 hq18 with hU
  have hq90 : LocalRuleColumns.rule90 0 0 0 = 0 := rfl
  set V := finRule LocalRuleColumns.rule90 hq90 with hV
  obtain ⟨T, hT⟩ := ko_kinks_settle x
  rw [← hU] at hT
  set y := U^[T] x with hy
  -- the lift of the state at step `T`
  have hLfin : (Function.support (lift ⇑y)).Finite := by
    refine (y.support.image fun i => i + (kinksBelow ⇑y i : ℤ)).finite_toSet.subset fun j hj => ?_
    have : ∃ i, y i ≠ 0 ∧ i + (kinksBelow ⇑y i : ℤ) = j := by
      by_contra h
      exact hj (by unfold Rule18Kinks.lift; exact ite_eq_right h)
    obtain ⟨i, hi, e⟩ := this
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finsupp.mem_support_iff.2 hi, e⟩)
  set L : FiniteConfiguration := Finsupp.ofSupportFinite (lift ⇑y) hLfin with hL
  have hLcoe : ⇑L = lift ⇑y := rfl
  have hlift : ∀ t, lift ⇑(U^[t] y) = ⇑(V^[t] L) := by
    intro t
    induction t with
    | zero => exact hLcoe.symm
    | succ t ih =>
      have hk : kinks (step rule18 ⇑(U^[t] y)) = kinks ⇑(U^[t] y) := by
        rw [← ko_coe_f18, ← hU, ← Function.iterate_succ_apply' U]
        exact (hT (t + 1)).1.trans (hT t).1.symm
      rw [Function.iterate_succ_apply' U, Function.iterate_succ_apply' V, hU, ko_coe_f18, ← hU,
        liftConjugacy _ (Finsupp.hasFiniteSupport _) hk, ih]
      funext c
      rw [hV, finRule_apply]
      rfl
  obtain ⟨M, hMi, hMx⟩ : ∃ M : ℕ, i.natAbs ≤ M ∧ ∀ a ∈ L.support, a.natAbs ≤ M :=
    ⟨max i.natAbs (L.support.sup Int.natAbs), le_max_left _ _, fun a ha =>
      (Finset.le_sup (f := Int.natAbs) ha).trans (le_max_right _ _)⟩
  refine ⟨T + 16384 + 2 ^ (2 * M + 1), by positivity, fun n hn => ?_⟩
  set w : ℕ → Fin (2 * n + 1) → ZMod 2 := fun j => ko_win i n (U^[j] x) with hw
  have hn2 : 0 < n ^ 2 := by positivity
  rcases lt_or_ge n M with hnM | hnM
  · have h1 : (Set.range w).ncard ≤ 2 ^ (2 * n + 1) := by
      refine (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    calc (Set.range w).ncard ≤ 2 ^ (2 * n + 1) := h1
      _ ≤ 2 ^ (2 * M + 1) := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ (T + 16384 + 2 ^ (2 * M + 1)) * n ^ 2 :=
        (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hn2)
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
  -- the place of the cell taken out
  have hsplit : ∀ u, ∃ m, i - n - 1 ≤ m ∧ m ≤ i + n ∧ ∀ j, i - n ≤ j → j ≤ i + n →
      (U^[u] y) j = (V^[u] L) (if j ≤ m then j else j + 1) := fun u => by
    have := ko_lift_one_kink ⇑(U^[u] y) (Finsupp.hasFiniteSupport _)
      ((hT u).1.le.trans (hT u).2) (i - n) (i + n) (by omega)
    rwa [hlift] at this
  choose μ hμlo hμhi hμ using hsplit
  set key : ℕ → Fin P × (Finset.Icc (-5 : ℤ) 5 → ZMod 2) × Fin (2 * n + 2) := fun u =>
    (⟨u % P, Nat.mod_lt _ hPpos⟩, fun m => V^[u / P] (Finsupp.single 0 1) m,
      ⟨(μ u - (i - n - 1)).toNat, by have := hμlo u; have := hμhi u; omega⟩) with hkey
  have hdet : ∀ u u', key u = key u' → w (T + u) = w (T + u') := by
    intro u u' h
    simp only [hkey, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨hmod, hcc, hm⟩ := h
    have hμe : μ u = μ u' := by have := hμlo u; have := hμlo u'; omega
    funext l
    have hl := l.isLt
    have e : ∀ v : ℕ, w (T + v) l = (U^[v] y) (i - n + l) := fun v => by
      simp only [hw, ko_win, hy]
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [e, e, hμ u _ (by omega) (by omega), hμ u' _ (by omega) (by omega), ← hμe]
    set c : ℤ := if i - n + l ≤ μ u then i - n + l else i - n + l + 1 with hc
    have hc1 : i - n ≤ c := by rw [hc]; split_ifs <;> omega
    have hc2 : c ≤ i + n + 1 := by rw [hc]; split_ifs <;> omega
    have hnP : (n : ℤ) ≤ P := by exact_mod_cast hnk
    have hrep : ∀ v : ℕ, v = v % P + P * (v / P) := fun v => (Nat.mod_add_div v P).symm
    conv_lhs => rw [hrep u]
    conv_rhs => rw [hrep u', ← hmod]
    refine ko_additive_window LocalRuleColumns.rule90 hq90 1 0 1
      (fun a b c => by simp [LocalRuleColumns.rule90]) L i M k hMi hMx
      (hnM.trans hnk) (u % P) (u / P) (u' / P) (Nat.mod_lt _ hPpos)
      (fun m hm => congrFun hcc ⟨m, hm⟩) c (by rw [hPZ]; omega) (by rw [hPZ]; omega)
  have hlate : (Set.range fun u => w (T + u)).ncard ≤ P * (2048 * (2 * n + 2)) := by
    refine (ko_ncard_range_le key _ (Set.toFinite _) hdet).trans ?_
    refine (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    rfl
  have hsub : Set.range w ⊆ w '' Set.Iio T ∪ Set.range fun u => w (T + u) := by
    rintro _ ⟨j, rfl⟩
    rcases lt_or_ge j T with h | h
    · exact Or.inl ⟨j, h, rfl⟩
    · exact Or.inr ⟨j - T, congrArg w (Nat.add_sub_cancel' h)⟩
  have hearly : (w '' Set.Iio T).ncard ≤ T := by
    refine (Set.ncard_image_le (Set.finite_Iio T)).trans_eq ?_
    rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  calc (Set.range w).ncard
      ≤ (w '' Set.Iio T ∪ Set.range fun u => w (T + u)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (w '' Set.Iio T).ncard + (Set.range fun u => w (T + u)).ncard := Set.ncard_union_le _ _
    _ ≤ T + P * (2048 * (2 * n + 2)) := Nat.add_le_add hearly hlate
    _ ≤ T * n ^ 2 + 2 * n * (2048 * (4 * n)) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hn2)
        (Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (by omega)))
    _ = (T + 16384) * n ^ 2 := by ring
    _ ≤ (T + 16384 + 2 ^ (2 * M + 1)) * n ^ 2 := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-! ## Rules `146` and `126` -/

private theorem ko_windows_f146 (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n →
      (Set.range fun j => ko_win i n ((finRule f146 hq146)^[j] x)).ncard ≤ C * n ^ 2 := by
  set N := x.support.card with hN
  set y := (finRule f146 hq146)^[N] x with hy
  have hrun : ∀ t, (finRule f146 hq146)^[N + t] x = (finRule f18 hq18)^[t] y := fun t => by
    rw [Nat.add_comm, Function.iterate_add_apply, ← hy]
    exact iterate_f146_eq_f18_of_noThreeAdjacentOnes y (noThreeAdjacentOnes_iterate_f146 x) t
  obtain ⟨C, hC, h⟩ := ko_windows_f18 y i
  refine ⟨N + C, by omega, fun n hn => ?_⟩
  set w : ℕ → Fin (2 * n + 1) → ZMod 2 := fun j => ko_win i n ((finRule f146 hq146)^[j] x) with hw
  have hn2 : 0 < n ^ 2 := by positivity
  have hsub : Set.range w
      ⊆ w '' Set.Iio N ∪ Set.range fun t => ko_win i n ((finRule f18 hq18)^[t] y) := by
    rintro _ ⟨j, rfl⟩
    rcases lt_or_ge j N with hj | hj
    · exact Or.inl ⟨j, hj, rfl⟩
    · refine Or.inr ⟨j - N, ?_⟩
      simp only [hw, ← hrun, Nat.add_sub_cancel' hj]
  have hearly : (w '' Set.Iio N).ncard ≤ N := by
    refine (Set.ncard_image_le (Set.finite_Iio N)).trans_eq ?_
    rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  calc (Set.range w).ncard ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (w '' Set.Iio N).ncard
        + (Set.range fun t => ko_win i n ((finRule f18 hq18)^[t] y)).ncard :=
      Set.ncard_union_le _ _
    _ ≤ N * n ^ 2 + C * n ^ 2 :=
      Nat.add_le_add (hearly.trans (Nat.le_mul_of_pos_right _ hn2)) (h n hn)
    _ = (N + C) * n ^ 2 := by ring

private theorem ko_windows_f126 (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n →
      (Set.range fun j => ko_win i n ((finRule f126 hq126)^[j] x)).ncard ≤ C * n ^ 2 := by
  obtain ⟨C, hC, h⟩ := ko_windows_f18 (finRule f102 hq102 x) i
  refine ⟨C * 2, by omega, fun n hn => ?_⟩
  set z : ℕ → FiniteConfiguration := fun j => (finRule f126 hq126)^[j] x with hz
  set g : ℕ → (Fin (2 * n + 1) → ZMod 2) × ZMod 2 := fun j =>
    (ko_win i n ((finRule f18 hq18)^[j] (finRule f102 hq102 x)), z j (i - n)) with hg
  have himage : ∀ (j : ℕ) (c : ℤ),
      (finRule f18 hq18)^[j] (finRule f102 hq102 x) c = z j c + z j (c + 1) := fun j c => by
    rw [← (semiconj_f102_f126_f18.iterate_right j).eq x, finRule_apply]
    rfl
  have hdet : ∀ j j', g j = g j' → ko_win i n (z j) = ko_win i n (z j') := by
    intro j j' e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have key : ∀ m : ℕ, m ≤ 2 * n → z j (i - n + m) = z j' (i - n + m) := by
      intro m
      induction m with
      | zero => exact fun _ => by simpa [hg] using e2
      | succ m ih =>
        intro hm
        have h1 := ko_win_eq e1 (i - n + m) (by omega) (by omega)
        rw [himage, himage, ih (by omega)] at h1
        rw [Nat.cast_succ, ← add_assoc]
        exact add_left_cancel h1
    funext m
    exact key m (by have := m.isLt; omega)
  have hsub : Set.range g
      ⊆ (Set.range fun j => ko_win i n ((finRule f18 hq18)^[j] (finRule f102 hq102 x)))
        ×ˢ Set.univ := by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j, rfl⟩, Set.mem_univ _⟩
  calc (Set.range fun j => ko_win i n (z j)).ncard ≤ (Set.range g).ncard :=
        ko_ncard_range_le _ _ (Set.toFinite _) hdet
    _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = (Set.range fun j => ko_win i n ((finRule f18 hq18)^[j] (finRule f102 hq102 x))).ncard
        * 2 := by
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
    _ ≤ C * n ^ 2 * 2 := Nat.mul_le_mul_right _ (h n hn)
    _ = C * 2 * n ^ 2 := by ring

/-! ## The columns and the observer -/

/-- **A column of rule `18`, `146` or `126` has at most quadratically many factors**
([RuleSpace] §4), from any finite state and at any cell. -/
theorem exists_ncard_factors_observedColumn_kink_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f146 ∨ f = f126) (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n →
      {v : Fin n → ZMod 2 | ∃ j, ∀ m : Fin n,
        v m = observedColumn (LocalRule.finRule f hq) x i (j + m)}.ncard ≤ C * n ^ 2 := by
  have key : ∃ C, 0 < C ∧ ∀ n, 0 < n →
      (Set.range fun j => ko_win i n ((finRule f hq)^[j] x)).ncard ≤ C * n ^ 2 := by
    rcases hf with rfl | rfl | rfl
    · exact ko_windows_f18 x i
    · exact ko_windows_f146 x i
    · exact ko_windows_f126 x i
  obtain ⟨C, hC, h⟩ := key
  exact ⟨C, hC, fun n hn => (ko_column_le f hq x i n).trans (h n hn)⟩

/-- **An observer at a column of rule `18`, `146` or `126`** ([RuleSpace] §4): for every `n` some
observer with at most `C * n ^ 3` states has, at every time `t`, at most
`(t / n + 1) * log₂ (C * n ^ 2)` errors. -/
theorem exists_observerErrors_observedColumn_kink_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : f = f18 ∨ f = f146 ∨ f = f126) (x : FiniteConfiguration) (i : ℤ) :
    ∃ C, 0 < C ∧ ∀ n, 0 < n → ∃ k, k ≤ C * n ^ 3 ∧
      ∃ (δ : Fin k → ZMod 2 → Fin k) (o : Fin k → ZMod 2) (q : Fin k),
        ∀ t, observerErrors δ o q (observedColumn (LocalRule.finRule f hq) x i) t
          ≤ (t / n + 1) * Nat.log 2 (C * n ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_ncard_factors_observedColumn_kink_le f hq hf x i
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨k, hk, hobs⟩ := exists_observerErrors_le_of_factors hn (Set.toFinite _) (h n hn)
  exact ⟨k, hk.trans_eq (by ring), hobs⟩

end ECA

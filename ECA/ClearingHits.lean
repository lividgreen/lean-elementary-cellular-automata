module

public import ECA.HitErasure
public import ECA.WolframNumber
import ECA.AdditiveHits

/-!
# Rules that reach the clear state under rare flips
([RuleSpace] §6 Proposition 6.6)

A rule is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`. For the elementary rules below every finite start can be brought to the
clear state, and kept there, for every `g`. A rule that never increases the number of set cells is
a non-increasing rule.

* `exists_forall_reachesWithHits_zero_of_still` — the rules that never leave the interval of
  their cells
  (`f 0 0 1 = 0` and `f 1 0 0 = 0`); there are `32` of them by number (`card_still_rules`).
* `exists_forall_reachesWithHits_zero_of_card_le` — the non-increasing rules.
* `exists_forall_reachesWithHits_zero_ofWolfram` — by number, the two kinds together: the rules of
  the first and those below `170`, `184`, `204`, `226` or `240`; there are `56` of them
  (`card_clearing_rules`).
* `exists_reachesWithHits_common_ofWolfram` — any two finite starts are brought to one state at
  those rules and at the additive rules `60`, `90` and `102`; there are `59` numbers in all
  (`card_common_rules`).

Each flip used clears one set cell: the rightmost one for the first kind, which shortens the
interval holding the set cells, and any one for the second, which lowers their number.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## Clearing one cell after each block of steps -/

/-- A run that follows each step of `U` by a change `D` of at most one cell. -/
private theorem reachesWithHits_iterate_clearing {U D : FiniteConfiguration → FiniteConfiguration}
    (hD : ∀ w, (D w - w).support.card ≤ 1) (x : FiniteConfiguration) (k : ℕ) :
    ReachesWithHits U x k ((fun w => D (U w))^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ⟨_, ih, ?_⟩
    rw [Function.iterate_succ_apply']
    exact hD _

private theorem card_support_erase_sub_le (w : FiniteConfiguration) (c : ℤ) :
    (w.erase c - w).support.card ≤ 1 := by
  rw [Finsupp.erase_eq_sub_single, sub_sub_cancel_left, Finsupp.support_neg]
  exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

/-! ## The rules that never leave the interval of their cells -/

private theorem support_finRule_subset_Ico (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : f 0 0 1 = 0) (h100 : f 1 0 0 = 0) {a b : ℤ} {w : FiniteConfiguration}
    (hw : w.support ⊆ Finset.Ico a b) : (finRule f hq w).support ⊆ Finset.Ico a b := by
  have out : ∀ i : ℤ, i < a ∨ b ≤ i → w i = 0 := by
    intro i hi
    refine Finsupp.notMem_support_iff.1 fun hm => ?_
    have := Finset.mem_Ico.1 (hw hm)
    omega
  have key : ∀ c : ZMod 2, f c 0 0 = 0 ∧ f 0 0 c = 0 := by
    intro c
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
    · exact ⟨hq, hq⟩
    · exact ⟨h100, h001⟩
  intro i hi
  rw [Finsupp.mem_support_iff, LocalRule.finRule_apply] at hi
  rw [Finset.mem_Ico]
  by_contra hc
  rcases (by omega : i < a ∨ b ≤ i) with h | h
  · refine hi ?_
    rw [out (i - 1) (Or.inl (by omega)), out i (Or.inl h)]
    exact (key _).2
  · refine hi ?_
    rw [out i (Or.inr h), out (i + 1) (Or.inr (by omega))]
    exact (key _).1

private theorem support_iterate_finRule_subset_Ico (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : f 0 0 1 = 0) (h100 : f 1 0 0 = 0) {a b : ℤ} (g : ℕ) {w : FiniteConfiguration}
    (hw : w.support ⊆ Finset.Ico a b) : ((finRule f hq)^[g] w).support ⊆ Finset.Ico a b := by
  induction g with
  | zero => exact hw
  | succ g ih =>
    rw [Function.iterate_succ_apply']
    exact support_finRule_subset_Ico f hq h001 h100 ih

/-- **The rules that never leave the interval of their cells reach the clear state under a flip
after every `g`-th step**: if `0 0 1` and `1 0 0` give `0`, every finite start can be brought to
the clear state, and held there, at all numbers of blocks from some number on. -/
theorem exists_forall_reachesWithHits_zero_of_still (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : f 0 0 1 = 0) (h100 : f 1 0 0 = 0) (g : ℕ) (x : FiniteConfiguration) :
    ∃ K, ∀ k, K ≤ k → ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k 0 := by
  set N := x.support.sup Int.natAbs with hN
  have hx : x.support ⊆ Finset.Ico (-(N : ℤ)) (N + 1) := by
    intro i hi
    have : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hi
    exact Finset.mem_Ico.2 (by omega)
  let D : FiniteConfiguration → FiniteConfiguration := fun w =>
    if h : w.support.Nonempty then w.erase (w.support.max' h) else w
  have hD : ∀ w, (D w - w).support.card ≤ 1 := by
    intro w
    simp only [D]
    split_ifs with h
    · exact card_support_erase_sub_le _ _
    · simp
  have shrink : ∀ (b : ℤ) (w : FiniteConfiguration), w.support ⊆ Finset.Ico (-(N : ℤ)) b →
      (D w).support ⊆ Finset.Ico (-(N : ℤ)) (b - 1) := by
    intro b w hw i hi
    simp only [D] at hi
    split_ifs at hi with h
    · rw [Finsupp.support_erase, Finset.mem_erase] at hi
      have h1 := Finset.le_max' _ _ hi.2
      have h2 := Finset.mem_Ico.1 (hw (w.support.max'_mem h))
      have h3 := Finset.mem_Ico.1 (hw hi.2)
      have h4 := hi.1
      exact Finset.mem_Ico.2 (by omega)
    · exact absurd ⟨i, hi⟩ h
  set y := fun k => (fun w => D ((finRule f hq)^[g] w))^[k] x with hy
  have inside : ∀ k : ℕ, (y k).support ⊆ Finset.Ico (-(N : ℤ)) (N + 1 - k) := by
    intro k
    induction k with
    | zero => simpa [hy] using hx
    | succ k ih =>
      have e : y (k + 1) = D ((finRule f hq)^[g] (y k)) := by
        simp only [hy, Function.iterate_succ_apply']
      rw [e, show ((N : ℤ) + 1 - (k + 1 : ℕ)) = (N + 1 - k) - 1 by push_cast; ring]
      exact shrink _ _ (support_iterate_finRule_subset_Ico f hq h001 h100 g ih)
  refine ⟨2 * N + 1, fun k hk => ?_⟩
  have zero : y k = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have := Finset.mem_Ico.1 (inside k hi)
    omega
  exact zero ▸ reachesWithHits_iterate_clearing hD x k

/-- The hypotheses of `exists_forall_reachesWithHits_zero_of_still` hold together at a rule that
is not the zero rule, the majority of the three cells. -/
theorem exists_forall_reachesWithHits_zero_of_still_nonvacuous :
    ∃ f : LocalRule, f 0 0 0 = 0 ∧ f 0 0 1 = 0 ∧ f 1 0 0 = 0 ∧ ∃ a b c, f a b c = 1 :=
  ⟨LocalRule.ofWolfram 232, by decide +kernel, by decide +kernel, by decide +kernel, 1, 1, 1,
    by decide +kernel⟩

/-- **Exactly `32` of the elementary rules** give `0` at `0 0 0`, `0 0 1` and `1 0 0`. -/
theorem card_still_rules :
    (Finset.univ.filter fun n : Fin 256 =>
      LocalRule.ofWolfram n 0 0 0 = 0 ∧ LocalRule.ofWolfram n 0 0 1 = 0 ∧
        LocalRule.ofWolfram n 1 0 0 = 0).card = 32 := by
  decide +kernel

/-! ## The non-increasing rules -/

/-- **The non-increasing rules reach the clear state under a flip after every `g`-th step**: if a
step never increases the number of set cells, every finite start can be brought to the clear
state, and held there, at all numbers of blocks from some number on. -/
theorem exists_forall_reachesWithHits_zero_of_card_le (f : LocalRule) (hq : f 0 0 0 = 0)
    (hc : ∀ s : FiniteConfiguration, (LocalRule.finRule f hq s).support.card ≤ s.support.card)
    (g : ℕ) (x : FiniteConfiguration) :
    ∃ K, ∀ k, K ≤ k → ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k 0 := by
  classical
  let D : FiniteConfiguration → FiniteConfiguration := fun w =>
    if h : w.support.Nonempty then w.erase h.choose else w
  have hD : ∀ w, (D w - w).support.card ≤ 1 := by
    intro w
    simp only [D]
    split_ifs with h
    · exact card_support_erase_sub_le _ _
    · simp
  have dcard : ∀ w : FiniteConfiguration, (D w).support.card = w.support.card - 1 := by
    intro w
    simp only [D]
    split_ifs with h
    · rw [Finsupp.support_erase, Finset.card_erase_of_mem h.choose_spec]
    · rw [Finset.not_nonempty_iff_eq_empty.1 h]
      rfl
  have keep : ∀ (j : ℕ) (w : FiniteConfiguration),
      ((finRule f hq)^[j] w).support.card ≤ w.support.card := by
    intro j w
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (hc _).trans ih
  set y := fun k => (fun w => D ((finRule f hq)^[g] w))^[k] x with hy
  have count : ∀ k : ℕ, (y k).support.card ≤ x.support.card - k := by
    intro k
    induction k with
    | zero => simp [hy]
    | succ k ih =>
      have e : y (k + 1) = D ((finRule f hq)^[g] (y k)) := by
        simp only [hy, Function.iterate_succ_apply']
      rw [e, dcard]
      have := keep g (y k)
      omega
  refine ⟨x.support.card, fun k hk => ?_⟩
  have zero : y k = 0 := by
    rw [← Finsupp.support_eq_empty, ← Finset.card_eq_zero]
    have := count k
    omega
  exact zero ▸ reachesWithHits_iterate_clearing hD x k

/-- The hypotheses of `exists_forall_reachesWithHits_zero_of_card_le` hold together at rule
`162`, at which some state strictly loses set cells. -/
theorem exists_forall_reachesWithHits_zero_of_card_le_nonvacuous :
    ∃ (n : Fin 256) (hq : LocalRule.ofWolfram n 0 0 0 = 0),
      (∀ s : FiniteConfiguration,
        (LocalRule.finRule (LocalRule.ofWolfram n) hq s).support.card ≤ s.support.card) ∧
      ∃ s : FiniteConfiguration,
        (LocalRule.finRule (LocalRule.ofWolfram n) hq s).support.card < s.support.card := by
  have hq : LocalRule.ofWolfram 162 0 0 0 = 0 := by decide +kernel
  have hc := (card_support_finRule_ofWolfram_le_iff 162 hq).2
    ⟨170, by decide, by decide +kernel⟩
  have ne : ¬ ∀ s : FiniteConfiguration,
      (LocalRule.finRule (LocalRule.ofWolfram 162) hq s).support.card = s.support.card := by
    intro h
    have := (card_support_finRule_ofWolfram_iff 162 hq).1 h
    revert this
    decide
  obtain ⟨s, hs⟩ := not_forall.1 ne
  exact ⟨162, hq, hc, s, lt_of_le_of_ne (hc s) hs⟩

/-! ## The two kinds by number, and with the additive rules -/

/-- **By number, the rules that reach the clear state under a flip after every `g`-th step**: at a
quiescent number that gives `0` at `0 0 1` and `1 0 0`, or lies below `170`, `184`, `204`, `226`
or `240`, every finite start can be brought to the clear state, and held there, at all numbers of
blocks from some number on. -/
theorem exists_forall_reachesWithHits_zero_ofWolfram {n : Fin 256}
    (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (h : (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      ∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val)
    (g : ℕ) (x : FiniteConfiguration) :
    ∃ K, ∀ k, K ≤ k →
      ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k 0 := by
  rcases h with ⟨h001, h100⟩ | h
  · exact exists_forall_reachesWithHits_zero_of_still _ hq h001 h100 g x
  · exact exists_forall_reachesWithHits_zero_of_card_le _ hq
      ((card_support_finRule_ofWolfram_le_iff n hq).2 h) g x

/-- The hypotheses of `exists_forall_reachesWithHits_zero_ofWolfram` hold together at rule `162`,
which meets the second alternative, not the first, and is none of the five. -/
theorem exists_forall_reachesWithHits_zero_ofWolfram_nonvacuous :
    ∃ n : Fin 256, LocalRule.ofWolfram n 0 0 0 = 0 ∧
      (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∧
      ¬(LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∧
      n ∉ ({170, 184, 204, 226, 240} : Finset (Fin 256)) :=
  ⟨162, by decide +kernel, ⟨170, by decide, by decide +kernel⟩, by decide +kernel, by decide⟩

/-- **Exactly `56` of the elementary rules** are of the two kinds of
`exists_forall_reachesWithHits_zero_ofWolfram`. -/
theorem card_clearing_rules :
    (Finset.univ.filter fun n : Fin 256 =>
      LocalRule.ofWolfram n 0 0 0 = 0 ∧
        ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
          ∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
            ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤
              (LocalRule.ofWolfram m a b c).val)).card = 56 := by
  decide +kernel

/-- **Any two finite starts are brought to one state under a flip after every `g`-th step** at the
quiescent numbers that give `0` at `0 0 1` and `1 0 0`, at those below `170`, `184`, `204`, `226`
or `240`, and at the additive rules `60`, `90` and `102`, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_ofWolfram {n : Fin 256}
    (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (h : (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∨
      n ∈ ({60, 90, 102} : Finset (Fin 256)))
    {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z := by
  have clear : ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      ∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z := by
    intro h
    obtain ⟨K, hK⟩ := exists_forall_reachesWithHits_zero_ofWolfram hq h g x
    obtain ⟨L, hL⟩ := exists_forall_reachesWithHits_zero_ofWolfram hq h g y
    exact ⟨max K L, 0, hK _ (le_max_left _ _), hL _ (le_max_right _ _)⟩
  rcases h with h | h | h
  · exact clear (Or.inl h)
  · exact clear (Or.inr h)
  · refine exists_reachesWithHits_common_of_additive ?_ hq hg x y
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl <;> simp

/-- The hypotheses of `exists_reachesWithHits_common_ofWolfram` hold together. -/
theorem exists_reachesWithHits_common_ofWolfram_nonvacuous :
    ∃ (n : Fin 256) (g : ℕ), LocalRule.ofWolfram n 0 0 0 = 0 ∧
      ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
        (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
          ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∨
        n ∈ ({60, 90, 102} : Finset (Fin 256))) ∧ 0 < g :=
  ⟨90, 1, by decide +kernel, Or.inr (Or.inr (by decide)), one_pos⟩

/-- **Exactly `59` of the elementary rules** are of the three kinds of
`exists_reachesWithHits_common_ofWolfram`. -/
theorem card_common_rules :
    (Finset.univ.filter fun n : Fin 256 =>
      LocalRule.ofWolfram n 0 0 0 = 0 ∧
        ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
          (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
            ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤
              (LocalRule.ofWolfram m a b c).val) ∨
          n ∈ ({60, 90, 102} : Finset (Fin 256)))).card = 59 := by
  decide +kernel

end ECA

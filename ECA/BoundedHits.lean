module

public import Batteries.Tactic.OpenPrivate
public import ECA.PatchHits
public import ECA.BlockCount
public import ECA.Growth
import all ECA.PatchHits
import all ECA.Growth

/-!
# Ten bounded rules that bring any two starts to one state under rare flips
([RuleSpace] §6)

A rule is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`. At the rules `6`, `134` and `166` every finite start can be brought to
the clear state, and kept there, for every `g ≥ 1`. At the rules `14` and `142` any two finite
starts can be brought to one state. The mirrors of these five are the rules `20`, `148`, `180`,
`84` and `212`.

* `exists_forall_reachesWithHits_zero_of_removal` — the rules `6` and `134`: the clear state.
* `exists_forall_reachesWithHits_zero_f166` — rule `166`: the clear state.
* `exists_reachesWithHits_common_of_matching` — the rules `14` and `142`: any two starts.
* `exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded` — by number, with the rules of
  `exists_reachesWithHits_common_ofWolfram_of_mem`; there are `95` of them
  (`card_common_rules_of_mem_or_bounded`).

At rules `6`, `134`, `14` and `142` one flip a block first removes every three set cells in a row.
At the first two, and at rule `166`, the set cells are then removed from the left. At rules `14`
and `142` every run then becomes, in the frame that moves left one cell a step, a fixed set of
blocks of two set cells, and the blocks of two runs are brought to one set.
-/

open private ph_update_apply ph_card_update ph_flip ph_pad from ECA.PatchHits
open private iterate_left_zero rightEnd_step_f166 Configuration.RightEnd Configuration.EvenEnd
  from ECA.Growth

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## Cleared runs, three in a row, and the leftmost set cell -/

private theorem bh_zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private theorem bh_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := (bh_zmod2 a).resolve_left h

/-- The run from `x` can be brought to the clear state, and held there. -/
private def BHCleared (U : FiniteConfiguration → FiniteConfiguration) (x : FiniteConfiguration) :
    Prop :=
  ∃ K, ∀ k, K ≤ k → ReachesWithHits U x k 0

private theorem bh_cleared_of_reaches {U : FiniteConfiguration → FiniteConfiguration}
    {x w : FiniteConfiguration} {k : ℕ} (h : ReachesWithHits U x k w) (hw : BHCleared U w) :
    BHCleared U x := by
  obtain ⟨K, hK⟩ := hw
  refine ⟨k + K, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  exact reachesWithHits_add_iff.2 ⟨w, h, hK j (by omega)⟩

private theorem bh_cleared_zero {U : FiniteConfiguration → FiniteConfiguration} (h : U 0 = 0) :
    BHCleared U 0 := by
  refine ⟨0, fun k _ => ?_⟩
  have := reachesWithHits_iterate U 0 k
  rwa [Function.iterate_fixed h] at this

private theorem bh_common_of_cleared {U : FiniteConfiguration → FiniteConfiguration}
    {x y : FiniteConfiguration} (hx : BHCleared U x) (hy : BHCleared U y) :
    ∃ k z, ReachesWithHits U x k z ∧ ReachesWithHits U y k z := by
  obtain ⟨K, hK⟩ := hx
  obtain ⟨L, hL⟩ := hy
  exact ⟨max K L, 0, hK _ (le_max_left _ _), hL _ (le_max_right _ _)⟩

private theorem bh_finRule_zero (f : LocalRule) (hq : f 0 0 0 = 0) : finRule f hq 0 = 0 := by
  ext i
  rw [finRule_apply]
  simpa using hq

private theorem bh_block_zero (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ) :
    (finRule f hq)^[g] 0 = 0 :=
  Function.iterate_fixed (bh_finRule_zero f hq) g

/-- No three set cells in a row. -/
private def BHNoTriple (w : FiniteConfiguration) : Prop :=
  ∀ i, ¬ (w (i - 1) = 1 ∧ w i = 1 ∧ w (i + 1) = 1)

/-- The number of cells that have a set cell on both sides and are set. -/
private def bhCentres (w : FiniteConfiguration) : ℕ :=
  (w.support.filter fun i => w (i - 1) = 1 ∧ w (i + 1) = 1).card

private theorem bh_noTriple_update {w : FiniteConfiguration} (h : BHNoTriple w) (j : ℤ) :
    BHNoTriple (w.update j 0) := by
  intro i ⟨a, b, c⟩
  have key : ∀ m, w.update j 0 m = 1 → w m = 1 := by
    intro m hm
    rw [ph_update_apply] at hm
    split_ifs at hm
    · exact absurd hm (by decide)
    · exact hm
  exact h i ⟨key _ a, key _ b, key _ c⟩

/-- Three set cells in a row in an image come from three set cells in a row one cell to the
right. -/
private theorem bh_centre_step (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : ∀ a b c, f a b c = 1 → a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1)
    (w : FiniteConfiguration) (i : ℤ) (h0 : finRule f hq w (i - 1) = 1)
    (h1 : finRule f hq w i = 1) (h2 : finRule f hq w (i + 1) = 1) :
    w i = 1 ∧ w (i + 1) = 1 ∧ w (i + 1 + 1) = 1 := by
  have key : ∀ a b c d e : ZMod 2,
      (a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1) →
      (b = 0 ∧ (c = 1 ∨ d = 1) ∨ b = 1 ∧ c = 1 ∧ d = 1) →
      (c = 0 ∧ (d = 1 ∨ e = 1) ∨ c = 1 ∧ d = 1 ∧ e = 1) → c = 1 ∧ d = 1 ∧ e = 1 := by
    decide
  rw [finRule_apply] at h0 h1 h2
  rw [show i - 1 + 1 = i by ring] at h0
  rw [show i + 1 - 1 = i by ring] at h2
  exact key _ _ _ _ _ (hf _ _ _ h0) (hf _ _ _ h1) (hf _ _ _ h2)

private theorem bh_noTriple_step (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : ∀ a b c, f a b c = 1 → a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1)
    {w : FiniteConfiguration} (h : BHNoTriple w) : BHNoTriple (finRule f hq w) := by
  intro i ⟨a, b, c⟩
  obtain ⟨d, e, k⟩ := bh_centre_step f hq hf w i a b c
  refine h (i + 1) ?_
  rw [add_sub_cancel_right]
  exact ⟨d, e, k⟩

private theorem bh_centres_step (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : ∀ a b c, f a b c = 1 → a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1)
    (w : FiniteConfiguration) : bhCentres (finRule f hq w) ≤ bhCentres w := by
  refine Finset.card_le_card_of_injOn (fun i => i + 1) (fun i hi => ?_)
    (fun a _ b _ h => add_right_cancel h)
  obtain ⟨hs, a, c⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
  have b := bh_eq_one (Finsupp.mem_support_iff.1 hs)
  obtain ⟨d, e, k⟩ := bh_centre_step f hq hf w i a b c
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 ?_, ?_, k⟩)
  · rw [e]; exact one_ne_zero
  · rwa [add_sub_cancel_right]

/-- One flip after each block brings a run to a state with no three set cells in a row. -/
private theorem bh_exists_noTriple (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : ∀ a b c, f a b c = 1 → a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1)
    (g : ℕ) (x : FiniteConfiguration) :
    ∃ k y, ReachesWithHits ((finRule f hq)^[g]) x k y ∧ BHNoTriple y := by
  suffices ∀ n x, bhCentres x = n →
      ∃ k y, ReachesWithHits ((finRule f hq)^[g]) x k y ∧ BHNoTriple y from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn
    set v := (finRule f hq)^[g] x with hv
    by_cases h : BHNoTriple v
    · exact ⟨1, v, reachesWithHits_iterate _ x 1, h⟩
    obtain ⟨i, hi⟩ := not_forall.1 h
    obtain ⟨a, b, c⟩ := not_not.1 hi
    have mono : ∀ j, bhCentres ((finRule f hq)^[j] x) ≤ bhCentres x := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        exact (bh_centres_step f hq hf _).trans ihj
    have mem : i ∈ v.support.filter fun i => v (i - 1) = 1 ∧ v (i + 1) = 1 :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by rw [b]; exact one_ne_zero), a, c⟩
    have sub : ((v.update i 0).support.filter fun j =>
        (v.update i 0) (j - 1) = 1 ∧ (v.update i 0) (j + 1) = 1)
        ⊆ (v.support.filter fun i => v (i - 1) = 1 ∧ v (i + 1) = 1).erase i := by
      intro j hj
      obtain ⟨hs, p, q⟩ := Finset.mem_filter.1 hj
      rw [Finsupp.mem_support_iff, ph_update_apply] at hs
      rw [ph_update_apply] at p q
      split_ifs at hs with cj
      · exact absurd rfl hs
      split_ifs at p with cp
      · exact absurd p (by decide)
      split_ifs at q with cq
      · exact absurd q (by decide)
      exact Finset.mem_erase.2
        ⟨cj, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hs, p, q⟩⟩
    have lt : bhCentres (v.update i 0) < n := by
      have h1 := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem mem] at h1
      have h2 := Finset.card_pos.2 ⟨i, mem⟩
      have h3 := mono g
      rw [← hv] at h3
      unfold bhCentres at h3 hn ⊢
      omega
    have flip : ReachesWithHits ((finRule f hq)^[g]) x 1 (v.update i 0) :=
      ph_flip (U := (finRule f hq)^[g]) (x := x) (y := x) (k := 0) rfl i 0
    obtain ⟨k, y, hk, hy⟩ := ih _ lt _ rfl
    exact ⟨1 + k, y, reachesWithHits_add_iff.2 ⟨_, flip, hk⟩, hy⟩

/-- The leftmost set cell is `l`, and the cell after it has the value `a`. -/
private def BHLeft (w : FiniteConfiguration) (l : ℤ) (a : ZMod 2) : Prop :=
  (∀ i < l, w i = 0) ∧ w l = 1 ∧ w (l + 1) = a

private theorem bh_exists_left {w : FiniteConfiguration} (hw : w ≠ 0) :
    ∃ l, BHLeft w l (w (l + 1)) := by
  have hs : w.support.Nonempty := Finsupp.support_nonempty_iff.2 hw
  refine ⟨w.support.min' hs, fun i hi => ?_,
    bh_eq_one (Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs)), rfl⟩
  by_contra h
  exact absurd (Finset.min'_le _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)

private theorem bh_left_step (f : LocalRule) (hq : f 0 0 0 = 0) (h001 : f 0 0 1 = 1)
    (h010 : f 0 1 0 = 1) (h011 : f 0 1 1 = 0) {w : FiniteConfiguration} {l : ℤ} {a : ZMod 2}
    (h : BHLeft w l a) : BHLeft (finRule f hq w) (l - 1) (a + 1) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [finRule_apply, h0 _ (by omega), h0 _ (by omega), h0 _ (by omega), hq]
  · rw [finRule_apply, sub_add_cancel, h0 _ (by omega), h0 _ (by omega), h1, h001]
  · rw [sub_add_cancel, finRule_apply, h0 (l - 1) (by omega), h1, h2]
    rcases bh_zmod2 a with rfl | rfl
    · rw [h010, zero_add]
    · rw [h011]; decide

private theorem bh_left_iterate (f : LocalRule) (hq : f 0 0 0 = 0) (h001 : f 0 0 1 = 1)
    (h010 : f 0 1 0 = 1) (h011 : f 0 1 1 = 0) {w : FiniteConfiguration} {l : ℤ} {a : ZMod 2}
    (h : BHLeft w l a) (t : ℕ) : BHLeft ((finRule f hq)^[t] w) (l - t) (a + t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := bh_left_step f hq h001 h010 h011 ih
    rwa [show l - ((t + 1 : ℕ) : ℤ) = l - t - 1 by push_cast; ring,
      show a + ((t + 1 : ℕ) : ZMod 2) = a + t + 1 by push_cast; ring]

/-- **Removal from the left**: at a rule with `0 0 1` and `0 1 0` giving `1` and `0 1 1` giving
`0`, the cell after the leftmost set cell alternates, so a measure that the flips at the two
leftmost cells keep, and lower when the leftmost set cell is cleared, reaches `0`. -/
private theorem bh_removal (f : LocalRule) (hq : f 0 0 0 = 0) (h001 : f 0 0 1 = 1)
    (h010 : f 0 1 0 = 1) (h011 : f 0 1 1 = 0) (Q : ℕ → FiniteConfiguration → Prop)
    (hstep : ∀ n w, Q n w → Q n (finRule f hq w))
    (hsecond : ∀ n w l, Q n w → BHLeft w l 1 → Q n (w.update (l + 1) 0))
    (hfirst : ∀ n w l, Q n w → BHLeft w l 0 → ∃ m < n, Q m (w.update l 0)) (g : ℕ)
    (n : ℕ) (x : FiniteConfiguration) (hx : Q n x) :
    BHCleared ((finRule f hq)^[g]) x := by
  have hblock : ∀ n w, Q n w → Q n ((finRule f hq)^[g] w) := by
    intro n w hw
    have : ∀ t, Q n ((finRule f hq)^[t] w) := by
      intro t
      induction t with
      | zero => exact hw
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ _ ih
    exact this g
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    set v := (finRule f hq)^[g] x with hv
    have hQv : Q n v := hblock _ _ hx
    have run1 : ReachesWithHits ((finRule f hq)^[g]) x 1 v := reachesWithHits_iterate _ x 1
    by_cases hv0 : v = 0
    · exact bh_cleared_of_reaches run1 (hv0 ▸ bh_cleared_zero (bh_block_zero f hq g))
    obtain ⟨l, hl⟩ := bh_exists_left hv0
    have flip0 : ∀ (j : ℤ), ReachesWithHits ((finRule f hq)^[g]) x 1 (v.update j 0) := fun j =>
      ph_flip (U := (finRule f hq)^[g]) (x := x) (y := x) (k := 0) rfl j 0
    rcases bh_zmod2 (v (l + 1)) with h | h
    · rw [h] at hl
      obtain ⟨m, hm, hQ⟩ := hfirst _ _ _ hQv hl
      exact bh_cleared_of_reaches (flip0 l) (ih m hm _ hQ)
    rw [h] at hl
    obtain ⟨v1, a, run, hQ1, hl1, ha⟩ : ∃ v1 a, ReachesWithHits ((finRule f hq)^[g]) x 1 v1 ∧
        Q n v1 ∧ BHLeft v1 l a ∧ a + (g : ZMod 2) = 0 := by
      rcases Nat.even_or_odd g with hg | hg
      · refine ⟨v.update (l + 1) 0, 0, flip0 _, hsecond _ _ _ hQv hl, ⟨fun i hi => ?_, ?_, ?_⟩, ?_⟩
        · rw [ph_update_apply, ite_eq_right (by omega), hl.1 i hi]
        · rw [ph_update_apply, ite_eq_right (by omega), hl.2.1]
        · rw [ph_update_apply, ite_eq_left rfl]
        · rw [zero_add]
          exact ZMod.natCast_eq_zero_iff_even.2 hg
      · refine ⟨v, 1, run1, hQv, hl, ?_⟩
        rw [ZMod.natCast_eq_one_iff_odd.2 hg]
        decide
    have hl2 : BHLeft ((finRule f hq)^[g] v1) (l - g) 0 :=
      ha ▸ bh_left_iterate f hq h001 h010 h011 hl1 g
    obtain ⟨m, hm, hQ⟩ := hfirst _ _ _ (hblock _ _ hQ1) hl2
    exact bh_cleared_of_reaches (ph_flip run (l - g) 0) (ih m hm _ hQ)

/-! ## Rules `6` and `134` -/

/-- The number of set cells with a clear left neighbour. -/
private def bhStarts (w : FiniteConfiguration) : ℕ :=
  (w.support.filter fun i => w (i - 1) = 0).card

/-- **The rules `6` and `134` reach the clear state under a flip after every `g`-th step**: if
`0 0 1` and `0 1 0` give `1` and `0 1 1`, `1 0 0`, `1 0 1` and `1 1 0` give `0`, every finite
start can be brought to the clear state, and held there, for every `g ≥ 1`. -/
theorem exists_forall_reachesWithHits_zero_of_removal (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : f 0 0 1 = 1) (h010 : f 0 1 0 = 1) (h011 : f 0 1 1 = 0)
    (h100 : f 1 0 0 = 0) (h101 : f 1 0 1 = 0) (h110 : f 1 1 0 = 0)
    {g : ℕ} (_hg : 0 < g) (x : FiniteConfiguration) :
    ∃ K, ∀ k, K ≤ k → ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k 0 := by
  have values : ∀ a b c, f a b c = 1 →
      a = 0 ∧ b + c = 1 ∨ a = 1 ∧ b = 1 ∧ c = 1 := by
    intro a b c h
    rcases bh_zmod2 a with rfl | rfl <;> rcases bh_zmod2 b with rfl | rfl <;>
      rcases bh_zmod2 c with rfl | rfl <;>
      first
      | exact Or.inl ⟨rfl, by decide⟩
      | exact Or.inr ⟨rfl, rfl, rfl⟩
      | exact absurd (hq.symm.trans h) (by decide)
      | exact absurd (h011.symm.trans h) (by decide)
      | exact absurd (h100.symm.trans h) (by decide)
      | exact absurd (h101.symm.trans h) (by decide)
      | exact absurd (h110.symm.trans h) (by decide)
  have hf : ∀ a b c, f a b c = 1 → a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1 := by
    intro a b c h
    have key : ∀ b c : ZMod 2, b + c = 1 → b = 1 ∨ c = 1 := by decide
    exact (values a b c h).imp_left fun ⟨u, v⟩ => ⟨u, key _ _ v⟩
  -- on states with no three in a row a step does not raise the number of starts
  have starts : ∀ w, BHNoTriple w → bhStarts (finRule f hq w) ≤ bhStarts w := by
    intro w hw
    have cell : ∀ i, finRule f hq w i = 1 → w (i - 1) = 0 ∧ w i + w (i + 1) = 1 := by
      intro i hi
      rw [finRule_apply] at hi
      rcases values _ _ _ hi with h | h
      · exact h
      · exact absurd h (hw i)
    have other : ∀ a b : ZMod 2, a + b = 1 → a ≠ 1 → a = 0 ∧ b = 1 := by decide
    refine Finset.card_le_card_of_injOn (fun i => if w i = 1 then i else i + 1)
      (fun i hi => ?_) (fun i hi j hj hij => ?_)
    · obtain ⟨hs, _⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      obtain ⟨c1, c2⟩ := cell i (bh_eq_one (Finsupp.mem_support_iff.1 hs))
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ?_)
      beta_reduce
      split_ifs with h
      · exact ⟨Finsupp.mem_support_iff.2 (by rw [h]; exact one_ne_zero), c1⟩
      · obtain ⟨d, e⟩ := other _ _ c2 h
        refine ⟨Finsupp.mem_support_iff.2 (by rw [e]; exact one_ne_zero), ?_⟩
        rwa [add_sub_cancel_right]
    · obtain ⟨si, zi⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      obtain ⟨sj, zj⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
      have ui := bh_eq_one (Finsupp.mem_support_iff.1 si)
      have uj := bh_eq_one (Finsupp.mem_support_iff.1 sj)
      simp only at hij
      split_ifs at hij with a b b
      · exact hij
      · rw [show i - 1 = j by omega, uj] at zi
        exact absurd zi (by decide)
      · rw [show j - 1 = i by omega, ui] at zj
        exact absurd zj (by decide)
      · omega
  obtain ⟨k, y, run, hy⟩ := bh_exists_noTriple f hq hf g x
  refine bh_cleared_of_reaches run ?_
  refine bh_removal f hq h001 h010 h011 (fun n w => BHNoTriple w ∧ bhStarts w ≤ n)
    (fun n w h => ⟨bh_noTriple_step f hq hf h.1, (starts w h.1).trans h.2⟩)
    (fun n w l h hl => ⟨bh_noTriple_update h.1 _, le_trans (Finset.card_le_card ?_) h.2⟩)
    (fun n w l h hl => ?_) g _ y ⟨hy, le_rfl⟩
  · intro i hi
    obtain ⟨hs, hz⟩ := Finset.mem_filter.1 hi
    rw [Finsupp.mem_support_iff, ph_update_apply] at hs
    rw [ph_update_apply] at hz
    split_ifs at hs with ci
    · exact absurd rfl hs
    refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hs, ?_⟩
    split_ifs at hz with cz
    · refine absurd ?_ (h.1 (l + 1))
      rw [add_sub_cancel_right]
      refine ⟨hl.2.1, hl.2.2, ?_⟩
      rw [show l + 1 + 1 = i by omega]
      exact bh_eq_one hs
    · exact hz
  · have mem : l ∈ w.support.filter fun i => w (i - 1) = 0 :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (by rw [hl.2.1]; exact one_ne_zero),
        hl.1 _ (by omega)⟩
    have pos := Finset.card_pos.2 ⟨l, mem⟩
    have sub : ((w.update l 0).support.filter fun i => (w.update l 0) (i - 1) = 0)
        ⊆ (w.support.filter fun i => w (i - 1) = 0).erase l := by
      intro i hi
      obtain ⟨hs, hz⟩ := Finset.mem_filter.1 hi
      rw [Finsupp.mem_support_iff, ph_update_apply] at hs
      rw [ph_update_apply] at hz
      split_ifs at hs with ci
      · exact absurd rfl hs
      refine Finset.mem_erase.2 ⟨ci, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hs, ?_⟩⟩
      split_ifs at hz with cz
      · refine absurd ?_ hs
        rw [show i = l + 1 by omega]
        exact hl.2.2
      · exact hz
    have h1 := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem mem] at h1
    have h2 := h.2
    unfold bhStarts at h2
    exact ⟨n - 1, by omega, bh_noTriple_update h.1 _, by unfold bhStarts; omega⟩

/-- The hypotheses of `exists_forall_reachesWithHits_zero_of_removal` hold together at rule
`134`. -/
theorem exists_forall_reachesWithHits_zero_of_removal_nonvacuous :
    ∃ (n : Fin 256) (g : ℕ), n = 134 ∧ LocalRule.ofWolfram n 0 0 0 = 0 ∧
      LocalRule.ofWolfram n 0 0 1 = 1 ∧ LocalRule.ofWolfram n 0 1 0 = 1 ∧
      LocalRule.ofWolfram n 0 1 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0 ∧
      LocalRule.ofWolfram n 1 0 1 = 0 ∧ LocalRule.ofWolfram n 1 1 0 = 0 ∧ 0 < g :=
  ⟨134, 1, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, one_pos⟩

/-! ## Rule `166` -/

/-- Rule `166` has a right end at `m`, and its leftmost set cell is less than `n` cells before
`m`. -/
private def BHSpan (n : ℕ) (w : FiniteConfiguration) : Prop :=
  w = 0 ∨ ∃ m l : ℤ, Configuration.RightEnd w m ∧ (∀ i < l, w i = 0) ∧ w l = 1 ∧ m - l < n

/-- **Rule `166` reaches the clear state under a flip after every `g`-th step**: every finite
start can be brought to the clear state, and held there, for every `g ≥ 1`. -/
theorem exists_forall_reachesWithHits_zero_f166 {g : ℕ} (_hg : 0 < g) (x : FiniteConfiguration) :
    ∃ K, ∀ k, K ≤ k → ReachesWithHits ((LocalRule.finRule f166 hq166)^[g]) x k 0 := by
  have h001 : f166 0 0 1 = 1 := by decide
  have h010 : f166 0 1 0 = 1 := by decide
  have h011 : f166 0 1 1 = 0 := by decide
  have le_of_set : ∀ (w : FiniteConfiguration) (m l : ℤ), Configuration.RightEnd w m → w l = 1 →
      l ≤ m := by
    intro w m l h hl
    by_contra hc
    rw [h.1 l (by omega)] at hl
    exact absurd hl (by decide)
  -- the right end after clearing one cell that is not in the block ending there
  have keep : ∀ (w : FiniteConfiguration) (m j : ℤ), Configuration.RightEnd w m →
      (w.update j 0 m = 1 → ∀ (L : ℤ) (k : ℕ), L + 2 * (k : ℤ) + 1 = m →
        (∀ i, L ≤ i → i ≤ m → w i = 1) → w (L - 1) = 0 →
        Configuration.EvenEnd (w.update j 0) m) → Configuration.RightEnd (w.update j 0) m := by
    intro w m j h H
    refine ⟨fun i hi => ?_, fun hm => ?_⟩
    · rw [ph_update_apply]
      split_ifs
      · rfl
      · exact h.1 i hi
    have hwm : w m = 1 := by
      rw [ph_update_apply] at hm
      split_ifs at hm
      · exact absurd hm (by decide)
      · exact hm
    obtain ⟨L, k, hk, hrun, hL⟩ := h.2 hwm
    exact H hm L k hk hrun hL
  have main : ∀ n w, BHSpan n w → BHCleared ((finRule f166 hq166)^[g]) w := by
    refine fun n w hw => bh_removal f166 hq166 h001 h010 h011 BHSpan ?_ ?_ ?_ g n w hw
    · rintro n w (rfl | ⟨m, l, hm, hl0, hl, hn⟩)
      · exact Or.inl (bh_finRule_zero _ _)
      have step := bh_left_step f166 hq166 h001 h010 h011 (w := w) (l := l) (a := w (l + 1))
        ⟨hl0, hl, rfl⟩
      exact Or.inr ⟨m - 1, l - 1, rightEnd_step_f166 w (finRule f166 hq166 w)
        (fun i => finRule_apply f166 hq166 _ i) m hm, step.1, step.2.1, by omega⟩
    · rintro n w l' (rfl | ⟨m, l, hm, hl0, hl, hn⟩) hl'
      · exact absurd hl'.2.1 (by simp)
      obtain rfl : l = l' := by
        rcases lt_trichotomy l l' with h | h | h
        · exact absurd (hl.symm.trans (hl'.1 _ h)) (by decide)
        · exact h
        · exact absurd (hl'.2.1.symm.trans (hl0 _ h)) (by decide)
      refine Or.inr ⟨m, l, keep w m _ hm (fun hmm L k hk hrun hL => ?_), fun i hi => ?_, ?_, hn⟩
      · have hne : m ≠ l + 1 := by
          intro e
          rw [ph_update_apply, ite_eq_left e] at hmm
          exact absurd hmm (by decide)
        have hlL : l ≤ L := by
          by_contra hc
          have := hl0 L (by omega)
          rw [hrun L le_rfl (by omega)] at this
          exact absurd this (by decide)
        by_cases hfar : l + 1 < L - 1
        · refine ⟨L, k, hk, fun i h1 h2 => ?_, ?_⟩
          · rw [ph_update_apply, ite_eq_right (by omega), hrun i h1 h2]
          · rw [ph_update_apply, ite_eq_right (by omega), hL]
        have h1 : L - 1 ≠ l + 1 := by
          intro e
          rw [e, hl'.2.2] at hL
          exact absurd hL (by decide)
        have h2 : L ≠ l + 1 := by
          intro e
          rw [e, add_sub_cancel_right, hl] at hL
          exact absurd hL (by decide)
        obtain rfl : L = l := by omega
        refine ⟨L + 2, k - 1, by omega, fun i h3 h4 => ?_, ?_⟩
        · rw [ph_update_apply, ite_eq_right (by omega), hrun i (by omega) h4]
        · rw [ph_update_apply, ite_eq_left (by ring)]
      · rw [ph_update_apply, ite_eq_right (by omega), hl0 i hi]
      · rw [ph_update_apply, ite_eq_right (by omega), hl]
    · rintro n w l' (rfl | ⟨m, l, hm, hl0, hl, hn⟩) hl'
      · exact absurd hl'.2.1 (by simp)
      obtain rfl : l = l' := by
        rcases lt_trichotomy l l' with h | h | h
        · exact absurd (hl.symm.trans (hl'.1 _ h)) (by decide)
        · exact h
        · exact absurd (hl'.2.1.symm.trans (hl0 _ h)) (by decide)
      have hlm := le_of_set w m l hm hl
      have hm' : Configuration.RightEnd (w.update l 0) m := by
        refine keep w m _ hm (fun hmm L k hk hrun hL => ?_)
        have hlL : l ≤ L := by
          by_contra hc
          have := hl0 L (by omega)
          rw [hrun L le_rfl (by omega)] at this
          exact absurd this (by decide)
        have h1 : L ≠ l := by
          intro e
          have := hrun (l + 1) (by omega) (by omega)
          rw [hl'.2.2] at this
          exact absurd this (by decide)
        have h2 : L - 1 ≠ l := by
          intro e
          rw [e, hl] at hL
          exact absurd hL (by decide)
        refine ⟨L, k, hk, fun i h3 h4 => ?_, ?_⟩
        · rw [ph_update_apply, ite_eq_right (by omega), hrun i h3 h4]
        · rw [ph_update_apply, ite_eq_right h2, hL]
      by_cases h0 : w.update l 0 = 0
      · exact ⟨0, by omega, Or.inl h0⟩
      obtain ⟨l2, hl2⟩ := bh_exists_left h0
      have h2 := le_of_set _ m l2 hm' hl2.2.1
      have h3 : l < l2 := by
        by_contra hc
        have h4 := hl2.2.1
        rw [ph_update_apply] at h4
        split_ifs at h4 with cc
        · exact absurd h4 (by decide)
        rw [hl0 l2 (by omega)] at h4
        exact absurd h4 (by decide)
      exact ⟨(m - l2).toNat + 1, by omega,
        Or.inr ⟨m, l2, hm', hl2.1, hl2.2.1, by omega⟩⟩
  by_cases hx : x = 0
  · subst hx
    exact bh_cleared_zero (bh_block_zero _ _ g)
  have hs : x.support.Nonempty := Finsupp.support_nonempty_iff.2 hx
  obtain ⟨l, hl⟩ := bh_exists_left hx
  have above : ∀ i, x.support.max' hs < i → x i = 0 := by
    intro i hi
    by_contra h
    exact absurd (Finset.le_max' _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  refine main ((x.support.max' hs + 1 - l).toNat + 1) x (Or.inr ⟨x.support.max' hs + 1, l,
    ⟨fun i hi => above i (by omega), fun h => ?_⟩, hl.1, hl.2.1, by omega⟩)
  rw [above _ (by omega)] at h
  exact absurd h (by decide)

/-! ## Rules `14` and `142`: blocks of two in the frame that moves left -/

/-- The content of column `c` for blocks of two cells starting at the columns in `P`. -/
private def bhColumn (P : Finset ℤ) (c : ℤ) : ZMod 2 := if c ∈ P ∨ c - 1 ∈ P then 1 else 0

/-- Block starts are at least four columns apart. -/
private def BHSep (P : Finset ℤ) : Prop := ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q

/-- The state at time `τ` with blocks of two at the columns in `P`: cell `i` is column `i + τ`. -/
private noncomputable def bhForm (τ : ℤ) (P : Finset ℤ) : FiniteConfiguration :=
  Finsupp.onFinset (P.image (fun p => p - τ) ∪ P.image (fun p => p - τ + 1))
    (fun i => bhColumn P (i + τ)) fun i hi => by
    unfold bhColumn at hi
    split_ifs at hi with h
    · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases h with h | h
      · exact Or.inl ⟨_, h, by ring⟩
      · exact Or.inr ⟨_, h, by ring⟩
    · exact absurd rfl hi

private theorem bhForm_apply (τ : ℤ) (P : Finset ℤ) (i : ℤ) :
    bhForm τ P i = bhColumn P (i + τ) := rfl

private theorem bh_column_one {P : Finset ℤ} {c : ℤ} : bhColumn P c = 1 ↔ c ∈ P ∨ c - 1 ∈ P := by
  unfold bhColumn
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

private theorem bh_column_zero {P : Finset ℤ} {c : ℤ} (h : c ∉ P) (h' : c - 1 ∉ P) :
    bhColumn P c = 0 := ite_eq_right (by tauto)

private theorem bh_sep_notMem {P : Finset ℤ} (h : BHSep P) {p q : ℤ} (hp : p ∈ P)
    (h1 : p < q) (h2 : q < p + 4) : q ∉ P := fun hq => by
  have := h p hp q hq h1
  omega

private theorem bh_column_rule {P : Finset ℤ} (h : BHSep P) (c : ℤ) :
    f14 (bhColumn P (c - 2)) (bhColumn P (c - 1)) (bhColumn P c) = bhColumn P c := by
  unfold f14
  split_ifs with h2 h1
  · rw [bh_column_one] at h2
    symm
    rcases h2 with h2 | h2
    · exact bh_column_zero (bh_sep_notMem h h2 (by omega) (by omega))
        (bh_sep_notMem h h2 (by omega) (by omega))
    · exact bh_column_zero (bh_sep_notMem h h2 (by omega) (by omega))
        (bh_sep_notMem h h2 (by omega) (by omega))
  · rw [bh_column_one] at h1 h2
    refine (bh_column_one.2 (Or.inr ?_)).symm
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd (Or.inl (show c - 2 ∈ P by
        rwa [show c - 2 = c - 1 - 1 by ring])) h2
  · rfl

private theorem bh_noTriple_form {P : Finset ℤ} (h : BHSep P) (τ : ℤ) :
    BHNoTriple (bhForm τ P) := by
  intro i ⟨a, b, c⟩
  rw [bhForm_apply, bh_column_one] at a b c
  have no : ∀ p q : ℤ, p ∈ P → q ∈ P → p < q → q < p + 4 → False := fun p q hp hq h1 h2 =>
    bh_sep_notMem h hp h1 h2 hq
  rcases a with a | a <;> rcases c with c | c <;>
    exact no _ _ a c (by omega) (by omega)

private theorem bh_step_form {P : Finset ℤ} (h : BHSep P) (τ : ℤ) :
    finRule f14 hq14 (bhForm τ P) = bhForm (τ + 1) P := by
  ext i
  rw [finRule_apply, bhForm_apply, bhForm_apply, bhForm_apply, bhForm_apply,
    show i - 1 + τ = i + (τ + 1) - 2 by ring, show i + τ = i + (τ + 1) - 1 by ring,
    show i + 1 + τ = i + (τ + 1) by ring]
  exact bh_column_rule h _

/-- A block whose second cell is cleared grows back in one step. -/
private theorem bh_step_grow {P : Finset ℤ} (h : BHSep P) {e : ℤ} (he : e ∈ P) (τ : ℤ) :
    finRule f14 hq14 ((bhForm τ P).update (e + 1 - τ) 0) = bhForm (τ + 1) P := by
  ext i
  set c := i + τ + 1 with hc
  have cell : ∀ j d : ℤ, j + τ = d → (bhForm τ P).update (e + 1 - τ) 0 j
      = if d = e + 1 then 0 else bhColumn P d := by
    intro j d hj
    rw [ph_update_apply, bhForm_apply, hj]
    exact ite_cond_congr (propext (by omega))
  rw [finRule_apply, cell (i - 1) (c - 2) (by omega), cell i (c - 1) (by omega),
    cell (i + 1) c (by omega), bhForm_apply, show i + (τ + 1) = c by omega]
  have at_e : bhColumn P e = 1 := bh_column_one.2 (Or.inl he)
  have next : bhColumn P (e + 2) = 0 := by
    refine bh_column_zero (bh_sep_notMem h he (by omega) (by omega)) ?_
    exact bh_sep_notMem h he (by omega) (by omega)
  by_cases c1 : c = e + 1
  · have prev : bhColumn P (e - 1) = 0 := by
      refine bh_column_zero (fun hm => ?_) (fun hm => ?_)
      · exact bh_sep_notMem h hm (by omega) (by omega) he
      · exact bh_sep_notMem h hm (by omega) (by omega) he
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left c1,
      show c - 2 = e - 1 by omega, show c - 1 = e by omega, prev, at_e,
      bh_column_one.2 (Or.inr (show c - 1 ∈ P by rwa [c1, add_sub_cancel_right]))]
    decide
  by_cases c2 : c = e + 2
  · rw [ite_eq_right (show ¬ c - 2 = e + 1 by omega), show c - 2 = e by omega, at_e, c2, next]
    exact ite_eq_left rfl
  by_cases c3 : c = e + 3
  · rw [ite_eq_left (show c - 2 = e + 1 by omega), ite_eq_right (show ¬ c - 1 = e + 1 by omega),
      ite_eq_right c1, show c - 1 = e + 2 by omega, next]
    rfl
  rw [ite_eq_right (show ¬ c - 2 = e + 1 by omega), ite_eq_right (show ¬ c - 1 = e + 1 by omega),
    ite_eq_right c1]
  exact bh_column_rule h c

/-- The hypothesis that a rule agrees with rule `14` on the states with no three in a row. -/
private def BHAgrees (f : LocalRule) (hq : f 0 0 0 = 0) : Prop :=
  ∀ w, BHNoTriple w → finRule f hq w = finRule f14 hq14 w

private theorem bh_values14 (a b c : ZMod 2) (h : f14 a b c = 1) :
    a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1 :=
  Or.inl (f14_leftClear a b c h)

private theorem bh_iterate_noTriple {w : FiniteConfiguration} (hw : BHNoTriple w) (t : ℕ) :
    BHNoTriple ((finRule f14 hq14)^[t] w) := by
  induction t with
  | zero => exact hw
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact bh_noTriple_step f14 hq14 bh_values14 ih

private theorem bh_iterate_agrees {f : LocalRule} {hq : f 0 0 0 = 0} (hf : BHAgrees f hq)
    {w : FiniteConfiguration} (hw : BHNoTriple w) (t : ℕ) :
    (finRule f hq)^[t] w = (finRule f14 hq14)^[t] w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hf _ (bh_iterate_noTriple hw t)

private theorem bh_iterate_form {P : Finset ℤ} (h : BHSep P) (τ : ℤ) (t : ℕ) :
    (finRule f14 hq14)^[t] (bhForm τ P) = bhForm (τ + t) P := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, bh_step_form h]
    push_cast
    rw [add_assoc]

/-- The run from `x` is, after `k` blocks, at blocks of two at the columns in `P`. -/
private def BHAt (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ) (x : FiniteConfiguration) (k : ℕ)
    (P : Finset ℤ) : Prop :=
  BHSep P ∧ ReachesWithHits ((finRule f hq)^[g]) x k (bhForm ((k : ℤ) * g) P)

/-- A run at the columns `P` can be brought to the columns `Q`. -/
private def BHGoes (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ) (P Q : Finset ℤ) : Prop :=
  ∀ x k, BHAt f hq g x k P → ∃ d, BHAt f hq g x (k + d) Q

private theorem bh_goes_refl (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ) (P : Finset ℤ) :
    BHGoes f hq g P P := fun _ _ h => ⟨0, h⟩

private theorem bh_goes_trans {f : LocalRule} {hq : f 0 0 0 = 0} {g : ℕ} {P Q R : Finset ℤ}
    (h : BHGoes f hq g P Q) (h' : BHGoes f hq g Q R) : BHGoes f hq g P R := by
  intro x k hx
  obtain ⟨d, hd⟩ := h x k hx
  obtain ⟨e, he⟩ := h' x (k + d) hd
  exact ⟨d + e, by rwa [← add_assoc]⟩

/-- Waiting with no flip keeps the columns. -/
private theorem bh_at_add {f : LocalRule} {hq : f 0 0 0 = 0} (hf : BHAgrees f hq) {g : ℕ}
    {x : FiniteConfiguration} {k : ℕ} {P : Finset ℤ} (h : BHAt f hq g x k P) (d : ℕ) :
    BHAt f hq g x (k + d) P := by
  refine ⟨h.1, ?_⟩
  have run := ph_pad h.2 d
  have e : ((finRule f hq)^[g])^[d] (bhForm ((k : ℤ) * g) P)
      = bhForm (((k + d : ℕ) : ℤ) * g) P := by
    rw [← Function.iterate_mul, bh_iterate_agrees hf (bh_noTriple_form h.1 _),
      bh_iterate_form h.1]
    congr 1
    push_cast
    ring
  rwa [e] at run

private theorem bh_card_le_one (a b : FiniteConfiguration) (j : ℤ) (h : ∀ i, i ≠ j → a i = b i) :
    (a - b).support.card ≤ 1 := by
  refine (Finset.card_le_card (t := {j}) fun i hi => ?_).trans (by simp)
  rw [Finset.mem_singleton]
  by_contra hc
  exact Finsupp.mem_support_iff.1 hi (by rw [sub_apply, h i hc, sub_self])

/-- One flip followed by a block takes the columns `P` to the columns `Q`, when the flipped state
is that of `Q` with the second cell of one block cleared. -/
private theorem bh_move {f : LocalRule} {hq : f 0 0 0 = 0} (hf : BHAgrees f hq) {g : ℕ}
    (hg : 0 < g) {P Q : Finset ℤ} {e : ℤ} (he : e ∈ Q) (hQ : BHSep P → BHSep Q)
    (hflip : BHSep P → ∀ τ : ℤ,
      ((bhForm τ Q).update (e + 1 - τ) 0 - bhForm τ P).support.card ≤ 1) :
    BHGoes f hq g P Q := by
  intro x k ⟨hP, run⟩
  refine ⟨2, hQ hP, ?_⟩
  set τ : ℤ := (k : ℤ) * g + g with hτ
  set Z := (bhForm τ Q).update (e + 1 - τ) 0 with hZ
  have block : (finRule f hq)^[g] (bhForm ((k : ℤ) * g) P) = bhForm τ P := by
    rw [bh_iterate_agrees hf (bh_noTriple_form hP _), bh_iterate_form hP]
  have flip : ReachesWithHits ((finRule f hq)^[g]) x (k + 1) Z :=
    ⟨_, run, by rw [block]; exact hflip hP τ⟩
  have grow : (finRule f hq)^[g] Z = bhForm (τ + g) Q := by
    obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
    have hZn : BHNoTriple Z := bh_noTriple_update (bh_noTriple_form (hQ hP) _) _
    rw [Function.iterate_succ_apply, hf _ hZn, hZ, bh_step_grow (hQ hP) he,
      bh_iterate_agrees hf (bh_noTriple_form (hQ hP) _), bh_iterate_form (hQ hP)]
    congr 1
    push_cast
    ring
  have next := ph_pad flip 1
  rw [Function.iterate_one, grow] at next
  have e2 : τ + g = ((k + 2 : ℕ) : ℤ) * g := by
    rw [hτ]
    push_cast
    ring
  rwa [e2] at next

/-- One block moves one column to the right, when the next one is at least five columns on. -/
private theorem bh_goes_shift {f : LocalRule} {hq : f 0 0 0 = 0} (hf : BHAgrees f hq) {g : ℕ}
    (hg : 0 < g) {P : Finset ℤ} {p : ℤ} (hp : p ∈ P) (hfar : ∀ q ∈ P, p < q → p + 5 ≤ q) :
    BHGoes f hq g P (insert (p + 1) (P.erase p)) := by
  have mem : ∀ a, a ∈ insert (p + 1) (P.erase p) ↔ a = p + 1 ∨ a ≠ p ∧ a ∈ P := by
    intro a
    rw [Finset.mem_insert, Finset.mem_erase]
  refine bh_move hf hg (e := p + 1) (Finset.mem_insert_self _ _) (fun h a ha b hb hab => ?_)
    (fun h τ => ?_)
  · rw [mem] at ha hb
    rcases ha with rfl | ⟨ha1, ha⟩ <;> rcases hb with rfl | ⟨hb1, hb⟩
    · omega
    · have := hfar b hb (by omega)
      omega
    · rcases lt_trichotomy a p with c | c | c
      · have := h a ha p hp c
        omega
      · exact absurd c ha1
      · have := hfar a ha c
        omega
    · exact h a ha b hb hab
  · refine bh_card_le_one _ _ (p - τ) fun i hi => ?_
    rw [ph_update_apply, bhForm_apply, bhForm_apply]
    have p1 : p + 1 ∉ P := fun hm => by
      have := hfar _ hm (by omega)
      omega
    have p2 : p + 2 ∉ P := fun hm => by
      have := hfar _ hm (by omega)
      omega
    have hc : i + τ ≠ p := by omega
    split_ifs with c
    · have c' : i + τ = p + 2 := by omega
      rw [c', bh_column_zero p2 (by rwa [show p + 2 - 1 = p + 1 by ring])]
    have c' : i + τ ≠ p + 2 := by omega
    refine ite_cond_congr (propext ?_)
    rw [mem, mem]
    constructor
    · rintro ((h1 | h1) | (h1 | h1))
      · refine Or.inr ?_
        rwa [h1, add_sub_cancel_right]
      · exact Or.inl h1.2
      · omega
      · exact Or.inr h1.2
    · rintro (h1 | h1)
      · exact Or.inl (Or.inr ⟨hc, h1⟩)
      · by_cases c1 : i + τ = p + 1
        · exact Or.inl (Or.inl c1)
        · exact Or.inr (Or.inr ⟨by omega, h1⟩)

/-- One block adds a column four or more columns after all the others. -/
private theorem bh_goes_add {f : LocalRule} {hq : f 0 0 0 = 0} (hf : BHAgrees f hq) {g : ℕ}
    (hg : 0 < g) {P : Finset ℤ} {c : ℤ} (hc : ∀ p ∈ P, p + 4 ≤ c) :
    BHGoes f hq g P (insert c P) := by
  refine bh_move hf hg (e := c) (Finset.mem_insert_self _ _) (fun h a ha b hb hab => ?_)
    (fun _ τ => ?_)
  · rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · omega
    · have := hc b hb
      omega
    · exact hc a ha
    · exact h a ha b hb hab
  · refine bh_card_le_one _ _ (c - τ) fun i hi => ?_
    have hc0 : i + τ ≠ c := by omega
    have c0 : c ∉ P := fun hm => by
      have := hc _ hm
      omega
    have c1 : c + 1 ∉ P := fun hm => by
      have := hc _ hm
      omega
    rw [ph_update_apply, bhForm_apply, bhForm_apply]
    split_ifs with d
    · have d' : i + τ = c + 1 := by omega
      rw [d', bh_column_zero c1 (by rwa [add_sub_cancel_right])]
    have d' : i + τ ≠ c + 1 := by omega
    refine ite_cond_congr (propext ?_)
    rw [Finset.mem_insert, Finset.mem_insert]
    constructor
    · rintro ((h1 | h1) | (h1 | h1))
      · exact absurd h1 hc0
      · exact Or.inl h1
      · omega
      · exact Or.inr h1
    · rintro (h1 | h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h1)

/-- One column is moved as far as `T`, when the columns after it are at least four beyond `T`. -/
private theorem bh_goes_far {f : LocalRule} {hq : f 0 0 0 = 0} (hf : BHAgrees f hq) {g : ℕ}
    (hg : 0 < g) {T : ℤ} {P : Finset ℤ} {p : ℤ} (hp : p ∈ P) (hpT : p ≤ T)
    (hfar : ∀ q ∈ P, p < q → T + 4 ≤ q) : BHGoes f hq g P (insert T (P.erase p)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, T = p + n := ⟨(T - p).toNat, by omega⟩
  induction n generalizing P p with
  | zero =>
    obtain rfl : T = p := by omega
    rw [Finset.insert_erase hp]
    exact bh_goes_refl f hq g P
  | succ n ih =>
    have p1 : p + 1 ∉ P.erase p := fun hm => by
      have := hfar _ (Finset.mem_of_mem_erase hm) (by omega)
      omega
    have first := bh_goes_shift hf hg hp (fun q hq' h => by
      have := hfar q hq' h
      omega)
    have rest := ih (P := insert (p + 1) (P.erase p)) (p := p + 1) (Finset.mem_insert_self _ _)
      (by omega) (fun q hq' h => by
        rcases Finset.mem_insert.1 hq' with rfl | hq'
        · omega
        · exact hfar q (Finset.mem_of_mem_erase hq') (by omega))
      (by omega)
    rw [Finset.erase_insert p1] at rest
    exact bh_goes_trans first rest

/-- The columns `M`, `M + 4`, …, `n` of them. -/
private def bhRow (M : ℤ) (n : ℕ) : Finset ℤ := (Finset.range n).image fun j : ℕ => M + 4 * (j : ℤ)

/-- The columns up to `M` are moved, rightmost first, to the row beginning at `M`. -/
private theorem bh_goes_row {f : LocalRule} {hq : f 0 0 0 = 0} (hf : BHAgrees f hq) {g : ℕ}
    (hg : 0 < g) (M : ℤ) (n : ℕ) (P S : Finset ℤ) (hn : P.card = n) (hP : ∀ p ∈ P, p ≤ M)
    (hS : ∀ s ∈ S, M + 4 * (n : ℤ) ≤ s) (hsep : BHSep (P ∪ S)) :
    BHGoes f hq g (P ∪ S) (bhRow M n ∪ S) := by
  induction n generalizing P S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    exact bh_goes_refl f hq g _
  | succ n ih =>
    have ne : P.Nonempty := Finset.card_pos.1 (by omega)
    set m := P.max' ne with hm
    have mP : m ∈ P := P.max'_mem ne
    have mM := hP m mP
    set T : ℤ := M + 4 * (n : ℤ) with hT
    have hS' : ∀ s ∈ S, T + 4 ≤ s := fun s hs => by
      have := hS s hs
      push_cast at this
      omega
    have mS : m ∉ S := fun h => by
      have := hS' m h
      omega
    have first : BHGoes f hq g (P ∪ S) (insert T ((P ∪ S).erase m)) := by
      refine bh_goes_far hf hg (Finset.mem_union_left _ mP) (by omega) (fun q hq' h => ?_)
      rcases Finset.mem_union.1 hq' with hq' | hq'
      · have := P.le_max' q hq'
        omega
      · exact hS' q hq'
    have eq : insert T ((P ∪ S).erase m) = P.erase m ∪ insert T S := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem mS, Finset.union_insert]
    have low : ∀ a ∈ P.erase m, a + 4 ≤ m := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_erase.1 ha
      have h1 := P.le_max' a ha2
      exact hsep a (Finset.mem_union_left _ ha2) m (Finset.mem_union_left _ mP) (by omega)
    have sep' : BHSep (P.erase m ∪ insert T S) := by
      intro a ha b hb hab
      rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
      · exact hsep a (Finset.mem_union_left _ (Finset.mem_of_mem_erase ha)) b
          (Finset.mem_union_left _ (Finset.mem_of_mem_erase hb)) hab
      · have h1 := low a ha
        rcases Finset.mem_insert.1 hb with rfl | hb
        · omega
        · have := hS' b hb
          omega
      · have h1 := low b hb
        rcases Finset.mem_insert.1 ha with rfl | ha
        · omega
        · have := hS' a ha
          omega
      · rcases Finset.mem_insert.1 ha with rfl | ha <;>
          rcases Finset.mem_insert.1 hb with rfl | hb
        · omega
        · exact hS' b hb
        · have := hS' a ha
          omega
        · exact hsep a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) hab
    have rest := ih (P.erase m) (insert T S) (by rw [Finset.card_erase_of_mem mP]; omega)
      (fun p hp => hP p (Finset.mem_of_mem_erase hp)) (fun s hs => by
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact le_rfl
        · have := hS' s hs
          omega) sep'
    have row : bhRow M n ∪ insert T S = bhRow M (n + 1) ∪ S := by
      unfold bhRow
      rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert, Finset.insert_union]
    rw [eq] at first
    rw [← row]
    exact bh_goes_trans first rest

/-- Columns are added one at a time. -/
private theorem bh_goes_more {f : LocalRule} {hq : f 0 0 0 = 0} (hf : BHAgrees f hq) {g : ℕ}
    (hg : 0 < g) {P : Finset ℤ} (hP : BHSep P) (n : ℕ) :
    ∃ Q : Finset ℤ, Q.card = P.card + n ∧ BHSep Q ∧ BHGoes f hq g P Q := by
  induction n with
  | zero => exact ⟨P, rfl, hP, bh_goes_refl f hq g P⟩
  | succ n ih =>
    obtain ⟨Q, hn, hQ, go⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ p ∈ Q, p + 4 ≤ c := by
      obtain ⟨b, hb⟩ := Q.bddAbove
      exact ⟨b + 4, fun p hp => by have := hb hp; omega⟩
    have cQ : c ∉ Q := fun h => by
      have := hc c h
      omega
    refine ⟨insert c Q, by rw [Finset.card_insert_of_notMem cQ, hn, add_assoc], ?_,
      bh_goes_trans go (bh_goes_add hf hg hc)⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
    · omega
    · have := hc b hb
      omega
    · have := hc a ha
      omega
    · exact hQ a ha b hb hab

private theorem bh_le_diam {s : FiniteConfiguration} {a b : ℤ} (ha : s a ≠ 0) (hb : s b ≠ 0) :
    (b - a).toNat + 1 ≤ FiniteConfiguration.diam s := by
  have hne : s.support.Nonempty := ⟨a, Finsupp.mem_support_iff.mpr ha⟩
  have h1 := Finset.min'_le s.support a (Finsupp.mem_support_iff.mpr ha)
  have h2 := Finset.le_max' s.support b (Finsupp.mem_support_iff.mpr hb)
  unfold FiniteConfiguration.diam
  rw [dite_eq_left hne]
  omega

/-- **Every orbit of rule `14` ends by moving left unchanged**: from some time on a step is the
translation by one cell. -/
private theorem bh_settle (y : FiniteConfiguration) :
    ∃ T0 : ℕ, ∀ T, T0 ≤ T → ∀ i : ℤ,
      f14 ((finRule f14 hq14)^[T] y (i - 1)) ((finRule f14 hq14)^[T] y i)
        ((finRule f14 hq14)^[T] y (i + 1)) = (finRule f14 hq14)^[T] y (i + 1) := by
  by_cases hy : y = 0
  · refine ⟨0, fun T _ i => ?_⟩
    rw [hy, Function.iterate_fixed (bh_finRule_zero _ _)]
    exact hq14
  set v : ℕ → FiniteConfiguration := fun t => (finRule f14 hq14)^[t] y with hv
  have rec_ : ∀ (t : ℕ) (i : ℤ), v (t + 1) i = f14 (v t (i - 1)) (v t i) (v t (i + 1)) := by
    intro t i
    simp only [hv, Function.iterate_succ_apply', finRule_apply]
  obtain ⟨l, hl⟩ := bh_exists_left hy
  have left : ∀ (t : ℕ) (i : ℤ), i < l - t → v t i = 0 := fun t =>
    iterate_left_zero hl.1 t
  have front : ∀ t : ℕ, v t (l - t) = 1 := by
    intro t
    induction t with
    | zero => simpa [hv] using hl.2.1
    | succ t ih =>
      rw [rec_, left t _ (by omega), left t _ (by omega),
        show l - ((t + 1 : ℕ) : ℤ) + 1 = l - t by push_cast; ring, ih]
      exact f14_tap
  set W := 5 * FiniteConfiguration.diam y + 6 with hW
  have far : ∀ (t : ℕ) (c : ℤ), l + (W : ℤ) ≤ c → v t (c - t) = 0 := by
    intro t c hc
    by_contra h
    have h1 := bh_le_diam (s := v t) (a := l - t) (b := c - t) (by rw [front]; exact one_ne_zero) h
    have h2 := diam_iterate_le_of_leftClear (hq := hq14) f14_leftClear f14_tap y t
    simp only [hv] at h1
    omega
  have settle : ∀ n : ℕ, ∃ T : ℕ, ∀ c : ℤ, c < l + n → ∀ t, T ≤ t →
      v (t + 1) (c - (t + 1 : ℕ)) = v t (c - t) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, fun c hc t _ => ?_⟩
      rw [left _ _ (by omega), left _ _ (by omega)]
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨T + 1, fun c hc t ht => ?_⟩
      by_cases hcn : c < l + n
      · exact hT c hcn t (by omega)
      have const : ∀ d : ℤ, d < l + n → ∀ s, T ≤ s → v s (d - s) = v T (d - T) := by
        intro d hd s hs
        induction s, hs using Nat.le_induction with
        | base => rfl
        | succ s hs ihs => rw [hT d hd s hs, ihs]
      have step : ∀ s : ℕ, v (s + 1) (c - (s + 1 : ℕ))
          = f14 (v s (c - 2 - s)) (v s (c - 1 - s)) (v s (c - s)) := by
        intro s
        rw [rec_]
        congr 2 <;> push_cast <;> ring
      have c2 := const (c - 2) (by omega)
      have c1 := const (c - 1) (by omega)
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have hu : T ≤ u := by omega
      have e1 := step u
      have e2 := step (u + 1)
      rw [c2 u hu, c1 u hu] at e1
      rw [c2 (u + 1) (by omega), c1 (u + 1) (by omega)] at e2
      have idem : ∀ a b z : ZMod 2, f14 a b (f14 a b z) = f14 a b z := by decide
      rw [e2, e1]
      exact idem _ _ _
  obtain ⟨T, hT⟩ := settle W
  refine ⟨T, fun t ht i => ?_⟩
  have all : v (t + 1) (i - 1) = v t i := by
    have e1 : i + (t : ℤ) - ((t + 1 : ℕ) : ℤ) = i - 1 := by push_cast; ring
    have e2 : i + (t : ℤ) - t = i := by ring
    by_cases hc : i + (t : ℤ) < l + W
    · have := hT (i + t) hc t ht
      rwa [e1, e2] at this
    · have h1 := far (t + 1) (i + t) (by omega)
      have h2 := far t (i + t) (by omega)
      rw [e1] at h1
      rw [e2] at h2
      rw [h1, h2]
  have h := rec_ t (i - 1)
  rw [all, sub_add_cancel] at h
  have shifted : ∀ j : ℤ, f14 (v t (j - 1)) (v t j) (v t (j + 1)) = v t (j + 1) := by
    intro j
    have e1 : j + 1 + (t : ℤ) - ((t + 1 : ℕ) : ℤ) = j := by push_cast; ring
    have e2 : j + 1 + (t : ℤ) - t = j + 1 := by ring
    rw [← rec_ t j]
    by_cases hc : j + 1 + (t : ℤ) < l + W
    · have := hT (j + 1 + t) hc t ht
      rwa [e1, e2] at this
    · have h1 := far (t + 1) (j + 1 + t) (by omega)
      have h2 := far t (j + 1 + t) (by omega)
      rw [e1] at h1
      rw [e2] at h2
      rw [h1, h2]
  exact shifted i

/-- A state that a step of rule `14` translates, with no three in a row, is a form with its
columns at least four apart. -/
private theorem bh_form_of_moving (s : FiniteConfiguration)
    (hs : ∀ i : ℤ, f14 (s (i - 1)) (s i) (s (i + 1)) = s (i + 1)) (τ : ℤ) :
    ∃ P, BHSep P ∧ s = bhForm τ P := by
  have k1 : ∀ a b c : ZMod 2, f14 a b c = c → a = 1 → c = 0 := by decide
  have k2 : ∀ a b c : ZMod 2, f14 a b c = c → a = 0 → b = 1 → c = 1 := by decide
  have h1 : ∀ i j : ℤ, j = i + 2 → s i = 1 → s j = 0 := by
    intro i j hj h
    have := k1 _ _ _ (hs (i + 1)) (by rwa [add_sub_cancel_right])
    rwa [show i + 1 + 1 = j by omega] at this
  have h2 : ∀ i : ℤ, s (i - 1) = 0 → s i = 1 → s (i + 1) = 1 := fun i h h' =>
    k2 _ _ _ (hs i) h h'
  set P := (s.support.filter fun i => s (i - 1) = 0).image (fun i => i + τ) with hP
  have mem : ∀ c : ℤ, c ∈ P ↔ s (c - τ) = 1 ∧ s (c - τ - 1) = 0 := by
    intro c
    rw [hP, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hi
      rw [add_sub_cancel_right]
      exact ⟨bh_eq_one (Finsupp.mem_support_iff.1 a), b⟩
    · rintro ⟨a, b⟩
      exact ⟨c - τ, Finset.mem_filter.2
        ⟨Finsupp.mem_support_iff.2 (by rw [a]; exact one_ne_zero), b⟩, by ring⟩
  refine ⟨P, fun a ha b hb hab => ?_, Finsupp.ext fun i => ?_⟩
  · rw [mem] at ha hb
    obtain ⟨a1, a2⟩ := ha
    obtain ⟨b1, b2⟩ := hb
    have next := h2 _ a2 a1
    by_contra hc
    rcases (by omega : b = a + 1 ∨ b = a + 2 ∨ b = a + 3) with rfl | rfl | rfl
    · rw [show a + 1 - τ - 1 = a - τ by ring, a1] at b2
      exact absurd b2 (by decide)
    · rw [h1 (a - τ) _ (by ring) a1] at b1
      exact absurd b1 (by decide)
    · rw [h1 (a - τ + 1) _ (by ring) next] at b1
      exact absurd b1 (by decide)
  · rw [bhForm_apply]
    have e1 : i + τ - τ = i := by ring
    have e2 : i + τ - 1 - τ = i - 1 := by ring
    rcases bh_zmod2 (s i) with h | h
    · rw [h, bh_column_zero]
      · rw [mem, e1, h]
        exact fun c => absurd c.1 (by decide)
      · rw [mem, e2]
        intro ⟨a, b⟩
        have := h2 _ b a
        rw [sub_add_cancel, h] at this
        exact absurd this (by decide)
    · rw [h, eq_comm, bh_column_one, mem, mem, e1, e2]
      rcases bh_zmod2 (s (i - 1)) with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · refine Or.inr ⟨h', ?_⟩
        by_contra hc
        have := h1 (i - 1 - 1) i (by ring) (bh_eq_one hc)
        rw [h] at this
        exact absurd this (by decide)

/-- Every run is brought to a form. -/
private theorem bh_exists_at (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : ∀ a b c, f a b c = 1 → a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1)
    (hag : BHAgrees f hq) {g : ℕ} (hg : 0 < g) (x : FiniteConfiguration) :
    ∃ k P, BHAt f hq g x k P := by
  obtain ⟨k, y, run, hy⟩ := bh_exists_noTriple f hq hf g x
  obtain ⟨T0, hT⟩ := bh_settle y
  have run' := ph_pad run T0
  rw [← Function.iterate_mul, bh_iterate_agrees hag hy] at run'
  have le : T0 ≤ g * T0 := Nat.le_mul_of_pos_left _ hg
  obtain ⟨P, hP, e⟩ := bh_form_of_moving _ (hT _ le) (((k + T0 : ℕ) : ℤ) * g)
  rw [e] at run'
  exact ⟨k + T0, P, hP, run'⟩

/-- **The rules `14` and `142` bring any two finite starts to one state under a flip after every
`g`-th step**: if `0 0 1`, `0 1 0` and `0 1 1` give `1` and `1 0 0`, `1 0 1` and `1 1 0` give
`0`, any two finite starts are brought to one state, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_of_matching (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : f 0 0 1 = 1) (h010 : f 0 1 0 = 1) (h011 : f 0 1 1 = 1)
    (h100 : f 1 0 0 = 0) (h101 : f 1 0 1 = 0) (h110 : f 1 1 0 = 0)
    {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z := by
  have values : ∀ a b c : ZMod 2, ¬ (a = 1 ∧ b = 1 ∧ c = 1) → f a b c = f14 a b c := by
    intro a b c h
    rcases bh_zmod2 a with rfl | rfl <;> rcases bh_zmod2 b with rfl | rfl <;>
      rcases bh_zmod2 c with rfl | rfl <;>
      first
      | exact absurd ⟨rfl, rfl, rfl⟩ h
      | exact hq
      | exact h001
      | exact h010
      | exact h011
      | exact h100
      | exact h101
      | exact h110
  have hf : ∀ a b c, f a b c = 1 → a = 0 ∧ (b = 1 ∨ c = 1) ∨ a = 1 ∧ b = 1 ∧ c = 1 := by
    intro a b c h
    by_cases c3 : a = 1 ∧ b = 1 ∧ c = 1
    · exact Or.inr c3
    · exact bh_values14 a b c (values a b c c3 ▸ h)
  have hag : BHAgrees f hq := by
    intro w hw
    ext i
    rw [finRule_apply, finRule_apply]
    exact values _ _ _ (hw i)
  obtain ⟨k, P, hP⟩ := bh_exists_at f hq hf hag hg x
  obtain ⟨l, Q, hQ⟩ := bh_exists_at f hq hf hag hg y
  set n := max P.card Q.card with hn
  obtain ⟨P', cP, sP, gP⟩ := bh_goes_more hag hg hP.1 (n - P.card)
  obtain ⟨Q', cQ, sQ, gQ⟩ := bh_goes_more hag hg hQ.1 (n - Q.card)
  obtain ⟨M, hM⟩ := (P' ∪ Q').bddAbove
  have row : ∀ R : Finset ℤ, R ⊆ P' ∪ Q' → R.card = n → BHSep R →
      BHGoes f hq g R (bhRow M n) := by
    intro R hR hc hs
    have := bh_goes_row hag hg M n R ∅ hc (fun p hp => hM (hR hp)) (by simp)
      (by rwa [Finset.union_empty])
    rwa [Finset.union_empty, Finset.union_empty] at this
  have goP := bh_goes_trans gP (row P' Finset.subset_union_left (by omega) sP)
  have goQ := bh_goes_trans gQ (row Q' Finset.subset_union_right (by omega) sQ)
  obtain ⟨d, hd⟩ := goP x k hP
  obtain ⟨e, he⟩ := goQ y l hQ
  have a := bh_at_add hag hd (l + e)
  have b := bh_at_add hag he (k + d)
  rw [add_comm (l + e)] at b
  exact ⟨_, _, a.2, b.2⟩

/-- The hypotheses of `exists_reachesWithHits_common_of_matching` hold together at rule `142`. -/
theorem exists_reachesWithHits_common_of_matching_nonvacuous :
    ∃ (n : Fin 256) (g : ℕ), n = 142 ∧ LocalRule.ofWolfram n 0 0 0 = 0 ∧
      LocalRule.ofWolfram n 0 0 1 = 1 ∧ LocalRule.ofWolfram n 0 1 0 = 1 ∧
      LocalRule.ofWolfram n 0 1 1 = 1 ∧ LocalRule.ofWolfram n 1 0 0 = 0 ∧
      LocalRule.ofWolfram n 1 0 1 = 0 ∧ LocalRule.ofWolfram n 1 1 0 = 0 ∧ 0 < g :=
  ⟨142, 1, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, one_pos⟩

/-! ## By number -/

/-- Rule `166`, read at any rule equal to `f166`. -/
private theorem bh_common_of_eq_f166 (f : LocalRule) (hq : f 0 0 0 = 0) (e : f = f166) {g : ℕ}
    (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z := by
  subst e
  exact bh_common_of_cleared (exists_forall_reachesWithHits_zero_f166 hg x)
    (exists_forall_reachesWithHits_zero_f166 hg y)

/-- The mirror theorem, read at any rule equal to the mirror rule. -/
private theorem bh_common_of_mirror_eq (f f' : LocalRule) (hq : f 0 0 0 = 0) (hq' : f' 0 0 0 = 0)
    (e : LocalRule.mirrorRule f = f') (g : ℕ)
    (h : ∀ x y : FiniteConfiguration,
      ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z)
    (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f' hq')^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f' hq')^[g]) y k z := by
  subst e
  exact exists_reachesWithHits_common_mirrorRule f hq g h x y

private theorem bh_numbers : ∀ n : Fin 256,
    n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 84, 90, 102, 116, 134, 142, 146, 148, 156,
      166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248, 250, 252,
      254} : Finset (Fin 256)) →
    n ∈ ({18, 28, 38, 46, 50, 52, 60, 70, 90, 102, 116, 146, 156, 174, 178, 198, 202, 206, 216,
      218, 220, 222, 234, 238, 244, 248, 250, 252, 254} : Finset (Fin 256)) ∨
      n = 6 ∨ n = 134 ∨ n = 14 ∨ n = 142 ∨ n = 166 ∨ n = 20 ∨ n = 148 ∨ n = 180 ∨ n = 84 ∨
      n = 212 := by
  decide +kernel

/-- **By number, with the ten bounded rules**: at the rules of
`exists_reachesWithHits_common_ofWolfram_of_mem` and at `6`, `14`, `20`, `84`, `134`, `142`,
`148`, `166`, `180` and `212`, any two finite starts are brought to one state under a flip after
every `g`-th step, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded {n : Fin 256}
    (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (h : (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∨
      n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 84, 90, 102, 116, 134, 142, 146, 148, 156,
        166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248, 250, 252,
        254} : Finset (Fin 256)))
    {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z := by
  have old := fun h => exists_reachesWithHits_common_ofWolfram_of_mem (n := n) hq h hg x y
  rcases h with h | h | h
  · exact old (Or.inl h)
  · exact old (Or.inr (Or.inl h))
  have removal : LocalRule.ofWolfram n 0 0 1 = 1 ∧ LocalRule.ofWolfram n 0 1 0 = 1 ∧
      LocalRule.ofWolfram n 0 1 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0 ∧
      LocalRule.ofWolfram n 1 0 1 = 0 ∧ LocalRule.ofWolfram n 1 1 0 = 0 →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun ⟨a, b, c, d, e, f⟩ => bh_common_of_cleared
      (exists_forall_reachesWithHits_zero_of_removal _ hq a b c d e f hg x)
      (exists_forall_reachesWithHits_zero_of_removal _ hq a b c d e f hg y)
  have matching : LocalRule.ofWolfram n 0 0 1 = 1 ∧ LocalRule.ofWolfram n 0 1 0 = 1 ∧
      LocalRule.ofWolfram n 0 1 1 = 1 ∧ LocalRule.ofWolfram n 1 0 0 = 0 ∧
      LocalRule.ofWolfram n 1 0 1 = 0 ∧ LocalRule.ofWolfram n 1 1 0 = 0 →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun ⟨a, b, c, d, e, f⟩ =>
      exists_reachesWithHits_common_of_matching _ hq a b c d e f hg x y
  have mirrored : ∀ m : Fin 256, ∀ hm : LocalRule.ofWolfram m 0 0 0 = 0,
      LocalRule.mirrorRule (LocalRule.ofWolfram m) = LocalRule.ofWolfram n →
      (∀ u v : FiniteConfiguration,
        ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram m) hm)^[g]) u k z ∧
          ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram m) hm)^[g]) v k z) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun m hm e H => bh_common_of_mirror_eq _ _ hm hq e g H x y
  have mremoval : ∀ m : Fin 256, LocalRule.ofWolfram m 0 0 0 = 0 →
      LocalRule.mirrorRule (LocalRule.ofWolfram m) = LocalRule.ofWolfram n →
      LocalRule.ofWolfram m 0 0 1 = 1 ∧ LocalRule.ofWolfram m 0 1 0 = 1 ∧
        LocalRule.ofWolfram m 0 1 1 = 0 ∧ LocalRule.ofWolfram m 1 0 0 = 0 ∧
        LocalRule.ofWolfram m 1 0 1 = 0 ∧ LocalRule.ofWolfram m 1 1 0 = 0 →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun m hm e ⟨a, b, c, d, e', f⟩ => mirrored m hm e fun u v => bh_common_of_cleared
      (exists_forall_reachesWithHits_zero_of_removal _ hm a b c d e' f hg u)
      (exists_forall_reachesWithHits_zero_of_removal _ hm a b c d e' f hg v)
  have mmatching : ∀ m : Fin 256, LocalRule.ofWolfram m 0 0 0 = 0 →
      LocalRule.mirrorRule (LocalRule.ofWolfram m) = LocalRule.ofWolfram n →
      LocalRule.ofWolfram m 0 0 1 = 1 ∧ LocalRule.ofWolfram m 0 1 0 = 1 ∧
        LocalRule.ofWolfram m 0 1 1 = 1 ∧ LocalRule.ofWolfram m 1 0 0 = 0 ∧
        LocalRule.ofWolfram m 1 0 1 = 0 ∧ LocalRule.ofWolfram m 1 1 0 = 0 →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun m hm e ⟨a, b, c, d, e', f⟩ => mirrored m hm e fun u v =>
      exists_reachesWithHits_common_of_matching _ hm a b c d e' f hg u v
  have known : n ∈ ({18, 28, 38, 46, 50, 52, 60, 70, 90, 102, 116, 146, 156, 174, 178, 198, 202,
        206, 216, 218, 220, 222, 234, 238, 244, 248, 250, 252, 254} : Finset (Fin 256)) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun h => old (Or.inr (Or.inr h))
  have e166 : LocalRule.ofWolfram 166 = f166 := by
    funext a b c
    revert a b c
    decide +kernel
  have split := bh_numbers n h
  have mirror_eq : ∀ m : Fin 256, (∀ a b c, LocalRule.ofWolfram m c b a
      = LocalRule.ofWolfram n a b c) →
      LocalRule.mirrorRule (LocalRule.ofWolfram m) = LocalRule.ofWolfram n := by
    intro m hm
    funext a b c
    exact hm a b c
  rcases split with h | rfl | rfl | rfl | rfl | h | rfl | rfl | h | rfl | rfl
  · exact known h
  · exact removal (by decide +kernel)
  · exact removal (by decide +kernel)
  · exact matching (by decide +kernel)
  · exact matching (by decide +kernel)
  · exact bh_common_of_eq_f166 _ hq (h ▸ e166) hg x y
  · exact mremoval 6 (by decide +kernel) (mirror_eq 6 (by decide +kernel)) (by decide +kernel)
  · exact mremoval 134 (by decide +kernel) (mirror_eq 134 (by decide +kernel))
      (by decide +kernel)
  · have hm : LocalRule.ofWolfram 166 0 0 0 = 0 := by decide +kernel
    exact mirrored 166 hm (mirror_eq 166 (h ▸ by decide +kernel))
      fun u v => bh_common_of_eq_f166 _ hm e166 hg u v
  · exact mmatching 14 (by decide +kernel) (mirror_eq 14 (by decide +kernel)) (by decide +kernel)
  · exact mmatching 142 (by decide +kernel) (mirror_eq 142 (by decide +kernel))
      (by decide +kernel)

/-- The hypotheses of `exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded` hold together at
rule `166`, which meets neither of the first two alternatives. -/
theorem exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded_nonvacuous :
    ∃ (n : Fin 256) (g : ℕ), n = 166 ∧ LocalRule.ofWolfram n 0 0 0 = 0 ∧
      ¬ (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∧
      ¬ (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∧
      n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 84, 90, 102, 116, 134, 142, 146, 148, 156,
        166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248, 250, 252,
        254} : Finset (Fin 256)) ∧ 0 < g :=
  ⟨166, 1, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide, one_pos⟩

/-- **Exactly `95` of the elementary rules** are of the kinds of
`exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded`. -/
theorem card_common_rules_of_mem_or_bounded :
    (Finset.univ.filter fun n : Fin 256 =>
      LocalRule.ofWolfram n 0 0 0 = 0 ∧
        ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
          (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
            ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤
              (LocalRule.ofWolfram m a b c).val) ∨
          n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 84, 90, 102, 116, 134, 142, 146, 148,
            156, 166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248,
            250, 252, 254} : Finset (Fin 256)))).card = 95 := by
  decide +kernel

end ECA

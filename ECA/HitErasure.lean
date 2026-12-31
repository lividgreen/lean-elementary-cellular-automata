module

public import ECA.WolframSymmetries

/-!
# One state for every start under a flip of at most one cell a step
([RuleSpace] §6 Proposition 6.4)

A rule is run with a flip of at most one cell after each step (`ReachesWithHits`).

* `exists_forall_reachesWithHits` — at every quiescent elementary rule and for every `r`, one state
  is reached in exactly `4 * r + 6` steps from all the finite states on `r` cells in a row.
* `exists_forall_mem_reachesWithHits` — the same for any finite set of states, at some number of
  steps.
* `not_exists_reading_of_hits` — from some number of steps on no function of the state tells any two
  starts apart.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## Runs with flips -/

/-- `z` is reached from `x` in `k` steps of `U` with at most one cell flipped after each step. -/
def ReachesWithHits (U : FiniteConfiguration → FiniteConfiguration) (x : FiniteConfiguration) :
    ℕ → FiniteConfiguration → Prop
  | 0, z => z = x
  | k + 1, z => ∃ y, ReachesWithHits U x k y ∧ (z - U y).support.card ≤ 1

/-- The run with no flip is a run. -/
theorem reachesWithHits_iterate (U : FiniteConfiguration → FiniteConfiguration)
    (x : FiniteConfiguration) (k : ℕ) : ReachesWithHits U x k (U^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ⟨U^[k] x, ih, ?_⟩
    rw [Function.iterate_succ_apply', sub_self]
    simp

/-- Runs compose: a run of `j + k` steps is a run of `j` steps followed by one of `k`. -/
theorem reachesWithHits_add_iff {U : FiniteConfiguration → FiniteConfiguration}
    {x z : FiniteConfiguration} {j k : ℕ} : ReachesWithHits U x (j + k) z ↔
      ∃ y, ReachesWithHits U x j y ∧ ReachesWithHits U y k z := by
  induction k generalizing z with
  | zero =>
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨y, h1, h2⟩ => by
      change z = y at h2
      subst h2
      exact h1⟩
  | succ k ih =>
    constructor
    · rintro ⟨w, hw, hc⟩
      obtain ⟨y, h1, h2⟩ := ih.1 hw
      exact ⟨y, h1, w, h2, hc⟩
    · rintro ⟨y, h1, w, h2, hc⟩
      exact ⟨w, ih.2 ⟨y, h1, h2⟩, hc⟩

/-- **With the identity for a rule** the states reached in `k` steps are those within `k` flips. -/
theorem reachesWithHits_id_iff {x z : FiniteConfiguration} {k : ℕ} :
    ReachesWithHits id x k z ↔ (z - x).support.card ≤ k := by
  induction k generalizing z with
  | zero =>
    change z = x ↔ _
    rw [Nat.le_zero, Finset.card_eq_zero, Finsupp.support_eq_empty, sub_eq_zero]
  | succ k ih =>
    constructor
    · rintro ⟨y, hy, hc⟩
      have h1 := ih.1 hy
      have e : z - x = (z - y) + (y - x) := by abel
      rw [e]
      exact (Finset.card_le_card Finsupp.support_add).trans
        ((Finset.card_union_le _ _).trans (by simp only [id] at hc; omega))
    · intro h
      rcases (z - x).support.eq_empty_or_nonempty with he | ⟨i, hi⟩
      · have : z = x := sub_eq_zero.1 (Finsupp.support_eq_empty.1 he)
        subst this
        exact ⟨z, ih.2 (by simp), by simp⟩
      · refine ⟨z - Finsupp.single i ((z - x) i), ih.2 ?_, ?_⟩
        · have e : z - Finsupp.single i ((z - x) i) - x = (z - x).erase i := by
            rw [Finsupp.erase_eq_sub_single]
            abel
          rw [e, Finsupp.support_erase, Finset.card_erase_of_mem hi]
          omega
        · simp only [id, sub_sub_cancel]
          exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

/-! ## Transport of runs, and padding -/

private theorem reachesWithHits_map {U V : FiniteConfiguration → FiniteConfiguration}
    (φ : FiniteConfiguration → FiniteConfiguration) (hsub : ∀ a b, φ (a - b) = φ a - φ b)
    (hcard : ∀ a, (φ a).support.card = a.support.card) (hstep : ∀ a, φ (U a) = V (φ a))
    {x z : FiniteConfiguration} {k : ℕ} (h : ReachesWithHits U x k z) :
    ReachesWithHits V (φ x) k (φ z) := by
  induction k generalizing z with
  | zero => exact congrArg φ h
  | succ k ih =>
    obtain ⟨y, hy, hc⟩ := h
    refine ⟨φ y, ih hy, ?_⟩
    rwa [← hstep, ← hsub, hcard]

private theorem he_translate_apply (k x : ℤ) (s : FiniteConfiguration) :
    FiniteConfiguration.translate k s x = s (x - k) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective k) s (x - k)
  rw [sub_add_cancel] at h
  exact h

private theorem he_reflect_apply (s : FiniteConfiguration) (x : ℤ) :
    FiniteConfiguration.reflect s x = s (-x) := by
  have h := Finsupp.mapDomain_apply_of_injective
    (neg_injective : Function.Injective (Neg.neg : ℤ → ℤ)) s (-x)
  rw [neg_neg] at h
  exact h

private theorem he_translate_sub (k : ℤ) (a b : FiniteConfiguration) :
    FiniteConfiguration.translate k (a - b)
      = FiniteConfiguration.translate k a - FiniteConfiguration.translate k b := by
  ext x
  rw [sub_apply, he_translate_apply, he_translate_apply, he_translate_apply,
    sub_apply]

private theorem he_reflect_sub (a b : FiniteConfiguration) :
    FiniteConfiguration.reflect (a - b)
      = FiniteConfiguration.reflect a - FiniteConfiguration.reflect b := by
  ext x
  rw [sub_apply, he_reflect_apply, he_reflect_apply, he_reflect_apply, sub_apply]

private theorem he_card_translate (k : ℤ) (a : FiniteConfiguration) :
    (FiniteConfiguration.translate k a).support.card = a.support.card := by
  unfold FiniteConfiguration.translate
  rw [Finsupp.mapDomain_support_of_injective (add_left_injective k)]
  exact Finset.card_image_of_injective _ (add_left_injective k)

private theorem he_card_reflect (a : FiniteConfiguration) :
    (FiniteConfiguration.reflect a).support.card = a.support.card := by
  unfold FiniteConfiguration.reflect
  rw [Finsupp.mapDomain_support_of_injective neg_injective]
  exact Finset.card_image_of_injective _ neg_injective

private theorem reachesWithHits_translate (f : LocalRule) (hq : f 0 0 0 = 0) (k : ℤ)
    {x z : FiniteConfiguration} {n : ℕ} (h : ReachesWithHits (finRule f hq) x n z) :
    ReachesWithHits (finRule f hq) (FiniteConfiguration.translate k x) n
      (FiniteConfiguration.translate k z) :=
  reachesWithHits_map (FiniteConfiguration.translate k) (he_translate_sub k) (he_card_translate k)
    (fun a => (LocalRule.finRule_translate f hq k a).symm) h

private theorem reachesWithHits_pad (U : FiniteConfiguration → FiniteConfiguration)
    {x z : FiniteConfiguration} {k d : ℕ} (h : ReachesWithHits U x k z) :
    ReachesWithHits U x (k + d) (U^[d] z) :=
  reachesWithHits_add_iff.2 ⟨z, h, reachesWithHits_iterate U z d⟩

/-- One state is reached, in one number of steps at most `4 * r + 6`, from all the states on the
cells `0, ..., r - 1`. -/
private def Erases (f : LocalRule) (hq : f 0 0 0 = 0) (r : ℕ) : Prop :=
  ∃ K ≤ 4 * r + 6, ∃ z, ∀ x : FiniteConfiguration, x.support ⊆ Finset.Ico 0 (r : ℤ) →
    ReachesWithHits (finRule f hq) x K z

private theorem erases_of_mirror (f : LocalRule) (hq : f 0 0 0 = 0) (r : ℕ)
    (h : Erases (mirrorRule f) hq r) : Erases f hq r := by
  obtain ⟨K, hK, z, hz⟩ := h
  refine ⟨K, hK, FiniteConfiguration.translate ((r : ℤ) - 1) (FiniteConfiguration.reflect z),
    fun x hx => ?_⟩
  have hx' : (FiniteConfiguration.translate ((r : ℤ) - 1)
      (FiniteConfiguration.reflect x)).support ⊆ Finset.Ico 0 (r : ℤ) := by
    intro i hi
    rw [Finsupp.mem_support_iff, he_translate_apply, he_reflect_apply] at hi
    have := Finset.mem_Ico.1 (hx (Finsupp.mem_support_iff.2 hi))
    exact Finset.mem_Ico.2 (by omega)
  have h1 := reachesWithHits_map (V := finRule f hq) FiniteConfiguration.reflect he_reflect_sub
    he_card_reflect (fun a => (LocalRule.finRule_mirrorRule_reflect (mirrorRule f) hq a).symm)
    (hz _ hx')
  have h2 := reachesWithHits_translate f hq ((r : ℤ) - 1) h1
  have e : FiniteConfiguration.translate ((r : ℤ) - 1) (FiniteConfiguration.reflect
      (FiniteConfiguration.translate ((r : ℤ) - 1) (FiniteConfiguration.reflect x))) = x := by
    ext i
    rw [he_translate_apply, he_reflect_apply, he_translate_apply, he_reflect_apply]
    congr 1
    ring
  rwa [e] at h2

/-! ## The rules that stay in their cells, and the two that keep the number of ones -/

private theorem erases_still (f : LocalRule) (hq : f 0 0 0 = 0) (h001 : f 0 0 1 = 0)
    (h100 : f 1 0 0 = 0) (r : ℕ) : Erases f hq r := by
  refine ⟨r, by omega, 0, fun x hx => ?_⟩
  let y : ℕ → FiniteConfiguration :=
    Nat.rec x fun t w => (finRule f hq w).erase ((r : ℤ) - (t + 1 : ℕ))
  have run : ∀ t, ReachesWithHits (finRule f hq) x t (y t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      refine ⟨y t, ih, ?_⟩
      change ((finRule f hq (y t)).erase ((r : ℤ) - (t + 1 : ℕ))
        - finRule f hq (y t)).support.card ≤ 1
      rw [Finsupp.erase_eq_sub_single, sub_sub_cancel_left, Finsupp.support_neg]
      exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
  have key : ∀ a : ZMod 2, f a 0 0 = 0 ∧ f 0 0 a = 0 := by
    intro a
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
    · exact ⟨hq, hq⟩
    · exact ⟨h100, h001⟩
  have stay : ∀ t ≤ r, ∀ i : ℤ, i < 0 ∨ (r : ℤ) - t ≤ i → y t i = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ i hi
      refine Finsupp.notMem_support_iff.1 fun hm => ?_
      have := Finset.mem_Ico.1 (hx hm)
      omega
    | succ t ih =>
      intro ht i hi
      have ih' := ih (by omega)
      change ((finRule f hq (y t)).erase ((r : ℤ) - (t + 1 : ℕ))) i = 0
      rw [Finsupp.erase_apply]
      split_ifs with hc
      · rfl
      rw [LocalRule.finRule_apply]
      rcases hi with hi | hi
      · rw [ih' (i - 1) (Or.inl (by omega)), ih' i (Or.inl hi)]
        exact (key _).2
      · rw [ih' i (Or.inr (by omega)), ih' (i + 1) (Or.inr (by omega))]
        exact (key _).1
  have zero : y r = 0 := by
    ext i
    exact stay r le_rfl i (by omega)
  exact zero ▸ run r

private theorem erases_conserving (f : LocalRule) (hq : f 0 0 0 = 0)
    (hc : ∀ s : FiniteConfiguration, (finRule f hq s).support.card = s.support.card) (r : ℕ) :
    Erases f hq r := by
  classical
  refine ⟨r, by omega, 0, fun x hx => ?_⟩
  let drop : FiniteConfiguration → FiniteConfiguration := fun w =>
    if h : w.support.Nonempty then w.erase h.choose else w
  have dcard : ∀ w : FiniteConfiguration, (drop w).support.card = w.support.card - 1 := by
    intro w
    simp only [drop]
    split_ifs with h
    · rw [Finsupp.support_erase, Finset.card_erase_of_mem h.choose_spec]
    · rw [Finset.not_nonempty_iff_eq_empty.1 h]
      rfl
  have dstep : ∀ w : FiniteConfiguration, (drop w - w).support.card ≤ 1 := by
    intro w
    simp only [drop]
    split_ifs with h
    · rw [Finsupp.erase_eq_sub_single, sub_sub_cancel_left, Finsupp.support_neg]
      exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
    · simp
  let y : ℕ → FiniteConfiguration := Nat.rec x fun _ w => drop (finRule f hq w)
  have run : ∀ t, ReachesWithHits (finRule f hq) x t (y t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => exact ⟨y t, ih, dstep _⟩
  have count : ∀ t, (y t).support.card ≤ r - t := by
    intro t
    induction t with
    | zero =>
      have := Finset.card_le_card hx
      rw [Int.card_Ico] at this
      change x.support.card ≤ r - 0
      omega
    | succ t ih =>
      change (drop (finRule f hq (y t))).support.card ≤ r - (t + 1)
      rw [dcard, hc]
      omega
  have zero : y r = 0 := by
    have := count r
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero, Finsupp.support_eq_empty] at this
    exact this
  exact zero ▸ run r

/-! ## Rule `178` -/

/-- The checkerboard: the value `1` at the cells with `i + t` even. -/
private def checker (i : ℤ) (t : ℕ) : ZMod 2 := if Even (i + (t : ℤ)) then 1 else 0

private theorem checker_succ (i : ℤ) (t : ℕ) : checker i (t + 1) = checker i t + 1 := by
  unfold checker
  have : Even (i + ((t + 1 : ℕ) : ℤ)) ↔ ¬ Even (i + (t : ℤ)) := by
    rw [Int.even_iff, Int.even_iff]; omega
  by_cases h : Even (i + (t : ℤ))
  · simp only [this, h]; decide
  · simp only [this, h]; decide

private theorem checker_sub_one (i : ℤ) (t : ℕ) : checker (i - 1) t = checker i t + 1 := by
  unfold checker
  have : Even (i - 1 + (t : ℤ)) ↔ ¬ Even (i + (t : ℤ)) := by
    rw [Int.even_iff, Int.even_iff]; omega
  by_cases h : Even (i + (t : ℤ))
  · simp only [this, h]; decide
  · simp only [this, h]; decide

private theorem checker_add_one (i : ℤ) (t : ℕ) : checker (i + 1) t = checker i t + 1 := by
  have h := checker_sub_one (i + 1) t
  rw [add_sub_cancel_right] at h
  rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem rule178_two : ∀ p a b c : ZMod 2,
    (a = p + 1 ∧ b = p) ∨ (a = p + 1 ∧ c = p + 1) ∨ (b = p ∧ c = p + 1) →
      LocalRule.ofWolfram 178 a b c = p + 1 := by
  decide +kernel

private theorem rule178_values : LocalRule.ofWolfram 178 0 0 1 = 1 ∧
    LocalRule.ofWolfram 178 1 0 1 = 1 ∧ LocalRule.ofWolfram 178 0 1 0 = 0 ∧
    LocalRule.ofWolfram 178 1 0 0 = 1 ∧ LocalRule.ofWolfram 178 0 0 0 = 0 := by
  decide +kernel

private theorem next_checker (hq : LocalRule.ofWolfram 178 0 0 0 = 0) (w : FiniteConfiguration)
    (i : ℤ) (t : ℕ)
    (h : (w (i - 1) = checker (i - 1) t ∧ w i = checker i t) ∨
      (w (i - 1) = checker (i - 1) t ∧ w (i + 1) = checker (i + 1) t) ∨
      (w i = checker i t ∧ w (i + 1) = checker (i + 1) t)) :
    finRule (LocalRule.ofWolfram 178) hq w i = checker i (t + 1) := by
  rw [checker_sub_one, checker_add_one] at h
  rw [LocalRule.finRule_apply, checker_succ]
  exact rule178_two _ _ _ _ h

/-- The flips of the run of rule `178`, at step `t`. -/
private noncomputable def flip178 (p t : ℕ) (w : FiniteConfiguration) : FiniteConfiguration :=
  if t = 1 then w + Finsupp.single (p : ℤ) 1
  else if t = 2 then w + Finsupp.single (-4) 1
  else if t ≤ p + 3 then w.update ((p : ℤ) + 1 - t) (checker ((p : ℤ) + 1 - t) t)
  else w

private theorem flip178_card (p t : ℕ) (w : FiniteConfiguration) :
    (flip178 p t w - w).support.card ≤ 1 := by
  have one : ∀ (a : ℤ) (v : FiniteConfiguration), (∀ i, i ≠ a → v i = 0) →
      v.support.card ≤ 1 := by
    intro a v hv
    refine (Finset.card_le_card (t := {a}) fun i hi => ?_).trans (by simp)
    rw [Finset.mem_singleton]
    by_contra hc
    exact Finsupp.mem_support_iff.1 hi (hv i hc)
  unfold flip178
  split_ifs
  · rw [add_sub_cancel_left]
    exact one (p : ℤ) _ fun i hi => Finsupp.single_eq_of_ne hi
  · rw [add_sub_cancel_left]
    exact one (-4) _ fun i hi => Finsupp.single_eq_of_ne hi
  · refine one ((p : ℤ) + 1 - t) _ fun i hi => ?_
    classical
    rw [sub_apply, Finsupp.coe_update, Function.update_of_ne hi, sub_self]
  · simp

private theorem erases_178 (hq : LocalRule.ofWolfram 178 0 0 0 = 0) (r : ℕ) :
    Erases (LocalRule.ofWolfram 178) hq r := by
  classical
  obtain ⟨p, hpr, hpr', hpodd⟩ : ∃ p : ℕ, r + 2 ≤ p ∧ p ≤ r + 3 ∧ p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · exact ⟨r + 3, by omega, by omega, by omega⟩
    · exact ⟨r + 2, by omega, by omega, by omega⟩
  set F := finRule (LocalRule.ofWolfram 178) hq with hF
  set y : FiniteConfiguration → ℕ → FiniteConfiguration :=
    fun x => Nat.rec x fun t w => flip178 p (t + 1) (F w) with hy
  have run : ∀ x t, ReachesWithHits F x t (y x t) := by
    intro x t
    induction t with
    | zero => rfl
    | succ t ih => exact ⟨y x t, ih, flip178_card _ _ _⟩
  have ysucc : ∀ x t, y x (t + 1) = flip178 p (t + 1) (F (y x t)) := fun _ _ => rfl
  have values := rule178_values
  have Fapply : ∀ (w : FiniteConfiguration) (i : ℤ),
      F w i = LocalRule.ofWolfram 178 (w (i - 1)) (w i) (w (i + 1)) := fun w i =>
    LocalRule.finRule_apply _ _ _ _
  -- the row at step `2`, the same for all the starts
  have base : ∀ x : FiniteConfiguration, x.support ⊆ Finset.Ico 0 (r : ℤ) →
      (y x 2 (-4) = checker (-4) 2 ∧ y x 2 (-3) = checker (-3) 2) ∧
      (∀ i : ℤ, (p : ℤ) - 1 ≤ i → i ≤ p → y x 2 i = checker i 2) ∧
      (∀ i : ℤ, (i ≤ -3 ∨ (p : ℤ) - 1 ≤ i) → y x 2 i
        = if i = -4 then 1 else if i = (p : ℤ) - 1 then 1 else
            if i = (p : ℤ) + 1 then 1 else 0) := by
    intro x hx
    have x0 : ∀ i : ℤ, i < 0 ∨ (r : ℤ) ≤ i → x i = 0 := by
      intro i hi
      refine Finsupp.notMem_support_iff.1 fun hm => ?_
      have := Finset.mem_Ico.1 (hx hm)
      omega
    have fx : ∀ i : ℤ, i < -1 ∨ (r : ℤ) < i → F x i = 0 := by
      intro i hi
      rw [Fapply, x0 (i - 1) (by omega), x0 i (by omega), x0 (i + 1) (by omega)]
      exact values.2.2.2.2
    have r1 : ∀ i : ℤ, y x 1 i = F x i + if i = (p : ℤ) then 1 else 0 := by
      intro i
      change flip178 p 1 (F x) i = _
      unfold flip178
      rw [ite_eq_left rfl, add_apply, Finsupp.single_apply]
    have r1z : ∀ i : ℤ, (i < -1 ∨ (r : ℤ) < i) → i ≠ (p : ℤ) → y x 1 i = 0 := by
      intro i hi hip
      rw [r1, fx i hi, ite_eq_right hip, add_zero]
    have r1p : y x 1 (p : ℤ) = 1 := by
      rw [r1, fx _ (by omega), ite_eq_left rfl, zero_add]
    have r2 : ∀ i : ℤ, y x 2 i = F (y x 1) i + if i = -4 then 1 else 0 := by
      intro i
      change flip178 p 2 (F (y x 1)) i = _
      unfold flip178
      rw [ite_eq_right (by decide), ite_eq_left rfl, add_apply, Finsupp.single_apply]
    have pm : y x 2 ((p : ℤ) - 1) = 1 := by
      rw [r2, ite_eq_right (by omega), add_zero, Fapply, sub_add_cancel, r1p,
        r1z ((p : ℤ) - 1) (by omega) (by omega)]
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (y x 1 ((p : ℤ) - 1 - 1)) with h | h
      · rw [h]; exact values.1
      · rw [h]; exact values.2.1
    have p0 : y x 2 (p : ℤ) = 0 := by
      rw [r2, ite_eq_right (by omega), add_zero, Fapply, r1p,
        r1z ((p : ℤ) - 1) (by omega) (by omega), r1z ((p : ℤ) + 1) (by omega) (by omega)]
      exact values.2.2.1
    have pp : y x 2 ((p : ℤ) + 1) = 1 := by
      rw [r2, ite_eq_right (by omega), add_zero, Fapply, add_sub_cancel_right, r1p,
        r1z ((p : ℤ) + 1) (by omega) (by omega), r1z ((p : ℤ) + 1 + 1) (by omega) (by omega)]
      exact values.2.2.2.1
    have far : ∀ i : ℤ, (i ≤ -3 ∨ (p : ℤ) + 2 ≤ i) → y x 2 i = if i = -4 then 1 else 0 := by
      intro i hi
      rw [r2, Fapply, r1z (i - 1) (by omega) (by omega), r1z i (by omega) (by omega),
        r1z (i + 1) (by omega) (by omega), values.2.2.2.2, zero_add]
    refine ⟨⟨?_, ?_⟩, fun i h1 h2 => ?_, fun i hi => ?_⟩
    · rw [far _ (by omega), ite_eq_left rfl]
      unfold checker
      rw [ite_eq_left (by decide)]
    · rw [far _ (by omega), ite_eq_right (by omega)]
      unfold checker
      rw [ite_eq_right (by decide)]
    · have h3 : i = (p : ℤ) - 1 ∨ i = (p : ℤ) := by omega
      unfold checker
      rcases h3 with rfl | rfl
      · rw [pm, ite_eq_left]
        rw [Int.even_iff]; omega
      · rw [p0, ite_eq_right]
        rw [Int.even_iff]; omega
    · by_cases h4 : i = -4
      · rw [ite_eq_left h4, far i (by omega), ite_eq_left h4]
      rw [ite_eq_right h4]
      by_cases h5 : i = (p : ℤ) - 1
      · rw [ite_eq_left h5, h5, pm]
      rw [ite_eq_right h5]
      by_cases h6 : i = (p : ℤ) + 1
      · rw [ite_eq_left h6, h6, pp]
      rw [ite_eq_right h6]
      by_cases h7 : i = (p : ℤ)
      · rw [h7, p0]
      rw [far i (by omega), ite_eq_right h4]
  set X0 : FiniteConfiguration := 0 with hX0
  have h0 : X0.support ⊆ Finset.Ico 0 (r : ℤ) := by simp [hX0]
  refine ⟨p + 3, by omega, y X0 (p + 3), fun x hx => ?_⟩
  -- the invariant from step `2` on
  have inv : ∀ d : ℕ, d + 2 ≤ p + 3 →
      (∀ w : FiniteConfiguration, w = x ∨ w = X0 →
        (y w (d + 2) (-4) = checker (-4) (d + 2) ∧ y w (d + 2) (-3) = checker (-3) (d + 2)) ∧
        (∀ i : ℤ, (p : ℤ) + 1 - (d + 2 : ℕ) ≤ i → i ≤ p → y w (d + 2) i = checker i (d + 2))) ∧
      (∀ i : ℤ, (i ≤ -3 ∨ (p : ℤ) - 1 ≤ i) → y x (d + 2) i = y X0 (d + 2) i) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun w hw => ?_, fun i hi => ?_⟩
      · have hws : w.support ⊆ Finset.Ico 0 (r : ℤ) := by
          rcases hw with rfl | rfl
          exacts [hx, h0]
        have b := base w hws
        refine ⟨b.1, fun i h1 h2 => b.2.1 i ?_ h2⟩
        push_cast at h1
        omega
      · exact ((base x hx).2.2 i hi).trans ((base X0 h0).2.2 i hi).symm
    | succ d ih =>
      intro hd
      obtain ⟨H, A⟩ := ih (by omega)
      have step : ∀ (w : FiniteConfiguration) (i : ℤ), y w (d + 1 + 2) i
          = if i = (p : ℤ) + 1 - (d + 3 : ℕ) then checker i (d + 3) else F (y w (d + 2)) i := by
        intro w i
        change flip178 p (d + 3) (F (y w (d + 2))) i = _
        unfold flip178
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega : d + 3 ≤ p + 3), Finsupp.coe_update, Function.update_apply]
        split_ifs with h
        · rw [h]
        · rfl
      have left : ∀ w : FiniteConfiguration, w = x ∨ w = X0 →
          F (y w (d + 2)) (-4) = checker (-4) (d + 3) ∧
          F (y w (d + 2)) (-3) = checker (-3) (d + 3) := by
        intro w hw
        obtain ⟨⟨c4, c3⟩, -⟩ := H w hw
        refine ⟨?_, ?_⟩
        · refine next_checker hq _ _ (d + 2) (Or.inr (Or.inr ⟨c4, ?_⟩))
          rw [show (-4 : ℤ) + 1 = -3 by ring]
          exact c3
        · refine next_checker hq _ _ (d + 2) (Or.inl ⟨?_, c3⟩)
          rw [show (-3 : ℤ) - 1 = -4 by ring]
          exact c4
      have mid : ∀ w : FiniteConfiguration, w = x ∨ w = X0 → ∀ i : ℤ,
          (p : ℤ) + 1 - (d + 2 : ℕ) ≤ i → i ≤ p → F (y w (d + 2)) i = checker i (d + 3) := by
        intro w hw i h1 h2
        obtain ⟨-, m⟩ := H w hw
        push_cast at h1
        refine next_checker hq _ _ (d + 2) ?_
        rcases eq_or_lt_of_le h2 with h | h
        · exact Or.inl ⟨m (i - 1) (by push_cast; omega) (by omega),
            m i (by push_cast; omega) h2⟩
        · exact Or.inr (Or.inr ⟨m i (by push_cast; omega) h2,
            m (i + 1) (by push_cast; omega) (by omega)⟩)
      refine ⟨fun w hw => ⟨⟨?_, ?_⟩, fun i h1 h2 => ?_⟩, fun i hi => ?_⟩
      · rw [step, ite_eq_right (by push_cast; omega)]
        exact (left w hw).1
      · rw [step, ite_eq_right (by push_cast; omega)]
        exact (left w hw).2
      · rw [step]
        split_ifs with h
        · rfl
        · push_cast at h1 h
          exact mid w hw i (by push_cast; omega) h2
      · rw [step, step]
        split_ifs with h
        · rfl
        push_cast at h
        rcases hi with hi | hi
        · by_cases h4 : i = -4
          · rw [h4, (left x (Or.inl rfl)).1, (left X0 (Or.inr rfl)).1]
          by_cases h3 : i = -3
          · rw [h3, (left x (Or.inl rfl)).2, (left X0 (Or.inr rfl)).2]
          rw [Fapply, Fapply, A (i - 1) (Or.inl (by omega)), A i (Or.inl (by omega)),
            A (i + 1) (Or.inl (by omega))]
        · by_cases h5 : i = (p : ℤ) - 1
          · rw [mid x (Or.inl rfl) i (by push_cast; omega) (by omega),
              mid X0 (Or.inr rfl) i (by push_cast; omega) (by omega)]
          rw [Fapply, Fapply, A (i - 1) (Or.inr (by omega)), A i (Or.inr (by omega)),
            A (i + 1) (Or.inr (by omega))]
  have last := inv (p + 1) (by omega)
  have e : y x (p + 3) = y X0 (p + 3) := by
    ext i
    rw [show p + 3 = p + 1 + 2 by ring]
    by_cases h1 : i ≤ -3 ∨ (p : ℤ) - 1 ≤ i
    · exact last.2 i h1
    · have e1 := (last.1 x (Or.inl rfl)).2 i (by push_cast; omega) (by omega)
      have e2 := (last.1 X0 (Or.inr rfl)).2 i (by push_cast; omega) (by omega)
      rw [e1, e2]
  exact e ▸ run x (p + 3)

/-! ## The certificate for the other rules -/

/-- bit `n` of the number `A`, as `0` or `1` -/
private def bit (A n : ℕ) : ℕ := Nat.mod (Nat.shiftRight A n) 2

/-- the number below `2 ^ n` whose bit `j` is `p j`, for `p` with values `0` and `1` -/
private def bitsOf (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (Nat.mul (Nat.pow 2 n) (p n)) (bitsOf p n)

/-- a window of `m` cells after one step, the two cells before it holding the bits of `d` -/
private def winStep (T m d v : ℕ) : ℕ :=
  bitsOf (fun j => bit T (Nat.mod (Nat.shiftRight (Nat.add (Nat.mul 4 v) d) j) 8)) m

/-- the contents of `m` cells whose bit `c` is `0`, as a set -/
private def low (m c : ℕ) : ℕ := bitsOf (fun v => Nat.sub 1 (bit v c)) (2 ^ m)

/-- the set `A` of contents, and what a flip at one of the first `c` cells carries into it -/
private def widen (m A : ℕ) : ℕ → ℕ
  | 0 => A
  | c + 1 => Nat.lor (widen m A c) (Nat.lor
      (Nat.shiftLeft (Nat.land A (low m c)) (Nat.pow 2 c))
      (Nat.land (Nat.shiftRight A (Nat.pow 2 c)) (low m c)))

/-- the contents from which `goal` is reached in `k` more steps, `i` steps done, `w` the word
before the window, the runs clear from cell `r + 2 * i` of the window on -/
private def won (T m r goal : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.pow 2 goal
  | k + 1, i, w =>
    let A := widen m (won T m r goal k (i + 1) (winStep T m 0 w)) (min m (r + 2 * (i + 1)))
    bitsOf (fun v => bit A (winStep T m (Nat.shiftRight w (m - 2)) v))
      (2 ^ (if r + 2 = m then m else min m (r + 2 * i)))

/-- `w` leads to `goal` in `K` steps, for a region of `1, ..., 2 * K - 1` cells, the last length
standing for every longer one -/
private def leads (T K w goal : ℕ) : Bool :=
  (List.range (2 * K - 1)).all fun r =>
    let R := 2 ^ (if r + 2 = 2 * K then 2 * K + 1 else r + 1)
    won T (2 * K + 1) (r + 1) goal K 0 w % 2 ^ R == 2 ^ R - 1

/-- `K`, the pairs of words with the first leading to the second, and the rules at which they
do -/
private def steering : List (ℕ × List (ℕ × ℕ) × List (Fin 256)) := [
  (1, [(0, 0)], [2, 24, 48, 56, 80, 112, 144, 176, 208, 240]),
  (1, [(0, 4), (4, 6), (6, 7), (7, 7)], [248]), (1, [(0, 4), (4, 7), (7, 7)], [244, 252]),
  (2, [(0, 0)], [6, 52, 88, 120, 148, 152, 180, 216]), (2, [(0, 1), (1, 1)], [210]),
  (2, [(0, 4), (4, 0)], [28]), (2, [(0, 4), (4, 4)], [198]),
  (2, [(0, 4), (4, 7), (7, 7)], [124]), (2, [(0, 4), (4, 10), (10, 0)], [60]),
  (2, [(0, 5), (5, 26), (26, 5)], [242]), (2, [(0, 6), (6, 6)], [14, 78]),
  (2, [(0, 8), (8, 15), (15, 15)], [220]), (2, [(0, 8), (8, 21), (21, 21)], [188]),
  (2, [(0, 16), (16, 16)], [116]), (2, [(0, 23), (23, 23)], [254]),
  (2, [(0, 28), (28, 15), (15, 15)], [250]), (2, [(0, 28), (28, 28)], [246]),
  (2, [(0, 28), (28, 31), (31, 31)], [214]), (2, [(0, 30), (30, 23), (23, 30)], [222]),
  (2, [(0, 30), (30, 30)], [126]), (3, [(0, 1), (1, 1)], [18, 22, 54, 82, 146]),
  (3, [(0, 6), (6, 0)], [30]), (3, [(0, 11), (11, 11)], [62]),
  (3, [(0, 21), (21, 10), (10, 21)], [114]), (3, [(0, 64), (64, 64)], [212]),
  (3, [(0, 101), (101, 101)], [50]), (3, [(0, 107), (107, 18), (18, 107)], [94]),
  (3, [(0, 108), (108, 47), (47, 47)], [182]), (3, [(0, 123), (123, 123)], [122]),
  (3, [(0, 125), (125, 125)], [218]), (4, [(0, 1), (1, 1)], [150]), (4, [(0, 5), (5, 5)], [90])]

private def steeringOK (e : ℕ × List (ℕ × ℕ) × List (Fin 256)) : Bool :=
  e.2.1.any (fun p => p.1 == 0) && e.2.1.all (fun p => Nat.blt p.1 (2 ^ (2 * e.1 + 1)) &&
    e.2.1.any fun q => q.1 == p.2) && e.2.2.all fun n => e.2.1.all fun p =>
      leads (mirrorNum n) e.1 p.1 p.2

private theorem steering_ok : steering.all steeringOK = true := by decide +kernel

private theorem steering_covers : ∀ n : Fin 256, LocalRule.ofWolfram n 0 0 0 = 0 →
    (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      n ∈ ([178, 184, 226] : List (Fin 256)) ∨
      ∃ e ∈ steering, n ∈ e.2.2 ∨ mirrorNum n ∈ e.2.2 := by decide +kernel

private theorem steering_bounds : ∀ e ∈ steering, 1 ≤ e.1 ∧ e.1 ≤ 4 := by decide +kernel

/-! ### What the certificate's numbers say -/

private theorem bit_eq (A n : ℕ) : bit A n = (A.testBit n).toNat := by
  rw [Nat.toNat_testBit, ← Nat.shiftRight_eq_div_pow]
  rfl

private theorem bit_le_one (A n : ℕ) : bit A n ≤ 1 := by
  rw [bit_eq]
  exact Bool.toNat_le _

private theorem bitsOf_succ (p : ℕ → ℕ) (n : ℕ) :
    bitsOf p (n + 1) = 2 ^ n * p n + bitsOf p n := rfl

private theorem bitsOf_lt {p : ℕ → ℕ} (hp : ∀ j, p j ≤ 1) (n : ℕ) : bitsOf p n < 2 ^ n := by
  induction n with
  | zero => simp [bitsOf]
  | succ n ih =>
    rw [bitsOf_succ, pow_succ]
    have : 2 ^ n * p n ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ (hp n)
    omega

private theorem testBit_bitsOf {p : ℕ → ℕ} (hp : ∀ j, p j ≤ 1) (n j : ℕ) :
    (bitsOf p n).testBit j = decide (j < n ∧ p j = 1) := by
  induction n with
  | zero => simp [bitsOf]
  | succ n ih =>
    rw [bitsOf_succ, Nat.testBit_two_pow_mul_add _ (bitsOf_lt hp n)]
    split_ifs with h
    · rw [ih]
      exact decide_eq_decide.2 ⟨fun a => ⟨by omega, a.2⟩, fun a => ⟨h, a.2⟩⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hp n) with h0 | h1
      · rw [h0, Nat.zero_testBit]
        symm
        refine decide_eq_false fun a => ?_
        have : j = n := by omega
        rw [this, h0] at a
        exact absurd a.2 (by decide)
      · rw [h1, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
        refine decide_eq_decide.2 ⟨fun a => ?_, fun a => by omega⟩
        have : j = n := by omega
        exact ⟨by omega, this ▸ h1⟩

/-- The cell value of a bit. -/
private def cellOf (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem testBit_winStep (T m d v j : ℕ) :
    (winStep T m d v).testBit j
      = (decide (j < m) && T.testBit (((4 * v + d) >>> j) % 8)) := by
  unfold winStep
  rw [testBit_bitsOf (fun _ => bit_le_one _ _)]
  rw [Bool.decide_and]
  congr 1
  rw [bit_eq]
  change decide ((T.testBit (((4 * v + d) >>> j) % 8)).toNat = 1) = _
  cases T.testBit (((4 * v + d) >>> j) % 8) <;> rfl

private theorem winStep_lt (T m d v : ℕ) : winStep T m d v < 2 ^ m :=
  bitsOf_lt (fun _ => bit_le_one _ _) m

private theorem testBit_table : ∀ (n : Fin 256) (a b c : Bool),
    (mirrorNum n).val.testBit (a.toNat + 2 * b.toNat + 4 * c.toNat)
      = decide (LocalRule.ofWolfram n (cellOf a) (cellOf b) (cellOf c) = 1) := by
  decide +kernel

private theorem mod_eight (w : ℕ) :
    w % 8 = (w.testBit 0).toNat + 2 * (w.testBit 1).toNat + 4 * (w.testBit 2).toNat := by
  simp only [Nat.toNat_testBit]
  omega

private theorem cellOf_decide (a : ZMod 2) : cellOf (decide (a = 1)) = a := by
  revert a
  decide

private theorem rule_bits (n : Fin 256) (w j : ℕ) :
    cellOf ((mirrorNum n).val.testBit ((w >>> j) % 8))
      = LocalRule.ofWolfram n (cellOf (w.testBit j)) (cellOf (w.testBit (j + 1)))
          (cellOf (w.testBit (j + 2))) := by
  rw [mod_eight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    testBit_table, cellOf_decide, Nat.add_zero]

private theorem testBit_low (m c v : ℕ) :
    (low m c).testBit v = (decide (v < 2 ^ m) && !v.testBit c) := by
  unfold low
  have hp : ∀ v, Nat.sub 1 (bit v c) ≤ 1 := fun v => Nat.sub_le _ _
  rw [testBit_bitsOf hp, Bool.decide_and]
  congr 1
  change decide (1 - bit v c = 1) = _
  rw [bit_eq]
  cases v.testBit c <;> rfl

private theorem testBit_add_two_pow {u j k : ℕ} (h : u.testBit j = false) (hk : k ≠ j) :
    (u + 2 ^ j).testBit k = u.testBit k := by
  have hr : u % 2 ^ (j + 1) < 2 ^ j := by
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [Nat.testBit_mod_two_pow]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [h, Bool.and_false]
    · rw [decide_eq_false (by omega), Bool.false_and]
  have hb : 2 ^ j + u % 2 ^ (j + 1) < 2 ^ (j + 1) := by
    have := pow_succ 2 j
    omega
  have hu : u = 2 ^ (j + 1) * (u / 2 ^ (j + 1)) + u % 2 ^ (j + 1) := (Nat.div_add_mod _ _).symm
  have hu' : u + 2 ^ j = 2 ^ (j + 1) * (u / 2 ^ (j + 1)) + (2 ^ j + u % 2 ^ (j + 1)) := by
    omega
  have hr' : u % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [hu', Nat.testBit_two_pow_mul_add _ hb]
  conv_rhs => rw [hu, Nat.testBit_two_pow_mul_add _ hr']
  split_ifs with hlt
  · rw [Nat.testBit_two_pow_add_gt (by omega)]
  · rfl

private theorem widen_sound (m A : ℕ) (c v : ℕ) (h : (widen m A c).testBit v = true) :
    A.testBit v = true ∨ ∃ j < c, ∃ u, A.testBit u = true ∧
      ∀ k, k ≠ j → u.testBit k = v.testBit k := by
  induction c with
  | zero => exact Or.inl h
  | succ c ih =>
    change ((widen m A c) ||| (((A &&& low m c) <<< 2 ^ c) |||
      ((A >>> 2 ^ c) &&& low m c))).testBit v = true at h
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · rcases ih h with h | ⟨j, hj, u, hu⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, u, hu⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true,
        testBit_low, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨hle, hA, -, hc⟩ := h
      have hle' : 2 ^ c ≤ v := hle
      refine Or.inr ⟨c, by omega, v - 2 ^ c, hA, fun k hk => ?_⟩
      conv_rhs => rw [show v = v - 2 ^ c + 2 ^ c by omega]
      rw [testBit_add_two_pow hc hk]
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, testBit_low,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨hA, -, hc⟩ := h
      refine Or.inr ⟨c, by omega, v + 2 ^ c, by rwa [add_comm], fun k hk => ?_⟩
      exact testBit_add_two_pow hc hk

/-! ### Steering a window -/

/-- The step of the rule read with the cell `i` decided by the cells up to `i`. -/
private noncomputable def shifted (g : LocalRule) (hq : g 0 0 0 = 0) (X : FiniteConfiguration) :
    FiniteConfiguration :=
  FiniteConfiguration.translate 1 (finRule g hq X)

private theorem shifted_apply (g : LocalRule) (hq : g 0 0 0 = 0) (X : FiniteConfiguration)
    (i : ℤ) : shifted g hq X i = g (X (i - 2)) (X (i - 1)) (X i) := by
  unfold shifted
  rw [he_translate_apply, LocalRule.finRule_apply, sub_add_cancel,
    show i - 1 - 1 = i - 2 by ring]

private theorem shifted_left {g : LocalRule} {hq : g 0 0 0 = 0} {X Y : FiniteConfiguration}
    {n : ℤ} (h : ∀ i < n, X i = Y i) (k : ℕ) :
    ∀ i < n, (shifted g hq)^[k] X i = (shifted g hq)^[k] Y i := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', shifted_apply, shifted_apply,
      ih (i - 2) (by omega), ih (i - 1) (by omega), ih i hi]

/-- The window of `m` cells at `s` reads the bits of `v`. -/
private def Reads (X : FiniteConfiguration) (m : ℕ) (s : ℤ) (v : ℕ) : Prop :=
  ∀ j < m, X (s + j) = cellOf (v.testBit j)

private theorem reads_shifted {n : Fin 256} {hq : LocalRule.ofWolfram n 0 0 0 = 0}
    {X : FiniteConfiguration} {m d v : ℕ} {s : ℤ} (hd : d < 4)
    (h2 : X (s - 2) = cellOf (d.testBit 0)) (h1 : X (s - 1) = cellOf (d.testBit 1))
    (h : Reads X m s v) :
    Reads (shifted (LocalRule.ofWolfram n) hq X) m s (winStep (mirrorNum n) m d v) := by
  intro j hj
  have bits : ∀ i < m + 2, X (s - 2 + (i : ℕ)) = cellOf ((4 * v + d).testBit i) := by
    intro i hi
    rw [show 4 * v + d = 2 ^ 2 * v + d by ring, Nat.testBit_two_pow_mul_add _ (by simpa using hd)]
    split_ifs with hlt
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [Nat.cast_zero, add_zero]
        exact h2
      · rw [show s - 2 + ((1 : ℕ) : ℤ) = s - 1 by push_cast; ring]
        exact h1
    · rw [show s - 2 + (i : ℤ) = s + ((i - 2 : ℕ) : ℤ) by omega]
      exact h (i - 2) (by omega)
  rw [shifted_apply, testBit_winStep, decide_eq_true hj, Bool.true_and, rule_bits]
  congr 1
  · rw [← bits j (by omega)]
    congr 1
    ring
  · rw [← bits (j + 1) (by omega)]
    congr 1
    push_cast
    ring
  · rw [← bits (j + 2) (by omega)]
    congr 1
    push_cast
    ring

private theorem before_shifted {n : Fin 256} {hq : LocalRule.ofWolfram n 0 0 0 = 0}
    {X : FiniteConfiguration} {m w i : ℕ} {s : ℤ}
    (h : ∀ j : ℕ, 2 * i ≤ j → j < m → X (s - m + j) = cellOf (w.testBit j)) :
    ∀ j : ℕ, 2 * (i + 1) ≤ j → j < m →
      shifted (LocalRule.ofWolfram n) hq X (s - m + j)
        = cellOf ((winStep (mirrorNum n) m 0 w).testBit j) := by
  intro j h2 hj
  have bits : ∀ k : ℕ, (4 * w + 0).testBit (k + 2) = w.testBit k := by
    intro k
    rw [show 4 * w + 0 = 2 ^ 2 * w + 0 by ring,
      Nat.testBit_two_pow_mul_add _ (by decide : (0 : ℕ) < 2 ^ 2),
      ite_eq_right (by omega), Nat.add_sub_cancel]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  rw [shifted_apply, testBit_winStep, decide_eq_true hj, Bool.true_and, rule_bits,
    show k + 2 + 1 = k + 1 + 2 by ring, show k + 2 + 2 = k + 2 + 2 from rfl, bits, bits, bits]
  congr 1
  · rw [← h k (by omega) (by omega)]
    congr 1
    push_cast
    ring
  · rw [← h (k + 1) (by omega) (by omega)]
    congr 1
    push_cast
    ring
  · exact h (k + 2) (by omega) hj

private theorem steer (n : Fin 256) (hq : LocalRule.ofWolfram n 0 0 0 = 0) (K r goal : ℕ)
    (k : ℕ) : ∀ (i w v r' : ℕ) (s : ℤ) (X : FiniteConfiguration), i + k = K → r ≤ r' →
    w < 2 ^ (2 * K + 1) → (won (mirrorNum n) (2 * K + 1) r goal k i w).testBit v = true →
    Reads X (2 * K + 1) s v →
    (∀ j : ℕ, 2 * i ≤ j → j < 2 * K + 1 → X (s - (2 * K + 1 : ℕ) + j) = cellOf (w.testBit j)) →
    (∀ x : ℤ, s + r' + 2 * i ≤ x → X x = 0) →
    ∃ Y, ReachesWithHits (shifted (LocalRule.ofWolfram n) hq) X k Y ∧
      (∀ x < s, Y x = (shifted (LocalRule.ofWolfram n) hq)^[k] X x) ∧
      Reads Y (2 * K + 1) s goal ∧ ∀ x : ℤ, s + r' + 2 * (i + k : ℕ) ≤ x → Y x = 0 := by
  induction k with
  | zero =>
    intro i w v r' s X _ _ _ hw hr _ hc
    change (2 ^ goal).testBit v = true at hw
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hw
    subst hw
    exact ⟨X, rfl, fun x _ => rfl, hr, by simpa using hc⟩
  | succ k ih =>
    intro i w v r' s X hik hr' hw hwon hr hb hc
    set m := 2 * K + 1 with hm
    set g := LocalRule.ofWolfram n with hg
    set d := w >>> (m - 2) with hd
    set w' := winStep (mirrorNum n) m 0 w with hw'
    set B := won (mirrorNum n) m r goal k (i + 1) w' with hB
    set c := min m (r + 2 * (i + 1)) with hcdef
    have hd4 : d < 4 := by
      rw [hd, Nat.shiftRight_eq_div_pow]
      refine Nat.div_lt_of_lt_mul ?_
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, show m - 2 + 2 = m by omega]
      exact hw
    have hA : (widen m B c).testBit (winStep (mirrorNum n) m d v) = true := by
      change (bitsOf (fun v => bit (widen m B c) (winStep (mirrorNum n) m d v))
        (2 ^ (if r + 2 = m then m else min m (r + 2 * i)))).testBit v = true at hwon
      rw [testBit_bitsOf (fun _ => bit_le_one _ _), decide_eq_true_eq, bit_eq] at hwon
      have := hwon.2
      revert this
      cases (widen m B c).testBit (winStep (mirrorNum n) m d v) <;> simp
    have hwindow : Reads (shifted g hq X) m s (winStep (mirrorNum n) m d v) := by
      refine reads_shifted hd4 ?_ ?_ hr
      · rw [show s - 2 = s - (m : ℕ) + ((m - 2 : ℕ) : ℤ) by omega,
          hb (m - 2) (by omega) (by omega), hd, Nat.testBit_shiftRight, Nat.add_zero]
      · rw [show s - 1 = s - (m : ℕ) + ((m - 1 : ℕ) : ℤ) by omega,
          hb (m - 1) (by omega) (by omega), hd, Nat.testBit_shiftRight,
          show m - 2 + 1 = m - 1 by omega]
    have hbefore := before_shifted (hq := hq) (n := n) (m := m) (w := w) (i := i) (s := s) hb
    have hclear : ∀ x : ℤ, s + r' + 2 * (i + 1 : ℕ) ≤ x → shifted g hq X x = 0 := by
      intro x hx
      push_cast at hx
      rw [shifted_apply, hc (x - 2) (by omega), hc (x - 1) (by omega), hc x (by omega)]
      exact hq
    -- the state after one step and its flip
    obtain ⟨X1, hX1, hX1c, hX1left, u, huB, hX1r⟩ : ∃ X1 : FiniteConfiguration,
        (X1 - shifted g hq X).support.card ≤ 1 ∧
        (∀ x : ℤ, s + r' + 2 * (i + 1 : ℕ) ≤ x → X1 x = 0) ∧
        (∀ x < s, X1 x = shifted g hq X x) ∧ ∃ u, B.testBit u = true ∧ Reads X1 m s u := by
      rcases widen_sound m B c _ hA with h | ⟨j, hj, u, hu, hbits⟩
      · exact ⟨shifted g hq X, by simp, hclear, fun x _ => rfl, _, h, hwindow⟩
      · set Y := shifted g hq X with hY
        set X1 := Y.update (s + j) (cellOf (u.testBit j)) with hX1
        have other : ∀ x : ℤ, x ≠ s + j → X1 x = Y x := by
          intro x hx
          classical
          rw [hX1, Finsupp.coe_update, Function.update_of_ne hx]
        refine ⟨X1, ?_, fun x hx => ?_, fun x hx => other x (by omega), u, hu, fun l hl => ?_⟩
        · refine (Finset.card_le_card (t := {s + (j : ℤ)}) fun x hx => ?_).trans (by simp)
          rw [Finset.mem_singleton]
          by_contra hne
          rw [Finsupp.mem_support_iff, sub_apply, other x hne, sub_self] at hx
          exact hx rfl
        · have : j < r + 2 * (i + 1) := lt_of_lt_of_le hj (min_le_right _ _)
          rw [other x (by omega)]
          exact hclear x hx
        · by_cases hlj : l = j
          · subst hlj
            classical
            rw [hX1, Finsupp.coe_update, Function.update_self]
          · rw [other _ (by omega), hwindow l hl, hbits l hlj]
    have hb1 : ∀ j : ℕ, 2 * (i + 1) ≤ j → j < m →
        X1 (s - (m : ℕ) + j) = cellOf (w'.testBit j) := by
      intro j h2 hj
      rw [hX1left _ (by omega)]
      exact hbefore j h2 hj
    obtain ⟨Y, hY, hYleft, hYr, hYc⟩ := ih (i + 1) w' u r' s X1 (by omega) hr'
      (winStep_lt _ _ _ _) huB hX1r hb1 hX1c
    refine ⟨Y, ?_, fun x hx => ?_, hYr, fun x hx => hYc x ?_⟩
    · rw [show k + 1 = 1 + k by ring]
      exact reachesWithHits_add_iff.2 ⟨X1, ⟨X, rfl, hX1⟩, hY⟩
    · rw [hYleft x hx, Function.iterate_succ_apply]
      exact shifted_left hX1left k x hx
    · rwa [show i + 1 + k = i + (k + 1) by ring]

/-- The row of a window: the bits of `w` on the `m` cells at `s`. -/
private noncomputable def windowRow (m : ℕ) (s : ℤ) (w : ℕ) : FiniteConfiguration :=
  ∑ j ∈ Finset.range m, Finsupp.single (s + (j : ℤ)) (cellOf (w.testBit j))

private theorem windowRow_apply (m : ℕ) (s : ℤ) (w : ℕ) {j : ℕ} (hj : j < m) :
    windowRow m s w (s + j) = cellOf (w.testBit j) := by
  unfold windowRow
  rw [sum_apply, Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same]
  · intro b _ hb
    exact Finsupp.single_eq_of_ne (by omega)
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

private theorem windowRow_out (m : ℕ) (s : ℤ) (w : ℕ) {x : ℤ} (hx : x < s ∨ s + m ≤ x) :
    windowRow m s w x = 0 := by
  unfold windowRow
  rw [sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact Finsupp.single_eq_of_ne (by omega)

private theorem stage (n : Fin 256) (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (e : ℕ × List (ℕ × ℕ) × List (Fin 256)) (hK : 1 ≤ e.1) (hok : steeringOK e = true)
    (hn : n ∈ e.2.2) (r' : ℕ) : ∀ p ∈ e.2.1, ∀ (s : ℤ) (Q : FiniteConfiguration),
    (∀ j : ℕ, j < 2 * e.1 + 1 → Q (s - (2 * e.1 + 1 : ℕ) + j) = cellOf (p.1.testBit j)) →
    ∃ Z, ∀ X : FiniteConfiguration, (∀ x < s, X x = Q x) → (∀ x : ℤ, s + r' ≤ x → X x = 0) →
      ReachesWithHits (shifted (LocalRule.ofWolfram n) hq) X (e.1 * r') Z := by
  classical
  obtain ⟨K, pairs, rules⟩ := e
  dsimp only at hK hn ⊢
  unfold steeringOK at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, Nat.blt_eq] at hok
  obtain ⟨⟨-, hpairs⟩, hleads⟩ := hok
  induction r' with
  | zero =>
    intro p _ s Q _
    refine ⟨Q.filter (· < s), fun X hX hc => ?_⟩
    rw [Nat.mul_zero]
    change Q.filter (· < s) = X
    ext x
    rw [Finsupp.filter_apply]
    split_ifs with h
    · exact (hX x h).symm
    · exact (hc x (by omega)).symm
  | succ r' ih =>
    intro p hp s Q hQ
    set m := 2 * K + 1 with hm
    set g := LocalRule.ofWolfram n with hg
    obtain ⟨hlt, q, hqmem, hqp⟩ := hpairs p hp
    set Q1 : FiniteConfiguration :=
      ((shifted g hq)^[K] Q).filter (· < s) + windowRow m s p.2 with hQ1
    have hQ1w : ∀ j : ℕ, j < m → Q1 (s + (m : ℕ) - (m : ℕ) + j) = cellOf (q.1.testBit j) := by
      intro j hj
      rw [add_sub_cancel_right, hQ1, add_apply, Finsupp.filter_apply,
        ite_eq_right (by omega), zero_add, windowRow_apply _ _ _ hj, hqp]
    obtain ⟨Z, hZ⟩ := ih q hqmem (s + (m : ℕ)) Q1 hQ1w
    refine ⟨Z, fun X hX hc => ?_⟩
    set r := min (r' + 1) (2 * K - 1) with hr
    -- the window of `X`
    set v := bitsOf (fun j => if X (s + j) = 1 then 1 else 0) m with hv
    have hbit : ∀ j : ℕ, (if X (s + j) = 1 then 1 else 0 : ℕ) ≤ 1 := by
      intro j
      split_ifs <;> omega
    have vbit : ∀ j : ℕ, v.testBit j = decide (j < m ∧ X (s + j) = 1) := by
      intro j
      rw [hv, testBit_bitsOf hbit]
      refine decide_eq_decide.2 (and_congr_right fun _ => ?_)
      split_ifs with h <;> simp [h]
    have hreads : Reads X m s v := by
      intro j hj
      rw [vbit]
      simp only [hj, true_and]
      exact (cellOf_decide _).symm
    have hvlt : v < 2 ^ (if r + 1 = 2 * K then 2 * K + 1 else r) := by
      split_ifs with h
      · exact bitsOf_lt hbit m
      · refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
        rw [vbit, decide_eq_false]
        rintro ⟨_, h1⟩
        rw [hc (s + j) (by omega)] at h1
        exact zero_ne_one h1
    have hwon : (won (mirrorNum n) m r p.2 K 0 p.1).testBit v = true := by
      have h := hleads n hn p hp
      unfold leads at h
      rw [List.all_eq_true] at h
      have h' := h (r - 1) (List.mem_range.2 (by omega))
      simp only [show r - 1 + 2 = r + 1 by omega, show r - 1 + 1 = r by omega,
        beq_iff_eq] at h'
      have hb := congrArg (fun A : ℕ => A.testBit v) h'
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
        decide_eq_true hvlt, Bool.true_and] at hb
      exact hb
    obtain ⟨Y, hY, hYleft, hYr, hYc⟩ := steer n hq K r p.2 K 0 p.1 v (r' + 1) s X
      (by omega) (by omega) hlt hwon hreads
      (fun j _ hj => by
        rw [hX _ (by omega)]
        exact hQ j hj)
      (fun x hx => hc x (by simpa using hx))
    rw [show K * (r' + 1) = K + K * r' by ring]
    refine reachesWithHits_add_iff.2 ⟨Y, hY, hZ Y (fun x hx => ?_) (fun x hx => hYc x ?_)⟩
    · rw [hQ1, add_apply, Finsupp.filter_apply]
      split_ifs with h
      · rw [windowRow_out _ _ _ (Or.inl h), add_zero, hYleft x h]
        exact shifted_left hX K x h
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, x = s + j := ⟨(x - s).toNat, by omega⟩
        have hj : j < m := by omega
        rw [zero_add, windowRow_apply _ _ _ hj]
        exact hYr j hj
    · push_cast at hx ⊢
      omega

private theorem erases_steering (n : Fin 256) (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (e : ℕ × List (ℕ × ℕ) × List (Fin 256)) (he : e ∈ steering) (hn : n ∈ e.2.2) (r : ℕ) :
    Erases (LocalRule.ofWolfram n) hq r := by
  have hK := steering_bounds e he
  have hok : steeringOK e = true := List.all_eq_true.1 steering_ok e he
  have hzero : ∃ p ∈ e.2.1, p.1 = 0 := by
    have h := hok
    unfold steeringOK at h
    simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    exact h.1.1
  obtain ⟨p, hp, hp0⟩ := hzero
  obtain ⟨Z, hZ⟩ := stage n hq e hK.1 hok hn r p hp 0 0 (fun j _ => by
    rw [hp0, Nat.zero_testBit]
    rfl)
  refine ⟨e.1 * r, le_trans (Nat.mul_le_mul_right _ hK.2) (by omega),
    FiniteConfiguration.translate (-(e.1 * r : ℕ)) Z, fun x hx => ?_⟩
  have h := hZ x
    (fun i hi => by
      rw [zero_apply]
      refine Finsupp.notMem_support_iff.1 fun hm => ?_
      have := Finset.mem_Ico.1 (hx hm)
      omega)
    (fun i hi => by
      refine Finsupp.notMem_support_iff.1 fun hm => ?_
      have := Finset.mem_Ico.1 (hx hm)
      omega)
  -- back from the shifted step
  have back : ∀ (k : ℕ) (W : FiniteConfiguration),
      ReachesWithHits (shifted (LocalRule.ofWolfram n) hq) x k W →
      ReachesWithHits (finRule (LocalRule.ofWolfram n) hq) x k
        (FiniteConfiguration.translate (-(k : ℤ)) W) := by
    intro k
    induction k with
    | zero =>
      intro W hW
      change W = x at hW
      change FiniteConfiguration.translate (-((0 : ℕ) : ℤ)) W = x
      ext i
      rw [he_translate_apply, hW]
      simp
    | succ k ih =>
      rintro W ⟨y, hy, hc⟩
      refine ⟨_, ih y hy, ?_⟩
      have e1 : finRule (LocalRule.ofWolfram n) hq (FiniteConfiguration.translate (-(k : ℤ)) y)
          = FiniteConfiguration.translate (-((k + 1 : ℕ) : ℤ))
              (shifted (LocalRule.ofWolfram n) hq y) := by
        rw [LocalRule.finRule_translate]
        ext i
        unfold shifted
        rw [he_translate_apply, he_translate_apply, he_translate_apply]
        congr 1
        push_cast
        ring
      rw [e1, ← he_translate_sub, he_card_translate]
      exact hc
  exact back _ _ h

private theorem erases_all (f : LocalRule) (hq : f 0 0 0 = 0) (r : ℕ) : Erases f hq r := by
  obtain ⟨n, rfl⟩ := LocalRule.ofWolfram_bijective.2 f
  have cons : ∀ m : Fin 256, m = 184 ∨ m = 226 → ∀ (hm : LocalRule.ofWolfram m 0 0 0 = 0),
      Erases (LocalRule.ofWolfram m) hm r := by
    intro m h hm
    refine erases_conserving _ hm ((card_support_finRule_ofWolfram_iff m hm).2 ?_) r
    rcases h with rfl | rfl <;> decide
  rcases steering_covers n hq with ⟨h1, h2⟩ | h | ⟨e, he, h | h⟩
  · exact erases_still _ hq h1 h2 r
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | h
    · exact erases_178 hq r
    · exact cons n h hq
  · exact erases_steering n hq e he h r
  · refine erases_of_mirror _ hq r ?_
    have hm : LocalRule.ofWolfram (mirrorNum n) 0 0 0 = 0 := by
      rw [LocalRule.ofWolfram_mirrorNum]
      exact hq
    have key : ∀ (g : LocalRule) (hg : g 0 0 0 = 0), g = mirrorRule (LocalRule.ofWolfram n) →
        Erases g hg r → Erases (mirrorRule (LocalRule.ofWolfram n)) hq r := by
      rintro g hg rfl h
      exact h
    exact key _ hm (LocalRule.ofWolfram_mirrorNum n) (erases_steering _ hm e he h r)

/-! ## One state for every start -/

/-- **One state for every start on `r` cells**: at every quiescent elementary rule, one state is
reached in exactly `4 * r + 6` steps from all the finite states on `r` cells in a row, with a flip
of at most one cell after each step.  The flips may differ from run to run; the state reached does
not. -/
theorem exists_forall_reachesWithHits (f : LocalRule) (hq : f 0 0 0 = 0) (a : ℤ) (r : ℕ) :
    ∃ z, ∀ x : FiniteConfiguration, x.support ⊆ Finset.Ico a (a + r) →
      ReachesWithHits (finRule f hq) x (4 * r + 6) z := by
  obtain ⟨K, hK, z, hz⟩ := erases_all f hq r
  refine ⟨(finRule f hq)^[4 * r + 6 - K] (FiniteConfiguration.translate a z), fun x hx => ?_⟩
  have hx' : (FiniteConfiguration.translate (-a) x).support ⊆ Finset.Ico 0 (r : ℤ) := by
    intro i hi
    rw [Finsupp.mem_support_iff, he_translate_apply] at hi
    have := Finset.mem_Ico.1 (hx (Finsupp.mem_support_iff.2 hi))
    exact Finset.mem_Ico.2 (by omega)
  have h := reachesWithHits_translate f hq a (hz _ hx')
  have e : FiniteConfiguration.translate a (FiniteConfiguration.translate (-a) x) = x := by
    ext i
    rw [he_translate_apply, he_translate_apply]
    congr 1
    ring
  rw [e] at h
  have := reachesWithHits_pad (finRule f hq) (d := 4 * r + 6 - K) h
  rwa [show K + (4 * r + 6 - K) = 4 * r + 6 by omega] at this

/-- **One state for any finite set of starts**, at some number of steps. -/
theorem exists_forall_mem_reachesWithHits (f : LocalRule) (hq : f 0 0 0 = 0)
    (S : Finset FiniteConfiguration) :
    ∃ k z, ∀ x ∈ S, ReachesWithHits (finRule f hq) x k z := by
  set U := S.biUnion fun x => x.support with hU
  set N := U.sup Int.natAbs with hN
  obtain ⟨z, hz⟩ := exists_forall_reachesWithHits f hq (-(N : ℤ)) (2 * N + 1)
  refine ⟨_, z, fun x hx => hz x fun i hi => ?_⟩
  have : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) (Finset.mem_biUnion.2 ⟨x, hx, hi⟩)
  exact Finset.mem_Ico.2 (by push_cast; omega)

/-- **From some step on no function of the state tells two starts apart**: `ρ` is any function of
the state, chosen with the step known. -/
theorem not_exists_reading_of_hits (f : LocalRule) (hq : f 0 0 0 = 0)
    (x y : FiniteConfiguration) :
    ∃ K, ∀ k ≥ K, ¬ ∃ ρ : FiniteConfiguration → Bool,
      (∀ z, ReachesWithHits (finRule f hq) x k z → ρ z = false) ∧
        ∀ z, ReachesWithHits (finRule f hq) y k z → ρ z = true := by
  classical
  obtain ⟨K, z, hz⟩ := exists_forall_mem_reachesWithHits f hq {x, y}
  refine ⟨K, fun k hk => ?_⟩
  rintro ⟨ρ, h0, h1⟩
  have pad : ∀ w ∈ ({x, y} : Finset FiniteConfiguration),
      ReachesWithHits (finRule f hq) w k ((finRule f hq)^[k - K] z) := by
    intro w hw
    have := reachesWithHits_pad (finRule f hq) (d := k - K) (hz w hw)
    rwa [show K + (k - K) = k by omega] at this
  have a := h0 _ (pad x (by simp))
  have b := h1 _ (pad y (by simp))
  rw [a] at b
  exact Bool.false_ne_true b

end ECA

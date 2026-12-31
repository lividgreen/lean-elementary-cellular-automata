module

public import ECA.GuardedHits
public import ECA.PatchHits
import all ECA.PatchHits

/-!
# Two starts brought to one state under rare flips at rule `126`
([RuleSpace] §6)

Rule `126` is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`.

* `LocalRule.finRule_dbl` — one step of a rule agreeing with rule `90` where two adjacent cells are
  equal, on a doubled state.
* `finRule_f126_add_single_of_ne_left`, `finRule_f126_add_single_of_ne_right` — one flip at rule
  `126` that sets two cells of the image.
* `exists_finRule_f126_dbl_add_single` — a guarded setting of the rule with two adjacent neighbours
  made by one flip of the doubled state.
* `ReachesWithSets.exists_reachesWithHits_f126` — a run with guarded settings lifted to a run of
  rule `126` with flips.
* `exists_reachesWithHits_common_f126` — at every `g > 0` any two finite starts are brought to one
  state.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

private theorem r126_translate_apply (k i : ℤ) (s : FiniteConfiguration) :
    FiniteConfiguration.translate k s i = s (i - k) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective k) s (i - k)
  rw [sub_add_cancel] at h
  exact h

private theorem r126_translate_translate (a b : ℤ) (s : FiniteConfiguration) :
    FiniteConfiguration.translate a (FiniteConfiguration.translate b s)
      = FiniteConfiguration.translate (a + b) s := by
  ext x
  rw [r126_translate_apply, r126_translate_apply, r126_translate_apply, sub_sub]

private theorem r126_single_apply (a i : ℤ) :
    (Finsupp.single a 1 : FiniteConfiguration) i = if a = i then 1 else 0 := by
  classical
  simp [Finsupp.single_apply, eq_comm]

private theorem r126_add_single_apply (x : FiniteConfiguration) (p j : ℤ) :
    (x + Finsupp.single p 1 : FiniteConfiguration) j = x j + if p = j then 1 else 0 := by
  rw [add_apply, r126_single_apply]

private theorem r126_translate_single (k p : ℤ) :
    FiniteConfiguration.translate k (Finsupp.single p 1) = Finsupp.single (p + k) 1 := by
  ext x
  rw [r126_translate_apply, r126_single_apply, r126_single_apply]
  exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)

private theorem r126_translate_add (k : ℤ) (a b : FiniteConfiguration) :
    FiniteConfiguration.translate k (a + b)
      = FiniteConfiguration.translate k a + FiniteConfiguration.translate k b := by
  ext x
  simp only [add_apply, r126_translate_apply]

/-! ## One step on a doubled state -/

/-- **One step of a doubled-agreeing rule on a doubled state** is the doubled state of one step of
the additive rule `twoNeighbourRule 0 1`, moved one cell left. -/
theorem LocalRule.finRule_dbl (f : LocalRule) (hq : f 0 0 0 = 0) (hA : DoubledAgree f)
    (y : FiniteConfiguration) :
    finRule f hq (dbl y) = FiniteConfiguration.translate (-1) (dbl (twoNeighbourRule 0 1 y)) := by
  ext j
  rw [finRule_apply, r126_translate_apply]
  simp only [dbl_apply, twoNeighbourRule_apply, sub_zero]
  rcases Int.emod_two_eq_zero_or_one j with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
    rw [show (2 * k - 1) / 2 = k - 1 by omega, show 2 * k / 2 = k by omega,
      show (2 * k + 1) / 2 = k by omega, show (2 * k - -1) / 2 = k by omega, (hA _ _).2,
      add_comm]
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
    rw [show (2 * k + 1 - 1) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 - -1) / 2 = k + 1 by omega,
      (hA _ _).1, add_sub_cancel_right, add_comm]

/-- The hypotheses of `LocalRule.finRule_dbl` hold together at rule `126`. -/
theorem LocalRule.finRule_dbl_nonvacuous :
    ∃ (f : LocalRule) (_ : f 0 0 0 = 0), DoubledAgree f :=
  ⟨f126, hq126, doubledAgree_f126⟩

/-! ## One flip sets one pair -/

private theorem r126_flip_values : ∀ a v : ZMod 2, a ≠ v →
    f126 a v (v + 1) = f126 a v v ∧ f126 v v (v + 1) = f126 v v v + 1 ∧
      f126 v (v + 1) v = f126 v v v + 1 ∧ f126 (v + 1) v v = f126 v v v + 1 ∧
      f126 (v + 1) v a = f126 v v a := by
  decide +kernel

/-- **A flip next to a different cell on the left**: where the cell `p` and the two on its right
are equal to the cell left of it, and the cell two to the left differs, flipping `p` at rule `126`
flips the cells `p` and `p + 1` of the image. -/
theorem finRule_f126_add_single_of_ne_left (x : FiniteConfiguration) (p : ℤ)
    (h0 : x (p - 2) ≠ x (p - 1)) (h1 : x (p - 1) = x p) (h2 : x p = x (p + 1))
    (h3 : x (p + 1) = x (p + 2)) :
    finRule f126 hq126 (x + Finsupp.single p 1) =
      finRule f126 hq126 x + Finsupp.single p 1 + Finsupp.single (p + 1) 1 := by
  have e1 : x (p - 1) = x p := h1
  have e2 : x (p + 1) = x p := h2.symm
  have e3 : x (p + 2) = x p := h3.symm.trans e2
  have e0 : x (p - 2) ≠ x p := e1 ▸ h0
  obtain ⟨v0, v1, v2, v3, v4⟩ := r126_flip_values _ _ e0
  ext i
  have hR : (finRule f126 hq126 x + Finsupp.single p 1 + Finsupp.single (p + 1) 1 :
        FiniteConfiguration) i
      = f126 (x (i - 1)) (x i) (x (i + 1)) + (if p = i then 1 else 0)
        + (if (p + 1) = i then 1 else 0) := by
    rw [add_apply, add_apply, finRule_apply, r126_single_apply, r126_single_apply]
  rw [hR, finRule_apply, r126_add_single_apply, r126_add_single_apply, r126_add_single_apply]
  rcases eq_or_ne i (p - 1) with rfl | c1
  · simp (disch := omega) only [show p - 1 - 1 = p - 2 by ring, sub_add_cancel, ite_eq_right,
    ↓reduceIte, add_zero, e1]
    exact v0
  rcases eq_or_ne i p with rfl | c2
  · simp (disch := omega) only [ite_eq_right, ↓reduceIte, add_zero, e1, e2]
    exact v2
  rcases eq_or_ne i (p + 1) with rfl | c3
  · simp (disch := omega) only [show p + 1 + 1 = p + 2 by ring, add_sub_cancel_right, ite_eq_right,
    ↓reduceIte, add_zero, e2, e3]
    exact v3
  simp (disch := omega) only [ite_eq_right, add_zero]

/-- The hypotheses of `finRule_f126_add_single_of_ne_left` hold together: a single cell, two to
the left of the flipped one. -/
theorem finRule_f126_add_single_of_ne_left_nonvacuous :
    ∃ (x : FiniteConfiguration) (p : ℤ), x (p - 2) ≠ x (p - 1) ∧ x (p - 1) = x p ∧
      x p = x (p + 1) ∧ x (p + 1) = x (p + 2) := by
  refine ⟨Finsupp.single 0 1, 2, ?_, ?_, ?_, ?_⟩ <;> simp only [r126_single_apply] <;> decide

/-- **A flip next to a different cell on the right**: the mirror image of
`finRule_f126_add_single_of_ne_left`. -/
theorem finRule_f126_add_single_of_ne_right (x : FiniteConfiguration) (p : ℤ)
    (h0 : x (p + 2) ≠ x (p + 1)) (h1 : x (p + 1) = x p) (h2 : x p = x (p - 1))
    (h3 : x (p - 1) = x (p - 2)) :
    finRule f126 hq126 (x + Finsupp.single p 1) =
      finRule f126 hq126 x + Finsupp.single (p - 1) 1 + Finsupp.single p 1 := by
  have e1 : x (p + 1) = x p := h1
  have e2 : x (p - 1) = x p := h2.symm
  have e3 : x (p - 2) = x p := h3.symm.trans e2
  have e0 : x (p + 2) ≠ x p := e1 ▸ h0
  obtain ⟨v0, v1, v2, v3, v4⟩ := r126_flip_values _ _ e0
  ext i
  have hR : (finRule f126 hq126 x + Finsupp.single (p - 1) 1 + Finsupp.single p 1 :
        FiniteConfiguration) i
      = f126 (x (i - 1)) (x i) (x (i + 1)) + (if (p - 1) = i then 1 else 0)
        + (if p = i then 1 else 0) := by
    rw [add_apply, add_apply, finRule_apply, r126_single_apply, r126_single_apply]
  rw [hR, finRule_apply, r126_add_single_apply, r126_add_single_apply, r126_add_single_apply]
  rcases eq_or_ne i (p - 1) with rfl | c1
  · simp (disch := omega) only [show p - 1 - 1 = p - 2 by ring, sub_add_cancel, ite_eq_right,
    ↓reduceIte, add_zero, e2, e3]
    exact v1
  rcases eq_or_ne i p with rfl | c2
  · simp (disch := omega) only [ite_eq_right, ↓reduceIte, add_zero, e2, e1]
    exact v2
  rcases eq_or_ne i (p + 1) with rfl | c3
  · simp (disch := omega) only [show p + 1 + 1 = p + 2 by ring, add_sub_cancel_right, ite_eq_right,
    ↓reduceIte, add_zero, e1]
    exact v4
  simp (disch := omega) only [ite_eq_right, add_zero]

/-- The hypotheses of `finRule_f126_add_single_of_ne_right` hold together: a single cell, two to
the right of the flipped one. -/
theorem finRule_f126_add_single_of_ne_right_nonvacuous :
    ∃ (x : FiniteConfiguration) (p : ℤ), x (p + 2) ≠ x (p + 1) ∧ x (p + 1) = x p ∧
      x p = x (p - 1) ∧ x (p - 1) = x (p - 2) := by
  refine ⟨Finsupp.single 0 1, -2, ?_, ?_, ?_, ?_⟩ <;> simp only [r126_single_apply] <;> decide

/-- **The different cell beyond is needed**: at the zero state the flip of the cell `0` changes
three cells of the image, not the two cells `0` and `1`. -/
theorem finRule_f126_add_single_load_bearing :
    finRule f126 hq126 ((0 : FiniteConfiguration) + Finsupp.single 0 1) ≠
      finRule f126 hq126 0 + Finsupp.single 0 1 + Finsupp.single 1 1 := by
  intro h
  have h' := DFunLike.congr_fun h (-1)
  simp only [finRule_apply, add_apply, r126_single_apply, FunLike.coe_zero,
    Pi.zero_apply] at h'
  revert h'
  decide +kernel

/-- **A guarded setting of `twoNeighbourRule 0 1` by one flip**: where a clear cell `i` of the image
has a set neighbour, one flip of the doubled state makes rule `126` produce the doubled state of
the image with `i` set. -/
theorem exists_finRule_f126_dbl_add_single (y : FiniteConfiguration) (i : ℤ)
    (h0 : twoNeighbourRule 0 1 y i = 0)
    (h1 : twoNeighbourRule 0 1 y (i - 1) = 1 ∨ twoNeighbourRule 0 1 y (i + 1) = 1) :
    ∃ p : ℤ, finRule f126 hq126 (dbl y + Finsupp.single p 1) =
      FiniteConfiguration.translate (-1)
        (dbl (twoNeighbourRule 0 1 y + Finsupp.single i 1)) := by
  have hv : y (i - 1) = y i := by
    rw [twoNeighbourRule_apply, sub_zero] at h0
    exact (CharTwo.add_eq_zero.1 h0).symm
  have target : finRule f126 hq126 (dbl y) + Finsupp.single (2 * i - 1) 1
        + Finsupp.single (2 * i) 1
      = FiniteConfiguration.translate (-1)
          (dbl (twoNeighbourRule 0 1 y + Finsupp.single i 1)) := by
    rw [LocalRule.finRule_dbl f126 hq126 doubledAgree_f126]
    ext j
    rw [add_apply, add_apply, r126_translate_apply, r126_translate_apply, dbl_apply, dbl_apply,
      add_apply, r126_single_apply, r126_single_apply, r126_single_apply, add_assoc]
    congr 1
    by_cases a : 2 * i - 1 = j
    · rw [ite_eq_left a, ite_eq_right (show ¬ 2 * i = j by omega),
        ite_eq_left (show i = (j - -1) / 2 by omega), add_zero]
    by_cases b : 2 * i = j
    · rw [ite_eq_right a, ite_eq_left b, ite_eq_left (show i = (j - -1) / 2 by omega), zero_add]
    rw [ite_eq_right a, ite_eq_right b, ite_eq_right (show ¬ i = (j - -1) / 2 by omega),
      add_zero]
  have cell : ∀ j k : ℤ, j / 2 = k → dbl y j = y k := fun j k h => by rw [dbl_apply, h]
  rcases h1 with h1 | h1
  · have hne : y (i - 2) ≠ y i := by
      rw [twoNeighbourRule_apply, sub_zero, show i - 1 - 1 = i - 2 by ring, hv] at h1
      intro e
      rw [e, CharTwo.add_self_eq_zero] at h1
      exact zero_ne_one h1
    refine ⟨2 * i - 1, ?_⟩
    have c1 : dbl y (2 * i - 1 - 2) = y (i - 2) := cell _ _ (by omega)
    have c2 : dbl y (2 * i - 1 - 1) = y i := (cell _ (i - 1) (by omega)).trans hv
    have c3 : dbl y (2 * i - 1) = y i := (cell _ (i - 1) (by omega)).trans hv
    have c4 : dbl y (2 * i - 1 + 1) = y i := cell _ _ (by omega)
    have c5 : dbl y (2 * i - 1 + 2) = y i := cell _ _ (by omega)
    rw [finRule_f126_add_single_of_ne_left (dbl y) (2 * i - 1) (by rw [c1, c2]; exact hne)
      (by rw [c2, c3]) (by rw [c3, c4]) (by rw [c4, c5]), sub_add_cancel]
    exact target
  · have hne : y (i + 1) ≠ y i := by
      rw [twoNeighbourRule_apply, sub_zero, add_sub_cancel_right] at h1
      intro e
      rw [e, CharTwo.add_self_eq_zero] at h1
      exact zero_ne_one h1
    refine ⟨2 * i, ?_⟩
    have c1 : dbl y (2 * i + 2) = y (i + 1) := cell _ _ (by omega)
    have c2 : dbl y (2 * i + 1) = y i := cell _ _ (by omega)
    have c3 : dbl y (2 * i) = y i := cell _ _ (by omega)
    have c4 : dbl y (2 * i - 1) = y i := (cell _ (i - 1) (by omega)).trans hv
    have c5 : dbl y (2 * i - 2) = y i := (cell _ (i - 1) (by omega)).trans hv
    rw [finRule_f126_add_single_of_ne_right (dbl y) (2 * i) (by rw [c1, c2]; exact hne)
      (by rw [c2, c3]) (by rw [c3, c4]) (by rw [c4, c5])]
    exact target

/-- The hypotheses of `exists_finRule_f126_dbl_add_single` hold together: a single cell and the
cell two to its right. -/
theorem exists_finRule_f126_dbl_add_single_nonvacuous :
    ∃ (y : FiniteConfiguration) (i : ℤ), twoNeighbourRule 0 1 y i = 0 ∧
      (twoNeighbourRule 0 1 y (i - 1) = 1 ∨ twoNeighbourRule 0 1 y (i + 1) = 1) := by
  refine ⟨Finsupp.single 0 1, 2, ?_, Or.inl ?_⟩ <;>
    simp only [twoNeighbourRule_apply, r126_single_apply] <;> decide

/-! ## Rule `126` -/

private noncomputable abbrev r126F : FiniteConfiguration → FiniteConfiguration :=
  finRule f126 hq126

/-- The steps of rule `126` on a translated doubled state. -/
private theorem r126_iterate_dbl (m : ℕ) (d : ℤ) (q : FiniteConfiguration) :
    r126F^[m] (FiniteConfiguration.translate d (dbl q))
      = FiniteConfiguration.translate (d - m) (dbl ((twoNeighbourRule 0 1)^[m] q)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    change finRule f126 hq126 _ = _
    rw [LocalRule.finRule_translate,
      LocalRule.finRule_dbl f126 hq126 doubledAgree_f126, r126_translate_translate,
      Function.iterate_succ_apply',
      show d - (m : ℤ) + -1 = d - ((m + 1 : ℕ) : ℤ) by push_cast; ring]

/-- **A run with guarded settings lifts to rule `126`**: from a state whose image is a doubled
state, flips follow a guarded run of `twoNeighbourRule 0 1`, the doubled state moving `g` cells left
a block. -/
theorem ReachesWithSets.exists_reachesWithHits_f126 {g : ℕ} (hg : 0 < g)
    {y z : FiniteConfiguration} {n : ℕ}
    (h : ReachesWithSets ((twoNeighbourRule 0 1)^[g]) y n z) {c : ℤ} {s : FiniteConfiguration}
    (hs : finRule f126 hq126 s = FiniteConfiguration.translate c (dbl y)) :
    ∃ s', ReachesWithHits ((finRule f126 hq126)^[g]) s n s' ∧
      finRule f126 hq126 s'
        = FiniteConfiguration.translate (c - (g : ℤ) * n) (dbl z) := by
  induction n generalizing z with
  | zero =>
    change z = y at h
    subst h
    exact ⟨s, rfl, by rwa [Nat.cast_zero, mul_zero, sub_zero]⟩
  | succ n ih =>
    obtain ⟨y', hy', hz⟩ := h
    obtain ⟨s'', hr, hF⟩ := ih hy'
    obtain ⟨e, rfl⟩ : ∃ e, g = e + 1 := ⟨g - 1, by omega⟩
    set ybar := (twoNeighbourRule 0 1)^[e] y' with hybar
    have hW : twoNeighbourRule 0 1 ybar = (twoNeighbourRule 0 1)^[e + 1] y' := by
      rw [hybar, Function.iterate_succ_apply']
    set d := c - ((e + 1 : ℕ) : ℤ) * n - e with hd
    have h1 : r126F^[e + 1] s'' = FiniteConfiguration.translate d (dbl ybar) := by
      rw [Function.iterate_succ_apply, show r126F s'' = _ from hF, r126_iterate_dbl]
    have hc : c - ((e + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) = d + -1 := by
      rw [hd]
      push_cast
      ring
    rcases hz with rfl | ⟨i, h0, hnb, rfl⟩
    · refine ⟨r126F^[e + 1] s'', ⟨s'', hr, by simp⟩, ?_⟩
      change r126F (r126F^[e + 1] s'') = _
      rw [h1]
      change finRule f126 hq126 _ = _
      rw [LocalRule.finRule_translate, LocalRule.finRule_dbl f126 hq126 doubledAgree_f126,
        r126_translate_translate, hW, hc]
    · rw [← hW] at h0 hnb
      obtain ⟨p, hp⟩ := exists_finRule_f126_dbl_add_single ybar i h0 hnb
      refine ⟨r126F^[e + 1] s'' + Finsupp.single (p + d) 1, ⟨s'', hr, ?_⟩, ?_⟩
      · rw [add_sub_cancel_left]
        exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
      · change r126F _ = _
        rw [h1, ← r126_translate_single, ← r126_translate_add]
        change finRule f126 hq126 _ = _
        rw [LocalRule.finRule_translate,
          hp, r126_translate_translate, hW, hc]

/-- The hypotheses of `ReachesWithSets.exists_reachesWithHits_f126` hold together: one block with
no setting from the image of a single cell. -/
theorem ReachesWithSets.exists_reachesWithHits_f126_nonvacuous :
    ∃ (g n : ℕ) (y z s : FiniteConfiguration) (c : ℤ), 0 < g ∧ 0 < n ∧
      ReachesWithSets ((twoNeighbourRule 0 1)^[g]) y n z ∧
      finRule f126 hq126 s = FiniteConfiguration.translate c (dbl y) := by
  refine ⟨1, 1, twoNeighbourRule 0 1 (Finsupp.single 0 1), _, dbl (Finsupp.single 0 1), -1,
    one_pos, one_pos, reachesWithSets_iterate _ _ _, ?_⟩
  exact LocalRule.finRule_dbl f126 hq126 doubledAgree_f126 _

/-- Two states whose images are doubled states of one alignment are brought to one state. -/
private theorem r126_common_of_dbl {g : ℕ} (hg : 0 < g) {s t y y' : FiniteConfiguration} {c : ℤ}
    (hy : y ≠ 0) (hy' : y' ≠ 0) (hs : r126F s = FiniteConfiguration.translate c (dbl y))
    (ht : r126F t = FiniteConfiguration.translate c (dbl y')) :
    ∃ k z, ReachesWithHits (r126F^[g]) s k z ∧ ReachesWithHits (r126F^[g]) t k z := by
  obtain ⟨n, Z, h1, h2⟩ := exists_reachesWithSets_common_twoNeighbourRule hg hy hy'
  obtain ⟨s', rs, fs⟩ := h1.exists_reachesWithHits_f126 hg hs
  obtain ⟨t', rt, ft⟩ := h2.exists_reachesWithHits_f126 hg ht
  have eq : r126F^[g] s' = r126F^[g] t' := by
    obtain ⟨e, rfl⟩ : ∃ e, g = e + 1 := ⟨g - 1, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show r126F s' = r126F t' from fs.trans ft.symm]
  refine ⟨n + 1, r126F^[g] s', reachesWithHits_add_iff.2 ⟨s', rs, ?_⟩,
    reachesWithHits_add_iff.2 ⟨t', rt, ?_⟩⟩
  · exact reachesWithHits_iterate _ _ 1
  · rw [eq]
    exact reachesWithHits_iterate _ _ 1

/-- The rightmost set cell `r` has `r + t` odd. -/
private def R126Rgt (w : FiniteConfiguration) (t : ℕ) : Prop :=
  ∃ r : ℤ, w r ≠ 0 ∧ (∀ i, w i ≠ 0 → i ≤ r) ∧ (r + t) % 2 = 1

private theorem r126_h001 : f126 0 0 1 = 1 := by decide

private theorem r126_h100 : f126 1 0 0 = 1 := by decide

private theorem r126_lft_iterate {w : FiniteConfiguration} {t : ℕ} (h : PHLft w t) (n : ℕ) :
    PHLft (r126F^[n] w) (t + n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ph_lft_step r126_h001 ih

private theorem r126_rgt_step {w : FiniteConfiguration} {t : ℕ} (h : R126Rgt w t) :
    R126Rgt (r126F w) (t + 1) := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have zero : ∀ i, r < i → w i = 0 := fun i hi => by
    by_contra c
    exact absurd (h2 i c) (not_le.2 hi)
  refine ⟨r + 1, ?_, fun i hi => ?_, by push_cast; omega⟩
  · rw [finRule_apply, add_sub_cancel_right, zero (r + 1) (by omega),
      zero (r + 1 + 1) (by omega), ph_eq_one h1, r126_h100]
    exact one_ne_zero
  · by_contra c
    rw [finRule_apply, zero (i - 1) (by omega), zero i (by omega), zero (i + 1) (by omega),
      hq126] at hi
    exact hi rfl

private theorem r126_rgt_iterate {w : FiniteConfiguration} {t : ℕ} (h : R126Rgt w t) (n : ℕ) :
    R126Rgt (r126F^[n] w) (t + n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact r126_rgt_step ih

/-- Three blocks take any state to a nonzero state of even diameter whose first set cell has a
fixed class. -/
private theorem r126_run (g : ℕ) (x : FiniteConfiguration) :
    ∃ w, ReachesWithHits (r126F^[g]) x 3 w ∧ PHLft w (3 * g) ∧ R126Rgt w (3 * g) := by
  set U := r126F^[g] with hU
  obtain ⟨y, hy, hy0⟩ := ph_exists_ne_zero U x (-(g : ℤ))
  have ne : ∀ w, w ≠ 0 → U w ≠ 0 := fun w hw =>
    ph_iterate_ne (ph_ne_of_grow f126 hq126 (Or.inl r126_h001)) _ hw
  have left : ∃ z, ReachesWithHits U x 2 z ∧ PHLft z (2 * g) := by
    have hw : U y ≠ 0 := ne _ hy0
    have hs : (U y).support.Nonempty := Finsupp.support_nonempty_iff.2 hw
    set L := (U y).support.min' hs with hL
    have hL1 : U y L ≠ 0 := Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs)
    have hL2 : ∀ i, U y i ≠ 0 → L ≤ i := fun i hi =>
      Finset.min'_le _ i (Finsupp.mem_support_iff.2 hi)
    rcases Int.emod_two_eq (L + ((2 * g : ℕ) : ℤ)) with c | c
    · exact ⟨_, ph_pad hy 1, L, hL1, hL2, c⟩
    · refine ⟨_, ph_flip hy (L - 1) 1, L - 1, ?_, fun i hi => ?_, by omega⟩
      · rw [ph_update_apply, ite_eq_left rfl]; exact one_ne_zero
      · rw [ph_update_apply] at hi
        split_ifs at hi with d
        · omega
        · have := hL2 i hi; omega
  obtain ⟨z, hz, hzL⟩ := left
  have hwL : PHLft (U z) (3 * g) := by
    rw [show 3 * g = 2 * g + g by omega]
    exact r126_lft_iterate hzL g
  have hw : U z ≠ 0 := by
    obtain ⟨l, h1, -, -⟩ := hwL
    intro e
    rw [e] at h1
    exact h1 rfl
  have hs : (U z).support.Nonempty := Finsupp.support_nonempty_iff.2 hw
  set R := (U z).support.max' hs with hR
  have hR1 : U z R ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs)
  have hR2 : ∀ i, U z i ≠ 0 → i ≤ R := fun i hi =>
    Finset.le_max' _ i (Finsupp.mem_support_iff.2 hi)
  rcases Int.emod_two_eq (R + ((3 * g : ℕ) : ℤ)) with c | c
  · refine ⟨_, ph_flip hz (R + 1) 1, ?_, R + 1, ?_, fun i hi => ?_, by omega⟩
    · obtain ⟨l, h1, h2, h3⟩ := hwL
      have hlR := hR2 l h1
      refine ⟨l, ?_, fun i hi => ?_, h3⟩
      · rw [ph_update_apply, ite_eq_right (by omega)]; exact h1
      · rw [ph_update_apply] at hi
        split_ifs at hi with d
        · omega
        · exact h2 i hi
    · rw [ph_update_apply, ite_eq_left rfl]; exact one_ne_zero
    · rw [ph_update_apply] at hi
      split_ifs at hi with d
      · omega
      · have := hR2 i hi; omega
  · exact ⟨_, ph_pad hz 1, hwL, R, hR1, hR2, c⟩

private theorem r126_even_diam {w : FiniteConfiguration} {t : ℕ} (hL : PHLft w t)
    (hR : R126Rgt w t) : w ≠ 0 ∧ Even (FiniteConfiguration.diam w) := by
  obtain ⟨l, l1, l2, l3⟩ := hL
  obtain ⟨r, r1, r2, r3⟩ := hR
  have hs : w.support.Nonempty := ⟨l, Finsupp.mem_support_iff.2 l1⟩
  have emin : w.support.min' hs = l :=
    le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 l1))
      (Finset.le_min' _ _ _ fun i hi => l2 i (Finsupp.mem_support_iff.1 hi))
  have emax : w.support.max' hs = r :=
    le_antisymm (Finset.max'_le _ _ _ fun i hi => r2 i (Finsupp.mem_support_iff.1 hi))
      (Finset.le_max' _ _ (Finsupp.mem_support_iff.2 r1))
  have hlr := r2 l l1
  refine ⟨Finsupp.support_nonempty_iff.1 hs, ?_⟩
  rw [FiniteConfiguration.diam, dite_eq_left hs, emin, emax, Nat.even_iff]
  omega

/-- The first set cell of a translated doubled state has the class of the translation. -/
private theorem r126_dbl_class {w q : FiniteConfiguration} {c : ℤ} {t : ℕ} (hL : PHLft w t)
    (e : w = FiniteConfiguration.translate c (dbl q)) : (c + t) % 2 = 0 := by
  obtain ⟨l, l1, l2, l3⟩ := hL
  have cell : ∀ i, w i = q ((i - c) / 2) := fun i => by
    rw [e, r126_translate_apply, dbl_apply]
  have : (l - c) % 2 = 0 := by
    by_contra odd
    have h : w (l - 1) ≠ 0 := by
      rw [cell, show (l - 1 - c) / 2 = (l - c) / 2 by omega, ← cell]
      exact l1
    have := l2 _ h
    omega
  omega

private theorem r126_dbl_translate (d : ℤ) (q : FiniteConfiguration) :
    dbl (FiniteConfiguration.translate d q) = FiniteConfiguration.translate (2 * d) (dbl q) := by
  ext j
  rw [dbl_apply, r126_translate_apply, r126_translate_apply, dbl_apply,
    show (j - 2 * d) / 2 = j / 2 - d by omega]

/-- At every `g > 0`, a flip of at most one cell after every `g`-th step brings any two finite
states of rule `126` to one state ([RuleSpace] §6). -/
theorem exists_reachesWithHits_common_f126 {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f126 hq126)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f126 hq126)^[g]) y k z := by
  change ∃ k z, ReachesWithHits (r126F^[g]) x k z ∧ ReachesWithHits (r126F^[g]) y k z
  obtain ⟨a, ha, aL, aR⟩ := r126_run g x
  obtain ⟨b, hb, bL, bR⟩ := r126_run g y
  obtain ⟨a0, aE⟩ := r126_even_diam aL aR
  obtain ⟨b0, bE⟩ := r126_even_diam bL bR
  obtain ⟨t₁, h₁⟩ := (exists_reproduces_iterate_f126_iff a).2 ⟨a0, aE⟩
  obtain ⟨t₂, h₂⟩ := (exists_reproduces_iterate_f126_iff b).2 ⟨b0, bE⟩
  set m := t₁ + t₂ with hm
  have hmg : m ≤ g * m := Nat.le_mul_of_pos_left m hg
  have rep : ∀ (w : FiniteConfiguration) (t : ℕ), t ≤ g * m →
      Reproduces r126F (r126F^[t] w) → Reproduces r126F (r126F^[g * m] w) := by
    intro w t ht h
    have := Reproduces.iterate f126 hq126 h (g * m - t)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel ht] at this
  obtain ⟨a1, q, c, ea⟩ := (reproduces_iff_dbl_f126 _).1 (rep a t₁ (by omega) h₁)
  obtain ⟨b1, q', c', eb⟩ := (reproduces_iff_dbl_f126 _).1 (rep b t₂ (by omega) h₂)
  have ca := r126_dbl_class (r126_lft_iterate aL (g * m)) ea
  have cb := r126_dbl_class (r126_lft_iterate bL (g * m)) eb
  obtain ⟨d, hd⟩ : ∃ d, c' = c + 2 * d := ⟨(c' - c) / 2, by omega⟩
  have eb' : r126F^[g * m] b
      = FiniteConfiguration.translate c (dbl (FiniteConfiguration.translate d q')) := by
    rw [eb, r126_dbl_translate, r126_translate_translate, hd]
  have image : ∀ (w p : FiniteConfiguration), w ≠ 0 →
      w = FiniteConfiguration.translate c (dbl p) →
      r126F w = FiniteConfiguration.translate (c + -1) (dbl (twoNeighbourRule 0 1 p)) ∧
        twoNeighbourRule 0 1 p ≠ 0 := by
    intro w p hw e
    have h : r126F w = FiniteConfiguration.translate (c + -1) (dbl (twoNeighbourRule 0 1 p)) := by
      rw [e]
      change finRule f126 hq126 _ = _
      rw [LocalRule.finRule_translate, LocalRule.finRule_dbl f126 hq126 doubledAgree_f126,
        r126_translate_translate]
    refine ⟨h, fun z => ?_⟩
    have nz : r126F w ≠ 0 := ph_ne_of_grow f126 hq126 (Or.inl r126_h001) w hw
    apply nz
    rw [h, z]
    ext j
    rw [r126_translate_apply, dbl_apply]
    rfl
  obtain ⟨sa, na⟩ := image _ _ a1 ea
  obtain ⟨sb, nb⟩ := image _ _ b1 eb'
  obtain ⟨k, z, u, v⟩ := r126_common_of_dbl hg na nb sa sb
  have pad : ∀ (w x : FiniteConfiguration), ReachesWithHits (r126F^[g]) x 3 w →
      ReachesWithHits (r126F^[g]) x (3 + m) (r126F^[g * m] w) := by
    intro w x h
    rw [Function.iterate_mul]
    exact ph_pad h m
  exact ⟨3 + m + k, z, reachesWithHits_add_iff.2 ⟨_, pad _ _ ha, u⟩,
    reachesWithHits_add_iff.2 ⟨_, pad _ _ hb, v⟩⟩

end ECA

module

public import ECA.ClearingHits
public import ECA.AdditiveHits
public import ECA.HitErasure
public import ECA.ReproductionArrival
public import ECA.KinkMonotone
import all ECA.HitErasure

/-!
# Two starts brought to one state under rare flips, by patches that grow
([RuleSpace] §6)

A rule is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`. For the elementary rules below any two finite starts can be brought to
one state. The flips are used to build a patch of a fixed form, which then persists whatever stands
beside it, and to bring the patches of the two runs to the same shape.

* `exists_reachesWithHits_common_of_solid` — solid blocks: two adjacent set cells stay set.
* `exists_reachesWithHits_common_of_checkerboard` — the checkerboard.
* `exists_reachesWithHits_common_of_columns` — columns in the frame that moves left.
* `exists_reachesWithHits_common_of_standing` — standing stretches of alternate cells.
* `exists_reachesWithHits_common_mirrorRule` — the property passes to the mirror rule.
* `exists_reachesWithHits_common_of_oneParity` — two states of one common parity, at the rules
  agreeing with rule `90` off adjacent cells; `exists_reachesWithHits_common_f18` and
  `exists_reachesWithHits_common_f146` use it at rules `18` and `146`.
* `exists_reachesWithHits_common_ofWolfram_of_mem` — by number; `85` of the elementary rules
  (`card_common_rules_of_mem`).
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## Runs, flips and the meeting of two runs -/

private theorem ph_zmod2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private theorem ph_eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := (ph_zmod2 x).resolve_left h

private theorem ph_update_apply (w : FiniteConfiguration) (j i : ℤ) (v : ZMod 2) :
    w.update j v i = if i = j then v else w i := by
  rw [Finsupp.coe_update, Function.update_apply]

private theorem ph_card_update (w : FiniteConfiguration) (j : ℤ) (v : ZMod 2) :
    (w.update j v - w).support.card ≤ 1 := by
  have h : (w.update j v - w).support ⊆ {j} := by
    intro i hi
    rw [Finsupp.mem_support_iff, sub_apply, ph_update_apply] at hi
    rw [Finset.mem_singleton]
    by_contra hij
    rw [ite_eq_right hij, sub_self] at hi
    exact hi rfl
  exact (Finset.card_le_card h).trans (by simp)

/-- A block followed by the flip that writes `v` at cell `j`. -/
private theorem ph_flip {U : FiniteConfiguration → FiniteConfiguration}
    {x y : FiniteConfiguration} {k : ℕ} (h : ReachesWithHits U x k y) (j : ℤ) (v : ZMod 2) :
    ReachesWithHits U x (k + 1) ((U y).update j v) :=
  ⟨y, h, ph_card_update _ _ _⟩

/-- Blocks with no flip. -/
private theorem ph_pad {U : FiniteConfiguration → FiniteConfiguration}
    {x y : FiniteConfiguration} {k : ℕ} (h : ReachesWithHits U x k y) (m : ℕ) :
    ReachesWithHits U x (k + m) (U^[m] y) :=
  reachesWithHits_add_iff.2 ⟨y, h, reachesWithHits_iterate U y m⟩

private def PHCommon (U : FiniteConfiguration → FiniteConfiguration) (x y : FiniteConfiguration) :
    Prop :=
  ∃ k z, ReachesWithHits U x k z ∧ ReachesWithHits U y k z

/-- After one block and at most one flip the state is nonzero. -/
private theorem ph_exists_ne_zero (U : FiniteConfiguration → FiniteConfiguration)
    (x : FiniteConfiguration) (c : ℤ) : ∃ y, ReachesWithHits U x 1 y ∧ y ≠ 0 := by
  have h0 : ReachesWithHits U x 0 x := rfl
  by_cases h : U x = 0
  · refine ⟨_, ph_flip h0 c 1, fun e => ?_⟩
    have := DFunLike.congr_fun e c
    rw [ph_update_apply, ite_eq_left rfl] at this
    exact one_ne_zero this
  · exact ⟨U x, reachesWithHits_iterate U x 1, h⟩

/-- Two runs in forms given by an interval, which a block moves outwards at fixed speeds and one
flip lengthens by `d` at either end, are brought to one state. -/
private theorem ph_common_of_forms (U : FiniteConfiguration → FiniteConfiguration)
    (S : ℕ → ℤ → ℤ → FiniteConfiguration) (G : ℤ → ℤ → Prop) {d Λ M : ℤ} (hd : 0 < d)
    (hstep : ∀ k p q, G p q → G (p - Λ) (q + M) ∧ U (S k p q) = S (k + 1) (p - Λ) (q + M))
    (hr : ∀ k p q, G p q → G p (q + d) ∧ ∃ j v, S k p (q + d) = (S k p q).update j v)
    (hl : ∀ k p q, G p q → G (p - d) q ∧ ∃ j v, S k (p - d) q = (S k p q).update j v)
    (hdvd : ∀ p q p' q', G p q → G p' q' → d ∣ q - q' ∧ d ∣ p - p')
    {x y : FiniteConfiguration} {K L : ℕ} {p q p' q' : ℤ} (hG : G p q) (hG' : G p' q')
    (hx : ReachesWithHits U x K (S K p q)) (hy : ReachesWithHits U y L (S L p' q')) :
    PHCommon U x y := by
  have pad : ∀ (z : FiniteConfiguration) (K : ℕ) (p q : ℤ), G p q →
      ReachesWithHits U z K (S K p q) → ∀ m, ∃ p' q', G p' q' ∧
        ReachesWithHits U z (K + m) (S (K + m) p' q') := by
    intro z K p q hG h m
    induction m with
    | zero => exact ⟨p, q, hG, h⟩
    | succ m ih =>
      obtain ⟨p', q', hG', h'⟩ := ih
      obtain ⟨g1, g2⟩ := hstep (K + m) p' q' hG'
      refine ⟨p' - Λ, q' + M, g1, ?_⟩
      have := ph_pad h' 1
      rwa [Function.iterate_one, g2] at this
  have main : ∀ (n k : ℕ) (p q p' q' : ℤ), (q - q').natAbs + (p - p').natAbs = n →
      G p q → G p' q' → ReachesWithHits U x k (S k p q) →
      ReachesWithHits U y k (S k p' q') → PHCommon U x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k p q p' q' hn hG hG' hx hy
      obtain ⟨d1, d2⟩ := hdvd p q p' q' hG hG'
      obtain ⟨g1, g2⟩ := hstep k p q hG
      obtain ⟨g1', g2'⟩ := hstep k p' q' hG'
      have nx : ReachesWithHits U x (k + 1) (S (k + 1) (p - Λ) (q + M)) := by
        have := ph_pad hx 1
        rwa [Function.iterate_one, g2] at this
      have ny : ReachesWithHits U y (k + 1) (S (k + 1) (p' - Λ) (q' + M)) := by
        have := ph_pad hy 1
        rwa [Function.iterate_one, g2'] at this
      have flip : ∀ (z w : FiniteConfiguration) (a b : ℤ) (T : FiniteConfiguration),
          ReachesWithHits U z k w → U w = S (k + 1) a b →
          (∃ j v, T = (S (k + 1) a b).update j v) → ReachesWithHits U z (k + 1) T := by
        rintro z w a b T h e ⟨j, v, rfl⟩
        rw [← e]
        exact ph_flip h j v
      by_cases c1 : q < q'
      · have := Int.le_of_dvd (by omega) (dvd_sub_comm.1 d1)
        obtain ⟨g3, e⟩ := hr (k + 1) _ _ g1
        refine ih _ ?_ (k + 1) _ _ _ _ rfl g3 g1' (flip x _ _ _ _ hx g2 e) ny
        omega
      by_cases c2 : q' < q
      · have := Int.le_of_dvd (by omega) d1
        obtain ⟨g3, e⟩ := hr (k + 1) _ _ g1'
        refine ih _ ?_ (k + 1) _ _ _ _ rfl g1 g3 nx (flip y _ _ _ _ hy g2' e)
        omega
      by_cases c3 : p' < p
      · have := Int.le_of_dvd (by omega) d2
        obtain ⟨g3, e⟩ := hl (k + 1) _ _ g1
        refine ih _ ?_ (k + 1) _ _ _ _ rfl g3 g1' (flip x _ _ _ _ hx g2 e) ny
        omega
      by_cases c4 : p < p'
      · have := Int.le_of_dvd (by omega) (dvd_sub_comm.1 d2)
        obtain ⟨g3, e⟩ := hl (k + 1) _ _ g1'
        refine ih _ ?_ (k + 1) _ _ _ _ rfl g1 g3 nx (flip y _ _ _ _ hy g2' e)
        omega
      obtain rfl : p = p' := by omega
      obtain rfl : q = q' := by omega
      exact ⟨k, _, hx, hy⟩
  obtain ⟨p1, q1, h1, r1⟩ := pad x K p q hG hx L
  obtain ⟨p2, q2, h2, r2⟩ := pad y L p' q' hG' hy K
  rw [Nat.add_comm L K] at r2
  exact main _ (K + L) p1 q1 p2 q2 rfl h1 h2 r1 r2

/-! ## Patches of a pattern that two adjacent cells carry along -/

/-- The data of a space-time pattern `P` of a rule `f`: two adjacent cells that agree with `P`
agree with it after a step, a patch of `P` moves outwards by `lam` cells on the left and `rho` on
the right at each step, `P` has no two adjacent zeros and has spatial period two, and nonzero
states stay nonzero. -/
private structure PHPattern (f : LocalRule) (hq : f 0 0 0 = 0) (P : ℤ → ℕ → ZMod 2)
    (lam rho : ℤ) : Prop where
  pairl : ∀ a i t, f a (P i t) (P (i + 1) t) = P i (t + 1)
  pairr : ∀ d i t, f (P i t) (P (i + 1) t) d = P (i + 1) (t + 1)
  lam01 : lam = 0 ∨ lam = 1
  rho01 : rho = 0 ∨ rho = 1
  left0 : lam = 0 → ∀ i t, f 0 0 (P i t) = 0
  left1 : lam = 1 → ∀ i t, f 0 0 (P i t) = P (i - 1) (t + 1)
  right0 : rho = 0 → ∀ i t, f (P i t) 0 0 = 0
  right1 : rho = 1 → ∀ i t, f (P i t) 0 0 = P (i + 1) (t + 1)
  nz : ∀ i t, P i t = 0 → P (i + 1) t ≠ 0
  per : ∀ i t, P (i + 2) t = P i t
  ne : ∀ w : FiniteConfiguration, w ≠ 0 → finRule f hq w ≠ 0

/-- Zero left of `c`, and agreement with `P` on the cells of `[c, a]`. -/
private def PHLeft (P : ℤ → ℕ → ZMod 2) (w : FiniteConfiguration) (t : ℕ) (c a : ℤ) : Prop :=
  c + 1 ≤ a ∧ (∀ i, i < c → w i = 0) ∧ ∀ i, c ≤ i → i ≤ a → w i = P i t

/-- Zero right of `e`, and agreement with `P` on the cells of `[b, e]`. -/
private def PHRight (P : ℤ → ℕ → ZMod 2) (w : FiniteConfiguration) (t : ℕ) (b e : ℤ) : Prop :=
  b + 1 ≤ e ∧ (∀ i, e < i → w i = 0) ∧ ∀ i, b ≤ i → i ≤ e → w i = P i t

/-- The state equal to `P` on `[p, q]` and zero elsewhere. -/
private noncomputable def phForm (P : ℤ → ℕ → ZMod 2) (t : ℕ) (p q : ℤ) : FiniteConfiguration :=
  Finsupp.onFinset (Finset.Icc p q) (fun i => if p ≤ i ∧ i ≤ q then P i t else 0) (fun i hi => by
    rw [Finset.mem_Icc]
    by_contra h
    exact hi (ite_eq_right h))

private theorem phForm_apply (P : ℤ → ℕ → ZMod 2) (t : ℕ) (p q i : ℤ) :
    phForm P t p q i = if p ≤ i ∧ i ≤ q then P i t else 0 := rfl

private theorem phForm_left (P : ℤ → ℕ → ZMod 2) (t : ℕ) {p q : ℤ} (h : p + 1 ≤ q) :
    PHLeft P (phForm P t p q) t p q :=
  ⟨h, fun i hi => by rw [phForm_apply, ite_eq_right (by omega)], fun i h1 h2 => by
    rw [phForm_apply, ite_eq_left ⟨h1, h2⟩]⟩

private theorem phForm_right (P : ℤ → ℕ → ZMod 2) (t : ℕ) {p q : ℤ} (h : p + 1 ≤ q) :
    PHRight P (phForm P t p q) t p q :=
  ⟨h, fun i hi => by rw [phForm_apply, ite_eq_right (by omega)], fun i h1 h2 => by
    rw [phForm_apply, ite_eq_left ⟨h1, h2⟩]⟩

private theorem ph_form_of_left_right {P : ℤ → ℕ → ZMod 2} {w : FiniteConfiguration} {t : ℕ}
    {c a b e : ℤ} (hL : PHLeft P w t c a) (hR : PHRight P w t b e) (hab : b ≤ a + 1) :
    w = phForm P t c (max e (c + 1)) := by
  obtain ⟨l1, l2, l3⟩ := hL
  obtain ⟨_, r2, r3⟩ := hR
  ext i
  rw [phForm_apply]
  split_ifs with h
  · by_cases hi : i ≤ a
    · exact l3 i h.1 hi
    · exact r3 i (by omega) (by omega)
  · by_cases hi : i < c
    · exact l2 i hi
    · exact r2 i (by omega)

private theorem ph_left_step {f : LocalRule} {hq : f 0 0 0 = 0} {P : ℤ → ℕ → ZMod 2}
    {lam rho : ℤ} (H : PHPattern f hq P lam rho) {w : FiniteConfiguration} {t : ℕ} {c a : ℤ}
    (h : PHLeft P w t c a) : PHLeft P (finRule f hq w) (t + 1) (c - lam) a := by
  obtain ⟨h1, h2, h3⟩ := h
  have lam0 := H.lam01
  refine ⟨by omega, fun i hi => ?_, fun i hi hia => ?_⟩
  · rw [finRule_apply, h2 (i - 1) (by omega), h2 i (by omega)]
    by_cases hc : i + 1 < c
    · rw [h2 _ hc, hq]
    · rcases lam0 with h0 | h0
      · rw [show i + 1 = c by omega, h3 c le_rfl (by omega), H.left0 h0]
      · rw [h2 (i + 1) (by omega), hq]
  · rw [finRule_apply]
    by_cases hc : c ≤ i
    · by_cases hlt : i < a
      · rw [h3 i hc hia, h3 (i + 1) (by omega) (by omega), H.pairl]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [add_sub_cancel_right, h3 j (by omega) (by omega), h3 (j + 1) hc hia, H.pairr]
    · have hl : lam = 1 := by omega
      rw [h2 (i - 1) (by omega), h2 i (by omega), show i + 1 = c by omega,
        h3 c le_rfl (by omega), H.left1 hl, show c - 1 = i by omega]

private theorem ph_right_step {f : LocalRule} {hq : f 0 0 0 = 0} {P : ℤ → ℕ → ZMod 2}
    {lam rho : ℤ} (H : PHPattern f hq P lam rho) {w : FiniteConfiguration} {t : ℕ} {b e : ℤ}
    (h : PHRight P w t b e) : PHRight P (finRule f hq w) (t + 1) b (e + rho) := by
  obtain ⟨h1, h2, h3⟩ := h
  have rho0 := H.rho01
  refine ⟨by omega, fun i hi => ?_, fun i hib hi => ?_⟩
  · rw [finRule_apply, h2 i (by omega), h2 (i + 1) (by omega)]
    by_cases hc : e < i - 1
    · rw [h2 _ hc, hq]
    · rcases rho0 with h0 | h0
      · rw [show i - 1 = e by omega, h3 e (by omega) le_rfl, H.right0 h0]
      · rw [h2 (i - 1) (by omega), hq]
  · rw [finRule_apply]
    by_cases hc : i ≤ e
    · by_cases hlt : b < i
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [add_sub_cancel_right, h3 j (by omega) (by omega), h3 (j + 1) hib hc, H.pairr]
      · rw [h3 i hib hc, h3 (i + 1) (by omega) (by omega), H.pairl]
    · have hr : rho = 1 := by omega
      rw [h2 i (by omega), h2 (i + 1) (by omega), show i - 1 = e by omega,
        h3 e (by omega) le_rfl, H.right1 hr, show e + 1 = i by omega]

private theorem ph_left_iterate {f : LocalRule} {hq : f 0 0 0 = 0} {P : ℤ → ℕ → ZMod 2}
    {lam rho : ℤ} (H : PHPattern f hq P lam rho) {w : FiniteConfiguration} {t : ℕ} {c a : ℤ}
    (h : PHLeft P w t c a) (n : ℕ) :
    PHLeft P ((finRule f hq)^[n] w) (t + n) (c - n * lam) a := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', show c - ((n + 1 : ℕ) : ℤ) * lam = c - n * lam - lam by
      push_cast; ring, ← Nat.add_assoc]
    exact ph_left_step H ih

private theorem ph_right_iterate {f : LocalRule} {hq : f 0 0 0 = 0} {P : ℤ → ℕ → ZMod 2}
    {lam rho : ℤ} (H : PHPattern f hq P lam rho) {w : FiniteConfiguration} {t : ℕ} {b e : ℤ}
    (h : PHRight P w t b e) (n : ℕ) :
    PHRight P ((finRule f hq)^[n] w) (t + n) b (e + n * rho) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', show e + ((n + 1 : ℕ) : ℤ) * rho = e + n * rho + rho by
      push_cast; ring, ← Nat.add_assoc]
    exact ph_right_step H ih

private theorem ph_iterate_ne {U : FiniteConfiguration → FiniteConfiguration}
    (h : ∀ w, w ≠ 0 → U w ≠ 0) (n : ℕ) {w : FiniteConfiguration} (hw : w ≠ 0) :
    U^[n] w ≠ 0 := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

/-- Every run of a rule with a pattern comes to be a patch of it on an interval. -/
private theorem ph_pattern_run {f : LocalRule} {hq : f 0 0 0 = 0} {P : ℤ → ℕ → ZMod 2}
    {lam rho : ℤ} (H : PHPattern f hq P lam rho) (g : ℕ) (x : FiniteConfiguration) :
    ∃ K p q, p + 1 ≤ q ∧
      ReachesWithHits ((finRule f hq)^[g]) x K (phForm P (K * g) p q) := by
  set U := (finRule f hq)^[g] with hU
  have block : ∀ k : ℕ, (k + 1) * g = k * g + g := fun k => Nat.succ_mul k g
  obtain ⟨y, hy, hy0⟩ := ph_exists_ne_zero U x 0
  -- the patch at the right end
  have right : ∃ z b e, ReachesWithHits U x 2 z ∧ PHRight P z (2 * g) b e := by
    have hw : U y ≠ 0 := ph_iterate_ne H.ne g hy0
    have hs : (U y).support.Nonempty := Finsupp.support_nonempty_iff.2 hw
    set R := (U y).support.max' hs with hR
    have hR1 : U y R = 1 := ph_eq_one (Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs))
    have hR0 : ∀ i, R < i → U y i = 0 := fun i hi => by
      by_contra h
      exact absurd (Finset.le_max' _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    have run := ph_flip hy (R + 1) (P (R + 1) (2 * g))
    by_cases h : P R (2 * g) = 0
    · have h1 : P (R + 1) (2 * g) = 1 := ph_eq_one (H.nz _ _ h)
      refine ⟨_, R + 1, R + 2, run, by omega, fun i hi => ?_, fun i hi hi' => ?_⟩
      · rw [ph_update_apply, ite_eq_right (by omega), hR0 i (by omega)]
      · rw [ph_update_apply]
        split_ifs with c
        · rw [c]
        · obtain rfl : i = R + 2 := by omega
          rw [hR0 _ (by omega), H.per, h]
    · refine ⟨_, R, R + 1, run, le_rfl, fun i hi => ?_, fun i hi hi' => ?_⟩
      · rw [ph_update_apply, ite_eq_right (by omega), hR0 i (by omega)]
      · rw [ph_update_apply]
        split_ifs with c
        · rw [c]
        · obtain rfl : i = R := by omega
          rw [hR1, ph_eq_one h]
  -- the patch at the left end
  have left : ∃ z c a b e, ReachesWithHits U x 3 z ∧ PHLeft P z (3 * g) c a ∧
      PHRight P z (3 * g) b e := by
    obtain ⟨z, b, e, hz, hzR⟩ := right
    have hwR : PHRight P (U z) (3 * g) b (e + g * rho) := by
      rw [show 3 * g = 2 * g + g by omega]
      exact ph_right_iterate H hzR g
    have hw : U z ≠ 0 := by
      refine ph_iterate_ne H.ne g fun h0 => ?_
      obtain ⟨h1, -, h3⟩ := hzR
      have a0 := h3 b le_rfl (by omega)
      have a1 := h3 (b + 1) (by omega) h1
      rw [h0, zero_apply] at a0 a1
      exact H.nz b _ a0.symm a1.symm
    have hs : (U z).support.Nonempty := Finsupp.support_nonempty_iff.2 hw
    set L := (U z).support.min' hs with hL
    have hL1 : U z L = 1 := ph_eq_one (Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs))
    have hL0 : ∀ i, i < L → U z i = 0 := fun i hi => by
      by_contra h
      exact absurd (Finset.min'_le _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    have hLe : L ≤ e + g * rho := by
      by_contra h
      rw [hwR.2.1 L (by omega)] at hL1
      exact zero_ne_one hL1
    have run := ph_flip hz (L - 1) (P (L - 1) (3 * g))
    have keep : PHRight P ((U z).update (L - 1) (P (L - 1) (3 * g))) (3 * g) b
        (e + g * rho) := by
      refine ⟨hwR.1, fun i hi => ?_, fun i hi hi' => ?_⟩
      · rw [ph_update_apply, ite_eq_right (by omega), hwR.2.1 i hi]
      · rw [ph_update_apply]
        split_ifs with c
        · rw [c]
        · exact hwR.2.2 i hi hi'
    by_cases h : P L (3 * g) = 0
    · have h1 : P (L - 1) (3 * g) = 1 := by
        refine ph_eq_one fun h0 => ?_
        have := H.nz _ _ h0
        rw [sub_add_cancel] at this
        exact this h
      refine ⟨_, L - 2, L - 1, b, _, run, ⟨by omega, fun i hi => ?_, fun i hi hi' => ?_⟩, keep⟩
      · rw [ph_update_apply, ite_eq_right (by omega), hL0 i (by omega)]
      · rw [ph_update_apply]
        split_ifs with c
        · rw [c]
        · obtain rfl : i = L - 2 := by omega
          have := H.per (L - 2) (3 * g)
          rw [sub_add_cancel] at this
          rw [hL0 _ (by omega), ← this, h]
    · refine ⟨_, L - 1, L, b, _, run, ⟨by omega, fun i hi => ?_, fun i hi hi' => ?_⟩, keep⟩
      · rw [ph_update_apply, ite_eq_right (by omega), hL0 i (by omega)]
      · rw [ph_update_apply]
        split_ifs with c
        · rw [c]
        · obtain rfl : i = L := by omega
          rw [hL1, ph_eq_one h]
  -- filling the cells between
  have fill : ∀ (n k : ℕ) (w : FiniteConfiguration) (c a b e : ℤ), (b - a).toNat = n →
      ReachesWithHits U x k w → PHLeft P w (k * g) c a → PHRight P w (k * g) b e →
      ∃ K p q, p + 1 ≤ q ∧ ReachesWithHits U x K (phForm P (K * g) p q) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k w c a b e hn hw hL hR
      by_cases hab : b ≤ a + 1
      · have e1 := ph_form_of_left_right hL hR hab
        exact ⟨k, c, max e (c + 1), le_max_right _ _, e1 ▸ hw⟩
      have hL' : PHLeft P (U w) ((k + 1) * g) (c - g * lam) a := by
        rw [block]
        exact ph_left_iterate H hL g
      have hR' : PHRight P (U w) ((k + 1) * g) b (e + g * rho) := by
        rw [block]
        exact ph_right_iterate H hR g
      have run := ph_flip hw (a + 1) (P (a + 1) ((k + 1) * g))
      refine ih _ ?_ (k + 1) _ (c - g * lam) (a + 1) b (e + g * rho) rfl run
        ⟨by have := hL'.1; omega, fun i hi => ?_, fun i hi hi' => ?_⟩
        ⟨hR'.1, fun i hi => ?_, fun i hi hi' => ?_⟩
      · omega
      · have := hL'.1
        rw [ph_update_apply, ite_eq_right (by omega), hL'.2.1 i hi]
      · rw [ph_update_apply]
        split_ifs with cc
        · rw [cc]
        · exact hL'.2.2 i hi (by omega)
      · have := hR'.1
        rw [ph_update_apply, ite_eq_right (by omega), hR'.2.1 i hi]
      · rw [ph_update_apply]
        split_ifs with cc
        · rw [cc]
        · exact hR'.2.2 i hi hi'
  obtain ⟨z, c, a, b, e, hz, hL, hR⟩ := left
  exact fill _ 3 z c a b e rfl hz hL hR

/-- Any two starts of a rule with a pattern are brought to one state. -/
private theorem ph_common_of_pattern {f : LocalRule} {hq : f 0 0 0 = 0}
    {P : ℤ → ℕ → ZMod 2} {lam rho : ℤ} (H : PHPattern f hq P lam rho) (g : ℕ)
    (x y : FiniteConfiguration) : PHCommon ((finRule f hq)^[g]) x y := by
  obtain ⟨K, p, q, hG, hx⟩ := ph_pattern_run H g x
  obtain ⟨L, p', q', hG', hy⟩ := ph_pattern_run H g y
  have l0 := H.lam01
  have r0 := H.rho01
  have l1 : 0 ≤ (g : ℤ) * lam := mul_nonneg (by omega) (by omega)
  have r1 : 0 ≤ (g : ℤ) * rho := mul_nonneg (by omega) (by omega)
  refine ph_common_of_forms _ (fun k p q => phForm P (k * g) p q) (fun p q => p + 1 ≤ q)
    (d := 1) (Λ := g * lam) (M := g * rho) one_pos ?_ ?_ ?_
    (fun _ _ _ _ _ _ => ⟨one_dvd _, one_dvd _⟩) hG hG' hx hy
  · intro k p q h
    have h' : p - g * lam + 1 ≤ q + g * rho := by omega
    refine ⟨h', ?_⟩
    have a := ph_left_iterate H (phForm_left P (k * g) h) g
    have b := ph_right_iterate H (phForm_right P (k * g) h) g
    rw [← Nat.succ_mul] at a b
    have e := ph_form_of_left_right a b (by omega)
    rwa [max_eq_left (by omega)] at e
  · intro k p q h
    refine ⟨by omega, q + 1, P (q + 1) (k * g), Finsupp.ext fun i => ?_⟩
    simp only [ph_update_apply, phForm_apply]
    by_cases c : i = q + 1
    · rw [ite_eq_left c, ite_eq_left (by omega), c]
    · rw [ite_eq_right c]
      exact ite_cond_congr (propext (by omega))
  · intro k p q h
    refine ⟨by omega, p - 1, P (p - 1) (k * g), Finsupp.ext fun i => ?_⟩
    simp only [ph_update_apply, phForm_apply]
    by_cases c : i = p - 1
    · rw [ite_eq_left c, ite_eq_left (by omega), c]
    · rw [ite_eq_right c]
      exact ite_cond_congr (propext (by omega))

/-- A rule that sends `0 0 1` or `1 0 0` to `1` keeps nonzero states nonzero. -/
private theorem ph_ne_of_grow (f : LocalRule) (hq : f 0 0 0 = 0)
    (h : f 0 0 1 = 1 ∨ f 1 0 0 = 1) (w : FiniteConfiguration) (hw : w ≠ 0) :
    finRule f hq w ≠ 0 := by
  have hs : w.support.Nonempty := Finsupp.support_nonempty_iff.2 hw
  intro e
  rcases h with h | h
  · set L := w.support.min' hs with hL
    have hL1 : w L = 1 := ph_eq_one (Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs))
    have hL0 : ∀ i, i < L → w i = 0 := fun i hi => by
      by_contra h
      exact absurd (Finset.min'_le _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    have := DFunLike.congr_fun e (L - 1)
    rw [finRule_apply, sub_add_cancel, hL0 _ (by omega), hL0 _ (by omega), hL1, h] at this
    exact one_ne_zero this
  · set R := w.support.max' hs with hR
    have hR1 : w R = 1 := ph_eq_one (Finsupp.mem_support_iff.1 (Finset.max'_mem _ hs))
    have hR0 : ∀ i, R < i → w i = 0 := fun i hi => by
      by_contra h
      exact absurd (Finset.le_max' _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    have := DFunLike.congr_fun e (R + 1)
    rw [finRule_apply, add_sub_cancel_right, hR0 _ (by omega : R < R + 1),
      hR0 _ (by omega : R < R + 1 + 1), hR1, h] at this
    exact one_ne_zero this

/-! ## Solid blocks and the checkerboard -/

/-- **Rules at which two adjacent set cells stay set** ([RuleSpace] §6): if `0 1 1`, `1 1 0` and
`1 1 1` give `1`, and `0 0 1` or `1 0 0` does, any two finite starts are brought to one state under
a flip after every `g`-th step. -/
theorem exists_reachesWithHits_common_of_solid (f : LocalRule) (hq : f 0 0 0 = 0)
    (h011 : f 0 1 1 = 1) (h110 : f 1 1 0 = 1) (h111 : f 1 1 1 = 1)
    (hgrow : f 0 0 1 = 1 ∨ f 1 0 0 = 1) (g : ℕ) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z := by
  have val : ∀ v : ZMod 2, ((v.val : ℤ) = 0 ∧ v = 0) ∨ ((v.val : ℤ) = 1 ∧ v = 1) := by decide
  have H : PHPattern f hq (fun _ _ => 1) (f 0 0 1).val (f 1 0 0).val := by
    refine ⟨fun a _ _ => ?_, fun d _ _ => ?_, ?_, ?_, fun h _ _ => ?_, fun h _ _ => ?_,
      fun h _ _ => ?_, fun h _ _ => ?_, fun _ _ h => absurd h one_ne_zero, fun _ _ => rfl,
      ph_ne_of_grow f hq hgrow⟩
    · rcases ph_zmod2 a with rfl | rfl <;> assumption
    · rcases ph_zmod2 d with rfl | rfl <;> assumption
    · exact (val (f 0 0 1)).imp (·.1) (·.1)
    · exact (val (f 1 0 0)).imp (·.1) (·.1)
    · rcases val (f 0 0 1) with ⟨_, e⟩ | ⟨c, _⟩
      · exact e
      · omega
    · rcases val (f 0 0 1) with ⟨c, _⟩ | ⟨_, e⟩
      · omega
      · exact e
    · rcases val (f 1 0 0) with ⟨_, e⟩ | ⟨c, _⟩
      · exact e
      · omega
    · rcases val (f 1 0 0) with ⟨c, _⟩ | ⟨_, e⟩
      · omega
      · exact e
  exact ph_common_of_pattern H g x y

/-- The hypotheses of `exists_reachesWithHits_common_of_solid` hold together at rule `218`. -/
theorem exists_reachesWithHits_common_of_solid_nonvacuous :
    ∃ f : LocalRule, f = LocalRule.ofWolfram 218 ∧ f 0 0 0 = 0 ∧ f 0 1 1 = 1 ∧ f 1 1 0 = 1 ∧
      f 1 1 1 = 1 ∧ (f 0 0 1 = 1 ∨ f 1 0 0 = 1) :=
  ⟨_, rfl, by decide +kernel⟩

/-- The checkerboard: `1` exactly where the cell and the time have even sum. -/
private def phChecker (i : ℤ) (t : ℕ) : ZMod 2 := if Even (i + (t : ℤ)) then 1 else 0

private theorem phChecker_shift {i j : ℤ} {s t : ℕ} (h : (i + s - (j + t)) % 2 = 0) :
    phChecker i s = phChecker j t := by
  unfold phChecker
  refine ite_cond_congr (propext ?_)
  rw [Int.even_iff, Int.even_iff]
  omega

private theorem phChecker_cases (i : ℤ) (t : ℕ) :
    (phChecker i t = 1 ∧ (i + t) % 2 = 0) ∨ (phChecker i t = 0 ∧ (i + t) % 2 = 1) := by
  unfold phChecker
  by_cases h : Even (i + (t : ℤ))
  · exact Or.inl ⟨ite_eq_left h, Int.even_iff.1 h⟩
  · exact Or.inr ⟨ite_eq_right h, Int.not_even_iff.1 h⟩

private theorem phChecker_succ_cell (i : ℤ) (t : ℕ) :
    phChecker (i + 1) t = phChecker i t + 1 := by
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  rcases phChecker_cases (i + 1) t with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases phChecker_cases i t with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | omega
    | simp [a, c, two]

/-- **Rules that carry the checkerboard** ([RuleSpace] §6): if `0 0 1`, `1 0 1` and `1 0 0` give
`1` and `0 1 0`, `0 1 1` and `1 1 0` give `0`, any two finite starts are brought to one state under
a flip after every `g`-th step. -/
theorem exists_reachesWithHits_common_of_checkerboard (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : f 0 0 1 = 1) (h101 : f 1 0 1 = 1) (h100 : f 1 0 0 = 1)
    (h010 : f 0 1 0 = 0) (h011 : f 0 1 1 = 0) (h110 : f 1 1 0 = 0)
    (g : ℕ) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z := by
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have H : PHPattern f hq phChecker 1 1 := by
    refine ⟨fun a i t => ?_, fun d i t => ?_, Or.inr rfl, Or.inr rfl, by simp,
      fun _ i t => ?_, by simp, fun _ i t => ?_, fun i t h => ?_, fun i t => ?_,
      ph_ne_of_grow f hq (Or.inl h001)⟩
    · have next : phChecker i (t + 1) = phChecker i t + 1 := by
        rw [← phChecker_succ_cell]
        exact phChecker_shift (by push_cast; omega)
      rw [next, phChecker_succ_cell]
      rcases ph_zmod2 (phChecker i t) with e | e <;> rcases ph_zmod2 a with rfl | rfl <;>
        simp only [e, zero_add, two] <;> assumption
    · have next : phChecker (i + 1) (t + 1) = phChecker i t := phChecker_shift (by push_cast; omega)
      rw [next, phChecker_succ_cell]
      rcases ph_zmod2 (phChecker i t) with e | e <;> rcases ph_zmod2 d with rfl | rfl <;>
        simp only [e, zero_add, two] <;> assumption
    · have next : phChecker (i - 1) (t + 1) = phChecker i t := phChecker_shift (by push_cast; omega)
      rw [next]
      rcases ph_zmod2 (phChecker i t) with e | e <;> rw [e] <;> assumption
    · have next : phChecker (i + 1) (t + 1) = phChecker i t := phChecker_shift (by push_cast; omega)
      rw [next]
      rcases ph_zmod2 (phChecker i t) with e | e <;> rw [e] <;> assumption
    · rw [phChecker_succ_cell, h, zero_add]
      exact one_ne_zero
    · exact phChecker_shift (by omega)
  exact ph_common_of_pattern H g x y

/-- The hypotheses of `exists_reachesWithHits_common_of_checkerboard` hold together at rule
`178`. -/
theorem exists_reachesWithHits_common_of_checkerboard_nonvacuous :
    ∃ f : LocalRule, f = LocalRule.ofWolfram 178 ∧ f 0 0 0 = 0 ∧ f 0 0 1 = 1 ∧ f 1 0 1 = 1 ∧
      f 1 0 0 = 1 ∧ f 0 1 0 = 0 ∧ f 0 1 1 = 0 ∧ f 1 1 0 = 0 :=
  ⟨_, rfl, by decide +kernel⟩

/-! ## Columns in the frame that moves left -/

/-- A step read in the columns: column `j` at time `t` is cell `j - t`. -/
private theorem ph_col_step (f : LocalRule) (hq : f 0 0 0 = 0) (w : FiniteConfiguration)
    (t : ℕ) (j : ℤ) : finRule f hq w (j - ((t + 1 : ℕ) : ℤ)) =
      f (w (j - 2 - t)) (w (j - 1 - t)) (w (j - t)) := by
  rw [finRule_apply,
    show j - ((t + 1 : ℕ) : ℤ) - 1 = j - 2 - t by push_cast; ring,
    show j - ((t + 1 : ℕ) : ℤ) + 1 = j - t by push_cast; ring,
    show j - ((t + 1 : ℕ) : ℤ) = j - 1 - t by push_cast; ring]

/-- Nothing beyond column `ρ + 1`, which is set only if column `ρ` is. -/
private def PHCol (w : FiniteConfiguration) (t : ℕ) (ρ : ℤ) : Prop :=
  (∀ j, ρ + 1 < j → w (j - t) = 0) ∧ (w (ρ + 1 - t) ≠ 0 → w (ρ - t) ≠ 0)

private theorem ph_col_inv {f : LocalRule} {hq : f 0 0 0 = 0}
    (h001 : f 0 0 1 = 1) (h101 : f 1 0 1 = 1)
    (h100 : f 1 0 0 = 0) (h110 : f 1 1 0 = 0) (h111 : f 1 1 1 = 1 → f 0 1 1 = 1)
    {w : FiniteConfiguration} {t : ℕ} {ρ : ℤ} (h : PHCol w t ρ) :
    PHCol (finRule f hq w) (t + 1) ρ := by
  obtain ⟨z, imp⟩ := h
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [ph_col_step, z j hj]
    by_cases c1 : ρ + 1 < j - 2
    · rw [z _ c1, z (j - 1) (by omega), hq]
    by_cases c2 : ρ + 1 < j - 1
    · rw [z _ c2]
      rcases ph_zmod2 (w (j - 2 - t)) with e | e <;> rw [e] <;> assumption
    have e1 : j - 1 = ρ + 1 := by omega
    have e2 : j - 2 = ρ := by omega
    rw [e1, e2]
    rcases ph_zmod2 (w (ρ + 1 - t)) with a | a
    · rw [a]
      rcases ph_zmod2 (w (ρ - t)) with b | b <;> rw [b] <;> assumption
    · have := ph_eq_one (imp (a ▸ one_ne_zero))
      rw [a, this, h110]
  · rw [ph_col_step, ph_col_step, show ρ + 1 - 2 = ρ - 1 by ring,
      show ρ + 1 - 1 = ρ by ring]
    intro hne
    have key : w (ρ + 1 - t) = 0 → f (w (ρ - 1 - t)) (w (ρ - t)) 0 ≠ 0 →
        w (ρ - 1 - t) = 0 ∧ w (ρ - t) = 1 := by
      intro _ hf
      rcases ph_zmod2 (w (ρ - 1 - t)) with a | a <;>
        rcases ph_zmod2 (w (ρ - t)) with b | b <;> rw [a, b] at hf
      · exact absurd hq hf
      · exact ⟨a, b⟩
      · exact absurd h100 hf
      · exact absurd h110 hf
    rcases ph_zmod2 (w (ρ + 1 - t)) with c | c
    · rw [c] at hne
      obtain ⟨a, b⟩ := key c hne
      rw [a, b]
      rcases ph_zmod2 (w (ρ - 2 - t)) with d | d <;> rw [d]
      · rw [h001]; exact one_ne_zero
      · rw [h101]; exact one_ne_zero
    · have b := ph_eq_one (imp (c ▸ one_ne_zero))
      rw [b, c] at hne
      rw [b]
      rcases ph_zmod2 (w (ρ - 1 - t)) with a | a <;> rw [a] at hne ⊢
      · rcases ph_zmod2 (w (ρ - 2 - t)) with d | d <;> rw [d]
        · rw [h001]; exact one_ne_zero
        · rw [h101]; exact one_ne_zero
      · have k111 := ph_eq_one hne
        have k011 := h111 k111
        rcases ph_zmod2 (w (ρ - 2 - t)) with d | d <;> rw [d]
        · rw [k011]; exact one_ne_zero
        · rw [k111]; exact one_ne_zero

private theorem ph_col_iterate {f : LocalRule} {hq : f 0 0 0 = 0}
    (h001 : f 0 0 1 = 1) (h101 : f 1 0 1 = 1)
    (h100 : f 1 0 0 = 0) (h110 : f 1 1 0 = 0) (h111 : f 1 1 1 = 1 → f 0 1 1 = 1)
    {y z : FiniteConfiguration} {t : ℕ} {ρ m : ℤ} (hy : PHCol y t ρ) (hz : PHCol z t ρ)
    (hag : ∀ j, j < m → y (j - t) = z (j - t)) (n : ℕ) :
    PHCol ((finRule f hq)^[n] y) (t + n) ρ ∧ PHCol ((finRule f hq)^[n] z) (t + n) ρ ∧
      ∀ j, j < m → (finRule f hq)^[n] y (j - ((t + n : ℕ) : ℤ)) =
        (finRule f hq)^[n] z (j - ((t + n : ℕ) : ℤ)) := by
  induction n with
  | zero => exact ⟨hy, hz, hag⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨ph_col_inv h001 h101 h100 h110 h111 a,
      ph_col_inv h001 h101 h100 h110 h111 b, fun j hj => ?_⟩
    rw [← Nat.add_assoc, ph_col_step, ph_col_step, c j hj, c (j - 1) (by omega),
      c (j - 2) (by omega)]

private theorem ph_col_set {w : FiniteConfiguration} {t : ℕ} {ρ m : ℤ} (hm : m < ρ + 2)
    (h : PHCol w t ρ) (htop : m = ρ + 1 → w (ρ - t) ≠ 0) :
    PHCol (w.update (m - t) 1) t ρ := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [ph_update_apply, ite_eq_right (by omega), h.1 j hj]
  · rw [ph_update_apply, ph_update_apply]
    intro hne
    split_ifs with c
    · exact one_ne_zero
    split_ifs at hne with c'
    · exact htop (by omega)
    · exact h.2 hne

/-- **Rules whose columns, in the frame that moves left, are determined from the left**
([RuleSpace] §6): if `0 0 1`, `0 1 0` and `1 0 1` give `1`, `1 0 0` and `1 1 0` give `0`, and
`0 1 1` gives `1` if `1 1 1` does, any two finite starts are brought to one state under a flip
after every `g`-th step. -/
theorem exists_reachesWithHits_common_of_columns (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : f 0 0 1 = 1) (_h010 : f 0 1 0 = 1) (h101 : f 1 0 1 = 1)
    (h100 : f 1 0 0 = 0) (h110 : f 1 1 0 = 0) (h111 : f 1 1 1 = 1 → f 0 1 1 = 1)
    (g : ℕ) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z := by
  set U := (finRule f hq)^[g] with hU
  set ρ : ℤ := (((x.support ∪ y.support).sup Int.natAbs : ℕ) : ℤ) with hρ
  have out : ∀ w : FiniteConfiguration, w.support ⊆ x.support ∪ y.support →
      ∀ i : ℤ, i < -ρ ∨ ρ < i → w i = 0 := by
    intro w hw i hi
    by_contra h
    have : i.natAbs ≤ (x.support ∪ y.support).sup Int.natAbs :=
      Finset.le_sup (f := Int.natAbs) (hw (Finsupp.mem_support_iff.2 h))
    omega
  have start : ∀ w : FiniteConfiguration, w.support ⊆ x.support ∪ y.support → PHCol w 0 ρ := by
    intro w hw
    refine ⟨fun j hj => out w hw _ (Or.inr (by omega)), fun h => ?_⟩
    exact absurd (out w hw _ (Or.inr (by omega))) h
  have main : ∀ (n k : ℕ) (m : ℤ) (a b : FiniteConfiguration), (ρ + 2 - m).toNat = n →
      ReachesWithHits U x k a → ReachesWithHits U y k b → PHCol a (k * g) ρ →
      PHCol b (k * g) ρ → (∀ j, j < m → a (j - ((k * g : ℕ) : ℤ)) =
        b (j - ((k * g : ℕ) : ℤ))) → PHCommon U x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k m a b hn ha hb ia ib hag
      by_cases hm : m < ρ + 2
      swap
      · have : a = b := by
          ext i
          have e : i = (i + ((k * g : ℕ) : ℤ)) - ((k * g : ℕ) : ℤ) := by ring
          rw [e]
          by_cases c : i + ((k * g : ℕ) : ℤ) < m
          · exact hag _ c
          · rw [ia.1 _ (by omega), ib.1 _ (by omega)]
        exact ⟨k, a, ha, this ▸ hb⟩
      obtain ⟨ja, jb, jag⟩ := ph_col_iterate (hq := hq) h001 h101 h100 h110 h111 ia ib hag g
      rw [← Nat.succ_mul] at ja jb jag
      change PHCol (U a) _ _ at ja
      change PHCol (U b) _ _ at jb
      change ∀ j, j < m → U a (j - (((k + 1) * g : ℕ) : ℤ)) =
        U b (j - (((k + 1) * g : ℕ) : ℤ)) at jag
      set T : ℤ := (((k + 1) * g : ℕ) : ℤ) with hT
      have next : ∀ a' b' : FiniteConfiguration, ReachesWithHits U x (k + 1) a' →
          ReachesWithHits U y (k + 1) b' → PHCol a' ((k + 1) * g) ρ →
          PHCol b' ((k + 1) * g) ρ → (∀ j, j < m + 1 → a' (j - T) = b' (j - T)) →
          PHCommon U x y := fun a' b' r1 r2 i1 i2 ag =>
        ih _ (by omega) (k + 1) (m + 1) a' b' rfl r1 r2 i1 i2 ag
      have ra : ReachesWithHits U x (k + 1) (U a) := ph_pad ha 1
      have rb : ReachesWithHits U y (k + 1) (U b) := ph_pad hb 1
      have agree : ∀ a' b' : FiniteConfiguration,
          (∀ j, j < m → a' (j - T) = U a (j - T)) → (∀ j, j < m → b' (j - T) = U b (j - T)) →
          a' (m - T) = b' (m - T) → ∀ j, j < m + 1 → a' (j - T) = b' (j - T) := by
        intro a' b' e1 e2 e3 j hj
        by_cases c : j < m
        · rw [e1 j c, e2 j c, jag j c]
        · obtain rfl : j = m := by omega
          exact e3
      have below : ∀ (w : FiniteConfiguration) (j : ℤ), j < m →
          w.update (m - T) 1 (j - T) = w (j - T) := by
        intro w j hj
        rw [ph_update_apply, ite_eq_right (by omega)]
      -- the run that has column `m` clear gets it set
      have fix : ∀ u v : FiniteConfiguration, PHCol u ((k + 1) * g) ρ →
          PHCol v ((k + 1) * g) ρ → (∀ j, j < m → u (j - T) = v (j - T)) →
          u (m - T) = 0 → v (m - T) = 1 →
          PHCol (u.update (m - T) 1) ((k + 1) * g) ρ := by
        intro u v iu iv huv _ hv
        refine ph_col_set hm iu fun e => ?_
        rw [← hT, huv ρ (by omega)]
        exact iv.2 (by rw [← e, ← hT, hv]; exact one_ne_zero)
      rcases ph_zmod2 (U a (m - T)) with ea | ea <;> rcases ph_zmod2 (U b (m - T)) with eb | eb
      · exact next _ _ ra rb ja jb (agree _ _ (fun _ _ => rfl) (fun _ _ => rfl) (by rw [ea, eb]))
      · refine next _ _ (ph_flip ha (m - T) 1) rb (fix _ _ ja jb jag ea eb) jb
          (agree _ _ (below _) (fun _ _ => rfl) ?_)
        rw [ph_update_apply, ite_eq_left rfl, eb]
      · refine next _ _ ra (ph_flip hb (m - T) 1) ja
          (fix _ _ jb ja (fun j hj => (jag j hj).symm) eb ea)
          (agree _ _ (fun _ _ => rfl) (below _) ?_)
        rw [ph_update_apply, ite_eq_left rfl, ea]
      · exact next _ _ ra rb ja jb (agree _ _ (fun _ _ => rfl) (fun _ _ => rfl) (by rw [ea, eb]))
  have h0 : ∀ j, j < -ρ → x (j - ((0 * g : ℕ) : ℤ)) = y (j - ((0 * g : ℕ) : ℤ)) := by
    intro j hj
    rw [out x Finset.subset_union_left _ (Or.inl (by push_cast; omega)),
      out y Finset.subset_union_right _ (Or.inl (by push_cast; omega))]
  have sx := start x Finset.subset_union_left
  have sy := start y Finset.subset_union_right
  rw [← Nat.zero_mul g] at sx sy
  exact main _ 0 (-ρ) x y rfl rfl rfl sx sy h0

/-- The hypotheses of `exists_reachesWithHits_common_of_columns` hold together at rule `174`. -/
theorem exists_reachesWithHits_common_of_columns_nonvacuous :
    ∃ f : LocalRule, f = LocalRule.ofWolfram 174 ∧ f 0 0 0 = 0 ∧ f 0 0 1 = 1 ∧ f 0 1 0 = 1 ∧
      f 1 0 1 = 1 ∧ f 1 0 0 = 0 ∧ f 1 1 0 = 0 ∧ (f 1 1 1 = 1 → f 0 1 1 = 1) :=
  ⟨_, rfl, by decide +kernel⟩

/-! ## Standing stretches -/

/-- `1` exactly at the even cells. -/
private def phEven (i : ℤ) : ZMod 2 := if i % 2 = 0 then 1 else 0

private theorem phEven_of_even {i : ℤ} (h : i % 2 = 0) : phEven i = 1 := ite_eq_left h

private theorem phEven_of_odd {i : ℤ} (h : i % 2 = 1) : phEven i = 0 := ite_eq_right (by omega)

/-- The data of a rule with standing stretches. -/
private structure PHStand (f : LocalRule) (hq : f 0 0 0 = 0) : Prop where
  h010 : f 0 1 0 = 1
  h011 : f 0 1 1 = 1
  h100 : f 1 0 0 = 1
  h001 : f 0 0 1 = 0
  h101 : f 1 0 1 = 0
  h110 : f 1 1 0 = 0

/-- A stretch of alternate cells from the leftmost set cell `l` to `a`. -/
private def PHSLeft (w : FiniteConfiguration) (l a : ℤ) : Prop :=
  l % 2 = 0 ∧ a % 2 = 0 ∧ l ≤ a ∧ (∀ i, i < l → w i = 0) ∧ ∀ i, l ≤ i → i ≤ a → w i = phEven i

/-- A stretch of alternate cells from `b` to the rightmost set cell `e`. -/
private def PHSRight (w : FiniteConfiguration) (b e : ℤ) : Prop :=
  b % 2 = 1 ∧ e % 2 = 0 ∧ b + 1 ≤ e ∧ (∀ i, e < i → w i = 0) ∧
    ∀ i, b ≤ i → i ≤ e → w i = phEven i

private theorem ph_stand_keep {f : LocalRule} {hq : f 0 0 0 = 0} (H : PHStand f hq)
    {w : FiniteConfiguration} {p q : ℤ} (hp : p % 2 = 1) (hqe : q % 2 = 0)
    (h : ∀ i, p ≤ i → i ≤ q → w i = phEven i) (i : ℤ) (hi : p ≤ i) (hi' : i ≤ q) :
    finRule f hq w i = phEven i := by
  rw [finRule_apply]
  rcases Int.emod_two_eq i with c | c
  · have l : w (i - 1) = 0 := by
      rw [h _ (by omega) (by omega), phEven_of_odd (by omega)]
    have m : w i = 1 := by rw [h _ hi hi', phEven_of_even c]
    rw [l, m, phEven_of_even c]
    rcases ph_zmod2 (w (i + 1)) with r | r <;> rw [r]
    exacts [H.h010, H.h011]
  · have m : w i = 0 := by rw [h _ hi hi', phEven_of_odd c]
    have r : w (i + 1) = 1 := by
      rw [h _ (by omega) (by omega), phEven_of_even (by omega)]
    rw [m, r, phEven_of_odd c]
    rcases ph_zmod2 (w (i - 1)) with l | l <;> rw [l]
    exacts [H.h001, H.h101]

private theorem ph_sleft_step {f : LocalRule} {hq : f 0 0 0 = 0} (H : PHStand f hq)
    {w : FiniteConfiguration} {l a : ℤ} (h : PHSLeft w l a) : PHSLeft (finRule f hq w) l a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have zero : ∀ i, i < l → finRule f hq w i = 0 := by
    intro i hi
    rw [finRule_apply, h4 (i - 1) (by omega), h4 i hi]
    by_cases c : i + 1 < l
    · rw [h4 _ c, hq]
    · rw [show i + 1 = l by omega, h5 l le_rfl h3, phEven_of_even h1, H.h001]
  refine ⟨h1, h2, h3, zero, fun i hi hi' => ?_⟩
  refine ph_stand_keep H (p := l - 1) (q := a) (by omega) h2 (fun j hj hj' => ?_) i (by omega) hi'
  by_cases c : j < l
  · rw [h4 j c, phEven_of_odd (by omega)]
  · exact h5 j (by omega) hj'

private theorem ph_sright_two {f : LocalRule} {hq : f 0 0 0 = 0} (H : PHStand f hq)
    {w : FiniteConfiguration} {b e : ℤ} (h : PHSRight w b e) :
    PHSRight (finRule f hq (finRule f hq w)) b (e + 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  set w1 := finRule f hq w with hw1
  have s1 : ∀ i, b ≤ i → i ≤ e → w1 i = phEven i := fun i hi hi' =>
    ph_stand_keep H h1 h2 h5 i hi hi'
  have we : w e = 1 := by rw [h5 e (by omega) le_rfl, phEven_of_even h2]
  have n1 : w1 (e + 1) = 1 := by
    rw [hw1, finRule_apply, add_sub_cancel_right, we, h4 (e + 1) (by omega),
      h4 (e + 1 + 1) (by omega), H.h100]
  have z1 : ∀ i, e + 1 < i → w1 i = 0 := by
    intro i hi
    rw [hw1, finRule_apply, h4 i (by omega), h4 (i + 1) (by omega), h4 (i - 1) (by omega), hq]
  refine ⟨h1, by omega, by omega, fun i hi => ?_, fun i hi hi' => ?_⟩
  · rw [finRule_apply, z1 i (by omega), z1 (i + 1) (by omega), z1 (i - 1) (by omega), hq]
  by_cases c : i ≤ e
  · exact ph_stand_keep H h1 h2 s1 i hi c
  rcases (by omega : i = e + 1 ∨ i = e + 2) with rfl | rfl
  · rw [finRule_apply, add_sub_cancel_right, s1 e (by omega) le_rfl, phEven_of_even h2, n1,
      z1 (e + 1 + 1) (by omega), H.h110, phEven_of_odd (by omega)]
  · rw [finRule_apply, show e + 2 - 1 = e + 1 by ring, n1, z1 (e + 2) (by omega),
      z1 (e + 2 + 1) (by omega), H.h100, phEven_of_even (by omega)]

private theorem ph_stand_gap {f : LocalRule} {hq : f 0 0 0 = 0} (H : PHStand f hq)
    {w : FiniteConfiguration} {l a : ℤ} (h : PHSLeft w l a) (h0 : w (a + 1) = 0) :
    finRule f hq (finRule f hq w) (a + 1) = 0 := by
  have keep := ph_sleft_step H (ph_sleft_step H h)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have wa : w a = 1 := by rw [h5 a h3 le_rfl, phEven_of_even h2]
  rcases ph_zmod2 (w (a + 2)) with v | v
  · have s := ph_sleft_step H (hq := hq) ⟨h1, h2, h3, h4, h5⟩
    have wa1 : finRule f hq w a = 1 := by rw [s.2.2.2.2 a h3 le_rfl, phEven_of_even h2]
    have n1 : finRule f hq w (a + 1) = 1 := by
      rw [finRule_apply, add_sub_cancel_right, wa, h0, show a + 1 + 1 = a + 2 by ring, v,
        H.h100]
    have n2 : finRule f hq w (a + 2) = 0 := by
      rw [finRule_apply, show a + 2 - 1 = a + 1 by ring, h0, v]
      rcases ph_zmod2 (w (a + 2 + 1)) with d | d <;> rw [d]
      exacts [hq, H.h001]
    rw [finRule_apply, add_sub_cancel_right, wa1, n1, show a + 1 + 1 = a + 2 by ring, n2,
      H.h110]
  · have odd1 : (a + 1) % 2 = 1 := by omega
    have pair : ∀ i, a + 1 ≤ i → i ≤ a + 2 → w i = phEven i := by
      intro i hi hi'
      rcases (by omega : i = a + 1 ∨ i = a + 2) with rfl | rfl
      · rw [h0, phEven_of_odd odd1]
      · rw [v, phEven_of_even (by omega)]
    have p1 := ph_stand_keep H (hq := hq) odd1 (by omega : (a + 2) % 2 = 0) pair
    have p2 := ph_stand_keep H (hq := hq) odd1 (by omega : (a + 2) % 2 = 0) p1
    rw [p2 (a + 1) le_rfl (by omega), phEven_of_odd odd1]

private theorem ph_sleft_iterate {f : LocalRule} {hq : f 0 0 0 = 0} (H : PHStand f hq)
    {w : FiniteConfiguration} {l a : ℤ} (h : PHSLeft w l a) (n : ℕ) :
    PHSLeft ((finRule f hq)^[n] w) l a := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ph_sleft_step H ih

private theorem ph_sright_iterate {f : LocalRule} {hq : f 0 0 0 = 0} (H : PHStand f hq)
    {w : FiniteConfiguration} {b e : ℤ} (h : PHSRight w b e) (n : ℕ) :
    PHSRight ((finRule f hq)^[2 * n] w) b (e + 2 * n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', show e + 2 * ((n + 1 : ℕ) : ℤ) = e + 2 * n + 2 by
      push_cast; ring]
    exact ph_sright_two H ih

private theorem ph_sgap_iterate {f : LocalRule} {hq : f 0 0 0 = 0} (H : PHStand f hq)
    {w : FiniteConfiguration} {l a : ℤ} (h : PHSLeft w l a) (h0 : w (a + 1) = 0) (n : ℕ) :
    ((finRule f hq)^[2 * n] w) (a + 1) = 0 := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact ph_stand_gap H (ph_sleft_iterate H h _) ih

/-- The even cells of `[l, e]`. -/
private noncomputable def phSForm (l e : ℤ) : FiniteConfiguration :=
  phForm (fun i _ => phEven i) 0 l e

private theorem phSForm_apply (l e i : ℤ) :
    phSForm l e i = if l ≤ i ∧ i ≤ e then phEven i else 0 := rfl

private theorem ph_sform {w : FiniteConfiguration} {l a b e : ℤ} (hL : PHSLeft w l a)
    (hR : PHSRight w b e) (hab : b ≤ a + 1) : w = phSForm l e := by
  obtain ⟨-, -, -, l4, l5⟩ := hL
  obtain ⟨-, -, -, r4, r5⟩ := hR
  ext i
  rw [phSForm_apply]
  split_ifs with h
  · by_cases hi : i ≤ a
    · exact l5 i h.1 hi
    · exact r5 i (by omega) h.2
  · by_cases hi : i < l
    · exact l4 i hi
    · exact r4 i (by omega)

/-- Every run of a rule with standing stretches comes to be a stretch of alternate cells. -/
private theorem ph_stand_run {f : LocalRule} {hq : f 0 0 0 = 0} (H : PHStand f hq) (g : ℕ)
    (x : FiniteConfiguration) :
    ∃ K l e, (l % 2 = 0 ∧ e % 2 = 0 ∧ l ≤ e) ∧
      ReachesWithHits ((finRule f hq)^[2 * g]) x K (phSForm l e) := by
  set U := (finRule f hq)^[2 * g] with hU
  have ne : ∀ w : FiniteConfiguration, w ≠ 0 → finRule f hq w ≠ 0 := by
    intro w hw e
    have hs : w.support.Nonempty := Finsupp.support_nonempty_iff.2 hw
    set L := w.support.min' hs with hL
    have hL1 : w L = 1 := ph_eq_one (Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs))
    have hL0 : w (L - 1) = 0 := by
      by_contra h
      have := Finset.min'_le _ _ (Finsupp.mem_support_iff.2 h)
      omega
    have := DFunLike.congr_fun e L
    rw [finRule_apply, hL0, hL1] at this
    rcases ph_zmod2 (w (L + 1)) with c | c <;> rw [c] at this
    · rw [H.h010] at this; exact one_ne_zero this
    · rw [H.h011] at this; exact one_ne_zero this
  obtain ⟨y, hy, hy0⟩ := ph_exists_ne_zero U x 0
  -- the leftmost set cell is made even
  have left : ∃ z l, ReachesWithHits U x 2 z ∧ PHSLeft z l l := by
    have hw : U y ≠ 0 := ph_iterate_ne ne _ hy0
    have hs : (U y).support.Nonempty := Finsupp.support_nonempty_iff.2 hw
    set L := (U y).support.min' hs with hL
    have hL1 : U y L = 1 := ph_eq_one (Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs))
    have hL0 : ∀ i, i < L → U y i = 0 := fun i hi => by
      by_contra h
      exact absurd (Finset.min'_le _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    rcases Int.emod_two_eq L with c | c
    · refine ⟨_, L, ph_pad hy 1, c, c, le_rfl, hL0, fun i hi hi' => ?_⟩
      obtain rfl : i = L := by omega
      rw [Function.iterate_one, hL1, phEven_of_even c]
    · have c' : (L - 1) % 2 = 0 := by omega
      refine ⟨_, L - 1, ph_flip hy (L - 1) 1, c', c', le_rfl, fun i hi => ?_, fun i hi hi' => ?_⟩
      · rw [ph_update_apply, ite_eq_right (by omega), hL0 i (by omega)]
      · obtain rfl : i = L - 1 := by omega
        rw [ph_update_apply, ite_eq_left rfl, phEven_of_even c']
  -- a stretch at the right end
  have right : ∃ z l b e, ReachesWithHits U x 3 z ∧ PHSLeft z l l ∧ PHSRight z b e := by
    obtain ⟨z, l, hz, hzL⟩ := left
    have hwL : PHSLeft (U z) l l := ph_sleft_iterate H hzL _
    have hw : U z ≠ 0 := by
      intro h
      have := hwL.2.2.2.2 l le_rfl le_rfl
      rw [h, phEven_of_even hwL.1] at this
      exact zero_ne_one this
    have hs : (U z).support.Nonempty := Finsupp.support_nonempty_iff.2 hw
    set R := (U z).support.max' hs with hR
    have hR0 : ∀ i, R < i → U z i = 0 := fun i hi => by
      by_contra h
      exact absurd (Finset.le_max' _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    have hlR : l ≤ R := by
      refine Finset.le_max' _ l (Finsupp.mem_support_iff.2 ?_)
      rw [hwL.2.2.2.2 l le_rfl le_rfl, phEven_of_even hwL.1]
      exact one_ne_zero
    have make : ∀ e : ℤ, e % 2 = 0 → R + 2 ≤ e → e ≤ R + 3 →
        ∃ z l b e, ReachesWithHits U x 3 z ∧ PHSLeft z l l ∧ PHSRight z b e := by
      intro e he h2 h3
      refine ⟨_, l, e - 1, e, ph_flip hz e 1, ?_, by omega, he, by omega,
        fun i hi => ?_, fun i hi hi' => ?_⟩
      · obtain ⟨a1, a2, a3, a4, a5⟩ := hwL
        refine ⟨a1, a2, a3, fun i hi => ?_, fun i hi hi' => ?_⟩
        · rw [ph_update_apply, ite_eq_right (by omega), a4 i hi]
        · rw [ph_update_apply, ite_eq_right (by omega), a5 i hi hi']
      · rw [ph_update_apply, ite_eq_right (by omega), hR0 i (by omega)]
      · rw [ph_update_apply]
        split_ifs with c
        · rw [c, phEven_of_even he]
        · rw [hR0 i (by omega), phEven_of_odd (by omega)]
    rcases Int.emod_two_eq R with c | c
    · exact make (R + 2) (by omega) le_rfl (by omega)
    · exact make (R + 3) (by omega) (by omega) le_rfl
  have fill : ∀ (n k : ℕ) (w : FiniteConfiguration) (l a b e : ℤ), (b - a).toNat = n →
      ReachesWithHits U x k w → PHSLeft w l a → PHSRight w b e → l ≤ e →
      ∃ K l e, (l % 2 = 0 ∧ e % 2 = 0 ∧ l ≤ e) ∧ ReachesWithHits U x K (phSForm l e) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k w l a b e hn hw hL hR hle
      by_cases hab : b ≤ a + 1
      · have e1 := ph_sform hL hR hab
        exact ⟨k, l, e, ⟨hL.1, hR.2.1, hle⟩, e1 ▸ hw⟩
      have a2 := hL.2.1
      have b2 := hR.1
      have hab' : a + 2 < b := by omega
      -- the first flip clears cell `a + 1`
      have set : ∀ (u : FiniteConfiguration) (b e c : ℤ) (v : ZMod 2), PHSLeft u l a →
          PHSRight u b e → a < c → c < b → PHSLeft (u.update c v) l a ∧
            PHSRight (u.update c v) b e := by
        intro u b e c v uL uR hac hcb
        obtain ⟨u1, u2, u3, u4, u5⟩ := uL
        obtain ⟨v1, v2, v3, v4, v5⟩ := uR
        refine ⟨⟨u1, u2, u3, fun i hi => ?_, fun i hi hi' => ?_⟩,
          v1, v2, v3, fun i hi => ?_, fun i hi hi' => ?_⟩
        · rw [ph_update_apply, ite_eq_right (by omega), u4 i hi]
        · rw [ph_update_apply, ite_eq_right (by omega), u5 i hi hi']
        · rw [ph_update_apply, ite_eq_right (by omega), v4 i hi]
        · rw [ph_update_apply, ite_eq_right (by omega), v5 i hi hi']
      have hL1 : PHSLeft (U w) l a := ph_sleft_iterate H hL _
      have hR1 : PHSRight (U w) b (e + 2 * g) := ph_sright_iterate H hR g
      obtain ⟨zL, zR⟩ := set _ _ _ (a + 1) 0 hL1 hR1 (by omega) (by omega)
      set z := (U w).update (a + 1) 0 with hz
      have rz : ReachesWithHits U x (k + 1) z := ph_flip hw _ _
      have z0 : z (a + 1) = 0 := by rw [hz, ph_update_apply, ite_eq_left rfl]
      -- the second sets cell `a + 2`
      have hL2 : PHSLeft (U z) l a := ph_sleft_iterate H zL _
      have hR2 : PHSRight (U z) b (e + 2 * g + 2 * g) := ph_sright_iterate H zR g
      have g0 : U z (a + 1) = 0 := ph_sgap_iterate H zL z0 g
      obtain ⟨yL, yR⟩ := set _ _ _ (a + 2) 1 hL2 hR2 (by omega) hab'
      set v := (U z).update (a + 2) 1 with hv
      have rv : ReachesWithHits U x (k + 1 + 1) v := ph_flip rz _ _
      have vL : PHSLeft v l (a + 2) := by
        obtain ⟨u1, u2, u3, u4, u5⟩ := yL
        refine ⟨u1, by omega, by omega, u4, fun i hi hi' => ?_⟩
        by_cases c : i ≤ a
        · exact u5 i hi c
        rcases (by omega : i = a + 1 ∨ i = a + 2) with rfl | rfl
        · rw [hv, ph_update_apply, ite_eq_right (by omega), g0, phEven_of_odd (by omega)]
        · rw [hv, ph_update_apply, ite_eq_left rfl, phEven_of_even (by omega)]
      exact ih _ (by omega) (k + 1 + 1) v l (a + 2) b _ rfl rv vL yR (by omega)
  obtain ⟨z, l, b, e, hz, hL, hR⟩ := right
  have hle : l ≤ e := by
    by_contra h
    have := hL.2.2.2.2 l le_rfl le_rfl
    rw [hR.2.2.2.1 l (by omega), phEven_of_even hL.1] at this
    exact zero_ne_one this
  exact fill _ 3 z l l b e rfl hz hL hR hle

/-- A run at blocks of `2 * g` steps is a run at blocks of `g` steps. -/
private theorem ph_reaches_double {V : FiniteConfiguration → FiniteConfiguration} {g : ℕ}
    {x z : FiniteConfiguration} {k : ℕ} (h : ReachesWithHits (V^[2 * g]) x k z) :
    ReachesWithHits (V^[g]) x (2 * k) z := by
  induction k generalizing z with
  | zero => exact h
  | succ k ih =>
    obtain ⟨y, hy, hc⟩ := h
    have h1 := ph_pad (ih hy) 1
    refine ⟨_, h1, ?_⟩
    rwa [Function.iterate_one, ← Function.iterate_add_apply, ← two_mul]

/-- **Rules with standing stretches** ([RuleSpace] §6): if `0 1 0`, `0 1 1` and `1 0 0` give `1`
and `0 0 1`, `1 0 1` and `1 1 0` give `0`, any two finite starts are brought to one state under a
flip after every `g`-th step. -/
theorem exists_reachesWithHits_common_of_standing (f : LocalRule) (hq : f 0 0 0 = 0)
    (h010 : f 0 1 0 = 1) (h011 : f 0 1 1 = 1) (h100 : f 1 0 0 = 1)
    (h001 : f 0 0 1 = 0) (h101 : f 1 0 1 = 0) (h110 : f 1 1 0 = 0)
    (g : ℕ) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z := by
  have H : PHStand f hq := ⟨h010, h011, h100, h001, h101, h110⟩
  have main : PHCommon ((finRule f hq)^[2 * g]) x y := by
    obtain ⟨K, l, e, hG, hx⟩ := ph_stand_run H g x
    obtain ⟨L, l', e', hG', hy⟩ := ph_stand_run H g y
    refine ph_common_of_forms _ (fun _ l e => phSForm l e)
      (fun l e => l % 2 = 0 ∧ e % 2 = 0 ∧ l ≤ e) (d := 2) (Λ := 0) (M := 2 * g)
      two_pos ?_ ?_ ?_ (fun l e l' e' a b => ⟨by omega, by omega⟩) hG hG' hx hy
    · intro _ l e h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      have sL : PHSLeft (phSForm l e) l e :=
        ⟨h1, h2, h3, fun i hi => by rw [phSForm_apply, ite_eq_right (by omega)],
          fun i hi hi' => by rw [phSForm_apply, ite_eq_left ⟨hi, hi'⟩]⟩
      have sR : PHSRight (phSForm l e) (e - 1) e := by
        refine ⟨by omega, h2, by omega, fun i hi => by
          rw [phSForm_apply, ite_eq_right (by omega)], fun i hi hi' => ?_⟩
        rw [phSForm_apply]
        split_ifs with c
        · rfl
        · rw [phEven_of_odd (by omega)]
      rw [sub_zero]
      exact ph_sform (ph_sleft_iterate H sL _) (ph_sright_iterate H sR g) (by omega)
    · intro _ l e h
      refine ⟨⟨h.1, by omega, by omega⟩, e + 2, 1, Finsupp.ext fun i => ?_⟩
      have := h.2.1
      have := h.2.2
      rw [ph_update_apply, phSForm_apply, phSForm_apply]
      by_cases c : i = e + 2
      · rw [ite_eq_left c, ite_eq_left (by omega), phEven_of_even (by omega)]
      rw [ite_eq_right c]
      by_cases c' : i = e + 1
      · rw [phEven_of_odd (show i % 2 = 1 by omega), ite_self, ite_self]
      · exact ite_cond_congr (propext (by omega))
    · intro _ l e h
      have := h.1
      have := h.2.2
      refine ⟨⟨by omega, h.2.1, by omega⟩, l - 2, 1, Finsupp.ext fun i => ?_⟩
      rw [ph_update_apply, phSForm_apply, phSForm_apply]
      by_cases c : i = l - 2
      · rw [ite_eq_left c, ite_eq_left (by omega), phEven_of_even (by omega)]
      rw [ite_eq_right c]
      by_cases c' : i = l - 1
      · rw [phEven_of_odd (show i % 2 = 1 by omega), ite_self, ite_self]
      · exact ite_cond_congr (propext (by omega))
  obtain ⟨k, z, a, b⟩ := main
  exact ⟨2 * k, z, ph_reaches_double a, ph_reaches_double b⟩

/-- The hypotheses of `exists_reachesWithHits_common_of_standing` hold together at rule `156`. -/
theorem exists_reachesWithHits_common_of_standing_nonvacuous :
    ∃ f : LocalRule, f = LocalRule.ofWolfram 156 ∧ f 0 0 0 = 0 ∧ f 0 1 0 = 1 ∧ f 0 1 1 = 1 ∧
      f 1 0 0 = 1 ∧ f 0 0 1 = 0 ∧ f 1 0 1 = 0 ∧ f 1 1 0 = 0 :=
  ⟨_, rfl, by decide +kernel⟩

/-! ## The mirror image -/

/-- **The property passes to the mirror rule**: if any two finite starts are brought to one state
at `f`, under a flip after every `g`-th step, the same holds at the rule read right to left. -/
theorem exists_reachesWithHits_common_mirrorRule (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ)
    (h : ∀ x y : FiniteConfiguration,
      ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z)
    (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.mirrorRule f) hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule (LocalRule.mirrorRule f) hq)^[g]) y k z := by
  obtain ⟨k, z, a, b⟩ := h (FiniteConfiguration.reflect x) (FiniteConfiguration.reflect y)
  have conj : Function.Semiconj FiniteConfiguration.reflect (finRule f hq)
      (finRule (LocalRule.mirrorRule f) hq) := fun w =>
    (LocalRule.finRule_mirrorRule_reflect f hq w).symm
  have tr : ∀ {u v : FiniteConfiguration}, ReachesWithHits ((finRule f hq)^[g]) u k v →
      ReachesWithHits ((finRule (LocalRule.mirrorRule f) hq)^[g])
        (FiniteConfiguration.reflect u) k (FiniteConfiguration.reflect v) := fun hu =>
    reachesWithHits_map FiniteConfiguration.reflect he_reflect_sub he_card_reflect
      (conj.iterate_right g) hu
  have a' := tr a
  have b' := tr b
  rw [FiniteConfiguration.reflect_reflect] at a' b'
  exact ⟨k, _, a', b'⟩

/-! ## One parity, and rules `18` and `146` -/

/-- The state with value `w j` at cell `2 * j + c` and zero at the cells of the other parity. -/
private noncomputable def phSpread (c : ℤ) (w : FiniteConfiguration) : FiniteConfiguration :=
  Finsupp.mapDomain (fun j => 2 * j + c) w

private theorem ph_spread_inj (c : ℤ) : Function.Injective (fun j : ℤ => 2 * j + c) :=
  fun a b h => by
    have : 2 * a + c = 2 * b + c := h
    omega

private theorem ph_spread_at (c : ℤ) (w : FiniteConfiguration) (j i : ℤ) (h : i = 2 * j + c) :
    phSpread c w i = w j := by
  rw [h]
  exact Finsupp.mapDomain_apply_of_injective (ph_spread_inj c) w j

private theorem ph_spread_off (c : ℤ) (w : FiniteConfiguration) (i : ℤ) (h : (i - c) % 2 = 1) :
    phSpread c w i = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => ?_
  change 2 * j + c = i at hj
  omega

private theorem ph_spread_parity (c : ℤ) (w : FiniteConfiguration) {i : ℤ}
    (h : phSpread c w i ≠ 0) : (i - c) % 2 = 0 := by
  rcases Int.emod_two_eq (i - c) with e | e
  · exact e
  · exact absurd (ph_spread_off c w i e) h

private theorem ph_spread_oneParity (c : ℤ) (w : FiniteConfiguration) :
    FiniteConfiguration.OneParity (phSpread c w) := by
  intro i j hi hj
  have := ph_spread_parity c w hi
  have := ph_spread_parity c w hj
  rw [Int.even_iff]
  omega

private theorem ph_spread_sub (c : ℤ) (a b : FiniteConfiguration) :
    phSpread c (a - b) = phSpread c a - phSpread c b := by
  ext i
  rw [sub_apply]
  rcases Int.emod_two_eq (i - c) with e | e
  · have h : i = 2 * ((i - c) / 2) + c := by omega
    rw [ph_spread_at c _ _ i h, ph_spread_at c _ _ i h, ph_spread_at c _ _ i h,
      sub_apply]
  · rw [ph_spread_off c _ i e, ph_spread_off c _ i e, ph_spread_off c _ i e, sub_zero]

private theorem ph_spread_card (c : ℤ) (a : FiniteConfiguration) :
    (phSpread c a).support.card = a.support.card := by
  unfold phSpread
  rw [Finsupp.mapDomain_support_of_injective (ph_spread_inj c)]
  exact Finset.card_image_of_injective _ (ph_spread_inj c)

private theorem ph_spread_step (c : ℤ) (w : FiniteConfiguration) :
    finRule f90 hq90 (phSpread c w) = phSpread (c - 1) (twoNeighbourRule 1 0 w) := by
  have app : ∀ i, finRule f90 hq90 (phSpread c w) i =
      phSpread c w (i - 1) + phSpread c w (i + 1) := fun i => by
    rw [finRule_apply]; rfl
  ext i
  rw [app]
  rcases Int.emod_two_eq (i - c) with e | e
  · rw [ph_spread_off c w (i - 1) (by omega), ph_spread_off c w (i + 1) (by omega),
      ph_spread_off (c - 1) _ i (by omega), add_zero]
  · obtain ⟨j, hj⟩ : ∃ j, i = 2 * j + (c - 1) := ⟨(i - c + 1) / 2, by omega⟩
    rw [ph_spread_at c w (j - 1) (i - 1) (by omega), ph_spread_at c w j (i + 1) (by omega),
      ph_spread_at (c - 1) _ j i hj, twoNeighbourRule_apply, sub_zero]

private theorem ph_spread_iterate (f : LocalRule) (h : f.AgreesOffAdjacent) (c : ℤ)
    (w : FiniteConfiguration) (n : ℕ) :
    (finRule f h.1)^[n] (phSpread c w)
      = phSpread (c - n) ((twoNeighbourRule 1 0)^[n] w) := by
  induction n generalizing c w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      FiniteConfiguration.OneParity.finRule_eq_f90 f h _ (ph_spread_oneParity c w),
      ph_spread_step, ih, show c - 1 - (n : ℤ) = c - ((n + 1 : ℕ) : ℤ) by push_cast; ring]

private theorem ph_spread_runs (f : LocalRule) (h : f.AgreesOffAdjacent) (g : ℕ) (c : ℤ)
    {w v : FiniteConfiguration} {k : ℕ}
    (hr : ReachesWithHits ((twoNeighbourRule 1 0)^[g]) w k v) :
    ReachesWithHits ((finRule f h.1)^[g]) (phSpread c w) k
      (phSpread (c - (k * g : ℕ)) v) := by
  induction k generalizing v with
  | zero =>
    change v = w at hr
    subst hr
    change phSpread _ v = phSpread c v
    simp
  | succ k ih =>
    obtain ⟨y, hy, hc⟩ := hr
    refine ⟨_, ih hy, ?_⟩
    rw [ph_spread_iterate f h, show c - (((k + 1) * g : ℕ) : ℤ) = c - (k * g : ℕ) - g by
      push_cast; ring, ← ph_spread_sub, ph_spread_card]
    exact hc

private theorem ph_eq_spread (c : ℤ) (x : FiniteConfiguration)
    (h : ∀ i, x i ≠ 0 → (i - c) % 2 = 0) : ∃ w, x = phSpread c w := by
  refine ⟨Finsupp.comapDomain (fun j => 2 * j + c) x (ph_spread_inj c).injOn,
    Finsupp.ext fun i => ?_⟩
  rcases Int.emod_two_eq (i - c) with e | e
  · have hi : i = 2 * ((i - c) / 2) + c := by omega
    rw [ph_spread_at c _ _ i hi, Finsupp.comapDomain_apply, ← hi]
  · rw [ph_spread_off c _ i e]
    by_contra hx
    have := h i hx
    omega

/-- **Two states of one common parity** ([RuleSpace] §6): at a rule that agrees with rule `90` off
adjacent cells, two states all of whose set cells have one common parity are brought to one state
under a flip after every `g`-th step, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_of_oneParity (f : LocalRule) (h : f.AgreesOffAdjacent)
    {g : ℕ} (hg : 0 < g) {x y : FiniteConfiguration} (hx : x.OneParity) (hy : y.OneParity)
    (hxy : ∀ i j, x i ≠ 0 → y j ≠ 0 → Even (i - j)) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f h.1)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f h.1)^[g]) y k z := by
  obtain ⟨c, cx, cy⟩ : ∃ c : ℤ, (∀ i, x i ≠ 0 → (i - c) % 2 = 0) ∧
      (∀ i, y i ≠ 0 → (i - c) % 2 = 0) := by
    by_cases hx0 : ∃ i, x i ≠ 0
    · obtain ⟨c, hc⟩ := hx0
      refine ⟨c, fun i hi => Int.even_iff.1 (hx i c hi hc), fun j hj => ?_⟩
      have := Int.even_iff.1 (hxy c j hc hj)
      omega
    push Not at hx0
    by_cases hy0 : ∃ i, y i ≠ 0
    · obtain ⟨c, hc⟩ := hy0
      exact ⟨c, fun i hi => absurd (hx0 i) hi, fun j hj => Int.even_iff.1 (hy j c hj hc)⟩
    push Not at hy0
    exact ⟨0, fun i hi => absurd (hx0 i) hi, fun i hi => absurd (hy0 i) hi⟩
  obtain ⟨wx, ex⟩ := ph_eq_spread c x cx
  obtain ⟨wy, ey⟩ := ph_eq_spread c y cy
  obtain ⟨k, z, a, b⟩ := exists_reachesWithHits_common_twoNeighbourRule 1 0 hg wx wy
  refine ⟨k, phSpread (c - (k * g : ℕ)) z, ?_, ?_⟩
  · rw [ex]; exact ph_spread_runs f h g c a
  · rw [ey]; exact ph_spread_runs f h g c b

/-- The hypotheses of `exists_reachesWithHits_common_of_oneParity` hold together at rule `154`,
with one set cell and two set cells two apart. -/
theorem exists_reachesWithHits_common_of_oneParity_nonvacuous :
    ∃ (f : LocalRule) (_ : f.AgreesOffAdjacent) (g : ℕ) (x y : FiniteConfiguration),
      f = LocalRule.ofWolfram 154 ∧ 0 < g ∧ x = Finsupp.single 0 1 ∧
      y = Finsupp.single 0 1 + Finsupp.single 2 1 ∧ x.OneParity ∧ y.OneParity ∧
      ∀ i j, x i ≠ 0 → y j ≠ 0 → Even (i - j) := by
  have cx : ∀ i : ℤ, (Finsupp.single 0 1 : FiniteConfiguration) i ≠ 0 → i = 0 := by
    intro i hi
    rw [Finsupp.single_apply] at hi
    split_ifs at hi with c
    · exact c
    · exact absurd rfl hi
  have cy : ∀ i : ℤ, (Finsupp.single 0 1 + Finsupp.single 2 1 : FiniteConfiguration) i ≠ 0 →
      i = 0 ∨ i = 2 := by
    intro i hi
    rw [add_apply, Finsupp.single_apply, Finsupp.single_apply] at hi
    split_ifs at hi with a b b
    · exact Or.inl a
    · exact Or.inl a
    · exact Or.inr b
    · exact absurd (add_zero 0) hi
  refine ⟨LocalRule.ofWolfram 154, by unfold LocalRule.AgreesOffAdjacent; decide +kernel, 1, _, _,
    rfl, one_pos, rfl, rfl, fun i j hi hj => ?_, fun i j hi hj => ?_, fun i j hi hj => ?_⟩
  · rw [cx i hi, cx j hj, sub_self]
    exact Even.zero
  · rw [Int.even_iff]
    rcases cy i hi with rfl | rfl <;> rcases cy j hj with rfl | rfl <;> omega
  · rw [Int.even_iff]
    rcases cy j hj with rfl | rfl <;> rw [cx i hi] <;> omega

/-- The leftmost set cell `l` has `l + t` even. -/
private def PHLft (w : FiniteConfiguration) (t : ℕ) : Prop :=
  ∃ l : ℤ, w l ≠ 0 ∧ (∀ i, w i ≠ 0 → l ≤ i) ∧ (l + t) % 2 = 0

/-- The rightmost set cell `r` has `r + t` even. -/
private def PHRgt (w : FiniteConfiguration) (t : ℕ) : Prop :=
  ∃ r : ℤ, w r ≠ 0 ∧ (∀ i, w i ≠ 0 → i ≤ r) ∧ (r + t) % 2 = 0

private theorem ph_lft_step {f : LocalRule} {hq : f 0 0 0 = 0} (h001 : f 0 0 1 = 1)
    {w : FiniteConfiguration} {t : ℕ} (h : PHLft w t) : PHLft (finRule f hq w) (t + 1) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  have zero : ∀ i, i < l → w i = 0 := fun i hi => by
    by_contra c
    exact absurd (h2 i c) (not_le.2 hi)
  refine ⟨l - 1, ?_, fun i hi => ?_, by push_cast; omega⟩
  · rw [finRule_apply, sub_add_cancel, zero _ (by omega), zero _ (by omega), ph_eq_one h1, h001]
    exact one_ne_zero
  · by_contra c
    rw [finRule_apply, zero (i - 1) (by omega), zero i (by omega), zero (i + 1) (by omega),
      hq] at hi
    exact hi rfl

private theorem ph_rgt_step {f : LocalRule} {hq : f 0 0 0 = 0} (h100 : f 1 0 0 = 1)
    {w : FiniteConfiguration} {t : ℕ} (h : PHRgt w t) : PHRgt (finRule f hq w) (t + 1) := by
  obtain ⟨r, h1, h2, h3⟩ := h
  have zero : ∀ i, r < i → w i = 0 := fun i hi => by
    by_contra c
    exact absurd (h2 i c) (not_le.2 hi)
  refine ⟨r + 1, ?_, fun i hi => ?_, by push_cast; omega⟩
  · rw [finRule_apply, add_sub_cancel_right, zero (r + 1) (by omega),
      zero (r + 1 + 1) (by omega), ph_eq_one h1, h100]
    exact one_ne_zero
  · by_contra c
    rw [finRule_apply, zero (i - 1) (by omega), zero i (by omega), zero (i + 1) (by omega),
      hq] at hi
    exact hi rfl

/-- At rules `18` and `146`, and at every rule with the same two arrival facts, any two starts are
brought to one state. -/
private theorem ph_common_of_arrival (f : LocalRule) (h : f.AgreesOffAdjacent)
    (harr : ∀ z : FiniteConfiguration, Odd (FiniteConfiguration.diam z) →
      ∃ t, Reproduces (finRule f h.1) ((finRule f h.1)^[t] z))
    (hrep : ∀ p, Reproduces (finRule f h.1) p → p ≠ 0 ∧ FiniteConfiguration.OneParity p)
    {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) : PHCommon ((finRule f h.1)^[g]) x y := by
  have h001 : f 0 0 1 = 1 := h.2.1
  have h100 : f 1 0 0 = 1 := h.2.2.1
  set U := (finRule f h.1)^[g] with hU
  have lft : ∀ (n : ℕ) (w : FiniteConfiguration) (t : ℕ), PHLft w t →
      PHLft ((finRule f h.1)^[n] w) (t + n) := by
    intro n w t hw
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ph_lft_step h001 ih
  have rgt : ∀ (n : ℕ) (w : FiniteConfiguration) (t : ℕ), PHRgt w t →
      PHRgt ((finRule f h.1)^[n] w) (t + n) := by
    intro n w t hw
    induction n with
    | zero => exact hw
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ph_rgt_step h100 ih
  have ne := ph_ne_of_grow f h.1 (Or.inl h001)
  have one : ∀ (n : ℕ) (w : FiniteConfiguration), w.OneParity →
      ((finRule f h.1)^[n] w).OneParity := by
    intro n w hw
    rw [FiniteConfiguration.OneParity.iterate_eq_f90 f h w hw]
    exact oneParity_iterate_finRule_f90 w hw n
  have run : ∀ x : FiniteConfiguration, ∃ K w, ReachesWithHits U x K w ∧ w.OneParity ∧
      PHLft w (K * g) := by
    intro x
    obtain ⟨y, hy, hy0⟩ := ph_exists_ne_zero U x (-(g : ℤ))
    have left : ∃ z, ReachesWithHits U x 2 z ∧ PHLft z (2 * g) := by
      have hw : U y ≠ 0 := ph_iterate_ne ne _ hy0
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
    have both : ∃ z, ReachesWithHits U x 3 z ∧ PHLft z (3 * g) ∧ PHRgt z (3 * g) := by
      obtain ⟨z, hz, hzL⟩ := left
      have hwL : PHLft (U z) (3 * g) := by
        rw [show 3 * g = 2 * g + g by omega]
        exact lft g z _ hzL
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
      · exact ⟨_, ph_pad hz 1, hwL, R, hR1, hR2, c⟩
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
    obtain ⟨z, hz, hzL, hzR⟩ := both
    have odd : Odd (FiniteConfiguration.diam z) := by
      obtain ⟨l, l1, l2, l3⟩ := hzL
      obtain ⟨r, r1, r2, r3⟩ := hzR
      have hs : z.support.Nonempty := ⟨l, Finsupp.mem_support_iff.2 l1⟩
      have emin : z.support.min' hs = l :=
        le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 l1))
          (Finset.le_min' _ _ _ fun i hi => l2 i (Finsupp.mem_support_iff.1 hi))
      have emax : z.support.max' hs = r :=
        le_antisymm (Finset.max'_le _ _ _ fun i hi => r2 i (Finsupp.mem_support_iff.1 hi))
          (Finset.le_max' _ _ (Finsupp.mem_support_iff.2 r1))
      have hlr := r2 l l1
      rw [FiniteConfiguration.diam, dite_eq_left hs, emin, emax, Nat.odd_iff]
      omega
    obtain ⟨n, hn⟩ := harr z odd
    have hp := (hrep _ hn).2
    refine ⟨3 + n, U^[n] z, ph_pad hz n, ?_, ?_⟩
    · have e : U^[n] z = (finRule f h.1)^[n * g - n] ((finRule f h.1)^[n] z) := by
        rw [hU, ← Function.iterate_mul, ← Function.iterate_add_apply, Nat.sub_add_cancel
          (Nat.le_mul_of_pos_right n hg), Nat.mul_comm]
      rw [e]
      exact one _ _ hp
    · have := lft (g * n) z _ hzL
      rw [Function.iterate_mul] at this
      rwa [show (3 + n) * g = 3 * g + g * n by ring]
  have keep : ∀ (m k : ℕ) (w : FiniteConfiguration), w.OneParity → PHLft w (k * g) →
      (U^[m] w).OneParity ∧ PHLft (U^[m] w) ((k + m) * g) := by
    intro m k w h1 h2
    have e : U^[m] w = (finRule f h.1)^[g * m] w := by rw [hU, ← Function.iterate_mul]
    rw [e, show (k + m) * g = k * g + g * m by ring]
    exact ⟨one _ _ h1, lft _ _ _ h2⟩
  obtain ⟨K, a, ha, a1, a2⟩ := run x
  obtain ⟨L, b, hb, b1, b2⟩ := run y
  obtain ⟨a1', a2'⟩ := keep L K a a1 a2
  obtain ⟨b1', b2'⟩ := keep K L b b1 b2
  rw [Nat.add_comm L K] at b2'
  have hb' := ph_pad hb K
  rw [Nat.add_comm L K] at hb'
  have cross : ∀ i j, (U^[L] a) i ≠ 0 → (U^[K] b) j ≠ 0 → Even (i - j) := by
    intro i j hi hj
    obtain ⟨l, l1, -, l3⟩ := a2'
    obtain ⟨m, m1, -, m3⟩ := b2'
    have p := Int.even_iff.1 (a1' i l hi l1)
    have q := Int.even_iff.1 (b1' j m hj m1)
    rw [Int.even_iff]
    omega
  obtain ⟨k, z, c, d⟩ := exists_reachesWithHits_common_of_oneParity f h hg a1' b1' cross
  exact ⟨K + L + k, z, reachesWithHits_add_iff.2 ⟨_, ph_pad ha L, c⟩,
    reachesWithHits_add_iff.2 ⟨_, hb', d⟩⟩

/-- **Rule `18`** ([RuleSpace] §6): any two finite starts are brought to one state under a flip
after every `g`-th step, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_f18 {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f18 hq18)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f18 hq18)^[g]) y k z :=
  ph_common_of_arrival f18 agreesOffAdjacent_f18
    (fun z h => (exists_reproduces_iterate_f18_iff z).2 h)
    (fun p h => (reproduces_iff_oneParity_f18 p).1 h) hg x y

/-- **Rule `146`** ([RuleSpace] §6): any two finite starts are brought to one state under a flip
after every `g`-th step, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_f146 {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f146 hq146)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f146 hq146)^[g]) y k z :=
  ph_common_of_arrival f146 agreesOffAdjacent_f146
    (fun z h => (exists_reproduces_iterate_f146_iff z).2 h)
    (fun p h => (reproduces_iff_oneParity_f146 p).1 h) hg x y

/-! ## By number -/

/-- **By number, the rules at which any two finite starts are brought to one state** under a flip
after every `g`-th step, for every `g ≥ 1`: the quiescent numbers that give `0` at `0 0 1` and
`1 0 0`, those below `170`, `184`, `204`, `226` or `240`, and those of the list. -/
theorem exists_reachesWithHits_common_ofWolfram_of_mem {n : Fin 256}
    (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (h : (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∨
      n ∈ ({18, 28, 38, 46, 50, 52, 60, 70, 90, 102, 116, 146, 156, 174, 178, 198, 202, 206, 216,
        218, 220, 222, 234, 238, 244, 248, 250, 252, 254} : Finset (Fin 256)))
    {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z := by
  have old : ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∨
      n ∈ ({60, 90, 102} : Finset (Fin 256))) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun h => exists_reachesWithHits_common_ofWolfram hq h hg x y
  rcases h with h | h | h
  · exact old (Or.inl h)
  · exact old (Or.inr (Or.inl h))
  have add : n ∈ ({60, 90, 102} : Finset (Fin 256)) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun h => old (Or.inr (Or.inr h))
  have solid : LocalRule.ofWolfram n 0 1 1 = 1 ∧ LocalRule.ofWolfram n 1 1 0 = 1 ∧
      LocalRule.ofWolfram n 1 1 1 = 1 ∧
      (LocalRule.ofWolfram n 0 0 1 = 1 ∨ LocalRule.ofWolfram n 1 0 0 = 1) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun ⟨a, b, c, d⟩ => exists_reachesWithHits_common_of_solid _ hq a b c d g x y
  have checker : LocalRule.ofWolfram n 0 0 1 = 1 ∧ LocalRule.ofWolfram n 1 0 1 = 1 ∧
      LocalRule.ofWolfram n 1 0 0 = 1 ∧ LocalRule.ofWolfram n 0 1 0 = 0 ∧
      LocalRule.ofWolfram n 0 1 1 = 0 ∧ LocalRule.ofWolfram n 1 1 0 = 0 →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun ⟨a, b, c, d, e, f⟩ =>
      exists_reachesWithHits_common_of_checkerboard _ hq a b c d e f g x y
  have columns : LocalRule.ofWolfram n 0 0 1 = 1 ∧ LocalRule.ofWolfram n 0 1 0 = 1 ∧
      LocalRule.ofWolfram n 1 0 1 = 1 ∧ LocalRule.ofWolfram n 1 0 0 = 0 ∧
      LocalRule.ofWolfram n 1 1 0 = 0 ∧
      (LocalRule.ofWolfram n 1 1 1 = 1 → LocalRule.ofWolfram n 0 1 1 = 1) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun ⟨a, b, c, d, e, f⟩ =>
      exists_reachesWithHits_common_of_columns _ hq a b c d e f g x y
  have standing : LocalRule.ofWolfram n 0 1 0 = 1 ∧ LocalRule.ofWolfram n 0 1 1 = 1 ∧
      LocalRule.ofWolfram n 1 0 0 = 1 ∧ LocalRule.ofWolfram n 0 0 1 = 0 ∧
      LocalRule.ofWolfram n 1 0 1 = 0 ∧ LocalRule.ofWolfram n 1 1 0 = 0 →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun ⟨a, b, c, d, e, f⟩ =>
      exists_reachesWithHits_common_of_standing _ hq a b c d e f g x y
  have same : ∀ (f : LocalRule) (hf : f 0 0 0 = 0), f = LocalRule.ofWolfram n →
      (∃ k z, ReachesWithHits ((LocalRule.finRule f hf)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule f hf)^[g]) y k z) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z := by
    intro f hf e H
    subst e
    exact H
  have mirror : ∀ m : Fin 256, LocalRule.mirrorRule (LocalRule.ofWolfram m)
        = LocalRule.ofWolfram n →
      ∀ hm : LocalRule.ofWolfram m 0 0 0 = 0,
      (∀ x y, ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram m) hm)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram m) hm)^[g]) y k z) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun m e hm H => same (LocalRule.mirrorRule (LocalRule.ofWolfram m)) hm e
      (exists_reachesWithHits_common_mirrorRule _ hm g H x y)
  have mcolumns : ∀ m : Fin 256, LocalRule.mirrorRule (LocalRule.ofWolfram m)
        = LocalRule.ofWolfram n →
      LocalRule.ofWolfram m 0 0 0 = 0 ∧ LocalRule.ofWolfram m 0 0 1 = 1 ∧
        LocalRule.ofWolfram m 0 1 0 = 1 ∧ LocalRule.ofWolfram m 1 0 1 = 1 ∧
        LocalRule.ofWolfram m 1 0 0 = 0 ∧ LocalRule.ofWolfram m 1 1 0 = 0 ∧
        (LocalRule.ofWolfram m 1 1 1 = 1 → LocalRule.ofWolfram m 0 1 1 = 1) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun m e ⟨z, a, b, c, d, f, i⟩ => mirror m e z
      (exists_reachesWithHits_common_of_columns _ z a b c d f i g)
  have mstanding : ∀ m : Fin 256, LocalRule.mirrorRule (LocalRule.ofWolfram m)
        = LocalRule.ofWolfram n →
      LocalRule.ofWolfram m 0 0 0 = 0 ∧ LocalRule.ofWolfram m 0 1 0 = 1 ∧
        LocalRule.ofWolfram m 0 1 1 = 1 ∧ LocalRule.ofWolfram m 1 0 0 = 1 ∧
        LocalRule.ofWolfram m 0 0 1 = 0 ∧ LocalRule.ofWolfram m 1 0 1 = 0 ∧
        LocalRule.ofWolfram m 1 1 0 = 0 →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun m e ⟨z, a, b, c, d, f, i⟩ => mirror m e z
      (exists_reachesWithHits_common_of_standing _ z a b c d f i g)
  have r18 : f18 = LocalRule.ofWolfram n →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun e => same _ hq18 e (exists_reachesWithHits_common_f18 hg x y)
  have r146 : f146 = LocalRule.ofWolfram n →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun e => same _ hq146 e (exists_reachesWithHits_common_f146 hg x y)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r18 (by unfold f18; decide +kernel)
  · exact standing (by decide +kernel)
  · exact columns (by decide +kernel)
  · exact columns (by decide +kernel)
  · exact checker (by decide +kernel)
  · exact mcolumns 38 (by decide +kernel) (by decide +kernel)
  · exact add (by decide)
  · exact mstanding 28 (by decide +kernel) (by decide +kernel)
  · exact add (by decide)
  · exact add (by decide)
  · exact mcolumns 46 (by decide +kernel) (by decide +kernel)
  · exact r146 (by unfold f146; decide +kernel)
  · exact standing (by decide +kernel)
  · exact columns (by decide +kernel)
  · exact checker (by decide +kernel)
  · exact mstanding 156 (by decide +kernel) (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact mcolumns 174 (by decide +kernel) (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)
  · exact solid (by decide +kernel)

/-- The hypotheses of `exists_reachesWithHits_common_ofWolfram_of_mem` hold together at rule
`218`, which meets neither of the first two alternatives. -/
theorem exists_reachesWithHits_common_ofWolfram_of_mem_nonvacuous :
    ∃ (n : Fin 256) (g : ℕ), n = 218 ∧ LocalRule.ofWolfram n 0 0 0 = 0 ∧
      ¬(LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∧
      (¬∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∧
      n ∈ ({18, 28, 38, 46, 50, 52, 60, 70, 90, 102, 116, 146, 156, 174, 178, 198, 202, 206, 216,
        218, 220, 222, 234, 238, 244, 248, 250, 252, 254} : Finset (Fin 256)) ∧ 0 < g :=
  ⟨218, 1, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide, one_pos⟩

/-- **Exactly `85` of the elementary rules** are of the kinds of
`exists_reachesWithHits_common_ofWolfram_of_mem`. -/
theorem card_common_rules_of_mem :
    (Finset.univ.filter fun n : Fin 256 =>
      LocalRule.ofWolfram n 0 0 0 = 0 ∧
        ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
          (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
            ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤
              (LocalRule.ofWolfram m a b c).val) ∨
          n ∈ ({18, 28, 38, 46, 50, 52, 60, 70, 90, 102, 116, 146, 156, 174, 178, 198, 202, 206,
            216, 218, 220, 222, 234, 238, 244, 248, 250, 252, 254} : Finset (Fin 256)))).card
      = 85 := by
  decide +kernel

end ECA

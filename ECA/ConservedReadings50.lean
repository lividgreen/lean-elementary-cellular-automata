module

public import ECA.BlockCode
public import ECA.LightConeWidth
public import Nonautonomous.MergeQuotient

/-!
# Tables `50` and `178`: an injective law fixes every reading of a conserved code
([RuleSpace] §2 Proposition 2.6 for the reduction and the merge invariance)

Tables `50` and `178` carry a sliding block code that is not zero: the sum of the codes of the
patterns `100110` and `011001` is conserved (`blockCode_finRule_f50`, `blockCode_finRule_f178`),
and the growing part under the support diameter is the nonzero states
(`growingPart_f50_eq_ne_zero`, `growingPart_f178_eq_ne_zero`). Rule `50` sets a cell exactly when
it is clear and a neighbour is set; rule `178` differs only at `111`, which it sends to `1`. At a
state with no three adjacent set cells the two rules act alike, and no such state acquires three.
At table `178` three adjacent set cells after a step come from five before it, so after as many
steps as the support is wide none is left.

So the zero-code argument of the tables whose ends determine does not apply, and what an injective
law fixes is every reading of such a code, not the code. From a state with no three adjacent set
cells on, a set cell is clear after one step and set after two, so every cell alternates, and the
two ends of a nonzero state move out one cell a step. Two states whose set cells all sit at
positions of one parity and which have the same ends merge, after every cell between them has been
set, and they read at one cell the zero window and any window whose set cells all sit at positions
of one parity, so the code's local rule vanishes on every such window
(`[RuleSpace] §2 Proposition 2.6`, the merge invariance). From a state with no three adjacent set
cells on, the cells between the ends are set again two steps after they are set, so they settle,
and two steps change nothing but the two cells just outside the ends, which every window holding
one sees as one phase of the checkerboard between an end and the settled cells; the readings after
`k + 2` and after `k` steps agree for some `k`, and the code is unchanged by two steps at the state
itself (the reduction, `Nonautonomous.Semiconj.eq_of_iterate_eq` at exponent `2`).

The statements are at tables `50` and `178` here; tables `206`, `220` and `222` are in the modules
`ECA.ConservedReadings`, `ECA.ConservedReadings220` and `ECA.ConservedReadings222`.

## Main results

* `blockCode_finRule_two_eq_of_injective_law_f50` and
  `blockCode_finRule_two_eq_of_injective_law_f178` — at table `50` (`178`), a sliding block code of
  any window with an injective law, a semiconjugacy on the light cone of any window restricted to
  the growing part, is unchanged by two steps at every state of the fiber.
* `law_apply_law_apply_blockCode_eq_of_injective_law_f50` and
  `law_apply_law_apply_blockCode_eq_of_injective_law_f178` — the law applied twice is the identity
  on the image of the code at every state of the fiber.
* `blockCode_finRule_two_eq_of_injective_law_f50_nonvacuous` and
  `blockCode_finRule_two_eq_of_injective_law_f178_nonvacuous` — the hypotheses hold together, with
  the conserved code of the table and the identity as the law.
-/

@[expose] public section

namespace ECA

/-- The table `f` agrees with rule `50` off the pattern `111`. -/
private def Agree50 (f : LocalRule) : Prop :=
  f 0 0 0 = 0 ∧ f 0 0 1 = 1 ∧ f 0 1 0 = 0 ∧ f 0 1 1 = 0 ∧ f 1 0 0 = 1 ∧ f 1 0 1 = 1 ∧
    f 1 1 0 = 0

private theorem agree50_f50 : Agree50 f50 := by unfold Agree50; decide

private theorem agree50_f178 : Agree50 f178 := by unfold Agree50; decide

private theorem zmod2_cases50 (v : ZMod 2) : v = 0 ∨ v = 1 := by revert v; decide

private theorem rule_eq_one {f : LocalRule} (hf : Agree50 f) (l c r : ZMod 2) :
    f l c r = 1 ↔ (c = 0 ∧ (l = 1 ∨ r = 1)) ∨ (l = 1 ∧ c = 1 ∧ r = 1 ∧ f 1 1 1 = 1) := by
  obtain ⟨h000, h001, h010, h011, h100, h101, h110⟩ := hf
  rcases zmod2_cases50 l with rfl | rfl <;> rcases zmod2_cases50 c with rfl | rfl <;>
    rcases zmod2_cases50 r with rfl | rfl <;> simp [h000, h001, h010, h011, h100, h101, h110]

private theorem finRule_eq_one {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    (u : FiniteConfiguration) (i : ℤ) :
    LocalRule.finRule f hq u i = 1 ↔
      (u i = 0 ∧ (u (i - 1) = 1 ∨ u (i + 1) = 1)) ∨
        (u (i - 1) = 1 ∧ u i = 1 ∧ u (i + 1) = 1 ∧ f 1 1 1 = 1) := by
  rw [LocalRule.finRule_apply, rule_eq_one hf]

/-- A state with no three adjacent set cells. -/
private def NoThree (u : FiniteConfiguration) : Prop :=
  ∀ i, ¬(u (i - 1) = 1 ∧ u i = 1 ∧ u (i + 1) = 1)

private theorem finRule_eq_one_of_noThree {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    {u : FiniteConfiguration} (hu : NoThree u) (i : ℤ) :
    LocalRule.finRule f hq u i = 1 ↔ (u i = 0 ∧ (u (i - 1) = 1 ∨ u (i + 1) = 1)) := by
  rw [finRule_eq_one hf hq]
  have := hu i
  tauto

private theorem noThree_finRule {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    {u : FiniteConfiguration} (hu : NoThree u) : NoThree (LocalRule.finRule f hq u) := by
  intro i ⟨h1, h2, h3⟩
  rw [finRule_eq_one_of_noThree hf hq hu] at h1 h2 h3
  simp only [sub_add_cancel, add_sub_cancel_right] at h1 h2 h3
  rcases h2.2 with h | h
  · rw [h1.1] at h
    exact absurd h (by decide)
  · rw [h3.1] at h
    exact absurd h (by decide)

private theorem zmod2_eq_zero_iff (a : ZMod 2) : a = 0 ↔ ¬a = 1 := by revert a; decide

private theorem zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by revert a; decide

private theorem f_symm {f : LocalRule} (hf : Agree50 f) (a b c : ZMod 2) : f a b c = f c b a := by
  obtain ⟨h000, h001, h010, h011, h100, h101, h110⟩ := hf
  rcases zmod2_cases50 a with rfl | rfl <;> rcases zmod2_cases50 b with rfl | rfl <;>
    rcases zmod2_cases50 c with rfl | rfl <;> simp [h000, h001, h010, h011, h100, h101, h110]

/-! ## Three adjacent set cells disappear -/

/-- The cell `i` is the middle of three adjacent set cells. -/
private def Cen (v : FiniteConfiguration) (i : ℤ) : Prop :=
  v (i - 1) = 1 ∧ v i = 1 ∧ v (i + 1) = 1

private theorem cen_step {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    {v : FiniteConfiguration} {i : ℤ} (h : Cen (LocalRule.finRule f hq v) i) :
    Cen v (i - 1) ∧ Cen v i ∧ Cen v (i + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [finRule_eq_one hf hq] at h1 h2 h3
  simp only [Cen, sub_add_cancel, add_sub_cancel_right, zmod2_eq_zero_iff] at *
  tauto

private theorem cen_iterate {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    (u : FiniteConfiguration) (t : ℕ) :
    ∀ i, Cen ((LocalRule.finRule f hq)^[t] u) i → Cen u (i - t) ∧ Cen u (i + t) := by
  induction t with
  | zero =>
    intro i h
    simp only [Nat.cast_zero, sub_zero, add_zero, Function.iterate_zero, id_eq] at h ⊢
    exact ⟨h, h⟩
  | succ t ih =>
    intro i h
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨h1, -, h3⟩ := cen_step hf hq h
    have a := (ih _ h1).1
    have b := (ih _ h3).2
    have e1 : i - ((t + 1 : ℕ) : ℤ) = i - 1 - t := by push_cast; ring
    have e2 : i + ((t + 1 : ℕ) : ℤ) = i + 1 + t := by push_cast; ring
    rw [e1, e2]
    exact ⟨a, b⟩

private theorem exists_bound50 (u : FiniteConfiguration) :
    ∃ R : ℕ, ∀ i, u i = 1 → -(R : ℤ) ≤ i ∧ i ≤ R := by
  refine ⟨u.support.sup Int.natAbs, fun i hi => ?_⟩
  have := Finset.le_sup (f := Int.natAbs)
    (Finsupp.mem_support_iff.mpr (show u i ≠ 0 by rw [hi]; decide))
  omega

/-- **No three adjacent set cells after enough steps.** -/
private theorem exists_noThree {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    (u : FiniteConfiguration) : ∃ k, NoThree ((LocalRule.finRule f hq)^[k] u) := by
  obtain ⟨R, hR⟩ := exists_bound50 u
  refine ⟨R, fun i hc => ?_⟩
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := cen_iterate hf hq u R i hc
  have := hR _ a1
  have := hR _ b3
  omega

/-! ## The two ends of a state move out a cell a step -/

/-- The cell `d` places beyond an end of a state at stage `m`: set exactly when the end's own
alternation has reached it, `d ≤ m`, and `m - d` is even. -/
private def frontCell (d m : ℕ) : ZMod 2 := if d ≤ m ∧ 2 ∣ (m - d) then 1 else 0

private theorem q_eq_one_iff (d m : ℕ) : frontCell d m = 1 ↔ d ≤ m ∧ 2 ∣ (m - d) := by
  unfold frontCell
  split_ifs with h <;> simp [h]

private theorem q_eq_zero_iff (d m : ℕ) : frontCell d m = 0 ↔ ¬(d ≤ m ∧ 2 ∣ (m - d)) := by
  unfold frontCell
  split_ifs with h <;> simp [h]

private theorem q_step50 {f : LocalRule} (hf : Agree50 f) (d m : ℕ) :
    f (frontCell (d + 2) m) (frontCell (d + 1) m) (frontCell d m) = frontCell (d + 1) (m + 1) := by
  obtain ⟨h000, h001, h010, h011, h100, h101, h110⟩ := hf
  unfold frontCell
  split_ifs <;> omega

private theorem q_step_end {f : LocalRule} (hf : Agree50 f) (m : ℕ) (x : ZMod 2) :
    f (frontCell 1 m) (frontCell 0 m) x = frontCell 0 (m + 1) := by
  obtain ⟨h000, h001, h010, h011, h100, h101, h110⟩ := hf
  unfold frontCell
  rcases zmod2_cases50 x with rfl | rfl <;> split_ifs <;> omega

/-- **The shape of an end**: if the cell `c` is set and the cells beyond it, in the direction
`σ = ±1`, are clear, then at stage `m` the cell `d` places beyond `c` is `frontCell d m`. -/
private theorem outer_shape {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    (u : FiniteConfiguration) (c σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hc : u c = 1)
    (hout : ∀ d : ℕ, 0 < d → u (c + σ * d) = 0) :
    ∀ m d : ℕ, (LocalRule.finRule f hq)^[m] u (c + σ * d) = frontCell d m := by
  intro m
  induction m with
  | zero =>
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa [frontCell] using hc
    · simp only [Function.iterate_zero, id_eq]
      rw [hout d hd]
      have : frontCell d 0 = 0 := by rw [q_eq_zero_iff]; omega
      rw [this]
  | succ m ih =>
    intro d
    rw [Function.iterate_succ_apply', LocalRule.finRule_apply]
    rcases d with _ | d
    · rcases hσ with rfl | rfl
      · have h1 := ih 1
        have h0 := ih 0
        simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at h1 h0 ⊢
        rw [h1, h0, f_symm hf, q_step_end hf]
      · have h1 := ih 1
        have h0 := ih 0
        simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one] at h1 h0 ⊢
        have e : c + -1 = c - 1 := by ring
        rw [e] at h1
        rw [h1, h0, q_step_end hf]
    · rcases hσ with rfl | rfl
      · have h1 := ih d
        have h3 := ih (d + 2)
        have h2 := ih (d + 1)
        have e1 : c + 1 * ((d + 1 : ℕ) : ℤ) - 1 = c + 1 * (d : ℤ) := by push_cast; ring
        have e3 : c + 1 * ((d + 1 : ℕ) : ℤ) + 1 = c + 1 * ((d + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [e1, e3, h1, h2, h3, f_symm hf, q_step50 hf]
      · have h1 := ih d
        have h3 := ih (d + 2)
        have h2 := ih (d + 1)
        have e1 : c + -1 * ((d + 1 : ℕ) : ℤ) - 1 = c + -1 * ((d + 2 : ℕ) : ℤ) := by
          push_cast; ring
        have e3 : c + -1 * ((d + 1 : ℕ) : ℤ) + 1 = c + -1 * (d : ℤ) := by push_cast; ring
        rw [e1, e3, h1, h2, h3, q_step50 hf]

/-! ## A set cell is set again two steps later -/

private theorem noThree_iterate {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    {u : FiniteConfiguration} (hu : NoThree u) (m : ℕ) :
    NoThree ((LocalRule.finRule f hq)^[m] u) := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact noThree_finRule hf hq ih

/-- **At a state with no three adjacent set cells, a set cell is set again after two steps**:
it has a clear neighbour, which the step sets, and the cell itself is cleared by the step. -/
private theorem mono_two {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    {v : FiniteConfiguration} (hv : NoThree v) {i : ℤ} (h : v i = 1) :
    LocalRule.finRule f hq (LocalRule.finRule f hq v) i = 1 := by
  have hv' := noThree_finRule hf hq hv
  have h0 : LocalRule.finRule f hq v i = 0 := by
    rw [zmod2_eq_zero_iff, finRule_eq_one_of_noThree hf hq hv]
    intro hc
    rw [hc.1] at h
    exact absurd h (by decide)
  have hn := hv i
  rw [finRule_eq_one_of_noThree hf hq hv']
  refine ⟨h0, ?_⟩
  by_cases h1 : v (i - 1) = 1
  · have h2 : v (i + 1) ≠ 1 := fun h2 => hn ⟨h1, h, h2⟩
    right
    rw [finRule_eq_one_of_noThree hf hq hv]
    refine ⟨(zmod2_eq_zero_iff _).mpr h2, Or.inl ?_⟩
    simpa using h
  · left
    rw [finRule_eq_one_of_noThree hf hq hv]
    refine ⟨(zmod2_eq_zero_iff _).mpr h1, Or.inr ?_⟩
    simpa using h

/-- **The cells between the ends stabilize along every second step**: from any stage `K0`, some
second step from it leaves every cell of `[e, r]` as it was. -/
private theorem stabilize {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    {u : FiniteConfiguration} (hu : NoThree u) (e r : ℤ) (K0 : ℕ) :
    ∃ j : ℕ, ∀ i, e ≤ i → i ≤ r →
      (LocalRule.finRule f hq)^[K0 + 2 * j + 2] u i =
        (LocalRule.finRule f hq)^[K0 + 2 * j] u i := by
  classical
  by_contra hcon
  push Not at hcon
  have hmono : ∀ j i, (LocalRule.finRule f hq)^[K0 + 2 * j] u i = 1 →
      (LocalRule.finRule f hq)^[K0 + 2 * j + 2] u i = 1 := by
    intro j i h
    have e2 : K0 + 2 * j + 2 = (K0 + 2 * j) + 1 + 1 := by ring
    rw [e2, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact mono_two hf hq (noThree_iterate hf hq hu _) h
  let S : ℕ → Finset ℤ := fun j =>
    (Finset.Icc e r).filter fun i => (LocalRule.finRule f hq)^[K0 + 2 * j] u i = 1
  have hlt : ∀ j, (S j).card < (S (j + 1)).card := by
    intro j
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨i, hi1, hi2, hne⟩ := hcon j
      have e2 : K0 + 2 * (j + 1) = K0 + 2 * j + 2 := by ring
      refine ⟨i, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_Icc, e2]
        refine ⟨⟨hi1, hi2⟩, ?_⟩
        rcases zmod2_cases50 ((LocalRule.finRule f hq)^[K0 + 2 * j] u i) with h | h
        · rcases zmod2_cases50 ((LocalRule.finRule f hq)^[K0 + 2 * j + 2] u i) with h' | h'
          · exact absurd (h'.trans h.symm) hne
          · exact h'
        · exact hmono j i h
      · simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and]
        intro _ h
        have := hmono j i h
        rcases zmod2_cases50 ((LocalRule.finRule f hq)^[K0 + 2 * j + 2] u i) with h' | h'
        · rw [h'] at this; exact absurd this (by decide)
        · rw [h', h] at hne; exact absurd rfl hne
    · intro i hi
      simp only [S, Finset.mem_filter] at hi ⊢
      have e2 : K0 + 2 * (j + 1) = K0 + 2 * j + 2 := by ring
      rw [e2]
      exact ⟨hi.1, hmono j i hi.2⟩
  have hge : ∀ j, j ≤ (S j).card := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt j))
  have hle : ∀ j, (S j).card ≤ (Finset.Icc e r).card := fun j => Finset.card_le_card
    (Finset.filter_subset _ _)
  have := hge ((Finset.Icc e r).card + 1)
  have := hle ((Finset.Icc e r).card + 1)
  omega

/-! ## A window of one phase -/

/-- A window is **single-phase** when its set cells all sit at positions of one parity. -/
private def SinglePhase {L : ℕ} (w : Fin L → ZMod 2) : Prop :=
  ∀ a b : Fin L, w a = 1 → w b = 1 → (a : ℕ) % 2 = (b : ℕ) % 2

private theorem singlePhase_left {L : ℕ} (v : FiniteConfiguration) (e i : ℤ) (k : ℕ)
    (hv : ∀ y, y ≤ e → v y = frontCell (e - y).toNat k) (hi : i + L ≤ e + 1) :
    SinglePhase (fun a : Fin L => v (i + (a : ℕ))) := by
  intro a b ha hb
  have ha' := a.isLt
  have hb' := b.isLt
  simp only at ha hb
  rw [hv _ (by omega), q_eq_one_iff] at ha hb
  omega

private theorem singlePhase_right {L : ℕ} (v : FiniteConfiguration) (r i : ℤ) (k : ℕ)
    (hv : ∀ y, r ≤ y → v y = frontCell (y - r).toNat k) (hi : r ≤ i) :
    SinglePhase (fun a : Fin L => v (i + (a : ℕ))) := by
  intro a b ha hb
  simp only at ha hb
  rw [hv _ (by omega), q_eq_one_iff] at ha hb
  omega

private theorem q_eq_of_ne {d m : ℕ} (h : d ≠ m + 2) : frontCell d (m + 2) = frontCell d m := by
  unfold frontCell
  split_ifs <;> first | rfl | omega

/-- A nonzero finite configuration has a set leftmost and a set rightmost cell, and clear cells
beyond them. -/
private theorem exists_endpoints50 {s : FiniteConfiguration} (hs : s ≠ 0) :
    ∃ e r : ℤ, s e = 1 ∧ s r = 1 ∧ (∀ i, i < e → s i = 0) ∧ (∀ i, r < i → s i = 0) := by
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  have hset : ∀ x ∈ s.support, s x = 1 := fun x hx =>
    (zmod2_ne_zero_iff _).mp (Finsupp.mem_support_iff.mp hx)
  refine ⟨s.support.min' hne, s.support.max' hne, hset _ (Finset.min'_mem _ hne),
    hset _ (Finset.max'_mem _ hne), fun i hi => ?_, fun i hi => ?_⟩
  · by_contra hcon
    exact absurd (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hcon)) (by omega)
  · by_contra hcon
    exact absurd (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hcon)) (by omega)

/-- **The readings after `k + 2` and after `k` steps agree**, for some `k` the same for every code,
at a nonzero state with no three adjacent set cells, when the code's local rule vanishes on every
single-phase window. -/
private theorem core50 {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0) {L : ℕ}
    {u : FiniteConfiguration} (hu : NoThree u) (hu0 : u ≠ 0) :
    ∃ k, ∀ (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0), (∀ w, SinglePhase w → g w = 0) →
      FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f hq)^[k + 2] u) =
        FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f hq)^[k] u) := by
  obtain ⟨e, r, h1, h1', h2, h3⟩ := exists_endpoints50 hu0
  have hL : ∀ m y, y ≤ e → (LocalRule.finRule f hq)^[m] u y = frontCell (e - y).toNat m := by
    intro m y hy
    have := outer_shape hf hq u e (-1) (Or.inr rfl) h1 (fun d hd => h2 _ (by omega)) m
      (e - y).toNat
    rwa [show e + -1 * ((e - y).toNat : ℤ) = y by omega] at this
  have hR : ∀ m y, r ≤ y → (LocalRule.finRule f hq)^[m] u y = frontCell (y - r).toNat m := by
    intro m y hy
    have := outer_shape hf hq u r 1 (Or.inl rfl) h1' (fun d hd => h3 _ (by omega)) m
      (y - r).toNat
    rwa [show r + 1 * ((y - r).toNat : ℤ) = y by omega] at this
  obtain ⟨j, hj⟩ := stabilize hf hq hu e r L
  refine ⟨L + 2 * j, fun g hg hwin => ?_⟩
  ext i
  rw [FiniteConfiguration.blockCode_apply, FiniteConfiguration.blockCode_apply]
  by_cases hsame : ∀ a : Fin L, (LocalRule.finRule f hq)^[L + 2 * j + 2] u (i + (a : ℕ)) =
      (LocalRule.finRule f hq)^[L + 2 * j] u (i + (a : ℕ))
  · congr 1
    funext a
    exact hsame a
  · push Not at hsame
    obtain ⟨a, ha⟩ := hsame
    have ha' := a.isLt
    by_cases hlt : i + (a : ℕ) < e
    · rw [hL _ _ hlt.le, hL _ _ hlt.le] at ha
      have hd : (e - (i + (a : ℕ))).toNat = L + 2 * j + 2 := by
        by_contra h
        exact ha (q_eq_of_ne h)
      rw [hwin _ (singlePhase_left _ e i (L + 2 * j + 2) (hL _) (by omega)),
        hwin _ (singlePhase_left _ e i (L + 2 * j) (hL _) (by omega))]
    · by_cases hgt : r < i + (a : ℕ)
      · rw [hR _ _ hgt.le, hR _ _ hgt.le] at ha
        have hd : (i + (a : ℕ) - r).toNat = L + 2 * j + 2 := by
          by_contra h
          exact ha (q_eq_of_ne h)
        rw [hwin _ (singlePhase_right _ r i (L + 2 * j + 2) (hR _) (by omega)),
          hwin _ (singlePhase_right _ r i (L + 2 * j) (hR _) (by omega))]
      · exact absurd (hj _ (by omega) (by omega)) ha

/-! ## States whose set cells share a parity -/

private theorem noThree_of_supp {π : ℤ} {u : FiniteConfiguration}
    (hu : ∀ i, u i = 1 → i % 2 = π) : NoThree u := by
  intro i ⟨h1, h2, h3⟩
  have := hu _ h1
  have := hu _ h2
  omega

private theorem step_supp {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0) {π : ℤ}
    {u : FiniteConfiguration} (hu : ∀ i, u i = 1 → i % 2 = π) (i : ℤ) :
    LocalRule.finRule f hq u i = 1 ↔ (i % 2 ≠ π ∧ (u (i - 1) = 1 ∨ u (i + 1) = 1)) := by
  rw [finRule_eq_one_of_noThree hf hq (noThree_of_supp hu)]
  constructor
  · rintro ⟨-, h | h⟩
    · have := hu _ h
      exact ⟨by omega, Or.inl h⟩
    · have := hu _ h
      exact ⟨by omega, Or.inr h⟩
  · rintro ⟨hne, h⟩
    refine ⟨?_, h⟩
    rw [zmod2_eq_zero_iff]
    intro h1
    exact hne (hu _ h1)

private theorem step_supp_two {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0) {π : ℤ}
    (hπ : π = 0 ∨ π = 1) {u : FiniteConfiguration} (hu : ∀ i, u i = 1 → i % 2 = π) (i : ℤ) :
    LocalRule.finRule f hq (LocalRule.finRule f hq u) i = 1 ↔
      (i % 2 = π ∧ (u (i - 2) = 1 ∨ u i = 1 ∨ u (i + 2) = 1)) := by
  have hu' : ∀ j, LocalRule.finRule f hq u j = 1 → j % 2 = 1 - π := fun j hj => by
    rw [step_supp hf hq hu] at hj
    omega
  rw [step_supp hf hq hu', step_supp hf hq hu (i - 1), step_supp hf hq hu (i + 1)]
  have e1 : i - 1 - 1 = i - 2 := by ring
  have e2 : i - 1 + 1 = i := by ring
  have e3 : i + 1 - 1 = i := by ring
  have e4 : i + 1 + 1 = i + 2 := by ring
  rw [e1, e2, e3, e4]
  by_cases hp : i % 2 = π
  · have a1 : (i - 1) % 2 ≠ π := by omega
    have a2 : (i + 1) % 2 ≠ π := by omega
    have a3 : i % 2 ≠ 1 - π := by omega
    constructor
    · rintro ⟨-, ⟨-, h | h⟩ | ⟨-, h | h⟩⟩
      · exact ⟨hp, Or.inl h⟩
      · exact ⟨hp, Or.inr (Or.inl h)⟩
      · exact ⟨hp, Or.inr (Or.inl h)⟩
      · exact ⟨hp, Or.inr (Or.inr h)⟩
    · rintro ⟨-, h | h | h⟩
      · exact ⟨a3, Or.inl ⟨a1, Or.inl h⟩⟩
      · exact ⟨a3, Or.inl ⟨a1, Or.inr h⟩⟩
      · exact ⟨a3, Or.inr ⟨a2, Or.inr h⟩⟩
  · constructor
    · rintro ⟨h, -⟩
      exact absurd h (by omega)
    · rintro ⟨h, -⟩
      exact absurd h hp

/-- **A state whose set cells share a parity dilates by two cells every two steps.** -/
private theorem iter_dil {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0) {π : ℤ}
    (hπ : π = 0 ∨ π = 1) {u : FiniteConfiguration} (hu : ∀ i, u i = 1 → i % 2 = π) :
    ∀ K : ℕ, ∀ i : ℤ, (LocalRule.finRule f hq)^[2 * K] u i = 1 ↔
      (i % 2 = π ∧ ∃ j, u j = 1 ∧ i - 2 * K ≤ j ∧ j ≤ i + 2 * K) := by
  intro K
  induction K with
  | zero =>
    intro i
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, sub_zero,
      add_zero]
    constructor
    · intro h
      exact ⟨hu i h, i, h, le_rfl, le_rfl⟩
    · rintro ⟨-, j, hj, h1, h2⟩
      have : j = i := by omega
      rwa [this] at hj
  | succ K ih =>
    intro i
    have e : 2 * (K + 1) = 2 * K + 1 + 1 := by ring
    rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hV : ∀ j, (LocalRule.finRule f hq)^[2 * K] u j = 1 → j % 2 = π := fun j hj =>
      ((ih j).mp hj).1
    rw [step_supp_two hf hq hπ hV]
    constructor
    · rintro ⟨hi, h | h | h⟩
      · obtain ⟨-, j, hj, h1, h2⟩ := (ih _).mp h
        exact ⟨hi, j, hj, by push_cast; omega, by push_cast; omega⟩
      · obtain ⟨-, j, hj, h1, h2⟩ := (ih _).mp h
        exact ⟨hi, j, hj, by push_cast; omega, by push_cast; omega⟩
      · obtain ⟨-, j, hj, h1, h2⟩ := (ih _).mp h
        exact ⟨hi, j, hj, by push_cast; omega, by push_cast; omega⟩
    · rintro ⟨hi, j, hj, h1, h2⟩
      refine ⟨hi, ?_⟩
      have hjp := hu j hj
      push_cast at h1 h2
      by_cases hl : j ≤ i - 2 * K - 1
      · left
        refine (ih _).mpr ⟨by omega, j, hj, by omega, by omega⟩
      · by_cases hr : i + 2 * K + 1 ≤ j
        · right; right
          refine (ih _).mpr ⟨by omega, j, hj, by omega, by omega⟩
        · right; left
          refine (ih _).mpr ⟨hi, j, hj, by omega, by omega⟩

/-! ## Two states of one parity merge -/

private theorem ext_of_one_iff {u v : FiniteConfiguration} (h : ∀ i, u i = 1 ↔ v i = 1) :
    u = v := by
  ext i
  rcases zmod2_cases50 (u i) with h1 | h1 <;> rcases zmod2_cases50 (v i) with h2 | h2
  · rw [h1, h2]
  · exact absurd ((h i).mpr h2) (by rw [h1]; decide)
  · exact absurd ((h i).mp h1) (by rw [h2]; decide)
  · rw [h1, h2]

/-- **Two states of one parity with the same ends merge**: every set cell of the first lies between
the ends and both have the ends set. -/
private theorem merges_of_ends {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0) (N : ℕ)
    (hN2 : (N : ℤ) % 2 = 0) {a b : FiniteConfiguration}
    (ha : ∀ i, a i = 1 → 0 ≤ i ∧ i ≤ N ∧ i % 2 = 0) (ha0 : a 0 = 1) (haN : a N = 1)
    (hb : ∀ i, b i = 1 ↔ i = 0 ∨ i = N) :
    Nonautonomous.Merges (LocalRule.finRule f hq) a b := by
  refine ⟨2 * N, ?_⟩
  have hb' : ∀ i, b i = 1 → i % 2 = 0 := fun i h => by
    rcases (hb i).mp h with rfl | rfl <;> omega
  apply ext_of_one_iff
  intro i
  rw [iter_dil hf hq (Or.inl rfl) (fun i h => (ha i h).2.2),
    iter_dil hf hq (Or.inl rfl) hb']
  constructor
  · rintro ⟨hi, j, hj, h1, h2⟩
    obtain ⟨hj0, hjN, -⟩ := ha j hj
    refine ⟨hi, ?_⟩
    by_cases hc : i ≤ 2 * N
    · exact ⟨0, (hb 0).mpr (Or.inl rfl), by omega, by omega⟩
    · exact ⟨N, (hb N).mpr (Or.inr rfl), by omega, by omega⟩
  · rintro ⟨hi, j, hj, h1, h2⟩
    refine ⟨hi, j, ?_, h1, h2⟩
    rcases (hb j).mp hj with rfl | rfl
    · exact ha0
    · exact haN

/-- A state supported in `[0, N]`, given by its values there. -/
private noncomputable def boxState (N : ℕ) (h : ℤ → ZMod 2) : FiniteConfiguration :=
  Finsupp.onFinset (Finset.Icc (0 : ℤ) N) (fun i => if 0 ≤ i ∧ i ≤ N then h i else 0) (by
    intro i hi
    rw [Finset.mem_Icc]
    by_contra hcon
    apply hi
    simp [hcon])

private theorem boxState_apply (N : ℕ) (h : ℤ → ZMod 2) (i : ℤ) :
    boxState N h i = if 0 ≤ i ∧ i ≤ N then h i else 0 := by
  simp [boxState, Finsupp.onFinset_apply]

/-- The window as a function of the cell, zero off the window. -/
private def wfun {L : ℕ} (w : Fin L → ZMod 2) (j : ℤ) : ZMod 2 :=
  if hj : 0 ≤ j ∧ j < L then w ⟨j.toNat, by omega⟩ else 0

private theorem wfun_coe {L : ℕ} (w : Fin L → ZMod 2) (k : Fin L) : wfun w (k : ℕ) = w k := by
  have hk := k.isLt
  have hj : 0 ≤ ((k : ℕ) : ℤ) ∧ ((k : ℕ) : ℤ) < L := ⟨by omega, by omega⟩
  simp only [wfun, hj, and_self, ↓reduceDIte]
  congr 1

private theorem wfun_eq_one {L : ℕ} {w : Fin L → ZMod 2} {j : ℤ} (h : wfun w j = 1) :
    ∃ m : Fin L, (m : ℤ) = j ∧ w m = 1 := by
  unfold wfun at h
  split_ifs at h with hj
  · exact ⟨⟨j.toNat, by omega⟩, by simp; omega, h⟩
  · exact absurd h (by decide)

/-- **A state of the fiber at some stage and a state of the growing part**, given by the code's
reading of one window, for a code whose readings agree at two merging states of the growing part of
the light cone, which an injective law semiconjugate on it forces. -/
private theorem single_eq_zero {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    (hgrow : Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam =
      {s | s ≠ 0}) (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (hmrg : ∀ T : ℕ, ∀ x ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam,
      ∀ y ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam,
      Nonautonomous.Merges (LocalRule.finRule f hq) x y →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y)
    (w : Fin L → ZMod 2) (hw : SinglePhase w) : g w = 0 := by
  by_cases hex : ∃ m : Fin L, w m = 1
  swap
  · have : w = 0 := funext fun m => (zmod2_cases50 (w m)).resolve_right fun h => hex ⟨m, h⟩
    rw [this]
    exact hg
  obtain ⟨m0, hm0⟩ := hex
  obtain ⟨p, q', hp, hq', h1, h2⟩ : ∃ p q' : ℕ, 1 ≤ p ∧ 1 ≤ q' ∧ (p + 1 + (m0 : ℕ)) % 2 = 0 ∧
      (p + L + q' + 1) % 2 = 0 := by
    refine ⟨if (m0 : ℕ) % 2 = 0 then 1 else 2,
      if (L + (if (m0 : ℕ) % 2 = 0 then 1 else 2) + 1) % 2 = 0 then 2 else 1, ?_⟩
    split_ifs <;> omega
  let N : ℕ := p + L + q' + 1
  let a : FiniteConfiguration :=
    boxState N (fun i => if i = 0 ∨ i = N then 1 else wfun w (i - (p + 1)))
  let b : FiniteConfiguration := boxState N (fun i => if i = 0 ∨ i = N then 1 else 0)
  have haA : ∀ i, a i = 1 → 0 ≤ i ∧ i ≤ N ∧ i % 2 = 0 := by
    intro i hi
    simp only [a, boxState_apply] at hi
    split_ifs at hi with hc hd
    · rcases hd with rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨m, hm, hm1⟩ := wfun_eq_one hi
      have := hw m m0 hm1 hm0
      exact ⟨hc.1, hc.2, by omega⟩
    · exact absurd hi (by decide)
  have ha0 : a 0 = 1 := by
    have : (0 : ℤ) ≤ N := by omega
    simp [a, boxState_apply, this]
  have haN : a N = 1 := by
    have : (0 : ℤ) ≤ N := by omega
    simp [a, boxState_apply, this]
  have hb : ∀ i, b i = 1 ↔ i = 0 ∨ i = N := by
    intro i
    simp only [b, boxState_apply]
    constructor
    · intro hi
      split_ifs at hi with hc hd
      · exact hd
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    · intro hi
      have hb0 : 0 ≤ i ∧ i ≤ (N : ℤ) := by rcases hi with rfl | rfl <;> omega
      simp [hb0, hi]
  have hmerge := merges_of_ends hf hq N (by omega) haA ha0 haN hb
  have hlc : ∀ y : FiniteConfiguration, (∀ i, y i = 1 → 0 ≤ i ∧ i ≤ N) →
      y ∈ lightCone n (N + 1) := by
    intro y hy i hi
    have := hy i ((zmod2_ne_zero_iff _).mp (Finsupp.mem_support_iff.mp hi))
    push_cast
    omega
  have hgpa : a ∈ Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam := by
    rw [hgrow]
    intro h
    have := ha0
    rw [h] at this
    simp at this
  have hgpb : b ∈ Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam := by
    rw [hgrow]
    intro h
    have := (hb 0).mpr (Or.inl rfl)
    rw [h] at this
    simp at this
  have h := hmrg (N + 1) a
    ⟨hlc a fun i hi => ⟨(haA i hi).1, (haA i hi).2.1⟩, hgpa⟩ b
    ⟨hlc b fun i hi => by
      rcases (hb i).mp hi with rfl | rfl <;> omega, hgpb⟩ hmerge
  have h0 := congrArg (fun y : FiniteConfiguration => y ((p : ℤ) + 1)) h
  simp only [FiniteConfiguration.blockCode_apply] at h0
  have ea : (fun k : Fin L => a ((p : ℤ) + 1 + (k : ℕ))) = w := by
    funext k
    have hk := k.isLt
    simp only [a, boxState_apply]
    have h1 : 0 ≤ (p : ℤ) + 1 + (k : ℕ) ∧ (p : ℤ) + 1 + (k : ℕ) ≤ N := by omega
    have h2 : ¬((p : ℤ) + 1 + (k : ℕ) = 0 ∨ (p : ℤ) + 1 + (k : ℕ) = N) := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    rw [show (p : ℤ) + 1 + (k : ℕ) - (p + 1) = (k : ℕ) by ring]
    exact wfun_coe w k
  have eb : (fun k : Fin L => b ((p : ℤ) + 1 + (k : ℕ))) = 0 := by
    funext k
    have hk := k.isLt
    simp only [b, boxState_apply]
    have h1 : 0 ≤ (p : ℤ) + 1 + (k : ℕ) ∧ (p : ℤ) + 1 + (k : ℕ) ≤ N := by omega
    have h2 : ¬((p : ℤ) + 1 + (k : ℕ) = 0 ∨ (p : ℤ) + 1 + (k : ℕ) = N) := by omega
    simp only [h1, h2, and_self, ↓reduceIte]
    rfl
  rw [ea, eb] at h0
  rw [h0, hg]

/-! ## The conservation by two steps -/

/-- **The reading after two steps is the reading**, at either table, for a code whose local rule
vanishes on the single-phase windows, which an injective law forces. -/
private theorem two_eq_generic {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    (hgrow : Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam =
      {s | s ≠ 0}) (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f hq) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f hq)^[2] s) =
      FiniteConfiguration.blockCode L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f hq n)
  have hwin := single_eq_zero hf hq hgrow n g hg
    (Nonautonomous.Semiconj.merges_invariant hF hadv hsq)
  have hfib : ∀ k, (LocalRule.finRule f hq)^[k] s ∈ lightCone n (t + k) ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam := by
    intro k
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hadv (t + k) _ ih
  obtain ⟨t0, ht0⟩ := exists_noThree hf hq s
  have hne : (LocalRule.finRule f hq)^[t0] s ≠ 0 := by
    have := (hfib t0).2
    rw [hgrow] at this
    exact this
  obtain ⟨k, hk'⟩ := core50 (L := L) hf hq ht0 hne
  have hk := hk' g hg hwin
  refine Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs (t0 + k) 2 ?_
  have e1 : (LocalRule.finRule f hq)^[t0 + k] ((LocalRule.finRule f hq)^[2] s) =
      (LocalRule.finRule f hq)^[k + 2] ((LocalRule.finRule f hq)^[t0] s) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show t0 + k + 2 = k + 2 + t0 by ring]
  have e2 : (LocalRule.finRule f hq)^[t0 + k] s =
      (LocalRule.finRule f hq)^[k] ((LocalRule.finRule f hq)^[t0] s) := by
    rw [← Function.iterate_add_apply, show t0 + k = k + t0 by ring]
  change FiniteConfiguration.blockCode L g hg
      ((LocalRule.finRule f hq)^[t0 + k] ((LocalRule.finRule f hq)^[2] s)) =
    FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f hq)^[t0 + k] s)
  rw [e1, e2]
  exact hk

/-! ## The statements at the two tables -/

/-- **Table `50` fixes every reading of a conserved code under an injective law, at two steps**: a
sliding block code of any window, with an injective law, a semiconjugacy from the table's update on
the light cone of any window restricted to the growing part, is unchanged by two steps at every
state of the fiber. The code's local rule is zero on every window whose set cells all sit at
positions of one parity, and a nonzero state reaches a state at which two steps change only the
two cells just outside the ends ([RuleSpace] §2 Proposition 2.6, the merge invariance and the
reduction). -/
theorem blockCode_finRule_two_eq_of_injective_law_f50 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f50 hq50) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f50 hq50)^[2] s) =
      FiniteConfiguration.blockCode L g hg s :=
  two_eq_generic agree50_f50 hq50 growingPart_f50_eq_ne_zero n g hg hF hsq t s hs

/-- **Table `178` fixes every reading of a conserved code under an injective law, at two steps**:
the statement of `blockCode_finRule_two_eq_of_injective_law_f50` at table `178`. -/
theorem blockCode_finRule_two_eq_of_injective_law_f178 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f178 hq178) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f178 hq178)^[2] s) =
      FiniteConfiguration.blockCode L g hg s :=
  two_eq_generic agree50_f178 hq178 growingPart_f178_eq_ne_zero n g hg hF hsq t s hs

/-- **The law applied twice is the identity on the image of the code**: at table `50`, with the
hypotheses of `blockCode_finRule_two_eq_of_injective_law_f50`, the injective law applied twice
fixes the code of every state of the fiber. -/
theorem law_apply_law_apply_blockCode_eq_of_injective_law_f50 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f50 hq50) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam) :
    F (F (FiniteConfiguration.blockCode L g hg s)) = FiniteConfiguration.blockCode L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f50 hq50 n)
  have h1 : FiniteConfiguration.blockCode L g hg (LocalRule.finRule f50 hq50 s) =
      F (FiniteConfiguration.blockCode L g hg s) := hsq t s hs
  have h2 : FiniteConfiguration.blockCode L g hg
      (LocalRule.finRule f50 hq50 (LocalRule.finRule f50 hq50 s)) =
      F (FiniteConfiguration.blockCode L g hg (LocalRule.finRule f50 hq50 s)) :=
    hsq (t + 1) _ (hadv t s hs)
  have h3 : FiniteConfiguration.blockCode L g hg
      (LocalRule.finRule f50 hq50 (LocalRule.finRule f50 hq50 s)) =
      FiniteConfiguration.blockCode L g hg s :=
    blockCode_finRule_two_eq_of_injective_law_f50 n g hg hF hsq t s hs
  rw [h2, h1] at h3
  exact h3

/-- **The law applied twice is the identity on the image of the code**, at table `178`: the
statement of `law_apply_law_apply_blockCode_eq_of_injective_law_f50` at table `178`. -/
theorem law_apply_law_apply_blockCode_eq_of_injective_law_f178 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f178 hq178) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam) :
    F (F (FiniteConfiguration.blockCode L g hg s)) = FiniteConfiguration.blockCode L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f178 hq178 n)
  have h1 : FiniteConfiguration.blockCode L g hg (LocalRule.finRule f178 hq178 s) =
      F (FiniteConfiguration.blockCode L g hg s) := hsq t s hs
  have h2 : FiniteConfiguration.blockCode L g hg
      (LocalRule.finRule f178 hq178 (LocalRule.finRule f178 hq178 s)) =
      F (FiniteConfiguration.blockCode L g hg (LocalRule.finRule f178 hq178 s)) :=
    hsq (t + 1) _ (hadv t s hs)
  have h3 : FiniteConfiguration.blockCode L g hg
      (LocalRule.finRule f178 hq178 (LocalRule.finRule f178 hq178 s)) =
      FiniteConfiguration.blockCode L g hg s :=
    blockCode_finRule_two_eq_of_injective_law_f178 n g hg hF hsq t s hs
  rw [h2, h1] at h3
  exact h3

/-- **The hypotheses hold together**, at table `50` with the code of the patterns `100110` and
`011001`, which is not zero, and the identity as the law: the local rule sends the zero window to
zero, the law is injective, the code closes the semiconjugacy on the light cone restricted to the
growing part, and the state with one set cell lies in the fiber at time `1`. -/
theorem blockCode_finRule_two_eq_of_injective_law_f50_nonvacuous (n : ℕ) :
    (∃ w : Fin 6 → ZMod 2, codeF50 w ≠ 0) ∧ codeF50 0 = 0 ∧
      Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f50 hq50) id
        (fun _ => FiniteConfiguration.blockCode 6 codeF50 codeF50_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) ∈ lightCone n 1 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam := by
  refine ⟨⟨fun k => if k = 0 ∨ k = 3 ∨ k = 4 then 1 else 0, by decide⟩, codeF50_zero,
    Function.injective_id, fun t s _ => blockCode_finRule_f50 s, ?_, ?_⟩
  · intro i hi
    have h0 : i = 0 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hi) (by simp [Ne.symm hne])
    subst h0
    push_cast
    exact ⟨trivial, by omega⟩
  · rw [growingPart_f50_eq_ne_zero]
    exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- **The hypotheses hold together**, at table `178` with the code of the patterns `100110` and
`011001`, which is not zero, and the identity as the law: the statement of
`blockCode_finRule_two_eq_of_injective_law_f50_nonvacuous` at table `178`. -/
theorem blockCode_finRule_two_eq_of_injective_law_f178_nonvacuous (n : ℕ) :
    (∃ w : Fin 6 → ZMod 2, codeF178 w ≠ 0) ∧ codeF178 0 = 0 ∧
      Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f178 hq178) id
        (fun _ => FiniteConfiguration.blockCode 6 codeF178 codeF178_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) ∈ lightCone n 1 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam := by
  refine ⟨⟨fun k => if k = 0 ∨ k = 3 ∨ k = 4 then 1 else 0, by decide⟩, codeF178_zero,
    Function.injective_id, fun t s _ => blockCode_finRule_f178 s, ?_, ?_⟩
  · intro i hi
    have h0 : i = 0 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hi) (by simp [Ne.symm hne])
    subst h0
    push_cast
    exact ⟨trivial, by omega⟩
  · rw [growingPart_f178_eq_ne_zero]
    exact Finsupp.single_ne_zero.mpr one_ne_zero

end ECA

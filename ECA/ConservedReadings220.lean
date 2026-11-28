module

public import ECA.BlockCode
public import ECA.LightConeWidth
public import Nonautonomous.MergeQuotient
public import Mathlib.Data.Int.Interval

/-!
# Table `220`: an injective law fixes every reading of a conserved code
([RuleSpace] §2 Proposition 2.6 for the reduction and the merge invariance)

Table `220` is the mirror of table `206` and carries a sliding block code that is not zero: the
pattern `01` is conserved (`blockCode_finRule_f220`), and its growing part under the support
diameter is the nonzero states (`growingPart_f220_eq_ne_zero`). The rule keeps every set cell and
sets a clear cell whose left neighbour is set and right neighbour is clear: the right end of the
support moves out one cell a step, every `01` stays in place, and a run of clear cells between two
set cells fills from its left until one clear cell is left.

So the zero-code argument of the tables whose ends determine does not apply, and what an injective
law fixes is every reading of such a code, not the code. Two states of one stage that agree but
for a run of clear cells, one with the run filled from its left in the other, merge, and they read
at one cell the zero window and a window `1^b 0^a` with no `01`, so the code's local rule vanishes
on every such window (`[RuleSpace] §2 Proposition 2.6`, the merge invariance). A nonzero state
reaches, after enough steps, a state whose every internal run of clear cells is one cell and whose
right end stands more than the window length to the right of the rightmost `01`; a step then
changes one cell, the new right end, and every window holding it reads `1^b 0^a` before and after,
so the code is unchanged by a step at the state itself (the reduction,
`Nonautonomous.Semiconj.eq_of_iterate_eq`).

The statement is the one the module `ECA.ConservedReadings` makes at table `206`, here at table
`220`.

## Main results

* `blockCode_finRule_eq_of_injective_law_f220` — at table `220`, a sliding block code of any
  window with an injective law, a semiconjugacy on the light cone of any window restricted to the
  growing part, is unchanged by a step at every state of the fiber.
* `law_apply_blockCode_eq_of_injective_law_f220` — the law is the identity on the image of the
  code at every state of the fiber.
* `blockCode_finRule_eq_of_injective_law_f220_nonvacuous` — the hypotheses hold together, with the
  code of the pattern `01` and the identity as the law.
-/

@[expose] public section

namespace ECA

/-! ## Two states that agree but for a run of clear cells -/

/-- The state with the cells `-1` to `L - 1 - a` set, the cells `L - a` to `L` clear and the cell
`L + 1` set, after `k` steps of table `220`: the cells `-1` to `L - 1 - max (a - k) 0` and the cells
`L + 1` to `L + 1 + k` are set, the others clear. -/
private noncomputable def runState220 (L a k : ℕ) : FiniteConfiguration :=
  Finsupp.onFinset (Finset.Icc (-1 : ℤ) ((L : ℤ) + 1 + k))
    (fun i => if (-1 ≤ i ∧ i ≤ (L : ℤ) - 1 - max ((a : ℤ) - k) 0) ∨
        ((L : ℤ) + 1 ≤ i ∧ i ≤ (L : ℤ) + 1 + k) then 1 else 0) (by
      intro i hi
      rw [Finset.mem_Icc]
      by_contra hcon
      apply hi
      rw [ite_eq_right_iff]
      intro hc
      exfalso
      omega)

private theorem runState220_apply (L a k : ℕ) (i : ℤ) :
    runState220 L a k i =
      if (-1 ≤ i ∧ i ≤ (L : ℤ) - 1 - max ((a : ℤ) - k) 0) ∨
        ((L : ℤ) + 1 ≤ i ∧ i ≤ (L : ℤ) + 1 + k) then 1 else 0 := by
  simp [runState220, Finsupp.onFinset_apply]

/-- A step of table `220` is a cell set when it is set or when its left neighbour is set and its
right neighbour is clear. -/
private theorem f220_eq_ite (l c r : ZMod 2) :
    f220 l c r = if c = 1 ∨ (l = 1 ∧ r = 0) then 1 else 0 := by
  revert l c r
  decide

private theorem finRule_f220_apply (s : FiniteConfiguration) (i : ℤ) :
    LocalRule.finRule f220 hq220 s i =
      if s i = 1 ∨ (s (i - 1) = 1 ∧ s (i + 1) = 0) then 1 else 0 := by
  rw [LocalRule.finRule_apply, f220_eq_ite]

private theorem ite_eq_one_iff_220 (P : Prop) [Decidable P] :
    ((if P then 1 else 0 : ZMod 2) = 1) ↔ P := by
  by_cases h : P <;> simp [h]

private theorem ite_eq_zero_iff_220 (P : Prop) [Decidable P] :
    ((if P then 1 else 0 : ZMod 2) = 0) ↔ ¬P := by
  by_cases h : P <;> simp [h]

private theorem finRule_runState220 (L a k : ℕ) (ha : a ≤ L) :
    LocalRule.finRule f220 hq220 (runState220 L a k) = runState220 L a (k + 1) := by
  ext i
  rw [finRule_f220_apply]
  simp only [runState220_apply, ite_eq_one_iff_220, ite_eq_zero_iff_220]
  push_cast
  refine if_congr ?_ rfl rfl
  omega

private theorem iterate_finRule_runState220 (L a : ℕ) (ha : a ≤ L) (k : ℕ) :
    (LocalRule.finRule f220 hq220)^[k] (runState220 L a 0) = runState220 L a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, finRule_runState220 L a k ha]

private theorem runState220_eq_of_le (L a k : ℕ) (ha : a ≤ L) (hk : L ≤ k) :
    runState220 L a k = runState220 L L k := by
  ext i
  rw [runState220_apply, runState220_apply]
  refine if_congr ?_ rfl rfl
  omega

/-- The state with the cells `-1` to `L - 1 - a` and `L + 1` set and the state with the cells `-1`
and `L + 1` set merge: after `L` steps both are `1^(L+1) 0 1^(L+1)` from the cell `-1`. -/
private theorem merges_runState220 (L a : ℕ) (ha : a ≤ L) :
    Nonautonomous.Merges (LocalRule.finRule f220 hq220) (runState220 L a 0) (runState220 L L 0) :=
  ⟨L, by
    rw [iterate_finRule_runState220 L a ha, iterate_finRule_runState220 L L le_rfl,
      runState220_eq_of_le L a L ha le_rfl]⟩

private theorem runState220_mem_lightCone (n L a k : ℕ) :
    runState220 L a k ∈ lightCone n (L + 2 + k) := by
  intro i hi
  have hb := Finsupp.support_onFinset_subset hi
  rw [Finset.mem_Icc] at hb
  push_cast
  omega

private theorem runState220_ne_zero (L a : ℕ) : runState220 L a 0 ≠ 0 := by
  intro h
  have h1 := congrArg (fun y : FiniteConfiguration => y ((L : ℤ) + 1)) h
  simp only [runState220_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [ite_eq_right_iff] at h1
  exact absurd (h1 (Or.inr ⟨le_rfl, by omega⟩)) (by decide)

private theorem runState220_window (L a : ℕ) (m : Fin L) :
    runState220 L a 0 (0 + (m : ℕ)) = if (m : ℕ) + a < L then 1 else 0 := by
  rw [runState220_apply]
  refine if_congr ?_ rfl rfl
  have hm := m.isLt
  push_cast
  omega

/-- **The code's local rule is zero on every window with no `01`**: at table `220`, a sliding block
code whose readings agree at two merging states of the growing part of the light cone, which an
injective law semiconjugate on it forces, reads zero at a window of set cells followed by clear
cells. -/
private theorem window_eq_zero_of_merge_f220 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (hmerge : ∀ T : ℕ, ∀ x ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam,
      ∀ y ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam,
      Nonautonomous.Merges (LocalRule.finRule f220 hq220) x y →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y)
    (a : ℕ) (ha : a ≤ L) :
    g (fun m : Fin L => if (m : ℕ) + a < L then 1 else 0) = 0 := by
  have hmem : ∀ b : ℕ, runState220 L b 0 ∈ lightCone n (L + 2) ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam :=
    fun b => ⟨runState220_mem_lightCone n L b 0, by
      rw [growingPart_f220_eq_ne_zero]
      exact runState220_ne_zero L b⟩
  have h := hmerge (L + 2) (runState220 L a 0) (hmem a) (runState220 L L 0) (hmem L)
    (merges_runState220 L a ha)
  have h0 := congrArg (fun y : FiniteConfiguration => y 0) h
  simp only [FiniteConfiguration.blockCode_apply] at h0
  have e1 : (fun m : Fin L => runState220 L a 0 (0 + (m : ℕ))) =
      fun m : Fin L => if (m : ℕ) + a < L then 1 else 0 :=
    funext (runState220_window L a)
  have e2 : (fun m : Fin L => runState220 L L 0 (0 + (m : ℕ))) = 0 := by
    funext m
    rw [runState220_window L L m]
    have hlt : ¬ (m : ℕ) + L < L := by omega
    simp [hlt]
  rw [e1, e2] at h0
  rw [h0, hg]

/-! ## A step at a settled state changes one cell -/

private theorem zmod2_zero_or_one_220 (v : ZMod 2) : v = 0 ∨ v = 1 := by
  revert v
  decide

/-- A set cell of a state stays set after a step. -/
private theorem finRule_f220_of_eq_one {s : FiniteConfiguration} {i : ℤ} (h : s i = 1) :
    LocalRule.finRule f220 hq220 s i = 1 := by
  simp [finRule_f220_apply, h]

/-- A clear cell stays clear when its left neighbour is clear. -/
private theorem finRule_f220_of_left {s : FiniteConfiguration} {i : ℤ} (h : s i = 0)
    (hl : s (i - 1) = 0) : LocalRule.finRule f220 hq220 s i = 0 := by
  simp [finRule_f220_apply, h, hl]

section Settled

variable {s : FiniteConfiguration} {e r : ℤ}

/-- **The shape of an iterate**: a state whose cells right of `r` and left of `e` are clear and
whose cell `r` is set, at `k` steps, has clear cells right of `r + k` and left of `e`, and every
cell from `r` to `r + k` set. -/
private theorem iterate_shape220 (hs1 : s r = 1) (hs2 : ∀ i, r < i → s i = 0)
    (hs3 : ∀ i, i < e → s i = 0) (k : ℕ) :
    (∀ i, r + k < i → (LocalRule.finRule f220 hq220)^[k] s i = 0) ∧
      (∀ i, r ≤ i → i ≤ r + k → (LocalRule.finRule f220 hq220)^[k] s i = 1) ∧
      (∀ i, i < e → (LocalRule.finRule f220 hq220)^[k] s i = 0) := by
  induction k with
  | zero =>
    refine ⟨fun i hi => hs2 i (by simpa using hi), fun i h1 h2 => ?_, hs3⟩
    have : i = r := le_antisymm (by simpa using h2) h1
    subst this
    exact hs1
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨fun i hi => ?_, fun i hi hi' => ?_, fun i hi => ?_⟩
    · push_cast at hi
      rw [finRule_f220_apply, h1 i (by omega), h1 (i - 1) (by omega)]
      simp
    · push_cast at hi'
      by_cases hc : i ≤ r + k
      · exact finRule_f220_of_eq_one (h2 i hi hc)
      · rw [finRule_f220_apply, h2 (i - 1) (by omega) (by omega), h1 (i + 1) (by omega)]
        simp
    · exact finRule_f220_of_left (h3 i hi) (h3 (i - 1) (by omega))

/-- **A state is settled at `r`** when no clear cell up to `r` has a set left neighbour and a clear
right neighbour: every internal run of clear cells is one cell, and no cell left of the right end
is about to be set. -/
private def NoBad220 (r : ℤ) (u : FiniteConfiguration) : Prop :=
  ∀ j, j ≤ r → ¬(u (j - 1) = 1 ∧ u j = 0 ∧ u (j + 1) = 0)

/-- **A step at a settled iterate changes one cell**: with `NoBad220` at the `k`-th iterate, the
step leaves every cell but the new right end, `r + k + 1`, unchanged. -/
private theorem finRule_apply_of_noBad220 (hs1 : s r = 1) (hs2 : ∀ i, r < i → s i = 0)
    (hs3 : ∀ i, i < e → s i = 0) {k : ℕ}
    (hnb : NoBad220 r ((LocalRule.finRule f220 hq220)^[k] s))
    {j : ℤ} (hj : j ≠ r + k + 1) :
    LocalRule.finRule f220 hq220 ((LocalRule.finRule f220 hq220)^[k] s) j =
      (LocalRule.finRule f220 hq220)^[k] s j := by
  obtain ⟨a1, a2, _⟩ := iterate_shape220 (e := e) hs1 hs2 hs3 k
  obtain ⟨b1, b2, _⟩ := iterate_shape220 (e := e) hs1 hs2 hs3 (k + 1)
  have hU : LocalRule.finRule f220 hq220 ((LocalRule.finRule f220 hq220)^[k] s) =
      (LocalRule.finRule f220 hq220)^[k + 1] s := (Function.iterate_succ_apply' _ k s).symm
  rw [hU]
  push_cast at b1 b2
  by_cases hlt : r + k + 1 < j
  · rw [b1 j (by omega), a1 j (by omega)]
  by_cases hle : r ≤ j
  · rw [b2 j hle (by omega), a2 j hle (by omega)]
  rw [← hU]
  rcases zmod2_zero_or_one_220 ((LocalRule.finRule f220 hq220)^[k] s j) with h | h
  · rw [finRule_f220_apply, h, ite_eq_right_iff]
    rintro (h' | ⟨h1, h2⟩)
    · exact absurd h' (by decide)
    · exact (hnb j (by omega) ⟨h1, h, h2⟩).elim
  · rw [h]
    exact finRule_f220_of_eq_one h

/-- The number of clear cells of a state from `e` to `r`. -/
private noncomputable def clearCount220 (e r : ℤ) (u : FiniteConfiguration) : ℕ :=
  ((Finset.Icc e r).filter fun j => u j = 0).card

/-- **An unsettled state loses a clear cell**: a clear cell up to `r` with a set left neighbour and
a clear right neighbour is set by the step, and no set cell is cleared, so the count of clear
cells from `e` to `r` falls when the state is clear left of `e`. -/
private theorem clearCount220_finRule_lt {u : FiniteConfiguration} (hu : ∀ i, i < e → u i = 0)
    (hb : ¬ NoBad220 r u) :
    clearCount220 e r (LocalRule.finRule f220 hq220 u) < clearCount220 e r u := by
  unfold NoBad220 at hb
  push Not at hb
  obtain ⟨j, hjr, h1, h2, h3⟩ := hb
  have hej : e ≤ j := by
    by_contra hcon
    have := hu (j - 1) (by omega)
    rw [this] at h1
    exact absurd h1 (by decide)
  have hset : LocalRule.finRule f220 hq220 u j = 1 := by
    simp [finRule_f220_apply, h1, h3]
  unfold clearCount220
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hej, hjr⟩, h2⟩, ?_⟩
    intro hj
    have := (Finset.mem_filter.mp hj).2
    rw [hset] at this
    exact absurd this (by decide)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx1, ?_⟩
    rcases zmod2_zero_or_one_220 (u x) with h | h
    · exact h
    · have := finRule_f220_of_eq_one h
      rw [this] at hx2
      exact absurd hx2 (by decide)

/-- **A nonzero state settles**: from every exponent `L` on there is one at which the iterate is
settled at the right end of the state, the count of clear cells between its ends falling at every
step that is not settled. -/
private theorem exists_noBad220 (hs1 : s r = 1) (hs2 : ∀ i, r < i → s i = 0)
    (hs3 : ∀ i, i < e → s i = 0) (L : ℕ) :
    ∃ k, L ≤ k ∧ NoBad220 r ((LocalRule.finRule f220 hq220)^[k] s) := by
  have key : ∀ n k : ℕ, L ≤ k →
      clearCount220 e r ((LocalRule.finRule f220 hq220)^[k] s) ≤ n →
      ∃ k', L ≤ k' ∧ NoBad220 r ((LocalRule.finRule f220 hq220)^[k'] s) := by
    intro n
    induction n with
    | zero =>
      intro k hk hN
      by_cases hb : NoBad220 r ((LocalRule.finRule f220 hq220)^[k] s)
      · exact ⟨k, hk, hb⟩
      · exfalso
        have hlt := clearCount220_finRule_lt (r := r)
          (iterate_shape220 (e := e) hs1 hs2 hs3 k).2.2 hb
        omega
    | succ n ih =>
      intro k hk hN
      by_cases hb : NoBad220 r ((LocalRule.finRule f220 hq220)^[k] s)
      · exact ⟨k, hk, hb⟩
      · have hlt := clearCount220_finRule_lt (r := r)
          (iterate_shape220 (e := e) hs1 hs2 hs3 k).2.2 hb
        rw [← Function.iterate_succ_apply' (LocalRule.finRule f220 hq220) k s] at hlt
        have hlt' : clearCount220 e r ((LocalRule.finRule f220 hq220)^[k + 1] s) <
            clearCount220 e r ((LocalRule.finRule f220 hq220)^[k] s) := hlt
        exact ih (k + 1) (by omega) (by omega)
  exact key _ L le_rfl le_rfl

/-- The windows `1^b 0^a`, read at any integer threshold, are the windows on which the code's local
rule vanishes. -/
private theorem window_threshold_eq_zero_220 {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2)
    (hwin : ∀ a : ℕ, a ≤ L → g (fun m : Fin L => if (m : ℕ) + a < L then 1 else 0) = 0)
    (τ : ℤ) :
    g (fun m : Fin L => if (m : ℤ) < τ then 1 else 0) = 0 := by
  have h := hwin (L - min (max τ 0).toNat L) (Nat.sub_le _ _)
  have e : (fun m : Fin L => if (m : ℤ) < τ then (1 : ZMod 2) else 0) =
      fun m : Fin L => if (m : ℕ) + (L - min (max τ 0).toNat L) < L then 1 else 0 := by
    funext m
    have hm := m.isLt
    refine if_congr ?_ rfl rfl
    omega
  rw [e]
  exact h

/-- **A step at a settled iterate leaves every reading unchanged**: at the `k`-th iterate of a
state, `L ≤ k`, settled at the right end, the step changes the new right end alone, every window
holding it reads `1^b 0^a` before and after, and the code's local rule is zero there. -/
private theorem blockCode_finRule_iterate_eq220 {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2)
    (hg : g 0 = 0) (hwin : ∀ τ : ℤ, g (fun m : Fin L => if (m : ℤ) < τ then 1 else 0) = 0)
    (hs1 : s r = 1) (hs2 : ∀ i, r < i → s i = 0) (hs3 : ∀ i, i < e → s i = 0) {k : ℕ}
    (hk : L ≤ k) (hnb : NoBad220 r ((LocalRule.finRule f220 hq220)^[k] s)) :
    FiniteConfiguration.blockCode L g hg
        (LocalRule.finRule f220 hq220 ((LocalRule.finRule f220 hq220)^[k] s)) =
      FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f220 hq220)^[k] s) := by
  obtain ⟨a1, a2, _⟩ := iterate_shape220 (e := e) hs1 hs2 hs3 k
  obtain ⟨b1, b2, _⟩ := iterate_shape220 (e := e) hs1 hs2 hs3 (k + 1)
  have hU : LocalRule.finRule f220 hq220 ((LocalRule.finRule f220 hq220)^[k] s) =
      (LocalRule.finRule f220 hq220)^[k + 1] s := (Function.iterate_succ_apply' _ k s).symm
  push_cast at b1 b2
  ext i
  rw [FiniteConfiguration.blockCode_apply, FiniteConfiguration.blockCode_apply]
  by_cases hi : i ≤ r + k + 1 ∧ r + k + 1 < i + L
  · have w1 : (fun m : Fin L => (LocalRule.finRule f220 hq220)^[k] s (i + (m : ℕ))) =
        fun m : Fin L => if (m : ℤ) < r + k + 1 - i then 1 else 0 := by
      funext m
      have hm := m.isLt
      by_cases h : (m : ℤ) < r + k + 1 - i
      · simp only [h, ↓reduceIte]
        exact a2 _ (by omega) (by omega)
      · simp only [h, ↓reduceIte]
        exact a1 _ (by omega)
    have w2 : (fun m : Fin L => LocalRule.finRule f220 hq220
        ((LocalRule.finRule f220 hq220)^[k] s) (i + (m : ℕ))) =
        fun m : Fin L => if (m : ℤ) < r + k + 1 + 1 - i then 1 else 0 := by
      funext m
      have hm := m.isLt
      rw [hU]
      by_cases h : (m : ℤ) < r + k + 1 + 1 - i
      · simp only [h, ↓reduceIte]
        exact b2 _ (by omega) (by omega)
      · simp only [h, ↓reduceIte]
        exact b1 _ (by omega)
    rw [w1, w2, hwin, hwin]
  · congr 1
    funext m
    have hm := m.isLt
    exact finRule_apply_of_noBad220 hs1 hs2 hs3 hnb (by omega)

/-- A nonzero finite configuration has a set rightmost cell, clear cells right of it and clear cells
left of its leftmost. -/
private theorem exists_endpoints220 (hs : s ≠ 0) :
    ∃ e r : ℤ, s r = 1 ∧ (∀ i, r < i → s i = 0) ∧ (∀ i, i < e → s i = 0) := by
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  refine ⟨s.support.min' hne, s.support.max' hne, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases zmod2_zero_or_one_220 (s (s.support.max' hne)) with h | h
    · exact absurd h (Finsupp.mem_support_iff.mp (Finset.max'_mem s.support hne))
    · exact h
  · by_contra hcon
    exact absurd (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hcon)) (by omega)
  · by_contra hcon
    exact absurd (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hcon)) (by omega)

end Settled

/-- **Table `220` fixes every reading of a conserved code under an injective law**: a sliding block
code of any window, with an injective law, a semiconjugacy from the table's update on the light cone
of any window restricted to the growing part, is unchanged by a step at every state of the fiber.
The code's local rule is zero on every window `1^b 0^a` with no `01`, and a nonzero state reaches
a state at which a step changes one cell, the new right end, which only windows of that form read
([RuleSpace] §2 Proposition 2.6, the merge invariance and the reduction). -/
theorem blockCode_finRule_eq_of_injective_law_f220 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f220 hq220) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCode L g hg (LocalRule.finRule f220 hq220 s) =
      FiniteConfiguration.blockCode L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f220 hq220 n)
  have hwin := window_threshold_eq_zero_220 g (window_eq_zero_of_merge_f220 n g hg
    (Nonautonomous.Semiconj.merges_invariant hF hadv hsq))
  have hs0 : s ≠ 0 := by
    have h := hs.2
    rw [growingPart_f220_eq_ne_zero] at h
    exact h
  obtain ⟨e, r, h1, h2, h3⟩ := exists_endpoints220 hs0
  obtain ⟨k, hk, hnb⟩ := exists_noBad220 h1 h2 h3 L
  have hread := blockCode_finRule_iterate_eq220 g hg hwin h1 h2 h3 hk hnb
  have hit : (LocalRule.finRule f220 hq220)^[k] (LocalRule.finRule f220 hq220 s) =
      LocalRule.finRule f220 hq220 ((LocalRule.finRule f220 hq220)^[k] s) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs k 1 (by
    change FiniteConfiguration.blockCode L g hg
        ((LocalRule.finRule f220 hq220)^[k] (LocalRule.finRule f220 hq220 s)) = _
    rw [hit]
    exact hread)

/-- **The law is the identity on the image of the code**: at table `220`, with the hypotheses of
`blockCode_finRule_eq_of_injective_law_f220`, the injective law fixes the code of every state of the
fiber. -/
theorem law_apply_blockCode_eq_of_injective_law_f220 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f220 hq220) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam) :
    F (FiniteConfiguration.blockCode L g hg s) = FiniteConfiguration.blockCode L g hg s :=
  (hsq t s hs).symm.trans (blockCode_finRule_eq_of_injective_law_f220 n g hg hF hsq t s hs)

/-- **The hypotheses hold together**, at table `220` with the code of the pattern `01`, which is not
zero, and the identity as the law: the local rule sends the zero window to zero, the law is
injective, the code closes the semiconjugacy on the light cone restricted to the growing part, and
the state with one set cell lies in the fiber at time `1`. -/
theorem blockCode_finRule_eq_of_injective_law_f220_nonvacuous (n : ℕ) :
    (∃ w : Fin 2 → ZMod 2, codeF220 w ≠ 0) ∧ codeF220 0 = 0 ∧
      Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f220 hq220) id
        (fun _ => FiniteConfiguration.blockCode 2 codeF220 codeF220_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) ∈ lightCone n 1 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam := by
  refine ⟨⟨fun k => if k = 0 then 0 else 1, by decide⟩, codeF220_zero, Function.injective_id,
    fun t s _ => blockCode_finRule_f220 s, ?_, ?_⟩
  · intro i hi
    have h0 : i = 0 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hi) (by simp [Ne.symm hne])
    subst h0
    push_cast
    exact ⟨trivial, by omega⟩
  · rw [growingPart_f220_eq_ne_zero]
    exact Finsupp.single_ne_zero.mpr one_ne_zero

end ECA

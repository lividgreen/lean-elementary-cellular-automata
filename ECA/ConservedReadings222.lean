module

public import ECA.BlockCode
public import ECA.Dilation
public import ECA.LightConeWidth
public import Nonautonomous.MergeQuotient
public import Mathlib.Data.Int.Interval

/-!
# Table `222`: an injective law fixes every reading of a conserved code
([RuleSpace] §2 Proposition 2.6 for the reduction and the merge invariance)

Table `222` carries a sliding block code that is not zero: the pattern `10101`, two holes sharing
the set cell between them, is conserved (`blockCode_finRule_f222`, the sliding block code of window
`5`; the same conservation is `holePairs_finRule_f222`), and its growing part under the support
diameter is the nonzero states (`growingPart_f222_eq_ne_zero`). The rule keeps every set cell, sets
a clear cell beside exactly one set cell, and clears `000` and `101`: both ends of the support move
out one cell a step, and a run of clear cells between two set cells shrinks by two a step, to
nothing when its length is even and to one hole at its centre, kept for ever, when it is odd.

So the zero-code argument of the tables whose ends determine does not apply, and what an injective
law fixes is every reading of such a code, not the code. Two states of one stage with the same ends
whose runs of clear cells between them are all even merge, and they read at one cell the zero window
and a window `0^a 1^b` or `1^b 0^a` with no internal run of clear cells, so the code's local rule
vanishes on every such window (`[RuleSpace] §2 Proposition 2.6`, the merge invariance). A nonzero
state reaches, after enough steps, a solid interval with isolated holes whose ends stand more than
the window length from every hole; a step then changes the two new ends alone, every window holding
one reads `0^a 1^b` or `1^b 0^a` before and after, and the code is unchanged by a step at the state
itself (the reduction, `Nonautonomous.Semiconj.eq_of_iterate_eq`).

The statement is the one the module `ECA.ConservedReadings` makes at table `206`, here at table
`222`.

## Main results

* `codeF222`, `codeF222_zero` and `blockCode_finRule_f222` — the sliding block code of the pattern
  `10101`, its value at the zero window, and its conservation under table `222`.
* `blockCode_finRule_eq_of_injective_law_f222` — at table `222`, a sliding block code of any
  window with an injective law, a semiconjugacy on the light cone of any window restricted to the
  growing part, is unchanged by a step at every state of the fiber.
* `law_apply_blockCode_eq_of_injective_law_f222` — the law is the identity on the image of the
  code at every state of the fiber.
* `blockCode_finRule_eq_of_injective_law_f222_nonvacuous` — the hypotheses hold together, with the
  code of the pattern `10101` and the identity as the law.
-/

@[expose] public section

namespace ECA

/-- The local rule of the code marking the pattern `10101`: a window of five cells. -/
def codeF222 : (Fin 5 → ZMod 2) → ZMod 2 := fun v => v 0 * (1 + v 1) * v 2 * (1 + v 3) * v 4

/-- The code of table `222` sends the zero window to zero. -/
theorem codeF222_zero : codeF222 0 = 0 := by decide

/-- **Table `222` conserves the pattern `10101`.** -/
theorem blockCode_finRule_f222 (s : FiniteConfiguration) :
    FiniteConfiguration.blockCode 5 codeF222 codeF222_zero (LocalRule.finRule f222 hq222 s) =
      FiniteConfiguration.blockCode 5 codeF222 codeF222_zero s :=
  LocalRule.blockCode_finRule f222 hq222 codeF222 codeF222_zero (by decide +kernel) s

/-! ## Intervals with a hole -/

/-- The cells `lo` to `up` set but for the cells `p` to `q`, which are clear. -/
private noncomputable def blockD (lo up p q : ℤ) : FiniteConfiguration :=
  Finsupp.onFinset (Finset.Icc lo up)
    (fun i => if lo ≤ i ∧ i ≤ up ∧ ¬(p ≤ i ∧ i ≤ q) then 1 else 0) (by
      intro i hi
      rw [Finset.mem_Icc]
      by_contra hcon
      apply hi
      rw [ite_eq_right_iff]
      intro hc
      exfalso
      omega)

private theorem blockD_apply (lo up p q i : ℤ) :
    blockD lo up p q i = if lo ≤ i ∧ i ≤ up ∧ ¬(p ≤ i ∧ i ≤ q) then 1 else 0 := by
  simp [blockD, Finsupp.onFinset_apply]

private theorem ite_eq_one_iff_222 (P : Prop) [Decidable P] :
    ((if P then 1 else 0 : ZMod 2) = 1) ↔ P := by
  by_cases h : P <;> simp [h]

private theorem ite_eq_zero_iff_222 (P : Prop) [Decidable P] :
    ((if P then 1 else 0 : ZMod 2) = 0) ↔ ¬P := by
  by_cases h : P <;> simp [h]

private theorem ite_neg_zero_one_222 (Q : Prop) [Decidable Q] :
    (if Q then (0 : ZMod 2) else 1) = if ¬Q then 1 else 0 := by
  by_cases h : Q <;> simp [h]

private theorem zmod2_zero_or_one_222 (v : ZMod 2) : v = 0 ∨ v = 1 := by
  revert v
  decide

/-- A step of table `222` is a cell clear when its neighbourhood is `000` or `101`, and set
otherwise. -/
private theorem finRule_f222_apply (s : FiniteConfiguration) (i : ℤ) :
    LocalRule.finRule f222 hq222 s i =
      if (s (i - 1) = 0 ∧ s i = 0 ∧ s (i + 1) = 0) ∨
          (s (i - 1) = 1 ∧ s i = 0 ∧ s (i + 1) = 1) then 0 else 1 := by
  rw [LocalRule.finRule_apply]
  generalize s (i - 1) = a
  generalize s i = b
  generalize s (i + 1) = c
  revert a b c
  decide

/-- A set cell of a state stays set after a step. -/
private theorem finRule_f222_of_eq_one {s : FiniteConfiguration} {i : ℤ} (h : s i = 1) :
    LocalRule.finRule f222 hq222 s i = 1 := by
  simp [finRule_f222_apply, h]

/-- **One step on an interval with a hole of at least two cells**: the interval widens by one cell
at each side and the hole loses its two end cells, each of which has one set neighbour. -/
private theorem finRule_blockD_step (lo up p q : ℤ) (hlo : lo < p) (hpq : p + 1 ≤ q)
    (hup : q < up) :
    LocalRule.finRule f222 hq222 (blockD lo up p q) = blockD (lo - 1) (up + 1) (p + 1) (q - 1) := by
  ext i
  rw [finRule_f222_apply]
  simp only [blockD_apply, ite_eq_one_iff_222, ite_eq_zero_iff_222]
  rw [ite_neg_zero_one_222]
  refine if_congr ?_ rfl rfl
  omega

/-- **One step on a solid interval** widens it by one cell at each side. -/
private theorem finRule_blockD_solid (lo up : ℤ) (h : lo ≤ up) :
    LocalRule.finRule f222 hq222 (blockD lo up 1 0) = blockD (lo - 1) (up + 1) 1 0 := by
  ext i
  rw [finRule_f222_apply]
  simp only [blockD_apply, ite_eq_one_iff_222, ite_eq_zero_iff_222]
  rw [ite_neg_zero_one_222]
  refine if_congr ?_ rfl rfl
  omega

/-- A hole of no cell is every hole of no cell. -/
private theorem blockD_empty (lo up p q : ℤ) (h : q < p) : blockD lo up p q = blockD lo up 1 0 := by
  ext i
  rw [blockD_apply, blockD_apply]
  refine if_congr ?_ rfl rfl
  omega

/-- **`j` steps on an interval with a hole of `2 j` cells**: the interval widens by `j` cells at
each side and the hole closes from both ends. -/
private theorem iterate_blockD_hole (j : ℕ) : ∀ lo up p q : ℤ, lo < p → q < up →
    q + 1 = p + 2 * (j : ℤ) →
    (LocalRule.finRule f222 hq222)^[j] (blockD lo up p q) =
      blockD (lo - j) (up + j) (p + j) (q - j) := by
  induction j with
  | zero =>
    intro lo up p q _ _ _
    simp
  | succ j ih =>
    intro lo up p q hlo hup hq
    push_cast at hq
    rw [Function.iterate_succ_apply, finRule_blockD_step lo up p q hlo (by omega) hup,
      ih (lo - 1) (up + 1) (p + 1) (q - 1) (by omega) (by omega) (by omega)]
    push_cast
    rw [show lo - 1 - (j : ℤ) = lo - ((j : ℤ) + 1) by ring,
      show up + 1 + (j : ℤ) = up + ((j : ℤ) + 1) by ring,
      show p + 1 + (j : ℤ) = p + ((j : ℤ) + 1) by ring,
      show q - 1 - (j : ℤ) = q - ((j : ℤ) + 1) by ring]

/-- **`m` steps on a solid interval** widen it by `m` cells at each side. -/
private theorem iterate_blockD_solid (lo up : ℤ) (h : lo ≤ up) (m : ℕ) :
    (LocalRule.finRule f222 hq222)^[m] (blockD lo up 1 0) = blockD (lo - m) (up + m) 1 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, finRule_blockD_solid _ _ (by omega)]
    push_cast
    rw [show lo - (m : ℤ) - 1 = lo - ((m : ℤ) + 1) by ring,
      show up + (m : ℤ) + 1 = up + ((m : ℤ) + 1) by ring]

/-- **Two intervals with the same ends and holes of even length merge**: after `j + j'` steps both
are the solid interval widened by `j + j'` cells at each side. -/
private theorem merges_blockD (lo up p q p' q' : ℤ) (j j' : ℕ) (hlo : lo < p) (hup : q < up)
    (hq : q + 1 = p + 2 * (j : ℤ)) (hlo' : lo < p') (hup' : q' < up)
    (hq' : q' + 1 = p' + 2 * (j' : ℤ)) :
    Nonautonomous.Merges (LocalRule.finRule f222 hq222) (blockD lo up p q)
      (blockD lo up p' q') := by
  have hx : (LocalRule.finRule f222 hq222)^[j' + j] (blockD lo up p q) =
      blockD (lo - j - j') (up + j + j') 1 0 := by
    rw [Function.iterate_add_apply, iterate_blockD_hole j lo up p q hlo hup hq,
      blockD_empty _ _ _ _ (by omega), iterate_blockD_solid _ _ (by omega)]
  have hy : (LocalRule.finRule f222 hq222)^[j + j'] (blockD lo up p' q') =
      blockD (lo - j' - j) (up + j' + j) 1 0 := by
    rw [Function.iterate_add_apply, iterate_blockD_hole j' lo up p' q' hlo' hup' hq',
      blockD_empty _ _ _ _ (by omega), iterate_blockD_solid _ _ (by omega)]
  refine ⟨j' + j, ?_⟩
  rw [hx, Nat.add_comm j' j, hy]
  rw [show lo - (j : ℤ) - j' = lo - j' - j by ring, show up + (j : ℤ) + j' = up + j' + j by ring]

private theorem blockD_mem_lightCone (n T : ℕ) (lo up p q : ℤ) (h1 : -(T : ℤ) ≤ lo)
    (h2 : up < (n : ℤ) + T) : blockD lo up p q ∈ lightCone n T := by
  intro i hi
  have hb := Finsupp.support_onFinset_subset hi
  rw [Finset.mem_Icc] at hb
  omega

private theorem blockD_ne_zero (lo up p q : ℤ) (h : lo < p) (h2 : lo ≤ up) :
    blockD lo up p q ≠ 0 := by
  intro hz
  have h1 := congrArg (fun y : FiniteConfiguration => y lo) hz
  simp only [blockD_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [ite_eq_right_iff] at h1
  exact absurd (h1 ⟨le_rfl, h2, by omega⟩) (by decide)

/-! ## The code's local rule vanishes on the windows of a solid end -/

/-- **A reading is the same at two states of one stage that merge**: at table `222`, a sliding block
code whose readings agree at two merging states of the growing part of the light cone, which an
injective law semiconjugate on it forces, reads one value at a cell of two nonzero states of the
cone that merge. -/
private theorem window_eq_of_merges (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (hmerge : ∀ T : ℕ, ∀ x ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam,
      ∀ y ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam,
      Nonautonomous.Merges (LocalRule.finRule f222 hq222) x y →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y)
    (T : ℕ) (x y : FiniteConfiguration) (hx : x ∈ lightCone n T) (hy : y ∈ lightCone n T)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hm : Nonautonomous.Merges (LocalRule.finRule f222 hq222) x y) (i : ℤ) :
    g (fun m : Fin L => x (i + (m : ℕ))) = g (fun m : Fin L => y (i + (m : ℕ))) := by
  have h := hmerge T x ⟨hx, by rw [growingPart_f222_eq_ne_zero]; exact hx0⟩ y
    ⟨hy, by rw [growingPart_f222_eq_ne_zero]; exact hy0⟩ hm
  have h0 := congrArg (fun z : FiniteConfiguration => z i) h
  simpa only [FiniteConfiguration.blockCode_apply] using h0

/-- **The code's local rule is zero on every window `0^a 1^b`**: at table `222`, a sliding block
code with an injective law, semiconjugate on the growing part of the light cone, reads zero at a
window of clear cells followed by set cells. The two states are the interval from `-a - 1` to
`2 L + a` with the hole from `-a` to `a - 1`, which reads `0^a 1^b` from the cell `0`, and with the
hole from `-a` to `2 L + a - 1`, which reads the zero window; both holes are even. -/
private theorem window_left_eq_zero_of_merge_f222 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (hmerge : ∀ T : ℕ, ∀ x ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam,
      ∀ y ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam,
      Nonautonomous.Merges (LocalRule.finRule f222 hq222) x y →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y)
    (a : ℕ) :
    g (fun m : Fin L => if a ≤ (m : ℕ) then 1 else 0) = 0 := by
  have h := window_eq_of_merges n g hg hmerge (3 * L + a + 2)
    (blockD (-((a : ℤ) + 1)) (2 * L + a) (-a) ((a : ℤ) - 1))
    (blockD (-((a : ℤ) + 1)) (2 * L + a) (-a) (2 * L + a - 1))
    (blockD_mem_lightCone n _ _ _ _ _ (by push_cast; omega) (by push_cast; omega))
    (blockD_mem_lightCone n _ _ _ _ _ (by push_cast; omega) (by push_cast; omega))
    (blockD_ne_zero _ _ _ _ (by omega) (by omega)) (blockD_ne_zero _ _ _ _ (by omega) (by omega))
    (merges_blockD _ _ _ _ _ _ a (L + a) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by push_cast; omega)) 0
  have e1 : (fun m : Fin L => blockD (-((a : ℤ) + 1)) (2 * L + a) (-a) ((a : ℤ) - 1)
      (0 + (m : ℕ))) = fun m : Fin L => if a ≤ (m : ℕ) then 1 else 0 := by
    funext m
    have hm := m.isLt
    rw [blockD_apply]
    refine if_congr ?_ rfl rfl
    omega
  have e2 : (fun m : Fin L => blockD (-((a : ℤ) + 1)) (2 * L + a) (-a) (2 * L + a - 1)
      (0 + (m : ℕ))) = 0 := by
    funext m
    have hm := m.isLt
    rw [blockD_apply]
    have hn : ¬(-((a : ℤ) + 1) ≤ 0 + (m : ℕ) ∧ (0 + (m : ℕ) : ℤ) ≤ 2 * L + a ∧
        ¬(-(a : ℤ) ≤ 0 + (m : ℕ) ∧ (0 + (m : ℕ) : ℤ) ≤ 2 * L + a - 1)) := by omega
    rw [ite_eq_right hn]
    rfl
  rw [e1, e2] at h
  rw [h, hg]

/-- **The code's local rule is zero on every window `1^b 0^a`**: the two states are the interval
from `-b - 1` to `2 L + b` with the hole from `b` to `2 L + b - 1`, which reads `1^b 0^a` from the
cell `0`, and with the hole from `-b` to `2 L + b - 1`, which reads the zero window. -/
private theorem window_right_eq_zero_of_merge_f222 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (hmerge : ∀ T : ℕ, ∀ x ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam,
      ∀ y ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam,
      Nonautonomous.Merges (LocalRule.finRule f222 hq222) x y →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y)
    (b : ℕ) :
    g (fun m : Fin L => if (m : ℕ) < b then 1 else 0) = 0 := by
  have h := window_eq_of_merges n g hg hmerge (3 * L + b + 2)
    (blockD (-((b : ℤ) + 1)) (2 * L + b) b (2 * L + b - 1))
    (blockD (-((b : ℤ) + 1)) (2 * L + b) (-b) (2 * L + b - 1))
    (blockD_mem_lightCone n _ _ _ _ _ (by push_cast; omega) (by push_cast; omega))
    (blockD_mem_lightCone n _ _ _ _ _ (by push_cast; omega) (by push_cast; omega))
    (blockD_ne_zero _ _ _ _ (by omega) (by omega)) (blockD_ne_zero _ _ _ _ (by omega) (by omega))
    (merges_blockD _ _ _ _ _ _ L (L + b) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by push_cast; omega)) 0
  have e1 : (fun m : Fin L => blockD (-((b : ℤ) + 1)) (2 * L + b) b (2 * L + b - 1)
      (0 + (m : ℕ))) = fun m : Fin L => if (m : ℕ) < b then 1 else 0 := by
    funext m
    have hm := m.isLt
    rw [blockD_apply]
    refine if_congr ?_ rfl rfl
    omega
  have e2 : (fun m : Fin L => blockD (-((b : ℤ) + 1)) (2 * L + b) (-b) (2 * L + b - 1)
      (0 + (m : ℕ))) = 0 := by
    funext m
    have hm := m.isLt
    rw [blockD_apply]
    have hn : ¬(-((b : ℤ) + 1) ≤ 0 + (m : ℕ) ∧ (0 + (m : ℕ) : ℤ) ≤ 2 * L + b ∧
        ¬(-(b : ℤ) ≤ 0 + (m : ℕ) ∧ (0 + (m : ℕ) : ℤ) ≤ 2 * L + b - 1)) := by omega
    rw [ite_eq_right hn]
    rfl
  rw [e1, e2] at h
  rw [h, hg]

/-- The windows `0^a 1^b`, read at any integer threshold, are the windows on which the code's local
rule vanishes. -/
private theorem window_left_threshold_eq_zero {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2)
    (hwin : ∀ a : ℕ, g (fun m : Fin L => if a ≤ (m : ℕ) then 1 else 0) = 0) (τ : ℤ) :
    g (fun m : Fin L => if τ ≤ (m : ℤ) then 1 else 0) = 0 := by
  have h := hwin (min (max τ 0).toNat L)
  have e : (fun m : Fin L => if τ ≤ (m : ℤ) then (1 : ZMod 2) else 0) =
      fun m : Fin L => if min (max τ 0).toNat L ≤ (m : ℕ) then 1 else 0 := by
    funext m
    have hm := m.isLt
    refine if_congr ?_ rfl rfl
    omega
  rw [e]
  exact h

/-- The windows `1^b 0^a`, read at any integer threshold, are the windows on which the code's local
rule vanishes. -/
private theorem window_right_threshold_eq_zero {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2)
    (hwin : ∀ b : ℕ, g (fun m : Fin L => if (m : ℕ) < b then 1 else 0) = 0) (τ : ℤ) :
    g (fun m : Fin L => if (m : ℤ) < τ then 1 else 0) = 0 := by
  have h := hwin (min (max τ 0).toNat L)
  have e : (fun m : Fin L => if (m : ℤ) < τ then (1 : ZMod 2) else 0) =
      fun m : Fin L => if (m : ℕ) < min (max τ 0).toNat L then 1 else 0 := by
    funext m
    have hm := m.isLt
    refine if_congr ?_ rfl rfl
    omega
  rw [e]
  exact h

/-! ## A step at a settled state changes the two ends -/

section Settled

variable {s : FiniteConfiguration} {e r : ℤ}

/-- **The shape of an iterate**: a state with its leftmost cell `e` and its rightmost cell `r` set
and clear cells outside, at `k` steps, has clear cells left of `e - k` and right of `r + k`, and
every cell from `e - k` to `e` and from `r` to `r + k` set. -/
private theorem iterate_shape222 (hs1 : s e = 1) (hs1' : s r = 1) (hs2 : ∀ i, i < e → s i = 0)
    (hs3 : ∀ i, r < i → s i = 0) (k : ℕ) :
    (∀ i, i < e - k → (LocalRule.finRule f222 hq222)^[k] s i = 0) ∧
      (∀ i, e - k ≤ i → i ≤ e → (LocalRule.finRule f222 hq222)^[k] s i = 1) ∧
      (∀ i, r + k < i → (LocalRule.finRule f222 hq222)^[k] s i = 0) ∧
      (∀ i, r ≤ i → i ≤ r + k → (LocalRule.finRule f222 hq222)^[k] s i = 1) := by
  induction k with
  | zero =>
    refine ⟨fun i hi => hs2 i (by simpa using hi), fun i h1 h2 => ?_,
      fun i hi => hs3 i (by simpa using hi), fun i h1 h2 => ?_⟩
    · have : i = e := le_antisymm h2 (by simpa using h1)
      subst this
      exact hs1
    · have : i = r := le_antisymm (by simpa using h2) h1
      subst this
      exact hs1'
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨fun i hi => ?_, fun i hi hi' => ?_, fun i hi => ?_, fun i hi hi' => ?_⟩
    · push_cast at hi
      rw [finRule_f222_apply, h1 i (by omega), h1 (i - 1) (by omega), h1 (i + 1) (by omega)]
      decide
    · push_cast at hi
      by_cases hc : e - k ≤ i
      · exact finRule_f222_of_eq_one (h2 i hc hi')
      · rw [finRule_f222_apply, h1 i (by omega), h1 (i - 1) (by omega),
          h2 (i + 1) (by omega) (by omega)]
        decide
    · push_cast at hi
      rw [finRule_f222_apply, h3 i (by omega), h3 (i - 1) (by omega), h3 (i + 1) (by omega)]
      decide
    · push_cast at hi'
      by_cases hc : i ≤ r + k
      · exact finRule_f222_of_eq_one (h4 i hi hc)
      · rw [finRule_f222_apply, h3 i (by omega), h4 (i - 1) (by omega) (by omega),
          h3 (i + 1) (by omega)]
        decide

/-- **A state is settled between `e` and `r`** when no two neighbouring cells from `e` to `r` are
both clear: every internal run of clear cells is one cell. -/
private def NoPair222 (e r : ℤ) (u : FiniteConfiguration) : Prop :=
  ∀ j, e ≤ j → j + 1 ≤ r → ¬(u j = 0 ∧ u (j + 1) = 0)

/-- **The cells of an iterate, at a settled state**: with `NoPair222` at the `k`-th iterate, a step
sets the two new ends, `e - k - 1` and `r + k + 1`, and leaves every other cell unchanged. -/
private theorem finRule_apply_of_noPair222 (hs1 : s e = 1) (hs1' : s r = 1)
    (hs2 : ∀ i, i < e → s i = 0) (hs3 : ∀ i, r < i → s i = 0) {k : ℕ}
    (hnp : NoPair222 e r ((LocalRule.finRule f222 hq222)^[k] s)) (j : ℤ) :
    LocalRule.finRule f222 hq222 ((LocalRule.finRule f222 hq222)^[k] s) j =
      if j = e - k - 1 ∨ j = r + k + 1 then 1 else (LocalRule.finRule f222 hq222)^[k] s j := by
  obtain ⟨a1, a2, a3, a4⟩ := iterate_shape222 hs1 hs1' hs2 hs3 k
  by_cases hj1 : j = e - k - 1
  · rw [ite_eq_left (Or.inl hj1), finRule_f222_apply, a1 j (by omega), a1 (j - 1) (by omega),
      a2 (j + 1) (by omega) (by omega)]
    decide
  by_cases hj2 : j = r + k + 1
  · rw [ite_eq_left (Or.inr hj2), finRule_f222_apply, a3 j (by omega),
      a4 (j - 1) (by omega) (by omega), a3 (j + 1) (by omega)]
    decide
  rw [ite_eq_right (by tauto)]
  by_cases h1 : j < e - k - 1
  · rw [finRule_f222_apply, a1 j (by omega), a1 (j - 1) (by omega), a1 (j + 1) (by omega)]
    decide
  by_cases h2 : e - k ≤ j ∧ j ≤ e
  · rw [a2 j h2.1 h2.2]
    exact finRule_f222_of_eq_one (a2 j h2.1 h2.2)
  by_cases h3 : r ≤ j ∧ j ≤ r + k
  · rw [a4 j h3.1 h3.2]
    exact finRule_f222_of_eq_one (a4 j h3.1 h3.2)
  by_cases h4 : r + k + 1 < j
  · rw [finRule_f222_apply, a3 j (by omega), a3 (j - 1) (by omega), a3 (j + 1) (by omega)]
    decide
  rcases zmod2_zero_or_one_222 ((LocalRule.finRule f222 hq222)^[k] s j) with h | h
  · have hl : (LocalRule.finRule f222 hq222)^[k] s (j - 1) = 1 := by
      rcases zmod2_zero_or_one_222 ((LocalRule.finRule f222 hq222)^[k] s (j - 1)) with h' | h'
      · exact ((hnp (j - 1) (by omega) (by omega)) ⟨h', by rw [sub_add_cancel]; exact h⟩).elim
      · exact h'
    have hr : (LocalRule.finRule f222 hq222)^[k] s (j + 1) = 1 := by
      rcases zmod2_zero_or_one_222 ((LocalRule.finRule f222 hq222)^[k] s (j + 1)) with h' | h'
      · exact ((hnp j (by omega) (by omega)) ⟨h, h'⟩).elim
      · exact h'
    rw [finRule_f222_apply, hl, h, hr]
    decide
  · rw [h]
    exact finRule_f222_of_eq_one h

/-- The number of clear cells of a state from `e` to `r`. -/
private noncomputable def clearCount222 (e r : ℤ) (u : FiniteConfiguration) : ℕ :=
  ((Finset.Icc e r).filter fun j => u j = 0).card

/-- A clear cell with a clear right neighbour, from the set cell `e` on, has a cell at or left of
it that is clear with a set left neighbour and a clear right neighbour. -/
private theorem exists_left_set_222 {u : FiniteConfiguration} (hue : u e = 1) :
    ∀ n : ℕ, ∀ j : ℤ, j = e + n → u j = 0 → u (j + 1) = 0 →
      ∃ j', e ≤ j' ∧ j' ≤ j ∧ u (j' - 1) = 1 ∧ u j' = 0 ∧ u (j' + 1) = 0 := by
  intro n
  induction n with
  | zero =>
    intro j hj h0 _
    exfalso
    have : j = e := by simpa using hj
    rw [this, hue] at h0
    exact absurd h0 (by decide)
  | succ n ih =>
    intro j hj h0 h1
    push_cast at hj
    rcases zmod2_zero_or_one_222 (u (j - 1)) with h | h
    · obtain ⟨j', a, b, c, d, f⟩ := ih (j - 1) (by omega) h (by rw [sub_add_cancel]; exact h0)
      exact ⟨j', a, by omega, c, d, f⟩
    · exact ⟨j, by omega, le_rfl, h, h0, h1⟩

/-- **An unsettled state loses a clear cell**: two neighbouring clear cells from `e` to `r` give a
clear cell with a set left neighbour and a clear right neighbour, which the step sets, and no set
cell is cleared, so the count of clear cells from `e` to `r` falls when the cell `e` is set. -/
private theorem clearCount222_finRule_lt {u : FiniteConfiguration} (hue : u e = 1)
    (hb : ¬ NoPair222 e r u) :
    clearCount222 e r (LocalRule.finRule f222 hq222 u) < clearCount222 e r u := by
  unfold NoPair222 at hb
  push Not at hb
  obtain ⟨j, hej, hjr, h1, h2⟩ := hb
  obtain ⟨j', hj1, hj2, hl, hc, hr⟩ :=
    exists_left_set_222 hue (j - e).toNat j (by omega) h1 h2
  have hset : LocalRule.finRule f222 hq222 u j' = 1 := by
    rw [finRule_f222_apply, hl, hc, hr]
    decide
  unfold clearCount222
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hc⟩, ?_⟩
    intro hj
    have := (Finset.mem_filter.mp hj).2
    rw [hset] at this
    exact absurd this (by decide)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx1, ?_⟩
    rcases zmod2_zero_or_one_222 (u x) with h | h
    · exact h
    · have := finRule_f222_of_eq_one h
      rw [this] at hx2
      exact absurd hx2 (by decide)

/-- **A nonzero state settles**: from every exponent `L` on there is one at which the iterate has no
two neighbouring clear cells from `e` to `r`, the count of clear cells there falling at every step
that is not settled. -/
private theorem exists_noPair222 (hs1 : s e = 1) (hs1' : s r = 1) (hs2 : ∀ i, i < e → s i = 0)
    (hs3 : ∀ i, r < i → s i = 0) (L : ℕ) :
    ∃ k, L ≤ k ∧ NoPair222 e r ((LocalRule.finRule f222 hq222)^[k] s) := by
  have hue : ∀ k : ℕ, (LocalRule.finRule f222 hq222)^[k] s e = 1 :=
    fun k => (iterate_shape222 hs1 hs1' hs2 hs3 k).2.1 e (by omega) le_rfl
  have key : ∀ n k : ℕ, L ≤ k →
      clearCount222 e r ((LocalRule.finRule f222 hq222)^[k] s) ≤ n →
      ∃ k', L ≤ k' ∧ NoPair222 e r ((LocalRule.finRule f222 hq222)^[k'] s) := by
    intro n
    induction n with
    | zero =>
      intro k hk hN
      by_cases hb : NoPair222 e r ((LocalRule.finRule f222 hq222)^[k] s)
      · exact ⟨k, hk, hb⟩
      · exfalso
        have hlt := clearCount222_finRule_lt (hue k) hb
        omega
    | succ n ih =>
      intro k hk hN
      by_cases hb : NoPair222 e r ((LocalRule.finRule f222 hq222)^[k] s)
      · exact ⟨k, hk, hb⟩
      · have hlt := clearCount222_finRule_lt (hue k) hb
        rw [← Function.iterate_succ_apply' (LocalRule.finRule f222 hq222) k s] at hlt
        have hlt' : clearCount222 e r ((LocalRule.finRule f222 hq222)^[k + 1] s) <
            clearCount222 e r ((LocalRule.finRule f222 hq222)^[k] s) := hlt
        exact ih (k + 1) (by omega) (by omega)
  exact key _ L le_rfl le_rfl

/-- **A step at a settled iterate leaves every reading unchanged**: at the `k`-th iterate of a
state, `L ≤ k`, settled between its ends, the step changes the two new ends alone, every window
holding one reads `0^a 1^b` or `1^b 0^a` before and after, and the code's local rule is zero
there. -/
private theorem blockCode_finRule_iterate_eq222 {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2)
    (hg : g 0 = 0) (hwinL : ∀ τ : ℤ, g (fun m : Fin L => if τ ≤ (m : ℤ) then 1 else 0) = 0)
    (hwinR : ∀ τ : ℤ, g (fun m : Fin L => if (m : ℤ) < τ then 1 else 0) = 0)
    (hs1 : s e = 1) (hs1' : s r = 1) (hs2 : ∀ i, i < e → s i = 0) (hs3 : ∀ i, r < i → s i = 0)
    (her : e ≤ r) {k : ℕ} (hk : L ≤ k)
    (hnp : NoPair222 e r ((LocalRule.finRule f222 hq222)^[k] s)) :
    FiniteConfiguration.blockCode L g hg
        (LocalRule.finRule f222 hq222 ((LocalRule.finRule f222 hq222)^[k] s)) =
      FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f222 hq222)^[k] s) := by
  obtain ⟨a1, a2, a3, a4⟩ := iterate_shape222 hs1 hs1' hs2 hs3 k
  have hstep := finRule_apply_of_noPair222 hs1 hs1' hs2 hs3 hnp
  ext i
  rw [FiniteConfiguration.blockCode_apply, FiniteConfiguration.blockCode_apply]
  by_cases hA : i ≤ e - k - 1 ∧ e - k - 1 < i + L
  · have w1 : (fun m : Fin L => (LocalRule.finRule f222 hq222)^[k] s (i + (m : ℕ))) =
        fun m : Fin L => if e - k - i ≤ (m : ℤ) then 1 else 0 := by
      funext m
      have hm := m.isLt
      by_cases h : e - k - i ≤ (m : ℤ)
      · simp only [h, ↓reduceIte]
        exact a2 _ (by omega) (by omega)
      · simp only [h, ↓reduceIte]
        exact a1 _ (by omega)
    have w2 : (fun m : Fin L => LocalRule.finRule f222 hq222
        ((LocalRule.finRule f222 hq222)^[k] s) (i + (m : ℕ))) =
        fun m : Fin L => if e - k - 1 - i ≤ (m : ℤ) then 1 else 0 := by
      funext m
      have hm := m.isLt
      rw [hstep]
      by_cases h : e - k - 1 - i ≤ (m : ℤ)
      · by_cases hx : i + (m : ℤ) = e - k - 1
        · rw [ite_eq_left (Or.inl hx), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_left h]
          exact a2 _ (by omega) (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right h]
        exact a1 _ (by omega)
    rw [w1, w2, hwinL, hwinL]
  by_cases hB : i ≤ r + k + 1 ∧ r + k + 1 < i + L
  · have w1 : (fun m : Fin L => (LocalRule.finRule f222 hq222)^[k] s (i + (m : ℕ))) =
        fun m : Fin L => if (m : ℤ) < r + k + 1 - i then 1 else 0 := by
      funext m
      have hm := m.isLt
      by_cases h : (m : ℤ) < r + k + 1 - i
      · simp only [h, ↓reduceIte]
        exact a4 _ (by omega) (by omega)
      · simp only [h, ↓reduceIte]
        exact a3 _ (by omega)
    have w2 : (fun m : Fin L => LocalRule.finRule f222 hq222
        ((LocalRule.finRule f222 hq222)^[k] s) (i + (m : ℕ))) =
        fun m : Fin L => if (m : ℤ) < r + k + 1 + 1 - i then 1 else 0 := by
      funext m
      have hm := m.isLt
      rw [hstep]
      by_cases h : (m : ℤ) < r + k + 1 + 1 - i
      · by_cases hx : i + (m : ℤ) = r + k + 1
        · rw [ite_eq_left (Or.inr hx), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_left h]
          exact a4 _ (by omega) (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right h]
        exact a3 _ (by omega)
    rw [w1, w2, hwinR, hwinR]
  · congr 1
    funext m
    have hm := m.isLt
    rw [hstep, ite_eq_right (by omega)]

/-- A nonzero finite configuration has a set leftmost cell, a set rightmost cell and clear cells
outside them. -/
private theorem exists_endpoints222 (hs : s ≠ 0) :
    ∃ e r : ℤ, e ≤ r ∧ s e = 1 ∧ s r = 1 ∧ (∀ i, i < e → s i = 0) ∧ (∀ i, r < i → s i = 0) := by
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  refine ⟨s.support.min' hne, s.support.max' hne, Finset.min'_le_max' _ hne, ?_, ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · rcases zmod2_zero_or_one_222 (s (s.support.min' hne)) with h | h
    · exact absurd h (Finsupp.mem_support_iff.mp (Finset.min'_mem s.support hne))
    · exact h
  · rcases zmod2_zero_or_one_222 (s (s.support.max' hne)) with h | h
    · exact absurd h (Finsupp.mem_support_iff.mp (Finset.max'_mem s.support hne))
    · exact h
  · by_contra hcon
    exact absurd (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hcon)) (by omega)
  · by_contra hcon
    exact absurd (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hcon)) (by omega)

end Settled

/-- **Table `222` fixes every reading of a conserved code under an injective law**: a sliding block
code of any window, with an injective law, a semiconjugacy from the table's update on the light cone
of any window restricted to the growing part, is unchanged by a step at every state of the fiber.
The code's local rule is zero on every window `0^a 1^b` and `1^b 0^a`, and a nonzero state reaches a
state at which a step changes two cells, the new ends, which only windows of those forms read
([RuleSpace] §2 Proposition 2.6, the merge invariance and the reduction). -/
theorem blockCode_finRule_eq_of_injective_law_f222 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f222 hq222) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCode L g hg (LocalRule.finRule f222 hq222 s) =
      FiniteConfiguration.blockCode L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f222 hq222 n)
  have hwinL := window_left_threshold_eq_zero g
    (window_left_eq_zero_of_merge_f222 n g hg (Nonautonomous.Semiconj.merges_invariant hF hadv hsq))
  have hwinR := window_right_threshold_eq_zero g
    (window_right_eq_zero_of_merge_f222 n g hg
      (Nonautonomous.Semiconj.merges_invariant hF hadv hsq))
  have hs0 : s ≠ 0 := by
    have h := hs.2
    rw [growingPart_f222_eq_ne_zero] at h
    exact h
  obtain ⟨e, r, her, h1, h1', h2, h3⟩ := exists_endpoints222 hs0
  obtain ⟨k, hk, hnp⟩ := exists_noPair222 h1 h1' h2 h3 L
  have hread := blockCode_finRule_iterate_eq222 g hg hwinL hwinR h1 h1' h2 h3 her hk hnp
  have hit : (LocalRule.finRule f222 hq222)^[k] (LocalRule.finRule f222 hq222 s) =
      LocalRule.finRule f222 hq222 ((LocalRule.finRule f222 hq222)^[k] s) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs k 1 (by
    change FiniteConfiguration.blockCode L g hg
        ((LocalRule.finRule f222 hq222)^[k] (LocalRule.finRule f222 hq222 s)) = _
    rw [hit]
    exact hread)

/-- **The law is the identity on the image of the code**: at table `222`, with the hypotheses of
`blockCode_finRule_eq_of_injective_law_f222`, the injective law fixes the code of every state of the
fiber. -/
theorem law_apply_blockCode_eq_of_injective_law_f222 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f222 hq222) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam) :
    F (FiniteConfiguration.blockCode L g hg s) = FiniteConfiguration.blockCode L g hg s :=
  (hsq t s hs).symm.trans (blockCode_finRule_eq_of_injective_law_f222 n g hg hF hsq t s hs)

/-- **The hypotheses hold together**, at table `222` with the code of the pattern `10101`, which is
not zero, and the identity as the law: the local rule sends the zero window to zero, the law is
injective, the code closes the semiconjugacy on the light cone restricted to the growing part, and
the state with one set cell lies in the fiber at time `1`. -/
theorem blockCode_finRule_eq_of_injective_law_f222_nonvacuous (n : ℕ) :
    (∃ w : Fin 5 → ZMod 2, codeF222 w ≠ 0) ∧ codeF222 0 = 0 ∧
      Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f222 hq222) id
        (fun _ => FiniteConfiguration.blockCode 5 codeF222 codeF222_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) ∈ lightCone n 1 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam := by
  refine ⟨⟨fun k => if (k : ℕ) % 2 = 0 then 1 else 0, by decide⟩, codeF222_zero,
    Function.injective_id, fun t s _ => blockCode_finRule_f222 s, ?_, ?_⟩
  · intro i hi
    have h0 : i = 0 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hi) (by simp [Ne.symm hne])
    subst h0
    push_cast
    exact ⟨trivial, by omega⟩
  · rw [growingPart_f222_eq_ne_zero]
    exact Finsupp.single_ne_zero.mpr one_ne_zero

end ECA

module

public import ECA.Pieces
public import ECA.StretchNat
import all ECA.Pieces
import all ECA.StretchNat

/-!
# A certificate by pieces, decided on states held as natural numbers
([RuleSpace] §4)

The decided form of the conditional theorem on pieces (`eventuallyPeriodic_column_of_pieces`). The
data is a list of **backgrounds** `(q, u)`, the configuration whose value at the cell `x` is the
bit `x mod q` of `u`; a list of **cores** `(a, len, w)`, which hold the cells `a, …, a + len - 1`,
the cell `a + m` being the bit `m` of `w`; and a list `(P, D)` of a period and a shift, one per
core. With `c` cores there are `c + 1` backgrounds, the first and the last being the zero
background `(1, 0)`. The **piece** of the core `i` is the background `i` left of `a`, the core on
`[a, a + len)`, and the background `i + 1` from `a + len` on. The **glued state** is the core `i` at
its place, with the background `i + 1` between the core `i` and the core `i + 1`.

## Main results

* `natPiecesCheck` — **the check**, on the number the seed list gives. It decides, with the
  states held as numbers, that for each core the `P` steps of the rule from the piece give the
  piece read `D` cells to the right (on a window, from which the periodic tails carry it to every
  cell), that the backgrounds are wide enough, the speeds fall from left to right, every piece but
  the last moves and the last rests, and that the state of the seed at step `T` is the glued state.
* `eventuallyPeriodic_observedColumn_of_natPiecesCheck` — **the decided theorem**: if the check
  accepts, every observed column of the seed `listSeed seed` at the rule `wolframRule n` is
  eventually periodic. The only hypothesis besides the check is the quiescence of the rule.
* `eventuallyPeriodic_observedColumn_of_natPiecesCheck_nonvacuous` — the check accepts at the rule
  `2` from the single seed, two cores and no steps.
-/

@[expose] public section

namespace ECA

open LocalRule

/-! ## The data and its readings -/

/-- **A background read at a cell**: the background `(q, u)` has at the cell `x` the bit `x mod q`
of `u`. -/
def bgBit (bg : ℕ × ℕ) (x : ℤ) : Bool := bg.2.testBit (x % (bg.1 : ℤ)).toNat

/-- **A piece read at a cell**: the background `bL` left of the first cell `a` of the core
`(a, len, w)`, the bit `x - a` of `w` on the cells `a, …, a + len - 1`, and the background `bR`
from `a + len` on. -/
def pieceBit (bL : ℕ × ℕ) (core : ℤ × ℕ × ℕ) (bR : ℕ × ℕ) (x : ℤ) : Bool :=
  if x < core.1 then bgBit bL x
  else if x < core.1 + (core.2.1 : ℤ) then core.2.2.testBit (x - core.1).toNat
  else bgBit bR x

/-- The background `i` of a list, the zero background `(1, 0)` past its end. -/
def bgAt (bgs : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := bgs.getD i (1, 0)

/-- The core `i` of a list, the empty core at the cell `0` past its end. -/
def coreAt (cores : List (ℤ × ℕ × ℕ)) (i : ℕ) : ℤ × ℕ × ℕ := cores.getD i (0, 0, 0)

/-- The period and the shift `i` of a list, `(1, 0)` past its end. -/
def pdAt (pd : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := pd.getD i (1, 0)

/-- The cell just past the core `i`: its first cell plus its length. -/
def coreEnd (cores : List (ℤ × ℕ × ℕ)) (i : ℕ) : ℤ :=
  (coreAt cores i).1 + ((coreAt cores i).2.1 : ℤ)

/-- **The piece `i` of the data read at a cell**: the background `i` left of the core `i`, the core
`i`, and the background `i + 1` from its end on. -/
def pieceAt (bgs : List (ℕ × ℕ)) (cores : List (ℤ × ℕ × ℕ)) (i : ℕ) : ℤ → Bool :=
  pieceBit (bgAt bgs i) (coreAt cores i) (bgAt bgs (i + 1))

/-- **The glued state read at a cell**, from the piece `j` with `m` pieces after it: the piece `j`
left of the end of its core, and the glued state from the piece `j + 1` from there on. Read from
`j = 0` with `m + 1` the number of cores, it is the cores at their places with the background
`i + 1` between the core `i` and the core `i + 1`. -/
def glueBit (bgs : List (ℕ × ℕ)) (cores : List (ℤ × ℕ × ℕ)) : ℕ → ℕ → ℤ → Bool
  | j, 0 => pieceAt bgs cores j
  | j, m + 1 => fun x =>
      if x < coreEnd cores j then pieceAt bgs cores j x else glueBit bgs cores (j + 1) m x

/-- **A function on the first cells as a number**: the bit `p` of `bitsNat g w` is `g p` for
`p < w`, and the bits from `w` on are clear. -/
def bitsNat (g : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | w + 1 => bitsNat g w ||| (if g w then 2 ^ w else 0)

private theorem bgBit_add_period (bg : ℕ × ℕ) (x : ℤ) : bgBit bg (x + bg.1) = bgBit bg x := by
  simp only [bgBit, Int.add_emod_right]

private theorem pieceBit_of_lt {bL : ℕ × ℕ} {core : ℤ × ℕ × ℕ} {bR : ℕ × ℕ} {x : ℤ}
    (h : x < core.1) :
    pieceBit bL core bR x = bgBit bL x := by
  simp [pieceBit, h]

private theorem pieceBit_of_mem {bL : ℕ × ℕ} {core : ℤ × ℕ × ℕ} {bR : ℕ × ℕ} {x : ℤ}
    (h1 : core.1 ≤ x) (h2 : x < core.1 + (core.2.1 : ℤ)) :
    pieceBit bL core bR x = core.2.2.testBit (x - core.1).toNat := by
  simp [pieceBit, not_lt.mpr h1, h2]

private theorem pieceBit_of_ge {bL : ℕ × ℕ} {core : ℤ × ℕ × ℕ} {bR : ℕ × ℕ} {x : ℤ}
    (h : core.1 + (core.2.1 : ℤ) ≤ x) : pieceBit bL core bR x = bgBit bR x := by
  have h1 : ¬ x < core.1 + (core.2.1 : ℤ) := not_lt.mpr h
  have h2 : ¬ x < core.1 := by omega
  simp [pieceBit, h1, h2]

private theorem glueBit_zero (bgs : List (ℕ × ℕ)) (cores : List (ℤ × ℕ × ℕ)) (j : ℕ) :
    glueBit bgs cores j 0 = pieceAt bgs cores j := rfl

private theorem glueBit_succ_of_lt {bgs : List (ℕ × ℕ)} {cores : List (ℤ × ℕ × ℕ)} {j m : ℕ} {x : ℤ}
    (h : x < coreEnd cores j) : glueBit bgs cores j (m + 1) x = pieceAt bgs cores j x := by
  simp [glueBit, h]

private theorem glueBit_succ_of_ge {bgs : List (ℕ × ℕ)} {cores : List (ℤ × ℕ × ℕ)} {j m : ℕ} {x : ℤ}
    (h : coreEnd cores j ≤ x) : glueBit bgs cores j (m + 1) x = glueBit bgs cores (j + 1) m x := by
  simp [glueBit, not_lt.mpr h]

private theorem testBit_bitsNat (g : ℕ → Bool) (w p : ℕ) :
    (bitsNat g w).testBit p = (decide (p < w) && g p) := by
  induction w with
  | zero => simp [bitsNat]
  | succ w ih =>
    simp only [bitsNat, Nat.testBit_or, ih, testBit_ite_zero, Nat.testBit_two_pow]
    rcases lt_trichotomy p w with h | h | h
    · have h1 : ¬ w = p := by omega
      simp [h, h1, show p < w + 1 by omega]
    · subst h
      simp
    · have h1 : ¬ p < w := by omega
      have h2 : ¬ p < w + 1 := by omega
      have h3 : ¬ w = p := by omega
      simp [h1, h2, h3]

/-! ## The checks -/

/-- **The check of one piece**: the piece with the core `core` between the backgrounds `bL` and
`bR`, cut to the cells from `a - 2 P - D - qL` to `a + len + 2 P + qR` (the window of the move and
`P` cells either side), is run `P` steps of the rule of Wolfram's number `n` on numbers, and its
bits from `P` on, up to `P` before the end of the cut, are compared with the piece read `D` cells
to the right. By the light cone, those are the cells from `a - P - D - qL` to
`a + len + P + qR` of the piece after `P` steps. -/
def natPieceCheck (n : ℕ) (bL : ℕ × ℕ) (core : ℤ × ℕ × ℕ) (bR : ℕ × ℕ) (P D : ℕ) : Bool :=
  let c0 : ℤ := core.1 - 2 * (P : ℤ) - (D : ℤ) - (bL.1 : ℤ)
  let W : ℕ := core.2.1 + 4 * P + D + bL.1 + bR.1 + 1
  let R := natRun n P (bitsNat (fun p => pieceBit bL core bR (c0 + (p : ℤ))) W)
  (List.range (W - 2 * P)).all (fun j =>
    R.testBit (P + j) == pieceBit bL core bR (c0 + (P : ℤ) + (j : ℤ) + (D : ℤ)))

/-- **The check of the state**: the state of the seed list at step `T`, held as the number `N0`
with the offset `off`, has no bit from `W` on, and its bit `p` is the glued state at the cell
`p - off` for every `p < W`. -/
def natStateCheck (n : ℕ) (seed : List (ZMod 2)) (T off W k : ℕ) (bgs : List (ℕ × ℕ))
    (cores : List (ℤ × ℕ × ℕ)) : Bool :=
  let N0 := natRun n T (listNat seed <<< off)
  (N0 >>> W == 0) &&
  (List.range W).all (fun p => N0.testBit p == glueBit bgs cores 0 k ((p : ℤ) - (off : ℤ)))

/-- **A certificate by pieces, decided on states held as numbers.** The data is the list `bgs` of
the backgrounds, the list `cores` of the cores and the list `pd` of the periods and shifts; the
check accepts when there are `c > 0` cores, `c + 1` backgrounds of positive length, the first and
the last the zero background, and `c` pairs `(P, D)`, and when
(a) for each core, with `0 < P` and `D ≤ P`, `natPieceCheck` accepts;
(b) the end of the core `i` plus `P i + P (i + 1) + D i + 1` is at most the first cell of the core
`i + 1`;
(c) `D (i + 1) * P i ≤ D i * P (i + 1)`, `0 < D i` for every core but the last, and `D = 0` at the
last;
(d) `natStateCheck` accepts: the state of the seed at step `T`, computed with `natRun` on the number
of the seed at the offset `max T (-a)` for `a` the first cell of the first core, is the glued
state. -/
def natPiecesCheck (n : ℕ) (seed : List (ZMod 2)) (T : ℕ) (bgs : List (ℕ × ℕ))
    (cores : List (ℤ × ℕ × ℕ)) (pd : List (ℕ × ℕ)) : Bool :=
  let c := cores.length
  let off : ℕ := max T (-(coreAt cores 0).1).toNat
  let W : ℕ := (coreEnd cores (c - 1) + (off : ℤ)).toNat
  decide (0 < c) && decide (bgs.length = c + 1) && decide (pd.length = c) &&
  decide (bgAt bgs 0 = (1, 0)) && decide (bgAt bgs c = (1, 0)) &&
  (List.range (c + 1)).all (fun i => decide (0 < (bgAt bgs i).1)) &&
  (List.range c).all (fun i =>
    decide (0 < (pdAt pd i).1) && decide ((pdAt pd i).2 ≤ (pdAt pd i).1) &&
    natPieceCheck n (bgAt bgs i) (coreAt cores i) (bgAt bgs (i + 1)) (pdAt pd i).1
      (pdAt pd i).2) &&
  (List.range (c - 1)).all (fun i =>
    decide (coreEnd cores i + ((pdAt pd i).1 : ℤ) + ((pdAt pd (i + 1)).1 : ℤ) +
        ((pdAt pd i).2 : ℤ) + 1 ≤ (coreAt cores (i + 1)).1) &&
    decide ((pdAt pd (i + 1)).2 * (pdAt pd i).1 ≤ (pdAt pd i).2 * (pdAt pd (i + 1)).1) &&
    decide (0 < (pdAt pd i).2)) &&
  decide ((pdAt pd (c - 1)).2 = 0) &&
  natStateCheck n seed T off W (c - 1) bgs cores

/-! ## One piece moves -/

private theorem cellZ_natRun_window (n : ℕ) (hq : wolframRule n 0 0 0 = 0) (N W : ℕ)
    (u : Configuration) (hN : ∀ y : ℤ, 0 ≤ y → y < W → cellZ 0 N y = u y) :
    ∀ t : ℕ, ∀ y : ℤ, (t : ℤ) ≤ y → y + t < W →
      cellZ 0 (natRun n t N) y = (LocalRuleColumns.step (wolframRule n))^[t] u y := by
  have h0 := testBit_zero_of_quiescent n hq
  intro t
  induction t with
  | zero =>
    intro y h1 h2
    simpa [natRun] using hN y (by simpa using h1) (by simpa using h2)
  | succ t ih =>
    intro y h1 h2
    rw [natRun_succ, Function.iterate_succ_apply']
    change _ = wolframRule n _ _ _
    simp only [cellZ, cellBit_natStep n _ 0 y h0 (by push_cast at h1 ⊢; omega)]
    have ih1 := ih (y - 1) (by push_cast at h1 ⊢; omega) (by push_cast at h2 ⊢; omega)
    have ih2 := ih y (by push_cast at h1 ⊢; omega) (by push_cast at h2 ⊢; omega)
    have ih3 := ih (y + 1) (by push_cast at h1 ⊢; omega) (by push_cast at h2 ⊢; omega)
    rw [← ih1, ← ih2, ← ih3]
    exact (wolframRule_boolZ n _ _ _).symm

private theorem natPieceCheck_window (n : ℕ) (hq : wolframRule n 0 0 0 = 0) (bL : ℕ × ℕ)
    (core : ℤ × ℕ × ℕ) (bR : ℕ × ℕ) (P D : ℕ) (h : natPieceCheck n bL core bR P D = true)
    (x : ℤ) (hx1 : core.1 - P - D - bL.1 ≤ x) (hx2 : x ≤ core.1 + core.2.1 + P + bR.1) :
    (LocalRuleColumns.step (wolframRule n))^[P] (fun z => boolZ (pieceBit bL core bR z)) x =
      boolZ (pieceBit bL core bR (x + D)) := by
  have h0 := testBit_zero_of_quiescent n hq
  simp only [natPieceCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  set c0 : ℤ := core.1 - 2 * (P : ℤ) - (D : ℤ) - (bL.1 : ℤ) with hc0
  set W : ℕ := core.2.1 + 4 * P + D + bL.1 + bR.1 + 1 with hW
  set g : ℕ → Bool := fun p => pieceBit bL core bR (c0 + (p : ℤ)) with hg
  have hj := h (x - (c0 + P)).toNat (by omega)
  have hM : ∀ y : ℤ, 0 ≤ y → y < W →
      cellZ 0 (bitsNat g W) y = (fun y => boolZ (pieceBit bL core bR (y + c0))) y := by
    intro y hy0 hyW
    have e : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
    have e1 : decide (0 ≤ y + ((0 : ℕ) : ℤ)) = true := by simp [hy0]
    have e2 : decide (y.toNat < W) = true := by simp; omega
    simp only [cellZ, cellBit, Nat.cast_zero, add_zero, testBit_bitsNat, hg, e, e2,
      Bool.true_and] at e1 ⊢
    simp [hy0, add_comm]
  have hrun := cellZ_natRun_window n hq (bitsNat g W) W
    (fun y => boolZ (pieceBit bL core bR (y + c0))) hM P (x - c0) (by omega) (by omega)
  have hs : (LocalRuleColumns.step (wolframRule n))^[P]
      (fun y => boolZ (pieceBit bL core bR (y + c0))) (x - c0) =
      (LocalRuleColumns.step (wolframRule n))^[P] (fun z => boolZ (pieceBit bL core bR z)) x := by
    have := iterate_step_shift (wolframRule n) (fun z => boolZ (pieceBit bL core bR z)) c0 P
      (x - c0)
    rw [sub_add_cancel] at this
    exact this
  have e1 : (x - c0).toNat = P + (x - (c0 + P)).toNat := by omega
  have e2 : c0 + (P : ℤ) + ((x - (c0 + P)).toNat : ℤ) + (D : ℤ) = x + D := by omega
  have hnn : 0 ≤ x - c0 := by omega
  have e3 : cellZ 0 (natRun n P (bitsNat g W)) (x - c0) =
      boolZ (pieceBit bL core bR (x + D)) := by
    simp only [cellZ, cellBit, Nat.cast_zero, add_zero, hnn, decide_true, Bool.true_and, e1, hj,
      e2]
  rw [← hs, ← hrun, e3]

/-- **A window and two periodic tails give every cell**: if `P` steps move a configuration `E` by
`D` cells to the left on a window, and `E` is a periodic background left of `a` and another right
of `b`, the move holds at every cell. -/
private theorem iterate_piece_move (f : LocalRule) (E VL VR : Configuration) (a b : ℤ)
    (P D qL qR : ℕ) (hab : a ≤ b) (hqL : 0 < qL) (hqR : 0 < qR)
    (hVL : ∀ x, VL (x + qL) = VL x) (hVR : ∀ x, VR (x + qR) = VR x)
    (hEL : ∀ x, x < a → E x = VL x) (hER : ∀ x, b ≤ x → E x = VR x)
    (hwin : ∀ x, a - P - D - qL ≤ x → x ≤ b + P + qR →
      (LocalRuleColumns.step f)^[P] E x = E (x + D)) :
    ∀ x, (LocalRuleColumns.step f)^[P] E x = E (x + D) := by
  have hL1 : ∀ x : ℤ, x + qL < a - P →
      (LocalRuleColumns.step f)^[P] E (x + qL) = (LocalRuleColumns.step f)^[P] E x := by
    intro x hx
    have e1 : (LocalRuleColumns.step f)^[P] E (x + qL) =
        (LocalRuleColumns.step f)^[P] VL (x + qL) :=
      iterate_step_congr f E VL P _ (fun y _ h2 => hEL y (by omega))
    have e2 : (LocalRuleColumns.step f)^[P] E x = (LocalRuleColumns.step f)^[P] VL x :=
      iterate_step_congr f E VL P x (fun y _ h2 => hEL y (by omega))
    rw [e1, e2]
    simpa using iterate_periodic f VL qL hVL P 1 x
  have hL2 : ∀ x : ℤ, x + D + qL < a → E (x + qL + D) = E (x + D) := by
    intro x hx
    rw [hEL _ (by omega), hEL _ (by omega), show x + (qL : ℤ) + D = (x + D) + qL by ring, hVL]
  have hR1 : ∀ x : ℤ, b + P ≤ x - qR →
      (LocalRuleColumns.step f)^[P] E x = (LocalRuleColumns.step f)^[P] E (x - qR) := by
    intro x hx
    have e1 : (LocalRuleColumns.step f)^[P] E x = (LocalRuleColumns.step f)^[P] VR x :=
      iterate_step_congr f E VR P x (fun y h1 _ => hER y (by omega))
    have e2 : (LocalRuleColumns.step f)^[P] E (x - qR) =
        (LocalRuleColumns.step f)^[P] VR (x - qR) :=
      iterate_step_congr f E VR P _ (fun y h1 _ => hER y (by omega))
    rw [e1, e2]
    have := iterate_periodic f VR qR hVR P 1 (x - qR)
    rw [Nat.cast_one, one_mul, sub_add_cancel] at this
    exact this
  have hR2 : ∀ x : ℤ, b ≤ x - qR + D → E (x + D) = E (x - qR + D) := by
    intro x hx
    rw [hER _ (by omega), hER _ hx, ← hVR (x - qR + D), show x - (qR : ℤ) + D + qR = x + D by ring]
  have hleft : ∀ N : ℕ, ∀ x : ℤ, x ≤ b + P + qR → a - P - D - qL - x ≤ N →
      (LocalRuleColumns.step f)^[P] E x = E (x + D) := by
    intro N
    induction N with
    | zero => intro x h1 h2; exact hwin x (by omega) h1
    | succ N ih =>
      intro x h1 h2
      by_cases hx : a - P - D - qL ≤ x
      · exact hwin x hx h1
      · have h3 := ih (x + qL) (by omega) (by omega)
        rw [← hL1 x (by omega), h3, hL2 x (by omega)]
  have hall : ∀ N : ℕ, ∀ x : ℤ, x - (b + P + qR) ≤ N →
      (LocalRuleColumns.step f)^[P] E x = E (x + D) := by
    intro N
    induction N with
    | zero => intro x h1; exact hleft (a - P - D - qL - x).toNat x (by omega) (by omega)
    | succ N ih =>
      intro x h1
      by_cases hx : x ≤ b + P + qR
      · exact hleft (a - P - D - qL - x).toNat x hx (by omega)
      · have h3 := ih (x - qR) (by omega)
        rw [hR1 x (by omega), h3, hR2 x (by omega)]
  intro x
  exact hall (x - (b + P + qR)).toNat x (by omega)

private theorem natPieceCheck_moves (n : ℕ) (hq : wolframRule n 0 0 0 = 0) (bL : ℕ × ℕ)
    (core : ℤ × ℕ × ℕ) (bR : ℕ × ℕ) (P D : ℕ) (hqL : 0 < bL.1) (hqR : 0 < bR.1)
    (h : natPieceCheck n bL core bR P D = true) :
    ∀ x, (LocalRuleColumns.step (wolframRule n))^[P] (fun z => boolZ (pieceBit bL core bR z)) x =
      boolZ (pieceBit bL core bR (x + D)) :=
  iterate_piece_move (wolframRule n) (fun z => boolZ (pieceBit bL core bR z))
    (fun z => boolZ (bgBit bL z)) (fun z => boolZ (bgBit bR z)) core.1
    (core.1 + (core.2.1 : ℤ)) P D bL.1 bR.1 (by omega) hqL hqR
    (fun x => by simp only [bgBit_add_period]) (fun x => by simp only [bgBit_add_period])
    (fun x hx => by simp only [pieceBit_of_lt hx])
    (fun x hx => by simp only [pieceBit_of_ge hx])
    (fun x h1 h2 => natPieceCheck_window n hq bL core bR P D h x (by omega) (by omega))

/-! ## The glued state -/

private theorem glueBit_eq (bgs : List (ℕ × ℕ)) (cores : List (ℤ × ℕ × ℕ)) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → coreEnd cores i ≤ coreEnd cores j) :
    ∀ m j, j + m ≤ k → ∀ i x, j ≤ i → i ≤ j + m →
      (i = j ∨ coreEnd cores (i - 1) ≤ x) → (i = j + m ∨ x < coreEnd cores i) →
      glueBit bgs cores j m x = pieceAt bgs cores i x := by
  intro m
  induction m with
  | zero =>
    intro j hjk i x h1 h2 _ _
    obtain rfl : i = j := by omega
    rfl
  | succ m ih =>
    intro j hjk i x h1 h2 h3 h4
    by_cases hx : x < coreEnd cores j
    · rw [glueBit_succ_of_lt hx]
      have : i = j := by
        by_contra hne
        rcases h3 with h3 | h3
        · exact hne h3
        · have := hmono j (i - 1) (by omega) (by omega)
          omega
      rw [this]
    · rw [glueBit_succ_of_ge (not_lt.mp hx)]
      have hij : j + 1 ≤ i := by
        by_contra hlt
        have : i = j := by omega
        rcases h4 with h4 | h4
        · omega
        · subst this; exact hx h4
      refine ih (j + 1) (by omega) i x hij (by omega) ?_ ?_
      · rcases h3 with h3 | h3
        · omega
        · exact Or.inr h3
      · rcases h4 with h4 | h4
        · exact Or.inl (by omega)
        · exact Or.inr h4

private theorem glueBit_of_lt_first (bgs : List (ℕ × ℕ)) (cores : List (ℤ × ℕ × ℕ)) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → coreEnd cores i ≤ coreEnd cores j)
    (hb0 : bgAt bgs 0 = (1, 0)) (x : ℤ) (hx : x < (coreAt cores 0).1) :
    glueBit bgs cores 0 k x = false := by
  have h1 : x < coreEnd cores 0 := by unfold coreEnd; omega
  rw [glueBit_eq bgs cores k hmono k 0 (by omega) 0 x le_rfl (by omega) (Or.inl rfl) (Or.inr h1),
    pieceAt, pieceBit_of_lt hx, hb0]
  simp [bgBit]

private theorem glueBit_of_ge_last (bgs : List (ℕ × ℕ)) (cores : List (ℤ × ℕ × ℕ)) (k : ℕ)
    (hmono : ∀ i j, i ≤ j → j ≤ k → coreEnd cores i ≤ coreEnd cores j)
    (hbk : bgAt bgs (k + 1) = (1, 0)) (x : ℤ) (hx : coreEnd cores k ≤ x) :
    glueBit bgs cores 0 k x = false := by
  have h1 : k = 0 ∨ coreEnd cores (k - 1) ≤ x := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Or.inl hk
    · exact Or.inr (le_trans (hmono (k - 1) k (by omega) le_rfl) hx)
  rw [glueBit_eq bgs cores k hmono k 0 (by omega) k x (Nat.zero_le k) (by omega) h1
    (Or.inl (by omega)), pieceAt, pieceBit_of_ge hx, hbk]
  simp [bgBit]

/-! ## The state of the seed -/

private theorem natStateCheck_cells (n : ℕ) (hq : wolframRule n 0 0 0 = 0)
    (seed : List (ZMod 2)) (T off W k : ℕ) (bgs : List (ℕ × ℕ)) (cores : List (ℤ × ℕ × ℕ))
    (hT : T ≤ off)
    (hleft : ∀ x : ℤ, x + off < 0 → glueBit bgs cores 0 k x = false)
    (hright : ∀ x : ℤ, (W : ℤ) ≤ x + off → glueBit bgs cores 0 k x = false)
    (h : natStateCheck n seed T off W k bgs cores = true) (x : ℤ) :
    (LocalRuleColumns.step (wolframRule n))^[T] ⇑(listSeed seed) x =
      boolZ (glueBit bgs cores 0 k x) := by
  simp only [natStateCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  have e := cellZ_natRun n hq seed off T hT x
  rw [coe_finRule_iterate] at e
  rw [← e]
  simp only [cellZ]
  congr 1
  by_cases hx0 : 0 ≤ x + off
  · by_cases hxW : x + off < W
    · have h3 := h2 (x + off).toNat (by omega)
      have h4 : (((x + off).toNat : ℕ) : ℤ) - off = x := by omega
      rw [h4] at h3
      simp [cellBit, hx0, h3]
    · rw [hright x (by omega)]
      have h3 : (natRun n T (listNat seed <<< off)).testBit (x + off).toNat = false := by
        have h5 := congrArg (fun m => m.testBit ((x + off).toNat - W)) h1
        simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at h5
        rw [show W + ((x + off).toNat - W) = (x + off).toNat by omega] at h5
        exact h5
      simp [cellBit, hx0, h3]
  · rw [hleft x (by omega)]
    simp [cellBit, hx0]

/-! ## The decided theorem -/

theorem eventuallyPeriodic_observedColumn_of_natPiecesCheck (n : ℕ)
    (hq : wolframRule n 0 0 0 = 0) (seed : List (ZMod 2)) (T : ℕ) (bgs : List (ℕ × ℕ))
    (cores : List (ℤ × ℕ × ℕ)) (pd : List (ℕ × ℕ))
    (h : natPiecesCheck n seed T bgs cores pd = true) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule n) hq) (listSeed seed) i) := by
  obtain ⟨k, hk⟩ : ∃ k, cores.length = k + 1 := by
    rcases Nat.eq_zero_or_pos cores.length with h0 | h0
    · simp [natPiecesCheck, h0] at h
    · exact ⟨cores.length - 1, by omega⟩
  simp only [natPiecesCheck, hk, Nat.add_sub_cancel, Bool.and_assoc, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨_, hbl, hpl, hb0, hbk, hbpos, hpiece, hgapv, hrest, hstate⟩ := h
  have hstep : ∀ x < k, coreEnd cores x < coreEnd cores (x + 1) := by
    intro x hx
    obtain ⟨h1, _, _⟩ := hgapv x hx
    have h2 : (coreAt cores (x + 1)).1 ≤ coreEnd cores (x + 1) := by unfold coreEnd; omega
    omega
  have hmono : ∀ i j, i ≤ j → j ≤ k → coreEnd cores i ≤ coreEnd cores j := by
    have hm : ∀ m i, i + m ≤ k → coreEnd cores i ≤ coreEnd cores (i + m) := by
      intro m
      induction m with
      | zero => intro i _; exact le_rfl
      | succ m ih =>
        intro i hi
        have h1 := ih i (by omega)
        have h2 := hstep (i + m) (by omega)
        exact le_trans h1 (le_of_lt h2)
    intro i j hij hjk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hm m i hjk
  set off : ℕ := max T (-(coreAt cores 0).1).toNat with hoff
  set W : ℕ := (coreEnd cores k + (off : ℤ)).toNat with hW
  set s : Configuration := (LocalRuleColumns.step (wolframRule n))^[T] ⇑(listSeed seed) with hsdef
  have hoff1 : (-(coreAt cores 0).1).toNat ≤ off := le_max_right _ _
  have hsx : ∀ x, s x = boolZ (glueBit bgs cores 0 k x) :=
    natStateCheck_cells n hq seed T off W k bgs cores (le_max_left _ _)
      (fun x hx => glueBit_of_lt_first bgs cores k hmono hb0 x (by omega))
      (fun x hx => glueBit_of_ge_last bgs cores k hmono hbk x (by omega)) hstate
  have hcol : DrivenColumns.EventuallyPeriodic
      (LocalRuleColumns.column (wolframRule n) s i) := by
    refine eventuallyPeriodic_column_of_pieces (wolframRule n) k
      (fun m x => boolZ (pieceAt bgs cores m x))
      (fun m x => boolZ (bgBit (bgAt bgs (m + 1)) x))
      (fun m => (coreAt cores m).1) (fun m => coreEnd cores m)
      (fun m => (pdAt pd m).1) (fun m => (pdAt pd m).2) (fun m => (bgAt bgs (m + 1)).1) s
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
    · exact fun m hm => (hpiece m (by omega)).1
    · exact fun m hm => (hpiece m (by omega)).2.1
    · exact fun m _ => by unfold coreEnd; omega
    · exact fun m hm x => natPieceCheck_moves n hq (bgAt bgs m) (coreAt cores m)
        (bgAt bgs (m + 1)) (pdAt pd m).1 (pdAt pd m).2 (hbpos m (by omega))
        (hbpos (m + 1) (by omega)) (hpiece m (by omega)).2.2 x
    · exact fun m hm => hbpos (m + 1) (by omega)
    · exact fun m hm x => by rw [bgBit_add_period]
    · exact fun m hm x hx => by simp only [pieceAt, pieceBit_of_ge hx]
    · exact fun m hm x hx => by simp only [pieceAt, pieceBit_of_lt hx]
    · exact fun m hm => (hgapv m hm).1
    · exact fun m hm => (hgapv m hm).2.1
    · exact fun m hm => (hgapv m hm).2.2
    · exact hrest
    · intro m hm x h1 h2
      rw [hsx]
      congr 1
      exact glueBit_eq bgs cores k hmono k 0 (by omega) m x (Nat.zero_le _) (by omega) h1
        (by rwa [Nat.zero_add])
  rw [observedColumn_finRule_eq_column]
  obtain ⟨Pp, N, hPp, hper⟩ := hcol
  refine ⟨Pp, N + T, hPp, fun u hu => ?_⟩
  obtain ⟨v, rfl⟩ : ∃ v, u = v + T := ⟨u - T, by omega⟩
  have e1 : ∀ v, LocalRuleColumns.column (wolframRule n) ⇑(listSeed seed) i (v + T) =
      LocalRuleColumns.column (wolframRule n) s i v := by
    intro v
    simp only [LocalRuleColumns.column]
    rw [Function.iterate_add_apply]
  rw [show v + T + Pp = (v + Pp) + T by ring, e1, e1]
  exact hper v (by omega)

/-! ## An instance -/

/-- **The check accepts at an instance**: the rule of Wolfram's number `2`, under which a single
cell moves one cell to the left at each step, from the single seed at step `0`, with the cores
`(0, 1, 1)`, the single cell, and `(5, 0, 0)`, the empty one, the three backgrounds the zero
background, and the pairs `(1, 1)` and `(1, 0)`. The rule is quiescent, so the decided theorem
applies there. -/
theorem eventuallyPeriodic_observedColumn_of_natPiecesCheck_nonvacuous :
    wolframRule 2 0 0 0 = 0 ∧
      natPiecesCheck 2 [1] 0 [(1, 0), (1, 0), (1, 0)] [(0, 1, 1), (5, 0, 0)] [(1, 1), (1, 0)] =
        true :=
  ⟨by decide, by decide +kernel⟩

end ECA

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_of_natPiecesCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_of_natPiecesCheck

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_of_natPiecesCheck_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_of_natPiecesCheck_nonvacuous

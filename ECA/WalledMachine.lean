module

public import ECA.MachineRule

/-!
# A rule of radius one that grows exactly when a Turing machine halts ([RuleSpace] §3)

For a Turing machine `M` of Mathlib's `Turing.TM0` model and an input word `l`, this module defines
a quiescent local rule of radius one whose set of finite configurations of unbounded support
diameter is nonempty exactly when `M` halts on `l`.

A state of a cell is blank (quiescent) or a symbol and a mark. A symbol is a left wall, a right
wall, or a tape symbol of `M` with a flag marking the origin cell. A mark says that the head is to
the right (`headRight`) or to the left (`headLeft`), or is a head itself: `run q` runs `M` in the
state `q`, `rewind` goes back to the left wall once `M` has halted, `sweep` blanks the tape up to
the origin, `write k` writes the input word again, and `back` returns to the origin. A head acts on
the symbol under it: it is spent, or it writes a symbol and stays or moves, or, being `write` at the
right wall with the whole word written, it pushes the wall one cell to the right. A spent head
leaves the mark `headRight`, a head enters a cell only from the side the cell's mark names, no cell
ever becomes blank, and a blank cell becomes nonblank only by a push. So a segment between two walls
restarts its machine each time it has halted, one cell longer, and grows only when `M` halts on `l`.

K. Culik II and S. Yu, *Undecidability of CA classification schemes*, Complex Systems 2 (1988),
177–190, decide related classes undecidable by segments that run a machine. The construction here
is different: a segment restarts its machine and grows only when the machine halts.

## Main definitions

* `WallSymbol`, `WallHead`, `WallMark`, `WalledCell`: the states.
* `WallAct`, `WalledCell.act`: what a head does on a symbol.
* `WalledCell.walledTable`, `RadiusRule.ofWalled`: the rule of radius one of a machine and a word.
* `walledStart`: the word of a segment with the input written and the head at the origin.

## Main results

* `RadiusRule.quiescent_ofWalled`: the rule is quiescent.
* `RadiusRule.exists_walledStart_mem_growingPart`: if `M` halts on `l`, a segment grows.
* `RadiusRule.growingPart_ofWalled_nonempty_iff`: some finite configuration grows exactly when `M`
  halts on `l`.
* `RadiusRule.growingPart_ofWalled_both`: both cases occur.
-/

@[expose] public section

namespace ECA

open Turing

variable {Γ Λ : Type*}

/-! ### The states -/

/-- A symbol: a left wall, a right wall, or a tape symbol with the flag of the origin cell. -/
def WallSymbol (Γ : Type*) := Bool ⊕ (Γ × Bool)

/-- A head: running the machine in a state, rewinding, sweeping, writing the word, or going back. -/
def WallHead (Λ : Type*) := Λ ⊕ (ℕ ⊕ Option Bool)

/-- A mark: on which side the head is, or a head. -/
def WallMark (Λ : Type*) := Bool ⊕ WallHead Λ

/-- A state of a cell: blank (`none`, the quiescent state) or a symbol and a mark. -/
def WalledCell (Γ Λ : Type*) := Option (WallSymbol Γ × WallMark Λ)

/-- What a head does on a symbol: it is spent, it writes a symbol and stays or moves as a new head,
or it pushes the wall. -/
def WallAct (Γ Λ : Type*) := Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))

instance : Zero (WalledCell Γ Λ) := ⟨(none : Option (WallSymbol Γ × WallMark Λ))⟩

instance [Primcodable Γ] : Primcodable (WallSymbol Γ) :=
  inferInstanceAs (Primcodable (Bool ⊕ (Γ × Bool)))

instance [Primcodable Λ] : Primcodable (WallHead Λ) :=
  inferInstanceAs (Primcodable (Λ ⊕ (ℕ ⊕ Option Bool)))

instance [Primcodable Λ] : Primcodable (WallMark Λ) :=
  inferInstanceAs (Primcodable (Bool ⊕ WallHead Λ))

instance [Primcodable Γ] [Primcodable Λ] : Primcodable (WalledCell Γ Λ) :=
  inferInstanceAs (Primcodable (Option (WallSymbol Γ × WallMark Λ)))

instance [Primcodable Γ] [Primcodable Λ] : Primcodable (WallAct Γ Λ) :=
  inferInstanceAs (Primcodable (Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))))

instance [Finite Γ] : Finite (WallSymbol Γ) := inferInstanceAs (Finite (Bool ⊕ (Γ × Bool)))

/-- The left wall. -/
@[match_pattern] def WallSymbol.left : WallSymbol Γ := (.inl false : Bool ⊕ (Γ × Bool))

/-- The right wall. -/
@[match_pattern] def WallSymbol.right : WallSymbol Γ := (.inl true : Bool ⊕ (Γ × Bool))

/-- A tape symbol `s`; `o = true` marks the origin cell. -/
@[match_pattern] def WallSymbol.tape (s : Γ) (o : Bool) : WallSymbol Γ :=
  (.inr (s, o) : Bool ⊕ (Γ × Bool))

/-- The machine running in the state `q`. -/
@[match_pattern] def WallHead.run (q : Λ) : WallHead Λ := (.inl q : Λ ⊕ (ℕ ⊕ Option Bool))

/-- Writing the word, `k` letters of it behind. -/
@[match_pattern] def WallHead.write (k : ℕ) : WallHead Λ :=
  (.inr (.inl k) : Λ ⊕ (ℕ ⊕ Option Bool))

/-- Blanking the tape up to the origin. -/
@[match_pattern] def WallHead.sweep : WallHead Λ := (.inr (.inr none) : Λ ⊕ (ℕ ⊕ Option Bool))

/-- Going to the left wall after the machine has halted. -/
@[match_pattern] def WallHead.rewind : WallHead Λ :=
  (.inr (.inr (some false)) : Λ ⊕ (ℕ ⊕ Option Bool))

/-- Returning to the origin after the push. -/
@[match_pattern] def WallHead.back : WallHead Λ :=
  (.inr (.inr (some true)) : Λ ⊕ (ℕ ⊕ Option Bool))

/-- The head is to the right. -/
@[match_pattern] def WallMark.headRight : WallMark Λ := (.inl true : Bool ⊕ WallHead Λ)

/-- The head is to the left. -/
@[match_pattern] def WallMark.headLeft : WallMark Λ := (.inl false : Bool ⊕ WallHead Λ)

/-- A head on the cell. -/
@[match_pattern] def WallMark.head (h : WallHead Λ) : WallMark Λ := (.inr h : Bool ⊕ WallHead Λ)

/-- A nonblank cell. -/
@[match_pattern] def WalledCell.cell (s : WallSymbol Γ) (m : WallMark Λ) : WalledCell Γ Λ :=
  (some (s, m) : Option (WallSymbol Γ × WallMark Λ))

/-- The head is spent. -/
@[match_pattern] def WallAct.spent : WallAct Γ Λ :=
  (none : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))

/-- The head pushes the wall. -/
@[match_pattern] def WallAct.push : WallAct Γ Λ :=
  (some none : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))

/-- The head writes `s` and stays as `h`. -/
@[match_pattern] def WallAct.stay (s : WallSymbol Γ) (h : WallHead Λ) : WallAct Γ Λ :=
  (some (some (none, s, h)) : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))

/-- The head writes `s` and moves left as `h`. -/
@[match_pattern] def WallAct.moveLeft (s : WallSymbol Γ) (h : WallHead Λ) : WallAct Γ Λ :=
  (some (some (some false, s, h)) : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))

/-- The head writes `s` and moves right as `h`. -/
@[match_pattern] def WallAct.moveRight (s : WallSymbol Γ) (h : WallHead Λ) : WallAct Γ Λ :=
  (some (some (some true, s, h)) : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))

/-! ### The rule -/

section Rule

variable [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (l : List Γ)

/-- **What the head `h` on the symbol `s` does**, for the machine `M` and the word `l`. -/
def WalledCell.act (h : WallHead Λ) (s : WallSymbol Γ) : WallAct Γ Λ :=
  match h, s with
  | .run q, .tape a o =>
    match M q a with
    | some (q', .write a') => .stay (.tape a' o) (.run q')
    | some (q', .move .left) => .moveLeft (.tape a o) (.run q')
    | some (q', .move .right) => .moveRight (.tape a o) (.run q')
    | none => .moveLeft (.tape a o) .rewind
  | .run _, _ => .spent
  | .rewind, .tape a o => .moveLeft (.tape a o) .rewind
  | .rewind, .left => .moveRight .left .sweep
  | .rewind, .right => .spent
  | .sweep, .tape _ false => .moveRight (.tape default false) .sweep
  | .sweep, .tape _ true => .moveRight (.tape l.headI true) (.write (min 1 l.length))
  | .sweep, _ => .spent
  | .write k, .tape _ false =>
    .moveRight (.tape (l.getD k default) false) (.write (min (k + 1) l.length))
  | .write _, .tape _ true => .spent
  | .write _, .left => .spent
  | .write k, .right => if k = l.length then .push else .spent
  | .back, .right => .moveLeft .right .back
  | .back, .tape a false => .moveLeft (.tape a false) .back
  | .back, .tape a true => .stay (.tape a true) (.run default)
  | .back, .left => .spent

/-- What the head carried by a cell does; a cell with no head counts as a spent one. -/
def WalledCell.actOf (c : WalledCell Γ Λ) : WallAct Γ Λ :=
  match c with
  | .cell s (.head h) => WalledCell.act M l h s
  | _ => .spent

/-- The side mark of a cell: `true` for `headRight`, `false` for `headLeft`, `none` for a blank
cell or a head. -/
def WalledCell.side (c : WalledCell Γ Λ) : Option Bool :=
  match c with
  | .cell _ .headRight => some true
  | .cell _ .headLeft => some false
  | _ => none

/-- Whether a cell is blank. -/
def WalledCell.isBlank (c : WalledCell Γ Λ) : Bool :=
  Option.isNone (α := WallSymbol Γ × WallMark Λ) c

/-- **The table of the rule** on the window `(a, c, b)` of the cells `x - 1, x, x + 1`. -/
def WalledCell.walledTable (a c b : WalledCell Γ Λ) : WalledCell Γ Λ :=
  match c with
  | none =>
    match WalledCell.actOf M l a with
    | .push => .cell .right (.head .back)
    | _ => 0
  | .cell s .headLeft =>
    match WalledCell.actOf M l a with
    | .moveRight _ h => .cell s (.head h)
    | _ => .cell s .headLeft
  | .cell s .headRight =>
    match WalledCell.actOf M l b with
    | .moveLeft _ h => .cell s (.head h)
    | _ => .cell s .headRight
  | .cell s (.head h) =>
    match WalledCell.act M l h s with
    | .spent => .cell s .headRight
    | .stay s' h' => .cell s' (.head h')
    | .moveRight s' _ =>
      if b.side = some false then .cell s' .headRight else .cell s .headRight
    | .push => if b.isBlank then .cell (.tape default false) .headRight else .cell s .headRight
    | .moveLeft s' _ =>
      if a.side = some true then .cell s' .headLeft else .cell s .headRight

/-- **The rule of radius one of the machine `M` and the word `l`**. -/
def RadiusRule.ofWalled : RadiusRule 1 (WalledCell Γ Λ) :=
  fun w => WalledCell.walledTable M l (w 0) (w 1) (w 2)

/-- The rule is quiescent. -/
theorem RadiusRule.quiescent_ofWalled : (RadiusRule.ofWalled M l).Quiescent := rfl

end Rule

/-- **The start word**: the left wall, `a` blank cells, the word `l` with the head on its first
cell, `b` blank cells and the right wall. -/
def walledStart [Inhabited Γ] [Inhabited Λ] (l : List Γ) (a b : ℕ) : List (WalledCell Γ Λ) :=
  .cell .left .headRight ::
    (List.replicate a (.cell (.tape default false) .headRight) ++
      (.cell (.tape l.headI true) (.head (.run default)) ::
        (l.tail.map (fun s => .cell (.tape s false) .headLeft) ++
          (List.replicate b (.cell (.tape default false) .headLeft) ++
            [.cell .right .headLeft]))))

namespace RadiusRule

variable [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (l : List Γ)

open WalledCell

/-! ### The global map on functions -/

/-- One step of the rule on a configuration given as a function of the cell. -/
private def wstep (u : ℤ → WalledCell Γ Λ) (x : ℤ) : WalledCell Γ Λ :=
  walledTable M l (u (x - 1)) (u x) (u (x + 1))

private theorem coe_finMap_ofWalled (u : ℤ →₀ WalledCell Γ Λ) :
    ⇑((ofWalled M l).finMap (quiescent_ofWalled M l) u) = wstep M l u := by
  funext x
  have h : ∀ a b : ℤ, a = b → u a = u b := fun _ _ e => congrArg u e
  rw [finMap_apply]
  change walledTable M l (u (x - (1 : ℕ) + 0)) (u (x - (1 : ℕ) + 1)) (u (x - (1 : ℕ) + 2)) = _
  rw [h (x - (1 : ℕ) + 0) (x - 1) (by simp), h (x - (1 : ℕ) + 1) x (by simp),
    h (x - (1 : ℕ) + 2) (x + 1) (by push_cast; ring)]
  rfl

private theorem coe_iterate_ofWalled (u : ℤ →₀ WalledCell Γ Λ) (t : ℕ) :
    ⇑(((ofWalled M l).finMap (quiescent_ofWalled M l))^[t] u) = (wstep M l)^[t] u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_finMap_ofWalled, ih]

/-! ### The table by cases -/

omit [Inhabited Γ] [Inhabited Λ] in
private theorem cell_ne_zero (s : WallSymbol Γ) (m : WallMark Λ) : cell s m ≠ 0 := fun h => by
  cases h

private theorem table_right_keep {a b : WalledCell Γ Λ} {s : WallSymbol Γ}
    (h : ∀ s' h', actOf M l b ≠ .moveLeft s' h') :
    walledTable M l a (cell s .headRight) b = cell s .headRight := by
  change (match actOf M l b with
    | .moveLeft _ h => cell s (.head h)
    | _ => cell s .headRight) = _
  split
  · next heq => exact absurd heq (h _ _)
  · rfl

private theorem table_right_take {a b : WalledCell Γ Λ} {s s' : WallSymbol Γ} {h' : WallHead Λ}
    (h : actOf M l b = .moveLeft s' h') :
    walledTable M l a (cell s .headRight) b = cell s (.head h') := by
  change (match actOf M l b with
    | .moveLeft _ h => cell s (.head h)
    | _ => cell s .headRight) = _
  rw [h]

private theorem table_left_keep {a b : WalledCell Γ Λ} {s : WallSymbol Γ}
    (h : ∀ s' h', actOf M l a ≠ .moveRight s' h') :
    walledTable M l a (cell s .headLeft) b = cell s .headLeft := by
  change (match actOf M l a with
    | .moveRight _ h => cell s (.head h)
    | _ => cell s .headLeft) = _
  split
  · next heq => exact absurd heq (h _ _)
  · rfl

private theorem table_left_take {a b : WalledCell Γ Λ} {s s' : WallSymbol Γ} {h' : WallHead Λ}
    (h : actOf M l a = .moveRight s' h') :
    walledTable M l a (cell s .headLeft) b = cell s (.head h') := by
  change (match actOf M l a with
    | .moveRight _ h => cell s (.head h)
    | _ => cell s .headLeft) = _
  rw [h]

private theorem table_blank {a b : WalledCell Γ Λ} (h : actOf M l a ≠ .push) :
    walledTable M l a 0 b = 0 := by
  change (match actOf M l a with
    | .push => cell .right (.head .back)
    | _ => 0) = _
  split
  · next heq => exact absurd heq h
  · rfl

private theorem table_blank_push {a b : WalledCell Γ Λ} (h : actOf M l a = .push) :
    walledTable M l a 0 b = cell .right (.head .back) := by
  change (match actOf M l a with
    | .push => cell .right (.head .back)
    | _ => 0) = _
  rw [h]

private theorem table_head (a b : WalledCell Γ Λ) (s : WallSymbol Γ) (h : WallHead Λ) :
    walledTable M l a (cell s (.head h)) b =
      match act M l h s with
      | .spent => cell s .headRight
      | .stay s' h' => cell s' (.head h')
      | .moveRight s' _ =>
        if b.side = some false then cell s' .headRight else cell s .headRight
      | .push => if b.isBlank then cell (.tape default false) .headRight else cell s .headRight
      | .moveLeft s' _ =>
        if a.side = some true then cell s' .headLeft else cell s .headRight := rfl

private theorem actOf_head (s : WallSymbol Γ) (h : WallHead Λ) :
    actOf M l (cell s (.head h)) = act M l h s := rfl

private theorem actOf_right (s : WallSymbol Γ) :
    actOf M l (cell (Λ := Λ) s .headRight) = .spent := rfl

private theorem actOf_left (s : WallSymbol Γ) :
    actOf M l (cell (Λ := Λ) s .headLeft) = .spent := rfl

private theorem actOf_zero : actOf M l (0 : WalledCell Γ Λ) = .spent := rfl

private theorem table_ne_zero (a b : WalledCell Γ Λ) (s : WallSymbol Γ) (m : WallMark Λ) :
    walledTable M l a (cell s m) b ≠ 0 := by
  rcases (m : Bool ⊕ WallHead Λ) with (_ | _) | h
  · change walledTable M l a (cell s .headLeft) b ≠ 0
    by_cases hr : ∃ s' h', actOf M l a = .moveRight s' h'
    · obtain ⟨s', h', hr⟩ := hr
      rw [table_left_take M l hr]
      exact cell_ne_zero _ _
    · push Not at hr
      rw [table_left_keep M l hr]
      exact cell_ne_zero _ _
  · change walledTable M l a (cell s .headRight) b ≠ 0
    by_cases hr : ∃ s' h', actOf M l b = .moveLeft s' h'
    · obtain ⟨s', h', hr⟩ := hr
      rw [table_right_take M l hr]
      exact cell_ne_zero _ _
    · push Not at hr
      rw [table_right_keep M l hr]
      exact cell_ne_zero _ _
  · change walledTable M l a (cell s (.head h)) b ≠ 0
    rw [table_head]
    split <;> first | exact cell_ne_zero _ _ | (split_ifs <;> exact cell_ne_zero _ _)

/-! ### A segment with one head -/

/-- The segment on the cells `0, …, R` with the symbols `σ` and one head `h` at the cell `p`. -/
private def conf (R : ℤ) (σ : ℤ → WallSymbol Γ) (p : ℤ) (h : WallHead Λ) (x : ℤ) :
    WalledCell Γ Λ :=
  if x < 0 ∨ R < x then 0
  else cell (σ x) (if x < p then .headRight else if x = p then .head h else .headLeft)

variable {R p : ℤ} {σ : ℤ → WallSymbol Γ} {h : WallHead Λ}

omit [Inhabited Γ] [Inhabited Λ] in
private theorem conf_out {x : ℤ} (hx : x < 0 ∨ R < x) : conf R σ p h x = 0 := ite_eq_left hx

omit [Inhabited Γ] [Inhabited Λ] in
private theorem conf_lt {x : ℤ} (h0 : 0 ≤ x) (hR : x ≤ R) (hx : x < p) :
    conf R σ p h x = cell (σ x) .headRight := by
  rw [conf, ite_eq_right (by omega), ite_eq_left hx]

omit [Inhabited Γ] [Inhabited Λ] in
private theorem conf_at {x : ℤ} (h0 : 0 ≤ x) (hR : x ≤ R) (hx : x = p) :
    conf R σ p h x = cell (σ x) (.head h) := by
  rw [conf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hx]

omit [Inhabited Γ] [Inhabited Λ] in
private theorem conf_gt {x : ℤ} (h0 : 0 ≤ x) (hR : x ≤ R) (hx : p < x) :
    conf R σ p h x = cell (σ x) .headLeft := by
  rw [conf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem actOf_conf {x : ℤ} (hx : x ≠ p) : actOf M l (conf R σ p h x) = .spent := by
  unfold conf
  split_ifs <;> first | omega | rfl

omit [Inhabited Γ] [Inhabited Λ] in
private theorem conf_congr {σ' : ℤ → WallSymbol Γ} (hσ : ∀ x, 0 ≤ x → x ≤ R → σ x = σ' x) :
    conf R σ p h = conf R σ' p h := by
  funext x
  unfold conf
  split_ifs <;> first | rfl | rw [hσ x (by omega) (by omega)]

/-- Away from the head and its two neighbours a step changes nothing. -/
private theorem wstep_conf_far (h0 : 0 ≤ p) (_hR : p ≤ R) {x : ℤ} (hx : x < p - 1 ∨ p + 1 < x) :
    wstep M l (conf R σ p h) x = conf R σ p h x := by
  unfold wstep
  by_cases hout : x < 0 ∨ R < x
  · rw [conf_out (x := x) hout, table_blank]
    rw [actOf_conf M l (by omega)]
    exact fun e => by cases e
  rcases hx with hx | hx
  · rw [conf_lt (x := x) (by omega) (by omega) (by omega), table_right_keep]
    intro s' h'
    rw [actOf_conf M l (by omega)]
    exact fun e => by cases e
  · rw [conf_gt (x := x) (by omega) (by omega) (by omega), table_left_keep]
    intro s' h'
    rw [actOf_conf M l (by omega)]
    exact fun e => by cases e

private theorem wstep_conf_stay {s' : WallSymbol Γ} {h' : WallHead Λ} (h0 : 0 ≤ p) (hR : p ≤ R)
    (ha : act M l h (σ p) = .stay s' h') :
    wstep M l (conf R σ p h) = conf R (Function.update σ p s') p h' := by
  have hp : conf R σ p h p = cell (σ p) (.head h) := conf_at h0 hR rfl
  funext x
  by_cases hfar : x < p - 1 ∨ p + 1 < x
  · rw [wstep_conf_far M l h0 hR hfar]
    unfold conf
    rw [Function.update_of_ne (by omega)]
    split_ifs <;> first | rfl | omega
  unfold wstep
  have hx : x = p - 1 ∨ x = p ∨ x = p + 1 := by omega
  rcases hx with hx | hx | hx
  · by_cases hout : x < 0
    · rw [conf_out (x := x) (.inl hout), conf_out (x := x) (.inl hout), table_blank]
      rw [actOf_conf M l (by omega)]
      exact fun e => by cases e
    rw [conf_lt (x := x) (by omega) (by omega) (by omega),
      conf_lt (x := x) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
      show x + 1 = p by omega, table_right_keep]
    intro a b
    rw [hp, actOf_head, ha]
    exact fun e => by cases e
  · subst hx
    rw [hp, table_head, ha, conf_at h0 hR rfl, Function.update_self]
  · by_cases hout : R < x
    · rw [conf_out (x := x) (.inr hout), conf_out (x := x) (.inr hout), table_blank]
      rw [show x - 1 = p by omega, hp, actOf_head, ha]
      exact fun e => by cases e
    rw [conf_gt (x := x) (by omega) (by omega) (by omega),
      conf_gt (x := x) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
      show x - 1 = p by omega, table_left_keep]
    intro a b
    rw [hp, actOf_head, ha]
    exact fun e => by cases e

private theorem wstep_conf_right {s' : WallSymbol Γ} {h' : WallHead Λ} (h0 : 0 ≤ p) (hR : p < R)
    (ha : act M l h (σ p) = .moveRight s' h') :
    wstep M l (conf R σ p h) = conf R (Function.update σ p s') (p + 1) h' := by
  have hp : conf R σ p h p = cell (σ p) (.head h) := conf_at h0 hR.le rfl
  funext x
  by_cases hfar : x < p - 1 ∨ p + 1 < x
  · rw [wstep_conf_far M l h0 hR.le hfar]
    unfold conf
    rw [Function.update_of_ne (by omega)]
    split_ifs <;> first | rfl | omega
  unfold wstep
  have hx : x = p - 1 ∨ x = p ∨ x = p + 1 := by omega
  rcases hx with hx | hx | hx
  · by_cases hout : x < 0
    · rw [conf_out (x := x) (.inl hout), conf_out (x := x) (.inl hout), table_blank]
      rw [actOf_conf M l (by omega)]
      exact fun e => by cases e
    rw [conf_lt (x := x) (by omega) (by omega) (by omega),
      conf_lt (x := x) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
      show x + 1 = p by omega, table_right_keep]
    intro a b
    rw [hp, actOf_head, ha]
    exact fun e => by cases e
  · subst hx
    have hb : side (conf R σ x h (x + 1)) = some false := by
      rw [conf_gt (by omega) (by omega) (by omega)]
      rfl
    rw [hp, table_head, ha, conf_lt (x := x) h0 hR.le (by omega), Function.update_self]
    exact ite_eq_left hb
  · rw [conf_gt (x := x) (by omega) (by omega) (by omega),
      conf_at (x := x) (by omega) (by omega) hx, Function.update_of_ne (by omega),
      show x - 1 = p by omega]
    exact table_left_take M l (by rw [hp, actOf_head, ha])

private theorem wstep_conf_left {s' : WallSymbol Γ} {h' : WallHead Λ} (h0 : 0 < p) (hR : p ≤ R)
    (ha : act M l h (σ p) = .moveLeft s' h') :
    wstep M l (conf R σ p h) = conf R (Function.update σ p s') (p - 1) h' := by
  have hp : conf R σ p h p = cell (σ p) (.head h) := conf_at h0.le hR rfl
  funext x
  by_cases hfar : x < p - 1 ∨ p + 1 < x
  · rw [wstep_conf_far M l h0.le hR hfar]
    unfold conf
    rw [Function.update_of_ne (by omega)]
    split_ifs <;> first | rfl | omega
  unfold wstep
  have hx : x = p - 1 ∨ x = p ∨ x = p + 1 := by omega
  rcases hx with hx | hx | hx
  · rw [conf_lt (x := x) (by omega) (by omega) (by omega),
      conf_at (x := x) (by omega) (by omega) hx, Function.update_of_ne (by omega),
      show x + 1 = p by omega]
    exact table_right_take M l (by rw [hp, actOf_head, ha])
  · subst hx
    have hb : side (conf R σ x h (x - 1)) = some true := by
      rw [conf_lt (by omega) (by omega) (by omega)]
      rfl
    rw [hp, table_head, ha, conf_gt (x := x) h0.le hR (by omega), Function.update_self]
    exact ite_eq_left hb
  · by_cases hout : R < x
    · rw [conf_out (x := x) (.inr hout), conf_out (x := x) (.inr hout), table_blank]
      rw [show x - 1 = p by omega, hp, actOf_head, ha]
      exact fun e => by cases e
    rw [conf_gt (x := x) (by omega) (by omega) (by omega),
      conf_gt (x := x) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
      show x - 1 = p by omega, table_left_keep]
    intro a b
    rw [hp, actOf_head, ha]
    exact fun e => by cases e

private theorem wstep_conf_push (h0 : 0 ≤ R) (ha : act M l h (σ R) = .push) :
    wstep M l (conf R σ R h) =
      conf (R + 1) (Function.update (Function.update σ R (.tape default false)) (R + 1) .right)
        (R + 1) .back := by
  have hp : conf R σ R h R = cell (σ R) (.head h) := conf_at h0 le_rfl rfl
  funext x
  by_cases hfar : x < R - 1 ∨ R + 1 < x
  · rw [wstep_conf_far M l h0 le_rfl hfar]
    unfold conf
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    split_ifs <;> first | rfl | omega
  unfold wstep
  have hx : x = R - 1 ∨ x = R ∨ x = R + 1 := by omega
  rcases hx with hx | hx | hx
  · by_cases hout : x < 0
    · rw [conf_out (x := x) (.inl hout), conf_out (x := x) (.inl hout), table_blank]
      rw [actOf_conf M l (by omega)]
      exact fun e => by cases e
    rw [conf_lt (x := x) (by omega) (by omega) (by omega),
      conf_lt (x := x) (by omega) (by omega) (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), show x + 1 = R by omega, table_right_keep]
    intro a b
    rw [hp, actOf_head, ha]
    exact fun e => by cases e
  · subst hx
    have hb : isBlank (conf x σ x h (x + 1)) = true := by
      rw [conf_out (x := x + 1) (.inr (by omega))]
      rfl
    rw [hp, table_head, ha, conf_lt (x := x) h0 (by omega) (by omega),
      Function.update_of_ne (show x ≠ x + 1 by omega), Function.update_self]
    exact ite_eq_left hb
  · rw [conf_out (x := x) (.inr (by omega)), conf_at (x := x) (by omega) (by omega) hx,
      show x - 1 = R by omega, hx, Function.update_self]
    exact table_blank_push M l (by rw [hp, actOf_head, ha])

/-! ### From halting to growth -/

/-- The symbols of a segment with walls at `0` and `R`, the origin at `o`, and the tape `τ`. -/
private def wallSym (R o : ℤ) (τ : ℤ → Γ) (x : ℤ) : WallSymbol Γ :=
  if x = 0 then .left else if x = R then .right else .tape (τ (x - o)) (decide (x = o))

omit [Inhabited Γ] in
private theorem wallSym_zero (R o : ℤ) (τ : ℤ → Γ) : wallSym R o τ 0 = .left := ite_eq_left rfl

omit [Inhabited Γ] in
private theorem wallSym_end {R o : ℤ} (hR : R ≠ 0) (τ : ℤ → Γ) : wallSym R o τ R = .right := by
  rw [wallSym, ite_eq_right hR, ite_eq_left rfl]

omit [Inhabited Γ] in
private theorem wallSym_inner {R o x : ℤ} (τ : ℤ → Γ) (h0 : x ≠ 0) (hR : x ≠ R) :
    wallSym R o τ x = .tape (τ (x - o)) (decide (x = o)) := by
  rw [wallSym, ite_eq_right h0, ite_eq_right hR]

private theorem nth_mk₁_neg {z : ℤ} (hz : z < 0) : (Tape.mk₁ l).nth z = default := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = -(m + 1 : ℕ) := ⟨(-z).toNat - 1, by omega⟩
  change (ListBlank.mk ([] : List Γ)).nth m = default
  rw [ListBlank.nth_mk]
  rfl

private theorem nth_mk₁_nat (k : ℕ) : (Tape.mk₁ l).nth k = l.getD k default := by
  unfold Tape.mk₁ Tape.mk₂
  rw [Tape.mk'_nth_nat, ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getD_eq_getElem?_getD]

private theorem nth_mk₁_far {z : ℤ} (hz : (l.length : ℤ) ≤ z) :
    (Tape.mk₁ l).nth z = default := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = k := ⟨z.toNat, by omega⟩
  rw [nth_mk₁_nat, List.getD_eq_default _ _ (by omega)]

private theorem nth_mk₁_zero : (Tape.mk₁ l).nth 0 = l.headI := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, nth_mk₁_nat]
  cases l <;> rfl

/-- The position of the right wall of the start word. -/
private def wallAt (l : List Γ) (a b : ℕ) : ℤ := a + l.tail.length + b + 2

/-- The configuration of the start word. -/
private def startConf (a b : ℕ) : ℤ → WalledCell Γ Λ :=
  conf (wallAt l a b) (wallSym (wallAt l a b) (a + 1) (Tape.mk₁ l).nth) (a + 1) (.run default)

private theorem ofWord_walledStart (a b : ℕ) :
    ⇑(ofWord (walledStart (Λ := Λ) l a b)) = startConf l a b := by
  funext x
  rw [ofWord_apply]
  unfold startConf wallAt
  by_cases hx : 0 ≤ x
  swap
  · rw [ite_eq_right hx, conf_out (.inl (by omega))]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  rw [ite_eq_left hx, Int.toNat_natCast]
  unfold walledStart
  rcases k with _ | k
  · rw [List.getD_cons_zero, conf_lt (by omega) (by omega) (by omega), Nat.cast_zero,
      wallSym_zero]
  rw [List.getD_cons_succ]
  have hlen : l.tail.length = l.length - 1 := List.length_tail
  rcases lt_trichotomy k a with hk | hk | hk
  · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact hk),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hk), List.getElem_replicate,
      conf_lt (by omega) (by omega) (by omega), wallSym_inner _ (by omega) (by omega),
      nth_mk₁_neg l (by omega), decide_eq_false (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega),
      List.length_replicate, hk, Nat.sub_self, List.getD_cons_zero,
      conf_at (by omega) (by omega) (by omega), wallSym_inner _ (by omega) (by omega),
      show (((a + 1 : ℕ)) : ℤ) - (a + 1) = 0 by omega, nth_mk₁_zero,
      decide_eq_true (by omega)]
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega),
    List.length_replicate]
  obtain ⟨j, hj⟩ : ∃ j, k - a = j + 1 := ⟨k - a - 1, by omega⟩
  rw [hj, List.getD_cons_succ]
  rcases lt_or_ge j l.tail.length with hj1 | hj1
  · rw [List.getD_append _ _ _ _ (by rw [List.length_map]; exact hj1),
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj1), List.getElem_map,
      conf_gt (by omega) (by omega) (by omega), wallSym_inner _ (by omega) (by omega),
      show (((k + 1 : ℕ)) : ℤ) - (a + 1) = ((j + 1 : ℕ) : ℤ) by omega, nth_mk₁_nat,
      decide_eq_false (by omega), List.getD_eq_getElem _ _ (show j + 1 < l.length by omega),
      List.getElem_tail]
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; exact hj1), List.length_map]
  rcases lt_trichotomy (j - l.tail.length) b with hb | hb | hb
  · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact hb),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hb), List.getElem_replicate,
      conf_gt (by omega) (by omega) (by omega), wallSym_inner _ (by omega) (by omega),
      nth_mk₁_far l (by omega), decide_eq_false (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega),
      List.length_replicate, hb, Nat.sub_self, List.getD_cons_zero,
      conf_gt (by omega) (by omega) (by omega),
      show (((k + 1 : ℕ)) : ℤ) = a + l.tail.length + b + 2 by omega, wallSym_end (by omega)]
  · rw [List.getD_eq_default _ _ (by
        rw [List.length_append, List.length_replicate, List.length_singleton]; omega),
      conf_out (.inr (by omega))]

/-- The symbols while the machine runs with its head at the cell `p` and the tape `T`. -/
private def runSym (R o p : ℤ) (T : Tape Γ) : ℤ → WallSymbol Γ :=
  wallSym R o fun z => T.nth (z + o - p)

omit [Inhabited Λ] in
private theorem runSym_inner {R o p x : ℤ} (T : Tape Γ) (h0 : x ≠ 0) (hR : x ≠ R) :
    runSym R o p T x = .tape (T.nth (x - p)) (decide (x = o)) := by
  rw [runSym, wallSym_inner _ h0 hR, show x - o + o - p = x - p by ring]

/-- While the machine runs, the rule runs it: after `n` steps the head is within `n` cells of the
origin and the tape is blank from the walls on. -/
private theorem run_phase {c : TM0.Cfg Γ Λ}
    (hc : StateTransition.Reaches (TM0.step M) (TM0.init l) c) :
    ∃ n : ℕ, ∀ a b : ℕ, n < a → n < b → ∃ p : ℤ, (a + 1 - n ≤ p ∧ p ≤ a + 1 + n) ∧
      (∀ x : ℤ, x ≤ 0 ∨ wallAt l a b ≤ x → c.Tape.nth (x - p) = default) ∧
      (wstep M l)^[n] (startConf l a b) =
        conf (wallAt l a b) (runSym (wallAt l a b) (a + 1) p c.Tape) p (.run c.q) := by
  induction hc with
  | refl =>
    refine ⟨0, fun a b _ hb => ⟨a + 1, ⟨by omega, by omega⟩, fun x hx => ?_, ?_⟩⟩
    · change (Tape.mk₁ l).nth (x - (a + 1)) = default
      rcases hx with hx | hx
      · exact nth_mk₁_neg l (by omega)
      · have : l.tail.length = l.length - 1 := List.length_tail
        unfold wallAt at hx
        exact nth_mk₁_far l (by omega)
    · have : (fun z : ℤ => (Tape.mk₁ l).nth (z + (a + 1) - (a + 1))) = (Tape.mk₁ l).nth := by
        funext z
        rw [add_sub_cancel_right]
      change startConf l a b = conf _ (wallSym _ _
        (fun z : ℤ => (Tape.mk₁ l).nth (z + (a + 1) - (a + 1)))) _ _
      rw [this]
      rfl
  | @tail c c' _ hstep ih =>
    obtain ⟨n, ih⟩ := ih
    refine ⟨n + 1, fun a b ha hb => ?_⟩
    obtain ⟨p, ⟨hp1, hp2⟩, hblank, horb⟩ := ih a b (by omega) (by omega)
    have hR : wallAt l a b = a + l.tail.length + b + 2 := rfl
    obtain ⟨q, T⟩ := c
    obtain ⟨⟨q', m⟩, hM, rfl⟩ := Option.map_eq_some_iff.mp
      (show TM0.step M ⟨q, T⟩ = some c' from hstep)
    change M q T.head = some (q', m) at hM
    dsimp only at hblank horb ⊢
    have hp0 : 0 < p := by omega
    have hpR : p < wallAt l a b := by omega
    have hsym : runSym (wallAt l a b) (a + 1) p T p = .tape T.head (decide (p = a + 1)) := by
      rw [runSym_inner _ (by omega) (by omega), sub_self, Tape.nth_zero]
    rw [Function.iterate_succ_apply', horb]
    rcases m with (_ | _) | s
    · have hnth : ∀ x : ℤ, (T.move .left).nth (x - (p - 1)) = T.nth (x - p) := fun x => by
        rw [Tape.move_left_nth]
        congr 1
        ring
      refine ⟨p - 1, ⟨by omega, by omega⟩, fun x hx => (hnth x).trans (hblank x hx), ?_⟩
      have ha' : act M l (.run q) (runSym (wallAt l a b) (a + 1) p T p) =
          .moveLeft (runSym (wallAt l a b) (a + 1) p T p) (.run q') := by
        rw [hsym]
        simp only [act, WallSymbol.tape, WallHead.run, hM]
      rw [wstep_conf_left M l hp0 hpR.le ha', Function.update_eq_self]
      refine conf_congr fun x _ _ => ?_
      unfold runSym wallSym
      dsimp only
      rw [hnth, show x - (a + 1) + (a + 1) - p = x - (a + 1) + (a + 1) - p from rfl]
    · have hnth : ∀ x : ℤ, (T.move .right).nth (x - (p + 1)) = T.nth (x - p) := fun x => by
        rw [Tape.move_right_nth]
        congr 1
        ring
      refine ⟨p + 1, ⟨by omega, by omega⟩, fun x hx => (hnth x).trans (hblank x hx), ?_⟩
      have ha' : act M l (.run q) (runSym (wallAt l a b) (a + 1) p T p) =
          .moveRight (runSym (wallAt l a b) (a + 1) p T p) (.run q') := by
        rw [hsym]
        simp only [act, WallSymbol.tape, WallHead.run, hM]
      rw [wstep_conf_right M l hp0.le hpR ha', Function.update_eq_self]
      refine conf_congr fun x _ _ => ?_
      unfold runSym wallSym
      dsimp only
      rw [show x - (a + 1) + (a + 1) - p = x - p by ring,
        show x - (a + 1) + (a + 1) - (p + 1) = x - (p + 1) by ring, hnth]
    · have hnth : ∀ x : ℤ, (T.write s).nth (x - p) = if x = p then s else T.nth (x - p) :=
        fun x => by
          rw [Tape.write_nth]
          simp only [sub_eq_zero]
      refine ⟨p, ⟨by omega, by omega⟩, fun x hx => ?_, ?_⟩
      · change (T.write s).nth (x - p) = default
        rw [hnth, ite_eq_right (by omega)]
        exact hblank x hx
      have ha' : act M l (.run q) (runSym (wallAt l a b) (a + 1) p T p) =
          .stay (.tape s (decide (p = a + 1))) (.run q') := by
        rw [hsym]
        simp only [act, WallSymbol.tape, WallHead.run, hM]
      rw [wstep_conf_stay M l hp0.le hpR.le ha']
      refine conf_congr fun x h0 _ => ?_
      by_cases hx : x = p
      · subst hx
        rw [Function.update_self, runSym_inner _ (by omega) (by omega)]
        change _ = WallSymbol.tape ((T.write s).nth (x - x)) _
        rw [hnth, ite_eq_left rfl]
      · rw [Function.update_of_ne hx]
        unfold runSym wallSym
        dsimp only
        rw [show x - (a + 1) + (a + 1) - p = x - p by ring]
        rw [hnth, ite_eq_right hx]

/-- The rewinding: the head goes to the left wall. -/
private theorem rewind_phase (hσ : ∀ x : ℤ, 0 < x → x < R → ∃ s o, σ x = .tape s o) (j : ℕ)
    (hj : (j : ℤ) < R) :
    (wstep M l)^[j] (conf R σ j .rewind) = conf R σ 0 .rewind := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨s, o, hs⟩ := hσ (j + 1 : ℕ) (by omega) hj
    have ha : act M l .rewind (σ (j + 1 : ℕ)) = .moveLeft (σ (j + 1 : ℕ)) .rewind := by
      rw [hs]
      rfl
    rw [Function.iterate_succ_apply, wstep_conf_left M l (by omega) hj.le ha,
      Function.update_eq_self, show ((j + 1 : ℕ) : ℤ) - 1 = j by omega]
    exact ih (by omega)

/-- The way back: the head returns to the cell `o`. -/
private theorem back_phase {o : ℤ} (ho : 0 < o)
    (hσ : ∀ x : ℤ, o < x → x ≤ R → σ x = .right ∨ ∃ s, σ x = .tape s false) (j : ℕ)
    (hj : o + j ≤ R) :
    (wstep M l)^[j] (conf R σ (o + j) .back) = conf R σ o .back := by
  induction j with
  | zero => rw [Nat.cast_zero, add_zero, Function.iterate_zero_apply]
  | succ j ih =>
    have ha : act M l .back (σ (o + (j + 1 : ℕ))) = .moveLeft (σ (o + (j + 1 : ℕ))) .back := by
      rcases hσ (o + (j + 1 : ℕ)) (by omega) hj with hs | ⟨s, hs⟩ <;> rw [hs] <;> rfl
    rw [Function.iterate_succ_apply, wstep_conf_left M l (by omega) hj ha,
      Function.update_eq_self, show o + ((j + 1 : ℕ) : ℤ) - 1 = o + j by omega]
    exact ih (by omega)

/-- The symbols of a sweep that has renewed the cells left of `j`. -/
private def mixSym (j : ℤ) (new old : ℤ → WallSymbol Γ) (x : ℤ) : WallSymbol Γ :=
  if x < j then new x else old x

omit [Inhabited Γ] in
private theorem update_mixSym (j : ℤ) (new old : ℤ → WallSymbol Γ) :
    Function.update (mixSym j new old) j (new j) = mixSym (j + 1) new old := by
  funext x
  by_cases hx : x = j
  · subst hx
    rw [Function.update_self, mixSym, ite_eq_left (by omega)]
  · rw [Function.update_of_ne hx]
    unfold mixSym
    split_ifs <;> first | rfl | omega

/-- **One turn of a segment**: if the machine halts, the start word with `b` blank cells on the
right becomes, after some positive number of steps, the one with `b + 1`. -/
private theorem turn (hdom : (TM0.eval M l).Dom) :
    ∃ n : ℕ, ∀ a b : ℕ, n < a → n < b →
      ∃ t : ℕ, 0 < t ∧ (wstep M l)^[t] (startConf l a b) = startConf l a (b + 1) := by
  obtain ⟨c₀, hc₀⟩ := Part.dom_iff_mem.mp
    (show (StateTransition.eval (TM0.step M) (TM0.init l)).Dom from hdom)
  obtain ⟨hreach, hstop⟩ := StateTransition.mem_eval.mp hc₀
  obtain ⟨n, hn⟩ := run_phase M l hreach
  refine ⟨n, fun a b ha hb => ?_⟩
  obtain ⟨p, ⟨hp1, hp2⟩, hblank, horb⟩ := hn a b ha hb
  obtain ⟨q, T⟩ := c₀
  have hM : M q T.head = none := Option.map_eq_none_iff.mp hstop
  dsimp only at hblank horb
  have hlen : l.tail.length = l.length - 1 := List.length_tail
  obtain ⟨R, hR⟩ : ∃ R, R = wallAt l a b := ⟨_, rfl⟩
  have hR' : R = a + l.tail.length + b + 2 := hR
  rw [← hR] at horb
  obtain ⟨o, ho⟩ : ∃ o : ℤ, o = a + 1 := ⟨_, rfl⟩
  rw [← ho] at horb
  have hp0 : 0 < p := by omega
  have hpR : p < R := by omega
  set old := runSym R o p T with hold
  set new := wallSym R o (Tape.mk₁ l).nth with hnew
  have hold_in : ∀ x : ℤ, 0 < x → x < R → old x = .tape (T.nth (x - p)) (decide (x = o)) :=
    fun x h1 h2 => runSym_inner T (by omega) (by omega)
  have hnew_in : ∀ x : ℤ, 0 < x → x < R →
      new x = .tape ((Tape.mk₁ l).nth (x - o)) (decide (x = o)) :=
    fun x h1 h2 => wallSym_inner _ (by omega) (by omega)
  -- the machine halts: the head turns to the left
  have h1 : wstep M l (conf R old p (.run q)) = conf R old (p - 1 : ℤ) .rewind := by
    have ha' : act M l (.run q) (old p) = .moveLeft (old p) .rewind := by
      rw [hold_in p hp0 hpR]
      simp only [act, WallSymbol.tape, Tape.nth_zero, sub_self, hM]
    rw [wstep_conf_left M l hp0 hpR.le ha', Function.update_eq_self]
  -- the way to the left wall
  obtain ⟨j₁, hj₁⟩ : ∃ j : ℕ, (j : ℤ) = p - 1 := ⟨(p - 1).toNat, by omega⟩
  have h2 : (wstep M l)^[j₁] (conf R old (p - 1) .rewind) = conf R old 0 .rewind := by
    rw [← hj₁]
    exact rewind_phase M l (fun x h1 h2 => ⟨_, _, hold_in x h1 h2⟩) j₁ (by omega)
  have h3 : wstep M l (conf R old 0 (.rewind : WallHead Λ)) =
      conf R (mixSym 1 new old) 1 .sweep := by
    have ha' : act M l .rewind (old 0) = .moveRight (old 0) .sweep := by
      rw [hold, runSym, wallSym_zero]
      rfl
    rw [wstep_conf_right M l le_rfl (by omega) ha', Function.update_eq_self, zero_add]
    refine conf_congr fun x h0 _ => ?_
    unfold mixSym
    split_ifs with h
    · rw [show x = 0 by omega, hold, hnew, runSym, wallSym_zero, wallSym_zero]
    · rfl
  -- the sweeping, up to the origin
  have h4 : ∀ j : ℕ, (j : ℤ) + 1 ≤ o →
      (wstep M l)^[j] (conf R (mixSym 1 new old) 1 .sweep) =
        conf R (mixSym (j + 1) new old) (j + 1) .sweep := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj1 : (0 : ℤ) < j + 1 := by omega
      have hj2 : (j : ℤ) + 1 < R := by omega
      have hm : mixSym (j + 1) new old (j + 1) = old (j + 1) := ite_eq_right (by omega)
      have ha' : act M l .sweep (mixSym (j + 1) new old (j + 1)) =
          .moveRight (new (j + 1)) .sweep := by
        rw [hm, hold_in _ hj1 hj2, hnew_in _ hj1 hj2, nth_mk₁_neg l (by omega),
          decide_eq_false (by omega)]
        rfl
      rw [Function.iterate_succ_apply', ih (by omega), wstep_conf_right M l (by omega) hj2 ha',
        update_mixSym]
      push_cast
      rfl
  have h5 : wstep M l (conf R (mixSym o new old) o (.sweep : WallHead Λ)) =
      conf R (mixSym (o + 1) new old) (o + 1) (.write (min 1 l.length)) := by
    have hm : mixSym o new old o = old o := ite_eq_right (by omega)
    have ha' : act M l .sweep (mixSym o new old o) =
        .moveRight (new o) (.write (min 1 l.length)) := by
      rw [hm, hold_in o (by omega) (by omega), hnew_in o (by omega) (by omega), sub_self,
        nth_mk₁_zero, decide_eq_true rfl]
      rfl
    rw [wstep_conf_right M l (by omega) (by omega) ha', update_mixSym]
  -- the writing, up to the right wall
  have h6 : ∀ j : ℕ, o + 1 + j ≤ R →
      (wstep M l)^[j] (conf R (mixSym (o + 1) new old) (o + 1) (.write (min 1 l.length))) =
        conf R (mixSym (o + 1 + j) new old) (o + 1 + j) (.write (min (1 + j) l.length)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj1 : (0 : ℤ) < o + 1 + j := by omega
      have hj2 : o + 1 + j < R := by omega
      have hm : mixSym (o + 1 + j) new old (o + 1 + j) = old (o + 1 + j) :=
        ite_eq_right (by omega)
      have hget : l.getD (min (1 + j) l.length) default = (Tape.mk₁ l).nth (o + 1 + j - o) := by
        rw [show o + 1 + (j : ℤ) - o = ((1 + j : ℕ) : ℤ) by omega, nth_mk₁_nat]
        rcases le_or_gt l.length (1 + j) with h | h
        · rw [min_eq_right h, List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ h]
        · rw [min_eq_left h.le]
      have ha' : act M l (.write (min (1 + j) l.length)) (mixSym (o + 1 + j) new old (o + 1 + j)) =
          .moveRight (new (o + 1 + j)) (.write (min (1 + (j + 1)) l.length)) := by
        rw [hm, hold_in _ hj1 hj2, hnew_in _ hj1 hj2, decide_eq_false (by omega), ← hget,
          show min (1 + (j + 1)) l.length = min (min (1 + j) l.length + 1) l.length by omega]
        rfl
      rw [Function.iterate_succ_apply', ih (by omega), wstep_conf_right M l (by omega) hj2 ha',
        update_mixSym, show o + 1 + (j : ℤ) + 1 = o + 1 + ((j + 1 : ℕ) : ℤ) by omega]
  obtain ⟨j₂, hj₂⟩ : ∃ j : ℕ, o + 1 + j = R := ⟨(R - o - 1).toNat, by omega⟩
  have hfull : min (1 + j₂) l.length = l.length := by omega
  have hmix : conf R (mixSym R new old) R (.write l.length : WallHead Λ) =
      conf R new R (.write l.length) := by
    refine conf_congr fun x _ h => ?_
    unfold mixSym
    split_ifs with h'
    · rfl
    · rw [show x = R by omega, hold, hnew, runSym, wallSym_end (by omega),
        wallSym_end (by omega)]
  -- the push
  set new' := wallSym (R + 1) o (Tape.mk₁ l).nth with hnew'
  have h7 : wstep M l (conf R new R (.write l.length : WallHead Λ)) =
      conf (R + 1) new' (R + 1) .back := by
    have ha' : act M l (.write l.length) (new R) = .push := by
      rw [hnew, wallSym_end (by omega)]
      exact ite_eq_left rfl
    rw [wstep_conf_push M l (by omega) ha']
    refine conf_congr fun x h0 hx => ?_
    by_cases h₁ : x = R + 1
    · rw [h₁, Function.update_self, hnew', wallSym_end (by omega)]
    rw [Function.update_of_ne h₁]
    by_cases h₂ : x = R
    · rw [h₂, Function.update_self, hnew', wallSym_inner _ (by omega) (by omega),
        nth_mk₁_far l (by omega), decide_eq_false (by omega)]
    rw [Function.update_of_ne h₂, hnew, hnew']
    unfold wallSym
    split_ifs <;> rfl
  -- the way back
  have hnew'_in : ∀ x : ℤ, 0 < x → x ≠ R + 1 →
      new' x = .tape ((Tape.mk₁ l).nth (x - o)) (decide (x = o)) :=
    fun x h1 h2 => wallSym_inner _ (by omega) h2
  obtain ⟨j₃, hj₃⟩ : ∃ j : ℕ, o + j = R + 1 := ⟨(R + 1 - o).toNat, by omega⟩
  have h8 : (wstep M l)^[j₃] (conf (R + 1) new' (R + 1) .back) = conf (R + 1) new' o .back := by
    rw [← hj₃]
    refine back_phase M l (by omega) (fun x h1 h2 => ?_) j₃ le_rfl
    by_cases h : x = R + 1
    · left
      rw [h, hnew', wallSym_end (by omega)]
    · right
      rw [hnew'_in x (by omega) h, decide_eq_false (by omega)]
      exact ⟨_, rfl⟩
  have h9 : wstep M l (conf (R + 1) new' o (.back : WallHead Λ)) =
      conf (R + 1) new' o (.run default) := by
    have ha' : act M l .back (new' o) = .stay (new' o) (.run default) := by
      rw [hnew'_in o (by omega) (by omega), decide_eq_true rfl]
      rfl
    rw [wstep_conf_stay M l (by omega) (by omega) ha', Function.update_eq_self]
  have hend : startConf (Λ := Λ) l a (b + 1) = conf (R + 1) new' o (.run default) := by
    have : wallAt l a (b + 1) = R + 1 := by
      unfold wallAt at hR ⊢
      omega
    unfold startConf
    rw [this, ← ho]
  -- the phases one after the other
  have glue : ∀ (s t : ℕ) (u v w : ℤ → WalledCell Γ Λ), (wstep M l)^[s] u = v →
      (wstep M l)^[t] v = w → (wstep M l)^[s + t] u = w := by
    intro s t u v w hs ht
    rw [add_comm, Function.iterate_add_apply, hs, ht]
  obtain ⟨j₄, hj₄⟩ : ∃ j : ℕ, (j : ℤ) + 1 = o := ⟨a, by omega⟩
  have h4' := h4 j₄ hj₄.le
  rw [hj₄] at h4'
  have h6' := h6 j₂ hj₂.le
  rw [hj₂, hfull, hmix] at h6'
  have one : ∀ (u v : ℤ → WalledCell Γ Λ), wstep M l u = v → (wstep M l)^[1] u = v :=
    fun _ _ h => h
  have e1 := glue _ _ _ _ _ horb (one _ _ h1)
  have e2 := glue _ _ _ _ _ e1 h2
  have e3 := glue _ _ _ _ _ e2 (one _ _ h3)
  have e4 := glue _ _ _ _ _ e3 h4'
  have e5 := glue _ _ _ _ _ e4 (one _ _ h5)
  have e6 := glue _ _ _ _ _ e5 h6'
  have e7 := glue _ _ _ _ _ e6 (one _ _ h7)
  have e8 := glue _ _ _ _ _ e7 h8
  have e9 := glue _ _ _ _ _ e8 (one _ _ h9)
  rw [← hend] at e9
  exact ⟨_, Nat.succ_pos _, e9⟩

/-- **If the machine halts, a segment grows**: there are `a` and `b` such that the configuration of
the start word lies in the growing part under the support diameter. -/
theorem exists_walledStart_mem_growingPart (h : (TM0.eval M l).Dom) :
    ∃ a b : ℕ, ofWord (walledStart (Λ := Λ) l a b) ∈
      Nonautonomous.GrowingPart ((ofWalled M l).finMap (quiescent_ofWalled M l)) supportDiam := by
  obtain ⟨n, hn⟩ := turn M l h
  refine ⟨n + 1, n + 1, fun N => ?_⟩
  have iter : ∀ m : ℕ, ∃ t : ℕ,
      (wstep M l)^[t] (startConf l (n + 1) (n + 1)) = startConf l (n + 1) (n + 1 + m) := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨s, -, hs⟩ := hn (n + 1) (n + 1 + m) (by omega) (by omega)
      refine ⟨s + t, ?_⟩
      rw [Function.iterate_add_apply, ht, hs]
      rfl
  obtain ⟨t, ht⟩ := iter N
  refine ⟨t, ?_⟩
  set v := ((ofWalled M l).finMap (quiescent_ofWalled M l))^[t]
    (ofWord (walledStart (Λ := Λ) l (n + 1) (n + 1))) with hv
  have hcoe : ⇑v = startConf l (n + 1) (n + 1 + N) := by
    rw [hv, coe_iterate_ofWalled, ofWord_walledStart, ht]
  have hR : (0 : ℤ) ≤ wallAt l (n + 1) (n + 1 + N) := by
    unfold wallAt
    omega
  have h0 : (0 : ℤ) ∈ v.support := by
    rw [Finsupp.mem_support_iff, hcoe]
    unfold startConf
    rw [conf_lt le_rfl hR (by omega)]
    exact cell_ne_zero _ _
  have h1 : wallAt l (n + 1) (n + 1 + N) ∈ v.support := by
    rw [Finsupp.mem_support_iff, hcoe]
    unfold startConf
    rw [conf_gt hR le_rfl (by unfold wallAt; omega)]
    exact cell_ne_zero _ _
  have h2 := Finset.min'_le _ _ h0
  have h3 := Finset.le_max' _ _ h1
  unfold supportDiam
  rw [dite_eq_left ⟨_, h0⟩]
  unfold wallAt at h3
  omega

/-! ### From growth to halting -/

/-- `y` is the last nonblank cell. -/
private def Last (u : ℤ → WalledCell Γ Λ) (y : ℤ) : Prop := u y ≠ 0 ∧ ∀ x, y < x → u x = 0

/-- The symbol of a cell. -/
private def symOf (c : WalledCell Γ Λ) : Option (WallSymbol Γ) :=
  Option.map (α := WallSymbol Γ × WallMark Λ) Prod.fst c

omit [Inhabited Γ] [Inhabited Λ] in
private theorem symOf_cell (s : WallSymbol Γ) (m : WallMark Λ) : symOf (cell s m) = some s := rfl

omit [Inhabited Γ] [Inhabited Λ] in
private theorem eq_cell_of_symOf {c : WalledCell Γ Λ} {s : WallSymbol Γ} (h : symOf c = some s) :
    ∃ m, c = cell s m := by
  obtain ⟨⟨s', m⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨m, hc⟩

/-- A spent segment: a `headRight` cell with only `headLeft` cells after it. -/
private def Spent (u : ℤ → WalledCell Γ Λ) (y : ℤ) : Prop :=
  ∃ p ≤ y, (∃ s, u p = cell s .headRight) ∧ ∀ x, p < x → x ≤ y → ∃ s, u x = cell s .headLeft

/-- A head at `p` with only `headLeft` cells after it. -/
private def Owned (u : ℤ → WalledCell Γ Λ) (y p : ℤ) (s : WallSymbol Γ) (h : WallHead Λ) :
    Prop :=
  p ≤ y ∧ u p = cell s (.head h) ∧ ∀ x, p < x → x ≤ y → ∃ s, u x = cell s .headLeft

private theorem wstep_ne_zero {u : ℤ → WalledCell Γ Λ} {x : ℤ} (hx : u x ≠ 0) :
    wstep M l u x ≠ 0 := by
  obtain ⟨⟨s, m⟩, h⟩ := Option.ne_none_iff_exists'.mp hx
  unfold wstep
  rw [show u x = cell s m from h]
  exact table_ne_zero M l _ _ _ _

/-- The last nonblank cell moves only by a push there, by one cell. -/
private theorem last_wstep {u : ℤ → WalledCell Γ Λ} {y : ℤ} (hy : Last u y) :
    (actOf M l (u y) ≠ .push → Last (wstep M l u) y) ∧
      (actOf M l (u y) = .push → Last (wstep M l u) (y + 1)) := by
  have hfar : ∀ x, y + 1 < x → wstep M l u x = 0 := fun x hx => by
    unfold wstep
    rw [hy.2 x (by omega), hy.2 (x - 1) (by omega), table_blank]
    exact fun e => by cases e
  have hnext : wstep M l u (y + 1) = walledTable M l (u y) 0 (u (y + 1 + 1)) := by
    unfold wstep
    rw [hy.2 (y + 1) (by omega), show y + 1 - 1 = y by ring]
  refine ⟨fun h => ⟨wstep_ne_zero M l hy.1, fun x hx => ?_⟩, fun h => ⟨?_, hfar⟩⟩
  · rcases lt_or_eq_of_le (show y + 1 ≤ x by omega) with h' | h'
    · exact hfar x h'
    · rw [← h', hnext, table_blank M l h]
  · rw [hnext, table_blank_push M l h]
    exact cell_ne_zero _ _

/-- A cell with a side mark keeps it unless a head moves in from the side it names. -/
private theorem keep_right {u : ℤ → WalledCell Γ Λ} {x : ℤ} {s : WallSymbol Γ}
    (h : u x = cell s .headRight) (hb : ∀ s' h', actOf M l (u (x + 1)) ≠ .moveLeft s' h') :
    wstep M l u x = cell s .headRight := by
  unfold wstep
  rw [h]
  exact table_right_keep M l hb

private theorem keep_left {u : ℤ → WalledCell Γ Λ} {x : ℤ} {s : WallSymbol Γ}
    (h : u x = cell s .headLeft) (ha : ∀ s' h', actOf M l (u (x - 1)) ≠ .moveRight s' h') :
    wstep M l u x = cell s .headLeft := by
  unfold wstep
  rw [h]
  exact table_left_keep M l ha

/-- A spent segment stays spent and does not move its end. -/
private theorem spent_wstep {u : ℤ → WalledCell Γ Λ} {y : ℤ} (hy : Last u y) (hs : Spent u y) :
    Last (wstep M l u) y ∧ Spent (wstep M l u) y := by
  obtain ⟨p, hpy, ⟨s, hp⟩, hlt⟩ := hs
  have hquiet : ∀ x, p ≤ x → actOf M l (u x) = .spent := fun x hx => by
    rcases lt_or_ge y x with h | h
    · rw [hy.2 x h]
      rfl
    rcases lt_or_eq_of_le hx with h' | h'
    · obtain ⟨s', hs'⟩ := hlt x h' h
      rw [hs']
      rfl
    · rw [← h', hp]
      rfl
  refine ⟨(last_wstep M l hy).1 (by rw [hquiet y hpy]; exact fun e => by cases e),
    p, hpy, ⟨s, keep_right M l hp ?_⟩, fun x h1 h2 => ?_⟩
  · intro s' h'
    rw [hquiet _ (by omega)]
    exact fun e => by cases e
  obtain ⟨s', hs'⟩ := hlt x h1 h2
  refine ⟨s', keep_left M l hs' fun a b => ?_⟩
  rw [hquiet _ (by omega)]
  exact fun e => by cases e

section Owned

variable {u : ℤ → WalledCell Γ Λ} {y q : ℤ} {s s' : WallSymbol Γ} {h h' : WallHead Λ}

/-- Right of the head, past its neighbour, nothing changes. -/
private theorem owned_far (ho : Owned u y q s h) {x : ℤ} (h1 : q + 1 < x) (h2 : x ≤ y) :
    ∃ t, wstep M l u x = cell t .headLeft := by
  obtain ⟨t, ht⟩ := ho.2.2 x (by omega) h2
  refine ⟨t, keep_left M l ht fun a b => ?_⟩
  obtain ⟨t', ht'⟩ := ho.2.2 (x - 1) (by omega) (by omega)
  rw [ht']
  exact fun e => by cases e

/-- The neighbour of a head that does not move right keeps its mark. -/
private theorem owned_next (ho : Owned u y q s h)
    (hr : ∀ a b, act M l h s ≠ .moveRight a b) {x : ℤ} (h1 : q < x) (h2 : x ≤ y) :
    ∃ t, wstep M l u x = cell t .headLeft := by
  by_cases hx : q + 1 < x
  · exact owned_far M l ho hx h2
  obtain ⟨t, ht⟩ := ho.2.2 x h1 h2
  refine ⟨t, keep_left M l ht fun a b => ?_⟩
  rw [show x - 1 = q by omega, ho.2.1, actOf_head]
  exact hr a b

private theorem owned_head (ho : Owned u y q s h) :
    wstep M l u q = walledTable M l (u (q - 1)) (cell s (.head h)) (u (q + 1)) := by
  unfold wstep
  rw [ho.2.1]

private theorem owned_last (hy : Last u y) (ho : Owned u y q s h)
    (hp : act M l h s ≠ .push ∨ q < y) : Last (wstep M l u) y := by
  refine (last_wstep M l hy).1 ?_
  rcases lt_or_eq_of_le ho.1 with hq | hq
  · obtain ⟨t, ht⟩ := ho.2.2 y hq le_rfl
    rw [ht]
    exact fun e => by cases e
  · rw [← hq, ho.2.1, actOf_head]
    rcases hp with hp | hp
    · exact hp
    · omega

/-- A spent head leaves a spent segment. -/
private theorem owned_spent (hy : Last u y) (ho : Owned u y q s h) (ha : act M l h s = .spent) :
    Last (wstep M l u) y ∧ Spent (wstep M l u) y := by
  refine ⟨owned_last M l hy ho (.inl (by rw [ha]; exact fun e => by cases e)),
    q, ho.1, ⟨s, ?_⟩, fun x h1 h2 => owned_next M l ho ?_ h1 h2⟩
  · rw [owned_head M l ho, table_head, ha]
  · rw [ha]
    exact fun a b e => by cases e

private theorem owned_stay (hy : Last u y) (ho : Owned u y q s h)
    (ha : act M l h s = .stay s' h') :
    Last (wstep M l u) y ∧ Owned (wstep M l u) y q s' h' := by
  refine ⟨owned_last M l hy ho (.inl (by rw [ha]; exact fun e => by cases e)),
    ho.1, ?_, fun x h1 h2 => owned_next M l ho ?_ h1 h2⟩
  · rw [owned_head M l ho, table_head, ha]
  · rw [ha]
    exact fun a b e => by cases e

/-- A push head with cells after it is spent. -/
private theorem owned_push_inner (hy : Last u y) (ho : Owned u y q s h)
    (ha : act M l h s = .push) (hq : q < y) :
    Last (wstep M l u) y ∧ Spent (wstep M l u) y := by
  refine ⟨owned_last M l hy ho (.inr hq), q, ho.1, ⟨s, ?_⟩,
    fun x h1 h2 => owned_next M l ho ?_ h1 h2⟩
  · have hb : isBlank (u (q + 1)) = false := by
      obtain ⟨t, ht⟩ := ho.2.2 (q + 1) (by omega) (by omega)
      rw [ht]
      rfl
    rw [owned_head M l ho, table_head, ha]
    change (if isBlank (u (q + 1)) then _ else _) = _
    rw [hb]
    rfl
  · rw [ha]
    exact fun a b e => by cases e

/-- A push head at the last cell moves the wall and turns back. -/
private theorem owned_push_end (hy : Last u y) (ho : Owned u y y s h)
    (ha : act M l h s = .push) :
    Last (wstep M l u) (y + 1) ∧ Owned (wstep M l u) (y + 1) (y + 1) .right .back ∧
      wstep M l u y = cell (.tape default false) .headRight := by
  have hpush : actOf M l (u y) = .push := by rw [ho.2.1, actOf_head, ha]
  refine ⟨(last_wstep M l hy).2 hpush, ⟨le_rfl, ?_, fun x h1 h2 => by omega⟩, ?_⟩
  · unfold wstep
    rw [hy.2 (y + 1) (by omega), show y + 1 - 1 = y by ring]
    exact table_blank_push M l hpush
  · have hb : isBlank (u (y + 1)) = true := by
      rw [hy.2 (y + 1) (by omega)]
      rfl
    rw [owned_head M l ho, table_head, ha]
    exact ite_eq_left hb

/-- A head moving right passes to the next cell, or is spent at the last one. -/
private theorem owned_moveRight (hy : Last u y) (ho : Owned u y q s h)
    (ha : act M l h s = .moveRight s' h') :
    Last (wstep M l u) y ∧ (Spent (wstep M l u) y ∨
      q < y ∧ wstep M l u q = cell s' .headRight ∧
        ∃ t, symOf (u (q + 1)) = some t ∧ Owned (wstep M l u) y (q + 1) t h') := by
  have hlast := owned_last M l hy ho (.inl (by rw [ha]; exact fun e => by cases e))
  refine ⟨hlast, ?_⟩
  have hhead : wstep M l u q =
      if side (u (q + 1)) = some false then cell s' .headRight else cell s .headRight := by
    rw [owned_head M l ho, table_head, ha]
  rcases lt_or_eq_of_le ho.1 with hq | hq
  · obtain ⟨t, ht⟩ := ho.2.2 (q + 1) (by omega) (by omega)
    have hb : side (u (q + 1)) = some false := by
      rw [ht]
      rfl
    refine .inr ⟨hq, hhead.trans (ite_eq_left hb), t, by rw [ht]; rfl, by omega, ?_,
      fun x h1 h2 => owned_far M l ho h1 h2⟩
    unfold wstep
    rw [ht]
    exact table_left_take M l (by rw [show q + 1 - 1 = q by ring, ho.2.1, actOf_head, ha])
  · have hb : side (u (q + 1)) ≠ some false := by
      rw [hy.2 (q + 1) (by omega)]
      exact fun e => by cases e
    exact .inl ⟨q, ho.1, ⟨s, hhead.trans (ite_eq_right hb)⟩, fun x h1 h2 => by omega⟩

/-- A head moving left passes to a `headRight` cell on its left, or is spent. -/
private theorem owned_moveLeft (hy : Last u y) (ho : Owned u y q s h)
    (ha : act M l h s = .moveLeft s' h') :
    Last (wstep M l u) y ∧ (Spent (wstep M l u) y ∨
      ∃ t, u (q - 1) = cell t .headRight ∧ Owned (wstep M l u) y (q - 1) t h' ∧
        symOf (wstep M l u q) = some s') := by
  have hlast := owned_last M l hy ho (.inl (by rw [ha]; exact fun e => by cases e))
  refine ⟨hlast, ?_⟩
  have hr : ∀ a b, act M l h s ≠ .moveRight a b := fun a b => by
    rw [ha]
    exact fun e => by cases e
  have hhead : wstep M l u q =
      if side (u (q - 1)) = some true then cell s' .headLeft else cell s .headRight := by
    rw [owned_head M l ho, table_head, ha]
  by_cases hb : side (u (q - 1)) = some true
  · have : ∃ t, u (q - 1) = cell t .headRight := by
      unfold side at hb
      split at hb
      · next heq => exact ⟨_, heq⟩
      · cases hb
      · cases hb
    obtain ⟨t, ht⟩ := this
    refine .inr ⟨t, ht, ⟨by have := ho.1; omega, ?_, fun x h1 h2 => ?_⟩,
      by rw [hhead.trans (ite_eq_left hb), symOf_cell]⟩
    · unfold wstep
      rw [ht]
      exact table_right_take M l (by rw [show q - 1 + 1 = q by ring, ho.2.1, actOf_head, ha])
    · by_cases hx : x = q
      · exact ⟨s', hx ▸ hhead.trans (ite_eq_left hb)⟩
      · exact owned_next M l ho hr (by omega) h2
  · exact .inl ⟨q, ho.1, ⟨s, hhead.trans (ite_eq_right hb)⟩,
      fun x h1 h2 => owned_next M l ho hr h1 h2⟩

/-- Left of the head a `headRight` cell is unchanged, unless it takes the head. -/
private theorem owned_keep (ho : Owned u y q s h) {c : ℤ}
    (hgt : ∀ x, c < x → x < q → ∃ t, u x = cell t .headRight) {x : ℤ} {t : WallSymbol Γ}
    (hx : u x = cell t .headRight) (h1 : c ≤ x) (h2 : x < q)
    (hl : x = q - 1 → ∀ a b, act M l h s ≠ .moveLeft a b) :
    wstep M l u x = cell t .headRight := by
  refine keep_right M l hx fun a b => ?_
  by_cases h : x + 1 = q
  · rw [h, ho.2.1, actOf_head]
    exact hl (by omega) a b
  · obtain ⟨t', ht'⟩ := hgt (x + 1) (by omega) (by omega)
    rw [ht']
    exact fun e => by cases e

end Owned

/-! ### The segment the last cell ends -/

/-- A cell carrying a side mark keeps its symbol. -/
private theorem symOf_keep {u : ℤ → WalledCell Γ Λ} {x : ℤ} {t : WallSymbol Γ} {m : WallMark Λ}
    (hm : u x = cell t m) (hside : m = .headRight ∨ m = .headLeft) :
    symOf (wstep M l u x) = some t := by
  unfold wstep
  rw [hm]
  rcases hside with rfl | rfl
  · by_cases hr : ∃ a b, actOf M l (u (x + 1)) = .moveLeft a b
    · obtain ⟨a, b, hr⟩ := hr
      rw [table_right_take M l hr]
      rfl
    · push Not at hr
      rw [table_right_keep M l hr]
      rfl
  · by_cases hr : ∃ a b, actOf M l (u (x - 1)) = .moveRight a b
    · obtain ⟨a, b, hr⟩ := hr
      rw [table_left_take M l hr]
      rfl
    · push Not at hr
      rw [table_left_keep M l hr]
      rfl

/-- A left wall at `c` with only `headRight` cells up to `p`. -/
private def Walled (u : ℤ → WalledCell Γ Λ) (c p : ℤ) : Prop :=
  c < p ∧ u c = cell .left .headRight ∧ ∀ x, c < x → x < p → ∃ t, u x = cell t .headRight

private theorem walled_symOf {u : ℤ → WalledCell Γ Λ} {y p c x : ℤ} {s t : WallSymbol Γ}
    {h : WallHead Λ} (ho : Owned u y p s h) (hw : Walled u c p) (h1 : c < x) (h2 : x ≤ y)
    (hx : x ≠ p) (ht : symOf (u x) = some t) : symOf (wstep M l u x) = some t := by
  obtain ⟨m, hm⟩ := eq_cell_of_symOf ht
  refine symOf_keep M l hm ?_
  rcases lt_or_gt_of_ne hx with hlt | hlt
  · obtain ⟨t', ht'⟩ := hw.2.2 x h1 hlt
    rw [hm] at ht'
    cases ht'
    exact .inl rfl
  · obtain ⟨t', ht'⟩ := ho.2.2 x hlt h2
    rw [hm] at ht'
    cases ht'
    exact .inr rfl

private theorem walled_keep {u : ℤ → WalledCell Γ Λ} {y p c x : ℤ} {s t : WallSymbol Γ}
    {h : WallHead Λ} (ho : Owned u y p s h) (hw : Walled u c p) (hx : u x = cell t .headRight)
    (h1 : c ≤ x) (h2 : x < p) (hl : x = p - 1 → ∀ a b, act M l h s ≠ .moveLeft a b) :
    wstep M l u x = cell t .headRight :=
  owned_keep M l ho hw.2.2 hx h1 h2 hl

/-- The symbol the start word puts `z` cells right of the origin. -/
private def startSym (l : List Γ) (z : ℤ) : WallSymbol Γ :=
  .tape ((Tape.mk₁ l).nth z) (decide (z = 0))

/-- A sweeping head with a blank tape behind it. -/
private def GoodSweep (u : ℤ → WalledCell Γ Λ) (p : ℤ) : Prop :=
  ∃ c, Walled u c p ∧ ∀ x, c < x → x < p → u x = cell (.tape default false) .headRight

/-- A writing head, `k` letters of the word behind it. -/
private def GoodWrite (l : List Γ) (u : ℤ → WalledCell Γ Λ) (p : ℤ) (k : ℕ) : Prop :=
  ∃ c o, Walled u c p ∧ c < o ∧ o < p ∧ k = min (p - o).toNat l.length ∧
    ∀ x, c < x → x < p → u x = cell (startSym l (x - o)) .headRight

/-- A head returning to the origin over the written word. -/
private def GoodBack (l : List Γ) (u : ℤ → WalledCell Γ Λ) (y p : ℤ) : Prop :=
  ∃ c o, Walled u c p ∧ c < o ∧ o ≤ p ∧ o < y ∧ o + l.length ≤ y ∧
    (∀ x, c < x → x < y → symOf (u x) = some (startSym l (x - o))) ∧
    symOf (u y) = some .right

/-- A head running the machine on a tape it reaches from the input. -/
private def GoodRun (u : ℤ → WalledCell Γ Λ) (y p : ℤ) (q : Λ) : Prop :=
  ∃ c, ∃ cfg : TM0.Cfg Γ Λ, Walled u c p ∧ p < y ∧
    StateTransition.Reaches (TM0.step M) (TM0.init l) cfg ∧ cfg.q = q ∧
    (∀ x, c < x → x < y → ∃ f, symOf (u x) = some (.tape (cfg.Tape.nth (x - p)) f)) ∧
    (∀ x, x ≤ c ∨ y ≤ x → cfg.Tape.nth (x - p) = default) ∧ symOf (u y) = some .right

/-- The heads that lead to a sweep or are spent. -/
private def Returning (h : WallHead Λ) : Prop := h = .back ∨ h = .rewind ∨ ∃ q, h = .run q

/-- The states between the first push and the second. -/
private def Early (u : ℤ → WalledCell Γ Λ) (y : ℤ) : Prop :=
  Spent u y ∨ ∃ p s h, Owned u y p s h ∧ (act M l h s = .spent ∨ Returning h ∨
    (h = .sweep ∧ GoodSweep u p) ∨ ∃ k, h = .write k ∧ GoodWrite l u p k)

/-- The states after the second push. -/
private def Late (u : ℤ → WalledCell Γ Λ) (y : ℤ) : Prop :=
  Spent u y ∨ ∃ p s h, Owned u y p s h ∧ (act M l h s = .spent ∨
    (h = .back ∧ GoodBack l u y p) ∨ ∃ q, h = .run q ∧ GoodRun M l u y p q)

private theorem late_wstep (hM : ¬ (TM0.eval M l).Dom) {u : ℤ → WalledCell Γ Λ} {y : ℤ}
    (hy : Last u y) (hl : Late M l u y) : Last (wstep M l u) y ∧ Late M l (wstep M l u) y := by
  rcases hl with hs | ⟨p, s, h, ho, hdead | ⟨rfl, hb⟩ | ⟨q, rfl, hr⟩⟩
  · exact ⟨(spent_wstep M l hy hs).1, .inl (spent_wstep M l hy hs).2⟩
  · exact ⟨(owned_spent M l hy ho hdead).1, .inl (owned_spent M l hy ho hdead).2⟩
  · obtain ⟨c, o, hw, hco, hop, hoy, hlen, hsym, hend⟩ := hb
    have hsp : symOf (u p) = some s := by
      rw [ho.2.1]
      rfl
    -- the head either turns into the machine at the origin or moves on to the left
    by_cases hpo : p = o
    · subst hpo
      have hs : s = .tape l.headI true := by
        have := hsym p hw.1 hoy
        rw [hsp, sub_self, startSym, nth_mk₁_zero, decide_eq_true rfl] at this
        exact Option.some.inj this
      have ha : act M l .back s = .stay s (.run default) := by
        rw [hs]
        rfl
      have hst := owned_stay M l hy ho ha
      have hsame : ∀ x, c < x → x ≤ y → ∀ t, symOf (u x) = some t →
          symOf (wstep M l u x) = some t := by
        intro x h1 h2 t ht
        by_cases hx : x = p
        · rw [hx, hst.2.2.1, symOf_cell]
          rw [hx, hsp] at ht
          exact ht
        · exact walled_symOf M l ho hw h1 h2 hx ht
      have hnl : ∀ a b, act M l .back s ≠ .moveLeft a b := fun a b => by
        rw [ha]
        exact fun e => by cases e
      refine ⟨hst.1, .inr ⟨p, s, _, hst.2, .inr (.inr ⟨default, rfl, c, TM0.init l,
        ⟨hw.1, ?_, fun x h1 h2 => ?_⟩, hoy, Relation.ReflTransGen.refl, rfl,
        fun x h1 h2 => ?_, fun x hx => ?_, hsame y (by omega) le_rfl _ hend⟩)⟩⟩
      · exact walled_keep M l ho hw hw.2.1 le_rfl hw.1 fun _ => hnl
      · obtain ⟨t, ht⟩ := hw.2.2 x h1 h2
        exact ⟨t, walled_keep M l ho hw ht h1.le h2 fun _ => hnl⟩
      · exact ⟨_, hsame x h1 h2.le _ (hsym x h1 h2)⟩
      · change (Tape.mk₁ l).nth (x - p) = default
        rcases hx with hx | hx
        · exact nth_mk₁_neg l (by omega)
        · exact nth_mk₁_far l (by omega)
    · have ha : act M l .back s = .moveLeft s .back := by
        rcases lt_or_eq_of_le ho.1 with hpy | hpy
        · have := hsym p hw.1 hpy
          rw [hsp, startSym, decide_eq_false (by omega)] at this
          rw [Option.some.inj this]
          rfl
        · rw [hpy, hend] at hsp
          rw [← Option.some.inj hsp]
          rfl
      obtain ⟨hlast, hs | ⟨t, ht, ho', hsq⟩⟩ := owned_moveLeft M l hy ho ha
      · exact ⟨hlast, .inl hs⟩
      have hsame : ∀ x, c < x → x ≤ y → ∀ t, symOf (u x) = some t →
          symOf (wstep M l u x) = some t := by
        intro x h1 h2 t ht
        by_cases hx : x = p
        · rw [hx, hsq]
          rw [hx, hsp] at ht
          exact ht
        · exact walled_symOf M l ho hw h1 h2 hx ht
      refine ⟨hlast, .inr ⟨p - 1, t, _, ho', .inr (.inl ⟨rfl, c, o,
        ⟨by omega, ?_, fun x h1 h2 => ?_⟩, hco, by omega, hoy, hlen,
        fun x h1 h2 => hsame x h1 h2.le _ (hsym x h1 h2), hsame y (by omega) le_rfl _ hend⟩)⟩⟩
      · exact walled_keep M l ho hw hw.2.1 le_rfl hw.1 fun e => by omega
      · obtain ⟨t', ht'⟩ := hw.2.2 x h1 (by omega)
        exact ⟨t', walled_keep M l ho hw ht' h1.le (by omega) fun e => by omega⟩
  · obtain ⟨c, ⟨q₀, T⟩, hw, hpy, hreach, hq, hsym, hout, hend⟩ := hr
    change q₀ = q at hq
    subst hq
    dsimp only at hsym hout
    have hsp : symOf (u p) = some s := by
      rw [ho.2.1]
      rfl
    obtain ⟨f, hf⟩ := hsym p hw.1 hpy
    rw [hsp, sub_self, Tape.nth_zero] at hf
    obtain rfl : s = .tape T.head f := Option.some.inj hf
    cases hMq : M q₀ T.head with
    | none =>
      refine absurd (show (StateTransition.eval (TM0.step M) (TM0.init l)).Dom from ?_) hM
      refine Part.dom_iff_mem.mpr ⟨_, StateTransition.mem_eval.mpr ⟨hreach, ?_⟩⟩
      exact Option.map_eq_none_iff.mpr hMq
    | some v =>
      obtain ⟨q', m⟩ := v
      have hstep : ∀ T' : Tape Γ, T' = (match m with
            | .move d => T.move d
            | .write a => T.write a) →
          StateTransition.Reaches (TM0.step M) (TM0.init l) ⟨q', T'⟩ := by
        intro T' hT'
        refine hreach.tail ?_
        rw [hT']
        change TM0.step M ⟨q₀, T⟩ = some _
        refine Option.map_eq_some_iff.mpr ⟨(q', m), hMq, ?_⟩
        rcases m with _ | _ <;> rfl
      rcases m with (_ | _) | a
      · have ha : act M l (.run q₀) (.tape T.head f) =
            .moveLeft (.tape T.head f) (.run q') := by
          simp only [act, WallSymbol.tape, WallHead.run, hMq]
        obtain ⟨hlast, hs | ⟨t, ht, ho', hsq⟩⟩ := owned_moveLeft M l hy ho ha
        · exact ⟨hlast, .inl hs⟩
        refine ⟨hlast, .inr ⟨p - 1, t, _, ho', ?_⟩⟩
        by_cases hpc : p - 1 = c
        · rw [hpc, hw.2.1] at ht
          cases ht
          exact .inl rfl
        have hcp := hw.1
        have hnth : ∀ x : ℤ, (T.move .left).nth (x - (p - 1)) = T.nth (x - p) := fun x => by
          rw [Tape.move_left_nth]
          congr 1
          ring
        have hsame : ∀ x, c < x → x ≤ y → ∀ t, symOf (u x) = some t →
            symOf (wstep M l u x) = some t := by
          intro x h1 h2 t ht
          by_cases hx : x = p
          · rw [hx, hsq]
            rw [hx, hsp] at ht
            exact ht
          · exact walled_symOf M l ho hw h1 h2 hx ht
        refine .inr (.inr ⟨q', rfl, c, ⟨q', T.move .left⟩,
          ⟨by omega, ?_, fun x h1 h2 => ?_⟩, by omega, hstep _ rfl, rfl,
          fun x h1 h2 => ?_, fun x hx => (hnth x).trans (hout x hx),
          hsame y (by omega) le_rfl _ hend⟩)
        · exact walled_keep M l ho hw hw.2.1 le_rfl hw.1 fun e => by omega
        · obtain ⟨t', ht'⟩ := hw.2.2 x h1 (by omega)
          exact ⟨t', walled_keep M l ho hw ht' h1.le (by omega) fun e => by omega⟩
        · obtain ⟨g, hg⟩ := hsym x h1 h2
          exact ⟨g, (hsame x h1 h2.le _ hg).trans (by rw [hnth])⟩
      · have ha : act M l (.run q₀) (.tape T.head f) =
            .moveRight (.tape T.head f) (.run q') := by
          simp only [act, WallSymbol.tape, WallHead.run, hMq]
        obtain ⟨hlast, hs | ⟨_, hsq, t, ht, ho'⟩⟩ := owned_moveRight M l hy ho ha
        · exact ⟨hlast, .inl hs⟩
        refine ⟨hlast, .inr ⟨p + 1, t, _, ho', ?_⟩⟩
        by_cases hpy' : p + 1 = y
        · rw [hpy', hend] at ht
          rw [← Option.some.inj ht]
          exact .inl rfl
        have hcp := hw.1
        have hnth : ∀ x : ℤ, (T.move .right).nth (x - (p + 1)) = T.nth (x - p) := fun x => by
          rw [Tape.move_right_nth]
          congr 1
          ring
        have hsame : ∀ x, c < x → x ≤ y → ∀ t, symOf (u x) = some t →
            symOf (wstep M l u x) = some t := by
          intro x h1 h2 t ht
          by_cases hx : x = p
          · rw [hx, hsq, symOf_cell]
            rw [hx, hsp] at ht
            exact ht
          · exact walled_symOf M l ho hw h1 h2 hx ht
        have hnl : ∀ a b, act M l (.run q₀) (.tape T.head f) ≠ .moveLeft a b := fun a b => by
          rw [ha]
          exact fun e => by cases e
        refine .inr (.inr ⟨q', rfl, c, ⟨q', T.move .right⟩,
          ⟨by omega, ?_, fun x h1 h2 => ?_⟩, by omega, hstep _ rfl, rfl,
          fun x h1 h2 => ?_, fun x hx => (hnth x).trans (hout x hx),
          hsame y (by omega) le_rfl _ hend⟩)
        · exact walled_keep M l ho hw hw.2.1 le_rfl hw.1 fun _ => hnl
        · by_cases hx : x = p
          · exact ⟨_, hx ▸ hsq⟩
          obtain ⟨t', ht'⟩ := hw.2.2 x h1 (by omega)
          exact ⟨t', walled_keep M l ho hw ht' h1.le (by omega) fun _ => hnl⟩
        · obtain ⟨g, hg⟩ := hsym x h1 h2
          exact ⟨g, (hsame x h1 h2.le _ hg).trans (by rw [hnth])⟩
      · have ha : act M l (.run q₀) (.tape T.head f) = .stay (.tape a f) (.run q') := by
          simp only [act, WallSymbol.tape, WallHead.run, hMq]
        have hst := owned_stay M l hy ho ha
        have hnth : ∀ x : ℤ, x ≠ p → (T.write a).nth (x - p) = T.nth (x - p) := fun x hx => by
          rw [Tape.write_nth, ite_eq_right (by omega)]
        have hcp := hw.1
        have hnl : ∀ b d, act M l (.run q₀) (.tape T.head f) ≠ .moveLeft b d := fun b d => by
          rw [ha]
          exact fun e => by cases e
        refine ⟨hst.1, .inr ⟨p, _, _, hst.2, .inr (.inr ⟨q', rfl, c, ⟨q', T.write a⟩,
          ⟨hw.1, ?_, fun x h1 h2 => ?_⟩, hpy, hstep _ rfl, rfl,
          fun x h1 h2 => ?_, fun x hx => (hnth x (by omega)).trans (hout x hx),
          walled_symOf M l ho hw (by omega) le_rfl (by omega) hend⟩)⟩⟩
        · exact walled_keep M l ho hw hw.2.1 le_rfl hw.1 fun _ => hnl
        · obtain ⟨t', ht'⟩ := hw.2.2 x h1 h2
          exact ⟨t', walled_keep M l ho hw ht' h1.le h2 fun _ => hnl⟩
        · by_cases hx : x = p
          · refine ⟨f, ?_⟩
            change _ = some (WallSymbol.tape ((T.write a).nth (x - p)) f)
            rw [hx, hst.2.2.1, symOf_cell, sub_self, Tape.nth_zero]
            rfl
          obtain ⟨g, hg⟩ := hsym x h1 h2
          exact ⟨g, (walled_symOf M l ho hw h1 h2.le hx hg).trans (by
            change some (WallSymbol.tape (T.nth (x - p)) g) =
              some (WallSymbol.tape ((T.write a).nth (x - p)) g)
            rw [hnth x hx])⟩

private theorem act_returning {h : WallHead Λ} (hh : Returning h) (s : WallSymbol Γ) :
    act M l h s = .spent ∨
      (∃ s' h', Returning h' ∧ (act M l h s = .stay s' h' ∨ act M l h s = .moveLeft s' h' ∨
        act M l h s = .moveRight s' h')) ∨
      (act M l h s = .moveRight .left .sweep) := by
  have hrun : ∀ q : Λ, Returning (.run q) := fun q => .inr (.inr ⟨q, rfl⟩)
  have hback : Returning (Λ := Λ) .back := .inl rfl
  have hrew : Returning (Λ := Λ) .rewind := .inr (.inl rfl)
  rcases hh with rfl | rfl | ⟨q, rfl⟩ <;> rcases (s : Bool ⊕ (Γ × Bool)) with (_ | _) | ⟨a, o⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨.right, .back, hback, .inr (.inl rfl)⟩)
  · cases o
    · exact .inr (.inl ⟨.tape a false, .back, hback, .inr (.inl rfl)⟩)
    · exact .inr (.inl ⟨.tape a true, .run default, hrun _, .inl rfl⟩)
  · exact .inr (.inr rfl)
  · exact .inl rfl
  · exact .inr (.inl ⟨.tape a o, .rewind, hrew, .inr (.inl rfl)⟩)
  · exact .inl rfl
  · exact .inl rfl
  · refine .inr (.inl ?_)
    change ∃ s' h', Returning h' ∧ (act M l (.run q) (.tape a o) = .stay s' h' ∨
      act M l (.run q) (.tape a o) = .moveLeft s' h' ∨
      act M l (.run q) (.tape a o) = .moveRight s' h')
    cases hMq : M q a with
    | none =>
      exact ⟨.tape a o, .rewind, hrew, .inr (.inl (by
        simp only [act, WallSymbol.tape, hMq]))⟩
    | some v =>
      obtain ⟨q', (_ | _) | a'⟩ := v
      · exact ⟨.tape a o, .run q', hrun _, .inr (.inl (by
          simp only [act, WallSymbol.tape, WallHead.run, hMq]))⟩
      · exact ⟨.tape a o, .run q', hrun _, .inr (.inr (by
          simp only [act, WallSymbol.tape, WallHead.run, hMq]))⟩
      · exact ⟨.tape a' o, .run q', hrun _, .inl (by
          simp only [act, WallSymbol.tape, WallHead.run, hMq])⟩

private theorem early_wstep {u : ℤ → WalledCell Γ Λ} {y : ℤ} (hy : Last u y)
    (he : Early M l u y) :
    (Last (wstep M l u) y ∧ Early M l (wstep M l u) y) ∨
      (Last (wstep M l u) (y + 1) ∧ Late M l (wstep M l u) (y + 1)) := by
  have quiet : Last (wstep M l u) y ∧ Spent (wstep M l u) y →
      (Last (wstep M l u) y ∧ Early M l (wstep M l u) y) ∨
        (Last (wstep M l u) (y + 1) ∧ Late M l (wstep M l u) (y + 1)) :=
    fun h => .inl ⟨h.1, .inl h.2⟩
  rcases he with hs | ⟨p, s, h, ho, hdead | hret | ⟨rfl, hsw⟩ | ⟨k, rfl, hwr⟩⟩
  · exact quiet (spent_wstep M l hy hs)
  · exact quiet (owned_spent M l hy ho hdead)
  · rcases act_returning M l hret s with ha | ⟨s', h', hh', ha | ha | ha⟩ | ha
    · exact quiet (owned_spent M l hy ho ha)
    · have hst := owned_stay M l hy ho ha
      exact .inl ⟨hst.1, .inr ⟨p, s', h', hst.2, .inr (.inl hh')⟩⟩
    · obtain ⟨hlast, hs | ⟨t, -, ho', -⟩⟩ := owned_moveLeft M l hy ho ha
      · exact quiet ⟨hlast, hs⟩
      · exact .inl ⟨hlast, .inr ⟨_, t, h', ho', .inr (.inl hh')⟩⟩
    · obtain ⟨hlast, hs | ⟨-, -, t, -, ho'⟩⟩ := owned_moveRight M l hy ho ha
      · exact quiet ⟨hlast, hs⟩
      · exact .inl ⟨hlast, .inr ⟨_, t, h', ho', .inr (.inl hh')⟩⟩
    · obtain ⟨hlast, hs | ⟨-, hq, t, -, ho'⟩⟩ := owned_moveRight M l hy ho ha
      · exact quiet ⟨hlast, hs⟩
      exact .inl ⟨hlast, .inr ⟨_, t, _, ho', .inr (.inr (.inl ⟨rfl, p,
        ⟨by omega, hq, fun x h1 h2 => by omega⟩, fun x h1 h2 => by omega⟩))⟩⟩
  · obtain ⟨c, hw, hblank⟩ := hsw
    have hcp := hw.1
    rcases (s : Bool ⊕ (Γ × Bool)) with (_ | _) | ⟨a, o⟩
    · exact quiet (owned_spent M l hy ho rfl)
    · exact quiet (owned_spent M l hy ho rfl)
    have keep : ∀ s' h', act M l .sweep (.tape a o) = .moveRight s' h' →
        wstep M l u p = cell s' .headRight →
        Walled (wstep M l u) c (p + 1) ∧
          ∀ x, c < x → x < p → wstep M l u x = cell (.tape default false) .headRight := by
      intro s' h' ha hp
      have hnl : ∀ b d, act M l .sweep (.tape a o) ≠ .moveLeft b d := fun b d => by
        rw [ha]
        exact fun e => by cases e
      have hin : ∀ x, c < x → x < p → wstep M l u x = cell (.tape default false) .headRight :=
        fun x h1 h2 => walled_keep M l ho hw (hblank x h1 h2) h1.le h2 fun _ => hnl
      refine ⟨⟨by omega, walled_keep M l ho hw hw.2.1 le_rfl hw.1 fun _ => hnl,
        fun x h1 h2 => ?_⟩, hin⟩
      by_cases hx : x = p
      · exact ⟨_, hx ▸ hp⟩
      · exact ⟨_, hin x h1 (by omega)⟩
    cases o
    · have ha : act M l .sweep (.tape a false) = .moveRight (.tape default false) .sweep := rfl
      obtain ⟨hlast, hs | ⟨_, hsq, t, -, ho'⟩⟩ := owned_moveRight M l hy ho ha
      · exact quiet ⟨hlast, hs⟩
      obtain ⟨hw', hin⟩ := keep _ _ ha hsq
      refine .inl ⟨hlast, .inr ⟨_, t, _, ho', .inr (.inr (.inl ⟨rfl, c, hw', fun x h1 h2 => ?_⟩))⟩⟩
      by_cases hx : x = p
      · exact hx ▸ hsq
      · exact hin x h1 (by omega)
    · have ha : act M l .sweep (.tape a true) =
          .moveRight (.tape l.headI true) (.write (min 1 l.length)) := rfl
      obtain ⟨hlast, hs | ⟨_, hsq, t, -, ho'⟩⟩ := owned_moveRight M l hy ho ha
      · exact quiet ⟨hlast, hs⟩
      obtain ⟨hw', hin⟩ := keep _ _ ha hsq
      refine .inl ⟨hlast, .inr ⟨_, t, _, ho', .inr (.inr (.inr ⟨_, rfl, c, p, hw', hcp,
        by omega, by rw [show (p + 1 - p).toNat = 1 by omega], fun x h1 h2 => ?_⟩))⟩⟩
      by_cases hx : x = p
      · rw [hx, hsq, sub_self, startSym, nth_mk₁_zero, decide_eq_true rfl]
      · rw [hin x h1 (by omega), startSym, nth_mk₁_neg l (by omega), decide_eq_false (by omega)]
  · obtain ⟨c, o, hw, hco, hop, hk, hin⟩ := hwr
    have hcp := hw.1
    rcases (s : Bool ⊕ (Γ × Bool)) with (_ | _) | ⟨a, f⟩
    · exact quiet (owned_spent M l hy ho rfl)
    · by_cases hkl : k = l.length
      swap
      · exact quiet (owned_spent M l hy ho (ite_eq_right hkl))
      have ha : act M l (.write k) (WallSymbol.right) = .push := ite_eq_left hkl
      rcases lt_or_eq_of_le ho.1 with hpy | hpy
      · exact quiet (owned_push_inner M l hy ho ha hpy)
      subst hpy
      obtain ⟨hlast, ho', hcell⟩ := owned_push_end M l hy ho ha
      have hnl : ∀ b d, act M l (.write k) (WallSymbol.right) ≠ .moveLeft b d := fun b d => by
        rw [ha]
        exact fun e => by cases e
      have hkeep : ∀ x, c < x → x < p →
          wstep M l u x = cell (startSym l (x - o)) .headRight :=
        fun x h1 h2 => walled_keep M l ho hw (hin x h1 h2) h1.le h2 fun _ => hnl
      have hy' : wstep M l u p = cell (startSym l (p - o)) .headRight := by
        rw [hcell, startSym, nth_mk₁_far l (by omega), decide_eq_false (by omega)]
      have hall : ∀ x, c < x → x < p + 1 →
          wstep M l u x = cell (startSym l (x - o)) .headRight := by
        intro x h1 h2
        by_cases hx : x = p
        · exact hx ▸ hy'
        · exact hkeep x h1 (by omega)
      refine .inr ⟨hlast, .inr ⟨p + 1, _, _, ho', .inr (.inl ⟨rfl, c, o,
        ⟨by omega, walled_keep M l ho hw hw.2.1 le_rfl hw.1 fun _ => hnl,
          fun x h1 h2 => ⟨_, hall x h1 h2⟩⟩, hco, by omega, by omega, by omega,
        fun x h1 h2 => by rw [hall x h1 h2, symOf_cell], ?_⟩)⟩⟩
      rw [ho'.2.1, symOf_cell]
    cases f
    swap
    · exact quiet (owned_spent M l hy ho rfl)
    have ha : act M l (.write k) (.tape a false) =
        .moveRight (.tape (l.getD k default) false) (.write (min (k + 1) l.length)) := rfl
    obtain ⟨hlast, hs | ⟨_, hsq, t, -, ho'⟩⟩ := owned_moveRight M l hy ho ha
    · exact quiet ⟨hlast, hs⟩
    have hnl : ∀ b d, act M l (.write k) (.tape a false) ≠ .moveLeft b d := fun b d => by
      rw [ha]
      exact fun e => by cases e
    have hget : l.getD k default = (Tape.mk₁ l).nth (p - o) := by
      obtain ⟨j, hj⟩ : ∃ j : ℕ, p - o = j := ⟨(p - o).toNat, by omega⟩
      rw [hj, nth_mk₁_nat, hk, hj, Int.toNat_natCast]
      rcases le_or_gt l.length j with h | h
      · rw [min_eq_right h, List.getD_eq_default _ _ le_rfl, List.getD_eq_default _ _ h]
      · rw [min_eq_left h.le]
    have hall : ∀ x, c < x → x < p + 1 →
        wstep M l u x = cell (startSym l (x - o)) .headRight := by
      intro x h1 h2
      by_cases hx : x = p
      · rw [hx, hsq, hget, startSym, decide_eq_false (by omega)]
      · exact walled_keep M l ho hw (hin x h1 (by omega)) h1.le (by omega) fun _ => hnl
    refine .inl ⟨hlast, .inr ⟨_, t, _, ho', .inr (.inr (.inr ⟨_, rfl, c, o,
      ⟨by omega, walled_keep M l ho hw hw.2.1 le_rfl hw.1 fun _ => hnl,
        fun x h1 h2 => ⟨_, hall x h1 h2⟩⟩, hco, by omega, by omega, hall⟩))⟩⟩

/-- **The end of a configuration moves at most twice** when the machine does not halt. -/
private theorem last_le (hM : ¬ (TM0.eval M l).Dom) {u : ℤ → WalledCell Γ Λ} {y₀ : ℤ}
    (hy : Last u y₀) (t : ℕ) : ∃ y ≤ y₀ + 2, Last ((wstep M l)^[t] u) y := by
  have inv : ∃ y, Last ((wstep M l)^[t] u) y ∧ (y = y₀ ∨
      (y = y₀ + 1 ∧ Early M l ((wstep M l)^[t] u) y) ∨
      (y = y₀ + 2 ∧ Late M l ((wstep M l)^[t] u) y)) := by
    induction t with
    | zero => exact ⟨y₀, hy, .inl rfl⟩
    | succ t ih =>
      obtain ⟨y, hl, h⟩ := ih
      rw [Function.iterate_succ_apply']
      generalize (wstep M l)^[t] u = v at hl h ⊢
      rcases h with h | ⟨h, he⟩ | ⟨h, he⟩
      · by_cases hp : actOf M l (v y) = .push
        swap
        · exact ⟨y, (last_wstep M l hl).1 hp, .inl h⟩
        have : ∃ s k, v y = cell s (.head k) ∧ act M l k s = .push := by
          unfold actOf at hp
          split at hp
          · next heq => exact ⟨_, _, heq, hp⟩
          · cases hp
        obtain ⟨s, k, hv, ha⟩ := this
        obtain ⟨hlast, ho, -⟩ := owned_push_end M l hl
          (show Owned v y y s k from ⟨le_rfl, hv, fun x h1 h2 => by omega⟩) ha
        exact ⟨y + 1, hlast, .inr (.inl ⟨by omega,
          .inr ⟨_, _, _, ho, .inr (.inl (.inl rfl))⟩⟩)⟩
      · rcases early_wstep M l hl he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨y, h1, .inr (.inl ⟨h, h2⟩)⟩
        · exact ⟨y + 1, h1, .inr (.inr ⟨by omega, h2⟩)⟩
      · obtain ⟨h1, h2⟩ := late_wstep M l hM hl he
        exact ⟨y, h1, .inr (.inr ⟨h, h2⟩)⟩
  obtain ⟨y, hl, h⟩ := inv
  refine ⟨y, ?_, hl⟩
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- When the machine does not halt, no finite configuration grows. -/
private theorem not_mem_growingPart (hM : ¬ (TM0.eval M l).Dom) (u : ℤ →₀ WalledCell Γ Λ) :
    u ∉ Nonautonomous.GrowingPart
      ((ofWalled M l).finMap (quiescent_ofWalled M l)) supportDiam := by
  intro hgrow
  set F := (ofWalled M l).finMap (quiescent_ofWalled M l) with hF
  by_cases hu : u = 0
  · have h0 : F 0 = 0 := by
      ext x
      rw [hF, coe_finMap_ofWalled]
      rfl
    obtain ⟨k, hk⟩ := hgrow 0
    rw [hu, Function.iterate_fixed h0] at hk
    simp [supportDiam] at hk
  have hne : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu
  obtain ⟨m, hm⟩ : ∃ m, m = u.support.min' hne := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y, y = u.support.max' hne := ⟨_, rfl⟩
  have hleft : ∀ x < m, u x = 0 := fun x hx => by
    by_contra h
    have := u.support.min'_le x (Finsupp.mem_support_iff.mpr h)
    omega
  have hlast : Last (⇑u) y₀ := by
    refine ⟨Finsupp.mem_support_iff.mp (hy₀ ▸ u.support.max'_mem hne), fun x hx => ?_⟩
    by_contra h
    have := u.support.le_max' x (Finsupp.mem_support_iff.mpr h)
    omega
  have hzero : ∀ t : ℕ, ∀ x < m, (wstep M l)^[t] (⇑u) x = 0 := by
    intro t
    induction t with
    | zero => exact hleft
    | succ t ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      change walledTable M l ((wstep M l)^[t] (⇑u) (x - 1)) ((wstep M l)^[t] (⇑u) x)
        ((wstep M l)^[t] (⇑u) (x + 1)) = 0
      rw [ih x hx, ih (x - 1) (by omega), table_blank]
      exact fun e => by cases e
  obtain ⟨k, hk⟩ := hgrow (y₀ + 2 - m).toNat.succ
  have hcoe : ⇑(F^[k] u) = (wstep M l)^[k] u := coe_iterate_ofWalled M l u k
  obtain ⟨y, hy, hl⟩ := last_le M l hM hlast k
  have hbound : supportDiam (F^[k] u) ≤ (y₀ + 2 - m).toNat + 1 := by
    unfold supportDiam
    split_ifs with h
    swap
    · omega
    have h1 := (F^[k] u).support.min'_mem h
    have h2 := (F^[k] u).support.max'_mem h
    rw [Finsupp.mem_support_iff, hcoe] at h1 h2
    have h3 : m ≤ (F^[k] u).support.min' h := by
      by_contra hc
      exact h1 (hzero k _ (by omega))
    have h4 : (F^[k] u).support.max' h ≤ y := by
      by_contra hc
      exact h2 (hl.2 _ (by omega))
    omega
  omega

/-- **Some finite configuration grows exactly when the machine halts on the word**. -/
theorem growingPart_ofWalled_nonempty_iff :
    (Nonautonomous.GrowingPart ((ofWalled M l).finMap (quiescent_ofWalled M l))
      supportDiam).Nonempty ↔ (TM0.eval M l).Dom := by
  constructor
  · rintro ⟨u, hu⟩
    by_contra h
    exact not_mem_growingPart M l h u hu
  · intro h
    obtain ⟨a, b, hab⟩ := exists_walledStart_mem_growingPart M l h
    exact ⟨_, hab⟩

/-- **Both cases occur**: over one symbol and one state, some configuration grows for the machine
that halts at once, and none for the machine that writes for ever. -/
theorem growingPart_ofWalled_both :
    (∃ (M : TM0.Machine Unit Unit) (l : List Unit),
      (Nonautonomous.GrowingPart ((ofWalled M l).finMap (quiescent_ofWalled M l))
        supportDiam).Nonempty) ∧
    ∃ (M : TM0.Machine Unit Unit) (l : List Unit),
      Nonautonomous.GrowingPart ((ofWalled M l).finMap (quiescent_ofWalled M l))
        supportDiam = ∅ := by
  constructor
  · refine ⟨fun _ _ => none, [], (growingPart_ofWalled_nonempty_iff _ _).mpr ?_⟩
    change (StateTransition.eval (TM0.step
      (fun _ _ => none : TM0.Machine Unit Unit)) (TM0.init [])).Dom
    exact Part.dom_iff_mem.mpr ⟨_, StateTransition.mem_eval.mpr
      ⟨Relation.ReflTransGen.refl, rfl⟩⟩
  · refine ⟨fun _ _ => some ((), .write ()), [], Set.not_nonempty_iff_eq_empty.mp fun h => ?_⟩
    have hdom := (growingPart_ofWalled_nonempty_iff _ _).mp h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp
      (show (StateTransition.eval (TM0.step
        (fun _ _ => some ((), .write ()) : TM0.Machine Unit Unit)) (TM0.init [])).Dom from hdom)
    exact Option.some_ne_none _ (StateTransition.mem_eval.mp hb).2

end RadiusRule

end ECA

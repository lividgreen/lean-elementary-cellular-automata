module

public import ECA.RadiusRule
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum

/-!
# The local rule of radius two of a Turing machine ([RuleSpace] §3)

For a Turing machine `M` of Mathlib's `Turing.TM0` model, this module defines a quiescent local rule
of radius two that runs `M` between two ends moving apart. A state is blank, a left end, a right
end, or a tape cell carrying a symbol and, under the head, the state of `M`. Each end moves out by
one cell at every step and leaves a blank tape cell behind, while the head runs the machine. When
the machine halts, a `0` is written at the head; the zeros spread by two cells at every step and
overtake the ends. So the finite configuration holding an input word of `M` between the two ends
has unbounded support diameter exactly when `M` does not halt on that word.

The construction is after the proof of Theorem 8 of K. Culik II and S. Yu, *Undecidability of CA
classification schemes*, Complex Systems 2 (1988), 177–190, whose segments have ends that move out
by one cell a step while the machine runs and are cleared at speed two. Their theorem is about
ultimate periodicity and not about the support diameter.

## Main definitions

* `MachineCell`: the states.
* `RadiusRule.ofTM0`: the rule of radius two of a machine.
* `ofWord`: the finite configuration holding a word at the cells `0, 1, …`.
* `startWord`: the two ends around the input, with the head on its first cell.

## Main results

* `RadiusRule.quiescent_ofTM0`: the rule is quiescent.
* `RadiusRule.mem_growingPart_ofTM0_iff`: the start configuration of a word is in the growing part
  under the support diameter exactly when the machine does not halt on the word.
* `RadiusRule.mem_growingPart_ofTM0_both`: both cases occur.
-/

@[expose] public section

namespace ECA

open Turing

variable {Γ Λ : Type*}

/-- **The states** of the rule of a Turing machine: blank (`none`, the quiescent state), a left
end, a right end, or a tape cell with its symbol and, at the head, the state of the machine. -/
def MachineCell (Γ Λ : Type*) := Option (Bool ⊕ (Γ × Option Λ))

instance : Zero (MachineCell Γ Λ) := ⟨(none : Option (Bool ⊕ (Γ × Option Λ)))⟩

instance [Finite Γ] [Finite Λ] : Finite (MachineCell Γ Λ) :=
  inferInstanceAs (Finite (Option (Bool ⊕ (Γ × Option Λ))))

instance [Primcodable Γ] [Primcodable Λ] : Primcodable (MachineCell Γ Λ) :=
  inferInstanceAs (Primcodable (Option (Bool ⊕ (Γ × Option Λ))))

/-- The left end. -/
@[match_pattern] def MachineCell.leftEnd : MachineCell Γ Λ :=
  (some (.inl false) : Option (Bool ⊕ (Γ × Option Λ)))

/-- The right end. -/
@[match_pattern] def MachineCell.rightEnd : MachineCell Γ Λ :=
  (some (.inl true) : Option (Bool ⊕ (Γ × Option Λ)))

/-- A tape cell with symbol `s`; `h` is the state of the machine where the head is at this cell. -/
@[match_pattern] def MachineCell.cell (s : Γ) (h : Option Λ) : MachineCell Γ Λ :=
  (some (.inr (s, h)) : Option (Bool ⊕ (Γ × Option Λ)))

section Rule

variable [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)

/-- The state of the machine arriving at a cell whose left neighbour is `b` and whose right
neighbour is `d`: from the right by a move to the left, else from the left by a move to the
right. -/
def MachineCell.incoming (b d : MachineCell Γ Λ) : Option Λ :=
  let fromLeft : Option Λ :=
    match b with
    | .cell s (some q) =>
      match M q s with
      | some (q', .move .right) => some q'
      | _ => none
    | _ => none
  match d with
  | .cell s (some q) =>
    match M q s with
    | some (q', .move .left) => some q'
    | _ => fromLeft
  | _ => fromLeft

/-- The next state of a tape cell with symbol `s` and head `h`, where `i` is the arriving state:
a head on the cell writes, or moves away, or halts and leaves the cell blank. -/
def MachineCell.update (s : Γ) (h i : Option Λ) : MachineCell Γ Λ :=
  match h with
  | none => .cell s i
  | some q =>
    match M q s with
    | none => 0
    | some (_, .move _) => .cell s i
    | some (q', .write s') => .cell s' (some q')

/-- The table of the rule of the machine `M` on the window of the five cells `x - 2, …, x + 2`. -/
def MachineCell.table (a b c d e : MachineCell Γ Λ) : MachineCell Γ Λ :=
  match c with
  | none =>
    if (d matches .leftEnd) && !(e matches none) then .leftEnd
    else if (b matches .rightEnd) && !(a matches none) then .rightEnd
    else 0
  | .leftEnd =>
    if (d matches none) || ((d matches .cell _ _) && (e matches none)) then 0
    else .cell default (MachineCell.incoming M b d)
  | .rightEnd =>
    if (b matches none) || ((b matches .cell _ _) && (a matches none)) then 0
    else .cell default (MachineCell.incoming M b d)
  | .cell s h =>
    if (b matches none) || (d matches none) || ((b matches .cell _ _) && (a matches none))
        || ((d matches .cell _ _) && (e matches none)) then 0
    else MachineCell.update M s h (MachineCell.incoming M b d)

/-- **The rule of radius two of the machine `M`**. -/
def RadiusRule.ofTM0 : RadiusRule 2 (MachineCell Γ Λ) :=
  fun w => MachineCell.table M (w 0) (w 1) (w 2) (w 3) (w 4)

/-- The rule of a machine is quiescent. -/
theorem RadiusRule.quiescent_ofTM0 : (RadiusRule.ofTM0 M).Quiescent := rfl

end Rule

/-- **The finite configuration with the word `l`** at the cells `0, 1, …`. -/
noncomputable def ofWord {α : Type*} [Zero α] (l : List α) : ℤ →₀ α :=
  Finsupp.onFinset (Finset.Ico (0 : ℤ) l.length)
    (fun i => if 0 ≤ i then l.getD i.toNat 0 else 0)
    (fun i hi => by
      rw [Finset.mem_Ico]
      by_contra hc
      apply hi
      split_ifs with h
      · exact List.getD_eq_default _ _ (by omega)
      · rfl)

/-- The configuration of a word holds its `i`-th letter at the cell `i`, for `0 ≤ i < l.length`,
and `0` elsewhere. -/
theorem ofWord_apply {α : Type*} [Zero α] (l : List α) (i : ℤ) :
    ofWord l i = if 0 ≤ i then l.getD i.toNat 0 else 0 :=
  Finsupp.onFinset_apply

/-- **The start word** of the input `l`: the left end, the input with the head on its first cell
(a blank cell when it is empty), and the right end. -/
def startWord [Inhabited Γ] [Inhabited Λ] (l : List Γ) : List (MachineCell Γ Λ) :=
  .leftEnd :: .cell l.headI (some default) ::
    (l.tail.map (fun s => .cell s none) ++ [.rightEnd])

namespace RadiusRule

variable [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)

open MachineCell

private theorem finMap_ofTM0 (u : ℤ →₀ MachineCell Γ Λ) (x : ℤ) :
    (ofTM0 M).finMap (quiescent_ofTM0 M) u x =
      table M (u (x - 2)) (u (x - 1)) (u x) (u (x + 1)) (u (x + 2)) := by
  have h : ∀ a b : ℤ, a = b → u a = u b := fun _ _ e => congrArg u e
  rw [finMap_apply]
  change table M (u (x - 2 + 0)) (u (x - 2 + 1)) (u (x - 2 + 2)) (u (x - 2 + 3))
    (u (x - 2 + 4)) = _
  rw [h (x - 2 + 0) (x - 2) (by ring), h (x - 2 + 1) (x - 1) (by ring),
    h (x - 2 + 2) x (by ring), h (x - 2 + 3) (x + 1) (by ring), h (x - 2 + 4) (x + 2) (by ring)]

/-! ### The shape of a running configuration -/

/-- The two ends at time `t` of an input of length `n`, with the tape cells `A`, `H` between. -/
private def shape (n t : ℕ) (A : ℤ → Γ) (H : ℤ → Option Λ) (x : ℤ) : MachineCell Γ Λ :=
  if x = -t then leftEnd
  else if x = n + 1 + t then rightEnd
  else if -t < x ∧ x < n + 1 + t then cell (A x) (H x)
  else 0

omit [Inhabited Γ] [Inhabited Λ] in
private theorem shape_left {n t : ℕ} {A : ℤ → Γ} {H : ℤ → Option Λ} {x : ℤ} (h : x = -t) :
    shape n t A H x = leftEnd := ite_eq_left h

omit [Inhabited Γ] [Inhabited Λ] in
private theorem shape_right {n t : ℕ} {A : ℤ → Γ} {H : ℤ → Option Λ} {x : ℤ}
    (h : x = n + 1 + t) : shape n t A H x = rightEnd := by
  unfold shape
  rw [ite_eq_right (by omega), ite_eq_left h]

omit [Inhabited Γ] [Inhabited Λ] in
private theorem shape_inner {n t : ℕ} {A : ℤ → Γ} {H : ℤ → Option Λ} {x : ℤ}
    (h₁ : -t < x) (h₂ : x < n + 1 + t) : shape n t A H x = cell (A x) (H x) := by
  unfold shape
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h₁, h₂⟩]

omit [Inhabited Γ] [Inhabited Λ] in
private theorem shape_out {n t : ℕ} {A : ℤ → Γ} {H : ℤ → Option Λ} {x : ℤ}
    (h : x < -t ∨ n + 1 + t < x) : shape n t A H x = 0 := by
  unfold shape
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

omit [Inhabited Γ] [Inhabited Λ] in
private theorem shape_eq_leftEnd {n t : ℕ} {A : ℤ → Γ} {H : ℤ → Option Λ} {x : ℤ}
    (h : shape n t A H x = leftEnd) : x = -t := by
  by_contra hx
  unfold shape at h
  rw [ite_eq_right hx] at h
  split_ifs at h <;> cases h

omit [Inhabited Γ] [Inhabited Λ] in
private theorem shape_eq_rightEnd {n t : ℕ} {A : ℤ → Γ} {H : ℤ → Option Λ} {x : ℤ}
    (h : shape n t A H x = rightEnd) : x = n + 1 + t := by
  by_contra hx
  unfold shape at h
  rw [ite_eq_right hx] at h
  split_ifs at h <;> cases h

omit [Inhabited Γ] [Inhabited Λ] in
private theorem shape_ne_zero {n t : ℕ} {A : ℤ → Γ} {H : ℤ → Option Λ} {x : ℤ}
    (h₁ : -t ≤ x) (h₂ : x ≤ n + 1 + t) : shape n t A H x ≠ 0 := by
  unfold shape
  split_ifs with _ _ h
  · exact fun e => by cases e
  · exact fun e => by cases e
  · exact fun e => by cases e
  · omega

/-! ### The table on the windows that occur -/

omit [Inhabited Γ] [Inhabited Λ] in
private theorem eq_some_of_ne_zero {a : MachineCell Γ Λ} (ha : a ≠ 0) :
    ∃ v, a = (some v : Option (Bool ⊕ (Γ × Option Λ))) :=
  Option.ne_none_iff_exists'.mp ha

private theorem table_cell {a b d e : MachineCell Γ Λ} (s : Γ) (h : Option Λ)
    (hb : b = leftEnd ∨ (∃ s' h', b = cell s' h') ∧ a ≠ 0)
    (hd : d = rightEnd ∨ (∃ s' h', d = cell s' h') ∧ e ≠ 0) :
    table M a b (cell s h) d e = update M s h (incoming M b d) := by
  rcases hb with rfl | ⟨⟨s₁, h₁, rfl⟩, ha⟩ <;> rcases hd with rfl | ⟨⟨s₂, h₂, rfl⟩, he⟩
  · rfl
  · obtain ⟨v, rfl⟩ := eq_some_of_ne_zero he
    rfl
  · obtain ⟨v, rfl⟩ := eq_some_of_ne_zero ha
    rfl
  · obtain ⟨v, rfl⟩ := eq_some_of_ne_zero ha
    obtain ⟨w, rfl⟩ := eq_some_of_ne_zero he
    rfl

private theorem table_left {a b e : MachineCell Γ Λ} (s : Γ) (h : Option Λ) (he : e ≠ 0) :
    table M a b leftEnd (cell s h) e = cell default (incoming M b (cell s h)) := by
  obtain ⟨v, rfl⟩ := eq_some_of_ne_zero he
  rfl

private theorem table_right {a d e : MachineCell Γ Λ} (s : Γ) (h : Option Λ) (ha : a ≠ 0) :
    table M a (cell s h) rightEnd d e = cell default (incoming M (cell s h) d) := by
  obtain ⟨v, rfl⟩ := eq_some_of_ne_zero ha
  rfl

private theorem table_zero_left {a b e : MachineCell Γ Λ} (he : e ≠ 0) :
    table M a b 0 leftEnd e = leftEnd := by
  obtain ⟨v, rfl⟩ := eq_some_of_ne_zero he
  rfl

private theorem table_zero_right {a d e : MachineCell Γ Λ} (ha : a ≠ 0) (hd : d ≠ leftEnd) :
    table M a rightEnd 0 d e = rightEnd := by
  obtain ⟨v, rfl⟩ := eq_some_of_ne_zero ha
  rcases (d : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩
  · rfl
  · exact absurd rfl hd
  · rfl
  · rfl

private theorem table_zero {a b d e : MachineCell Γ Λ} (hd : d ≠ leftEnd) (hb : b ≠ rightEnd) :
    table M a b 0 d e = 0 := by
  rcases (d : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;>
    rcases (b : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;>
    first | rfl | exact absurd rfl hd | exact absurd rfl hb

private theorem table_blank_left {a c d e : MachineCell Γ Λ} (hc : c ≠ leftEnd)
    (hd : d ≠ leftEnd) : table M a 0 c d e = 0 := by
  rcases (c : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩
  · exact table_zero M hd (fun h => by cases h)
  · exact absurd rfl hc
  · rfl
  · rfl

private theorem table_blank_right {a b c e : MachineCell Γ Λ} (hc : c ≠ rightEnd)
    (hb : b ≠ rightEnd) : table M a b c 0 e = 0 := by
  rcases (c : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩
  · exact table_zero M (fun h => by cases h) hb
  · rfl
  · exact absurd rfl hc
  · rcases (b : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;> rfl

private theorem table_blank_two_left {b c d e : MachineCell Γ Λ} (hc : c ≠ leftEnd)
    (hd : d ≠ leftEnd) (hb : c ≠ 0 → b = 0 ∨ ∃ s h, b = cell s h) :
    table M 0 b c d e = 0 := by
  rcases (c : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨s, h⟩
  · change table M 0 b 0 d e = 0
    rcases (d : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;>
      rcases (b : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;>
      first | rfl | exact absurd rfl hd
  · exact absurd rfl hc
  · rcases hb (fun h => by cases h) with rfl | ⟨_, _, rfl⟩ <;> rfl
  · rcases hb (fun h => by cases h) with rfl | ⟨_, _, rfl⟩
    · rfl
    · rcases (d : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;> rfl

private theorem table_blank_two_right {a b c d : MachineCell Γ Λ} (hc : c ≠ rightEnd)
    (hb : b ≠ rightEnd) (hd : c ≠ 0 → d = 0 ∨ ∃ s h, d = cell s h) :
    table M a b c d 0 = 0 := by
  rcases (c : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨s, h⟩
  · change table M a b 0 d 0 = 0
    rcases (d : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;>
      rcases (b : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;>
      first | rfl | exact absurd rfl hb
  · rcases hd (fun h => by cases h) with rfl | ⟨_, _, rfl⟩ <;> rfl
  · exact absurd rfl hc
  · rcases hd (fun h => by cases h) with rfl | ⟨_, _, rfl⟩
    · rcases (b : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;> rfl
    · rcases (b : Option (Bool ⊕ (Γ × Option Λ))) with _ | (_ | _) | ⟨_, _⟩ <;>
        rcases (a : Option (Bool ⊕ (Γ × Option Λ))) with _ | _ <;> rfl

/-! ### One step of a configuration of that shape -/

/-- The state arriving at the cell `x` from its two neighbours on the tape. -/
private def arriving (A : ℤ → Γ) (H : ℤ → Option Λ) (x : ℤ) : Option Λ :=
  incoming M (cell (A (x - 1)) (H (x - 1))) (cell (A (x + 1)) (H (x + 1)))

private theorem step_shape {n t : ℕ} (hn : 1 ≤ n) {A : ℤ → Γ} {H : ℤ → Option Λ}
    (hA : ∀ y : ℤ, ¬(-t < y ∧ y < n + 1 + t) → A y = default)
    (hH : ∀ y : ℤ, ¬(-t < y ∧ y < n + 1 + t) → H y = none) (x : ℤ) :
    table M (shape n t A H (x - 2)) (shape n t A H (x - 1)) (shape n t A H x)
        (shape n t A H (x + 1)) (shape n t A H (x + 2)) =
      if x = -(t + 1 : ℕ) then leftEnd
      else if x = n + 1 + (t + 1 : ℕ) then rightEnd
      else if -(t + 1 : ℕ) < x ∧ x < n + 1 + (t + 1 : ℕ) then
        update M (A x) (H x) (arriving M A H x)
      else 0 := by
  have hout : ∀ y : ℤ, ¬(-t < y ∧ y < n + 1 + t) → update M (A y) (H y) (arriving M A H y) =
      cell default (arriving M A H y) := fun y hy => by
    rw [hA y hy, hH y hy]
    rfl
  rcases lt_trichotomy x (-(t + 1 : ℕ)) with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      shape_out (x := x) (by omega), shape_out (x := x + 1) (by omega),
      shape_out (x := x - 1) (by omega)]
    exact table_zero M (fun h => by cases h) (fun h => by cases h)
  · rw [ite_eq_left h, shape_out (x := x) (by omega), shape_left (x := x + 1) (by omega)]
    exact table_zero_left M (shape_ne_zero (by omega) (by omega))
  by_cases hl : x = -t
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      hout x (by omega), shape_left hl, shape_out (x := x - 1) (by omega),
      shape_inner (x := x + 1) (by omega) (by omega),
      table_left M _ _ (shape_ne_zero (by omega) (by omega))]
    unfold arriving
    rw [hH (x - 1) (by omega)]
    rfl
  rcases lt_trichotomy x (n + 1 + t) with hr | hr | hr
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      shape_inner (x := x) (by omega) hr]
    have hb : incoming M (shape n t A H (x - 1)) (shape n t A H (x + 1)) =
        arriving M A H x := by
      unfold arriving
      by_cases h₁ : x - 1 = -t
      · rw [shape_left h₁, hH (x - 1) (by omega)]
        by_cases h₂ : x + 1 = n + 1 + t
        · rw [shape_right h₂, hH (x + 1) (by omega)]
          rfl
        · rw [shape_inner (x := x + 1) (by omega) (by omega)]
          rfl
      · rw [shape_inner (x := x - 1) (by omega) (by omega)]
        by_cases h₂ : x + 1 = n + 1 + t
        · rw [shape_right h₂, hH (x + 1) (by omega)]
          rfl
        · rw [shape_inner (x := x + 1) (by omega) (by omega)]
    rw [← hb]
    refine table_cell M _ _ ?_ ?_
    · by_cases h₁ : x - 1 = -t
      · exact .inl (shape_left h₁)
      · exact .inr ⟨⟨_, _, shape_inner (by omega) (by omega)⟩,
          shape_ne_zero (by omega) (by omega)⟩
    · by_cases h₂ : x + 1 = n + 1 + t
      · exact .inl (shape_right h₂)
      · exact .inr ⟨⟨_, _, shape_inner (by omega) (by omega)⟩,
          shape_ne_zero (by omega) (by omega)⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      hout x (by omega), shape_right hr, shape_inner (x := x - 1) (by omega) (by omega),
      shape_out (x := x + 1) (by omega),
      table_right M _ _ (shape_ne_zero (by omega) (by omega))]
    unfold arriving
    rw [hH (x + 1) (by omega)]
    rfl
  · by_cases h₂ : x = n + 1 + (t + 1 : ℕ)
    · rw [ite_eq_right (by omega), ite_eq_left h₂, shape_out (x := x) (by omega),
        shape_right (x := x - 1) (by omega), shape_out (x := x + 1) (by omega)]
      exact table_zero_right M (shape_ne_zero (by omega) (by omega)) (fun h => by cases h)
    · rw [ite_eq_right (by omega), ite_eq_right h₂, ite_eq_right (by omega),
        shape_out (x := x) (by omega), shape_out (x := x - 1) (by omega),
        shape_out (x := x + 1) (by omega)]
      exact table_zero M (fun h => by cases h) (fun h => by cases h)

/-! ### The orbit of a start configuration -/

/-- The head at the cell `p` in the state `q`. -/
private def headAt (p : ℤ) (q : Λ) (x : ℤ) : Option Λ := if x = p then some q else none

/-- After `t` steps the orbit of the start configuration of `l` shows the configuration `c` of the
machine, with the head at a cell strictly between the ends and the tape blank from the ends on. -/
private def Tracks (l : List Γ) (t : ℕ) (c : TM0.Cfg Γ Λ) : Prop :=
  ∃ p : ℤ, (-t < p ∧ p < max l.length 1 + 1 + t) ∧
    (∀ y : ℤ, ¬(-t < y ∧ y < max l.length 1 + 1 + t) → c.Tape.nth (y - p) = default) ∧
    ∀ x, ((ofTM0 M).finMap (quiescent_ofTM0 M))^[t] (ofWord (startWord l)) x =
      shape (max l.length 1) t (fun y => c.Tape.nth (y - p)) (headAt p c.q) x

private theorem nth_mk₁_neg (l : List Γ) (m : ℕ) :
    (Tape.mk₁ l).nth (-(m + 1 : ℕ)) = default := by
  change (ListBlank.mk ([] : List Γ)).nth m = default
  rw [ListBlank.nth_mk]
  rfl

private theorem nth_mk₁_nat (l : List Γ) (k : ℕ) : (Tape.mk₁ l).nth k = l.getI k := by
  unfold Tape.mk₁ Tape.mk₂
  rw [Tape.mk'_nth_nat, ListBlank.nth_mk]

private theorem tracks_init (l : List Γ) : Tracks M l 0 (TM0.init l) := by
  refine ⟨1, ⟨by omega, by omega⟩, fun y hy => ?_, fun x => ?_⟩
  · change (Tape.mk₁ l).nth (y - 1) = default
    by_cases h : y ≤ 0
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, y - 1 = -(m + 1 : ℕ) := ⟨(-y).toNat, by omega⟩
      rw [hm, nth_mk₁_neg]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, y - 1 = k := ⟨(y - 1).toNat, by omega⟩
      rw [hk, nth_mk₁_nat, List.getI_eq_default _ (by omega)]
  · rw [Function.iterate_zero_apply, ofWord_apply]
    change _ = shape (max l.length 1) 0 (fun y => (Tape.mk₁ l).nth (y - 1))
      (headAt 1 (default : Λ)) x
    have hlen : l.tail.length + 1 = max l.length 1 := by
      rw [List.length_tail]
      omega
    by_cases hx : 0 ≤ x
    swap
    · rw [ite_eq_right hx, shape_out (by omega)]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    rw [ite_eq_left hx, Int.toNat_natCast]
    match k with
    | 0 =>
      rw [shape_left (by omega)]
      rfl
    | 1 =>
      rw [shape_inner (by omega) (by omega)]
      change cell l.headI (some default) = cell ((Tape.mk₁ l).nth 0) (some default)
      cases l <;> rfl
    | k + 2 =>
      change (l.tail.map (fun s => (cell s none : MachineCell Γ Λ)) ++ [rightEnd]).getD k 0 = _
      rcases lt_trichotomy k l.tail.length with hk | hk | hk
      · have hnth : (Tape.mk₁ l).nth (((k + 2 : ℕ) : ℤ) - 1) = l.tail[k] := by
          rw [show ((k + 2 : ℕ) : ℤ) - 1 = (k + 1 : ℕ) by omega, nth_mk₁_nat,
            List.getI_eq_getElem _ (by rw [List.length_tail] at hk; omega), List.getElem_tail]
        rw [shape_inner (by omega) (by omega), hnth,
          List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map]; omega),
          List.getElem_append_left (by rw [List.length_map]; exact hk), List.getElem_map]
        unfold headAt
        rw [ite_eq_right (by omega)]
      · rw [shape_right (by omega),
          List.getD_eq_getElem _ _ (by
            rw [List.length_append, List.length_map, List.length_singleton]; omega),
          List.getElem_append_right (by rw [List.length_map]; omega),
          List.getElem_singleton]
      · rw [shape_out (by omega), List.getD_eq_default _ _ (by
          rw [List.length_append, List.length_map, List.length_singleton]; omega)]

private theorem tracks_step {l : List Γ} {t : ℕ} {c c' : TM0.Cfg Γ Λ} (h : Tracks M l t c)
    (hc : TM0.step M c = some c') : Tracks M l (t + 1) c' := by
  obtain ⟨p, ⟨hp₁, hp₂⟩, hblank, horbit⟩ := h
  obtain ⟨q, T⟩ := c
  dsimp only at hblank horbit
  obtain ⟨⟨q', a⟩, hM, rfl⟩ := Option.map_eq_some_iff.mp hc
  change M q T.head = some (q', a) at hM
  have hAp : T.nth (p - p) = T.head := by rw [sub_self, Tape.nth_zero]
  have hnext : ∀ x, ((ofTM0 M).finMap (quiescent_ofTM0 M))^[t + 1] (ofWord (startWord l)) x =
      if x = -(t + 1 : ℕ) then leftEnd
      else if x = max l.length 1 + 1 + (t + 1 : ℕ) then rightEnd
      else if -(t + 1 : ℕ) < x ∧ x < max l.length 1 + 1 + (t + 1 : ℕ) then
        update M (T.nth (x - p)) (headAt p q x)
          (arriving M (fun y => T.nth (y - p)) (headAt p q) x)
      else 0 := fun x => by
    rw [Function.iterate_succ_apply', finMap_ofTM0, horbit, horbit, horbit, horbit, horbit]
    exact step_shape M (by omega) hblank
      (fun y hy => ite_eq_right (by rintro rfl; exact hy ⟨hp₁, hp₂⟩)) x
  -- it is enough to follow the machine on every cell of the tape
  suffices key : ∃ p' : ℤ, (p - 1 ≤ p' ∧ p' ≤ p + 1) ∧
      (∀ y, y ≠ p → (match a with
        | .move d => T.move d
        | .write s => T.write s).nth (y - p') = T.nth (y - p)) ∧
      ∀ x, update M (T.nth (x - p)) (headAt p q x)
          (arriving M (fun y => T.nth (y - p)) (headAt p q) x) =
        cell ((match a with
          | .move d => T.move d
          | .write s => T.write s).nth (x - p')) (headAt p' q' x) by
    obtain ⟨p', ⟨hl, hr⟩, hA, hup⟩ := key
    refine ⟨p', ⟨by omega, by omega⟩, fun y hy => ?_, fun x => ?_⟩
    · exact (hA y (by omega)).trans (hblank y (by omega))
    · rw [hnext, shape]
      simp only [hup]
      rfl
  have harr : ∀ x, arriving M (fun y => T.nth (y - p)) (headAt p q) x =
      match a with
      | .move .left => if x + 1 = p then some q' else none
      | .move .right => if x - 1 = p then some q' else none
      | .write _ => none := fun x => by
    unfold arriving headAt
    by_cases h₁ : x + 1 = p
    · have h₂ : x - 1 ≠ p := by omega
      rw [ite_eq_left h₁, ite_eq_right h₂, h₁]
      simp only [incoming, hAp, hM]
      rcases a with (_ | _) | s <;> simp [h₂]
    · by_cases h₂ : x - 1 = p
      · rw [ite_eq_right h₁, ite_eq_left h₂, h₂]
        simp only [incoming, hAp, hM]
        rcases a with (_ | _) | s <;> simp [h₁]
      · rw [ite_eq_right h₁, ite_eq_right h₂]
        simp only [incoming]
        rcases a with (_ | _) | s <;> simp [h₁, h₂]
  rcases a with (_ | _) | s
  · have hnth : ∀ y, (T.move .left).nth (y - (p - 1)) = T.nth (y - p) := fun y => by
      rw [Tape.move_left_nth]
      congr 1
      ring
    refine ⟨p - 1, ⟨by omega, by omega⟩, fun y _ => hnth y, fun x => ?_⟩
    dsimp only
    rw [harr, hnth]
    unfold headAt
    by_cases hx : x = p
    · subst hx
      simp only [↓reduceIte, update, hAp, hM]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have : (x + 1 = p) = (x = p - 1) := propext (by omega)
      simp only [ite_eq_right hx, update, this]
  · have hnth : ∀ y, (T.move .right).nth (y - (p + 1)) = T.nth (y - p) := fun y => by
      rw [Tape.move_right_nth]
      congr 1
      ring
    refine ⟨p + 1, ⟨by omega, by omega⟩, fun y _ => hnth y, fun x => ?_⟩
    dsimp only
    rw [harr, hnth]
    unfold headAt
    by_cases hx : x = p
    · subst hx
      simp only [↓reduceIte, update, hAp, hM]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have : (x - 1 = p) = (x = p + 1) := propext (by omega)
      simp only [ite_eq_right hx, update, this]
  · have hnth : ∀ y, (T.write s).nth (y - p) = if y = p then s else T.nth (y - p) := fun y => by
      rw [Tape.write_nth]
      simp only [sub_eq_zero]
    refine ⟨p, ⟨by omega, by omega⟩, fun y hy => (hnth y).trans (ite_eq_right hy), fun x => ?_⟩
    dsimp only
    rw [harr, hnth]
    unfold headAt
    by_cases hx : x = p
    · subst hx
      simp only [↓reduceIte, update, hAp, hM]
    · simp only [ite_eq_right hx, update]

private theorem tracks_reaches {l : List Γ} {c : TM0.Cfg Γ Λ}
    (h : StateTransition.Reaches (TM0.step M) (TM0.init l) c) : ∃ t, Tracks M l t c := by
  induction h with
  | refl => exact ⟨0, tracks_init M l⟩
  | tail _ hstep ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t + 1, tracks_step M ht hstep⟩

/-- A machine that halts gives the zero configuration from some time on. -/
private theorem eventually_zero {l : List Γ} {t : ℕ} {c : TM0.Cfg Γ Λ} (h : Tracks M l t c)
    (hc : TM0.step M c = none) :
    ∃ T, ∀ k, T ≤ k → ((ofTM0 M).finMap (quiescent_ofTM0 M))^[k] (ofWord (startWord l)) = 0 := by
  obtain ⟨p, ⟨hp₁, hp₂⟩, hblank, horbit⟩ := h
  obtain ⟨q, T⟩ := c
  dsimp only at hblank horbit
  have hM : M q T.head = none := Option.map_eq_none_iff.mp hc
  have hAp : T.nth (p - p) = T.head := by rw [sub_self, Tape.nth_zero]
  set n := max l.length 1 with hn
  set A : ℤ → Γ := fun y => T.nth (y - p) with hAdef
  set F := (ofTM0 M).finMap (quiescent_ofTM0 M) with hF
  set s₀ := ofWord (startWord (Λ := Λ) l) with hs₀
  have hA : ∀ k : ℕ, ∀ y : ℤ, ¬(-(t + k : ℕ) < y ∧ y < n + 1 + (t + k : ℕ)) → A y = default :=
    fun k y hy => hblank y (by omega)
  -- the zeros spread from the head by two cells a step
  have hole : ∀ k : ℕ, ∀ x, F^[t + 1 + k] s₀ x =
      if p - 2 * k ≤ x ∧ x ≤ p + 2 * k then 0
      else shape n (t + 1 + k) A (fun _ => none) x := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [Nat.add_zero, Function.iterate_succ_apply', hF, finMap_ofTM0, ← hF, horbit, horbit,
        horbit, horbit, horbit]
      rw [step_shape M (by omega) (H := headAt p q) hblank
        (fun y hy => ite_eq_right (by rintro rfl; exact hy ⟨hp₁, hp₂⟩)) x]
      have harr : ∀ y, arriving M A (headAt p q) y = none := fun y => by
        unfold arriving headAt
        by_cases h₁ : y + 1 = p
        · have h₂ : y - 1 ≠ p := by omega
          rw [ite_eq_left h₁, ite_eq_right h₂, h₁]
          simp only [incoming, hAdef, hAp, hM]
        · by_cases h₂ : y - 1 = p
          · rw [ite_eq_right h₁, ite_eq_left h₂, h₂]
            simp only [incoming, hAdef, hAp, hM]
          · rw [ite_eq_right h₁, ite_eq_right h₂]
            rfl
      rw [harr]
      by_cases hx : x = p
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_left (by omega)]
        unfold headAt
        rw [ite_eq_left hx, hx]
        simp only [update, hAp, hM]
      · rw [ite_eq_right (show ¬(p - 2 * ((0 : ℕ) : ℤ) ≤ x ∧ x ≤ p + 2 * ((0 : ℕ) : ℤ)) by omega),
          shape]
        unfold headAt
        rw [ite_eq_right hx]
        rfl
    | succ k ih =>
      intro x
      rw [show t + 1 + (k + 1) = (t + 1 + k) + 1 by omega, Function.iterate_succ_apply', hF,
        finMap_ofTM0, ← hF]
      generalize hu : F^[t + 1 + k] s₀ = u at ih ⊢
      have hin : ∀ y, p - 2 * k ≤ y → y ≤ p + 2 * k → u y = 0 := fun y h₁ h₂ =>
        (ih y).trans (ite_eq_left ⟨h₁, h₂⟩)
      have hex : ∀ y, ¬(p - 2 * k ≤ y ∧ y ≤ p + 2 * k) →
          u y = shape n (t + 1 + k) A (fun _ => none) y := fun y hy =>
        (ih y).trans (ite_eq_right hy)
      have hnL : ∀ y : ℤ, (¬(p - 2 * k ≤ y ∧ y ≤ p + 2 * k) → y ≠ -(t + 1 + k : ℕ)) →
          u y ≠ leftEnd := fun y hy e => by
        by_cases h : p - 2 * k ≤ y ∧ y ≤ p + 2 * k
        · rw [hin y h.1 h.2] at e
          cases e
        · exact hy h (shape_eq_leftEnd ((hex y h).symm.trans e))
      have hnR : ∀ y : ℤ, (¬(p - 2 * k ≤ y ∧ y ≤ p + 2 * k) → y ≠ n + 1 + (t + 1 + k : ℕ)) →
          u y ≠ rightEnd := fun y hy e => by
        by_cases h : p - 2 * k ≤ y ∧ y ≤ p + 2 * k
        · rw [hin y h.1 h.2] at e
          cases e
        · exact hy h (shape_eq_rightEnd ((hex y h).symm.trans e))
      have hcell : ∀ y : ℤ, ¬(p - 2 * k ≤ y ∧ y ≤ p + 2 * k) → -(t + 1 + k : ℕ) < y →
          y < n + 1 + (t + 1 + k : ℕ) → ∃ s h, u y = cell s h := fun y h₀ h₁ h₂ =>
        ⟨_, _, (hex y h₀).trans (shape_inner h₁ h₂)⟩
      have hsupp : ∀ y : ℤ, ¬(p - 2 * k ≤ y ∧ y ≤ p + 2 * k) → u y ≠ 0 →
          -(t + 1 + k : ℕ) ≤ y ∧ y ≤ n + 1 + (t + 1 + k : ℕ) := fun y h₀ h => by
        by_contra hc
        exact h ((hex y h₀).trans (shape_out (by omega)))
      by_cases h0 : p - 2 * k ≤ x ∧ x ≤ p + 2 * k
      · rw [ite_eq_left (show p - 2 * ((k + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ p + 2 * ((k + 1 : ℕ) : ℤ) by
          omega), hin x h0.1 h0.2]
        exact table_zero M (hnL _ (by omega)) (hnR _ (by omega))
      by_cases h1 : p - 2 * ((k + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ p + 2 * ((k + 1 : ℕ) : ℤ)
      swap
      · rw [ite_eq_right h1, hex (x - 2) (by omega), hex (x - 1) (by omega), hex x h0,
          hex (x + 1) (by omega), hex (x + 2) (by omega),
          step_shape M (by omega) (fun y hy => hA (1 + k) y (by omega)) (fun _ _ => rfl) x, shape]
        rfl
      rw [ite_eq_left h1]
      have : x = p + 2 * k + 1 ∨ x = p + 2 * k + 2 ∨ x = p - 2 * k - 1 ∨ x = p - 2 * k - 2 := by
        omega
      rcases this with hx | hx | hx | hx
      · rw [hin (x - 1) (by omega) (by omega)]
        exact table_blank_left M (hnL _ (by omega)) (hnL _ (by omega))
      · rw [hin (x - 2) (by omega) (by omega)]
        refine table_blank_two_left M (hnL _ (by omega)) (hnL _ (by omega)) fun hx0 => ?_
        have := hsupp x h0 hx0
        exact .inr (hcell (x - 1) (by omega) (by omega) (by omega))
      · rw [hin (x + 1) (by omega) (by omega)]
        exact table_blank_right M (hnR _ (by omega)) (hnR _ (by omega))
      · rw [hin (x + 2) (by omega) (by omega)]
        refine table_blank_two_right M (hnR _ (by omega)) (hnR _ (by omega)) fun hx0 => ?_
        have := hsupp x h0 hx0
        exact .inr (hcell (x + 1) (by omega) (by omega) (by omega))
  -- once the zeros have passed both ends nothing is left
  have hzero : F^[t + 1 + (n + 2 * t + 2)] s₀ = 0 := by
    ext x
    rw [hole, zero_apply]
    split_ifs with h
    · rfl
    · exact shape_out (by omega)
  have hF0 : F 0 = 0 := by
    ext x
    rw [hF, finMap_ofTM0]
    rfl
  refine ⟨t + 1 + (n + 2 * t + 2), fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply, hzero, Function.iterate_fixed hF0]

/-- **The start configuration of `l` grows exactly when the machine does not halt on `l`**: it
lies in the growing part under the support diameter iff `TM0.eval M l` is undefined. -/
theorem mem_growingPart_ofTM0_iff (l : List Γ) :
    ofWord (startWord l) ∈ Nonautonomous.GrowingPart
        ((ofTM0 M).finMap (quiescent_ofTM0 M)) supportDiam ↔
      ¬ (TM0.eval M l).Dom := by
  constructor
  · intro hgrow hdom
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp
      (show (StateTransition.eval (TM0.step M) (TM0.init l)).Dom from hdom)
    obtain ⟨hreach, hstop⟩ := StateTransition.mem_eval.mp hb
    obtain ⟨t, ht⟩ := tracks_reaches M hreach
    obtain ⟨T, hT⟩ := eventually_zero M ht hstop
    obtain ⟨k, hk⟩ := hgrow (∑ j ∈ Finset.range T,
      supportDiam (((ofTM0 M).finMap (quiescent_ofTM0 M))^[j] (ofWord (startWord l))))
    by_cases h : k < T
    · exact hk.not_ge (Finset.single_le_sum
        (f := fun j => supportDiam
          (((ofTM0 M).finMap (quiescent_ofTM0 M))^[j] (ofWord (startWord l))))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h))
    · rw [hT k (by omega)] at hk
      simp [supportDiam] at hk
  · intro hdom N
    have hrun : ∀ t, ∃ c, StateTransition.Reaches (TM0.step M) (TM0.init l) c ∧
        Tracks M l t c := by
      intro t
      induction t with
      | zero => exact ⟨_, Relation.ReflTransGen.refl, tracks_init M l⟩
      | succ t ih =>
        obtain ⟨c, hreach, ht⟩ := ih
        cases hc : TM0.step M c with
        | none =>
          exact absurd (show (StateTransition.eval (TM0.step M) (TM0.init l)).Dom from
            Part.dom_iff_mem.mpr ⟨c, StateTransition.mem_eval.mpr ⟨hreach, hc⟩⟩) hdom
        | some c' => exact ⟨c', hreach.tail hc, tracks_step M ht hc⟩
    obtain ⟨c, -, p, -, -, horbit⟩ := hrun N
    refine ⟨N, ?_⟩
    have hL : -(N : ℤ) ∈
        (((ofTM0 M).finMap (quiescent_ofTM0 M))^[N] (ofWord (startWord l))).support := by
      rw [Finsupp.mem_support_iff, horbit, shape_left rfl]
      exact fun e => by cases e
    have hR : (max l.length 1 : ℕ) + 1 + (N : ℤ) ∈
        (((ofTM0 M).finMap (quiescent_ofTM0 M))^[N] (ofWord (startWord l))).support := by
      rw [Finsupp.mem_support_iff, horbit, shape_right rfl]
      exact fun e => by cases e
    have h₁ := Finset.min'_le _ _ hL
    have h₂ := Finset.le_max' _ _ hR
    unfold supportDiam
    rw [dite_eq_left ⟨_, hL⟩]
    omega

/-- **Both cases occur**: over one symbol and one state, the start configuration of the empty word
does not grow for the machine that halts at once, and grows for the machine that writes for
ever. -/
theorem mem_growingPart_ofTM0_both :
    ofWord (startWord []) ∉ Nonautonomous.GrowingPart
        ((ofTM0 (fun _ _ => none : TM0.Machine Unit Unit)).finMap (quiescent_ofTM0 _))
        supportDiam ∧
      ofWord (startWord []) ∈ Nonautonomous.GrowingPart
        ((ofTM0 (fun _ _ => some ((), .write ()) : TM0.Machine Unit Unit)).finMap
          (quiescent_ofTM0 _)) supportDiam := by
  constructor
  · refine fun h => (mem_growingPart_ofTM0_iff _ _).mp h ?_
    change (StateTransition.eval (TM0.step
      (fun _ _ => none : TM0.Machine Unit Unit)) (TM0.init [])).Dom
    exact Part.dom_iff_mem.mpr ⟨_, StateTransition.mem_eval.mpr
      ⟨Relation.ReflTransGen.refl, rfl⟩⟩
  · refine (mem_growingPart_ofTM0_iff _ _).mpr fun hdom => ?_
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp
      (show (StateTransition.eval (TM0.step
        (fun _ _ => some ((), .write ()) : TM0.Machine Unit Unit)) (TM0.init [])).Dom from hdom)
    exact Option.some_ne_none _ (StateTransition.mem_eval.mp hb).2

end RadiusRule

end ECA

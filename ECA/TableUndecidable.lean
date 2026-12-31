module

public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
public import ECA.WalledMachine
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-!
# No algorithm decides from a rule's table whether some finite state grows ([RuleSpace] §3)

A local rule of radius one over the states `0, …, q` is given by a table, a list of numbers read in
base `q + 1`. This module shows that no algorithm decides, from `q` and the table, whether the rule
is quiescent and some finite configuration has unbounded support diameter.

The reduction is from the halting problem. For a word `l`, the rule of radius one of a universal
Turing machine and `l` (`ECA/WalledMachine.lean`) keeps a finite list of states closed, those whose
writing head has at most `l.length` letters behind it. The table of the rule on that list is
computed from `l`, and the finite rule it gives has a growing finite configuration exactly when the
machine halts on `l`. The universal machine is `Turing.TM0.Universal.M₀'` of `cslib-frontier`.

K. Culik II and S. Yu, *Undecidability of CA classification schemes*, Complex Systems 2 (1988),
177–190, decide related classes undecidable by segments that run a machine. The construction here
is different: a segment restarts its machine and grows only when the machine halts.

## Main definitions

* `RadiusRule.ofTable`: the rule of radius one over `0, …, q` with a given table.

## Main results

* `RadiusRule.exists_ofTable_eq`: every rule of radius one over `0, …, q` has a table.
* `RadiusRule.not_computablePred_growingPart_ofTable`: whether some finite configuration grows is
  not decidable from `q` and the table.
-/

@[expose] public section

namespace ECA

open Turing TM0.Universal

/-! ### The tables of radius one -/

/-- **The rule of radius one over the states `0, …, q` with the table `t`**, read in base
`q + 1`. -/
def RadiusRule.ofTable (q : ℕ) (t : List ℕ) : RadiusRule 1 (Fin (q + 1)) := fun w =>
  Fin.ofNat (q + 1) (t.getD ((w 0).val * (q + 1) ^ 2 + (w 1).val * (q + 1) + (w 2).val) 0)

private theorem digits {N a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N) :
    a * N ^ 2 + b * N + c < N ^ 3 ∧ (a * N ^ 2 + b * N + c) / N ^ 2 = a ∧
      (a * N ^ 2 + b * N + c) / N % N = b ∧ (a * N ^ 2 + b * N + c) % N = c := by
  have hN : 0 < N := by omega
  have hn : a * N ^ 2 + b * N + c = c + (b + a * N) * N := by ring
  have hlow : b * N + c < N ^ 2 := by
    have := Nat.mul_le_mul_right N (show b + 1 ≤ N by omega)
    nlinarith
  have hdiv : (a * N ^ 2 + b * N + c) / N = b + a * N := by
    rw [hn, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hc, Nat.zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (N ^ 2) (show a + 1 ≤ N by omega)
    nlinarith
  · rw [show a * N ^ 2 + b * N + c = (b * N + c) + a * N ^ 2 by ring,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
  · rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [hn, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

private theorem ofTable_map_range (q : ℕ) (g : ℕ → ℕ) (w : Fin (2 * 1 + 1) → Fin (q + 1)) :
    RadiusRule.ofTable q ((List.range ((q + 1) ^ 3)).map g) w =
      Fin.ofNat (q + 1)
        (g ((w 0).val * (q + 1) ^ 2 + (w 1).val * (q + 1) + (w 2).val)) := by
  have h := (digits (w 0).isLt (w 1).isLt (w 2).isLt).1
  unfold RadiusRule.ofTable
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map, List.length_range]), List.getElem_map,
    List.getElem_range]

/-- **Every rule of radius one over `0, …, q` has a table**. -/
theorem RadiusRule.exists_ofTable_eq (q : ℕ) (f : RadiusRule 1 (Fin (q + 1))) :
    ∃ t : List ℕ, RadiusRule.ofTable q t = f := by
  refine ⟨(List.range ((q + 1) ^ 3)).map fun n =>
    (f fun j => Fin.ofNat (q + 1) (if j = 0 then n / (q + 1) ^ 2
      else if j = 1 then n / (q + 1) % (q + 1) else n % (q + 1))).val, funext fun w => ?_⟩
  obtain ⟨-, h0, h1, h2⟩ := digits (w 0).isLt (w 1).isLt (w 2).isLt
  have hw : ∀ i : Fin (q + 1), Fin.ofNat (q + 1) i.val = i := fun i =>
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [ofTable_map_range, hw]
  congr 1
  funext j
  fin_cases j
  · exact (congrArg _ (show _ = (w 0).val from h0)).trans (hw _)
  · exact (congrArg _ (show _ = (w 1).val from h1)).trans (hw _)
  · exact (congrArg _ (show _ = (w 2).val from h2)).trans (hw _)

/-! ### The finite list of states of a word -/

private noncomputable instance {Γ Λ : Type*} : DecidableEq (WalledCell Γ Λ) := Classical.decEq _

section States

variable {Γ Λ : Type*} [Finite Γ] [Finite Λ]

/-- The symbols. -/
private noncomputable def symbolList (Γ : Type*) [Finite Γ] : List (WallSymbol Γ) :=
  (Set.finite_univ (α := WallSymbol Γ)).toFinset.toList

/-- The marks that do not count letters. -/
private noncomputable def fixedMarks (Λ : Type*) [Finite Λ] : List (WallMark Λ) :=
  [.headRight, .headLeft, .head .rewind, .head .sweep, .head .back] ++
    (Set.finite_univ (α := Λ)).toFinset.toList.map fun q => .head (.run q)

/-- The marks of a word: a writing head has at most `l.length` letters behind it. -/
private noncomputable def markList (Λ : Type*) [Finite Λ] (l : List Γ) : List (WallMark Λ) :=
  fixedMarks Λ ++ (List.range (l.length + 1)).map fun k => .head (.write k)

/-- The states of a word, the blank one first. -/
private noncomputable def stateList (Λ : Type*) [Finite Λ] (l : List Γ) : List (WalledCell Γ Λ) :=
  0 :: (symbolList Γ).flatMap fun s => (markList Λ l).map fun m => .cell s m

omit [Finite Γ] in
private theorem mem_markList (l : List Γ) (m : WallMark Λ)
    (hm : ∀ k, m = .head (.write k) → k ≤ l.length) : m ∈ markList Λ l := by
  unfold markList fixedMarks
  rw [List.mem_append]
  rcases (m : Bool ⊕ (Λ ⊕ (ℕ ⊕ Option Bool))) with (_ | _) | q | k | (_ | _ | _)
  · exact .inl (List.mem_append_left _ (.tail _ (.head _)))
  · exact .inl (List.mem_append_left _ (.head _))
  · exact .inl (List.mem_append_right _ (List.mem_map.mpr
      ⟨q, Finset.mem_toList.mpr ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ q)), rfl⟩))
  · exact .inr (List.mem_map.mpr
      ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le (hm k rfl)), rfl⟩)
  · exact .inl (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .inl (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  · exact .inl (List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private theorem cell_mem_stateList (l : List Γ) (s : WallSymbol Γ) (m : WallMark Λ)
    (hm : ∀ k, m = .head (.write k) → k ≤ l.length) : .cell s m ∈ stateList Λ l := by
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, ?_, List.mem_map.mpr
    ⟨m, mem_markList l m hm, rfl⟩⟩)
  exact Finset.mem_toList.mpr ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ s))

end States

section Closed

variable {Γ Λ : Type*} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
  (M : TM0.Machine Γ Λ) (l : List Γ)

omit [Finite Γ] [Finite Λ] in
/-- A head made by a head counts at most `l.length` letters. -/
private theorem act_write_le (h : WallHead Λ) (s : WallSymbol Γ)
    {d : Option Bool} {s' : WallSymbol Γ} {h' : WallHead Λ}
    (ha : WalledCell.act M l h s = (some (some (d, s', h')) :
      Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))))
    {k : ℕ} (hk : h' = .write k) : k ≤ l.length := by
  subst hk
  unfold WalledCell.act at ha
  split at ha
  · split at ha <;> cases ha
  all_goals first
    | cases ha
      done
    | (cases ha; exact Nat.min_le_right _ _)
    | (split_ifs at ha <;> cases ha)

/-- The table takes its values in the states of the word. -/
private theorem walledTable_mem (a c b : WalledCell Γ Λ)
    (hc : c ∈ stateList Λ l) : WalledCell.walledTable M l a c b ∈ stateList Λ l := by
  have zero : (0 : WalledCell Γ Λ) ∈ stateList Λ l := List.mem_cons_self
  have side : ∀ (s : WallSymbol Γ) (m : WallMark Λ), m = .headRight ∨ m = .headLeft →
      (.cell s m : WalledCell Γ Λ) ∈ stateList Λ l := fun s m hm =>
    cell_mem_stateList l s m fun k e => by
      rcases hm with rfl | rfl <;> cases e
  have made : ∀ (s t : WallSymbol Γ) (h : WallHead Λ) (s₀ : WallSymbol Γ) (d : Option Bool)
      (s' : WallSymbol Γ) (h' : WallHead Λ),
      WalledCell.act M l h s₀ = (some (some (d, s', h')) :
        Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))) →
      s = t → (.cell s (.head h') : WalledCell Γ Λ) ∈ stateList Λ l :=
    fun s _ h s₀ d s' h' ha _ => cell_mem_stateList l s _ fun k e => by
      cases e
      exact act_write_le M l h s₀ ha rfl
  have carried : ∀ (x : WalledCell Γ Λ) (s : WallSymbol Γ) (d : Option Bool)
      (s' : WallSymbol Γ) (h' : WallHead Λ),
      WalledCell.actOf M l x = (some (some (d, s', h')) :
        Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))) →
      (.cell s (.head h') : WalledCell Γ Λ) ∈ stateList Λ l := by
    intro x s d s' h' hx
    unfold WalledCell.actOf at hx
    split at hx
    · exact made s s _ _ _ _ _ hx rfl
    · cases hx
  unfold WalledCell.walledTable
  split
  · split
    · exact cell_mem_stateList l _ _ fun k e => by cases e
    · exact zero
  · split
    · next heq => exact carried _ _ _ _ _ heq
    · exact side _ _ (.inr rfl)
  · split
    · next heq => exact carried _ _ _ _ _ heq
    · exact side _ _ (.inl rfl)
  · split
    · exact side _ _ (.inl rfl)
    · next heq => exact made _ _ _ _ _ _ _ heq rfl
    · split_ifs <;> exact side _ _ (.inl rfl)
    · split_ifs <;> exact side _ _ (.inl rfl)
    · split_ifs
      · exact side _ _ (.inr rfl)
      · exact side _ _ (.inl rfl)

private theorem walledStart_mem (a b : ℕ) (c : WalledCell Γ Λ) (hc : c ∈ walledStart l a b) :
    c ∈ stateList Λ l := by
  have side : ∀ (s : WallSymbol Γ) (m : WallMark Λ), m = .headRight ∨ m = .headLeft →
      (.cell s m : WalledCell Γ Λ) ∈ stateList Λ l := fun s m hm =>
    cell_mem_stateList l s m fun k e => by
      rcases hm with rfl | rfl <;> cases e
  simp only [walledStart, List.mem_cons, List.mem_append, List.mem_replicate, List.mem_map,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | ⟨-, rfl⟩ | rfl | ⟨s, -, rfl⟩ | ⟨-, rfl⟩ | rfl
  · exact side _ _ (.inl rfl)
  · exact side _ _ (.inl rfl)
  · exact cell_mem_stateList l _ _ fun k e => by cases e
  · exact side _ _ (.inr rfl)
  · exact side _ _ (.inr rfl)
  · exact side _ _ (.inr rfl)

/-! ### The finite rule of a word -/

/-- The table of the rule of `M` and `l` on the indices of its states. -/
private noncomputable def indexTable : List ℕ :=
  let L := stateList Λ l
  (List.range (L.length ^ 3)).map fun n =>
    L.idxOf (WalledCell.walledTable M l (L.getD (n / L.length ^ 2) 0)
      (L.getD (n / L.length % L.length) 0) (L.getD (n % L.length) 0))

variable {q : ℕ}

/-- The state with a given index. -/
private noncomputable def stateOf (i : Fin (q + 1)) : WalledCell Γ Λ := (stateList Λ l).getD i 0

omit [Inhabited Γ] [Inhabited Λ] in
private theorem stateOf_eq_zero (hq : q + 1 = (stateList Λ l).length) (i : Fin (q + 1)) :
    stateOf (Λ := Λ) l i = 0 ↔ i = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  obtain ⟨i, hi⟩ := i
  rcases i with _ | i
  · rfl
  exfalso
  have hlen : i < ((symbolList Γ).flatMap fun s =>
      (markList Λ l).map fun m => (WalledCell.cell s m : WalledCell Γ Λ)).length := by
    rw [stateList, List.length_cons] at hq
    omega
  change (stateList Λ l).getD (i + 1) 0 = 0 at h
  rw [stateList, List.getD_cons_succ, List.getD_eq_getElem _ _ hlen] at h
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp (List.getElem_mem hlen)
  obtain ⟨m, -, hm⟩ := List.mem_map.mp hs
  rw [h] at hm
  cases hm

omit [Inhabited Γ] [Inhabited Λ] in
private theorem stateOf_ofNat (hq : q + 1 = (stateList Λ l).length) {c : WalledCell Γ Λ}
    (hc : c ∈ stateList Λ l) :
    stateOf l (Fin.ofNat (q + 1) ((stateList Λ l).idxOf c)) = c := by
  have h : (stateList Λ l).idxOf c < (stateList Λ l).length := List.idxOf_lt_length_iff.mpr hc
  unfold stateOf
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem _ _ h, List.getElem_idxOf]

end Closed

section Reduction

variable {Γ Λ : Type*} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ] [Primcodable Γ]
  [Primcodable Λ] (M : TM0.Machine Γ Λ) (l : List Γ) {q : ℕ}

omit [Primcodable Γ] [Primcodable Λ] in
private theorem stateOf_ofTable (hq : q + 1 = (stateList Λ l).length)
    (w : Fin (2 * 1 + 1) → Fin (q + 1))
    (hT : ∀ (L : List (WalledCell Γ Λ)), L = stateList Λ l →
      indexTable M l = (List.range (L.length ^ 3)).map fun n =>
        L.idxOf (WalledCell.walledTable M l (L.getD (n / L.length ^ 2) 0)
          (L.getD (n / L.length % L.length) 0) (L.getD (n % L.length) 0)))
    :
    stateOf l (RadiusRule.ofTable q (indexTable M l) w) =
      WalledCell.walledTable M l (stateOf l (w 0)) (stateOf l (w 1)) (stateOf l (w 2)) := by
  rw [hT _ rfl, ← hq, ofTable_map_range]
  obtain ⟨-, h0, h1, h2⟩ := digits (w 0).isLt (w 1).isLt (w 2).isLt
  rw [h0, h1, h2]
  refine stateOf_ofNat l hq (walledTable_mem M l _ _ _ ?_)
  have hlt : (w 1).val < (stateList Λ l).length := hq ▸ (w 1).isLt
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

end Reduction

/-! ### The computation of the table -/

section Computable

variable {Γ Λ : Type*} [Primcodable Γ] [Primcodable Λ]

private theorem primrec_symbolCases :
    Primrec fun s : WallSymbol Γ => (s : Bool ⊕ (Γ × Bool)) := Primrec.id

private theorem primrec_headCases :
    Primrec fun h : WallHead Λ => (h : Λ ⊕ (ℕ ⊕ Option Bool)) := Primrec.id

private theorem primrec_markCases :
    Primrec fun m : WallMark Λ => (m : Bool ⊕ WallHead Λ) := Primrec.id

private theorem primrec_cellCases :
    Primrec fun c : WalledCell Γ Λ => (c : Option (WallSymbol Γ × WallMark Λ)) := Primrec.id

private theorem primrec_actCases : Primrec fun a : WallAct Γ Λ =>
    (a : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))) := Primrec.id

private theorem primrec_tape :
    Primrec₂ fun (a : Γ) (o : Bool) => (WallSymbol.tape a o : WallSymbol Γ) :=
  (Primrec.sumInr.comp (Primrec.pair Primrec.fst Primrec.snd)).to₂

private theorem primrec_write : Primrec fun k : ℕ => (WallHead.write k : WallHead Λ) :=
  Primrec.sumInr.comp Primrec.sumInl

private theorem primrec_headMark :
    Primrec fun h : WallHead Λ => (WallMark.head h : WallMark Λ) :=
  Primrec.sumInr

private theorem primrec_cell :
    Primrec₂ fun (s : WallSymbol Γ) (m : WallMark Λ) => (WalledCell.cell s m : WalledCell Γ Λ) :=
  (Primrec.option_some.comp (Primrec.pair Primrec.fst Primrec.snd)).to₂

private theorem primrec_moveRight : Primrec₂ fun (s : WallSymbol Γ) (h : WallHead Λ) =>
    (WallAct.moveRight s h : WallAct Γ Λ) :=
  (Primrec.option_some.comp (Primrec.option_some.comp
    (Primrec.pair (Primrec.const (some true)) (Primrec.pair Primrec.fst Primrec.snd)))).to₂

private theorem primrec_side :
    Primrec fun c : WalledCell Γ Λ => WalledCell.side c := by
  have hcell : Primrec₂ fun (_ : WalledCell Γ Λ) (v : WallSymbol Γ × WallMark Λ) =>
      Sum.casesOn (motive := fun _ => Option Bool) (v.2 : Bool ⊕ WallHead Λ)
        (fun b => some b) (fun _ => none) :=
    (Primrec.sumCasesOn (primrec_markCases.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.option_some.comp Primrec.snd).to₂ (Primrec.const none).to₂).to₂
  refine (Primrec.option_casesOn (primrec_cellCases (Γ := Γ) (Λ := Λ))
    (Primrec.const none) hcell).of_eq fun c => ?_
  rcases (c : Option (WallSymbol Γ × WallMark Λ)) with _ | ⟨s, m⟩
  · rfl
  rcases (m : Bool ⊕ WallHead Λ) with (_ | _) | h <;> rfl

private theorem primrec_isBlank :
    Primrec fun c : WalledCell Γ Λ => WalledCell.isBlank c := by
  refine (Primrec.option_casesOn (primrec_cellCases (Γ := Γ) (Λ := Λ)) (Primrec.const true)
    (Primrec.const false).to₂).of_eq fun c => ?_
  rcases (c : Option (WallSymbol Γ × WallMark Λ)) with _ | _ <;> rfl

/-- A function by cases on what a head does is primitive recursive when its cases are. -/
private theorem primrec_onAct {α σ : Type*} [Primcodable α] [Primcodable σ]
    {x : α → Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))} {d e : α → σ}
    {g : α → Option Bool × WallSymbol Γ × WallHead Λ → σ} (hx : Primrec x) (hd : Primrec d)
    (he : Primrec e) (hg : Primrec₂ g) :
    Primrec fun a => Option.casesOn (motive := fun _ => σ) (x a) (d a)
      fun o => Option.casesOn (motive := fun _ => σ) o (e a) (g a) := by
  have h : Primrec₂ fun (a : α)
      (o : Option (Option Bool × WallSymbol Γ × WallHead Λ)) =>
      Option.casesOn (motive := fun _ => σ) o (e a) (g a) :=
    (Primrec.option_casesOn Primrec.snd (he.comp Primrec.fst)
      (hg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact Primrec.option_casesOn hx hd h

variable [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ)

/-- What a head does, as a function of the word, the head and the symbol. -/
private theorem primrec_act :
    Primrec fun p : List Γ × WallHead Λ × WallSymbol Γ => WalledCell.act M p.1 p.2.1 p.2.2 := by
  -- the running head, which does not read the word
  have hrun : Primrec fun p : Λ × WallSymbol Γ => WalledCell.act M [] (.run p.1) p.2 := by
    have : Finite (WallSymbol Γ) := inferInstance
    exact Primrec.dom_finite _
  have hreturn : Primrec fun p : Bool × WallSymbol Γ =>
      WalledCell.act M [] (cond p.1 .back .rewind) p.2 := Primrec.dom_finite _
  -- the writing head
  have hwrite : Primrec fun p : (List Γ × WallSymbol Γ) × ℕ =>
      WalledCell.act M p.1.1 (.write p.2) p.1.2 := by
    have hl : Primrec fun p : (List Γ × WallSymbol Γ) × ℕ => p.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hlen := Primrec.list_length.comp hl
    have hk : Primrec fun p : (List Γ × WallSymbol Γ) × ℕ => p.2 := Primrec.snd
    have hwall : Primrec₂ fun (p : (List Γ × WallSymbol Γ) × ℕ) (b : Bool) =>
        cond b (if p.2 = p.1.1.length then (WallAct.push : WallAct Γ Λ) else WallAct.spent)
          WallAct.spent :=
      (Primrec.cond Primrec.snd
        (Primrec.ite (Primrec.eq.comp (hk.comp Primrec.fst) (hlen.comp Primrec.fst))
          (Primrec.const _) (Primrec.const _)) (Primrec.const _)).to₂
    have htape : Primrec₂ fun (p : (List Γ × WallSymbol Γ) × ℕ) (v : Γ × Bool) =>
        cond v.2 (WallAct.spent : WallAct Γ Λ)
          (.moveRight (.tape (p.1.1.getD p.2 default) false)
            (.write (min (p.2 + 1) p.1.1.length))) :=
      (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const _)
        (primrec_moveRight.comp
          (primrec_tape.comp
            ((Primrec.list_getD default).comp (hl.comp Primrec.fst) (hk.comp Primrec.fst))
            (Primrec.const false))
          (primrec_write.comp (Primrec.nat_min.comp
            (Primrec.succ.comp (hk.comp Primrec.fst)) (hlen.comp Primrec.fst))))).to₂
    refine (Primrec.sumCasesOn (primrec_symbolCases.comp (Primrec.snd.comp Primrec.fst))
      hwall htape).of_eq fun p => ?_
    obtain ⟨⟨l, s⟩, k⟩ := p
    rcases (s : Bool ⊕ (Γ × Bool)) with (_ | _) | ⟨a, _ | _⟩ <;> rfl
  -- the sweeping head
  have hsweep : Primrec fun p : List Γ × WallSymbol Γ => WalledCell.act M p.1 .sweep p.2 := by
    have hwall : Primrec₂ fun (_ : List Γ × WallSymbol Γ) (_ : Bool) =>
        (WallAct.spent : WallAct Γ Λ) := (Primrec.const _).to₂
    have htape : Primrec₂ fun (p : List Γ × WallSymbol Γ) (v : Γ × Bool) =>
        cond v.2 (WallAct.moveRight (.tape p.1.headI true) (.write (min 1 p.1.length)) :
            WallAct Γ Λ)
          (.moveRight (.tape default false) .sweep) :=
      (Primrec.cond (Primrec.snd.comp Primrec.snd)
        (primrec_moveRight.comp
          (primrec_tape.comp (Primrec.list_headI.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const true))
          (primrec_write.comp (Primrec.nat_min.comp (Primrec.const 1)
            (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))))
        (Primrec.const _)).to₂
    refine (Primrec.sumCasesOn (primrec_symbolCases.comp Primrec.snd) hwall htape).of_eq
      fun p => ?_
    obtain ⟨l, s⟩ := p
    rcases (s : Bool ⊕ (Γ × Bool)) with (_ | _) | ⟨a, _ | _⟩ <;> rfl
  -- the heads together
  have hl : Primrec fun p : List Γ × WallHead Λ × WallSymbol Γ => p.1 := Primrec.fst
  have hs : Primrec fun p : List Γ × WallHead Λ × WallSymbol Γ => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hspecial : Primrec₂ fun (p : List Γ × WallHead Λ × WallSymbol Γ) (o : Option Bool) =>
      Option.casesOn (motive := fun _ => WallAct Γ Λ) o (WalledCell.act M p.1 .sweep p.2.2)
        fun b => WalledCell.act M [] (cond b .back .rewind) p.2.2 :=
    (Primrec.option_casesOn Primrec.snd
      (hsweep.comp (Primrec.pair (hl.comp Primrec.fst) (hs.comp Primrec.fst)))
      (hreturn.comp (Primrec.pair Primrec.snd
        (hs.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂
  have hcount : Primrec₂ fun (p : List Γ × WallHead Λ × WallSymbol Γ)
      (x : ℕ ⊕ Option Bool) => Sum.casesOn (motive := fun _ => WallAct Γ Λ) x
        (fun k => WalledCell.act M p.1 (.write k) p.2.2)
        (fun o => Option.casesOn (motive := fun _ => WallAct Γ Λ) o
          (WalledCell.act M p.1 .sweep p.2.2)
          fun b => WalledCell.act M [] (cond b .back .rewind) p.2.2) :=
    (Primrec.sumCasesOn Primrec.snd
      (hwrite.comp (Primrec.pair (Primrec.pair (hl.comp (Primrec.fst.comp Primrec.fst))
        (hs.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd)).to₂
      (hspecial.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  refine (Primrec.sumCasesOn (primrec_headCases.comp (Primrec.fst.comp Primrec.snd))
    (hrun.comp (Primrec.pair Primrec.snd (hs.comp Primrec.fst))).to₂ hcount).of_eq fun p => ?_
  obtain ⟨l, h, s⟩ := p
  rcases (h : Λ ⊕ (ℕ ⊕ Option Bool)) with q | k | (_ | _ | _)
  · rcases (s : Bool ⊕ (Γ × Bool)) with _ | _ <;> rfl
  · rfl
  · rfl
  all_goals rcases (s : Bool ⊕ (Γ × Bool)) with (_ | _) | ⟨a, _ | _⟩ <;> rfl

private theorem primrec_actOf :
    Primrec₂ fun (l : List Γ) (c : WalledCell Γ Λ) => WalledCell.actOf M l c := by
  have hhead : Primrec₂ fun (p : (List Γ × WalledCell Γ Λ) × (WallSymbol Γ × WallMark Λ))
      (h : WallHead Λ) => WalledCell.act M p.1.1 h p.2.1 :=
    ((primrec_act M).comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))).to₂
  have hcell : Primrec₂ fun (p : List Γ × WalledCell Γ Λ) (v : WallSymbol Γ × WallMark Λ) =>
      Sum.casesOn (motive := fun _ => WallAct Γ Λ) (v.2 : Bool ⊕ WallHead Λ)
        (fun _ => WallAct.spent) (fun h => WalledCell.act M p.1 h v.1) :=
    (Primrec.sumCasesOn (primrec_markCases.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const _).to₂ hhead).to₂
  have h := Primrec.option_casesOn
    (primrec_cellCases.comp (Primrec.snd : Primrec fun p : List Γ × WalledCell Γ Λ => p.2))
    (Primrec.const (WallAct.spent : WallAct Γ Λ)) hcell
  refine h.of_eq fun p => ?_
  obtain ⟨l, c⟩ := p
  rcases (c : Option (WallSymbol Γ × WallMark Λ)) with _ | ⟨s, m⟩
  · rfl
  rcases (m : Bool ⊕ WallHead Λ) with (_ | _) | h <;> rfl

private theorem primrec_walledTable :
    Primrec fun p : List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ =>
      WalledCell.walledTable M p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  -- the four arguments, and the two heads carried beside the cell
  have hl : Primrec fun p : List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ => p.1 :=
    Primrec.fst
  have ha : Primrec fun p : List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hc : Primrec fun p : List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ =>
      p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec fun p : List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ =>
      p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hactA := (primrec_actOf M).comp hl ha
  have hactB := (primrec_actOf M).comp hl hb
  -- the blank cell
  have hblank : Primrec fun p : List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ =>
      Option.casesOn (motive := fun _ => WalledCell Γ Λ)
        (WalledCell.actOf M p.1 p.2.1 :
          Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))) 0
        (fun o => Option.casesOn (motive := fun _ => WalledCell Γ Λ) o
          (.cell .right (.head .back)) fun _ => 0) :=
    primrec_onAct (primrec_actCases.comp hactA) (Primrec.const _) (Primrec.const _)
      (Primrec.const _).to₂
  -- a cell with a side mark takes a head from the side it names
  have take : ∀ (d₀ : Bool)
      (x : List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ → WallAct Γ Λ),
      Primrec x → Primrec fun p : (List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ) ×
          (WallSymbol Γ × WallMark Λ) =>
        Option.casesOn (motive := fun _ => WalledCell Γ Λ)
          (x p.1 : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))
          (.cell p.2.1 p.2.2)
          (fun o => Option.casesOn (motive := fun _ => WalledCell Γ Λ) o (.cell p.2.1 p.2.2)
            fun v => if v.1 = some d₀ then .cell p.2.1 (.head v.2.2) else .cell p.2.1 p.2.2) := by
    intro d₀ x hx
    have keep : Primrec fun p : (List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ) ×
        (WallSymbol Γ × WallMark Λ) => (WalledCell.cell p.2.1 p.2.2 : WalledCell Γ Λ) :=
      primrec_cell.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    refine primrec_onAct (primrec_actCases.comp (hx.comp Primrec.fst)) keep keep ?_
    exact (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const _))
      (primrec_cell.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (primrec_headMark.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (keep.comp Primrec.fst)).to₂
  -- a cell with a head
  have hhead : Primrec fun p : ((List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ) ×
      (WallSymbol Γ × WallMark Λ)) × WallHead Λ =>
      Option.casesOn (motive := fun _ => WalledCell Γ Λ)
        (WalledCell.act M p.1.1.1 p.2 p.1.2.1 :
          Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))
        (.cell p.1.2.1 .headRight)
        (fun o => Option.casesOn (motive := fun _ => WalledCell Γ Λ) o
          (cond (WalledCell.isBlank p.1.1.2.2.2)
            (.cell (.tape default false) .headRight) (.cell p.1.2.1 .headRight))
          fun v => Option.casesOn (motive := fun _ => WalledCell Γ Λ) v.1
            (.cell v.2.1 (.head v.2.2))
            fun d => cond d
              (if WalledCell.side p.1.1.2.2.2 = some false then .cell v.2.1 .headRight
                else .cell p.1.2.1 .headRight)
              (if WalledCell.side p.1.1.2.1 = some true then .cell v.2.1 .headLeft
                else .cell p.1.2.1 .headRight)) := by
    have hp : Primrec fun p : ((List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ) ×
        (WallSymbol Γ × WallMark Λ)) × WallHead Λ => p.1.1 := Primrec.fst.comp Primrec.fst
    have hs : Primrec fun p : ((List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ) ×
        (WallSymbol Γ × WallMark Λ)) × WallHead Λ => p.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hspent : Primrec fun p : ((List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ) ×
        (WallSymbol Γ × WallMark Λ)) × WallHead Λ =>
        (WalledCell.cell p.1.2.1 .headRight : WalledCell Γ Λ) :=
      primrec_cell.comp hs (Primrec.const _)
    have hact := (primrec_act M).comp (Primrec.pair (hl.comp hp)
      (Primrec.pair (Primrec.snd : Primrec fun p : ((List Γ × WalledCell Γ Λ × WalledCell Γ Λ ×
        WalledCell Γ Λ) × (WallSymbol Γ × WallMark Λ)) × WallHead Λ => p.2) hs))
    refine primrec_onAct (primrec_actCases.comp hact) hspent
      (Primrec.cond
        (primrec_isBlank.comp (hb.comp hp))
        (Primrec.const _) hspent) ?_
    unfold Primrec₂
    refine Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) ?_ ?_
    · exact primrec_cell.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (primrec_headMark.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hq : Primrec fun p : ((((List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ) ×
        (WallSymbol Γ × WallMark Λ)) × WallHead Λ) × (Option Bool × WallSymbol Γ ×
          WallHead Λ)) × Bool => p.1.1 := Primrec.fst.comp Primrec.fst
    have hv : Primrec fun p : ((((List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ) ×
        (WallSymbol Γ × WallMark Λ)) × WallHead Λ) × (Option Bool × WallSymbol Γ ×
          WallHead Λ)) × Bool => p.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.cond Primrec.snd
      (Primrec.ite (Primrec.eq.comp (primrec_side.comp (hb.comp (hp.comp hq)))
          (Primrec.const _))
        (primrec_cell.comp hv (Primrec.const _)) (hspent.comp hq))
      (Primrec.ite (Primrec.eq.comp (primrec_side.comp (ha.comp (hp.comp hq)))
          (Primrec.const _))
        (primrec_cell.comp hv (Primrec.const _)) (hspent.comp hq))).to₂
  -- the mark of the cell decides
  have hcell : Primrec₂ fun
      (p : List Γ × WalledCell Γ Λ × WalledCell Γ Λ × WalledCell Γ Λ)
      (v : WallSymbol Γ × WallMark Λ) =>
      Sum.casesOn (motive := fun _ => WalledCell Γ Λ) (v.2 : Bool ⊕ WallHead Λ)
        (fun d => cond d
          (Option.casesOn (motive := fun _ => WalledCell Γ Λ)
            (WalledCell.actOf M p.1 p.2.2.2 :
              Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))
            (.cell v.1 v.2)
            (fun o => Option.casesOn (motive := fun _ => WalledCell Γ Λ) o (.cell v.1 v.2)
              fun w => if w.1 = some false then .cell v.1 (.head w.2.2) else .cell v.1 v.2))
          (Option.casesOn (motive := fun _ => WalledCell Γ Λ)
            (WalledCell.actOf M p.1 p.2.1 :
              Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))
            (.cell v.1 v.2)
            (fun o => Option.casesOn (motive := fun _ => WalledCell Γ Λ) o (.cell v.1 v.2)
              fun w => if w.1 = some true then .cell v.1 (.head w.2.2) else .cell v.1 v.2)))
        (fun h => Option.casesOn (motive := fun _ => WalledCell Γ Λ)
          (WalledCell.act M p.1 h v.1 :
            Option (Option (Option Bool × WallSymbol Γ × WallHead Λ)))
          (.cell v.1 .headRight)
          (fun o => Option.casesOn (motive := fun _ => WalledCell Γ Λ) o
            (cond (WalledCell.isBlank p.2.2.2)
              (.cell (.tape default false) .headRight) (.cell v.1 .headRight))
            fun w => Option.casesOn (motive := fun _ => WalledCell Γ Λ) w.1
              (.cell w.2.1 (.head w.2.2))
              fun d => cond d
                (if WalledCell.side p.2.2.2 = some false then .cell w.2.1 .headRight
                  else .cell v.1 .headRight)
                (if WalledCell.side p.2.1 = some true then .cell w.2.1 .headLeft
                  else .cell v.1 .headRight))) :=
    (Primrec.sumCasesOn (primrec_markCases.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.cond Primrec.snd ((take false _ hactB).comp Primrec.fst)
        ((take true _ hactA).comp Primrec.fst)).to₂
      hhead.to₂).to₂
  refine (Primrec.option_casesOn (primrec_cellCases.comp hc) hblank hcell).of_eq fun p => ?_
  obtain ⟨l, a, c, b⟩ := p
  rcases (c : Option (WallSymbol Γ × WallMark Λ)) with _ | ⟨s, m⟩
  · change _ = WalledCell.walledTable M l a 0 b
    unfold WalledCell.walledTable
    change _ = (match WalledCell.actOf M l a with
      | .push => WalledCell.cell .right (.head .back)
      | _ => 0)
    generalize WalledCell.actOf M l a = x
    rcases (x : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))) with
      _ | (_ | ⟨_ | (_ | _), t, h⟩) <;> rfl
  change _ = WalledCell.walledTable M l a (WalledCell.cell s m) b
  rcases (m : Bool ⊕ WallHead Λ) with (_ | _) | h
  · change _ = (match WalledCell.actOf M l a with
      | .moveRight _ h => WalledCell.cell s (.head h)
      | _ => WalledCell.cell s .headLeft)
    dsimp only
    generalize WalledCell.actOf M l a = x
    rcases (x : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))) with
      _ | (_ | ⟨_ | (_ | _), t, h⟩) <;> rfl
  · change _ = (match WalledCell.actOf M l b with
      | .moveLeft _ h => WalledCell.cell s (.head h)
      | _ => WalledCell.cell s .headRight)
    dsimp only
    generalize WalledCell.actOf M l b = x
    rcases (x : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))) with
      _ | (_ | ⟨_ | (_ | _), t, h⟩) <;> rfl
  · change _ = (match WalledCell.act M l h s with
      | .spent => WalledCell.cell s .headRight
      | .stay s' h' => WalledCell.cell s' (.head h')
      | .moveRight s' _ =>
        if WalledCell.side b = some false then WalledCell.cell s' .headRight
        else WalledCell.cell s .headRight
      | .push =>
        if WalledCell.isBlank b then WalledCell.cell (.tape default false) .headRight
        else WalledCell.cell s .headRight
      | .moveLeft s' _ =>
        if WalledCell.side a = some true then WalledCell.cell s' .headLeft
        else WalledCell.cell s .headRight)
    dsimp only
    generalize WalledCell.act M l h s = x
    rcases (x : Option (Option (Option Bool × WallSymbol Γ × WallHead Λ))) with
      _ | (_ | ⟨_ | (_ | _), t, h'⟩)
    · rfl
    · change (cond (WalledCell.isBlank b) _ _) = ite (WalledCell.isBlank b = true) _ _
      cases WalledCell.isBlank b <;> rfl
    all_goals rfl

omit [Inhabited Γ] [Inhabited Λ] in
private theorem primrec_stateList :
    Primrec fun l : List Γ => stateList Λ l := by
  have hwrite : Primrec₂ fun (_ : List Γ) (k : ℕ) =>
      (WallMark.head (.write k) : WallMark Λ) :=
    (primrec_headMark.comp (primrec_write.comp Primrec.snd)).to₂
  have hmarks : Primrec fun l : List Γ => markList Λ l :=
    Primrec.list_append.comp (Primrec.const (fixedMarks Λ))
      (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)) hwrite)
  have hrow : Primrec₂ fun (l : List Γ) (s : WallSymbol Γ) =>
      (markList Λ l).map fun m => (WalledCell.cell s m : WalledCell Γ Λ) :=
    (Primrec.list_map (hmarks.comp Primrec.fst)
      (primrec_cell.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact Primrec.list_cons.comp (Primrec.const 0)
    (Primrec.list_flatMap (Primrec.const (symbolList Γ)) hrow)

private theorem primrec_indexTable :
    Primrec fun l : List Γ =>
      (List.range ((stateList Λ l).length ^ 3)).map fun n =>
        (stateList Λ l).idxOf (WalledCell.walledTable M l
          ((stateList Λ l).getD (n / (stateList Λ l).length ^ 2) 0)
          ((stateList Λ l).getD (n / (stateList Λ l).length % (stateList Λ l).length) 0)
          ((stateList Λ l).getD (n % (stateList Λ l).length) 0)) := by
  have hL := primrec_stateList (Γ := Γ) (Λ := Λ)
  have hN : Primrec fun l : List Γ => (stateList Λ l).length := Primrec.list_length.comp hL
  have hsq : Primrec fun l : List Γ => (stateList Λ l).length ^ 2 :=
    (Primrec.nat_mul.comp hN hN).of_eq fun _ => (sq _).symm
  have hcube : Primrec fun l : List Γ => (stateList Λ l).length ^ 3 :=
    (Primrec.nat_mul.comp hsq hN).of_eq fun _ => (pow_succ _ 2).symm
  have hn : Primrec fun p : List Γ × ℕ => p.2 := Primrec.snd
  have hget : ∀ {g : List Γ × ℕ → ℕ}, Primrec g →
      Primrec fun p : List Γ × ℕ => (stateList Λ p.1).getD (g p) 0 := fun hg =>
    (Primrec.list_getD 0).comp (hL.comp Primrec.fst) hg
  have h1 := hget (Primrec.nat_div.comp hn (hsq.comp Primrec.fst))
  have h2 := hget (Primrec.nat_mod.comp (Primrec.nat_div.comp hn (hN.comp Primrec.fst))
    (hN.comp Primrec.fst))
  have h3 := hget (Primrec.nat_mod.comp hn (hN.comp Primrec.fst))
  have htab := (primrec_walledTable M).comp
    (Primrec.pair Primrec.fst (Primrec.pair h1 (Primrec.pair h2 h3)))
  refine Primrec.list_map (Primrec.list_range.comp hcube) ?_
  exact (Primrec.list_idxOf.comp htab (hL.comp Primrec.fst)).to₂

end Computable

/-! ### The finite rule grows exactly when the machine halts -/

section Growth

variable {Γ Λ : Type*} [Finite Γ] [Finite Λ] [Inhabited Γ] [Inhabited Λ]
  (M : TM0.Machine Γ Λ) (l : List Γ) {q : ℕ}

private theorem supportDiam_congr {α β : Type*} [Zero α] [Zero β] {s : ℤ →₀ α} {t : ℤ →₀ β}
    (h : s.support = t.support) : supportDiam s = supportDiam t := by
  unfold supportDiam
  simp only [h]

/-- The quiescence of the finite rule of a word, and the existence of a growing finite
configuration for it exactly when the machine halts. -/
private theorem finite_rule (hq : q + 1 = (stateList Λ l).length)
    (hstep : ∀ w : Fin (2 * 1 + 1) → Fin (q + 1),
      stateOf l (RadiusRule.ofTable q (indexTable M l) w) =
        WalledCell.walledTable M l (stateOf l (w 0)) (stateOf l (w 1)) (stateOf l (w 2))) :
    (∃ hf : (RadiusRule.ofTable q (indexTable M l)).Quiescent,
      (Nonautonomous.GrowingPart
        ((RadiusRule.ofTable q (indexTable M l)).finMap hf) supportDiam).Nonempty) ↔
      (TM0.eval M l).Dom := by
  have hzero : stateOf (Λ := Λ) l (0 : Fin (q + 1)) = 0 := (stateOf_eq_zero l hq 0).mpr rfl
  have hf : (RadiusRule.ofTable q (indexTable M l)).Quiescent :=
    (stateOf_eq_zero (Λ := Λ) l hq _).mp (by
      rw [hstep, hzero]
      rfl)
  set F := (RadiusRule.ofTable q (indexTable M l)).finMap hf with hF
  set G := (RadiusRule.ofWalled M l).finMap (RadiusRule.quiescent_ofWalled M l) with hG
  -- the finite rule is the restriction of the other to the states of the word
  let e : (ℤ →₀ Fin (q + 1)) → (ℤ →₀ WalledCell Γ Λ) := fun s =>
    Finsupp.mapRange (stateOf l) hzero s
  have he : ∀ s x, e s x = stateOf l (s x) := fun _ _ => rfl
  have hcomm : ∀ s, e (F s) = G (e s) := fun s => by
    ext x
    rw [he, hF, RadiusRule.finMap_apply, hstep, hG, RadiusRule.finMap_apply]
    rfl
  have hiter : ∀ (n : ℕ) s, e (F^[n] s) = G^[n] (e s) := fun n s =>
    Function.Semiconj.iterate_right hcomm n s
  have hdiam : ∀ s, supportDiam (e s) = supportDiam s := fun s => by
    refine supportDiam_congr (Finset.ext fun x => ?_)
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, he, Ne, Ne, stateOf_eq_zero l hq]
  have hgrow : ∀ s, s ∈ Nonautonomous.GrowingPart F supportDiam ↔
      e s ∈ Nonautonomous.GrowingPart G supportDiam := fun s => by
    refine forall_congr' fun N => exists_congr fun k => ?_
    rw [← hiter, hdiam]
  refine ⟨fun ⟨_, s, hs⟩ => ?_, fun h => ⟨hf, ?_⟩⟩
  · exact (RadiusRule.growingPart_ofWalled_nonempty_iff M l).mp ⟨_, (hgrow s).mp hs⟩
  obtain ⟨a, b, hab⟩ := RadiusRule.exists_walledStart_mem_growingPart M l h
  have h0 : (stateList Λ l).idxOf 0 = 0 := List.idxOf_cons_self
  let index : WalledCell Γ Λ → Fin (q + 1) := fun c =>
    Fin.ofNat (q + 1) ((stateList Λ l).idxOf c)
  have hindex : index 0 = 0 := by
    change Fin.ofNat (q + 1) ((stateList Λ l).idxOf 0) = 0
    rw [h0]
    rfl
  set w := walledStart (Λ := Λ) l a b with hw
  have hback : e (ofWord (w.map index)) = ofWord w := by
    ext x
    rw [he, ofWord_apply, ofWord_apply]
    by_cases hx : 0 ≤ x
    swap
    · rw [ite_eq_right hx, ite_eq_right hx, hzero]
    rw [ite_eq_left hx, ite_eq_left hx]
    conv_lhs => rw [← hindex, List.getD_map]
    refine stateOf_ofNat l hq ?_
    rcases lt_or_ge x.toNat w.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact walledStart_mem l a b _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ h]
      exact List.mem_cons_self
  exact ⟨ofWord (w.map index), (hgrow _).mpr (by rw [hback]; exact hab)⟩

end Growth

/-! ### The reduction -/

/-- **No algorithm decides from a rule's table whether some finite state grows**: the pairs
`(q, t)` at which the rule of radius one over `0, …, q` with the table `t` is quiescent and has a
finite configuration of unbounded support diameter are not a computable set. -/
theorem RadiusRule.not_computablePred_growingPart_ofTable :
    ¬ ComputablePred fun p : ℕ × List ℕ =>
      ∃ hf : (RadiusRule.ofTable p.1 p.2).Quiescent,
        (Nonautonomous.GrowingPart ((RadiusRule.ofTable p.1 p.2).finMap hf)
          supportDiam).Nonempty := by
  classical
  intro h
  let Λ₀ := (S₀ : Set (TM1to0.Λ' M₁))
  let word : Nat.Partrec.Code → List (TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ') :=
    fun c => input (Encodable.encode c)
  have hword : Primrec word := primrec_input.comp Primrec.encode
  let f : Nat.Partrec.Code → ℕ × List ℕ := fun c =>
    ((stateList Λ₀ (word c)).length - 1, indexTable M₀' (word c))
  have hf : Computable f :=
    (Primrec.pair
      (Primrec.pred.comp (Primrec.list_length.comp (primrec_stateList.comp hword)))
      ((primrec_indexTable M₀').comp hword)).to_comp
  have hred : ManyOneReducible (fun c : Nat.Partrec.Code => (c.eval 0).Dom)
      (fun p : ℕ × List ℕ => ∃ hf : (RadiusRule.ofTable p.1 p.2).Quiescent,
        (Nonautonomous.GrowingPart ((RadiusRule.ofTable p.1 p.2).finMap hf)
          supportDiam).Nonempty) := by
    refine ⟨f, hf, fun c => ?_⟩
    have hq : (stateList Λ₀ (word c)).length - 1 + 1 = (stateList Λ₀ (word c)).length :=
      Nat.succ_pred_eq_of_pos (Nat.succ_pos _)
    refine Iff.symm ((finite_rule M₀' (word c) hq fun w => ?_).trans
      ((eval_dom_iff _).trans (by rw [Denumerable.ofNat_encode])))
    exact stateOf_ofTable M₀' (word c) hq w fun L hL => by
      subst hL
      unfold indexTable
      congr
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred h)

end ECA

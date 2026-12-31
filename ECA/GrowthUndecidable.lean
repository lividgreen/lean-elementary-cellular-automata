module

public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
public import ECA.MachineRule
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-!
# No algorithm decides which finite configurations grow ([RuleSpace] §3)

The rule of radius two of a universal Turing machine (`ECA/MachineRule.lean`) has a set of growing
finite configurations, under the support diameter, that is not computable: the start configuration
of the input of a partial recursive code grows exactly when the code does not halt on `0`, so a
decision procedure for growth would decide the halting problem. The universal machine is
`Turing.TM0.Universal.M₀'` of `cslib-frontier`.

The construction of the rule is after the proof of Theorem 8 of K. Culik II and S. Yu,
*Undecidability of CA classification schemes*, Complex Systems 2 (1988), 177–190.

## Main results

* `RadiusRule.not_computablePred_growingPart_universal`: the words whose configuration grows under
  the rule of the universal machine are not a computable set.
* `exists_not_computablePred_growingPart`: there is a quiescent rule of radius two over a finite
  set of states whose growing finite configurations are not computable.
-/

@[expose] public section

namespace ECA

open Turing TM0.Universal

private theorem primrec_startWord {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] [Primcodable Γ]
    [Primcodable Λ] [Finite Γ] :
    Primrec (startWord : List Γ → List (MachineCell Γ Λ)) := by
  have hhead : Primrec fun s : Γ => (MachineCell.cell s (some default) : MachineCell Γ Λ) :=
    Primrec.dom_finite _
  have htail : Primrec fun s : Γ => (MachineCell.cell s none : MachineCell Γ Λ) :=
    Primrec.dom_finite _
  have hmap : Primrec fun l : List Γ =>
      l.tail.map (fun s => (MachineCell.cell s none : MachineCell Γ Λ)) :=
    Primrec.list_map Primrec.list_tail (htail.comp Primrec.snd).to₂
  exact (Primrec.list_cons.comp (Primrec.const MachineCell.leftEnd)
    (Primrec.list_cons.comp (hhead.comp Primrec.list_headI)
      (Primrec.list_append.comp hmap (Primrec.const [MachineCell.rightEnd])))).of_eq fun _ => rfl

/-- **The growing configurations of the rule of the universal machine are not computable**: no
algorithm decides, from a word, whether its finite configuration has unbounded support
diameter. -/
theorem RadiusRule.not_computablePred_growingPart_universal :
    ¬ ComputablePred fun l : List (MachineCell _ _) =>
      ofWord l ∈ Nonautonomous.GrowingPart
        ((RadiusRule.ofTM0 M₀').finMap (RadiusRule.quiescent_ofTM0 M₀')) supportDiam := by
  intro h
  have hred : ManyOneReducible (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom)
      (fun l : List (MachineCell _ _) => ofWord l ∈ Nonautonomous.GrowingPart
        ((RadiusRule.ofTM0 M₀').finMap (RadiusRule.quiescent_ofTM0 M₀')) supportDiam) := by
    refine ⟨fun c => startWord (input (Encodable.encode c)),
      (primrec_startWord.comp (primrec_input.comp Primrec.encode)).to_comp, fun c => ?_⟩
    exact ((RadiusRule.mem_growingPart_ofTM0_iff M₀' _).trans
      (not_congr ((eval_dom_iff _).trans (by rw [Denumerable.ofNat_encode])))).symm
  exact ComputablePred.halting_problem 0
    ((ComputablePred.computable_of_manyOneReducible hred h).not.of_eq fun _ => not_not)

/-- **No algorithm decides which finite configurations grow**: there is a quiescent local rule of
radius two over a finite set of states whose set of finite configurations of unbounded support
diameter, given as words, is not computable. -/
theorem exists_not_computablePred_growingPart :
    ∃ (α : Type) (_ : Zero α) (_ : Finite α) (_ : Primcodable α) (f : RadiusRule 2 α)
      (hf : f.Quiescent),
      ¬ ComputablePred fun l : List α =>
        ofWord l ∈ Nonautonomous.GrowingPart (f.finMap hf) supportDiam :=
  ⟨_, inferInstance, inferInstance, inferInstance, RadiusRule.ofTM0 M₀',
    RadiusRule.quiescent_ofTM0 M₀', RadiusRule.not_computablePred_growingPart_universal⟩

end ECA

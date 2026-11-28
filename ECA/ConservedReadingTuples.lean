module

public import Batteries.Tactic.OpenPrivate
public import ECA.BlockCode
public import Mathlib.Data.Fin.VecNotation
public import ECA.LightConeWidth
public import ECA.ConservedReadings
public import ECA.ConservedReadings220
public import ECA.ConservedReadings222
public import ECA.ConservedReadings50
public import ECA.ConservedReadings202
public import Nonautonomous.MergeQuotient
import all ECA.ConservedReadings
import all ECA.ConservedReadings220
import all ECA.ConservedReadings222
import all ECA.ConservedReadings50
import all ECA.ConservedReadings202

/-!
# An injective law fixes the readings of a tuple of conserved codes
([RuleSpace] §2 Proposition 2.6 for the reduction and the merge invariance)

The modules `ECA.ConservedReadings`, `ECA.ConservedReadings220`, `ECA.ConservedReadings222`,
`ECA.ConservedReadings202` and `ECA.ConservedReadings50` prove, for one sliding block code, that an
injective law semiconjugate on the light cone restricted to the growing part leaves the code
unchanged by a step at tables `206`, `220`, `222`, `202` and `216`, and by two steps at tables `50`
and `178`. This module reads a tuple of codes of one window together, with a law on the tuple's
values.

Merge invariance gives equal tuple readings at two merging states of the fiber, hence equal
readings of each code, so each code's local rule vanishes on the windows the one-code proof makes it
vanish on; and the step that settles a state is the same for every code, so each code's reading is
conserved at it, and the reduction applies to the tuple. A pair of codes whose law exchanges its two
components, at tables `50` and `178`, is conserved by two steps and by no single step.

## Main results

* `FiniteConfiguration.blockCodes` — the tuple of the sliding block codes of one window.
* `blockCodes_finRule_eq_of_injective_law_f206` and the same at tables `220`, `222`, `202` and
  `216` — a tuple of sliding block codes of any window, with an injective law on the tuple's values,
  a semiconjugacy on the light cone of any window restricted to the growing part, is unchanged by a
  step at every state of the fiber.
* `blockCodes_finRule_two_eq_of_injective_law_f50` and `_f178` — the same by two steps at tables
  `50` and `178`.
* `blockCodes_finRule_eq_of_injective_law_f206_nonvacuous` and the same at the other tables of one
  step — the hypotheses hold together, with the table's code as a tuple of length one and the
  identity as the law.
* `blockCodes_finRule_two_eq_of_injective_law_f50_nonvacuous` and `_f178_nonvacuous` — the
  hypotheses hold together with the pair of codes of the patterns `100110` and `011001` and the
  exchange of its two components as the law, which is not the identity on the pair's value at a
  state of the fiber, so that one step does not conserve the reading there.
-/

open private window_eq_zero_of_merge_f206 window_threshold_eq_zero exists_endpoints exists_noBad
  blockCode_finRule_iterate_eq from ECA.ConservedReadings

open private window_eq_zero_of_merge_f220 window_threshold_eq_zero_220 exists_endpoints220
  exists_noBad220 blockCode_finRule_iterate_eq220 from ECA.ConservedReadings220

open private window_left_eq_zero_of_merge_f222 window_right_eq_zero_of_merge_f222
  window_left_threshold_eq_zero window_right_threshold_eq_zero exists_endpoints222
  exists_noPair222 blockCode_finRule_iterate_eq222 from ECA.ConservedReadings222

open private vanish202 reading202 vanish216 reading216 from ECA.ConservedReadings202

open private Agree50 agree50_f50 agree50_f178 single_eq_zero exists_noThree core50 from
  ECA.ConservedReadings50

@[expose] public section

namespace ECA

namespace FiniteConfiguration

/-- The tuple of the sliding block codes of window `L` with local rules `g j`, each sending the zero
window to zero. -/
noncomputable def blockCodes (L : ℕ) {k : ℕ} (g : Fin k → (Fin L → ZMod 2) → ZMod 2)
    (hg : ∀ j, g j 0 = 0) : FiniteConfiguration → (Fin k → FiniteConfiguration) :=
  fun s j => FiniteConfiguration.blockCode L (g j) (hg j) s

end FiniteConfiguration

/-! ## Tables of one step -/

/-- **Table `206` fixes every reading of a tuple of conserved codes under an injective law**: a
tuple of sliding block codes of any window, with an injective law on the tuple's values, a
semiconjugacy from the table's update on the light cone of any window restricted to the growing
part, is unchanged by a step at every state of the fiber. Merge invariance gives each code's local
rule the zeros of the one-code statement, and the step that settles a state is the same for every
code ([RuleSpace] §2 Proposition 2.6, the merge invariance and the reduction). -/
theorem blockCodes_finRule_eq_of_injective_law_f206 (n : ℕ) {L : ℕ} {k : ℕ}
    (g : Fin k → (Fin L → ZMod 2) → ZMod 2) (hg : ∀ j, g j 0 = 0)
    {F : (Fin k → FiniteConfiguration) → (Fin k → FiniteConfiguration)}
    (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f206 hq206) F
      (fun _ => FiniteConfiguration.blockCodes L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f206 hq206) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f206 hq206) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCodes L g hg (LocalRule.finRule f206 hq206 s) =
      FiniteConfiguration.blockCodes L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f206 hq206 n)
  have hmerge := Nonautonomous.Semiconj.merges_invariant hF hadv hsq
  have hwin : ∀ j, ∀ τ : ℤ, g j (fun m : Fin L => if τ ≤ (m : ℤ) then 1 else 0) = 0 :=
    fun j => window_threshold_eq_zero (g j) (window_eq_zero_of_merge_f206 n (g j) (hg j)
      fun T x hx y hy hm => congrFun (hmerge T x hx y hy hm) j)
  have hs0 : s ≠ 0 := by
    have h := hs.2
    rw [growingPart_f206_eq_ne_zero] at h
    exact h
  obtain ⟨e, r, h1, h2, h3⟩ := exists_endpoints hs0
  obtain ⟨m, hm, hnb⟩ := exists_noBad h1 h2 h3 L
  have hread : FiniteConfiguration.blockCodes L g hg
      (LocalRule.finRule f206 hq206 ((LocalRule.finRule f206 hq206)^[m] s)) =
      FiniteConfiguration.blockCodes L g hg ((LocalRule.finRule f206 hq206)^[m] s) :=
    funext fun j => blockCode_finRule_iterate_eq (g j) (hg j) (hwin j) h1 h2 h3 hm hnb
  have hit : (LocalRule.finRule f206 hq206)^[m] (LocalRule.finRule f206 hq206 s) =
      LocalRule.finRule f206 hq206 ((LocalRule.finRule f206 hq206)^[m] s) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs m 1 (by
    change FiniteConfiguration.blockCodes L g hg
        ((LocalRule.finRule f206 hq206)^[m] (LocalRule.finRule f206 hq206 s)) = _
    rw [hit]
    exact hread)

/-- **Table `220` fixes every reading of a tuple of conserved codes under an injective law**: the
statement of `blockCodes_finRule_eq_of_injective_law_f206` at table `220`, whose codes read the
windows `1^b 0^a`. -/
theorem blockCodes_finRule_eq_of_injective_law_f220 (n : ℕ) {L : ℕ} {k : ℕ}
    (g : Fin k → (Fin L → ZMod 2) → ZMod 2) (hg : ∀ j, g j 0 = 0)
    {F : (Fin k → FiniteConfiguration) → (Fin k → FiniteConfiguration)}
    (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f220 hq220) F
      (fun _ => FiniteConfiguration.blockCodes L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCodes L g hg (LocalRule.finRule f220 hq220 s) =
      FiniteConfiguration.blockCodes L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f220 hq220 n)
  have hmerge := Nonautonomous.Semiconj.merges_invariant hF hadv hsq
  have hwin := fun j => window_threshold_eq_zero_220 (g j) (window_eq_zero_of_merge_f220 n (g j)
    (hg j) fun T x hx y hy hm => congrFun (hmerge T x hx y hy hm) j)
  have hs0 : s ≠ 0 := by
    have h := hs.2
    rw [growingPart_f220_eq_ne_zero] at h
    exact h
  obtain ⟨e, r, h1, h2, h3⟩ := exists_endpoints220 hs0
  obtain ⟨m, hm, hnb⟩ := exists_noBad220 h1 h2 h3 L
  have hread : FiniteConfiguration.blockCodes L g hg
      (LocalRule.finRule f220 hq220 ((LocalRule.finRule f220 hq220)^[m] s)) =
      FiniteConfiguration.blockCodes L g hg ((LocalRule.finRule f220 hq220)^[m] s) :=
    funext fun j => blockCode_finRule_iterate_eq220 (g j) (hg j) (hwin j) h1 h2 h3 hm hnb
  have hit : (LocalRule.finRule f220 hq220)^[m] (LocalRule.finRule f220 hq220 s) =
      LocalRule.finRule f220 hq220 ((LocalRule.finRule f220 hq220)^[m] s) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs m 1 (by
    change FiniteConfiguration.blockCodes L g hg
        ((LocalRule.finRule f220 hq220)^[m] (LocalRule.finRule f220 hq220 s)) = _
    rw [hit]
    exact hread)

/-- **Table `222` fixes every reading of a tuple of conserved codes under an injective law**: the
statement of `blockCodes_finRule_eq_of_injective_law_f206` at table `222`, whose codes read the
windows `0^a 1^b` and `1^b 0^a`. -/
theorem blockCodes_finRule_eq_of_injective_law_f222 (n : ℕ) {L : ℕ} {k : ℕ}
    (g : Fin k → (Fin L → ZMod 2) → ZMod 2) (hg : ∀ j, g j 0 = 0)
    {F : (Fin k → FiniteConfiguration) → (Fin k → FiniteConfiguration)}
    (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f222 hq222) F
      (fun _ => FiniteConfiguration.blockCodes L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCodes L g hg (LocalRule.finRule f222 hq222 s) =
      FiniteConfiguration.blockCodes L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f222 hq222 n)
  have hmerge := Nonautonomous.Semiconj.merges_invariant hF hadv hsq
  have hwinL := fun j => window_left_threshold_eq_zero (g j)
    (window_left_eq_zero_of_merge_f222 n (g j) (hg j)
      fun T x hx y hy hm => congrFun (hmerge T x hx y hy hm) j)
  have hwinR := fun j => window_right_threshold_eq_zero (g j)
    (window_right_eq_zero_of_merge_f222 n (g j) (hg j)
      fun T x hx y hy hm => congrFun (hmerge T x hx y hy hm) j)
  have hs0 : s ≠ 0 := by
    have h := hs.2
    rw [growingPart_f222_eq_ne_zero] at h
    exact h
  obtain ⟨e, r, her, h1, h1', h2, h3⟩ := exists_endpoints222 hs0
  obtain ⟨m, hm, hnp⟩ := exists_noPair222 h1 h1' h2 h3 L
  have hread : FiniteConfiguration.blockCodes L g hg
      (LocalRule.finRule f222 hq222 ((LocalRule.finRule f222 hq222)^[m] s)) =
      FiniteConfiguration.blockCodes L g hg ((LocalRule.finRule f222 hq222)^[m] s) :=
    funext fun j => blockCode_finRule_iterate_eq222 (g j) (hg j) (hwinL j) (hwinR j) h1 h1' h2 h3
      her hm hnp
  have hit : (LocalRule.finRule f222 hq222)^[m] (LocalRule.finRule f222 hq222 s) =
      LocalRule.finRule f222 hq222 ((LocalRule.finRule f222 hq222)^[m] s) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs m 1 (by
    change FiniteConfiguration.blockCodes L g hg
        ((LocalRule.finRule f222 hq222)^[m] (LocalRule.finRule f222 hq222 s)) = _
    rw [hit]
    exact hread)

/-- **Table `202` fixes every reading of a tuple of conserved codes under an injective law**: the
statement of `blockCodes_finRule_eq_of_injective_law_f206` at table `202`, whose codes read the
windows with no `110`. -/
theorem blockCodes_finRule_eq_of_injective_law_f202 (n : ℕ) {L : ℕ} {k : ℕ}
    (g : Fin k → (Fin L → ZMod 2) → ZMod 2) (hg : ∀ j, g j 0 = 0)
    {F : (Fin k → FiniteConfiguration) → (Fin k → FiniteConfiguration)}
    (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f202 hq202) F
      (fun _ => FiniteConfiguration.blockCodes L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCodes L g hg (LocalRule.finRule f202 hq202 s) =
      FiniteConfiguration.blockCodes L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f202 hq202 n)
  have hmerge := Nonautonomous.Semiconj.merges_invariant hF hadv hsq
  obtain ⟨m, hm⟩ := reading202 (L := L) s
  refine Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs m 1 ?_
  rw [← Function.iterate_add_apply]
  exact funext fun j => hm (g j) (hg j) (vanish202 n (g j) (hg j)
    fun T x hx y hy hh => congrFun (hmerge T x hx y hy hh) j)

/-- **Table `216` fixes every reading of a tuple of conserved codes under an injective law**: the
statement of `blockCodes_finRule_eq_of_injective_law_f206` at table `216`, the mirror image of
table `202`, whose codes read the windows with no `011`. -/
theorem blockCodes_finRule_eq_of_injective_law_f216 (n : ℕ) {L : ℕ} {k : ℕ}
    (g : Fin k → (Fin L → ZMod 2) → ZMod 2) (hg : ∀ j, g j 0 = 0)
    {F : (Fin k → FiniteConfiguration) → (Fin k → FiniteConfiguration)}
    (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f216 hq216) F
      (fun _ => FiniteConfiguration.blockCodes L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCodes L g hg (LocalRule.finRule f216 hq216 s) =
      FiniteConfiguration.blockCodes L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f216 hq216 n)
  have hmerge := Nonautonomous.Semiconj.merges_invariant hF hadv hsq
  obtain ⟨m, hm⟩ := reading216 (L := L) s
  refine Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs m 1 ?_
  rw [← Function.iterate_add_apply]
  exact funext fun j => hm (g j) (hg j) (vanish216 n (g j) (hg j)
    fun T x hx y hy hh => congrFun (hmerge T x hx y hy hh) j)

/-! ## Tables `50` and `178`, by two steps -/

/-- **The readings of a tuple after two steps are the readings**, at either table, for a tuple
whose codes' local rules vanish on the single-phase windows, which an injective law on the tuple
forces. -/
private theorem blockCodes_two_eq_generic {f : LocalRule} (hf : Agree50 f) (hq : f 0 0 0 = 0)
    (hgrow : Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam =
      {s | s ≠ 0}) (n : ℕ) {L : ℕ} {k : ℕ}
    (g : Fin k → (Fin L → ZMod 2) → ZMod 2) (hg : ∀ j, g j 0 = 0)
    {F : (Fin k → FiniteConfiguration) → (Fin k → FiniteConfiguration)}
    (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f hq) F
      (fun _ => FiniteConfiguration.blockCodes L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCodes L g hg ((LocalRule.finRule f hq)^[2] s) =
      FiniteConfiguration.blockCodes L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f hq n)
  have hmerge := Nonautonomous.Semiconj.merges_invariant hF hadv hsq
  have hwin := fun j => single_eq_zero hf hq hgrow n (g j) (hg j)
    fun T x hx y hy hm => congrFun (hmerge T x hx y hy hm) j
  have hfib : ∀ i, (LocalRule.finRule f hq)^[i] s ∈ lightCone n (t + i) ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam := by
    intro i
    induction i with
    | zero => simpa using hs
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hadv (t + i) _ ih
  obtain ⟨t0, ht0⟩ := exists_noThree hf hq s
  have hne : (LocalRule.finRule f hq)^[t0] s ≠ 0 := by
    have := (hfib t0).2
    rw [hgrow] at this
    exact this
  obtain ⟨m, hm⟩ := core50 (L := L) hf hq ht0 hne
  refine Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs (t0 + m) 2 ?_
  have e1 : (LocalRule.finRule f hq)^[t0 + m] ((LocalRule.finRule f hq)^[2] s) =
      (LocalRule.finRule f hq)^[m + 2] ((LocalRule.finRule f hq)^[t0] s) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show t0 + m + 2 = m + 2 + t0 by ring]
  have e2 : (LocalRule.finRule f hq)^[t0 + m] s =
      (LocalRule.finRule f hq)^[m] ((LocalRule.finRule f hq)^[t0] s) := by
    rw [← Function.iterate_add_apply, show t0 + m = m + t0 by ring]
  change FiniteConfiguration.blockCodes L g hg
      ((LocalRule.finRule f hq)^[t0 + m] ((LocalRule.finRule f hq)^[2] s)) =
    FiniteConfiguration.blockCodes L g hg ((LocalRule.finRule f hq)^[t0 + m] s)
  rw [e1, e2]
  exact funext fun j => hm (g j) (hg j) (hwin j)

/-- **Table `50` fixes every reading of a tuple of conserved codes under an injective law, at two
steps**: a tuple of sliding block codes of any window, with an injective law on the tuple's values,
a semiconjugacy from the table's update on the light cone of any window restricted to the growing
part, is unchanged by two steps at every state of the fiber. One step does not suffice in general:
the pair of codes of the patterns `100110` and `011001`, with the exchange of its components as the
law, is not conserved by one step (`blockCodes_finRule_two_eq_of_injective_law_f50_nonvacuous`)
([RuleSpace] §2 Proposition 2.6, the merge invariance and the reduction). -/
theorem blockCodes_finRule_two_eq_of_injective_law_f50 (n : ℕ) {L : ℕ} {k : ℕ}
    (g : Fin k → (Fin L → ZMod 2) → ZMod 2) (hg : ∀ j, g j 0 = 0)
    {F : (Fin k → FiniteConfiguration) → (Fin k → FiniteConfiguration)}
    (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f50 hq50) F
      (fun _ => FiniteConfiguration.blockCodes L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCodes L g hg ((LocalRule.finRule f50 hq50)^[2] s) =
      FiniteConfiguration.blockCodes L g hg s :=
  blockCodes_two_eq_generic agree50_f50 hq50 growingPart_f50_eq_ne_zero n g hg hF hsq t s hs

/-- **Table `178` fixes every reading of a tuple of conserved codes under an injective law, at two
steps**: the statement of `blockCodes_finRule_two_eq_of_injective_law_f50` at table `178`. -/
theorem blockCodes_finRule_two_eq_of_injective_law_f178 (n : ℕ) {L : ℕ} {k : ℕ}
    (g : Fin k → (Fin L → ZMod 2) → ZMod 2) (hg : ∀ j, g j 0 = 0)
    {F : (Fin k → FiniteConfiguration) → (Fin k → FiniteConfiguration)}
    (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f178 hq178) F
      (fun _ => FiniteConfiguration.blockCodes L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCodes L g hg ((LocalRule.finRule f178 hq178)^[2] s) =
      FiniteConfiguration.blockCodes L g hg s :=
  blockCodes_two_eq_generic agree50_f178 hq178 growingPart_f178_eq_ne_zero n g hg hF hsq t s hs

/-! ## The hypotheses hold together -/

/-- **The hypotheses hold together**, at table `206` with the code of the pattern `10` read as a
tuple of length `1`, which is not zero, and the identity as the law: the local rule sends the zero
window to zero, the law is injective, the tuple closes the semiconjugacy on the light cone
restricted to the growing part, and the state with one set cell lies in the fiber at time `1`. -/
theorem blockCodes_finRule_eq_of_injective_law_f206_nonvacuous (n : ℕ) :
    (∃ w : Fin 2 → ZMod 2, codeF206 w ≠ 0) ∧ codeF206 0 = 0 ∧
      Function.Injective (id : (Fin 1 → FiniteConfiguration) → (Fin 1 → FiniteConfiguration)) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f206 hq206) id
        (fun _ => FiniteConfiguration.blockCodes 2 (fun _ : Fin 1 => codeF206)
          (fun _ => codeF206_zero))
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f206 hq206) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) ∈ lightCone n 1 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f206 hq206) FiniteConfiguration.diam := by
  obtain ⟨h1, h2, -, h4, h5⟩ := blockCode_finRule_eq_of_injective_law_f206_nonvacuous n
  exact ⟨h1, h2, Function.injective_id, fun t x hx => funext fun _ => h4 t x hx, h5⟩

/-- **The hypotheses hold together**, at table `220` with the code of the pattern `01` read as a
tuple of length `1`: the statement of `blockCodes_finRule_eq_of_injective_law_f206_nonvacuous` at
table `220`. -/
theorem blockCodes_finRule_eq_of_injective_law_f220_nonvacuous (n : ℕ) :
    (∃ w : Fin 2 → ZMod 2, codeF220 w ≠ 0) ∧ codeF220 0 = 0 ∧
      Function.Injective (id : (Fin 1 → FiniteConfiguration) → (Fin 1 → FiniteConfiguration)) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f220 hq220) id
        (fun _ => FiniteConfiguration.blockCodes 2 (fun _ : Fin 1 => codeF220)
          (fun _ => codeF220_zero))
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) ∈ lightCone n 1 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f220 hq220) FiniteConfiguration.diam := by
  obtain ⟨h1, h2, -, h4, h5⟩ := blockCode_finRule_eq_of_injective_law_f220_nonvacuous n
  exact ⟨h1, h2, Function.injective_id, fun t x hx => funext fun _ => h4 t x hx, h5⟩

/-- **The hypotheses hold together**, at table `222` with the code of the pattern `10101` read as a
tuple of length `1`: the statement of `blockCodes_finRule_eq_of_injective_law_f206_nonvacuous` at
table `222`. -/
theorem blockCodes_finRule_eq_of_injective_law_f222_nonvacuous (n : ℕ) :
    (∃ w : Fin 5 → ZMod 2, codeF222 w ≠ 0) ∧ codeF222 0 = 0 ∧
      Function.Injective (id : (Fin 1 → FiniteConfiguration) → (Fin 1 → FiniteConfiguration)) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f222 hq222) id
        (fun _ => FiniteConfiguration.blockCodes 5 (fun _ : Fin 1 => codeF222)
          (fun _ => codeF222_zero))
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) ∈ lightCone n 1 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222) FiniteConfiguration.diam := by
  obtain ⟨h1, h2, -, h4, h5⟩ := blockCode_finRule_eq_of_injective_law_f222_nonvacuous n
  exact ⟨h1, h2, Function.injective_id, fun t x hx => funext fun _ => h4 t x hx, h5⟩

/-- **The hypotheses hold together**, at table `202` with the code of the pattern `110` read as a
tuple of length `1`: the statement of `blockCodes_finRule_eq_of_injective_law_f206_nonvacuous` at
table `202`. -/
theorem blockCodes_finRule_eq_of_injective_law_f202_nonvacuous (n : ℕ) :
    (∃ w : Fin 3 → ZMod 2, codeF202 w ≠ 0) ∧ codeF202 0 = 0 ∧
      Function.Injective (id : (Fin 1 → FiniteConfiguration) → (Fin 1 → FiniteConfiguration)) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f202 hq202) id
        (fun _ => FiniteConfiguration.blockCodes 3 (fun _ : Fin 1 => codeF202)
          (fun _ => codeF202_zero))
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (1 : ℤ) (1 : ZMod 2) ∈
        lightCone n 2 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam := by
  obtain ⟨h1, h2, -, h4, h5⟩ := blockCode_finRule_eq_of_injective_law_f202_nonvacuous n
  exact ⟨h1, h2, Function.injective_id, fun t x hx => funext fun _ => h4 t x hx, h5⟩

/-- **The hypotheses hold together**, at table `216` with the code of the pattern `011` read as a
tuple of length `1`: the statement of `blockCodes_finRule_eq_of_injective_law_f206_nonvacuous` at
table `216`. -/
theorem blockCodes_finRule_eq_of_injective_law_f216_nonvacuous (n : ℕ) :
    (∃ w : Fin 3 → ZMod 2, codeF216 w ≠ 0) ∧ codeF216 0 = 0 ∧
      Function.Injective (id : (Fin 1 → FiniteConfiguration) → (Fin 1 → FiniteConfiguration)) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f216 hq216) id
        (fun _ => FiniteConfiguration.blockCodes 3 (fun _ : Fin 1 => codeF216)
          (fun _ => codeF216_zero))
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (1 : ℤ) (1 : ZMod 2) ∈
        lightCone n 2 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam := by
  obtain ⟨h1, h2, -, h4, h5⟩ := blockCode_finRule_eq_of_injective_law_f216_nonvacuous n
  exact ⟨h1, h2, Function.injective_id, fun t x hx => funext fun _ => h4 t x hx, h5⟩

namespace FiniteConfiguration

/-- The two codes marking the patterns `100110` and `011001`, as a tuple of length `2`. -/
def slipCodes : Fin 2 → (Fin 6 → ZMod 2) → ZMod 2 := ![code100110, code011001]

/-- Each of the two codes marking the patterns `100110` and `011001` sends the zero window to
zero. -/
theorem slipCodes_zero : ∀ j : Fin 2, slipCodes j 0 = 0 :=
  Fin.forall_fin_two.mpr ⟨code100110_zero, code011001_zero⟩

/-- **The tuple of the two codes is the pair of phases of a slip**: its components are the two
codes' readings, `slipPhases`. -/
theorem blockCodes_slipCodes (s : FiniteConfiguration) :
    blockCodes 6 slipCodes slipCodes_zero s = ![(slipPhases s).1, (slipPhases s).2] := by
  funext j
  fin_cases j <;> rfl

end FiniteConfiguration

section Witnesses

open FiniteConfiguration

/-- The cells `0`, `3` and `4` set read the window `100110` at the cell `0`. -/
private theorem slipState_window (k : Fin 6) :
    (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
      Finsupp.single (4 : ℤ) (1 : ZMod 2)) (0 + (k : ℕ)) = ![1, 0, 0, 1, 1, 0] k := by
  fin_cases k <;> simp

/-- The state with the cells `0`, `3` and `4` set lies in the fiber at time `5`. -/
private theorem slipState_mem (n : ℕ) :
    Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
      Finsupp.single (4 : ℤ) (1 : ZMod 2) ∈ lightCone n 5 := by
  intro i hi
  have h : i = 0 ∨ i = 3 ∨ i = 4 := by
    by_contra hne
    push Not at hne
    exact (Finsupp.mem_support_iff.mp hi) (by
      simp [Ne.symm hne.1, Ne.symm hne.2.1, Ne.symm hne.2.2])
  push_cast
  rcases h with rfl | rfl | rfl <;> omega

/-- The state with the cells `0`, `3` and `4` set is not zero. -/
private theorem slipState_ne_zero :
    Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
      Finsupp.single (4 : ℤ) (1 : ZMod 2) ≠ 0 := by
  intro h
  have := congrArg (fun y : FiniteConfiguration => y 0) h
  simp at this

/-- The pair of codes and the exchange of its components at a table whose step exchanges the pair of
phases: the hypotheses hold together, and one step does not conserve the reading at the state with
the cells `0`, `3` and `4` set. -/
private theorem blockCodes_slip_nonvacuous (n : ℕ) {f : LocalRule} (hq : f 0 0 0 = 0)
    (hswap : ∀ s : FiniteConfiguration, slipPhases (LocalRule.finRule f hq s) =
      Prod.swap (slipPhases s))
    (hgrow : Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam =
      {s | s ≠ 0}) :
    Function.Injective (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0]) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f hq)
        (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0])
        (fun _ => blockCodes 6 slipCodes slipCodes_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
        Finsupp.single (4 : ℤ) (1 : ZMod 2) ∈ lightCone n 5 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam ∧
      blockCodes 6 slipCodes slipCodes_zero
        (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
          Finsupp.single (4 : ℤ) (1 : ZMod 2)) ≠ 0 ∧
      (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0])
          (blockCodes 6 slipCodes slipCodes_zero
            (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
              Finsupp.single (4 : ℤ) (1 : ZMod 2))) ≠
        blockCodes 6 slipCodes slipCodes_zero
          (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
            Finsupp.single (4 : ℤ) (1 : ZMod 2)) ∧
      blockCodes 6 slipCodes slipCodes_zero
          (LocalRule.finRule f hq
            (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
              Finsupp.single (4 : ℤ) (1 : ZMod 2))) ≠
        blockCodes 6 slipCodes slipCodes_zero
          (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
            Finsupp.single (4 : ℤ) (1 : ZMod 2)) := by
  have hinj : Function.Injective (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0]) := by
    intro v w h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    funext j
    fin_cases j
    · exact h1
    · exact h0
  have hsq : Nonautonomous.Semiconj (LocalRule.finRule f hq)
      (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0])
      (fun _ => blockCodes 6 slipCodes slipCodes_zero)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam) := by
    intro t x _
    funext j
    fin_cases j
    · exact congrArg Prod.fst (hswap x)
    · exact congrArg Prod.snd (hswap x)
  have hr0 : blockCodes 6 slipCodes slipCodes_zero
      (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
        Finsupp.single (4 : ℤ) (1 : ZMod 2)) 0 0 = 1 := by
    change blockCode 6 code100110 code100110_zero _ 0 = 1
    rw [blockCode_apply]
    have e : (fun k : Fin 6 => (Finsupp.single (0 : ℤ) (1 : ZMod 2) +
        Finsupp.single (3 : ℤ) (1 : ZMod 2) + Finsupp.single (4 : ℤ) (1 : ZMod 2))
          (0 + (k : ℕ))) = ![1, 0, 0, 1, 1, 0] := funext slipState_window
    rw [e]
    decide
  have hr1 : blockCodes 6 slipCodes slipCodes_zero
      (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
        Finsupp.single (4 : ℤ) (1 : ZMod 2)) 1 0 = 0 := by
    change blockCode 6 code011001 code011001_zero _ 0 = 0
    rw [blockCode_apply]
    have e : (fun k : Fin 6 => (Finsupp.single (0 : ℤ) (1 : ZMod 2) +
        Finsupp.single (3 : ℤ) (1 : ZMod 2) + Finsupp.single (4 : ℤ) (1 : ZMod 2))
          (0 + (k : ℕ))) = ![1, 0, 0, 1, 1, 0] := funext slipState_window
    rw [e]
    decide
  have hne : (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0])
      (blockCodes 6 slipCodes slipCodes_zero
        (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
          Finsupp.single (4 : ℤ) (1 : ZMod 2))) ≠
      blockCodes 6 slipCodes slipCodes_zero
        (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
          Finsupp.single (4 : ℤ) (1 : ZMod 2)) := by
    intro h
    have h0 := DFunLike.congr_fun (congrFun h 0) 0
    change blockCodes 6 slipCodes slipCodes_zero _ 1 0 =
      blockCodes 6 slipCodes slipCodes_zero _ 0 0 at h0
    rw [hr0, hr1] at h0
    exact absurd h0 (by decide)
  have hmem : Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
      Finsupp.single (4 : ℤ) (1 : ZMod 2) ∈ lightCone n 5 ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam :=
    ⟨slipState_mem n, by rw [hgrow]; exact slipState_ne_zero⟩
  refine ⟨hinj, hsq, hmem, ?_, hne, ?_⟩
  · intro h
    have h0 := DFunLike.congr_fun (congrFun h 0) 0
    rw [hr0] at h0
    exact absurd h0 (by decide)
  · intro hh
    exact hne ((hsq 5 _ hmem).symm.trans hh)

/-- **The hypotheses hold together**, at table `50` with the pair of codes of the patterns `100110`
and `011001` and the exchange of its two components as the law: the law is injective, the pair
closes the semiconjugacy on the light cone restricted to the growing part, the state with the cells
`0`, `3` and `4` set lies in the fiber at time `5` with a reading that is not zero, the law is not
the identity on that reading, and one step changes the reading there, so that two steps cannot be
replaced by one. -/
theorem blockCodes_finRule_two_eq_of_injective_law_f50_nonvacuous (n : ℕ) :
    Function.Injective (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0]) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f50 hq50)
        (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0])
        (fun _ => blockCodes 6 slipCodes slipCodes_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
        Finsupp.single (4 : ℤ) (1 : ZMod 2) ∈ lightCone n 5 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f50 hq50) FiniteConfiguration.diam ∧
      blockCodes 6 slipCodes slipCodes_zero
        (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
          Finsupp.single (4 : ℤ) (1 : ZMod 2)) ≠ 0 ∧
      (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0])
          (blockCodes 6 slipCodes slipCodes_zero
            (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
              Finsupp.single (4 : ℤ) (1 : ZMod 2))) ≠
        blockCodes 6 slipCodes slipCodes_zero
          (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
            Finsupp.single (4 : ℤ) (1 : ZMod 2)) ∧
      blockCodes 6 slipCodes slipCodes_zero
          (LocalRule.finRule f50 hq50
            (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
              Finsupp.single (4 : ℤ) (1 : ZMod 2))) ≠
        blockCodes 6 slipCodes slipCodes_zero
          (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
            Finsupp.single (4 : ℤ) (1 : ZMod 2)) :=
  blockCodes_slip_nonvacuous n hq50 slipPhases_finRule_f50 growingPart_f50_eq_ne_zero

/-- **The hypotheses hold together**, at table `178` with the pair of codes of the patterns `100110`
and `011001` and the exchange of its two components as the law: the statement of
`blockCodes_finRule_two_eq_of_injective_law_f50_nonvacuous` at table `178`. -/
theorem blockCodes_finRule_two_eq_of_injective_law_f178_nonvacuous (n : ℕ) :
    Function.Injective (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0]) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f178 hq178)
        (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0])
        (fun _ => blockCodes 6 slipCodes slipCodes_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
        Finsupp.single (4 : ℤ) (1 : ZMod 2) ∈ lightCone n 5 ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f178 hq178) FiniteConfiguration.diam ∧
      blockCodes 6 slipCodes slipCodes_zero
        (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
          Finsupp.single (4 : ℤ) (1 : ZMod 2)) ≠ 0 ∧
      (fun v : Fin 2 → FiniteConfiguration => ![v 1, v 0])
          (blockCodes 6 slipCodes slipCodes_zero
            (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
              Finsupp.single (4 : ℤ) (1 : ZMod 2))) ≠
        blockCodes 6 slipCodes slipCodes_zero
          (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
            Finsupp.single (4 : ℤ) (1 : ZMod 2)) ∧
      blockCodes 6 slipCodes slipCodes_zero
          (LocalRule.finRule f178 hq178
            (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
              Finsupp.single (4 : ℤ) (1 : ZMod 2))) ≠
        blockCodes 6 slipCodes slipCodes_zero
          (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (3 : ℤ) (1 : ZMod 2) +
            Finsupp.single (4 : ℤ) (1 : ZMod 2)) :=
  blockCodes_slip_nonvacuous n hq178 slipPhases_finRule_f178 growingPart_f178_eq_ne_zero

end Witnesses

end ECA

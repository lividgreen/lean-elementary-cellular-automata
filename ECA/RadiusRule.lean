module

public import ECA.EndpointClasses
public import Mathlib.Data.Int.Interval
public import Nonautonomous.GrowingWidth

/-!
# Local rules of radius `r` on finite configurations, and their two ends ([RuleSpace] §3)

A local rule of radius `r` over a set of states with a quiescent state `0` reads the `2 r + 1`
cells around a cell. Its global map acts on the finitely supported configurations of the line, and
[RuleSpace] §2 Definitions 2.3 and 2.4 give the growing part under the support diameter. This
module is [RuleSpace] §3 Proposition 3.9(i).

A rule has a *left stall* when, for some word `u_0 u_1 …` beginning with a nonzero state, the `r`
windows `0^(2r-i) u_0 … u_i`, `i < r`, are all mapped to `0`: these are the windows of the `r` cells
left of a leftmost nonzero cell. A *right stall* is the mirror. A rule with neither pushes a nonzero
cell beyond each end of every nonzero finite configuration in one step, and conversely.

## Main results

* `RadiusRule.finMap`: the global map on finitely supported configurations.
* `supportDiam`: the support diameter of a finitely supported configuration.
* `RadiusRule.endsMoveOut_iff`: the ends move out exactly when the rule stalls at neither end.
* `RadiusRule.supportDiam_iterate_ge`, `RadiusRule.mem_growingPart_of_endsMoveOut`: under that
  condition the diameter grows by at least two at each step, so every nonzero finite
  configuration lies in the growing part.
* `RadiusRule.endsMoveOut_nonvacuous`: rule `90` has the property.
* `RadiusRule.not_endsMoveOut_center`: the rule copying the centre cell does not.
-/

@[expose] public section

namespace ECA

variable {α : Type*} {r : ℕ}

/-- A local rule of radius `r` over `α`: the value at a cell from the `2 r + 1` cells around it,
left to right. -/
abbrev RadiusRule (r : ℕ) (α : Type*) := (Fin (2 * r + 1) → α) → α

/-- The state `0` is quiescent: the all-`0` window is mapped to `0`. -/
def RadiusRule.Quiescent [Zero α] (f : RadiusRule r α) : Prop := f (fun _ => 0) = 0

/-- **The global map** of a quiescent local rule of radius `r`, on finitely supported
configurations: the value at `i` is read from the cells `i - r, …, i + r`. -/
noncomputable def RadiusRule.finMap [Zero α] (f : RadiusRule r α) (hf : f.Quiescent)
    (s : ℤ →₀ α) : ℤ →₀ α :=
  Finsupp.onFinset (s.support.biUnion fun p => Finset.Icc (p - r) (p + r))
    (fun i => f (fun j => s (i - r + j)))
    (fun i hi => by
      by_contra hcon
      apply hi
      have h0 : (fun j : Fin (2 * r + 1) => s (i - r + j)) = fun _ => 0 := by
        funext j
        by_contra hj
        refine hcon (Finset.mem_biUnion.mpr
          ⟨i - r + j, Finsupp.mem_support_iff.mpr hj, Finset.mem_Icc.mpr ?_⟩)
        have := j.isLt
        omega
      rw [h0]
      exact hf)

/-- The value of the global map at a cell. -/
theorem RadiusRule.finMap_apply [Zero α] (f : RadiusRule r α) (hf : f.Quiescent) (s : ℤ →₀ α)
    (i : ℤ) : f.finMap hf s i = f (fun j => s (i - r + j)) :=
  Finsupp.onFinset_apply

/-- A local rule of radius one over two states, as a rule of radius `1`. -/
def RadiusRule.ofLocalRule (f : LocalRule) : RadiusRule 1 (ZMod 2) := fun w => f (w 0) (w 1) (w 2)

/-- The global map of a rule of radius one is `LocalRule.finRule`. -/
theorem RadiusRule.finMap_ofLocalRule (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : (RadiusRule.ofLocalRule f).Quiescent) (s : FiniteConfiguration) :
    (RadiusRule.ofLocalRule f).finMap hf s = LocalRule.finRule f hq s := by
  ext i
  rw [RadiusRule.finMap_apply, LocalRule.finRule_apply]
  simp [RadiusRule.ofLocalRule, show i - 1 + 2 = i + 1 by ring]

/-- **The support diameter** of a finitely supported configuration: the distance from the leftmost
to the rightmost nonzero cell plus one, and `0` at the zero configuration. -/
noncomputable def supportDiam [Zero α] (s : ℤ →₀ α) : ℕ :=
  if h : s.support.Nonempty then (s.support.max' h - s.support.min' h).toNat + 1 else 0

/-- Over two states the support diameter is `FiniteConfiguration.diam`. -/
theorem supportDiam_eq_diam (s : FiniteConfiguration) :
    supportDiam s = FiniteConfiguration.diam s := rfl

/-- The window `0^(2r-i) u_0 … u_i`, read by the cell `r - i` to the left of a leftmost nonzero
cell. -/
def leftWindow [Zero α] (r : ℕ) (u : ℕ → α) (i : ℕ) : Fin (2 * r + 1) → α :=
  fun j => if 2 * r - i ≤ (j : ℕ) then u (j - (2 * r - i)) else 0

/-- The window `u_i … u_0 0^(2r-i)`, the mirror of `leftWindow`. -/
def rightWindow [Zero α] (r : ℕ) (u : ℕ → α) (i : ℕ) : Fin (2 * r + 1) → α :=
  fun j => if (j : ℕ) ≤ i then u (i - j) else 0

/-- **A left stall**: a word beginning with a nonzero state whose `r` left windows are all mapped
to `0`. -/
def RadiusRule.LeftStalls [Zero α] (f : RadiusRule r α) : Prop :=
  ∃ u : ℕ → α, u 0 ≠ 0 ∧ ∀ i < r, f (leftWindow r u i) = 0

/-- **A right stall**, the mirror of `RadiusRule.LeftStalls`. -/
def RadiusRule.RightStalls [Zero α] (f : RadiusRule r α) : Prop :=
  ∃ u : ℕ → α, u 0 ≠ 0 ∧ ∀ i < r, f (rightWindow r u i) = 0

/-- **The ends move out**: every nonzero finite configuration gains a nonzero cell beyond each of
its ends in one step. -/
def RadiusRule.EndsMoveOut [Zero α] (f : RadiusRule r α) (hf : f.Quiescent) : Prop :=
  ∀ s : ℤ →₀ α, s ≠ 0 →
    (∃ i, f.finMap hf s i ≠ 0 ∧ ∀ j, s j ≠ 0 → i < j) ∧
    (∃ i, f.finMap hf s i ≠ 0 ∧ ∀ j, s j ≠ 0 → j < i)

private theorem endsMoveOut_of_not_stalls [Zero α] {f : RadiusRule r α} (hf : f.Quiescent)
    (hL : ¬ f.LeftStalls) (hR : ¬ f.RightStalls) : f.EndsMoveOut hf := by
  intro s hs
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  constructor
  · set p := s.support.min' hne with hp
    have hmin : ∀ j, s j ≠ 0 → p ≤ j := fun j hj =>
      s.support.min'_le j (Finsupp.mem_support_iff.mpr hj)
    have hu0 : s (p + ((0 : ℕ) : ℤ)) ≠ 0 := by
      simpa using Finsupp.mem_support_iff.mp (s.support.min'_mem hne)
    have : ∃ i < r, f (leftWindow r (fun k => s (p + (k : ℤ))) i) ≠ 0 := by
      by_contra h
      push Not at h
      exact hL ⟨fun k => s (p + (k : ℤ)), hu0, h⟩
    obtain ⟨i, hi, hfi⟩ := this
    refine ⟨p - r + i, ?_, fun j hj => ?_⟩
    · have hw : (fun j : Fin (2 * r + 1) => s (p - r + i - r + j))
          = leftWindow r (fun k => s (p + (k : ℤ))) i := by
        funext j
        unfold leftWindow
        split_ifs with h
        · congr 1
          omega
        · by_contra hc
          have := hmin _ hc
          omega
      rw [RadiusRule.finMap_apply, hw]
      exact hfi
    · have := hmin j hj
      omega
  · set p := s.support.max' hne with hp
    have hmax : ∀ j, s j ≠ 0 → j ≤ p := fun j hj =>
      s.support.le_max' j (Finsupp.mem_support_iff.mpr hj)
    have hu0 : s (p - ((0 : ℕ) : ℤ)) ≠ 0 := by
      simpa using Finsupp.mem_support_iff.mp (s.support.max'_mem hne)
    have : ∃ i < r, f (rightWindow r (fun k => s (p - (k : ℤ))) i) ≠ 0 := by
      by_contra h
      push Not at h
      exact hR ⟨fun k => s (p - (k : ℤ)), hu0, h⟩
    obtain ⟨i, hi, hfi⟩ := this
    refine ⟨p + r - i, ?_, fun j hj => ?_⟩
    · have hw : (fun j : Fin (2 * r + 1) => s (p + r - i - r + j))
          = rightWindow r (fun k => s (p - (k : ℤ))) i := by
        funext j
        unfold rightWindow
        split_ifs with h
        · congr 1
          omega
        · by_contra hc
          have := hmax _ hc
          omega
      rw [RadiusRule.finMap_apply, hw]
      exact hfi
    · have := hmax j hj
      omega

private theorem not_leftStalls_of_endsMoveOut [Zero α] {f : RadiusRule r α} (hf : f.Quiescent)
    (h : f.EndsMoveOut hf) : ¬ f.LeftStalls := by
  rintro ⟨u, hu0, hu⟩
  set m : ℕ := max r 1 with hm
  let s : ℤ →₀ α := Finsupp.onFinset (Finset.Ico (0 : ℤ) m)
    (fun x => if 0 ≤ x ∧ x < m then u x.toNat else 0)
    (fun x hx => by
      rw [Finset.mem_Ico]
      by_contra hc
      exact hx (ite_eq_right hc))
  have hsx : ∀ x : ℤ, s x = if 0 ≤ x ∧ x < m then u x.toNat else 0 := fun _ => rfl
  have hs0 : s 0 = u 0 := by
    rw [hsx, ite_eq_left (by omega)]
    rfl
  have hsne : s ≠ 0 := fun hc => hu0 (by rw [← hs0, hc]; rfl)
  obtain ⟨⟨i, hi, hlt⟩, -⟩ := h s hsne
  have hi0 : i < 0 := hlt 0 (by rw [hs0]; exact hu0)
  apply hi
  rw [RadiusRule.finMap_apply]
  by_cases hir : i < -(r : ℤ)
  · have hw : (fun j : Fin (2 * r + 1) => s (i - r + j)) = fun _ => 0 := by
      funext j
      have := j.isLt
      rw [hsx, ite_eq_right (by omega)]
    rw [hw]
    exact hf
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = i + r := ⟨(i + r).toNat, by omega⟩
    have hkr : k < r := by omega
    have hw : (fun j : Fin (2 * r + 1) => s (i - r + j)) = leftWindow r u k := by
      funext j
      have := j.isLt
      unfold leftWindow
      rw [hsx]
      by_cases hj : 2 * r - k ≤ (j : ℕ)
      · rw [ite_eq_left hj, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right hj, ite_eq_right (by omega)]
    rw [hw]
    exact hu k hkr

private theorem not_rightStalls_of_endsMoveOut [Zero α] {f : RadiusRule r α} (hf : f.Quiescent)
    (h : f.EndsMoveOut hf) : ¬ f.RightStalls := by
  rintro ⟨u, hu0, hu⟩
  set m : ℕ := max r 1 with hm
  let s : ℤ →₀ α := Finsupp.onFinset (Finset.Ioc (-(m : ℤ)) 0)
    (fun x => if -(m : ℤ) < x ∧ x ≤ 0 then u (-x).toNat else 0)
    (fun x hx => by
      rw [Finset.mem_Ioc]
      by_contra hc
      exact hx (ite_eq_right hc))
  have hsx : ∀ x : ℤ, s x = if -(m : ℤ) < x ∧ x ≤ 0 then u (-x).toNat else 0 := fun _ => rfl
  have hs0 : s 0 = u 0 := by
    rw [hsx, ite_eq_left (by omega)]
    rfl
  have hsne : s ≠ 0 := fun hc => hu0 (by rw [← hs0, hc]; rfl)
  obtain ⟨-, ⟨i, hi, hlt⟩⟩ := h s hsne
  have hi0 : 0 < i := hlt 0 (by rw [hs0]; exact hu0)
  apply hi
  rw [RadiusRule.finMap_apply]
  by_cases hir : (r : ℤ) < i
  · have hw : (fun j : Fin (2 * r + 1) => s (i - r + j)) = fun _ => 0 := by
      funext j
      rw [hsx, ite_eq_right (by omega)]
    rw [hw]
    exact hf
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = r - i := ⟨(r - i).toNat, by omega⟩
    have hkr : k < r := by omega
    have hw : (fun j : Fin (2 * r + 1) => s (i - r + j)) = rightWindow r u k := by
      funext j
      have := j.isLt
      unfold rightWindow
      rw [hsx]
      by_cases hj : (j : ℕ) ≤ k
      · rw [ite_eq_left hj, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right hj, ite_eq_right (by omega)]
    rw [hw]
    exact hu k hkr

/-- **The ends move out exactly when the rule stalls at neither end**. -/
theorem RadiusRule.endsMoveOut_iff [Zero α] {f : RadiusRule r α} (hf : f.Quiescent) :
    f.EndsMoveOut hf ↔ ¬ f.LeftStalls ∧ ¬ f.RightStalls :=
  ⟨fun h => ⟨not_leftStalls_of_endsMoveOut hf h, not_rightStalls_of_endsMoveOut hf h⟩,
    fun h => endsMoveOut_of_not_stalls hf h.1 h.2⟩

private theorem supportDiam_step [Zero α] {f : RadiusRule r α} (hf : f.Quiescent)
    (h : f.EndsMoveOut hf) {s : ℤ →₀ α} (hs : s ≠ 0) :
    f.finMap hf s ≠ 0 ∧ supportDiam s + 2 ≤ supportDiam (f.finMap hf s) := by
  obtain ⟨⟨a, ha, hal⟩, ⟨b, hb, hbr⟩⟩ := h s hs
  have hne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs
  have ha' : a ∈ (f.finMap hf s).support := Finsupp.mem_support_iff.mpr ha
  have hb' : b ∈ (f.finMap hf s).support := Finsupp.mem_support_iff.mpr hb
  have hne' : (f.finMap hf s).support.Nonempty := ⟨a, ha'⟩
  refine ⟨Finsupp.support_nonempty_iff.mp hne', ?_⟩
  have h1 := hal _ (Finsupp.mem_support_iff.mp (s.support.min'_mem hne))
  have h2 := hbr _ (Finsupp.mem_support_iff.mp (s.support.max'_mem hne))
  have h3 := (f.finMap hf s).support.min'_le a ha'
  have h4 := (f.finMap hf s).support.le_max' b hb'
  have h5 := s.support.min'_le _ (s.support.max'_mem hne)
  unfold supportDiam
  rw [dite_eq_left hne, dite_eq_left hne']
  omega

/-- **Where the ends move out, the support diameter grows by at least two at every step**. -/
theorem RadiusRule.supportDiam_iterate_ge [Zero α] {f : RadiusRule r α} {hf : f.Quiescent}
    (h : f.EndsMoveOut hf) {s : ℤ →₀ α} (hs : s ≠ 0) (t : ℕ) :
    supportDiam s + 2 * t ≤ supportDiam ((f.finMap hf)^[t] s) := by
  have key : (f.finMap hf)^[t] s ≠ 0 ∧
      supportDiam s + 2 * t ≤ supportDiam ((f.finMap hf)^[t] s) := by
    induction t with
    | zero => exact ⟨hs, le_rfl⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have := supportDiam_step hf h ih.1
      exact ⟨this.1, by omega⟩
  exact key.2

/-- **Where the ends move out, every nonzero finite configuration is in the growing part** under
the support diameter. -/
theorem RadiusRule.mem_growingPart_of_endsMoveOut [Zero α] {f : RadiusRule r α}
    {hf : f.Quiescent} (h : f.EndsMoveOut hf) {s : ℤ →₀ α} (hs : s ≠ 0) :
    s ∈ Nonautonomous.GrowingPart (f.finMap hf) supportDiam := by
  intro N
  refine ⟨N + 1, ?_⟩
  have := RadiusRule.supportDiam_iterate_ge h hs (N + 1)
  omega

/-- **The hypotheses hold together at rule `90`**: it is quiescent, its ends move out, and from
the single cell the diameter grows by at least two at every step. -/
theorem RadiusRule.endsMoveOut_nonvacuous :
    ∃ hf : (RadiusRule.ofLocalRule f90).Quiescent,
      (RadiusRule.ofLocalRule f90).EndsMoveOut hf ∧
      (Finsupp.single 0 1 : ℤ →₀ ZMod 2) ≠ 0 ∧
      ∀ t, supportDiam (Finsupp.single 0 1 : ℤ →₀ ZMod 2) + 2 * t ≤
        supportDiam (((RadiusRule.ofLocalRule f90).finMap hf)^[t] (Finsupp.single 0 1)) := by
  have hf : (RadiusRule.ofLocalRule f90).Quiescent := by
    simp [RadiusRule.Quiescent, RadiusRule.ofLocalRule, f90]
  have h : (RadiusRule.ofLocalRule f90).EndsMoveOut hf := by
    rw [RadiusRule.endsMoveOut_iff]
    constructor
    · rintro ⟨u, hu0, hu⟩
      apply hu0
      simpa [RadiusRule.ofLocalRule, f90, leftWindow] using hu 0 one_pos
    · rintro ⟨u, hu0, hu⟩
      apply hu0
      simpa [RadiusRule.ofLocalRule, f90, rightWindow] using hu 0 one_pos
  have hs : (Finsupp.single 0 1 : ℤ →₀ ZMod 2) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  exact ⟨hf, h, hs, RadiusRule.supportDiam_iterate_ge h hs⟩

/-- **The rule copying the centre cell** is quiescent and its ends do not move out, at every radius
and every set of states with a nonzero state. -/
theorem RadiusRule.not_endsMoveOut_center (r : ℕ) (α : Type*) [Zero α] [Nontrivial α] :
    ∃ hf : RadiusRule.Quiescent (fun w : Fin (2 * r + 1) → α => w ⟨r, by omega⟩),
      ¬ RadiusRule.EndsMoveOut (fun w : Fin (2 * r + 1) → α => w ⟨r, by omega⟩) hf := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : α)
  have hs : (Finsupp.single 0 a : ℤ →₀ α) ≠ 0 := Finsupp.single_ne_zero.mpr ha
  obtain ⟨⟨i, hi, hlt⟩, -⟩ := h _ hs
  have hi0 : i < 0 := hlt 0 (by simpa using ha)
  apply hi
  refine (RadiusRule.finMap_apply _ _ _ _).trans ?_
  change (Finsupp.single 0 a : ℤ →₀ α) (i - r + r) = 0
  rw [sub_add_cancel, Finsupp.single_eq_of_ne (by omega)]

end ECA

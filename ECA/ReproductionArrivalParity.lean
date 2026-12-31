module

public import ECA.KinkMonotone
public import ECA.Rule218Columns

/-!
# No start comes to reproduce a pattern at rules `26`, `82` and `218`
([RuleSpace] §5 Proposition 5.58)

Rules `26`, `82` and `218` reproduce exactly the nonzero finite configurations of one parity. At
each of them one step keeps a nonzero configuration that is not of one parity from becoming one, so
a finite configuration has an iterate that is a reproduced pattern only when it is a reproduced
pattern already.

At rules `26` and `218` the neighbourhoods `0 0 1` and `0 1 1` both give a set cell, so the cell
left of the leftmost set cell and the cell left of the leftmost set cell of the other parity are
both set in the image, and they have different parities. Rule `82` is the mirror case, with the
neighbourhoods `1 0 0` and `1 1 0` read at the right end.

## Main results

* `not_oneParity_step_f26`, `not_oneParity_step_f82`, `not_oneParity_step_f218` — one step takes a
  nonzero configuration that is not of one parity to one that is not of one parity, each with a
  `_nonvacuous` witness.
* `exists_reproduces_iterate_f26_iff`, `exists_reproduces_iterate_f82_iff`,
  `exists_reproduces_iterate_f218_iff` — some iterate is reproduced exactly when the configuration
  itself is.
-/

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## One step -/

/-- At a quiescent rule with `f 0 0 1 = 1` and `f 0 1 1 = 1`, one step keeps a nonzero
configuration that is not of one parity away from one parity. -/
private theorem not_oneParity_finRule_of_leftTaps (f : LocalRule) (hq : f 0 0 0 = 0)
    (h1 : f 0 0 1 = 1) (h2 : f 0 1 1 = 1) {z : FiniteConfiguration} (hz : z ≠ 0)
    (hp : ¬ OneParity z) : ¬ OneParity (finRule f hq z) := by
  intro himg
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hf : ∀ x : ZMod 2, f 0 x 1 = 1 := by
    intro x
    rcases eq_or_ne x 0 with hx | hx
    · rw [hx, h1]
    · rw [h01 x hx, h2]
  have hne : z.support.Nonempty := Finsupp.support_nonempty_iff.mpr hz
  set p := z.support.min' hne with hpdef
  have hpm : z p ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
  have hlo : ∀ i, i < p → z i = 0 := fun i hi =>
    Finsupp.notMem_support_iff.mp fun h => not_le.mpr hi (Finset.min'_le _ _ h)
  have hS : (z.support.filter fun i => ¬ Even (i - p)).Nonempty := by
    by_contra hc
    have hall : ∀ i, z i ≠ 0 → Even (i - p) := fun i hi => by
      by_contra hodd
      exact hc ⟨i, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hi, hodd⟩⟩
    refine hp fun i j hi hj => ?_
    have h := (hall i hi).sub (hall j hj)
    rwa [sub_sub_sub_cancel_right] at h
  set b := (z.support.filter fun i => ¬ Even (i - p)).min' hS with hbdef
  obtain ⟨hbm, hbodd⟩ := Finset.mem_filter.mp
    (Finset.min'_mem (z.support.filter fun i => ¬ Even (i - p)) hS)
  rw [← hbdef] at hbm hbodd
  have hb2 : z (b - 2) = 0 := by
    by_contra hc
    have hmem : b - 2 ∈ z.support.filter fun i => ¬ Even (i - p) := by
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hc, ?_⟩
      rw [Int.even_iff] at hbodd ⊢
      omega
    have := Finset.min'_le _ _ hmem
    omega
  have hleft : finRule f hq z (p - 1) ≠ 0 := by
    rw [finRule_apply, show p - 1 - 1 = p - 2 by ring, show p - 1 + 1 = p by ring,
      hlo (p - 2) (by omega), hlo (p - 1) (by omega), h01 _ hpm, h1]
    exact one_ne_zero
  have hright : finRule f hq z (b - 1) ≠ 0 := by
    rw [finRule_apply, show b - 1 - 1 = b - 2 by ring, show b - 1 + 1 = b by ring, hb2,
      h01 _ (Finsupp.mem_support_iff.mp hbm), hf]
    exact one_ne_zero
  have h := himg _ _ hright hleft
  rw [sub_sub_sub_cancel_right] at h
  exact hbodd h

/-- At a quiescent rule with `f 1 0 0 = 1` and `f 1 1 0 = 1`, one step keeps a nonzero
configuration that is not of one parity away from one parity. -/
private theorem not_oneParity_finRule_of_rightTaps (f : LocalRule) (hq : f 0 0 0 = 0)
    (h1 : f 1 0 0 = 1) (h2 : f 1 1 0 = 1) {z : FiniteConfiguration} (hz : z ≠ 0)
    (hp : ¬ OneParity z) : ¬ OneParity (finRule f hq z) := by
  intro himg
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hf : ∀ x : ZMod 2, f 1 x 0 = 1 := by
    intro x
    rcases eq_or_ne x 0 with hx | hx
    · rw [hx, h1]
    · rw [h01 x hx, h2]
  have hne : z.support.Nonempty := Finsupp.support_nonempty_iff.mpr hz
  set s := z.support.max' hne with hsdef
  have hsm : z s ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne)
  have hhi : ∀ i, s < i → z i = 0 := fun i hi =>
    Finsupp.notMem_support_iff.mp fun h => not_le.mpr hi (Finset.le_max' _ _ h)
  have hS : (z.support.filter fun i => ¬ Even (i - s)).Nonempty := by
    by_contra hc
    have hall : ∀ i, z i ≠ 0 → Even (i - s) := fun i hi => by
      by_contra hodd
      exact hc ⟨i, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hi, hodd⟩⟩
    refine hp fun i j hi hj => ?_
    have h := (hall i hi).sub (hall j hj)
    rwa [sub_sub_sub_cancel_right] at h
  set b := (z.support.filter fun i => ¬ Even (i - s)).max' hS with hbdef
  obtain ⟨hbm, hbodd⟩ := Finset.mem_filter.mp
    (Finset.max'_mem (z.support.filter fun i => ¬ Even (i - s)) hS)
  rw [← hbdef] at hbm hbodd
  have hb2 : z (b + 2) = 0 := by
    by_contra hc
    have hmem : b + 2 ∈ z.support.filter fun i => ¬ Even (i - s) := by
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hc, ?_⟩
      rw [Int.even_iff] at hbodd ⊢
      omega
    have := Finset.le_max' _ _ hmem
    omega
  have hright : finRule f hq z (s + 1) ≠ 0 := by
    rw [finRule_apply, show s + 1 - 1 = s by ring, show s + 1 + 1 = s + 2 by ring,
      hhi (s + 1) (by omega), hhi (s + 2) (by omega), h01 _ hsm, h1]
    exact one_ne_zero
  have hleft : finRule f hq z (b + 1) ≠ 0 := by
    rw [finRule_apply, show b + 1 - 1 = b by ring, show b + 1 + 1 = b + 2 by ring, hb2,
      h01 _ (Finsupp.mem_support_iff.mp hbm), hf]
    exact one_ne_zero
  have h := himg _ _ hleft hright
  rw [add_sub_add_right_eq_sub] at h
  exact hbodd h

/-- **At rule `26` one step takes a nonzero configuration that is not of one parity to one that is
not of one parity** ([RuleSpace] §5 Proposition 5.58). -/
theorem not_oneParity_step_f26 (z : FiniteConfiguration) (hz : z ≠ 0) (hp : ¬ OneParity z) :
    ¬ OneParity (finRule f26 hq26 z) :=
  not_oneParity_finRule_of_leftTaps f26 hq26 (by decide) (by decide) hz hp

/-- **At rule `82` one step takes a nonzero configuration that is not of one parity to one that is
not of one parity** ([RuleSpace] §5 Proposition 5.58). -/
theorem not_oneParity_step_f82 (z : FiniteConfiguration) (hz : z ≠ 0) (hp : ¬ OneParity z) :
    ¬ OneParity (finRule f82 hq82 z) :=
  not_oneParity_finRule_of_rightTaps f82 hq82 (by decide) (by decide) hz hp

/-- **At rule `218` one step takes a nonzero configuration that is not of one parity to one that is
not of one parity** ([RuleSpace] §5 Proposition 5.58). -/
theorem not_oneParity_step_f218 (z : FiniteConfiguration) (hz : z ≠ 0) (hp : ¬ OneParity z) :
    ¬ OneParity (finRule f218 hq218 z) :=
  not_oneParity_finRule_of_leftTaps f218 hq218 (by decide) (by decide) hz hp

/-! ## The witnesses -/

/-- The configuration whose set cells are `0` and `1`. -/
private noncomputable def adjacentPair : FiniteConfiguration :=
  Finsupp.single 0 1 + Finsupp.single 1 1

private theorem adjacentPair_apply (i : ℤ) :
    adjacentPair i = (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) := by
  simp only [adjacentPair, add_apply, Finsupp.single_apply, @eq_comm ℤ i]

private theorem adjacentPair_ne_zero : adjacentPair ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  rw [adjacentPair_apply] at h0
  exact one_ne_zero h0

private theorem not_oneParity_of_adjacent {s : FiniteConfiguration} (i : ℤ) (h0 : s i ≠ 0)
    (h1 : s (i + 1) ≠ 0) : ¬ OneParity s := by
  intro h
  have := h _ _ h1 h0
  rw [add_sub_cancel_left] at this
  exact Int.not_even_one this

private theorem not_oneParity_adjacentPair : ¬ OneParity adjacentPair :=
  not_oneParity_of_adjacent 0 (by rw [adjacentPair_apply]; decide)
    (by rw [adjacentPair_apply]; decide)

/-- **The hypotheses of the one-step statement at rule `26` meet** at the configuration with set
cells `0` and `1`, whose image has the adjacent set cells `-1` and `0`. -/
theorem not_oneParity_step_f26_nonvacuous :
    ∃ z : FiniteConfiguration, z ≠ 0 ∧ ¬ OneParity z ∧ ¬ OneParity (finRule f26 hq26 z) := by
  refine ⟨adjacentPair, adjacentPair_ne_zero, not_oneParity_adjacentPair,
    not_oneParity_of_adjacent (-1) ?_ ?_⟩ <;>
    · simp only [finRule_apply, adjacentPair_apply]
      decide

/-- **The hypotheses of the one-step statement at rule `82` meet** at the configuration with set
cells `0` and `1`, whose image has the adjacent set cells `1` and `2`. -/
theorem not_oneParity_step_f82_nonvacuous :
    ∃ z : FiniteConfiguration, z ≠ 0 ∧ ¬ OneParity z ∧ ¬ OneParity (finRule f82 hq82 z) := by
  refine ⟨adjacentPair, adjacentPair_ne_zero, not_oneParity_adjacentPair,
    not_oneParity_of_adjacent 1 ?_ ?_⟩ <;>
    · simp only [finRule_apply, adjacentPair_apply]
      decide

/-- **The hypotheses of the one-step statement at rule `218` meet** at the configuration with set
cells `0` and `1`, whose image has the adjacent set cells `-1` and `0`. -/
theorem not_oneParity_step_f218_nonvacuous :
    ∃ z : FiniteConfiguration, z ≠ 0 ∧ ¬ OneParity z ∧ ¬ OneParity (finRule f218 hq218 z) := by
  refine ⟨adjacentPair, adjacentPair_ne_zero, not_oneParity_adjacentPair,
    not_oneParity_of_adjacent (-1) ?_ ?_⟩ <;>
    · simp only [finRule_apply, adjacentPair_apply]
      decide

/-! ## The iterates -/

/-- Where the reproduced patterns are the nonzero ones of one parity and one step keeps the other
nonzero configurations away from one parity, a configuration with a reproduced iterate is itself
reproduced. -/
private theorem exists_reproduces_iterate_iff_of_step (f : LocalRule) (hq : f 0 0 0 = 0)
    (hrep : ∀ p, Reproduces (finRule f hq) p ↔ p ≠ 0 ∧ OneParity p)
    (hstep : ∀ z : FiniteConfiguration, z ≠ 0 → ¬ OneParity z → ¬ OneParity (finRule f hq z))
    (z : FiniteConfiguration) :
    (∃ t, Reproduces (finRule f hq) ((finRule f hq)^[t] z)) ↔ Reproduces (finRule f hq) z := by
  refine ⟨?_, fun h => ⟨0, h⟩⟩
  rintro ⟨t, ht⟩
  induction t generalizing z with
  | zero => exact ht
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht
    obtain ⟨hne, hp⟩ := (hrep _).1 (ih _ ht)
    have hz : z ≠ 0 := by
      rintro rfl
      refine hne (Finsupp.ext fun i => ?_)
      simp only [finRule_apply, zero_apply, hq]
    refine (hrep z).2 ⟨hz, ?_⟩
    by_contra hc
    exact hstep z hz hc hp

/-- **At rule `26` some iterate of a finite configuration is a reproduced pattern exactly when the
configuration is one already** ([RuleSpace] §5 Proposition 5.58). -/
theorem exists_reproduces_iterate_f26_iff (z : FiniteConfiguration) :
    (∃ t, Reproduces (finRule f26 hq26) ((finRule f26 hq26)^[t] z)) ↔
      Reproduces (finRule f26 hq26) z :=
  exists_reproduces_iterate_iff_of_step f26 hq26 reproduces_iff_oneParity_f26
    not_oneParity_step_f26 z

/-- **At rule `82` some iterate of a finite configuration is a reproduced pattern exactly when the
configuration is one already** ([RuleSpace] §5 Proposition 5.58). -/
theorem exists_reproduces_iterate_f82_iff (z : FiniteConfiguration) :
    (∃ t, Reproduces (finRule f82 hq82) ((finRule f82 hq82)^[t] z)) ↔
      Reproduces (finRule f82 hq82) z :=
  exists_reproduces_iterate_iff_of_step f82 hq82 reproduces_iff_oneParity_f82
    not_oneParity_step_f82 z

/-- **At rule `218` some iterate of a finite configuration is a reproduced pattern exactly when the
configuration is one already** ([RuleSpace] §5 Proposition 5.58). -/
theorem exists_reproduces_iterate_f218_iff (z : FiniteConfiguration) :
    (∃ t, Reproduces (finRule f218 hq218) ((finRule f218 hq218)^[t] z)) ↔
      Reproduces (finRule f218 hq218) z :=
  exists_reproduces_iterate_iff_of_step f218 hq218 reproduces_iff_oneParity_f218
    not_oneParity_step_f218 z

end ECA

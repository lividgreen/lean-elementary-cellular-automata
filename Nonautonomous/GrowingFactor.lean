module

public import Nonautonomous.GrowingWidth
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Proper growing factor maps ([RuleSpace] §2 for the growing part)

A factor map is a semiconjugacy from some number of steps of an update `U` to a law `F`.  Here it
is called a *proper growing factor map* when it cannot create size (the size of `π x` is bounded by
a function of the size of `x`), is not injective, and maps some state into the growing part of the
law.  A system that has one has an orbit of unbounded size itself.

## Main results

* `SizeControlled` — the size of `π x` is bounded by a function of the size of `x`.
* `IsProperGrowingFactor` — a proper growing factor map of `k` steps of `U` onto `F`.
* `IsProperGrowingFactor.mem_growingPart`: every state that `π` maps into the growing part of `F`
  lies in the growing part of `U`; `IsProperGrowingFactor.growingPart_nonempty`.
* `not_isProperGrowingFactor_of_growingPart_eq_empty`: no growing state, no such map;
  `not_isProperGrowingFactor_id`: none for the identity update.
* `not_isProperGrowingFactor_copy`: the copying reading is not one.
* `exists_growing_law_not_sizeControlled`: without the control of size the conclusion fails.
-/

@[expose] public section

namespace Nonautonomous

variable {X M : Type*}

/-- `π` **cannot create size**: the size of `π x` is bounded by a function of the size of `x`. -/
def SizeControlled (size : X → ℕ) (size' : M → ℕ) (π : X → M) : Prop :=
  ∃ c : ℕ → ℕ, ∀ x, size' (π x) ≤ c (size x)

/-- `π` is a **proper growing factor map** of `k` steps of `U` onto `F`: a semiconjugacy that cannot
create size, is not injective, and maps some state into the growing part of `F`. -/
structure IsProperGrowingFactor (U : X → X) (size : X → ℕ) (F : M → M) (size' : M → ℕ) (k : ℕ)
    (π : X → M) : Prop where
  /-- At least one step of `U` is read as one step of `F`. -/
  pos : 1 ≤ k
  /-- `π` carries `k` steps of `U` to one step of `F`. -/
  semiconj : Function.Semiconj π U^[k] F
  /-- `π` cannot create size. -/
  controlled : SizeControlled size size' π
  /-- `π` forgets something. -/
  not_injective : ¬ Function.Injective π
  /-- Some state is mapped into the growing part of the law. -/
  growing : ∃ x, π x ∈ GrowingPart F size'

variable {U : X → X} {size : X → ℕ} {F : M → M} {size' : M → ℕ} {k : ℕ} {π : X → M}

/-- **A state mapped into the growing part of the factor lies in the growing part** of the
system: the size of `F^[n] (π x) = π (U^[k * n] x)` is bounded by a function of the size of
`U^[k * n] x`, and that function is bounded on an initial segment. -/
theorem IsProperGrowingFactor.mem_growingPart (h : IsProperGrowingFactor U size F size' k π)
    {x : X} (hx : π x ∈ GrowingPart F size') : x ∈ GrowingPart U size := by
  intro N
  obtain ⟨c, hc⟩ := h.controlled
  obtain ⟨n, hn⟩ := hx ((Finset.range (N + 1)).sup c)
  refine ⟨k * n, ?_⟩
  by_contra hle
  have horb : F^[n] (π x) = π (U^[k * n] x) := by
    rw [Function.iterate_mul]
    exact ((h.semiconj.iterate_right n).eq x).symm
  have h1 : c (size (U^[k * n] x)) ≤ (Finset.range (N + 1)).sup c :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have h2 := hc (U^[k * n] x)
  rw [← horb] at h2
  omega

/-- **A system with a proper growing factor map has a state of unbounded size.** -/
theorem IsProperGrowingFactor.growingPart_nonempty
    (h : IsProperGrowingFactor U size F size' k π) : (GrowingPart U size).Nonempty :=
  let ⟨x, hx⟩ := h.growing
  ⟨x, h.mem_growingPart hx⟩

/-- A system whose growing part is empty has no proper growing factor map. -/
theorem not_isProperGrowingFactor_of_growingPart_eq_empty (h : GrowingPart U size = ∅) :
    ¬ IsProperGrowingFactor U size F size' k π := by
  intro hp
  have := hp.growingPart_nonempty
  rw [h] at this
  exact Set.not_nonempty_empty this

/-- **The system whose update is the identity has no proper growing factor map**, whatever the
size, the law, its size, the scale and the map: no orbit of the identity grows. -/
theorem not_isProperGrowingFactor_id (size : X → ℕ) (F : M → M) (size' : M → ℕ) (k : ℕ)
    (π : X → M) : ¬ IsProperGrowingFactor (id : X → X) size F size' k π :=
  not_isProperGrowingFactor_of_growingPart_eq_empty (growingPart_id_eq_empty size)

/-- The reading that copies the host is no proper growing factor map, being injective. -/
theorem not_isProperGrowingFactor_copy (U : X → X) (size : X → ℕ) (F : X → X) (size' : X → ℕ)
    (k : ℕ) : ¬ IsProperGrowingFactor U size F size' k id :=
  fun h => h.not_injective Function.injective_id

/-- **The control of size cannot be dropped.** Take the integers with the successor and every size
zero, read by `n ↦ n / 2` at two steps onto the successor with the absolute value as size. All the
other clauses of `IsProperGrowingFactor` hold, and the growing part of the system is empty. -/
theorem exists_growing_law_not_sizeControlled :
    GrowingPart (fun n : ℤ => n + 1) (fun _ => 0) = ∅ ∧
      1 ≤ 2 ∧
      Function.Semiconj (fun n : ℤ => n / 2) (fun n : ℤ => n + 1)^[2] (fun n => n + 1) ∧
      ¬ Function.Injective (fun n : ℤ => n / 2) ∧
      (∃ x : ℤ, x / 2 ∈ GrowingPart (fun n : ℤ => n + 1) Int.natAbs) ∧
      ¬ SizeControlled (fun _ : ℤ => 0) Int.natAbs (fun n : ℤ => n / 2) := by
  have hiter : ∀ (k : ℕ) (n : ℤ), (fun n : ℤ => n + 1)^[k] n = n + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply', ih]
      push_cast
      ring
  refine ⟨?_, by norm_num, fun n => ?_, fun h => ?_, ⟨0, fun N => ⟨N + 1, ?_⟩⟩, ?_⟩
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨k, hk⟩ := hx 0
    exact lt_irrefl 0 hk
  · change (n + 1 + 1) / 2 = n / 2 + 1
    omega
  · have := @h 0 1 (by decide)
    exact zero_ne_one this
  · rw [hiter]
    omega
  · rintro ⟨c, hc⟩
    have := hc (2 * (c 0 + 1 : ℕ))
    change Int.natAbs (2 * ((c 0 + 1 : ℕ) : ℤ) / 2) ≤ c 0 at this
    omega

end Nonautonomous

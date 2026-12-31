module

public import ECA.DecimationFactor
public import ECA.Dilation
public import ECA.RadiusRule
public import Nonautonomous.GrowingFactor
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.IntervalCases

/-!
# Coarse-graining by a map on blocks as a proper growing factor map ([RuleSpace] §3)

A map `β` on rows of `N` cells, applied block by block, sends a finite configuration of the line to
a finite configuration over the states `B`.  It cannot raise the support diameter.  A local rule `f`
of radius `r` *has a proper block factor* when such a map is a proper growing factor map
(`Nonautonomous.IsProperGrowingFactor`) from some number of steps of `f` onto a rule of radius one:
a coarse-graining in the sense of Israeli and Goldenfeld, which forgets something and keeps a
growing configuration.

The rules whose global map is not injective on finite configurations have one as soon as they have
a growing finite configuration.  Two configurations with one image differ on an interval, inside a
block of `N` cells with margins `2 r`; the two rows `u` and `v` they show there are mutually
erasable: replacing a block `v` by `u` leaves the image unchanged.  So identifying `v` with `u`
gives a factor map onto a rule of radius one over `q ^ N - 1` states.

## Main results

* `blockMap`, `blockMap_apply`, `supportDiam_blockMap_le`, `sizeControlled_blockMap`.
* `RadiusRule.HasProperBlockFactor` and `RadiusRule.growingPart_nonempty_of_hasProperBlockFactor`.
* `RadiusRule.exists_blockMap_card_add_one`: the factor over one state fewer than the blocks.
* `RadiusRule.hasProperBlockFactor_iff`: away from the injective rules, a rule has a proper block
  factor exactly when it has a growing finite configuration.
* `RadiusRule.hasProperBlockFactor_iff_nonvacuous`: rule `222`.
* `isProperGrowingFactor_decim_f90`, `isProperGrowingFactor_dilation_f222`: the decimation of rule
  `90` and the dilation from rule `222` onto rule `254`.
* `not_isProperGrowingFactor_f170`, `not_isProperGrowingFactor_f240`: the two shifts have none.
-/

@[expose] public section

namespace ECA

universe u

/-! ## The block map -/

section BlockMap

variable {α B : Type*} {N : ℕ}

private theorem block_ediv (hN : 1 ≤ N) (m : ℤ) (j : Fin N) : ((N : ℤ) * m + j) / N = m := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have h1 : ((j : ℕ) : ℤ) / N = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.isLt)
  rw [add_comm, Int.add_mul_ediv_left _ _ hN0, h1, zero_add]

/-- **The map `β` on rows of `N` cells applied block by block**: block `m` holds the cells
`N m, …, N m + N - 1`. -/
noncomputable def blockMap [Zero α] [Zero B] {N : ℕ} (hN : 1 ≤ N) (β : (Fin N → α) → B)
    (hβ : β (fun _ => 0) = 0) (s : ℤ →₀ α) : ℤ →₀ B :=
  Finsupp.onFinset (s.support.image fun i => i / (N : ℤ))
    (fun m => β (fun j => s ((N : ℤ) * m + j)))
    (fun m hm => by
      by_contra hcon
      apply hm
      have h0 : (fun j : Fin N => s ((N : ℤ) * m + j)) = fun _ => 0 := by
        funext j
        by_contra hj
        exact hcon (Finset.mem_image.mpr
          ⟨_, Finsupp.mem_support_iff.mpr hj, block_ediv hN m j⟩)
      rw [h0]
      exact hβ)

/-- The value of the block map at a block. -/
theorem blockMap_apply [Zero α] [Zero B] (hN : 1 ≤ N) (β : (Fin N → α) → B)
    (hβ : β (fun _ => 0) = 0) (s : ℤ →₀ α) (m : ℤ) :
    blockMap hN β hβ s m = β (fun j => s ((N : ℤ) * m + j)) :=
  Finsupp.onFinset_apply

private theorem sub_add_one_le_supportDiam [Zero α] {s : ℤ →₀ α} {i j : ℤ} (hi : s i ≠ 0)
    (hj : s j ≠ 0) : i - j + 1 ≤ (supportDiam s : ℤ) := by
  have hi' : i ∈ s.support := Finsupp.mem_support_iff.mpr hi
  have hj' : j ∈ s.support := Finsupp.mem_support_iff.mpr hj
  have hne : s.support.Nonempty := ⟨i, hi'⟩
  have h1 := s.support.le_max' i hi'
  have h2 := s.support.min'_le j hj'
  rw [supportDiam, dite_eq_left hne]
  omega

private theorem supportDiam_le_of [Zero α] {s : ℤ →₀ α} {D : ℕ}
    (h : ∀ i j, s i ≠ 0 → s j ≠ 0 → i - j + 1 ≤ (D : ℤ)) : supportDiam s ≤ D := by
  unfold supportDiam
  split_ifs with hne
  · have h1 := h _ _ (Finsupp.mem_support_iff.mp (s.support.max'_mem hne))
      (Finsupp.mem_support_iff.mp (s.support.min'_mem hne))
    have h2 := s.support.min'_le _ (s.support.max'_mem hne)
    omega
  · exact Nat.zero_le _

private theorem exists_of_blockMap_ne_zero [Zero α] [Zero B] {hN : 1 ≤ N}
    {β : (Fin N → α) → B} {hβ : β (fun _ => 0) = 0} {s : ℤ →₀ α} {m : ℤ}
    (h : blockMap hN β hβ s m ≠ 0) : ∃ j : Fin N, s ((N : ℤ) * m + j) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [blockMap_apply, show (fun j : Fin N => s ((N : ℤ) * m + j)) = fun _ => 0 from funext hcon]
  exact hβ

/-- The block map does not raise the support diameter. -/
theorem supportDiam_blockMap_le [Zero α] [Zero B] (hN : 1 ≤ N) (β : (Fin N → α) → B)
    (hβ : β (fun _ => 0) = 0) (s : ℤ →₀ α) :
    supportDiam (blockMap hN β hβ s) ≤ supportDiam s := by
  refine supportDiam_le_of fun a b ha hb => ?_
  obtain ⟨j, hj⟩ := exists_of_blockMap_ne_zero ha
  obtain ⟨k, hk⟩ := exists_of_blockMap_ne_zero hb
  have h1 := sub_add_one_le_supportDiam hj hk
  have h2 := sub_add_one_le_supportDiam hj hj
  have hjN := j.isLt
  have hkN := k.isLt
  rcases lt_trichotomy a b with hab | hab | hab
  · omega
  · omega
  · have h3 : (N : ℤ) * (a - b) - (N - 1) ≥ a - b := by
      have : 0 ≤ ((N : ℤ) - 1) * (a - b - 1) := mul_nonneg (by omega) (by omega)
      linear_combination this
    have h4 : (N : ℤ) * (a - b) - (N - 1) ≤ (N * a + j) - (N * b + k) := by
      have : (N : ℤ) * (a - b) = N * a - N * b := by ring
      omega
    omega

/-- **The block map cannot create size.** -/
theorem sizeControlled_blockMap [Zero α] [Zero B] (hN : 1 ≤ N) (β : (Fin N → α) → B)
    (hβ : β (fun _ => 0) = 0) :
    Nonautonomous.SizeControlled supportDiam supportDiam (blockMap hN β hβ) :=
  ⟨id, supportDiam_blockMap_le hN β hβ⟩

/-- A block map that sends only the zero row to zero cannot destroy size beyond the factor `N`. -/
private theorem supportDiam_le_mul_blockMap [Zero α] [Zero B] (hN : 1 ≤ N) (β : (Fin N → α) → B)
    (hβ : β (fun _ => 0) = 0) (hker : ∀ w, β w = 0 → w = fun _ => 0) (s : ℤ →₀ α) :
    supportDiam s ≤ N * supportDiam (blockMap hN β hβ s) := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hblock : ∀ i, s i ≠ 0 → blockMap hN β hβ s (i / N) ≠ 0 := by
    intro i hi h0
    rw [blockMap_apply] at h0
    have h1 := Int.emod_nonneg i hN0
    have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < N by omega)
    have h3 := congrFun (hker _ h0) ⟨(i % N).toNat, by omega⟩
    have h4 : (N : ℤ) * (i / N) + ((i % N).toNat : ℤ) = i := by
      rw [Int.toNat_of_nonneg h1, Int.mul_ediv_add_emod]
    exact hi (by simpa only [h4] using h3)
  refine supportDiam_le_of fun i j hi hj => ?_
  have h := sub_add_one_le_supportDiam (hblock i hi) (hblock j hj)
  have h1 := Int.mul_ediv_add_emod i N
  have h2 := Int.mul_ediv_add_emod j N
  have h3 := Int.emod_lt_of_pos i (show (0 : ℤ) < N by omega)
  have h4 := Int.emod_nonneg j hN0
  have h5 := mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ N by omega)
  have h6 : (N : ℤ) * (i / N - j / N + 1) = N * (i / N) - N * (j / N) + N := by ring
  push_cast
  omega

/-- The configuration showing the row `w` at the cells `0, …, N - 1` and zero elsewhere. -/
private noncomputable def ofRow [Zero α] (w : Fin N → α) : ℤ →₀ α :=
  Finsupp.onFinset (Finset.Ico 0 (N : ℤ))
    (fun z => if h : 0 ≤ z ∧ z < N then w ⟨z.toNat, by omega⟩ else 0)
    (fun z hz => by
      split_ifs at hz with h
      · exact Finset.mem_Ico.mpr h
      · exact absurd rfl hz)

private theorem ofRow_block [Zero α] (hN : 1 ≤ N) (w : Fin N → α) (m : ℤ) :
    (fun j : Fin N => ofRow w ((N : ℤ) * m + j)) = if m = 0 then w else fun _ => 0 := by
  funext j
  have hj := j.isLt
  split_ifs with hm
  · subst hm
    have h : 0 ≤ (N : ℤ) * 0 + j ∧ (N : ℤ) * 0 + j < N := by omega
    rw [ofRow, Finsupp.onFinset_apply, dite_eq_left h]
    exact congrArg w (Fin.ext (by simp))
  · have h : ¬ (0 ≤ (N : ℤ) * m + j ∧ (N : ℤ) * m + j < N) := by
      rintro ⟨h1, h2⟩
      have h3 := Int.ediv_eq_zero_of_lt h1 h2
      rw [block_ediv hN m j] at h3
      exact hm h3
    rw [ofRow, Finsupp.onFinset_apply, dite_eq_right h]

private theorem not_injective_blockMap [Zero α] [Zero B] (hN : 1 ≤ N) (β : (Fin N → α) → B)
    (hβ : β (fun _ => 0) = 0) {u v : Fin N → α} (huv : u ≠ v) (h : β u = β v) :
    ¬ Function.Injective (blockMap hN β hβ) := by
  intro hinj
  have heq : blockMap hN β hβ (ofRow u) = blockMap hN β hβ (ofRow v) := by
    ext m
    rw [blockMap_apply, blockMap_apply, ofRow_block hN, ofRow_block hN]
    split_ifs
    · exact h
    · rfl
  have := congrArg (fun s : ℤ →₀ α => fun j : Fin N => s ((N : ℤ) * 0 + j)) (hinj heq)
  simp only [ofRow_block hN, ite_true] at this
  exact huv this

end BlockMap

/-! ## Proper block factors -/

variable {r : ℕ}

/-- A coarse rule of radius one read by a block map as a proper growing factor. -/
def RadiusRule.HasProperBlockFactor {α : Type u} [Zero α] (f : RadiusRule r α)
    (hf : f.Quiescent) : Prop :=
  ∃ (N : ℕ) (hN : 1 ≤ N) (B : Type u) (_ : Zero B) (_ : Finite B) (β : (Fin N → α) → B)
    (hβ : β (fun _ => 0) = 0) (G : RadiusRule 1 B) (hG : G.Quiescent) (k : ℕ),
    Function.Surjective β ∧
      Nonautonomous.IsProperGrowingFactor (f.finMap hf) supportDiam (G.finMap hG) supportDiam k
        (blockMap hN β hβ)

/-- A rule with a proper block factor has a finite configuration of unbounded support
diameter. -/
theorem RadiusRule.growingPart_nonempty_of_hasProperBlockFactor {α : Type u} [Zero α]
    {f : RadiusRule r α} {hf : f.Quiescent} (h : f.HasProperBlockFactor hf) :
    (Nonautonomous.GrowingPart (f.finMap hf) supportDiam).Nonempty := by
  obtain ⟨N, hN, B, _, _, β, hβ, G, hG, k, _, hp⟩ := h
  exact hp.growingPart_nonempty

/-! ## The factor away from the injective rules -/

/-- Two finite configurations with one image give two different nonzero rows of `N` cells,
`N ≥ r`, differing only at distance at least `2 r` from both ends, such that the two
configurations they were cut from still have one image. -/
private theorem exists_erasable {α : Type*} [Zero α] {f : RadiusRule r α} {hf : f.Quiescent}
    (hni : ¬ Function.Injective (f.finMap hf)) :
    ∃ (N : ℕ) (x y : ℤ → α), 1 ≤ N ∧ r ≤ N ∧
      (∀ j : ℤ, x j ≠ y j → 2 * (r : ℤ) ≤ j ∧ j + 2 * r < N) ∧
      (∀ o : ℤ, f (fun k => x (o - r + k)) = f (fun k => y (o - r + k))) ∧
      (fun j : Fin N => x j) ≠ (fun j : Fin N => y j) ∧
      (fun j : Fin N => x j) ≠ (fun _ => 0) ∧ (fun j : Fin N => y j) ≠ (fun _ => 0) := by
  classical
  obtain ⟨s, t, hst, hne⟩ := Function.not_injective_iff.mp hni
  obtain ⟨i0, hi0⟩ : ∃ i, s i ≠ t i := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  obtain ⟨c, hc⟩ : ∃ c : α, c ≠ 0 := by
    by_contra h
    push Not at h
    exact hi0 ((h _).trans (h _).symm)
  -- the two configurations are supported in an interval
  obtain ⟨L, hL⟩ := (s.support ∪ t.support).bddBelow
  obtain ⟨R, hR⟩ := (s.support ∪ t.support).bddAbove
  have hsupp : ∀ i, s i ≠ 0 ∨ t i ≠ 0 → L ≤ i ∧ i ≤ R := by
    intro i hi
    have : i ∈ s.support ∪ t.support := by
      simpa only [Finset.mem_union, Finsupp.mem_support_iff] using hi
    exact ⟨hL this, hR this⟩
  have hzero : ∀ i, i < L → s i = 0 ∧ t i = 0 := by
    intro i hi
    constructor
    · by_contra h
      exact absurd (hsupp i (Or.inl h)).1 (by omega)
    · by_contra h
      exact absurd (hsupp i (Or.inr h)).1 (by omega)
  have hdiff : ∀ i, s i ≠ t i → L ≤ i ∧ i ≤ R := by
    intro i hi
    refine hsupp i ?_
    by_contra h
    push Not at h
    exact hi (h.1.trans h.2.symm)
  -- one nonzero cell, far to the left, added to both
  set p : ℤ := L - 2 * r - 1 with hp
  set x : ℤ → α := fun j => Function.update (⇑s) p c (p + j) with hx
  set y : ℤ → α := fun j => Function.update (⇑t) p c (p + j) with hy
  have hxy : ∀ j : ℤ, x j ≠ y j → s (p + j) ≠ t (p + j) ∧ p + j ≠ p := by
    intro j hj
    by_cases h : p + j = p
    · exact absurd (by simp [hx, hy, h]) hj
    · refine ⟨?_, h⟩
      simpa only [hx, hy, Function.update_of_ne h] using hj
  have himg : ∀ i : ℤ, f (fun k => Function.update (⇑s) p c (i - r + k))
      = f (fun k => Function.update (⇑t) p c (i - r + k)) := by
    intro i
    have hst' := DFunLike.congr_fun hst i
    rw [RadiusRule.finMap_apply, RadiusRule.finMap_apply] at hst'
    by_cases hw : ∃ k : Fin (2 * r + 1), i - r + k = p
    · obtain ⟨k0, hk0⟩ := hw
      have hk0' := k0.isLt
      congr 1
      funext k
      have hk := k.isLt
      by_cases h : i - r + (k : ℤ) = p
      · rw [h, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        have h0 := hzero (i - r + k) (by omega)
        rw [h0.1, h0.2]
    · push Not at hw
      have e1 : (fun k : Fin (2 * r + 1) => Function.update (⇑s) p c (i - r + k))
          = fun k : Fin (2 * r + 1) => s (i - r + k) :=
        funext fun k => Function.update_of_ne (hw k) _ _
      have e2 : (fun k : Fin (2 * r + 1) => Function.update (⇑t) p c (i - r + k))
          = fun k : Fin (2 * r + 1) => t (i - r + k) :=
        funext fun k => Function.update_of_ne (hw k) _ _
      rw [e1, e2]
      exact hst'
  have hi0' := hdiff i0 hi0
  set N : ℕ := (R - L).toNat + 4 * r + 2 with hN
  have hNz : (N : ℤ) = R - L + 4 * r + 2 := by omega
  have h0 : x ((0 : ℕ) : ℤ) = c ∧ y ((0 : ℕ) : ℤ) = c := by simp [hx, hy]
  refine ⟨N, x, y, by omega, by omega, fun j hj => ?_, fun o => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hd, hjp⟩ := hxy j hj
    have := hdiff _ hd
    omega
  · have h := himg (p + o)
    have e : ∀ k : Fin (2 * r + 1), p + o - r + (k : ℤ) = p + (o - r + k) := fun k => by ring
    simpa only [e] using h
  · intro h
    have hj : (i0 - p).toNat < N := by omega
    have := congrFun h ⟨(i0 - p).toNat, hj⟩
    have e : p + (((i0 - p).toNat : ℕ) : ℤ) = i0 := by omega
    have hne' : i0 ≠ p := by omega
    simp only [hx, hy, e, Function.update_of_ne hne'] at this
    exact hi0 this
  · intro h
    have := congrFun h ⟨0, by omega⟩
    exact hc (h0.1.symm.trans this)
  · intro h
    have := congrFun h ⟨0, by omega⟩
    exact hc (h0.2.symm.trans this)

/-- **The factor away from the injective rules**: a quiescent rule over finitely many states that
is not injective on finite configurations and has a growing one has a proper block factor at one
step, onto one state fewer than there are rows in a block. -/
theorem RadiusRule.exists_blockMap_card_add_one {α : Type u} [Zero α] [Finite α]
    {f : RadiusRule r α} {hf : f.Quiescent} (hni : ¬ Function.Injective (f.finMap hf))
    (hg : (Nonautonomous.GrowingPart (f.finMap hf) supportDiam).Nonempty) :
    ∃ (N : ℕ) (hN : 1 ≤ N) (B : Type u) (_ : Zero B) (_ : Finite B) (β : (Fin N → α) → B)
      (hβ : β (fun _ => 0) = 0) (G : RadiusRule 1 B) (hG : G.Quiescent),
      Function.Surjective β ∧
        Nonautonomous.IsProperGrowingFactor (f.finMap hf) supportDiam (G.finMap hG) supportDiam 1
          (blockMap hN β hβ) ∧
        Nat.card B + 1 = Nat.card α ^ N := by
  classical
  obtain ⟨N, x, y, hN, hrN, hdiff, himg, huv, hu0, hv0⟩ := exists_erasable hni
  set u : Fin N → α := fun j => x j with hu
  set v : Fin N → α := fun j => y j with hv
  -- the rows other than `v`, and the map sending `v` to `u`
  let β : (Fin N → α) → {w : Fin N → α // w ≠ v} :=
    fun w => if h : w = v then ⟨u, huv⟩ else ⟨w, h⟩
  let _ : Zero {w : Fin N → α // w ≠ v} := ⟨⟨fun _ => 0, fun h => hv0 h.symm⟩⟩
  have hβ : β (fun _ => 0) = 0 := by
    have h : (fun _ => 0 : Fin N → α) ≠ v := fun h => hv0 h.symm
    exact dite_eq_right h
  have hβval : ∀ w, (β w).val = if w = v then u else w := by
    intro w
    by_cases h : w = v
    · simp [β, h]
    · simp [β, h]
  have hsurj : Function.Surjective β := fun w => ⟨w.val, dite_eq_right w.property⟩
  have hker : ∀ w, β w = 0 → w = fun _ => 0 := by
    intro w hw
    have h := congrArg Subtype.val hw
    rw [hβval] at h
    split_ifs at h
    · exact absurd h hu0
    · exact h
  have hNz : (0 : ℤ) < N := by omega
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hmod : ∀ z : ℤ, (z % N).toNat < N := by
    intro z
    have := Int.emod_nonneg z hN0
    have := Int.emod_lt_of_pos z hNz
    omega
  -- every block `v` of a configuration rewritten as `u`
  set canon : (ℤ → α) → ℤ → α := fun g z =>
    (β (fun j => g ((N : ℤ) * (z / N) + j))).val ⟨(z % N).toNat, hmod z⟩ with hcanon
  have hcanon_block : ∀ (g : ℤ → α) (m : ℤ) (j : Fin N),
      canon g ((N : ℤ) * m + j) = (β (fun j => g ((N : ℤ) * m + j))).val j := by
    intro g m j
    have h1 := block_ediv hN m j
    have h2 : (((N : ℤ) * m + j) % N).toNat = (j : ℕ) := by
      have h3 := Int.mul_ediv_add_emod ((N : ℤ) * m + j) N
      rw [h1] at h3
      omega
    simp only [hcanon, h1, h2]
  have herase : ∀ (g : ℤ → α) (i : ℤ),
      f (fun k => canon g (i - r + k)) = f (fun k => g (i - r + k)) := by
    intro g i
    by_cases hall : ∀ k : Fin (2 * r + 1), canon g (i - r + k) = g (i - r + k)
    · exact congrArg f (funext hall)
    push Not at hall
    obtain ⟨k0, hk0⟩ := hall
    set q : ℤ := i - r + k0 with hq
    set m : ℤ := q / N with hm
    have hq0 := Int.emod_nonneg q hN0
    set o : Fin N := ⟨(q % N).toNat, hmod q⟩ with ho
    have hqo : (N : ℤ) * m + (o : ℕ) = q := by
      have : ((o : ℕ) : ℤ) = q % N := Int.toNat_of_nonneg hq0
      rw [this, hm, Int.mul_ediv_add_emod]
    have hblock : (fun j : Fin N => g ((N : ℤ) * m + j)) = v := by
      by_contra h
      apply hk0
      rw [← hqo, hcanon_block, hβval, ite_eq_right h]
    have hsame : x (o : ℕ) ≠ y (o : ℕ) := by
      intro h
      apply hk0
      rw [← hqo, hcanon_block, hβval, ite_eq_left hblock]
      exact h.trans (congrFun hblock o).symm
    have hmargin := hdiff _ hsame
    have hk0' := k0.isLt
    -- the window lies inside the block
    have hin : ∀ k : Fin (2 * r + 1), ∃ j : Fin N,
        i - r + k = (N : ℤ) * m + j ∧ ((j : ℕ) : ℤ) = i - N * m - r + k := by
      intro k
      have hk := k.isLt
      have h0 : 0 ≤ i - N * m - r + k := by omega
      have h1 : i - N * m - r + k < N := by omega
      refine ⟨⟨(i - N * m - r + k).toNat, by omega⟩, ?_, ?_⟩
      · simp only [Int.toNat_of_nonneg h0]
        ring
      · exact Int.toNat_of_nonneg h0
    have e1 : (fun k : Fin (2 * r + 1) => canon g (i - r + k))
        = fun k : Fin (2 * r + 1) => x (i - N * m - r + k) := by
      funext k
      obtain ⟨j, hj, hj'⟩ := hin k
      rw [hj, hcanon_block, hβval, ite_eq_left hblock, ← hj']
    have e2 : (fun k : Fin (2 * r + 1) => g (i - r + k))
        = fun k : Fin (2 * r + 1) => y (i - N * m - r + k) := by
      funext k
      obtain ⟨j, hj, hj'⟩ := hin k
      rw [hj, ← hj']
      exact congrFun hblock j
    rw [e1, e2]
    exact himg _
  -- the coarse rule: the image at the middle block of three rows
  set row : (Fin (2 * 1 + 1) → {w : Fin N → α // w ≠ v}) → ℤ → α := fun w z =>
    if h : (z / N).toNat < 3 ∧ 0 ≤ z / N then
      (w ⟨(z / N).toNat, h.1⟩).val ⟨(z % N).toNat, hmod z⟩ else 0 with hrow
  set G : RadiusRule 1 {w : Fin N → α // w ≠ v} := fun w =>
    β (fun j => f (fun k => row w ((N : ℤ) + j - r + k))) with hGdef
  have hG : G.Quiescent := by
    change β _ = 0
    have h0 : ∀ z, row (fun _ => 0) z = 0 := by
      intro z
      simp only [hrow]
      split_ifs <;> rfl
    have hf0 : f (fun _ => 0) = 0 := hf
    simp only [h0, hf0]
    exact hβ
  have hstep : ∀ s : ℤ →₀ α,
      blockMap hN β hβ (f.finMap hf s) = G.finMap hG (blockMap hN β hβ s) := by
    intro s
    ext1 m
    rw [blockMap_apply, RadiusRule.finMap_apply, hGdef]
    refine congrArg β (funext fun j => ?_)
    rw [RadiusRule.finMap_apply, ← herase (⇑s)]
    refine congrArg f (funext fun k => ?_)
    have hj := j.isLt
    have hk := k.isLt
    set z : ℤ := (N : ℤ) + j - r + k with hz
    have hz0 : 0 ≤ z := by omega
    have hz3 : z < 3 * N := by omega
    have hd0 : 0 ≤ z / N := Int.ediv_nonneg hz0 (by omega)
    have hd3 : z / N < 3 := Int.ediv_lt_of_lt_mul hNz hz3
    have h : (z / N).toNat < 3 ∧ 0 ≤ z / N := ⟨by omega, hd0⟩
    have hpos : (N : ℤ) * m + j - r + k = N * (m - 1) + z := by rw [hz]; ring
    have hcell : (N : ℤ) * (m - 1) + z
        = N * (m - 1 + z / N) + ((⟨(z % N).toNat, hmod z⟩ : Fin N) : ℕ) := by
      have h1 : (((z % N).toNat : ℕ) : ℤ) = z % N :=
        Int.toNat_of_nonneg (Int.emod_nonneg z hN0)
      have h2 := Int.mul_ediv_add_emod z N
      change (N : ℤ) * (m - 1) + z = N * (m - 1 + z / N) + ((z % N).toNat : ℕ)
      rw [h1]
      linear_combination (-1 : ℤ) * h2
    rw [hpos, hcell, hcanon_block]
    simp only [hrow]
    rw [dite_eq_left h, blockMap_apply]
    have hcast : ((⟨(z / N).toNat, h.1⟩ : Fin (2 * 1 + 1)) : ℕ) = (z / N).toNat := rfl
    have hm' : m - ((1 : ℕ) : ℤ) + ((⟨(z / N).toNat, h.1⟩ : Fin (2 * 1 + 1)) : ℕ)
        = m - 1 + z / N := by
      rw [hcast, Int.toNat_of_nonneg hd0]
      norm_num
    rw [hm']
  refine ⟨N, hN, _, inferInstance, inferInstance, β, hβ, G, hG, hsurj,
    ⟨le_rfl, fun s => hstep s, sizeControlled_blockMap hN β hβ, ?_, ?_⟩, ?_⟩
  · refine not_injective_blockMap hN β hβ huv (Subtype.ext ?_)
    rw [hβval, hβval, ite_eq_right huv, ite_eq_left rfl]
  · obtain ⟨s, hs⟩ := hg
    refine ⟨s, fun M => ?_⟩
    obtain ⟨n, hn⟩ := hs (N * M)
    refine ⟨n, ?_⟩
    have horb : (G.finMap hG)^[n] (blockMap hN β hβ s)
        = blockMap hN β hβ ((f.finMap hf)^[n] s) := by
      have h : Function.Semiconj (blockMap hN β hβ) (f.finMap hf) (G.finMap hG) := hstep
      exact ((h.iterate_right n).eq s).symm
    rw [horb]
    exact Nat.lt_of_mul_lt_mul_left
      (hn.trans_le (supportDiam_le_mul_blockMap hN β hβ hker _))
  · rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe v), Nat.card_fun,
      Nat.card_fin]

/-- **Away from the injective rules a rule has a proper block factor exactly when it grows**: for
a quiescent rule over finitely many states that is not injective on finite configurations. -/
theorem RadiusRule.hasProperBlockFactor_iff {α : Type u} [Zero α] [Finite α]
    {f : RadiusRule r α} {hf : f.Quiescent} (hni : ¬ Function.Injective (f.finMap hf)) :
    f.HasProperBlockFactor hf ↔
      (Nonautonomous.GrowingPart (f.finMap hf) supportDiam).Nonempty := by
  refine ⟨RadiusRule.growingPart_nonempty_of_hasProperBlockFactor, fun hg => ?_⟩
  obtain ⟨N, hN, B, i1, i2, β, hβ, G, hG, hsurj, hp, _⟩ :=
    RadiusRule.exists_blockMap_card_add_one hni hg
  exact ⟨N, hN, B, i1, i2, β, hβ, G, hG, 1, hsurj, hp⟩

/-! ## Named rules -/

private theorem not_injective_finRule_f222 :
    ¬ Function.Injective (LocalRule.finRule f222 hq222) := by
  intro h
  have key : LocalRule.finRule f222 hq222 (Finsupp.single 0 1 + Finsupp.single 3 1)
      = LocalRule.finRule f222 hq222 (Finsupp.single 0 1 + Finsupp.single 1 1
        + Finsupp.single 2 1 + Finsupp.single 3 1) := by
    ext i
    rw [LocalRule.finRule_apply, LocalRule.finRule_apply]
    simp only [add_apply, Finsupp.single_apply]
    by_cases hi : -1 ≤ i ∧ i ≤ 4
    · obtain ⟨h1, h2⟩ := hi
      interval_cases i <;> decide
    · simp only [show ¬ i - 1 = 0 by omega, show ¬ i - 1 = 1 by omega,
        show ¬ i - 1 = 2 by omega, show ¬ i - 1 = 3 by omega, show ¬ i = 0 by omega,
        show ¬ i = 1 by omega, show ¬ i = 2 by omega, show ¬ i = 3 by omega,
        show ¬ i + 1 = 0 by omega, show ¬ i + 1 = 1 by omega, show ¬ i + 1 = 2 by omega,
        show ¬ i + 1 = 3 by omega, ite_false,
        add_zero]
  have := congrArg (fun s : FiniteConfiguration => s 1) (h key)
  revert this
  simp only [add_apply, Finsupp.single_apply]
  decide

/-- **The hypotheses of the equivalence hold together at rule `222`**: its global map is not
injective, it has a proper block factor and it has a growing finite configuration. -/
theorem RadiusRule.hasProperBlockFactor_iff_nonvacuous :
    ∃ hf : (RadiusRule.ofLocalRule f222).Quiescent,
      ¬ Function.Injective ((RadiusRule.ofLocalRule f222).finMap hf) ∧
      (RadiusRule.ofLocalRule f222).HasProperBlockFactor hf ∧
      (Nonautonomous.GrowingPart ((RadiusRule.ofLocalRule f222).finMap hf)
        supportDiam).Nonempty := by
  have hf : (RadiusRule.ofLocalRule f222).Quiescent := hq222
  have hmap : (RadiusRule.ofLocalRule f222).finMap hf = LocalRule.finRule f222 hq222 :=
    funext (RadiusRule.finMap_ofLocalRule f222 hq222 hf)
  have hni : ¬ Function.Injective ((RadiusRule.ofLocalRule f222).finMap hf) := by
    rw [hmap]
    exact not_injective_finRule_f222
  have hg : (Nonautonomous.GrowingPart ((RadiusRule.ofLocalRule f222).finMap hf)
      supportDiam).Nonempty := by
    rw [hmap]
    refine ⟨Finsupp.single 0 1, ?_⟩
    change Finsupp.single 0 1 ∈ Nonautonomous.GrowingPart (LocalRule.finRule f222 hq222)
      FiniteConfiguration.diam
    rw [growingPart_f222_eq_ne_zero]
    exact Finsupp.single_ne_zero.mpr one_ne_zero
  exact ⟨hf, hni, (RadiusRule.hasProperBlockFactor_iff hni).mpr hg, hg⟩

/-- **The decimation of rule `90` is a proper growing factor map** of `2 ^ M` steps of the rule
onto the rule itself. -/
theorem isProperGrowingFactor_decim_f90 {M : ℕ} (hM : 1 ≤ M) (r : ℤ) :
    Nonautonomous.IsProperGrowingFactor (LocalRule.finRule f90 hq90) FiniteConfiguration.diam
      (LocalRule.finRule f90 hq90) FiniteConfiguration.diam (2 ^ M) (decim M r) := by
  refine ⟨Nat.one_le_two_pow, decim_iterate_f90 M r, ⟨id, fun s => ?_⟩,
    not_injective_decim hM r, ?_⟩
  · change supportDiam (decim M r s) ≤ supportDiam s
    have hP : (1 : ℤ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
    refine supportDiam_le_of fun i j hi hj => ?_
    rw [decim_apply] at hi hj
    have h1 := sub_add_one_le_supportDiam hi hj
    have h2 := sub_add_one_le_supportDiam hi hi
    rcases le_total j i with h | h
    · have : 0 ≤ ((2 : ℤ) ^ M - 1) * (i - j) := mul_nonneg (by omega) (by omega)
      have h3 : i - j ≤ (r + 2 ^ M * i) - (r + 2 ^ M * j) := by linear_combination this
      omega
    · omega
  · obtain ⟨hf, hmove, hne, _⟩ := RadiusRule.endsMoveOut_nonvacuous
    have hmap : (RadiusRule.ofLocalRule f90).finMap hf = LocalRule.finRule f90 hq90 :=
      funext (RadiusRule.finMap_ofLocalRule f90 hq90 hf)
    obtain ⟨x, hx⟩ := decim_surjective M r (Finsupp.single 0 1)
    refine ⟨x, ?_⟩
    rw [hx]
    have := RadiusRule.mem_growingPart_of_endsMoveOut hmove hne
    rwa [hmap] at this

/-- **The dilation is a proper growing factor map from rule `222` onto rule `254`**: the map one
step of rule `254`, carrying one step of rule `222` to one step of rule `254`. -/
theorem isProperGrowingFactor_dilation_f222 :
    Nonautonomous.IsProperGrowingFactor (LocalRule.finRule f222 hq222) FiniteConfiguration.diam
      (LocalRule.finRule f254 hq254) FiniteConfiguration.diam 1
      (LocalRule.finRule f254 hq254) := by
  refine ⟨le_rfl, finRule_f254_finRule_f222, ⟨fun n => n + 2, fun s => ?_⟩,
    not_injective_finRule_f254, ?_⟩
  · change supportDiam (LocalRule.finRule f254 hq254 s) ≤ supportDiam s + 2
    have hnear : ∀ i, LocalRule.finRule f254 hq254 s i ≠ 0 →
        ∃ a, s a ≠ 0 ∧ i - 1 ≤ a ∧ a ≤ i + 1 := by
      intro i hi
      by_contra h
      push Not at h
      have h0 : ∀ a, i - 1 ≤ a → a ≤ i + 1 → s a = 0 := by
        intro a ha ha'
        by_contra hc
        exact absurd (h a hc ha) (by omega)
      apply hi
      rw [LocalRule.finRule_apply, h0 (i - 1) (by omega) (by omega),
        h0 i (by omega) (by omega), h0 (i + 1) (by omega) (by omega)]
      exact hq254
    refine supportDiam_le_of fun i j hi hj => ?_
    obtain ⟨a, ha, _, _⟩ := hnear i hi
    obtain ⟨b, hb, _, _⟩ := hnear j hj
    have h1 := sub_add_one_le_supportDiam ha hb
    push_cast
    omega
  · have hf : (RadiusRule.ofLocalRule f254).Quiescent := hq254
    have hmap : (RadiusRule.ofLocalRule f254).finMap hf = LocalRule.finRule f254 hq254 :=
      funext (RadiusRule.finMap_ofLocalRule f254 hq254 hf)
    have hstall : ∀ a : ZMod 2, a ≠ 0 → f254 0 0 a ≠ 0 ∧ f254 a 0 0 ≠ 0 := by decide
    have hmove : (RadiusRule.ofLocalRule f254).EndsMoveOut hf := by
      refine (RadiusRule.endsMoveOut_iff hf).mpr ⟨?_, ?_⟩
      · rintro ⟨u, hu0, hu⟩
        exact (hstall _ hu0).1 (hu 0 Nat.one_pos)
      · rintro ⟨u, hu0, hu⟩
        exact (hstall _ hu0).2 (hu 0 Nat.one_pos)
    -- a state whose dilation is nonzero
    set x : FiniteConfiguration := Finsupp.single 0 1
    have hx : LocalRule.finRule f254 hq254 x ≠ 0 := by
      intro h
      have h1 := DFunLike.congr_fun h 0
      rw [LocalRule.finRule_apply] at h1
      simp only [x, Finsupp.single_apply, FunLike.coe_zero, Pi.zero_apply] at h1
      revert h1
      decide
    refine ⟨x, ?_⟩
    have := RadiusRule.mem_growingPart_of_endsMoveOut hmove hx
    rwa [hmap] at this

/-! ## The two shifts have none -/

/-- **The shift `170` has no proper growing factor map**: it translates a state to the left, so no
support diameter grows. -/
theorem not_isProperGrowingFactor_f170 {M : Type*} (F : M → M) (size' : M → ℕ) (k : ℕ)
    (π : FiniteConfiguration → M) :
    ¬ Nonautonomous.IsProperGrowingFactor (LocalRule.finRule f170 hq170)
      FiniteConfiguration.diam F size' k π :=
  Nonautonomous.not_isProperGrowingFactor_of_growingPart_eq_empty
    (growingPart_eq_empty_of_diam_le (FiniteConfiguration.diam_finRule_le_of_leftTap_rightDies
      (by decide) (by decide) (by decide) (by decide)))

/-- **The shift `240` has no proper growing factor map**, the mirror of
`not_isProperGrowingFactor_f170`. -/
theorem not_isProperGrowingFactor_f240 {M : Type*} (F : M → M) (size' : M → ℕ) (k : ℕ)
    (π : FiniteConfiguration → M) :
    ¬ Nonautonomous.IsProperGrowingFactor (LocalRule.finRule f240 hq240)
      FiniteConfiguration.diam F size' k π :=
  Nonautonomous.not_isProperGrowingFactor_of_growingPart_eq_empty
    (growingPart_eq_empty_of_diam_le (FiniteConfiguration.diam_finRule_le_of_rightTap_leftDies
      (by decide) (by decide) (by decide) (by decide)))

end ECA

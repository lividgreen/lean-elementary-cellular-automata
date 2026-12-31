module

public import Batteries.Tactic.OpenPrivate
public import ECA.NeverCreated
import all ECA.NeverCreated
public import ECA.ConservedCodeTransfer
import all ECA.ConservedCodeTransfer
public import ECA.Rule146AsRule18
public import ECA.Rule126Difference
public import ECA.OddRunMonotone
public import ECA.KinkMonotone
public import ECA.ReproducedPatterns
public import ECA.Rule18Clearing
import all ECA.Rule18Clearing

/-!
# Which starts come to reproduce a pattern, at rules `18`, `146` and `126`
([RuleSpace] §5 Proposition 5.56)

At rules `18` and `146` a finite configuration has an iterate that is a reproduced pattern exactly
when its support diameter is odd, at rule `126` exactly when it is nonzero of even diameter. The
numbers of configurations on `n` cells with these properties have closed forms. At rule `154`,
which reproduces the same patterns as rules `18` and `146` and is injective on finite
configurations, no start of three adjacent set cells ever comes to reproduce a pattern.

## Main results

* `exists_reproduces_iterate_f18_iff`, `exists_reproduces_iterate_f146_iff` — some iterate is
  reproduced exactly when the diameter is odd.
* `exists_reproduces_iterate_f126_iff` — at rule `126`, exactly when the configuration is nonzero
  of even diameter.
* `ncard_support_subset_Ico`, `ncard_odd_diam`, `ncard_oneParity` — among the `2 ^ n`
  configurations on `n` cells, the number with odd diameter and the number of nonzero ones of one
  parity.
* `exists_odd_diam_not_reproduces_iterate_f154` — the diameter does not decide it at rule `154`.
-/

open private noThreeAdjacentOnes_iterate_f146 from ECA.ConservedCodeTransfer

open private exists_oneParity_iterate_f18 from ECA.Rule18Clearing

open private iterate_ne_zero_of_leftTap from ECA.NeverCreated

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## Rules `18` and `146` -/

/-- The kink count of a configuration of odd diameter is even. -/
private theorem kinkCount_mod_two_of_odd_diam {z : FiniteConfiguration}
    (h : Odd (FiniteConfiguration.diam z)) : kinkCount z % 2 = 0 := by
  have hne : z.support.Nonempty := by
    by_contra hc
    unfold FiniteConfiguration.diam at h
    rw [dite_eq_right hc] at h
    exact absurd h (by decide)
  have hmM := Finset.min'_le_max' z.support hne
  have h1 := Rule18Kinks.kinks_mod_two_of_extremes ⇑z
    (z.support.finite_toSet.subset fun i hi => Finsupp.mem_support_iff.mpr hi)
    (z.support.min' hne) (z.support.max' hne)
    (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne))
    (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne))
    (fun i hi => Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hi))
    (fun i hi => Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hi))
  rw [← FiniteConfiguration.kinkCount_eq_kinks] at h1
  unfold FiniteConfiguration.diam at h
  rw [dite_eq_left hne, Nat.odd_iff] at h
  omega

private theorem ne_zero_of_odd_diam {z : FiniteConfiguration}
    (h : Odd (FiniteConfiguration.diam z)) : z ≠ 0 := by
  rintro rfl
  simp [FiniteConfiguration.diam] at h

/-- An iterate of a configuration of even diameter is of one parity only at the zero state, at a
rule with both taps, so a start with a reproduced iterate has odd diameter once reproduced
patterns are of one parity. -/
private theorem odd_diam_of_oneParity_iterate (f : LocalRule) (hq : f 0 0 0 = 0)
    (h1 : f 0 0 1 = 1) (h2 : f 1 0 0 = 1) {z : FiniteConfiguration} (t : ℕ)
    (hne : (finRule f hq)^[t] z ≠ 0) (hp : OneParity ((finRule f hq)^[t] z)) :
    Odd (FiniteConfiguration.diam z) := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact hne (Function.iterate_fixed (finRule_zero' f hq) t)
  rcases Nat.even_or_odd (FiniteConfiguration.diam z) with he | ho
  · exact absurd hp (not_oneParity_iterate_of_even_diam (hq := hq) h1 h2 hz he t)
  · exact ho

/-- **At rule `18` some iterate of a finite configuration is a reproduced pattern exactly when the
configuration's diameter is odd** ([RuleSpace] §5 Proposition 5.56). The kinks of a configuration
of odd diameter are even in number, so Jen's kink annihilation brings it to one parity; from an
even diameter no iterate is of one parity. -/
theorem exists_reproduces_iterate_f18_iff (z : FiniteConfiguration) :
    (∃ t, Reproduces (finRule f18 hq18) ((finRule f18 hq18)^[t] z)) ↔
      Odd (FiniteConfiguration.diam z) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hne, hp⟩ := (reproduces_iff_oneParity_f18 _).1 ht
    exact odd_diam_of_oneParity_iterate f18 hq18 (by decide) (by decide) t hne hp
  · intro h
    obtain ⟨n, hn⟩ := exists_oneParity_iterate_f18 Rule18Kinks.jenAnnihilation z
      (kinkCount_mod_two_of_odd_diam h)
    refine ⟨n, (reproduces_iff_oneParity_f18 _).2 ⟨?_, hn⟩⟩
    exact iterate_ne_zero_of_leftTap (f := f18) (hq := hq18) (by decide) (ne_zero_of_odd_diam h) n

/-- **At rule `146` some iterate of a finite configuration is a reproduced pattern exactly when the
configuration's diameter is odd** ([RuleSpace] §5 Proposition 5.56). After as many steps as there
are set cells no three adjacent cells are set, from there the orbit is that of rule `18`, and the
diameter has grown by two a step. -/
theorem exists_reproduces_iterate_f146_iff (z : FiniteConfiguration) :
    (∃ t, Reproduces (finRule f146 hq146) ((finRule f146 hq146)^[t] z)) ↔
      Odd (FiniteConfiguration.diam z) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hne, hp⟩ := (reproduces_iff_oneParity_f146 _).1 ht
    exact odd_diam_of_oneParity_iterate f146 hq146 (by decide) (by decide) t hne hp
  · intro h
    have hz := ne_zero_of_odd_diam h
    set n := z.support.card with hn
    set y := (finRule f146 hq146)^[n] z with hy
    have hodd : Odd (FiniteConfiguration.diam y) := by
      rw [hy, FiniteConfiguration.diam_iterate_finRule (hq := hq146) (by decide) (by decide) hz n]
      exact h.add_even (even_two_mul n)
    obtain ⟨t, ht⟩ := (exists_reproduces_iterate_f18_iff y).2 hodd
    refine ⟨t + n, ?_⟩
    have e : (finRule f146 hq146)^[t + n] z = (finRule f18 hq18)^[t] y := by
      rw [Function.iterate_add_apply, ← hy]
      exact iterate_f146_eq_f18_of_noThreeAdjacentOnes y
        (noThreeAdjacentOnes_iterate_f146 z) t
    rw [e, reproduces_iff_oneParity_f146]
    exact (reproduces_iff_oneParity_f18 _).1 ht

/-! ## Rule `126` -/

/-- The image under rule `102` of a doubled configuration has its set cells at odd places. -/
private theorem odd_of_finRule_f102_dbl (x : FiniteConfiguration) (i : ℤ)
    (h : finRule f102 hq102 (dbl x) i ≠ 0) : i % 2 = 1 := by
  by_contra hi
  apply h
  rw [finRule_apply]
  have e : (i + 1) / 2 = i / 2 := by omega
  simp only [f102, dbl_apply, e]
  generalize x (i / 2) = a
  revert a
  decide

/-- **A configuration is a nonzero translate of a doubled one exactly when its image under rule
`102` is nonzero of one parity** ([RuleSpace] §5 Proposition 5.25). -/
private theorem dbl_translate_iff_oneParity_f102 (p : FiniteConfiguration) :
    (p ≠ 0 ∧ ∃ x c, p = translate c (dbl x)) ↔
      finRule f102 hq102 p ≠ 0 ∧ OneParity (finRule f102 hq102 p) := by
  have h0 : finRule f102 hq102 (0 : FiniteConfiguration) = 0 := finRule_zero' f102 hq102
  have hinj : p ≠ 0 ↔ finRule f102 hq102 p ≠ 0 := by
    refine not_congr ⟨fun h => h ▸ h0, fun h => finRule_f102_injective (h.trans h0.symm)⟩
  have hat : ∀ (s : FiniteConfiguration) (c y : ℤ), translate c s y = s (y - c) := by
    intro s c y
    have h := Finsupp.mapDomain_apply_of_injective (add_left_injective c) s (y - c)
    rwa [sub_add_cancel] at h
  constructor
  · rintro ⟨hp, x, c, rfl⟩
    refine ⟨hinj.1 hp, fun i j hi hj => ?_⟩
    rw [finRule_translate f102 hq102, hat] at hi hj
    have h1 := odd_of_finRule_f102_dbl x _ hi
    have h2 := odd_of_finRule_f102_dbl x _ hj
    rw [Int.even_iff]
    omega
  · rintro ⟨hne, hp⟩
    refine ⟨hinj.2 hne, ?_⟩
    obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hr' := Finsupp.mem_support_iff.mp hr
    -- the set cells of the image are at places of the parity of `r`
    have hpair : ∀ i, (i - r) % 2 = 1 → p i = p (i + 1) := by
      intro i hi
      have hz : finRule f102 hq102 p i = 0 := by
        by_contra hc
        have := hp i r hc hr'
        rw [Int.even_iff] at this
        omega
      rw [finRule_apply] at hz
      simp only [f102] at hz
      revert hz
      generalize p i = a
      generalize p (i + 1) = b
      revert a b
      decide
    have hfin : ∀ j, p (2 * j + (r + 1)) ≠ 0 →
        j ∈ p.support.image (fun y => (y - (r + 1)) / 2) := by
      intro j hj
      refine Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hj, by omega⟩
    set x : FiniteConfiguration :=
      Finsupp.onFinset (p.support.image (fun y => (y - (r + 1)) / 2))
        (fun j => p (2 * j + (r + 1))) hfin with hx
    refine ⟨x, r + 1, ?_⟩
    ext i
    rw [hat, dbl_apply, hx, Finsupp.onFinset_apply]
    rcases Int.emod_two_eq_zero_or_one (i - (r + 1)) with h | h
    · congr 1
      omega
    · have e : i - 1 + 1 = i := by ring
      rw [← e, ← hpair (i - 1) (by omega)]
      congr 1
      omega

/-- **At rule `126` some iterate of a finite configuration is a reproduced pattern exactly when the
configuration is nonzero of even diameter** ([RuleSpace] §5 Proposition 5.56). One step of rule
`102` carries rule `126` onto rule `18` and adds one to the diameter. -/
theorem exists_reproduces_iterate_f126_iff (z : FiniteConfiguration) :
    (∃ t, Reproduces (finRule f126 hq126) ((finRule f126 hq126)^[t] z)) ↔
      z ≠ 0 ∧ Even (FiniteConfiguration.diam z) := by
  have key : ∀ t, Reproduces (finRule f126 hq126) ((finRule f126 hq126)^[t] z) ↔
      Reproduces (finRule f18 hq18) ((finRule f18 hq18)^[t] (finRule f102 hq102 z)) := by
    intro t
    have hs : finRule f102 hq102 ((finRule f126 hq126)^[t] z) =
        (finRule f18 hq18)^[t] (finRule f102 hq102 z) :=
      (semiconj_f102_f126_f18.iterate_right t).eq z
    rw [reproduces_iff_dbl_f126, reproduces_iff_oneParity_f18, ← hs,
      dbl_translate_iff_oneParity_f102]
  rw [exists_congr key, exists_reproduces_iterate_f18_iff]
  by_cases hz : z = 0
  · subst hz
    have h0 : finRule f102 hq102 (0 : FiniteConfiguration) = 0 := finRule_zero' f102 hq102
    simp [h0, FiniteConfiguration.diam]
  · have hne : z.support.Nonempty := Finsupp.support_nonempty_iff.mpr hz
    have h102 : finRule f102 hq102 z ≠ 0 := fun h =>
      hz (finRule_f102_injective (h.trans (finRule_zero' f102 hq102).symm))
    have hne' : (finRule f102 hq102 z).support.Nonempty := Finsupp.support_nonempty_iff.mpr h102
    have hdiam : FiniteConfiguration.diam (finRule f102 hq102 z) =
        FiniteConfiguration.diam z + 1 := by
      have hmM := Finset.min'_le_max' z.support hne
      have hlo : (finRule f102 hq102 z).support.min' hne' = z.support.min' hne - 1 := by
        have hmin : ∀ y, y < z.support.min' hne → z y = 0 := fun y hy =>
          Finsupp.notMem_support_iff.mp fun h => not_le.mpr hy (Finset.min'_le _ _ h)
        have hm := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
        refine le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr ?_))
          (Finset.le_min' _ _ _ fun y hy => ?_)
        · rw [finRule_apply]
          simp only [f102, sub_add_cancel]
          rw [hmin (z.support.min' hne - 1) (by omega), zero_add]
          exact hm
        · by_contra hc
          refine Finsupp.mem_support_iff.mp hy ?_
          rw [finRule_apply]
          simp only [f102]
          rw [hmin y (by omega), hmin (y + 1) (by omega), add_zero]
      have hhi : (finRule f102 hq102 z).support.max' hne' = z.support.max' hne := by
        have hmax : ∀ y, z.support.max' hne < y → z y = 0 := fun y hy =>
          Finsupp.notMem_support_iff.mp fun h => not_le.mpr hy (Finset.le_max' _ _ h)
        have hm := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hne)
        refine le_antisymm (Finset.max'_le _ _ _ fun y hy => ?_)
          (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr ?_))
        · by_contra hc
          refine Finsupp.mem_support_iff.mp hy ?_
          rw [finRule_apply]
          simp only [f102]
          rw [hmax y (by omega), hmax (y + 1) (by omega), add_zero]
        · rw [finRule_apply]
          simp only [f102]
          rw [hmax (z.support.max' hne + 1) (by omega), add_zero]
          exact hm
      unfold FiniteConfiguration.diam
      rw [dite_eq_left hne, dite_eq_left hne', hlo, hhi]
      omega
    rw [hdiam, Nat.odd_add_one, Nat.not_odd_iff_even]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

/-! ## The counts -/

/-- The configuration whose set cells are those of `S`. -/
private noncomputable def ofCells (S : Finset ℤ) : FiniteConfiguration :=
  Finsupp.indicator S fun _ _ => 1

private theorem ofCells_apply (S : Finset ℤ) (i : ℤ) : ofCells S i = if i ∈ S then 1 else 0 := by
  classical
  rw [ofCells, Finsupp.indicator_apply]
  split_ifs <;> rfl

private theorem support_ofCells (S : Finset ℤ) : (ofCells S).support = S := by
  ext i
  rw [Finsupp.mem_support_iff, ofCells_apply]
  split_ifs with h <;> simp [h]

private theorem ofCells_support (z : FiniteConfiguration) : ofCells z.support = z := by
  have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  ext i
  rw [ofCells_apply]
  split_ifs with h
  · exact (hz _ (Finsupp.mem_support_iff.mp h)).symm
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- Counting configurations on a window is counting their sets of cells. -/
private theorem ncard_window (W : Finset ℤ) (P : FiniteConfiguration → Prop)
    (Q : Finset ℤ → Prop) [DecidablePred Q] (h : ∀ S, P (ofCells S) ↔ Q S) :
    {z : FiniteConfiguration | z.support ⊆ W ∧ P z}.ncard = (W.powerset.filter Q).card := by
  have e : {z : FiniteConfiguration | z.support ⊆ W ∧ P z} =
      ofCells '' ↑(W.powerset.filter Q) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hz, hP⟩
      refine ⟨z.support, ⟨hz, (h _).1 ?_⟩, ofCells_support z⟩
      rwa [ofCells_support]
    · rintro ⟨S, ⟨hS, hQ⟩, rfl⟩
      rw [support_ofCells]
      exact ⟨hS, (h S).2 hQ⟩
  have hinj : Function.Injective ofCells := fun a b hab => by
    rw [← support_ofCells a, ← support_ofCells b, hab]
  rw [e, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

/-- **There are `2 ^ n` configurations on the `n` cells `0, …, n - 1`**. -/
theorem ncard_support_subset_Ico (n : ℕ) :
    {z : FiniteConfiguration | z.support ⊆ Finset.Ico 0 (n : ℤ)}.ncard = 2 ^ n := by
  have h := ncard_window (Finset.Ico 0 (n : ℤ)) (fun _ => True) (fun _ => True)
    (fun _ => Iff.rfl)
  simp only [and_true, Finset.filter_true, Finset.card_powerset, Int.card_Ico, sub_zero,
    Int.toNat_natCast] at h
  exact h

/-- The diameter of a set of cells. -/
private def width (S : Finset ℤ) : ℕ :=
  if h : S.Nonempty then (S.max' h - S.min' h).toNat + 1 else 0

private theorem diam_ofCells (S : Finset ℤ) : FiniteConfiguration.diam (ofCells S) = width S := by
  unfold FiniteConfiguration.diam width
  by_cases h : S.Nonempty
  · have h' : (ofCells S).support.Nonempty := by rwa [support_ofCells]
    rw [dite_eq_left h, dite_eq_left h']
    congr 4 <;> simp [support_ofCells]
  · rw [dite_eq_right h, dite_eq_right (by rwa [support_ofCells])]

private theorem width_eq {S : Finset ℤ} {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (hlo : ∀ y ∈ S, a ≤ y) (hhi : ∀ y ∈ S, y ≤ b) : width S = (b - a).toNat + 1 := by
  have h : S.Nonempty := ⟨a, ha⟩
  have h1 : S.min' h = a := le_antisymm (S.min'_le a ha) (S.le_min' h a hlo)
  have h2 : S.max' h = b := le_antisymm (S.max'_le h b hhi) (S.le_max' b hb)
  unfold width
  rw [dite_eq_left h, h1, h2]

private theorem width_shift (S : Finset ℤ) : width (S.image (· + 1)) = width S := by
  by_cases h : S.Nonempty
  · rw [width_eq (S := S) (S.min'_mem h) (S.max'_mem h) (fun y hy => S.min'_le y hy)
      (fun y hy => S.le_max' y hy),
      width_eq (a := S.min' h + 1) (b := S.max' h + 1) (S := S.image (· + 1))
        (Finset.mem_image_of_mem _ (S.min'_mem h)) (Finset.mem_image_of_mem _ (S.max'_mem h))]
    · congr 2
      ring
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have := S.min'_le w hw
      omega
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have := S.le_max' w hw
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.image_empty]

/-- The number of sets of cells of `[0, n]` that hold `0` and have odd width. -/
private def firstCount (n : ℕ) : ℕ :=
  ((Finset.Ico 1 ((n : ℤ) + 1)).powerset.filter fun T => Odd (width (insert 0 T))).card

/-- The number of sets of cells of `[0, n)` of odd width. -/
private def oddCount (n : ℕ) : ℕ :=
  ((Finset.Ico 0 (n : ℤ)).powerset.filter fun S => Odd (width S)).card

private theorem card_filter_powerset_insert {a : ℤ} {s : Finset ℤ} (ha : a ∉ s)
    (Q : Finset ℤ → Prop) [DecidablePred Q] :
    ((insert a s).powerset.filter Q).card =
      (s.powerset.filter Q).card + (s.powerset.filter fun T => Q (insert a T)).card := by
  rw [Finset.powerset_insert, Finset.filter_union, Finset.card_union_of_disjoint,
    Finset.filter_image, Finset.card_image_of_injOn]
  · intro x hx y hy hxy
    have hx' := Finset.mem_powerset.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_powerset.mp (Finset.mem_filter.mp hy).1
    rw [← Finset.erase_insert fun h => ha (hx' h), ← Finset.erase_insert fun h => ha (hy' h), hxy]
  · refine Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun S hS h => ?_)
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp h
    exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self _ _))

private theorem Ico_one_eq (n : ℕ) :
    Finset.Ico 1 ((n : ℤ) + 1) = (Finset.Ico 0 (n : ℤ)).image (· + 1) := by
  rw [Finset.image_add_right_Ico, zero_add]

private theorem oddCount_succ (n : ℕ) : oddCount (n + 1) = oddCount n + firstCount n := by
  have e : Finset.Ico 0 (((n + 1 : ℕ)) : ℤ) = insert 0 (Finset.Ico 1 ((n : ℤ) + 1)) := by
    ext y
    simp only [Finset.mem_Ico, Finset.mem_insert]
    push_cast
    omega
  unfold oddCount firstCount
  rw [e, card_filter_powerset_insert (by simp)]
  congr 1
  rw [Ico_one_eq, Finset.powerset_image, Finset.filter_image, Finset.card_image_of_injective]
  · simp only [width_shift]
  · exact Finset.image_injective (add_left_injective 1)

private theorem firstCount_succ (n : ℕ) :
    firstCount (n + 1) = firstCount n + if Even (n + 1) then 2 ^ n else 0 := by
  have e : Finset.Ico 1 ((((n + 1 : ℕ)) : ℤ) + 1) =
      insert ((n : ℤ) + 1) (Finset.Ico 1 ((n : ℤ) + 1)) := by
    ext y
    simp only [Finset.mem_Ico, Finset.mem_insert]
    push_cast
    omega
  unfold firstCount
  rw [e, card_filter_powerset_insert (by simp)]
  congr 1
  have hw : ∀ T ∈ (Finset.Ico 1 ((n : ℤ) + 1)).powerset,
      (Odd (width (insert 0 (insert ((n : ℤ) + 1) T))) ↔ Even (n + 1)) := by
    intro T hT
    rw [width_eq (a := 0) (b := (n : ℤ) + 1) (by simp) (by simp)]
    · rw [show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega, Nat.odd_add_one, Nat.not_odd_iff_even]
    all_goals
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      rcases Finset.mem_insert.mp hy with rfl | hy
      · omega
      have := Finset.mem_Ico.mp (Finset.mem_powerset.mp hT hy)
      omega
  rw [Finset.filter_congr hw]
  split_ifs with h
  · rw [Finset.filter_true_of_mem (fun _ _ => h), Finset.card_powerset, Int.card_Ico]
    congr 1
    omega
  · rw [Finset.filter_false_of_mem (fun _ _ => h), Finset.card_empty]

private theorem three_mul_firstCount (n : ℕ) : 3 * firstCount n = 2 * 4 ^ (n / 2) + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [firstCount_succ]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [ite_eq_right (by rw [Nat.even_iff]; omega), add_zero, ih,
        show (2 * m + 1) / 2 = 2 * m / 2 by omega]
    · rw [ite_eq_left (by rw [Nat.even_iff]; omega), mul_add, ih,
        show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        pow_succ 2 (2 * m), pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, pow_succ 4 m]
      ring

private theorem nine_mul_oddCount (n : ℕ) :
    9 * oddCount n + 4 = (4 + n % 2) * 2 ^ n + 3 * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hf := three_mul_firstCount n
    rw [oddCount_succ]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 2 * m / 2 = m by omega] at hf
      rw [show 2 * m % 2 = 0 by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num] at ih
      rw [show (2 * m + 1) % 2 = 1 by omega, pow_succ, pow_mul,
        show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega
    · rw [show (2 * m + 1) / 2 = m by omega] at hf
      rw [show (2 * m + 1) % 2 = 1 by omega, pow_succ, pow_mul,
        show (2 : ℕ) ^ 2 = 4 by norm_num] at ih
      rw [show (2 * m + 1 + 1) % 2 = 0 by omega, pow_succ, pow_succ, pow_mul,
        show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega

/-- **The number of configurations of odd diameter on `n` cells**, `N`, satisfies
`9 N + 4 = (4 + n % 2) 2 ^ n + 3 n`: these are the starts on the window that come to reproduce a
pattern at rules `18` and `146`. -/
theorem ncard_odd_diam (n : ℕ) :
    9 * {z : FiniteConfiguration | z.support ⊆ Finset.Ico 0 (n : ℤ) ∧
      Odd (FiniteConfiguration.diam z)}.ncard + 4 = (4 + n % 2) * 2 ^ n + 3 * n := by
  rw [ncard_window _ _ (fun S => Odd (width S)) fun S => by rw [diam_ofCells]]
  exact nine_mul_oddCount n

private theorem card_parity_cells (n : ℕ) :
    ((Finset.Ico 0 (n : ℤ)).filter fun i => i % 2 = 0).card = (n + 1) / 2 ∧
      ((Finset.Ico 0 (n : ℤ)).filter fun i => ¬ i % 2 = 0).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Finset.Ico 0 (((n + 1 : ℕ)) : ℤ) = insert (n : ℤ) (Finset.Ico 0 (n : ℤ)) := by
      ext y
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have hn : (n : ℤ) ∉ Finset.Ico 0 (n : ℤ) := by simp
    rw [e, Finset.filter_insert, Finset.filter_insert]
    by_cases h : (n : ℤ) % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (not_not_intro h),
        Finset.card_insert_of_notMem fun hc => hn (Finset.mem_filter.mp hc).1, ih.1, ih.2]
      omega
    · rw [ite_eq_right h, ite_eq_left h,
        Finset.card_insert_of_notMem fun hc => hn (Finset.mem_filter.mp hc).1, ih.1, ih.2]
      omega

/-- **The number of nonzero configurations of one parity on `n` cells**, `N`, satisfies
`N + 2 = 2 ^ ((n + 1) / 2) + 2 ^ (n / 2)`: these are the patterns on the window that rules `18`
and `146` reproduce. -/
theorem ncard_oneParity (n : ℕ) :
    {z : FiniteConfiguration | z.support ⊆ Finset.Ico 0 (n : ℤ) ∧ z ≠ 0 ∧ OneParity z}.ncard + 2 =
      2 ^ ((n + 1) / 2) + 2 ^ (n / 2) := by
  set E := (Finset.Ico 0 (n : ℤ)).filter fun i => i % 2 = 0 with hE
  set O := (Finset.Ico 0 (n : ℤ)).filter fun i => ¬ i % 2 = 0 with hO
  have hQ : ∀ S : Finset ℤ, (ofCells S ≠ 0 ∧ OneParity (ofCells S)) ↔
      (S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, (i - j) % 2 = 0) := by
    intro S
    have h0 : ofCells S ≠ 0 ↔ S.Nonempty := by
      rw [← Finsupp.support_nonempty_iff, support_ofCells]
    have h1 : ∀ i, ofCells S i ≠ 0 ↔ i ∈ S := fun i => by
      rw [← Finsupp.mem_support_iff, support_ofCells]
    refine and_congr h0 ⟨fun h i hi j hj => Int.even_iff.mp (h i j ((h1 i).2 hi) ((h1 j).2 hj)),
      fun h i j hi hj => Int.even_iff.mpr (h i ((h1 i).1 hi) j ((h1 j).1 hj))⟩
  rw [ncard_window _ _ _ hQ]
  have e : ((Finset.Ico 0 (n : ℤ)).powerset.filter fun S =>
      S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, (i - j) % 2 = 0) = (E.powerset ∪ O.powerset).erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase, Finset.mem_union,
      Finset.ne_empty_iff_nonempty]
    constructor
    · rintro ⟨hS, ⟨a, ha⟩, h⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      by_cases hpar : a % 2 = 0
      · refine Or.inl fun i hi => Finset.mem_filter.mpr ⟨hS hi, ?_⟩
        have := h i hi a ha
        omega
      · refine Or.inr fun i hi => Finset.mem_filter.mpr ⟨hS hi, ?_⟩
        have := h i hi a ha
        omega
    · rintro ⟨hne, h | h⟩
      · refine ⟨h.trans (Finset.filter_subset _ _), hne, fun i hi j hj => ?_⟩
        have h1 := (Finset.mem_filter.mp (h hi)).2
        have h2 := (Finset.mem_filter.mp (h hj)).2
        omega
      · refine ⟨h.trans (Finset.filter_subset _ _), hne, fun i hi j hj => ?_⟩
        have h1 := (Finset.mem_filter.mp (h hi)).2
        have h2 := (Finset.mem_filter.mp (h hj)).2
        omega
  have hinter : E.powerset ∩ O.powerset = {∅} := by
    ext S
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      exact (Finset.mem_filter.mp (h2 hi)).2 (Finset.mem_filter.mp (h1 hi)).2
    · rintro rfl
      exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  have hcard := Finset.card_union_add_card_inter E.powerset O.powerset
  rw [hinter, Finset.card_singleton, Finset.card_powerset, Finset.card_powerset,
    (card_parity_cells n).1, (card_parity_cells n).2] at hcard
  have hmem : ∅ ∈ E.powerset ∪ O.powerset :=
    Finset.mem_union_left _ (Finset.empty_mem_powerset _)
  have := Finset.card_erase_add_one hmem
  rw [e]
  omega

/-! ## The contrast at rule `154` -/

/-- **At rule `154` the diameter does not decide it** ([RuleSpace] §5 Proposition 5.56): the rule
reproduces the same patterns as rules `18` and `146`, the nonzero ones of one parity, and is
injective on finite configurations, so a start comes to reproduce a pattern only if it is one; three
adjacent set cells have diameter three and are not. -/
theorem exists_odd_diam_not_reproduces_iterate_f154 :
    ∃ z : FiniteConfiguration, Odd (FiniteConfiguration.diam z) ∧
      ∀ t, ¬ Reproduces (finRule f154 hq154) ((finRule f154 hq154)^[t] z) := by
  have hinj : Function.Injective (finRule f154 hq154) :=
    finRule_injective_of_rightPermutive hq154 (h := fun a b => a + a * b) fun a b c => by
      simp only [f154]
      ring
  refine ⟨ofCells {0, 1, 2}, ?_, fun t ht => ?_⟩
  · rw [diam_ofCells, width_eq (a := 0) (b := 2) (by simp) (by simp) (by simp) (by simp)]
    decide
  · rw [Reproduces.iterate_iff f154 hq154 hinj, reproduces_iff_oneParity_f154] at ht
    have h1 : ofCells {0, 1, 2} 1 ≠ 0 := by simp [ofCells_apply]
    have h0 : ofCells {0, 1, 2} 0 ≠ 0 := by simp [ofCells_apply]
    exact absurd (ht.2 1 0 h1 h0) (by decide)

end ECA

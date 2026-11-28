module

public import ECA.Growth
public import ECA.KinkMonotone
public import ECA.MirrorColumns
public import ErgodicTheory.DrivenColumns
import all ECA.MirrorColumns
import all ECA.StretchColumns

/-!
# The triangle of rule `90` and its edge frame ([RuleSpace] §4)

A rule `f` that agrees with rule `90` off adjacent cells (`LocalRule.AgreesOffAdjacent`) and sends
`011` to `0` steps a finite seed as rule `90` steps its leftmost set cell alone, at every cell up
to the right edge of that cell's triangle. Beyond the edge the state is the orbit of the seed's
cells to the right of the leftmost one under a one-sided rule that never reads a cell left of the
edge, the *edge frame*, and the frame's own condition at one cell keeps the edge moving at speed
one.

* `triangleFrame_agrees` — at such a rule `f`, from a finite seed `s₀` with leftmost set cell `l`,
  take a frame `y` with `y 0 u = s₀ (l + u)` and
  `y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2))` for `u ≥ 1`.
  If `f 1 (y t 1) (y t 2) = 1` at every step `t`, the state at step `t` agrees with rule `90`'s
  orbit of the single cell `l` at every cell `i ≤ l + t` and reads `y t (i - l - t)` at every
  cell `i > l + t`.
* `observedColumn_eq_zero_of_triangleFrame` — the column at `l` then reads `0` from step one on,
  since rule `90`'s column at the single cell does; it is eventually periodic. The hypotheses are
  met together at rule `82` and the seed with set cells `0` and `3`
  (`observedColumn_eq_zero_of_triangleFrame_nonvacuous`).
* `not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror` — the mirror: at a rule with
  `f 1 1 0 = 0`, a frame `z` read from the seed's rightmost set cell `r` leftward whose condition
  `f (z t 2) (z t 1) 1 = 1` holds at every step makes the state agree with rule `90`'s orbit of the
  single cell `r` at every cell `i ≥ r - t`; the column at a cell `l < r` is then that of rule
  `90` from the single cell `r` from step `r - l` on, and it is not eventually periodic
  (`eventuallyPeriodic_observedColumn_f90_iff`). The hypotheses are met together at rule `26` and
  the same seed (`not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror_nonvacuous`).
* `TriangleFrameCert` — the frame of a seed of diameter at most `D` stays in its first `D` cells,
  so its condition at every step is a finite check on a list of frame states closed under the
  frame step `triangleFrameStep`. `eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert`
  and `not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert` apply the two theorems to
  a seed given as a set of cells (`triangleSeed`) with a certificate, and the mirrored one reads
  the frame of `mirrorRule f`.
* `eventuallyPeriodic_observedColumn_min_f82_triangle` and
  `eventuallyPeriodic_observedColumn_min_f210_triangle` decide five and ten seeds of diameter at
  most four at tables `82` and `210`, each column at its leftmost cell eventually periodic;
  `not_eventuallyPeriodic_observedColumn_min_f26_triangle` and
  `not_eventuallyPeriodic_observedColumn_min_f154_triangle` decide five and ten at tables `26` and
  `154`, each not eventually periodic.
* `triangleFrame_agrees_of_oneParity` — the same with a finite state `P` of one parity in place of
  the single cell: at such a rule `f`, from a seed `s₀` that agrees with `P` at every cell `i ≤ e`,
  where `e` is the greatest set cell of `P`, with the frame read from `e` and its condition kept at
  every step, the state at step `t` agrees with rule `90`'s orbit of `P` at every cell
  `i ≤ e + t` and reads the frame beyond.
  `eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity` then makes the column at a
  cell `c` eventually periodic exactly when `P` is mirror symmetric about `c`, and
  `eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror` is the mirror, with the
  anchor at the right end of the state and the frame read leftward. The hypotheses are met
  together at rules `82` and `26`
  (`eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_nonvacuous` and
  `eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror_nonvacuous`).
* `not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert` and
  `not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert` apply them to a seed given
  as a set of cells, whose `k`-th iterate is read from the list simulation (`triangleSeedList`,
  `iterate_triangleSeed_apply`): the anchor is a set of cells with the parity, the edge and the
  agreement decided on the list, and the frame's condition a `TriangleFrameCert` on the list's
  cells right of the edge (`listCellsBefore` left of it, for the mirror).
  `not_eventuallyPeriodic_observedColumn_min_f82_parityAnchor`,
  `not_eventuallyPeriodic_observedColumn_min_f210_parityAnchor`,
  `not_eventuallyPeriodic_observedColumn_min_f26_parityAnchor` and
  `not_eventuallyPeriodic_observedColumn_min_f154_parityAnchor` decide seven, two, seven and two
  seeds of diameter at most four at tables `82`, `210`, `26` and `154`, each column at the leftmost
  cell not eventually periodic, the anchor appearing within two steps.
* `not_triangleFrameCert_f82_zero_two` — the condition is load-bearing: at rule `82` and the seed
  with set cells `0` and `2` it fails at step zero, and the column at `0` reads `1` at step two
  (`observedColumn_f82_zero_two_ne_zero`).
-/

open private eventuallyPeriodic_add_iff observedColumn_iterate_add from ECA.MirrorColumns
open private coe_iterate_listSeed coe_listSeed listVal_of_neg listVal_of_ge from ECA.StretchColumns

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## The triangle of rule `90` -/

private theorem single_orbit_succ (l : ℤ) (t : ℕ) (i : ℤ) :
    ((finRule f90 hq90)^[t + 1] (Finsupp.single l (1 : ZMod 2))) i =
      ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) (i - 1) +
        ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) (i + 1) := by
  rw [Function.iterate_succ_apply', finRule_apply]
  rfl

/-- Outside the light cone of the single cell `l` rule `90` reads clear. -/
private theorem single_orbit_eq_zero_of_far (l : ℤ) (t : ℕ) (i : ℤ)
    (h : l + t < i ∨ i < l - t) :
    ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) i = 0 := by
  induction t generalizing i with
  | zero =>
    have hi : l ≠ i := by push_cast at h; omega
    simp [hi]
  | succ t ih =>
    rw [single_orbit_succ, ih (i - 1) (by push_cast at h; omega),
      ih (i + 1) (by push_cast at h; omega), add_zero]

/-- The right edge of rule `90`'s triangle from the single cell `l` reads one at step `t`, with a
clear cell beside it. -/
private theorem single_orbit_edge (l : ℤ) (t : ℕ) :
    ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) (l + t) = 1 ∧
    ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) (l + t - 1) = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [single_orbit_succ, show l + ((t + 1 : ℕ) : ℤ) - 1 = l + t by push_cast; ring, h1,
        single_orbit_eq_zero_of_far l t _ (Or.inl (by push_cast; omega)), add_zero]
    · rw [single_orbit_succ, show l + ((t + 1 : ℕ) : ℤ) - 1 - 1 = l + t - 1 by push_cast; ring,
        h2, single_orbit_eq_zero_of_far l t _ (Or.inl (by push_cast; omega)), add_zero]

private theorem zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private theorem single_orbit_oneParity (l : ℤ) (t : ℕ) :
    OneParity ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) := by
  apply oneParity_iterate_finRule_f90
  intro i j hi hj
  have hi' : l = i := by
    by_contra hne; exact hi (by simp [hne])
  have hj' : l = j := by
    by_contra hne; exact hj (by simp [hne])
  subst hi' hj'
  simp

/-- **The edge frame keeps the edge** ([RuleSpace] §4). At a rule `f` that agrees with rule `90`
off adjacent cells and sends `011` to `0`, take a finite seed `s₀` whose leftmost set cell is `l`
and a frame `y` with `y 0 u = s₀ (l + u)` and
`y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2))` for `u ≥ 1`, a rule that never reads a cell
below `1`. If `f 1 (y t 1) (y t 2) = 1` at every step `t`, then at step `t` the state agrees with
the orbit of rule `90` from the single cell `l` at every cell `i ≤ l + t`, and reads
`y t (i - l - t)` at every cell `i > l + t`. -/
theorem triangleFrame_agrees (f : LocalRule) (h : AgreesOffAdjacent f) (h011 : f 0 1 1 = 0)
    (s₀ : FiniteConfiguration) (l : ℤ) (hl : ∀ i, i < l → s₀ i = 0) (hl1 : s₀ l = 1)
    (y : ℕ → ℕ → ZMod 2) (hy0 : ∀ u, 1 ≤ u → y 0 u = s₀ (l + u))
    (hy : ∀ t u, 1 ≤ u → y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2)))
    (hc : ∀ t, f 1 (y t 1) (y t 2) = 1) (t : ℕ) :
    (∀ i, i ≤ l + t → ((finRule f h.1)^[t] s₀) i =
      ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) i) ∧
    (∀ i, l + t < i → ((finRule f h.1)^[t] s₀) i = y t (i - l - t).toNat) := by
  induction t with
  | zero =>
    constructor
    · intro i hi
      simp only [Function.iterate_zero, id_eq]
      rcases lt_or_eq_of_le (show i ≤ l by simpa using hi) with hlt | rfl
      · rw [hl i hlt]; simp [hlt.ne]
      · rw [hl1]; simp
    · intro i hi
      simp only [Function.iterate_zero, id_eq]
      rw [hy0 _ (by omega)]
      congr 1
      omega
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hf1, hf2⟩ := h.2
    have hpar := single_orbit_oneParity l t
    have hstep := OneParity.finRule_eq_f90 f h _ hpar
    have hX : ∀ i, ((finRule f h.1)^[t + 1] s₀) i =
        f (((finRule f h.1)^[t] s₀) (i - 1)) (((finRule f h.1)^[t] s₀) i)
          (((finRule f h.1)^[t] s₀) (i + 1)) := by
      intro i
      rw [Function.iterate_succ_apply', finRule_apply]
    obtain ⟨e1, e2⟩ := single_orbit_edge l t
    obtain ⟨e3, e4⟩ := single_orbit_edge l (t + 1)
    have hz : ∀ i, l + t < i → ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) i = 0 :=
      fun i hi => single_orbit_eq_zero_of_far l t i (Or.inl hi)
    have hy1 : ((finRule f h.1)^[t] s₀) (l + t + 1) = y t 1 := by
      rw [ih2 _ (by omega)]; congr 1; omega
    have hy2 : ((finRule f h.1)^[t] s₀) (l + t + 2) = y t 2 := by
      rw [ih2 _ (by omega)]; congr 1; omega
    have hs1 : ((finRule f h.1)^[t] s₀) (l + t) = 1 := by rw [ih1 _ le_rfl]; exact e1
    have hs0 : ((finRule f h.1)^[t] s₀) (l + t - 1) = 0 := by
      rw [ih1 _ (by omega)]; exact e2
    have hS : ∀ i, ((finRule f90 hq90)^[t + 1] (Finsupp.single l (1 : ZMod 2))) i =
        ((finRule f h.1) ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2)))) i := by
      intro i
      rw [Function.iterate_succ_apply', ← hstep]
    constructor
    · intro i hi
      by_cases hi1 : i + 1 ≤ l + t
      · rw [hS, hX, finRule_apply, ih1 _ (by omega), ih1 _ (by omega), ih1 _ (by omega)]
      · by_cases hi2 : i = l + t
        · subst hi2
          have e5 : ((finRule f90 hq90)^[t + 1] (Finsupp.single l (1 : ZMod 2))) (l + t) = 0 := by
            have := e4
            rwa [show l + ((t + 1 : ℕ) : ℤ) - 1 = l + t by push_cast; ring] at this
          rw [e5, hX, hs1, hs0, hy1]
          rcases zmod2_cases' (y t 1) with hy | hy <;> rw [hy]
          · exact hf2.2.1
          · exact h011
        · obtain rfl : i = l + t + 1 := by omega
          have e6 : ((finRule f90 hq90)^[t + 1] (Finsupp.single l (1 : ZMod 2))) (l + t + 1) =
              1 := by
            have := e3
            rwa [show l + ((t + 1 : ℕ) : ℤ) = l + t + 1 by push_cast; ring] at this
          rw [e6, hX, show l + (t : ℤ) + 1 - 1 = l + t by ring, hs1, hy1,
            show l + (t : ℤ) + 1 + 1 = l + t + 2 by ring, hy2]
          exact hc t
    · intro i hi
      obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (i - l - ((t + 1 : ℕ) : ℤ)).toNat := ⟨_, rfl⟩
      have hu1 : 1 ≤ u := by omega
      rw [← hu, hy t u hu1, hX, ih2 _ (by omega), ih2 _ (by omega), ih2 _ (by omega)]
      have c1 : (i - 1 - l - (t : ℤ)).toNat = u := by omega
      have c2 : (i - l - (t : ℤ)).toNat = u + 1 := by omega
      have c3 : (i + 1 - l - (t : ℤ)).toNat = u + 2 := by omega
      rw [c1, c2, c3]

/-- Rule `90`'s column at the single cell is clear from step one on: the two copies of the
doubling identity at the highest power of two below `t` lie outside each other's light cone. -/
private theorem single_orbit_center_eq_zero (l : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    ((finRule f90 hq90)^[t] (Finsupp.single l (1 : ZMod 2))) l = 0 := by
  obtain ⟨M, hM1, hM2⟩ : ∃ M, 2 ^ M ≤ t ∧ t < 2 ^ (M + 1) :=
    ⟨Nat.log 2 t, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) t⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = 2 ^ M + t' := ⟨t - 2 ^ M, by omega⟩
  have hlt : t' < 2 ^ M := by rw [pow_succ] at hM2; omega
  have hlt' : (t' : ℤ) < 2 ^ M := by exact_mod_cast hlt
  rw [f90_iterate_two_pow_add, single_orbit_eq_zero_of_far l t' _ (Or.inr (by omega)),
    single_orbit_eq_zero_of_far l t' _ (Or.inl (by omega)), add_zero]

/-- **The edge frame clears the column at the leftmost cell** ([RuleSpace] §4). Under the
hypotheses of `triangleFrame_agrees`, the column of the seed at its leftmost set cell `l` reads
`0` at every step from one on, since rule `90`'s column at the single cell `l` does. -/
theorem observedColumn_eq_zero_of_triangleFrame (f : LocalRule) (h : AgreesOffAdjacent f)
    (h011 : f 0 1 1 = 0) (s₀ : FiniteConfiguration) (l : ℤ) (hl : ∀ i, i < l → s₀ i = 0)
    (hl1 : s₀ l = 1) (y : ℕ → ℕ → ZMod 2) (hy0 : ∀ u, 1 ≤ u → y 0 u = s₀ (l + u))
    (hy : ∀ t u, 1 ≤ u → y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2)))
    (hc : ∀ t, f 1 (y t 1) (y t 2) = 1) :
    ∀ t, 1 ≤ t → observedColumn (finRule f h.1) s₀ l t = 0 := by
  intro t ht
  unfold observedColumn
  rw [(triangleFrame_agrees f h h011 s₀ l hl hl1 y hy0 hy hc t).1 l (by omega)]
  exact single_orbit_center_eq_zero l t ht

/-! ## The mirror -/

private theorem reflect_apply' (s : FiniteConfiguration) (x : ℤ) : reflect s x = s (-x) := by
  have h := Finsupp.mapDomain_apply_of_injective
    (neg_injective : Function.Injective (Neg.neg : ℤ → ℤ)) s (-x)
  rw [neg_neg] at h
  exact h

private theorem iterate_finRule_mirrorRule_reflect' (f : LocalRule) (hq : f 0 0 0 = 0)
    (s : FiniteConfiguration) (k : ℕ) :
    (finRule (mirrorRule f) hq)^[k] (reflect s) = reflect ((finRule f hq)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      finRule_mirrorRule_reflect]

private theorem finRule_mirrorRule_f90 :
    finRule (mirrorRule f90) hq90 = finRule f90 hq90 := by
  funext s
  ext i
  rw [finRule_apply (mirrorRule f90) hq90 s i, finRule_apply f90 hq90 s i]
  simp only [mirrorRule, f90]
  rw [add_comm]

private theorem iterate_f90_reflect (s : FiniteConfiguration) (k : ℕ) :
    (finRule f90 hq90)^[k] (reflect s) = reflect ((finRule f90 hq90)^[k] s) := by
  have := iterate_finRule_mirrorRule_reflect' f90 hq90 s k
  rwa [finRule_mirrorRule_f90] at this

private theorem reflect_single (r : ℤ) :
    reflect (Finsupp.single r (1 : ZMod 2)) = Finsupp.single (-r) 1 := by
  unfold reflect
  rw [Finsupp.mapDomain_single]

/-- **The mirror of the edge frame** ([RuleSpace] §4): at a rule `f` that agrees with rule `90` off
adjacent cells and sends `110` to `0`, take a finite seed `s₀` with leftmost set cell `l` and
rightmost set cell `r`, `l < r`, and a frame `z` read from `r` leftward, `z 0 u = s₀ (r - u)` and
`z (t + 1) u = f (z t (u + 2)) (z t (u + 1)) (z t u)` for `u ≥ 1`. If
`f (z t 2) (z t 1) 1 = 1` at every step `t`, the state agrees with rule `90`'s orbit of the single
cell `r` at every cell `i ≥ r - t`, so the column at `l` is rule `90`'s column from the single cell
`r` from step `r - l` on, and it is not eventually periodic. -/
theorem not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror (f : LocalRule)
    (h : AgreesOffAdjacent f) (h110 : f 1 1 0 = 0) (s₀ : FiniteConfiguration) (l r : ℤ)
    (hr : ∀ i, r < i → s₀ i = 0) (hr1 : s₀ r = 1) (hlr : l < r)
    (z : ℕ → ℕ → ZMod 2) (hz0 : ∀ u, 1 ≤ u → z 0 u = s₀ (r - u))
    (hz : ∀ t u, 1 ≤ u → z (t + 1) u = f (z t (u + 2)) (z t (u + 1)) (z t u))
    (hc : ∀ t, f (z t 2) (z t 1) 1 = 1) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) s₀ l) := by
  have hg : AgreesOffAdjacent (mirrorRule f) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨h0, h2, h1, h3, h4⟩
  have hag := fun t => (triangleFrame_agrees (mirrorRule f) hg h110 (reflect s₀) (-r)
    (fun i hi => by rw [reflect_apply']; exact hr _ (by omega))
    (by rw [reflect_apply', neg_neg]; exact hr1) z
    (fun u hu => by rw [hz0 u hu, reflect_apply']; congr 1; ring)
    (fun t u hu => hz t u hu) hc t).1
  have hcol : ∀ t : ℕ, r - l ≤ t →
      observedColumn (finRule f h.1) s₀ l t =
        observedColumn (finRule f90 hq90) (Finsupp.single r 1) l t := by
    intro t ht
    unfold observedColumn
    have h1 := hag t (-l) (by omega)
    have e1 : ((finRule (mirrorRule f) hg.1)^[t] (reflect s₀)) (-l) =
        ((finRule f h.1)^[t] s₀) l := by
      rw [iterate_finRule_mirrorRule_reflect' f h.1, reflect_apply', neg_neg]
    rw [e1, ← reflect_single, iterate_f90_reflect, reflect_apply', neg_neg] at h1
    exact h1
  have hnot : ¬ DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule f90 hq90) (Finsupp.single r (1 : ZMod 2)) l) := by
    rw [eventuallyPeriodic_observedColumn_f90_iff]
    intro hsym
    have := hsym (r - l)
    rw [show l + (r - l) = r by ring, show l - (r - l) = 2 * l - r by ring] at this
    simp [show r ≠ 2 * l - r by omega] at this
  rintro ⟨P, N, hP, hper⟩
  refine hnot ⟨P, max N (r - l).toNat, hP, fun u hu => ?_⟩
  rw [← hcol (u + P) (by omega), ← hcol u (by omega)]
  exact hper u (by omega)


/-! ## A one-parity anchor in place of a single cell -/

private theorem f90_orbit_succ (P : FiniteConfiguration) (t : ℕ) (i : ℤ) :
    ((finRule f90 hq90)^[t + 1] P) i =
      ((finRule f90 hq90)^[t] P) (i - 1) + ((finRule f90 hq90)^[t] P) (i + 1) := by
  rw [Function.iterate_succ_apply', finRule_apply]
  rfl

/-- Right of the edge `e` of a state, rule `90` reads clear outside the light cone. -/
private theorem f90_orbit_eq_zero_of_far (P : FiniteConfiguration) (e : ℤ)
    (hPr : ∀ i, e < i → P i = 0) (t : ℕ) (i : ℤ) (h : e + t < i) :
    ((finRule f90 hq90)^[t] P) i = 0 := by
  induction t generalizing i with
  | zero => simpa using hPr i (by simpa using h)
  | succ t ih =>
    rw [f90_orbit_succ, ih (i - 1) (by push_cast at h; omega),
      ih (i + 1) (by push_cast at h; omega), add_zero]

/-- The right edge of rule `90`'s orbit of a state with edge `e` reads one at step `t`, with a
clear cell beside it. -/
private theorem f90_orbit_edge (P : FiniteConfiguration) (e : ℤ) (hPr : ∀ i, e < i → P i = 0)
    (h1 : P e = 1) (h0 : P (e - 1) = 0) (t : ℕ) :
    ((finRule f90 hq90)^[t] P) (e + t) = 1 ∧ ((finRule f90 hq90)^[t] P) (e + t - 1) = 0 := by
  induction t with
  | zero => simp [h1, h0]
  | succ t ih =>
    obtain ⟨a1, a2⟩ := ih
    constructor
    · rw [f90_orbit_succ, show e + ((t + 1 : ℕ) : ℤ) - 1 = e + t by push_cast; ring, a1,
        f90_orbit_eq_zero_of_far P e hPr t _ (by push_cast; omega), add_zero]
    · rw [f90_orbit_succ, show e + ((t + 1 : ℕ) : ℤ) - 1 - 1 = e + t - 1 by push_cast; ring, a2,
        f90_orbit_eq_zero_of_far P e hPr t _ (by push_cast; omega), add_zero]

/-- **The edge frame keeps the edge of a one-parity state** ([RuleSpace] §4). At a rule `f` that
agrees with rule `90` off adjacent cells and sends `011` to `0`, take a finite state `P` of one
parity with `P e = 1` and no set cell right of `e`, a finite seed `s₀` that agrees with `P` at every
cell `i ≤ e`, and a frame `y` with `y 0 u = s₀ (e + u)` and
`y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2))` for `u ≥ 1`. If `f 1 (y t 1) (y t 2) = 1` at
every step `t`, then at step `t` the state agrees with the orbit of rule `90` from `P` at every
cell `i ≤ e + t`, and reads `y t (i - e - t)` at every cell `i > e + t`. -/
theorem triangleFrame_agrees_of_oneParity (f : LocalRule) (h : AgreesOffAdjacent f)
    (h011 : f 0 1 1 = 0) (s₀ P : FiniteConfiguration) (e : ℤ) (hP : P.OneParity) (hPe : P e = 1)
    (hPr : ∀ i, e < i → P i = 0) (hs : ∀ i, i ≤ e → s₀ i = P i)
    (y : ℕ → ℕ → ZMod 2) (hy0 : ∀ u, 1 ≤ u → y 0 u = s₀ (e + u))
    (hy : ∀ t u, 1 ≤ u → y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2)))
    (hc : ∀ t, f 1 (y t 1) (y t 2) = 1) (t : ℕ) :
    (∀ i, i ≤ e + t → ((finRule f h.1)^[t] s₀) i = ((finRule f90 hq90)^[t] P) i) ∧
    (∀ i, e + t < i → ((finRule f h.1)^[t] s₀) i = y t (i - e - t).toNat) := by
  have hPm : P (e - 1) = 0 := by
    by_contra hne
    have := hP e (e - 1) (by rw [hPe]; exact one_ne_zero) hne
    rw [sub_sub_cancel] at this
    exact Int.not_even_one this
  induction t with
  | zero =>
    constructor
    · intro i hi
      simp only [Function.iterate_zero, id_eq]
      exact hs i (by simpa using hi)
    · intro i hi
      simp only [Function.iterate_zero, id_eq]
      rw [hy0 _ (by omega)]
      congr 1
      omega
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hf1, hf2⟩ := h.2
    have hpar := oneParity_iterate_finRule_f90 P hP t
    have hstep := OneParity.finRule_eq_f90 f h _ hpar
    have hX : ∀ i, ((finRule f h.1)^[t + 1] s₀) i =
        f (((finRule f h.1)^[t] s₀) (i - 1)) (((finRule f h.1)^[t] s₀) i)
          (((finRule f h.1)^[t] s₀) (i + 1)) := by
      intro i
      rw [Function.iterate_succ_apply', finRule_apply]
    obtain ⟨e1, e2⟩ := f90_orbit_edge P e hPr hPe hPm t
    obtain ⟨e3, e4⟩ := f90_orbit_edge P e hPr hPe hPm (t + 1)
    have hy1 : ((finRule f h.1)^[t] s₀) (e + t + 1) = y t 1 := by
      rw [ih2 _ (by omega)]; congr 1; omega
    have hy2 : ((finRule f h.1)^[t] s₀) (e + t + 2) = y t 2 := by
      rw [ih2 _ (by omega)]; congr 1; omega
    have hs1 : ((finRule f h.1)^[t] s₀) (e + t) = 1 := by rw [ih1 _ le_rfl]; exact e1
    have hs0 : ((finRule f h.1)^[t] s₀) (e + t - 1) = 0 := by
      rw [ih1 _ (by omega)]; exact e2
    have hS : ∀ i, ((finRule f90 hq90)^[t + 1] P) i =
        ((finRule f h.1) ((finRule f90 hq90)^[t] P)) i := by
      intro i
      rw [Function.iterate_succ_apply', ← hstep]
    constructor
    · intro i hi
      by_cases hi1 : i + 1 ≤ e + t
      · rw [hS, hX, finRule_apply, ih1 _ (by omega), ih1 _ (by omega), ih1 _ (by omega)]
      · by_cases hi2 : i = e + t
        · subst hi2
          have e5 : ((finRule f90 hq90)^[t + 1] P) (e + t) = 0 := by
            have := e4
            rwa [show e + ((t + 1 : ℕ) : ℤ) - 1 = e + t by push_cast; ring] at this
          rw [e5, hX, hs1, hs0, hy1]
          rcases zmod2_cases' (y t 1) with hy | hy <;> rw [hy]
          · exact hf2.2.1
          · exact h011
        · obtain rfl : i = e + t + 1 := by omega
          have e6 : ((finRule f90 hq90)^[t + 1] P) (e + t + 1) = 1 := by
            have := e3
            rwa [show e + ((t + 1 : ℕ) : ℤ) = e + t + 1 by push_cast; ring] at this
          rw [e6, hX, show e + (t : ℤ) + 1 - 1 = e + t by ring, hs1, hy1,
            show e + (t : ℤ) + 1 + 1 = e + t + 2 by ring, hy2]
          exact hc t
    · intro i hi
      obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (i - e - ((t + 1 : ℕ) : ℤ)).toNat := ⟨_, rfl⟩
      have hu1 : 1 ≤ u := by omega
      rw [← hu, hy t u hu1, hX, ih2 _ (by omega), ih2 _ (by omega), ih2 _ (by omega)]
      have c1 : (i - 1 - e - (t : ℤ)).toNat = u := by omega
      have c2 : (i - e - (t : ℤ)).toNat = u + 1 := by omega
      have c3 : (i + 1 - e - (t : ℤ)).toNat = u + 2 := by omega
      rw [c1, c2, c3]

/-- Eventual periodicity of two sequences that agree from a step on goes with each other. -/
private theorem eventuallyPeriodic_congr_of_ge {α : Type*} (u v : ℕ → α) (T : ℕ)
    (h : ∀ t, T ≤ t → u t = v t) :
    DrivenColumns.EventuallyPeriodic u ↔ DrivenColumns.EventuallyPeriodic v := by
  have key : ∀ a b : ℕ → α, (∀ t, T ≤ t → a t = b t) →
      DrivenColumns.EventuallyPeriodic a → DrivenColumns.EventuallyPeriodic b := by
    rintro a b hab ⟨P, N, hP, hper⟩
    refine ⟨P, max N T, hP, fun t ht => ?_⟩
    rw [← hab (t + P) (by omega), ← hab t (by omega)]
    exact hper t (by omega)
  exact ⟨key u v h, key v u fun t ht => (h t ht).symm⟩

/-- **A column of a seed with a one-parity anchor and a kept edge frame is eventually periodic
exactly when the anchor is mirror symmetric about the cell** ([RuleSpace] §4 Proposition 4.8 (ii)
and (iii)). Under the hypotheses of `triangleFrame_agrees_of_oneParity`, the column at a cell `c`
is rule `90`'s column from `P` from step `(c - e).toNat` on, and
`eventuallyPeriodic_observedColumn_f90_iff` reads it. -/
theorem eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity (f : LocalRule)
    (h : AgreesOffAdjacent f) (h011 : f 0 1 1 = 0) (s₀ P : FiniteConfiguration) (e : ℤ)
    (hP : P.OneParity) (hPe : P e = 1) (hPr : ∀ i, e < i → P i = 0)
    (hs : ∀ i, i ≤ e → s₀ i = P i) (y : ℕ → ℕ → ZMod 2)
    (hy0 : ∀ u, 1 ≤ u → y 0 u = s₀ (e + u))
    (hy : ∀ t u, 1 ≤ u → y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2)))
    (hc : ∀ t, f 1 (y t 1) (y t 2) = 1) (c : ℤ) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) s₀ c) ↔
      ∀ i, P (c + i) = P (c - i) := by
  have hcol : ∀ t : ℕ, (c - e).toNat ≤ t → observedColumn (finRule f h.1) s₀ c t =
      observedColumn (finRule f90 hq90) P c t := by
    intro t ht
    unfold observedColumn
    exact (triangleFrame_agrees_of_oneParity f h h011 s₀ P e hP hPe hPr hs y hy0 hy hc t).1 c
      (by omega)
  rw [eventuallyPeriodic_congr_of_ge _ _ _ hcol]
  exact eventuallyPeriodic_observedColumn_f90_iff P c

private theorem oneParity_reflect (P : FiniteConfiguration) (hP : P.OneParity) :
    (reflect P).OneParity := by
  intro i j hi hj
  rw [reflect_apply'] at hi hj
  have := hP (-j) (-i) hj hi
  rwa [show -j - -i = i - j by ring] at this

/-- **The mirror of the one-parity anchor** ([RuleSpace] §4 Proposition 4.8 (ii) and (iii)): at a
rule `f` that agrees with rule `90` off adjacent cells and sends `110` to `0`, take a finite state
`P` of one parity with `P e = 1` and no set cell left of `e`, a finite seed `s₀` that agrees with
`P` at every cell `i ≥ e`, and a frame `z` read from `e` leftward, `z 0 u = s₀ (e - u)` and
`z (t + 1) u = f (z t (u + 2)) (z t (u + 1)) (z t u)` for `u ≥ 1`. If `f (z t 2) (z t 1) 1 = 1` at
every step `t`, the column of the seed at every cell `c` is eventually periodic exactly when `P` is
mirror symmetric about `c`. -/
theorem eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror (f : LocalRule)
    (h : AgreesOffAdjacent f) (h110 : f 1 1 0 = 0) (s₀ P : FiniteConfiguration) (e : ℤ)
    (hP : P.OneParity) (hPe : P e = 1) (hPl : ∀ i, i < e → P i = 0)
    (hs : ∀ i, e ≤ i → s₀ i = P i) (z : ℕ → ℕ → ZMod 2)
    (hz0 : ∀ u, 1 ≤ u → z 0 u = s₀ (e - u))
    (hz : ∀ t u, 1 ≤ u → z (t + 1) u = f (z t (u + 2)) (z t (u + 1)) (z t u))
    (hc : ∀ t, f (z t 2) (z t 1) 1 = 1) (c : ℤ) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) s₀ c) ↔
      ∀ i, P (c + i) = P (c - i) := by
  have hg : AgreesOffAdjacent (mirrorRule f) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨h0, h2, h1, h3, h4⟩
  have key := eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity (mirrorRule f) hg
    h110 (reflect s₀) (reflect P) (-e) (oneParity_reflect P hP)
    (by rw [reflect_apply', neg_neg]; exact hPe)
    (fun i hi => by rw [reflect_apply']; exact hPl _ (by omega))
    (fun i hi => by rw [reflect_apply', reflect_apply']; exact hs _ (by omega)) z
    (fun u hu => by rw [hz0 u hu, reflect_apply']; congr 1; ring)
    (fun t u hu => hz t u hu) hc (-c)
  have hcol : observedColumn (finRule f h.1) s₀ c =
      observedColumn (finRule (mirrorRule f) hg.1) (reflect s₀) (-c) := by
    funext t
    unfold observedColumn
    rw [iterate_finRule_mirrorRule_reflect' f h.1, reflect_apply', neg_neg]
  rw [hcol, key]
  have e1 : ∀ i, reflect P (-c + i) = P (c - i) := fun i => by
    rw [reflect_apply']; congr 1; ring
  have e2 : ∀ i, reflect P (-c - i) = P (c + i) := fun i => by
    rw [reflect_apply']; congr 1; ring
  simp only [e1, e2]
  exact ⟨fun H i => (H i).symm, fun H i => (H i).symm⟩

/-! ## The frame as a finite check -/

/-- **One step of the edge frame on its list of cells**: the cell `a` followed by `b` and `c`
becomes `f a b c`, and a cell past the end of the list reads `0`. -/
def triangleFrameStep (f : LocalRule) : List (ZMod 2) → List (ZMod 2)
  | [] => []
  | a :: w => f a (w.getD 0 0) (w.getD 1 0) :: triangleFrameStep f w

/-- The first `n` states of the frame's orbit on lists, from the list `w`. -/
def triangleFrameOrbit (f : LocalRule) : List (ZMod 2) → ℕ → List (List (ZMod 2))
  | _, 0 => []
  | w, n + 1 => w :: triangleFrameOrbit f (triangleFrameStep f w) n

/-- **The frame's finite check**: the first `N + 1` states of the frame's orbit from `w` are closed
under the frame step and each meets the condition `f 1 (y 1) (y 2) = 1` on its first two cells. -/
def TriangleFrameCert (f : LocalRule) (w : List (ZMod 2)) (N : ℕ) : Prop :=
  ∀ v ∈ triangleFrameOrbit f w (N + 1),
    f 1 (v.getD 0 0) (v.getD 1 0) = 1 ∧ triangleFrameStep f v ∈ triangleFrameOrbit f w (N + 1)

private instance (f : LocalRule) (w : List (ZMod 2)) (N : ℕ) : Decidable
    (TriangleFrameCert f w N) := by
  unfold TriangleFrameCert
  infer_instance

/-- A cell of the frame step reads the three cells of the list it sits above. -/
theorem triangleFrameStep_getD (f : LocalRule) (hq : f 0 0 0 = 0) (w : List (ZMod 2)) (j : ℕ) :
    (triangleFrameStep f w).getD j 0 = f (w.getD j 0) (w.getD (j + 1) 0) (w.getD (j + 2) 0) := by
  induction w generalizing j with
  | nil => simp [triangleFrameStep, hq]
  | cons a w ih =>
    cases j with
    | zero => simp [triangleFrameStep]
    | succ j => simpa [triangleFrameStep] using ih j

private theorem iterate_step_mem (f : LocalRule) (w : List (ZMod 2)) (N : ℕ)
    (hcert : TriangleFrameCert f w N) (t : ℕ) :
    (triangleFrameStep f)^[t] w ∈ triangleFrameOrbit f w (N + 1) := by
  induction t with
  | zero => simp [triangleFrameOrbit]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (hcert _ ih).2

/-- **A frame from a certificate**: the list `w` read from cell `1` on, stepped by `f`, is a frame
whose condition holds at every step. -/
theorem exists_triangleFrame_of_cert (f : LocalRule) (hq : f 0 0 0 = 0) (w : List (ZMod 2))
    (N : ℕ) (hcert : TriangleFrameCert f w N) :
    ∃ y : ℕ → ℕ → ZMod 2, (∀ u, 1 ≤ u → y 0 u = w.getD (u - 1) 0) ∧
      (∀ t u, 1 ≤ u → y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2))) ∧
      ∀ t, f 1 (y t 1) (y t 2) = 1 := by
  refine ⟨fun t u => ((triangleFrameStep f)^[t] w).getD (u - 1) 0, fun u _ => rfl,
    fun t u hu => ?_, fun t => ?_⟩
  · simp only
    rw [Function.iterate_succ_apply', triangleFrameStep_getD f hq,
      show u + 1 - 1 = u - 1 + 1 by omega, show u + 2 - 1 = u - 1 + 2 by omega]
  · exact (hcert _ (iterate_step_mem f w N hcert t)).1

/-- The seed with set cells exactly `S`. -/
noncomputable def triangleSeed (S : Finset ℤ) : FiniteConfiguration :=
  Finsupp.indicator S (fun _ _ => 1)

theorem triangleSeed_apply (S : Finset ℤ) (i : ℤ) :
    triangleSeed S i = if i ∈ S then 1 else 0 := by
  unfold triangleSeed
  rw [Finsupp.indicator_apply]
  split_ifs <;> rfl

/-- The cells `1` to `D` of the seed with set cells `S`, as a list read left to right. -/
def triangleSeedCells (S : Finset ℤ) (D : ℕ) : List (ZMod 2) :=
  (List.range D).map fun (j : ℕ) => if ((j : ℤ) + 1) ∈ S then 1 else 0

/-- The cells `r - 1` down to `r - D` of the seed with set cells `S`, as a list read left to
right: the seed read from its cell `r` leftward. -/
def mirrorSeedCells (S : Finset ℤ) (r : ℤ) (D : ℕ) : List (ZMod 2) :=
  (List.range D).map fun (j : ℕ) => if r - ((j : ℤ) + 1) ∈ S then 1 else 0

private theorem getD_map_range (g : ℕ → ZMod 2) (D j : ℕ) :
    ((List.range D).map g).getD j 0 = if j < D then g j else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < D <;> simp [hj]

/-- **A frame at a seed from a certificate**: for a seed with set cells `S` inside `[0, D]`, the
frame `y 0 u = triangleSeed S u` stepped by `f` meets the condition of
`observedColumn_eq_zero_of_triangleFrame` at every step, given the finite check. -/
theorem exists_triangleFrame_seed (f : LocalRule) (hq : f 0 0 0 = 0) (S : Finset ℤ) (D N : ℕ)
    (hS : ∀ i ∈ S, 0 ≤ i ∧ i ≤ D) (hcert : TriangleFrameCert f (triangleSeedCells S D) N) :
    ∃ y : ℕ → ℕ → ZMod 2, (∀ u, 1 ≤ u → y 0 u = triangleSeed S (0 + u)) ∧
      (∀ t u, 1 ≤ u → y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2))) ∧
      ∀ t, f 1 (y t 1) (y t 2) = 1 := by
  obtain ⟨y, hy0, hy, hc⟩ := exists_triangleFrame_of_cert f hq _ N hcert
  refine ⟨y, fun u hu => ?_, hy, hc⟩
  rw [hy0 u hu, triangleSeedCells, getD_map_range, triangleSeed_apply, zero_add]
  by_cases hu' : u - 1 < D
  · have e : ((u - 1 : ℕ) : ℤ) + 1 = u := by omega
    simp [hu', e]
  · have : (u : ℤ) ∉ S := fun hm => by have := (hS _ hm).2; omega
    simp [hu', this]

/-- **A frame at a seed read from its cell `r` leftward, from a certificate**: the frame of the
mirror rule `mirrorRule f` from `triangleSeed S (r - u)`, which is `f (z t (u + 2)) (z t (u + 1))
(z t u)` stepped, meets the condition of the mirror at every step, given the finite check. -/
theorem exists_mirrorFrame_seed (f : LocalRule) (hq : f 0 0 0 = 0) (S : Finset ℤ) (r D N : ℕ)
    (hS : ∀ i ∈ S, 0 ≤ i ∧ i ≤ r) (hrD : r ≤ D)
    (hcert : TriangleFrameCert (mirrorRule f) (mirrorSeedCells S r D) N) :
    ∃ z : ℕ → ℕ → ZMod 2, (∀ u, 1 ≤ u → z 0 u = triangleSeed S (r - u)) ∧
      (∀ t u, 1 ≤ u → z (t + 1) u = f (z t (u + 2)) (z t (u + 1)) (z t u)) ∧
      ∀ t, f (z t 2) (z t 1) 1 = 1 := by
  obtain ⟨z, hz0, hz, hc⟩ := exists_triangleFrame_of_cert (mirrorRule f) hq _ N hcert
  refine ⟨z, fun u hu => ?_, hz, hc⟩
  rw [hz0 u hu, mirrorSeedCells, getD_map_range, triangleSeed_apply]
  by_cases hu' : u - 1 < D
  · have e : (r : ℤ) - ((u - 1 : ℕ) + 1) = r - u := by omega
    simp [hu', e]
  · have : (r : ℤ) - u ∉ S := fun hm => by have := (hS _ hm).1; omega
    simp [hu', this]

private theorem triangleSeed_eq_zero_of_lt {S : Finset ℤ} (hS : ∀ i ∈ S, 0 ≤ i) {i : ℤ}
    (hi : i < 0) : triangleSeed S i = 0 := by
  rw [triangleSeed_apply]
  have : i ∉ S := fun hm => by have := hS i hm; omega
  simp [this]

private theorem triangleSeed_eq_zero_of_gt {S : Finset ℤ} {r : ℤ} (hS : ∀ i ∈ S, i ≤ r) {i : ℤ}
    (hi : r < i) : triangleSeed S i = 0 := by
  rw [triangleSeed_apply]
  have : i ∉ S := fun hm => by have := hS i hm; omega
  simp [this]

private theorem triangleSeed_eq_one {S : Finset ℤ} {i : ℤ} (hi : i ∈ S) :
    triangleSeed S i = 1 := by
  rw [triangleSeed_apply]
  simp [hi]

/-- At the leftmost cell `0` of a seed with set cells `S` inside `[0, D]`, the column is eventually
periodic when the edge frame's finite check holds. -/
theorem eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert (f : LocalRule)
    (h : AgreesOffAdjacent f) (h011 : f 0 1 1 = 0) (S : Finset ℤ) (D N : ℕ)
    (hS : ∀ i ∈ S, 0 ≤ i ∧ i ≤ D) (h0 : 0 ∈ S)
    (hcert : TriangleFrameCert f (triangleSeedCells S D) N) :
    DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) (triangleSeed S) 0) := by
  obtain ⟨y, hy0, hy, hc⟩ := exists_triangleFrame_seed f h.1 S D N hS hcert
  have hz := observedColumn_eq_zero_of_triangleFrame f h h011 (triangleSeed S) 0
    (fun i hi => triangleSeed_eq_zero_of_lt (fun j hj => (hS j hj).1) hi)
    (triangleSeed_eq_one h0) y hy0 hy hc
  exact ⟨1, 1, one_pos, fun u hu => by rw [hz (u + 1) (by omega), hz u hu]⟩

/-- At the leftmost cell `0` of a seed with set cells `S` inside `[0, r]`, `r` among them and
`0 < r`, the column is not eventually periodic when the mirrored edge frame's finite check holds. -/
theorem not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert (f : LocalRule)
    (h : AgreesOffAdjacent f) (h110 : f 1 1 0 = 0) (S : Finset ℤ) (r D N : ℕ)
    (hS : ∀ i ∈ S, 0 ≤ i ∧ i ≤ r) (hrD : r ≤ D) (hr0 : 0 < r) (hr : (r : ℤ) ∈ S)
    (hcert : TriangleFrameCert (mirrorRule f) (mirrorSeedCells S r D) N) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) (triangleSeed S) 0) := by
  obtain ⟨z, hz0, hz, hc⟩ := exists_mirrorFrame_seed f h.1 S r D N hS hrD hcert
  exact not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror f h h110 (triangleSeed S)
    0 r (fun i hi => triangleSeed_eq_zero_of_gt (fun j hj => (hS j hj).2) hi)
    (triangleSeed_eq_one hr) (by exact_mod_cast hr0) z hz0 hz hc

/-- The hypotheses of `observedColumn_eq_zero_of_triangleFrame` hold together, at rule `82` and
the seed with set cells `0` and `3`, whose frame reads `0 0 1` at every step. -/
theorem observedColumn_eq_zero_of_triangleFrame_nonvacuous :
    ∃ (f : LocalRule) (h : AgreesOffAdjacent f) (s₀ : FiniteConfiguration) (l : ℤ)
      (y : ℕ → ℕ → ZMod 2), f 0 1 1 = 0 ∧ (∀ i, i < l → s₀ i = 0) ∧ s₀ l = 1 ∧
      (∀ u, 1 ≤ u → y 0 u = s₀ (l + u)) ∧
      (∀ t u, 1 ≤ u → y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2))) ∧
      (∀ t, f 1 (y t 1) (y t 2) = 1) ∧
      ∀ t, 1 ≤ t → observedColumn (finRule f h.1) s₀ l t = 0 := by
  have hS : ∀ i ∈ ({0, 3} : Finset ℤ), 0 ≤ i ∧ i ≤ (4 : ℕ) := by decide +kernel
  have h0 : (0 : ℤ) ∈ ({0, 3} : Finset ℤ) := by decide +kernel
  obtain ⟨y, hy0, hy, hc⟩ := exists_triangleFrame_seed f82 hq82 {0, 3} 4 16 hS
    (by decide +kernel)
  have h011 : f82 0 1 1 = 0 := by unfold f82; decide
  have hl : ∀ i, i < 0 → triangleSeed {0, 3} i = 0 :=
    fun i hi => triangleSeed_eq_zero_of_lt (fun j hj => (hS j hj).1) hi
  have hl1 := triangleSeed_eq_one h0
  exact ⟨f82, agreesOffAdjacent_f82, triangleSeed {0, 3}, 0, y, h011, hl, hl1, hy0, hy, hc,
    observedColumn_eq_zero_of_triangleFrame f82 agreesOffAdjacent_f82 h011 _ 0 hl hl1 y hy0 hy hc⟩

/-- The hypotheses of `not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror` hold
together, at rule `26` and the seed with set cells `0` and `3`, whose mirrored frame reads `1 0 0`
at step zero and `0 0 1` after. -/
theorem not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror_nonvacuous :
    ∃ (f : LocalRule) (h : AgreesOffAdjacent f) (s₀ : FiniteConfiguration) (l r : ℤ)
      (z : ℕ → ℕ → ZMod 2), f 1 1 0 = 0 ∧ (∀ i, i < l → s₀ i = 0) ∧ s₀ l = 1 ∧
      (∀ i, r < i → s₀ i = 0) ∧ s₀ r = 1 ∧ l < r ∧
      (∀ u, 1 ≤ u → z 0 u = s₀ (r - u)) ∧
      (∀ t u, 1 ≤ u → z (t + 1) u = f (z t (u + 2)) (z t (u + 1)) (z t u)) ∧
      (∀ t, f (z t 2) (z t 1) 1 = 1) ∧
      ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) s₀ l) := by
  have hS : ∀ i ∈ ({0, 3} : Finset ℤ), 0 ≤ i ∧ i ≤ (3 : ℕ) := by decide +kernel
  have h0 : (0 : ℤ) ∈ ({0, 3} : Finset ℤ) := by decide +kernel
  have h3 : ((3 : ℕ) : ℤ) ∈ ({0, 3} : Finset ℤ) := by decide +kernel
  obtain ⟨z, hz0, hz, hc⟩ := exists_mirrorFrame_seed f26 hq26 {0, 3} 3 4 16 hS (by norm_num)
    (by decide +kernel)
  have h110 : f26 1 1 0 = 0 := by unfold f26; decide
  have hr := fun i (hi : ((3 : ℕ) : ℤ) < i) =>
    triangleSeed_eq_zero_of_gt (fun j hj => (hS j hj).2) hi
  exact ⟨f26, agreesOffAdjacent_f26, triangleSeed {0, 3}, 0, 3, z, h110,
    fun i hi => triangleSeed_eq_zero_of_lt (fun j hj => (hS j hj).1) hi,
    triangleSeed_eq_one h0, hr, triangleSeed_eq_one h3, by norm_num, hz0, hz, hc,
    not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror f26 agreesOffAdjacent_f26 h110
      _ 0 3 hr (triangleSeed_eq_one h3) (by norm_num) z hz0 hz hc⟩

/-! ## The instances -/

/-- **Rule `82`: eventually periodic columns**: at table `82`, the column at the leftmost cell `0`
is eventually periodic from each of the 5 seeds with set cells `{0, 1}`, `{0, 3}`, `{0, 1, 3}`,
`{0, 3, 4}`, `{0, 1, 3, 4}`, each decided by the edge frame's finite check ([RuleSpace] §4). -/
theorem eventuallyPeriodic_observedColumn_min_f82_triangle :
    ∀ S ∈ ({{0, 1}, {0, 3}, {0, 1, 3}, {0, 3, 4}, {0, 1, 3, 4}} : Finset (Finset ℤ)),
      (0 ∈ S ∧ ∀ i ∈ S, 0 ≤ i) ∧ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f82 hq82) (triangleSeed S) 0) := by
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  have h011 : f82 0 1 1 = 0 := by unfold f82; decide
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f82
        agreesOffAdjacent_f82 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f82
        agreesOffAdjacent_f82 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f82
        agreesOffAdjacent_f82 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f82
        agreesOffAdjacent_f82 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f82
        agreesOffAdjacent_f82 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩

/-- **Rule `210`: eventually periodic columns**: at table `210`, the column at the leftmost cell `0`
is eventually periodic from each of the 10 seeds with set cells `{0, 1}`, `{0, 1, 2}`, `{0, 3}`,
`{0, 1, 3}`, `{0, 1, 2, 3}`, `{0, 3, 4}`, `{0, 1, 4}`, `{0, 1, 3, 4}`, `{0, 1, 2, 4}`, `{0, 1,
2, 3, 4}`, each decided by the edge frame's finite check ([RuleSpace] §4). -/
theorem eventuallyPeriodic_observedColumn_min_f210_triangle :
    ∀ S ∈ ({{0, 1}, {0, 1, 2}, {0, 3}, {0, 1, 3}, {0, 1, 2, 3}, {0, 3, 4}, {0, 1, 4},
      {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3, 4}} : Finset (Finset ℤ)),
      (0 ∈ S ∧ ∀ i ∈ S, 0 ≤ i) ∧ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f210 hq210) (triangleSeed S) 0) := by
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  have h011 : f210 0 1 1 = 0 := by unfold f210; decide
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      eventuallyPeriodic_observedColumn_zero_of_triangleFrameCert f210
        agreesOffAdjacent_f210 h011 _ 4 16 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)⟩

/-- **Rule `26`: columns not eventually periodic**: at table `26`, the column at the leftmost cell
`0` is not eventually periodic from each of the 5 seeds with set cells `{0, 1}`, `{0, 3}`, `{0,
2, 3}`, `{0, 1, 4}`, `{0, 1, 3, 4}`, each decided by the mirrored edge frame's finite check
([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_min_f26_triangle :
    ∀ S ∈ ({{0, 1}, {0, 3}, {0, 2, 3}, {0, 1, 4}, {0, 1, 3, 4}} : Finset (Finset ℤ)),
      (0 ∈ S ∧ ∀ i ∈ S, 0 ≤ i) ∧ ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f26 hq26) (triangleSeed S) 0) := by
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  have h110 : f26 1 1 0 = 0 := by unfold f26; decide
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f26
        agreesOffAdjacent_f26 h110 _ 1 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f26
        agreesOffAdjacent_f26 h110 _ 3 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f26
        agreesOffAdjacent_f26 h110 _ 3 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f26
        agreesOffAdjacent_f26 h110 _ 4 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f26
        agreesOffAdjacent_f26 h110 _ 4 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩

/-- **Rule `154`: columns not eventually periodic**: at table `154`, the column at the leftmost cell
`0` is not eventually periodic from each of the 10 seeds with set cells `{0, 1}`, `{0, 3}`, `{0,
2, 3}`, `{0, 3, 4}`, `{0, 2, 3, 4}`, `{0, 1, 4}`, `{0, 1, 3, 4}`, `{0, 1, 2}`, `{0, 1, 2, 3}`,
`{0, 1, 2, 3, 4}`, each decided by the mirrored edge frame's finite check ([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_min_f154_triangle :
    ∀ S ∈ ({{0, 1}, {0, 3}, {0, 2, 3}, {0, 3, 4}, {0, 2, 3, 4}, {0, 1, 4}, {0, 1, 3, 4},
      {0, 1, 2}, {0, 1, 2, 3}, {0, 1, 2, 3, 4}} : Finset (Finset ℤ)),
      (0 ∈ S ∧ ∀ i ∈ S, 0 ≤ i) ∧ ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f154 hq154) (triangleSeed S) 0) := by
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  have h110 : f154 1 1 0 = 0 := by unfold f154; decide
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 1 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 3 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 3 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 4 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 4 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 4 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 4 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 2 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 3 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_mirrorFrameCert f154
        agreesOffAdjacent_f154 h110 _ 4 4 16 (by decide +kernel) (by norm_num)
        (by norm_num) (by decide +kernel) (by decide +kernel)⟩

/-! ## The one-parity anchor as a finite check -/

/-- The cells `0` to `D` of the seed with set cells `S`, as a list read left to right. -/
def triangleSeedList (S : Finset ℤ) (D : ℕ) : List (ZMod 2) :=
  (List.range (D + 1)).map fun (j : ℕ) => if (j : ℤ) ∈ S then 1 else 0

/-- The cells `m - 1` down to `0` of the list `M`, as a list read left to right: the list read
leftward from its cell `m`. -/
def listCellsBefore (M : List (ZMod 2)) (m : ℕ) : List (ZMod 2) :=
  (List.range m).map fun (j : ℕ) => M.getD (m - 1 - j) 0

/-- A seed with set cells inside `[0, D]` is the seed that reads its list from cell `0`. -/
theorem triangleSeed_eq_listSeed (S : Finset ℤ) (D : ℕ) (hS : ∀ i ∈ S, 0 ≤ i ∧ i ≤ D) :
    triangleSeed S = listSeed (triangleSeedList S D) := by
  ext x
  rw [triangleSeed_apply, show listSeed (triangleSeedList S D) x =
    ⇑(listSeed (triangleSeedList S D)) x from rfl, coe_listSeed]
  unfold listConfig listVal
  rw [sub_zero]
  by_cases h0 : 0 ≤ x
  · rw [ite_eq_left h0, triangleSeedList, getD_map_range]
    by_cases hx : x.toNat < D + 1
    · rw [ite_eq_left hx, Int.toNat_of_nonneg h0]
    · rw [ite_eq_right hx, ite_eq_right (fun hm => by have := (hS x hm).2; omega)]
  · rw [ite_eq_right h0, ite_eq_right (fun hm => h0 (hS x hm).1)]

/-- **The `k`-th state of a seed is its list simulation**: cell `x` of the `k`-th iterate of the
seed with set cells `S` inside `[0, D]` reads the entry `x + k` of the `k`-th iterate of the list
simulation on the seed's cells. -/
theorem iterate_triangleSeed_apply (f : LocalRule) (hq : f 0 0 0 = 0) (S : Finset ℤ) (D k : ℕ)
    (hS : ∀ i ∈ S, 0 ≤ i ∧ i ≤ D) (x : ℤ) :
    ((finRule f hq)^[k] (triangleSeed S)) x =
      listVal ((simStep f)^[k] (triangleSeedList S D)) (x + k) := by
  rw [triangleSeed_eq_listSeed S D hS]
  have := congrFun (coe_iterate_listSeed f hq (triangleSeedList S D) k) x
  rw [show ((finRule f hq)^[k] (listSeed (triangleSeedList S D))) x =
    ⇑((finRule f hq)^[k] (listSeed (triangleSeedList S D))) x from rfl, this]
  unfold listConfig
  congr 1
  ring

private theorem oneParity_triangleSeed (A : Finset ℤ) (hA : ∀ i ∈ A, ∀ j ∈ A, (i - j) % 2 = 0) :
    (triangleSeed A).OneParity := by
  intro i j hi hj
  rw [triangleSeed_apply] at hi hj
  have hi' : i ∈ A := by by_contra hn; exact hi (by simp [hn])
  have hj' : j ∈ A := by by_contra hn; exact hj (by simp [hn])
  exact even_iff_two_dvd.mpr (Int.dvd_of_emod_eq_zero (hA i hi' j hj'))

/-- **A seed that reaches a one-parity anchor with a kept edge frame, at the observed cell `0`**
([RuleSpace] §4 Proposition 4.8 and Proposition 4.13): at a rule `f` that agrees with rule `90` off
adjacent cells and sends `011` to `0`, take a seed with set cells `S` inside `[0, D]`, and let `M`
be the `k`-th iterate of the list simulation on its cells, so that the state at step `k` reads
`M` from cell `-k`. If the state's cells `i ≤ e` are those of the set `A`, whose cells have one
parity and whose greatest cell `e` lies at or right of `-k`, the finite check holds on the cells of
`M` right of `e`, and `A` is not mirror symmetric about `0`, then the column at `0` is not
eventually periodic. -/
theorem not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert (f : LocalRule)
    (h : AgreesOffAdjacent f) (h011 : f 0 1 1 = 0) (S : Finset ℤ) (D k N : ℕ) (A : Finset ℤ)
    (e : ℤ) (hS : ∀ i ∈ S, 0 ≤ i ∧ i ≤ D) (hA : ∀ i ∈ A, ∀ j ∈ A, (i - j) % 2 = 0)
    (heA : e ∈ A) (hAe : ∀ i ∈ A, i ≤ e) (hAk : ∀ i ∈ A, -(k : ℤ) ≤ i)
    (hagree : ∀ i ∈ Finset.Icc (-(k : ℤ)) e,
      listVal ((simStep f)^[k] (triangleSeedList S D)) (i + k) = if i ∈ A then 1 else 0)
    (hcert : TriangleFrameCert f
      (((simStep f)^[k] (triangleSeedList S D)).drop ((e + k).toNat + 1)) N)
    (hasym : ∃ i ∈ A, -i ∉ A) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) (triangleSeed S) 0) := by
  have hst := iterate_triangleSeed_apply f h.1 S D k hS
  have hP := oneParity_triangleSeed A hA
  have hPe : triangleSeed A e = 1 := triangleSeed_eq_one heA
  have hPr : ∀ i, e < i → triangleSeed A i = 0 := fun i hi => by
    rw [triangleSeed_apply, ite_eq_right (fun hm => by have := hAe i hm; omega)]
  have hs : ∀ i, i ≤ e →
      ((finRule f h.1)^[k] (triangleSeed S)) i = triangleSeed A i := by
    intro i hi
    rw [hst, triangleSeed_apply]
    by_cases hik : -(k : ℤ) ≤ i
    · exact hagree i (Finset.mem_Icc.mpr ⟨hik, hi⟩)
    · rw [listVal_of_neg _ (by omega), ite_eq_right (fun hm => hik (hAk i hm))]
  have hek : 0 ≤ e + k := by have := hAk e heA; omega
  obtain ⟨y, hy0', hy, hc⟩ := exists_triangleFrame_of_cert f h.1 _ N hcert
  have hy0 : ∀ u, 1 ≤ u → y 0 u = ((finRule f h.1)^[k] (triangleSeed S)) (e + u) := by
    intro u hu
    rw [hy0' u hu, hst, List.getD_eq_getElem?_getD, List.getElem?_drop, listVal,
      ite_eq_left (by omega), List.getD_eq_getElem?_getD]
    congr 3
    omega
  have key := eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity f h h011 _
    (triangleSeed A) e hP hPe hPr hs y hy0 hy hc 0
  intro hep
  have hep' : DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1)
      ((finRule f h.1)^[k] (triangleSeed S)) 0) := by
    rw [observedColumn_iterate_add]
    exact (eventuallyPeriodic_add_iff _ k).mpr hep
  obtain ⟨i, hi, hni⟩ := hasym
  have := key.mp hep' i
  rw [zero_add, zero_sub, triangleSeed_apply, triangleSeed_apply] at this
  simp [hi, hni] at this

/-- **The mirror: a seed that reaches a one-parity anchor with a kept edge frame, at the observed
cell `0`** ([RuleSpace] §4 Proposition 4.8 and Proposition 4.13): at a rule `f` that agrees with
rule `90` off adjacent cells and sends `110` to `0`, take a seed with set cells `S` inside
`[0, D]`, and let `M` be the `k`-th iterate of the list simulation on its cells, so that the state
at step `k` reads `M` from cell `-k`. If the state's cells `i ≥ e` are those of the set `A`, whose
cells have one parity and whose least cell is `e`, the finite check holds for the mirror rule on
the cells of `M` left of `e` read leftward, and `A` is not mirror symmetric about `0`, then the
column at `0` is not eventually periodic. -/
theorem not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert (f : LocalRule)
    (h : AgreesOffAdjacent f) (h110 : f 1 1 0 = 0) (S : Finset ℤ) (D k N : ℕ) (A : Finset ℤ)
    (e : ℤ) (hS : ∀ i ∈ S, 0 ≤ i ∧ i ≤ D) (hA : ∀ i ∈ A, ∀ j ∈ A, (i - j) % 2 = 0)
    (heA : e ∈ A) (hAe : ∀ i ∈ A, e ≤ i)
    (hAk : ∀ i ∈ A, i + k < ((simStep f)^[k] (triangleSeedList S D)).length)
    (hagree : ∀ i ∈ Finset.Ico e
        (((simStep f)^[k] (triangleSeedList S D)).length - (k : ℤ)),
      listVal ((simStep f)^[k] (triangleSeedList S D)) (i + k) = if i ∈ A then 1 else 0)
    (hcert : TriangleFrameCert (mirrorRule f)
      (listCellsBefore ((simStep f)^[k] (triangleSeedList S D)) (e + k).toNat) N)
    (hasym : ∃ i ∈ A, -i ∉ A) :
    ¬ DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) (triangleSeed S) 0) := by
  have hg : AgreesOffAdjacent (mirrorRule f) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    exact ⟨h0, h2, h1, h3, h4⟩
  have hst := iterate_triangleSeed_apply f h.1 S D k hS
  have hP := oneParity_triangleSeed A hA
  have hPe : triangleSeed A e = 1 := triangleSeed_eq_one heA
  have hPl : ∀ i, i < e → triangleSeed A i = 0 := fun i hi => by
    rw [triangleSeed_apply, ite_eq_right (fun hm => by have := hAe i hm; omega)]
  have hek : 0 ≤ e + k := by
    by_contra hneg
    have h1 := hagree e (Finset.mem_Ico.mpr ⟨le_rfl, by have := hAk e heA; omega⟩)
    rw [listVal_of_neg _ (by omega), ite_eq_left heA] at h1
    exact zero_ne_one h1
  have hs : ∀ i, e ≤ i →
      ((finRule f h.1)^[k] (triangleSeed S)) i = triangleSeed A i := by
    intro i hi
    rw [hst, triangleSeed_apply]
    by_cases hik : i < ((simStep f)^[k] (triangleSeedList S D)).length - (k : ℤ)
    · exact hagree i (Finset.mem_Ico.mpr ⟨hi, hik⟩)
    · rw [listVal_of_ge _ (by omega), ite_eq_right (fun hm => hik (by have := hAk i hm; omega))]
  obtain ⟨z, hz0', hz, hc⟩ := exists_triangleFrame_of_cert (mirrorRule f) hg.1 _ N hcert
  have hz0 : ∀ u, 1 ≤ u → z 0 u = ((finRule f h.1)^[k] (triangleSeed S)) (e - u) := by
    intro u hu
    rw [hz0' u hu, hst, listCellsBefore, getD_map_range, listVal]
    by_cases hum : u - 1 < (e + k).toNat
    · rw [ite_eq_left hum, ite_eq_left (by omega)]
      congr 2
      omega
    · rw [ite_eq_right hum, ite_eq_right (by omega)]
  have key := eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror f h h110 _
    (triangleSeed A) e hP hPe hPl hs z hz0 hz hc 0
  intro hep
  have hep' : DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1)
      ((finRule f h.1)^[k] (triangleSeed S)) 0) := by
    rw [observedColumn_iterate_add]
    exact (eventuallyPeriodic_add_iff _ k).mpr hep
  obtain ⟨i, hi, hni⟩ := hasym
  have := key.mp hep' i
  rw [zero_add, zero_sub, triangleSeed_apply, triangleSeed_apply] at this
  simp [hi, hni] at this

/-- The hypotheses of `eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity` hold
together, at rule `82`, the seed with set cells `0`, `2` and `3`, and the anchor with set cells `0`
and `2`, whose edge is `2` and whose frame reads `1` at every step. -/
theorem eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_nonvacuous :
    ∃ (f : LocalRule) (h : AgreesOffAdjacent f) (s₀ P : FiniteConfiguration) (e : ℤ)
      (y : ℕ → ℕ → ZMod 2), f = f82 ∧ s₀ = triangleSeed {0, 2, 3} ∧ P = triangleSeed {0, 2} ∧
      e = 2 ∧ f 0 1 1 = 0 ∧ P.OneParity ∧ P e = 1 ∧ (∀ i, e < i → P i = 0) ∧
      (∀ i, i ≤ e → s₀ i = P i) ∧ (∀ u, 1 ≤ u → y 0 u = s₀ (e + u)) ∧
      (∀ t u, 1 ≤ u → y (t + 1) u = f (y t u) (y t (u + 1)) (y t (u + 2))) ∧
      (∀ t, f 1 (y t 1) (y t 2) = 1) ∧
      ∀ c, DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) s₀ c) ↔
        ∀ i, P (c + i) = P (c - i) := by
  have h011 : f82 0 1 1 = 0 := by unfold f82; decide
  have hP : (triangleSeed ({0, 2} : Finset ℤ)).OneParity :=
    oneParity_triangleSeed _ (by decide +kernel)
  have hPe : triangleSeed ({0, 2} : Finset ℤ) 2 = 1 := triangleSeed_eq_one (by decide +kernel)
  have hPr : ∀ i, (2 : ℤ) < i → triangleSeed ({0, 2} : Finset ℤ) i = 0 := fun i hi => by
    rw [triangleSeed_apply, ite_eq_right]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hs : ∀ i, i ≤ (2 : ℤ) →
      triangleSeed ({0, 2, 3} : Finset ℤ) i = triangleSeed ({0, 2} : Finset ℤ) i := by
    intro i hi
    rw [triangleSeed_apply, triangleSeed_apply]
    have hiff : i ∈ ({0, 2, 3} : Finset ℤ) ↔ i ∈ ({0, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simp only [hiff]
  obtain ⟨y, hy0', hy, hc⟩ := exists_triangleFrame_of_cert f82 hq82 [1] 8 (by decide +kernel)
  have hy0 : ∀ u, 1 ≤ u → y 0 u = triangleSeed ({0, 2, 3} : Finset ℤ) (2 + u) := by
    intro u hu
    rw [hy0' u hu, triangleSeed_apply]
    by_cases h1 : u = 1
    · subst h1
      decide +kernel
    · have hn : ¬ ((2 : ℤ) + u ∈ ({0, 2, 3} : Finset ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      obtain ⟨v, rfl⟩ : ∃ v, u = v + 2 := ⟨u - 2, by omega⟩
      rw [ite_eq_right hn]
      simp [List.getD_eq_getElem?_getD]
  exact ⟨f82, agreesOffAdjacent_f82, triangleSeed {0, 2, 3}, triangleSeed {0, 2}, 2, y, rfl, rfl,
    rfl, rfl, h011, hP, hPe, hPr, hs, hy0, hy, hc,
    eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity f82 agreesOffAdjacent_f82
      h011 _ _ 2 hP hPe hPr hs y hy0 hy hc⟩

/-- The hypotheses of `eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror`
hold together, at rule `26`, the seed with set cells `0`, `1` and `3`, and the anchor with set cells
`1` and `3`, whose edge is `1` and whose mirrored frame reads `1` at every step. -/
theorem eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror_nonvacuous :
    ∃ (f : LocalRule) (h : AgreesOffAdjacent f) (s₀ P : FiniteConfiguration) (e : ℤ)
      (z : ℕ → ℕ → ZMod 2), f = f26 ∧ s₀ = triangleSeed {0, 1, 3} ∧ P = triangleSeed {1, 3} ∧
      e = 1 ∧ f 1 1 0 = 0 ∧ P.OneParity ∧ P e = 1 ∧ (∀ i, i < e → P i = 0) ∧
      (∀ i, e ≤ i → s₀ i = P i) ∧ (∀ u, 1 ≤ u → z 0 u = s₀ (e - u)) ∧
      (∀ t u, 1 ≤ u → z (t + 1) u = f (z t (u + 2)) (z t (u + 1)) (z t u)) ∧
      (∀ t, f (z t 2) (z t 1) 1 = 1) ∧
      ∀ c, DrivenColumns.EventuallyPeriodic (observedColumn (finRule f h.1) s₀ c) ↔
        ∀ i, P (c + i) = P (c - i) := by
  have h110 : f26 1 1 0 = 0 := by unfold f26; decide
  have hP : (triangleSeed ({1, 3} : Finset ℤ)).OneParity :=
    oneParity_triangleSeed _ (by decide +kernel)
  have hPe : triangleSeed ({1, 3} : Finset ℤ) 1 = 1 := triangleSeed_eq_one (by decide +kernel)
  have hPl : ∀ i, i < (1 : ℤ) → triangleSeed ({1, 3} : Finset ℤ) i = 0 := fun i hi => by
    rw [triangleSeed_apply, ite_eq_right]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hs : ∀ i, (1 : ℤ) ≤ i →
      triangleSeed ({0, 1, 3} : Finset ℤ) i = triangleSeed ({1, 3} : Finset ℤ) i := by
    intro i hi
    rw [triangleSeed_apply, triangleSeed_apply]
    have hiff : i ∈ ({0, 1, 3} : Finset ℤ) ↔ i ∈ ({1, 3} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simp only [hiff]
  obtain ⟨z, hz0', hz, hc⟩ := exists_triangleFrame_of_cert (mirrorRule f26)
    agreesOffAdjacent_f26.1 [1] 8 (by decide +kernel)
  have hz0 : ∀ u, 1 ≤ u → z 0 u = triangleSeed ({0, 1, 3} : Finset ℤ) (1 - u) := by
    intro u hu
    rw [hz0' u hu, triangleSeed_apply]
    by_cases h1 : u = 1
    · subst h1
      decide +kernel
    · have hn : ¬ ((1 : ℤ) - u ∈ ({0, 1, 3} : Finset ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      obtain ⟨v, rfl⟩ : ∃ v, u = v + 2 := ⟨u - 2, by omega⟩
      rw [ite_eq_right hn]
      simp [List.getD_eq_getElem?_getD]
  exact ⟨f26, agreesOffAdjacent_f26, triangleSeed {0, 1, 3}, triangleSeed {1, 3}, 1, z, rfl, rfl,
    rfl, rfl, h110, hP, hPe, hPl, hs, hz0, hz, hc,
    eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror f26
      agreesOffAdjacent_f26 h110 _ _ 1 hP hPe hPl hs z hz0 hz hc⟩

/-- **Rule `82`: columns not eventually periodic from a one-parity anchor**: at table `82`, the
column at the leftmost cell `0` is not eventually periodic from each of the 7 seeds with set cells
`{0, 1, 2}`, `{0, 2, 3}`, `{0, 1, 2, 3}`, `{0, 2, 3, 4}`, `{0, 1, 4}`, `{0, 1, 2, 4}`, `{0, 1, 2,
3, 4}`, each decided by the edge frame's finite check from a one-parity anchor of the state after
at most two steps, which is not mirror symmetric about `0` ([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_min_f82_parityAnchor :
    ∀ S ∈ ({{0, 1, 2}, {0, 2, 3}, {0, 1, 2, 3}, {0, 2, 3, 4}, {0, 1, 4}, {0, 1, 2, 4}, {0, 1, 2,
      3, 4}} : Finset (Finset ℤ)),
      (0 ∈ S ∧ ∀ i ∈ S, 0 ≤ i) ∧ ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f82 hq82) (triangleSeed S) 0) := by
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  have h011 : f82 0 1 1 = 0 := by unfold f82; decide
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f82 agreesOffAdjacent_f82 h011 _ 4 1 8 ({-1} : Finset ℤ) (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f82 agreesOffAdjacent_f82 h011 _ 4 0 8 ({0, 2} : Finset ℤ) (2)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f82 agreesOffAdjacent_f82 h011 _ 4 1 8 ({-1, 3} : Finset ℤ) (3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f82 agreesOffAdjacent_f82 h011 _ 4 1 8 ({-1} : Finset ℤ) (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f82 agreesOffAdjacent_f82 h011 _ 4 2 8 ({-2} : Finset ℤ) (-2)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f82 agreesOffAdjacent_f82 h011 _ 4 1 8 ({-1} : Finset ℤ) (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f82 agreesOffAdjacent_f82 h011 _ 4 1 8 ({-1} : Finset ℤ) (-1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- **Rule `210`: columns not eventually periodic from a one-parity anchor**: at table `210`, the
column at the leftmost cell `0` is not eventually periodic from each of the 2 seeds with set cells
`{0, 2, 3}`, `{0, 2, 3, 4}`, each decided by the edge frame's finite check from a one-parity
anchor of the state after at most two steps, which is not mirror symmetric about `0` ([RuleSpace]
§4). -/
theorem not_eventuallyPeriodic_observedColumn_min_f210_parityAnchor :
    ∀ S ∈ ({{0, 2, 3}, {0, 2, 3, 4}} : Finset (Finset ℤ)),
      (0 ∈ S ∧ ∀ i ∈ S, 0 ≤ i) ∧ ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f210 hq210) (triangleSeed S) 0) := by
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  have h011 : f210 0 1 1 = 0 := by unfold f210; decide
  rcases hS with rfl | rfl
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f210 agreesOffAdjacent_f210 h011 _ 4 0 8 ({0, 2} : Finset ℤ) (2)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorCert
        f210 agreesOffAdjacent_f210 h011 _ 4 0 8 ({0, 2} : Finset ℤ) (2)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- **Rule `26`: columns not eventually periodic from a one-parity anchor**: at table `26`, the
column at the leftmost cell `0` is not eventually periodic from each of the 7 seeds with set cells
`{0, 1, 2}`, `{0, 1, 3}`, `{0, 1, 2, 3}`, `{0, 3, 4}`, `{0, 2, 3, 4}`, `{0, 1, 2, 4}`, `{0, 1, 2,
3, 4}`, each decided by the mirrored edge frame's finite check from a one-parity anchor of the
state after at most two steps, which is not mirror symmetric about `0` ([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_min_f26_parityAnchor :
    ∀ S ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}, {0, 3, 4}, {0, 2, 3, 4}, {0, 1, 2, 4}, {0, 1, 2,
      3, 4}} : Finset (Finset ℤ)),
      (0 ∈ S ∧ ∀ i ∈ S, 0 ≤ i) ∧ ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f26 hq26) (triangleSeed S) 0) := by
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  have h110 : f26 1 1 0 = 0 := by unfold f26; decide
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f26 agreesOffAdjacent_f26 h110 _ 4 1 8 ({3} : Finset ℤ) (3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f26 agreesOffAdjacent_f26 h110 _ 4 0 8 ({1, 3} : Finset ℤ) (1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f26 agreesOffAdjacent_f26 h110 _ 4 1 8 ({0, 4} : Finset ℤ) (0)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f26 agreesOffAdjacent_f26 h110 _ 4 2 8 ({6} : Finset ℤ) (6)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f26 agreesOffAdjacent_f26 h110 _ 4 1 8 ({5} : Finset ℤ) (5)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f26 agreesOffAdjacent_f26 h110 _ 4 1 8 ({5} : Finset ℤ) (5)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f26 agreesOffAdjacent_f26 h110 _ 4 1 8 ({5} : Finset ℤ) (5)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- **Rule `154`: columns not eventually periodic from a one-parity anchor**: at table `154`, the
column at the leftmost cell `0` is not eventually periodic from each of the 2 seeds with set cells
`{0, 1, 3}`, `{0, 1, 2, 4}`, each decided by the mirrored edge frame's finite check from a
one-parity anchor of the state after at most two steps, which is not mirror symmetric about `0`
([RuleSpace] §4). -/
theorem not_eventuallyPeriodic_observedColumn_min_f154_parityAnchor :
    ∀ S ∈ ({{0, 1, 3}, {0, 1, 2, 4}} : Finset (Finset ℤ)),
      (0 ∈ S ∧ ∀ i ∈ S, 0 ≤ i) ∧ ¬ DrivenColumns.EventuallyPeriodic
        (observedColumn (finRule f154 hq154) (triangleSeed S) 0) := by
  intro S hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hS
  have h110 : f154 1 1 0 = 0 := by unfold f154; decide
  rcases hS with rfl | rfl
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f154 agreesOffAdjacent_f154 h110 _ 4 0 8 ({1, 3} : Finset ℤ) (1)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel,
      not_eventuallyPeriodic_observedColumn_zero_of_parityAnchorMirrorCert
        f154 agreesOffAdjacent_f154 h110 _ 4 0 8 ({2, 4} : Finset ℤ) (2)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ## The condition is load-bearing -/

/-- **The frame's condition fails at the seed with set cells `0` and `2` at rule `82`**: the cells
`0 1` of its frame already break `f 1 (y 0 1) (y 0 2) = 1` at step zero. -/
theorem not_triangleFrameCert_f82_zero_two :
    ¬ TriangleFrameCert f82 (triangleSeedCells {0, 2} 4) 16 := by
  decide +kernel

/-- **Where the condition fails the column is not clear**: at rule `82` from the seed with set
cells `0` and `2`, the column at `0` reads `1` at step two. -/
theorem observedColumn_f82_zero_two_ne_zero :
    observedColumn (finRule f82 hq82) (triangleSeed {0, 2}) 0 2 ≠ 0 := by
  have h3 : ¬ ((1 : ZMod 2) + 1 + 1 = 0) := by decide
  simp [observedColumn, Function.iterate_succ_apply', finRule_apply, triangleSeed_apply, f82, h3]

end ECA

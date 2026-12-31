module

public import Batteries.Tactic.OpenPrivate
public import ECA.Rule22Parity
import all ECA.Rule22Parity
public import ECA.ReproductionArrival
public import ECA.NeverCreated
public import ECA.Growth

/-!
# Which starts of one parity come to reproduce a pattern, at rule `22`
([RuleSpace] §5 Proposition 5.61)

From a finite configuration of one parity some iterate of rule `22` is a reproduced pattern exactly
when the diameter is `1` modulo `4`, the orbit at even times being read by rule `146`. At the ends
of any finite configuration, of one parity or not, the cell next to the end cell alternates from
step to step, which fixes what the ends of a start reaching a reproduced pattern of one parity
read. Eleven words of length six, read at the left end, are closed under one step and never of one
parity.

## Main results

* `exists_reproduces_iterate_f22_iff_of_oneParity` — from a start of one parity some iterate is
  reproduced exactly when the diameter is `1` modulo `4`.
* `ends_of_reproduces_iterate_f22` — a start with a reproduced iterate of one parity has diameter
  `1` modulo `4` and clear cells next to both ends, or diameter `3` modulo `4` and set ones.
* `not_oneParity_iterate_f22_of_reads` — a start whose leftmost cells read one of eleven words has
  no iterate of one parity.
-/

open private reduction_ne_zero two_mul_diam_reduction_le from ECA.Rule22Parity

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## Translation -/

private theorem r22_translate_apply (c y : ℤ) (s : FiniteConfiguration) :
    translate c s y = s (y - c) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective c) s (y - c)
  rwa [sub_add_cancel] at h

private theorem iterate_f22_translate (c : ℤ) (s : FiniteConfiguration) (t : ℕ) :
    (finRule f22 hq22)^[t] (translate c s) = translate c ((finRule f22 hq22)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, finRule_translate]

/-! ## The starts of one parity -/

private theorem diam_eq_of_ends {s : FiniteConfiguration} {a b : ℤ} (ha : s a ≠ 0)
    (hlo : ∀ i, i < a → s i = 0) (hb : s b ≠ 0) (hhi : ∀ i, b < i → s i = 0) :
    diam s = (b - a).toNat + 1 := by
  have hne : s.support.Nonempty := ⟨a, Finsupp.mem_support_iff.mpr ha⟩
  have hmin : s.support.min' hne = a := by
    rw [Finset.min'_eq_iff]
    refine ⟨Finsupp.mem_support_iff.mpr ha, fun x hx => ?_⟩
    by_contra h
    exact Finsupp.mem_support_iff.mp hx (hlo x (by omega))
  have hmax : s.support.max' hne = b := by
    rw [Finset.max'_eq_iff]
    refine ⟨Finsupp.mem_support_iff.mpr hb, fun x hx => ?_⟩
    by_contra h
    exact Finsupp.mem_support_iff.mp hx (hhi x (by omega))
  unfold diam
  rw [dite_eq_left hne, hmin, hmax]

/-- On the even cells the diameter is twice the reduction's less one. -/
private theorem diam_add_one_eq_two_mul_diam_reduction {s : FiniteConfiguration}
    (hs : ∀ j, Odd j → s j = 0) (hne : s ≠ 0) : diam s + 1 = 2 * diam (reduction s) := by
  have hsne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  have ha : s (s.support.min' hsne) ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsne)
  have hb : s (s.support.max' hsne) ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsne)
  have hd : diam s = (s.support.max' hsne - s.support.min' hsne).toNat + 1 := by
    simp only [diam, hsne, ↓reduceDIte]
  have hab := Finset.min'_le_max' s.support hsne
  have hae : s.support.min' hsne % 2 = 0 := by
    by_contra h
    exact ha (hs _ (Int.odd_iff.mpr (by omega)))
  have hbe : s.support.max' hsne % 2 = 0 := by
    by_contra h
    exact hb (hs _ (Int.odd_iff.mpr (by omega)))
  have h1 := le_diam_of_cells (s := reduction s) (a := s.support.min' hsne / 2)
    (b := s.support.max' hsne / 2)
    (by rwa [reduction_apply, show 2 * (s.support.min' hsne / 2) = s.support.min' hsne by omega])
    (by rwa [reduction_apply, show 2 * (s.support.max' hsne / 2) = s.support.max' hsne by omega])
  have h2 := two_mul_diam_reduction_le hs hne
  omega

/-- On the even cells rule `22` reproduces a state exactly when rule `146` reproduces its
reduction. -/
private theorem reproduces_f22_iff_reduction {s : FiniteConfiguration}
    (hs : ∀ j, Odd j → s j = 0) :
    Reproduces (finRule f22 hq22) s ↔ Reproduces (finRule f146 hq146) (reduction s) := by
  refine ⟨Reproduces.reduction_f146 hs, fun h => ?_⟩
  have heven : ∀ i, s i ≠ 0 → i % 2 = 0 := by
    intro i hi
    by_contra hc
    exact hi (hs _ (Int.odd_iff.mpr (by omega)))
  have hpar : OneParity s := by
    intro i j hi hj
    have := heven i hi
    have := heven j hj
    rw [Int.even_iff]
    omega
  obtain ⟨hne, hone⟩ := (reproduces_iff_oneParity_f146 _).1 h
  refine (reproduces_f22_iff_supportInCoset_of_oneParity hpar).2 ⟨fun h0 => hne ?_, ?_⟩
  · ext y
    rw [reduction_apply, h0]
    rfl
  · intro i j hi hj
    have hi2 := heven i hi
    have hj2 := heven j hj
    have h3 := hone (i / 2) (j / 2)
      (by rwa [reduction_apply, show 2 * (i / 2) = i by omega])
      (by rwa [reduction_apply, show 2 * (j / 2) = j by omega])
    rw [Int.even_iff] at h3
    omega

private theorem exists_reproduces_iterate_f22_iff_of_even {z : FiniteConfiguration}
    (hz : ∀ j, Odd j → z j = 0) (hne : z ≠ 0) :
    (∃ t, Reproduces (finRule f22 hq22) ((finRule f22 hq22)^[t] z)) ↔
      FiniteConfiguration.diam z % 4 = 1 := by
  have hd := diam_add_one_eq_two_mul_diam_reduction hz hne
  have hodd : Odd (diam (reduction z)) ↔ diam z % 4 = 1 := by
    rw [Nat.odd_iff]
    omega
  have key : ∀ u, Reproduces (finRule f22 hq22) ((finRule f22 hq22)^[2 * u] z) ↔
      Reproduces (finRule f146 hq146) ((finRule f146 hq146)^[u] (reduction z)) := by
    intro u
    obtain ⟨h1, h2⟩ := finRule_f22_iterate_two_mul_reduction z hz u
    rw [reproduces_f22_iff_reduction h1, h2]
  rw [← hodd, ← exists_reproduces_iterate_f146_iff]
  constructor
  · rintro ⟨t, ht⟩
    rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
    · exact ⟨u, (key u).1 ht⟩
    · refine ⟨u + 1, (key (u + 1)).1 ?_⟩
      have h := Reproduces.step f22 hq22 ht
      rwa [← Function.iterate_succ_apply' (finRule f22 hq22),
        show (2 * u + 1).succ = 2 * (u + 1) by omega] at h
  · rintro ⟨u, hu⟩
    exact ⟨2 * u, (key u).2 hu⟩

/-- **From a finite configuration of one parity some iterate of rule `22` is a reproduced pattern
exactly when the diameter is `1` modulo `4`** ([RuleSpace] §5 Proposition 5.61). -/
theorem exists_reproduces_iterate_f22_iff_of_oneParity {z : FiniteConfiguration}
    (hz : OneParity z) :
    (∃ t, Reproduces (finRule f22 hq22) ((finRule f22 hq22)^[t] z)) ↔
      FiniteConfiguration.diam z % 4 = 1 := by
  by_cases hne : z = 0
  · subst hne
    constructor
    · rintro ⟨t, ht⟩
      exact absurd (Function.iterate_fixed (finRule_zero' f22 hq22) t) ht.1
    · intro h
      simp [diam] at h
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hne
  have ha' : z a ≠ 0 := by simpa using ha
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = -a := ⟨_, rfl⟩
  have hy : ∀ j, Odd j → translate c z j = 0 := by
    intro j hj
    by_contra h
    rw [r22_translate_apply] at h
    have h2 := hz _ _ h ha'
    rw [Int.even_iff] at h2
    rw [Int.odd_iff] at hj
    omega
  have hyne : translate c z ≠ 0 := by
    intro h0
    apply ha'
    have := congrArg (fun s => s (a + c)) h0
    simpa [r22_translate_apply] using this
  have hback : translate (-c) (translate c z) = z := by
    ext i
    rw [r22_translate_apply, r22_translate_apply]
    congr 1
    ring
  rw [← diam_translate c z, ← exists_reproduces_iterate_f22_iff_of_even hy hyne]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [iterate_f22_translate]
    exact Reproduces.translate f22 hq22 ht c
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h := Reproduces.translate f22 hq22 ht (-c)
    rwa [← iterate_f22_translate, hback] at h

/-! ## The ends -/

/-- One step at both ends: each end moves out by one, and the cell next to it is set exactly when
the cell next to the old end was clear. -/
private theorem ends_step {s : FiniteConfiguration} {a b : ℤ} (ha : s a ≠ 0)
    (hlo : ∀ i, i < a → s i = 0) (hb : s b ≠ 0) (hhi : ∀ i, b < i → s i = 0) :
    finRule f22 hq22 s (a - 1) ≠ 0 ∧ (∀ i, i < a - 1 → finRule f22 hq22 s i = 0) ∧
      finRule f22 hq22 s (b + 1) ≠ 0 ∧ (∀ i, b + 1 < i → finRule f22 hq22 s i = 0) ∧
      (finRule f22 hq22 s (a - 1 + 1) ≠ 0 ↔ s (a + 1) = 0) ∧
      (finRule f22 hq22 s (b + 1 - 1) ≠ 0 ↔ s (b - 1) = 0) := by
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have ha1 := one _ ha
  have hb1 := one _ hb
  refine ⟨?_, fun i hi => ?_, ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [finRule_apply, hlo (a - 1 - 1) (by omega), hlo (a - 1) (by omega),
      show a - 1 + 1 = a by ring, ha1]
    decide
  · rw [finRule_apply, hlo (i - 1) (by omega), hlo i (by omega), hlo (i + 1) (by omega)]
    decide
  · rw [finRule_apply, show b + 1 - 1 = b by ring, hhi (b + 1) (by omega),
      hhi (b + 1 + 1) (by omega), hb1]
    decide
  · rw [finRule_apply, hhi (i - 1) (by omega), hhi i (by omega), hhi (i + 1) (by omega)]
    decide
  · rw [show a - 1 + 1 = a by ring, finRule_apply, hlo (a - 1) (by omega), ha1]
    generalize s (a + 1) = x
    revert x
    decide
  · rw [show b + 1 - 1 = b by ring, finRule_apply, hhi (b + 1) (by omega), hb1]
    generalize s (b - 1) = x
    revert x
    decide

private theorem not_iff_iff_not (P Q : Prop) : ¬ (P ↔ Q) ↔ (P ↔ ¬ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem ends_iterate {z : FiniteConfiguration} {a b : ℤ} (ha : z a ≠ 0)
    (hlo : ∀ i, i < a → z i = 0) (hb : z b ≠ 0) (hhi : ∀ i, b < i → z i = 0) (t : ℕ) :
    (finRule f22 hq22)^[t] z (a - t) ≠ 0 ∧
      (∀ i, i < a - t → (finRule f22 hq22)^[t] z i = 0) ∧
      (finRule f22 hq22)^[t] z (b + t) ≠ 0 ∧
      (∀ i, b + t < i → (finRule f22 hq22)^[t] z i = 0) ∧
      ((finRule f22 hq22)^[t] z (a - t + 1) ≠ 0 ↔ (z (a + 1) ≠ 0 ↔ t % 2 = 0)) ∧
      ((finRule f22 hq22)^[t] z (b + t - 1) ≠ 0 ↔ (z (b - 1) ≠ 0 ↔ t % 2 = 0)) := by
  induction t with
  | zero => simpa using ⟨ha, hlo, hb, hhi⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have h := ends_step h1 h2 h3 h4
    rw [← Function.iterate_succ_apply' (finRule f22 hq22)] at h
    have ea : a - (t : ℤ) - 1 = a - ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    have eb : b + (t : ℤ) + 1 = b + ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [ea, eb] at h
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h
    refine ⟨k1, k2, k3, k4, ?_, ?_⟩
    · have ht : (t + 1) % 2 = 0 ↔ ¬ t % 2 = 0 := by omega
      rw [k5, (not_ne_iff.symm : _ = (0 : ZMod 2) ↔ _), h5, ht]
      exact not_iff_iff_not _ _
    · have ht : (t + 1) % 2 = 0 ↔ ¬ t % 2 = 0 := by omega
      rw [k6, (not_ne_iff.symm : _ = (0 : ZMod 2) ↔ _), h6, ht]
      exact not_iff_iff_not _ _

/-- **The ends of a start reaching a reproduced pattern of one parity at rule `22`**: the diameter
is `1` modulo `4` and the cells next to both end cells are clear, or it is `3` modulo `4` and both
are set ([RuleSpace] §5 Proposition 5.61). -/
theorem ends_of_reproduces_iterate_f22 (z : FiniteConfiguration) (a b : ℤ)
    (ha : z a ≠ 0) (hlo : ∀ i, i < a → z i = 0) (hb : z b ≠ 0) (hhi : ∀ i, b < i → z i = 0)
    (h : ∃ t, OneParity ((finRule f22 hq22)^[t] z) ∧
      Reproduces (finRule f22 hq22) ((finRule f22 hq22)^[t] z)) :
    (FiniteConfiguration.diam z % 4 = 1 ∧ z (a + 1) = 0 ∧ z (b - 1) = 0) ∨
      (FiniteConfiguration.diam z % 4 = 3 ∧ z (a + 1) ≠ 0 ∧ z (b - 1) ≠ 0) := by
  obtain ⟨t, hpar, hrep⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ends_iterate ha hlo hb hhi t
  have hab : a ≤ b := by
    by_contra hc
    exact ha (hhi a (by omega))
  have hd := (exists_reproduces_iterate_f22_iff_of_oneParity hpar).1 ⟨0, hrep⟩
  rw [diam_eq_of_ends h1 h2 h3 h4] at hd
  rw [diam_eq_of_ends ha hlo hb hhi]
  have n1 : (finRule f22 hq22)^[t] z (a - t + 1) = 0 := by
    by_contra hc
    have := hpar _ _ hc h1
    rw [Int.even_iff] at this
    omega
  have n2 : (finRule f22 hq22)^[t] z (b + t - 1) = 0 := by
    by_contra hc
    have := hpar _ _ hc h3
    rw [Int.even_iff] at this
    omega
  rw [n1] at h5
  rw [n2] at h6
  simp only [ne_eq, not_true_eq_false, false_iff] at h5 h6
  by_cases ht : t % 2 = 0
  · simp only [ht, iff_true, not_not] at h5 h6
    exact Or.inl ⟨by omega, h5, h6⟩
  · simp only [ht, iff_false, not_not] at h5 h6
    exact Or.inr ⟨by omega, h5, h6⟩

/-! ## Eleven left ends -/

/-- The eleven words of length six read at a left end. -/
private def leftWords : List (List (ZMod 2)) :=
  [[1, 1, 0, 1, 0, 0], [1, 1, 1, 1, 0, 0], [1, 1, 0, 0, 1, 0], [1, 1, 1, 0, 1, 0],
    [1, 0, 0, 1, 1, 0],
    [1, 0, 0, 0, 0, 1], [1, 1, 1, 0, 0, 1], [1, 0, 0, 0, 1, 1],
    [1, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 1],
    [1, 0, 0, 1, 1, 1]]

/-- The first six cells of the image, counted from the cell left of the end. -/
private def nextWord (w : List (ZMod 2)) : List (ZMod 2) :=
  (List.range 6).map fun j =>
    f22 (if 2 ≤ j then w.getD (j - 2) 0 else 0) (if 1 ≤ j then w.getD (j - 1) 0 else 0)
      (w.getD j 0)

private theorem nextWord_mem : ∀ w ∈ leftWords, nextWord w ∈ leftWords := by
  decide

private theorem leftWords_props : ∀ w ∈ leftWords,
    w.length = 6 ∧ w.getD 0 0 ≠ 0 ∧ (w.getD 1 0 ≠ 0 ∨ w.getD 3 0 ≠ 0 ∨ w.getD 5 0 ≠ 0) := by
  decide

private theorem reads_step {s : FiniteConfiguration} {p : ℤ} (hlo : ∀ i, i < p → s i = 0)
    {w : List (ZMod 2)} (hlen : w.length = 6) (h : s.Reads w p) :
    (∀ i, i < p - 1 → finRule f22 hq22 s i = 0) ∧
      (finRule f22 hq22 s).Reads (nextWord w) (p - 1) := by
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · rw [finRule_apply, hlo (i - 1) (by omega), hlo i (by omega), hlo (i + 1) (by omega)]
    decide
  have hk6 : k < 6 := by simpa [nextWord] using hk
  have e : (nextWord w).getD k 0 =
      f22 (if 2 ≤ k then w.getD (k - 2) 0 else 0) (if 1 ≤ k then w.getD (k - 1) 0 else 0)
        (w.getD k 0) := by
    simp [nextWord, hk6]
  have c2 : s (p - 1 + k - 1) = if 2 ≤ k then w.getD (k - 2) 0 else 0 := by
    split_ifs with h2
    · rw [← h (k - 2) (by omega)]
      congr 1
      omega
    · exact hlo _ (by omega)
  have c1 : s (p - 1 + k) = if 1 ≤ k then w.getD (k - 1) 0 else 0 := by
    split_ifs with h1
    · rw [← h (k - 1) (by omega)]
      congr 1
      omega
    · exact hlo _ (by omega)
  have c0 : s (p - 1 + k + 1) = w.getD k 0 := by
    rw [← h k (by omega)]
    congr 1
    ring
  rw [e, finRule_apply, c2, c1, c0]

/-- **No iterate of a finite configuration whose left end reads one of eleven words is of one
parity at rule `22`** ([RuleSpace] §5 Proposition 5.61). -/
theorem not_oneParity_iterate_f22_of_reads (z : FiniteConfiguration) (p : ℤ)
    (hlo : ∀ i, i < p → z i = 0) (w : List (ZMod 2))
    (hw : w ∈ ([[1, 1, 0, 1, 0, 0], [1, 1, 1, 1, 0, 0], [1, 1, 0, 0, 1, 0], [1, 1, 1, 0, 1, 0],
      [1, 0, 0, 1, 1, 0],
      [1, 0, 0, 0, 0, 1], [1, 1, 1, 0, 0, 1], [1, 0, 0, 0, 1, 1],
      [1, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 1],
      [1, 0, 0, 1, 1, 1]] : List (List (ZMod 2))))
    (h : z.Reads w p) (t : ℕ) : ¬ OneParity ((finRule f22 hq22)^[t] z) := by
  have key : ∀ t : ℕ, ∃ w ∈ leftWords,
      (∀ i, i < p - t → (finRule f22 hq22)^[t] z i = 0) ∧
        ((finRule f22 hq22)^[t] z).Reads w (p - t) := by
    intro t
    induction t with
    | zero => exact ⟨w, hw, by simpa using hlo, by simpa using h⟩
    | succ t ih =>
      obtain ⟨w', hw', h1, h2⟩ := ih
      have hs := reads_step h1 (leftWords_props w' hw').1 h2
      have e : p - (t : ℤ) - 1 = p - ((t + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e, ← Function.iterate_succ_apply' (finRule f22 hq22)] at hs
      exact ⟨nextWord w', nextWord_mem w' hw', hs⟩
  intro hpar
  obtain ⟨w', hw', -, hr⟩ := key t
  obtain ⟨hlen, h0, hodd⟩ := leftWords_props w' hw'
  have hcell : ∀ k : ℕ, k < 6 → w'.getD k 0 ≠ 0 → k % 2 = 0 := by
    intro k hk hne
    have hk' := hr k (by omega)
    have h0' := hr 0 (by omega)
    have := hpar (p - t + k) (p - t + (0 : ℕ)) (by rwa [hk']) (by rwa [h0'])
    rw [Int.even_iff] at this
    omega
  rcases hodd with h1 | h3 | h5
  · exact absurd (hcell 1 (by omega) h1) (by omega)
  · exact absurd (hcell 3 (by omega) h3) (by omega)
  · exact absurd (hcell 5 (by omega) h5) (by omega)

/-! ## Witnesses -/

/-- The pattern `10101` is of one parity, is not reproduced at rule `22`, and has a reproduced
iterate. -/
theorem exists_reproduces_iterate_f22_iff_of_oneParity_nonvacuous :
    ∃ z : FiniteConfiguration, OneParity z ∧ ¬ Reproduces (finRule f22 hq22) z ∧
      ∃ t, Reproduces (finRule f22 hq22) ((finRule f22 hq22)^[t] z) := by
  set z : FiniteConfiguration :=
    Finsupp.single 0 (1 : ZMod 2) + Finsupp.single 2 (1 : ZMod 2) +
      Finsupp.single 4 (1 : ZMod 2) with hz
  have happ : ∀ x, z x = if x = 0 ∨ x = 2 ∨ x = 4 then 1 else 0 := by
    intro x
    simp only [hz, add_apply, Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | decide
  have hset : ∀ x, z x ≠ 0 → x = 0 ∨ x = 2 ∨ x = 4 := by
    intro x hx
    rw [happ] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd rfl hx
  have hpar : OneParity z := by
    intro i j hi hj
    rw [Int.even_iff]
    rcases hset i hi with h | h | h <;> rcases hset j hj with h' | h' | h' <;> omega
  have hread : z.Reads [1, 0, 1, 0, 1] 0 := by
    intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [happ]
  have hd : diam z = (4 - 0 : ℤ).toNat + 1 := by
    refine diam_eq_of_ends (by simp [happ]) (fun i hi => ?_) (by simp [happ]) (fun i hi => ?_)
    all_goals
      rw [happ, ite_eq_right]
      omega
  exact ⟨z, hpar, not_reproduces_f22_of_reads_10101 z 0 hread,
    (exists_reproduces_iterate_f22_iff_of_oneParity hpar).2 (by rw [hd]; rfl)⟩

/-- The pattern `111`, of mixed parity, meets the hypotheses on the ends, its image `10001` being
a reproduced pattern of one parity. -/
theorem ends_of_reproduces_iterate_f22_nonvacuous :
    ∃ (z : FiniteConfiguration) (a b : ℤ), z a ≠ 0 ∧ (∀ i, i < a → z i = 0) ∧ z b ≠ 0 ∧
      (∀ i, b < i → z i = 0) ∧
      (∃ t, OneParity ((finRule f22 hq22)^[t] z) ∧
        Reproduces (finRule f22 hq22) ((finRule f22 hq22)^[t] z)) ∧ ¬ OneParity z := by
  set z : FiniteConfiguration :=
    Finsupp.single 0 (1 : ZMod 2) + Finsupp.single 1 (1 : ZMod 2) +
      Finsupp.single 2 (1 : ZMod 2) with hz
  have happ : ∀ x, z x = if 0 ≤ x ∧ x ≤ 2 then 1 else 0 := by
    intro x
    simp only [hz, add_apply, Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | decide
  set y : FiniteConfiguration :=
    Finsupp.single (-1) (1 : ZMod 2) + Finsupp.single 3 (1 : ZMod 2) with hy
  have himg : (finRule f22 hq22)^[1] z = y := by
    ext i
    rw [Function.iterate_one, finRule_apply, happ, happ, happ]
    simp only [hy, f22, wolframRule, add_apply, Finsupp.single_apply]
    split_ifs <;> first | decide | (exfalso; omega)
  have hyset : ∀ x, y x ≠ 0 → x = -1 ∨ x = 3 := by
    intro x hx
    simp only [hy, add_apply, Finsupp.single_apply] at hx
    split_ifs at hx with h1 h2 h2
    · omega
    · omega
    · omega
    · exact absurd (by decide) hx
  have hpar : OneParity y := by
    intro i j hi hj
    rw [Int.even_iff]
    rcases hyset i hi with h | h <;> rcases hyset j hj with h' | h' <;> omega
  have hym : y (-1) ≠ 0 := by
    simp only [hy, add_apply, Finsupp.single_apply]
    decide
  have hrep : Reproduces (finRule f22 hq22) y := by
    refine (reproduces_f22_iff_supportInCoset_of_oneParity hpar).2
      ⟨fun h0 => hym (by rw [h0]; rfl), ?_⟩
    intro i j hi hj
    rcases hyset i hi with h | h <;> rcases hyset j hj with h' | h' <;> omega
  refine ⟨z, 0, 2, by simp [happ], fun i hi => ?_, by simp [happ], fun i hi => ?_,
    ⟨1, himg ▸ hpar, himg ▸ hrep⟩, fun h => ?_⟩
  · rw [happ, ite_eq_right]
    omega
  · rw [happ, ite_eq_right]
    omega
  · have := h 0 1 (by simp [happ]) (by simp [happ])
    rw [Int.even_iff] at this
    omega

/-- The pattern with the set cells `0` and `5` meets the hypotheses on a left end, reading
`100001` at `0`. -/
theorem not_oneParity_iterate_f22_of_reads_nonvacuous :
    ∃ (z : FiniteConfiguration) (p : ℤ) (w : List (ZMod 2)), (∀ i, i < p → z i = 0) ∧
      w ∈ ([[1, 1, 0, 1, 0, 0], [1, 1, 1, 1, 0, 0], [1, 1, 0, 0, 1, 0], [1, 1, 1, 0, 1, 0],
        [1, 0, 0, 1, 1, 0],
        [1, 0, 0, 0, 0, 1], [1, 1, 1, 0, 0, 1], [1, 0, 0, 0, 1, 1],
        [1, 1, 0, 0, 1, 1], [1, 0, 1, 0, 1, 1],
        [1, 0, 0, 1, 1, 1]] : List (List (ZMod 2))) ∧ z.Reads w p ∧ w = [1, 0, 0, 0, 0, 1] := by
  set z : FiniteConfiguration :=
    Finsupp.single 0 (1 : ZMod 2) + Finsupp.single 5 (1 : ZMod 2) with hz
  have happ : ∀ x, z x = if x = 0 ∨ x = 5 then 1 else 0 := by
    intro x
    simp only [hz, add_apply, Finsupp.single_apply]
    split_ifs <;> first | (exfalso; omega) | decide
  refine ⟨z, 0, [1, 0, 0, 0, 0, 1], fun i hi => ?_, by decide, fun k hk => ?_, rfl⟩
  · rw [happ, ite_eq_right]
    omega
  · simp only [List.length_cons, List.length_nil] at hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [happ]

end ECA

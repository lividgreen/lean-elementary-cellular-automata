module

public import ECA.BlockCode
public import ECA.LightConeWidth
public import Nonautonomous.MergeQuotient

/-!
# Tables `202` and `216`: an injective law fixes every reading of a conserved code
([RuleSpace] §2 Proposition 2.6 for the reduction and the merge invariance)

Table `202` carries a sliding block code that is not zero: the pattern `110` is conserved
(`blockCode_finRule_f202`), and its growing part under the support diameter is the states with two
adjacent set cells (`growingPart_f202_eq`). The rule copies the right neighbour of a cell whose
left neighbour is clear and keeps a cell whose left neighbour is set. A word `110` stays `110`
whatever surrounds it and none is created, so the cells ending a run of two or more set cells
never change; a run keeps every cell and its left end moves left until one clear cell separates it
from the run before; a single set cell moves left a cell a step and dies when one clear cell
separates it from a run.

So the zero-code argument of the tables whose ends determine does not apply, and what an injective
law fixes is every reading of such a code, not the code. For a window with no `110`, the state of
a run of two, one clear cell, the window and a run of two, and the state with the window replaced
by clear cells, merge: both settle to the left run grown out, one clear cell and the right run. They
read at one cell the window and the zero window, so the code's local rule vanishes on every window
with no `110` (`[RuleSpace] §2 Proposition 2.6`, the merge invariance). Every cell of a state is
eventually constant, from the right, a cell copying its right neighbour where its left neighbour is
clear; so from some step on only the cells left of every `110` change, and every window holding one
reads no `110` before and after, the code is unchanged by a step at the state itself (the
reduction, `Nonautonomous.Semiconj.eq_of_iterate_eq`).

Table `216` is the mirror image of table `202`, a step at table `216` of the mirror image of a state
being the mirror image of a step at table `202` and the window `011` the window `110` read
backwards; its statements are those of table `202` through that mirror.

## Main results

* `blockCode_finRule_eq_of_injective_law_f202` and `blockCode_finRule_eq_of_injective_law_f216` —
  at table `202` (`216`), a sliding block code of any window with an injective law, a
  semiconjugacy on the light cone of any window restricted to the growing part, is unchanged by a
  step at every state of the fiber.
* `law_apply_blockCode_eq_of_injective_law_f202` and
  `law_apply_blockCode_eq_of_injective_law_f216` — the law is the identity on the image of the
  code at every state of the fiber.
* `blockCode_finRule_eq_of_injective_law_f202_nonvacuous` and
  `blockCode_finRule_eq_of_injective_law_f216_nonvacuous` — the hypotheses hold together, with the
  conserved code of the table and the identity as the law.
-/

@[expose] public section

namespace ECA

private theorem zmod2_cases202 (v : ZMod 2) : v = 0 ∨ v = 1 := by revert v; decide

private theorem zmod2_eq_zero_iff202 (a : ZMod 2) : a = 0 ↔ ¬a = 1 := by revert a; decide

/-- A step of table `202` copies the right neighbour where the left neighbour is clear, and keeps
the cell where it is set. -/
private theorem finRule_f202_apply (u : FiniteConfiguration) (i : ℤ) :
    LocalRule.finRule f202 hq202 u i = if u (i - 1) = 0 then u (i + 1) else u i := by
  rw [LocalRule.finRule_apply]
  generalize u (i - 1) = a
  generalize u i = b
  generalize u (i + 1) = c
  revert a b c
  decide

/-- The cell `j` ends a run of two or more set cells: the word `110` at `j - 1`, `j`, `j + 1`. -/
private def P110 (v : FiniteConfiguration) (j : ℤ) : Prop :=
  v (j - 1) = 1 ∧ v j = 1 ∧ v (j + 1) = 0

private theorem p110_step (v : FiniteConfiguration) {j : ℤ} (h : P110 v j) :
    P110 (LocalRule.finRule f202 hq202 v) j := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [finRule_f202_apply, h1, h2, h3]

private theorem p110_of_step (v : FiniteConfiguration) {j : ℤ}
    (h : P110 (LocalRule.finRule f202 hq202 v) j) : P110 v j := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [finRule_f202_apply] at h1 h2 h3
  simp only [sub_add_cancel, add_sub_cancel_right] at h1 h2 h3
  unfold P110
  revert h1 h2 h3
  generalize v (j - 1 - 1) = a
  generalize v (j - 1) = b
  generalize v j = c
  generalize v (j + 1) = d
  generalize v (j + 1 + 1) = e
  revert a b c d e
  decide

private theorem p110_iterate (u : FiniteConfiguration) {j : ℤ} (h : P110 u j) (m : ℕ) :
    P110 ((LocalRule.finRule f202 hq202)^[m] u) j := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact p110_step _ ih

private theorem p110_of_iterate (u : FiniteConfiguration) {j : ℤ} (m : ℕ)
    (h : P110 ((LocalRule.finRule f202 hq202)^[m] u) j) : P110 u j := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih (p110_of_step _ h)

/-- **Cells right of the rightmost set cell stay clear.** -/
private theorem zero_right202 {u : FiniteConfiguration} {r : ℤ} (hr : ∀ i, r < i → u i = 0)
    (m : ℕ) : ∀ i, r < i → (LocalRule.finRule f202 hq202)^[m] u i = 0 := by
  induction m with
  | zero => exact hr
  | succ m ih =>
    intro i hi
    rw [Function.iterate_succ_apply', finRule_f202_apply]
    split_ifs
    · exact ih _ (by omega)
    · exact ih _ hi

/-- **A cell is eventually constant once the cell to its right is**: it copies the right neighbour
where the left neighbour is clear, and keeps its value where the left neighbour is set. -/
private theorem ev_const_step {u : FiniteConfiguration} {i : ℤ}
    (h : ∃ T : ℕ, ∀ t, T ≤ t → (LocalRule.finRule f202 hq202)^[t] u (i + 1) =
      (LocalRule.finRule f202 hq202)^[T] u (i + 1)) :
    ∃ T : ℕ, ∀ t, T ≤ t → (LocalRule.finRule f202 hq202)^[t] u i =
      (LocalRule.finRule f202 hq202)^[T] u i := by
  obtain ⟨T, hT⟩ := h
  set c := (LocalRule.finRule f202 hq202)^[T] u (i + 1) with hc
  by_cases hex : ∃ t0, T ≤ t0 ∧ (LocalRule.finRule f202 hq202)^[t0] u i = c
  · obtain ⟨t0, ht0, h0⟩ := hex
    refine ⟨t0, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [Function.iterate_succ_apply', finRule_f202_apply, hT t (by omega)]
      split_ifs
      · exact h0.symm
      · exact ih
  · push Not at hex
    refine ⟨T, fun t ht => ?_⟩
    have a := hex t ht
    have b := hex T le_rfl
    rcases zmod2_cases202 c with h | h <;>
      rcases zmod2_cases202 ((LocalRule.finRule f202 hq202)^[t] u i) with h1 | h1 <;>
      rcases zmod2_cases202 ((LocalRule.finRule f202 hq202)^[T] u i) with h2 | h2 <;>
      simp_all

/-- **Every cell is eventually constant**, when the cells right of `r` are clear. -/
private theorem ev_const {u : FiniteConfiguration} {r : ℤ} (hr : ∀ i, r < i → u i = 0)
    (i : ℤ) : ∃ T : ℕ, ∀ t, T ≤ t → (LocalRule.finRule f202 hq202)^[t] u i =
      (LocalRule.finRule f202 hq202)^[T] u i := by
  by_cases hi : r < i
  · exact ⟨0, fun t _ => by rw [zero_right202 hr t i hi, zero_right202 hr 0 i hi]⟩
  · have key : ∀ n : ℕ, ∃ T : ℕ, ∀ t, T ≤ t → (LocalRule.finRule f202 hq202)^[t] u (r + 1 - n) =
        (LocalRule.finRule f202 hq202)^[T] u (r + 1 - n) := by
      intro n
      induction n with
      | zero =>
        exact ⟨0, fun t _ => by
          simp only [Nat.cast_zero, sub_zero]
          rw [zero_right202 hr t _ (by omega), zero_right202 hr 0 _ (by omega)]⟩
      | succ n ih =>
        apply ev_const_step
        have e : r + 1 - (n : ℤ) = r + 1 - ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [e] at ih
        exact ih
    have := key (r + 1 - i).toNat
    rwa [show r + 1 - ((r + 1 - i).toNat : ℤ) = i by omega] at this

/-- **From some step on, the cells from `lo` on no longer change.** -/
private theorem uniform202 {u : FiniteConfiguration} {r : ℤ} (hr : ∀ i, r < i → u i = 0)
    (lo : ℤ) : ∃ T : ℕ, ∀ t, T ≤ t → ∀ i, lo ≤ i →
      (LocalRule.finRule f202 hq202)^[t + 1] u i = (LocalRule.finRule f202 hq202)^[t] u i := by
  choose T hT using ev_const (u := u) hr
  refine ⟨(Finset.Icc lo r).sup T, fun t ht i hi => ?_⟩
  by_cases hri : r < i
  · rw [zero_right202 hr t i hri, zero_right202 hr (t + 1) i hri]
  · have hle : T i ≤ t := le_trans (Finset.le_sup (Finset.mem_Icc.mpr ⟨hi, by omega⟩)) ht
    rw [hT i (t + 1) (by omega), hT i t hle]

/-! ## Windows with no `110` -/

/-- A window has no `110`: no three consecutive cells read set, set, clear. -/
private def No110 {L : ℕ} (w : Fin L → ZMod 2) : Prop :=
  ∀ m : ℕ, ∀ h : m + 2 < L,
    ¬(w ⟨m, by omega⟩ = 1 ∧ w ⟨m + 1, by omega⟩ = 1 ∧ w ⟨m + 2, h⟩ = 0)

private theorem no110_window {L : ℕ} (v : FiniteConfiguration) (e i : ℤ)
    (hv : ∀ j, P110 v j → e ≤ j - 1) (hi : i + L ≤ e + 2) :
    No110 (fun a : Fin L => v (i + (a : ℕ))) := by
  intro m hm ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  push_cast at h2 h3
  rw [← add_assoc] at h2
  rw [show i + ((m : ℤ) + 2) = i + m + 1 + 1 by ring] at h3
  have := hv (i + m + 1) ⟨by rw [show i + m + 1 - 1 = i + m by ring]; exact h1, h2, h3⟩
  omega

private theorem exists_bound202 (u : FiniteConfiguration) :
    ∃ R : ℕ, ∀ i, u i = 1 → -(R : ℤ) ≤ i ∧ i ≤ R := by
  refine ⟨u.support.sup Int.natAbs, fun i hi => ?_⟩
  have := Finset.le_sup (f := Int.natAbs)
    (Finsupp.mem_support_iff.mpr (show u i ≠ 0 by rw [hi]; decide))
  omega

/-- **The readings after `k + 1` and after `k` steps agree**, for some `k` the same for every code,
at every state, when the code's local rule vanishes on the windows with no `110`: from some step on
every cell clear of the leftmost cell's reach stays, and a window holding a cell that changes
reaches no further than the leftmost set cell, where no `110` stands. -/
private theorem reading202 {L : ℕ} (u : FiniteConfiguration) :
    ∃ k, ∀ (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0), (∀ w, No110 w → g w = 0) →
      FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f202 hq202)^[k + 1] u) =
        FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f202 hq202)^[k] u) := by
  obtain ⟨R, hR⟩ := exists_bound202 u
  have hr : ∀ i, (R : ℤ) < i → u i = 0 := fun i hi =>
    (zmod2_cases202 (u i)).resolve_right fun h => by have := (hR i h).2; omega
  obtain ⟨T, hT⟩ := uniform202 hr (-(R : ℤ) + 3 - L)
  refine ⟨T, fun g hg hwin => ?_⟩
  ext i
  rw [FiniteConfiguration.blockCode_apply, FiniteConfiguration.blockCode_apply]
  by_cases hsame : ∀ a : Fin L, (LocalRule.finRule f202 hq202)^[T + 1] u (i + (a : ℕ)) =
      (LocalRule.finRule f202 hq202)^[T] u (i + (a : ℕ))
  · congr 1
    funext a
    exact hsame a
  · push Not at hsame
    obtain ⟨a, ha⟩ := hsame
    have ha' := a.isLt
    have hlo : i + (a : ℕ) < -(R : ℤ) + 3 - L := by
      by_contra h
      exact ha (hT T le_rfl _ (by omega))
    have hno : ∀ m j, P110 ((LocalRule.finRule f202 hq202)^[m] u) j → -(R : ℤ) ≤ j - 1 :=
      fun m j hp => (hR _ (p110_of_iterate u m hp).1).1
    rw [hwin _ (no110_window _ (-(R : ℤ)) i (hno _) (by omega)),
      hwin _ (no110_window _ (-(R : ℤ)) i (hno _) (by omega))]

/-! ## The left end of a run of two moves out one cell a step -/

/-- **The shape of the left end**: with the cells `e`, `e + 1` set, `e + 2` clear and everything
left of `e` clear, the cell `e + 1` stays set, the cell `e + 2` stays clear and the cells left of
it fill from the left end, which moves out one cell a step. -/
private theorem left_shape202 {u : FiniteConfiguration} {e : ℤ} (h0 : u e = 1)
    (h1 : u (e + 1) = 1) (h2 : u (e + 2) = 0) (hl : ∀ i, i < e → u i = 0) (m : ℕ) :
    (∀ i, i ≤ e + 1 → (LocalRule.finRule f202 hq202)^[m] u i = if e - m ≤ i then 1 else 0) ∧
      (LocalRule.finRule f202 hq202)^[m] u (e + 2) = 0 := by
  induction m with
  | zero =>
    refine ⟨fun i hi => ?_, h2⟩
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero]
    rcases (by omega : i < e ∨ i = e ∨ i = e + 1) with h | rfl | rfl
    · rw [hl i h]
      simp only [not_le.mpr h, ↓reduceIte]
    · simp [h0]
    · simp [h1]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Function.iterate_succ_apply', finRule_f202_apply]
      push_cast
      by_cases hie : i = e + 1
      · subst hie
        have hA : (LocalRule.finRule f202 hq202)^[m] u (e + 1 - 1) = 1 := by
          rw [show e + 1 - 1 = e by ring, ih1 e (by omega)]
          simp only [show e - (m : ℤ) ≤ e by omega, ↓reduceIte]
        rw [hA]
        simp only [one_ne_zero, ↓reduceIte, ih1 (e + 1) le_rfl,
          show e - (m : ℤ) ≤ e + 1 by omega, show e - ((m : ℤ) + 1) ≤ e + 1 by omega]
      · rw [ih1 (i - 1) (by omega), ih1 i (by omega), ih1 (i + 1) (by omega)]
        split_ifs <;> first | omega | simp_all
    · rw [Function.iterate_succ_apply', finRule_f202_apply, show e + 2 - 1 = e + 1 by ring,
        ih1 (e + 1) le_rfl]
      simp only [show e - (m : ℤ) ≤ e + 1 by omega, ↓reduceIte, one_ne_zero]
      exact ih2

/-! ## A state with two runs settles -/

/-- The settled state after `k` steps: the left run's left end moved out `k` cells, one clear cell,
and the right run, from `e + 3` to `R`. -/
private def settled202 (e R : ℤ) (k : ℕ) (i : ℤ) : ZMod 2 :=
  if i ≤ e + 1 then (if e - k ≤ i then 1 else 0) else if e + 3 ≤ i ∧ i ≤ R then 1 else 0

/-- **A state with two runs settles**: a state whose only runs of two or more set cells end at
`e + 1` and at `R`, with the cells `e`, `e + 1` set, nothing left of `e`, `e + 2` clear, and
`R - 1`, `R` set and nothing right of `R`, has from some step on the left run grown to the left and
the right run filled from its left end to the cell `e + 3`. -/
private theorem settle202 {u : FiniteConfiguration} {e R : ℤ} (h0 : u e = 1) (h1 : u (e + 1) = 1)
    (h2 : u (e + 2) = 0) (hl : ∀ i, i < e → u i = 0) (hR1 : u (R - 1) = 1) (hR : u R = 1)
    (hR0 : ∀ i, R < i → u i = 0) (hRe : e + 4 ≤ R)
    (hP : ∀ j, P110 u j → j = e + 1 ∨ j = R) :
    ∃ T : ℕ, ∀ k, T ≤ k → ∀ i, (LocalRule.finRule f202 hq202)^[k] u i = settled202 e R k i := by
  obtain ⟨T, hT⟩ := uniform202 hR0 (e + 1)
  refine ⟨T, fun k hk i => ?_⟩
  unfold settled202
  by_cases hi : i ≤ e + 1
  · simp only [hi, ↓reduceIte]
    exact (left_shape202 h0 h1 h2 hl k).1 i hi
  · simp only [hi, ↓reduceIte]
    have hconst : ∀ k, T ≤ k → ∀ i, e + 1 ≤ i →
        (LocalRule.finRule f202 hq202)^[k] u i = (LocalRule.finRule f202 hq202)^[T] u i := by
      intro k hk i hi
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => rw [hT k hk i hi, ih]
    rw [hconst k hk i (by omega)]
    set v := (LocalRule.finRule f202 hq202)^[T] u with hv
    have hfix : ∀ i, e + 1 ≤ i → (if v (i - 1) = 0 then v (i + 1) else v i) = v i := by
      intro i hi
      have := hT T le_rfl i hi
      rwa [Function.iterate_succ_apply', finRule_f202_apply] at this
    have hp1 : P110 v (e + 1) := p110_iterate u
      ⟨by rw [show e + 1 - 1 = e by ring]; exact h0, h1,
        by rw [show e + 1 + 1 = e + 2 by ring]; exact h2⟩ T
    have hpR : P110 v R := p110_iterate u ⟨hR1, hR, hR0 (R + 1) (by omega)⟩ T
    have hv0 : ∀ i, R < i → v i = 0 := zero_right202 hR0 T
    have hPv : ∀ j, P110 v j → j = e + 1 ∨ j = R := fun j hj =>
      hP j (p110_of_iterate u T hj)
    have hv2 : v (e + 2) = 0 := by
      have := hp1.2.2
      rwa [show e + 1 + 1 = e + 2 by ring] at this
    have hv3 : v (e + 3) = 1 := by
      by_contra hc
      have hc0 : v (e + 3) = 0 := (zmod2_cases202 _).resolve_right hc
      have hz : ∀ n : ℕ, v (e + 3 + n) = 0 ∧ v (e + 4 + n) = 0 := by
        intro n
        induction n with
        | zero =>
          refine ⟨by simpa using hc0, ?_⟩
          have := hfix (e + 3) (by omega)
          rw [show e + 3 - 1 = e + 2 by ring, hv2] at this
          simp only [↓reduceIte] at this
          rw [show e + 4 + ((0 : ℕ) : ℤ) = e + 3 + 1 by push_cast; ring, this]
          exact hc0
        | succ n ih =>
          refine ⟨by
            rw [show e + 3 + ((n + 1 : ℕ) : ℤ) = e + 4 + n by push_cast; ring]
            exact ih.2, ?_⟩
          have := hfix (e + 4 + n) (by omega)
          rw [show e + 4 + (n : ℤ) - 1 = e + 3 + n by ring, ih.1] at this
          simp only [↓reduceIte] at this
          rw [show e + 4 + ((n + 1 : ℕ) : ℤ) = e + 4 + n + 1 by push_cast; ring, this]
          exact ih.2
      have := (hz (R - (e + 3)).toNat).1
      rw [show e + 3 + ((R - (e + 3)).toNat : ℤ) = R by omega] at this
      rw [hpR.2.1] at this
      exact absurd this (by decide)
    have hup : ∀ n : ℕ, e + 3 + n ≤ R → v (e + 3 + n) = 1 := by
      intro n
      induction n with
      | zero => intro _; simpa using hv3
      | succ n ih =>
        intro hn
        have hvn := ih (by omega)
        rw [show e + 3 + ((n + 1 : ℕ) : ℤ) = e + 3 + n + 1 by push_cast; ring]
        by_cases hprev : v (e + 3 + n - 1) = 0
        · have := hfix (e + 3 + n) (by omega)
          rw [hprev] at this
          simp only [↓reduceIte] at this
          rw [this]
          exact hvn
        · by_contra hne
          have h0' : v (e + 3 + n + 1) = 0 := (zmod2_cases202 _).resolve_right hne
          have hpp : P110 v (e + 3 + n) := ⟨(zmod2_cases202 _).resolve_left hprev, hvn, h0'⟩
          rcases hPv _ hpp with h | h <;> omega
    by_cases hmid : e + 3 ≤ i ∧ i ≤ R
    · simp only [hmid, and_self, ↓reduceIte]
      have := hup (i - (e + 3)).toNat (by omega)
      rwa [show e + 3 + ((i - (e + 3)).toNat : ℤ) = i by omega] at this
    · simp only [hmid, ↓reduceIte]
      by_cases hi2 : i = e + 2
      · rw [hi2]
        exact hv2
      · exact hv0 i (by omega)

/-! ## A window with no `110` links two states -/

/-- A state supported in `[0, N]`, given by its values there. -/
private noncomputable def boxState202 (N : ℕ) (h : ℤ → ZMod 2) : FiniteConfiguration :=
  Finsupp.onFinset (Finset.Icc (0 : ℤ) N) (fun i => if 0 ≤ i ∧ i ≤ N then h i else 0) (by
    intro i hi
    rw [Finset.mem_Icc]
    by_contra hcon
    apply hi
    simp [hcon])

private theorem boxState202_apply (N : ℕ) (h : ℤ → ZMod 2) (i : ℤ) :
    boxState202 N h i = if 0 ≤ i ∧ i ≤ N then h i else 0 := by
  simp [boxState202, Finsupp.onFinset_apply]

/-- The window as a function of the cell, zero off the window. -/
private def wfun202 {L : ℕ} (w : Fin L → ZMod 2) (j : ℤ) : ZMod 2 :=
  if hj : 0 ≤ j ∧ j < L then w ⟨j.toNat, by omega⟩ else 0

private theorem wfun202_coe {L : ℕ} (w : Fin L → ZMod 2) (k : Fin L) :
    wfun202 w (k : ℕ) = w k := by
  have hk := k.isLt
  have hj : 0 ≤ ((k : ℕ) : ℤ) ∧ ((k : ℕ) : ℤ) < L := ⟨by omega, by omega⟩
  simp only [wfun202, hj, and_self, ↓reduceDIte]
  congr 1

private theorem wfun202_zero (L : ℕ) (j : ℤ) : wfun202 (0 : Fin L → ZMod 2) j = 0 := by
  unfold wfun202
  split_ifs <;> rfl

private theorem wfun202_eq_zero {L : ℕ} (w : Fin L → ZMod 2) {j : ℤ}
    (hj : j < 0 ∨ (L : ℤ) ≤ j) : wfun202 w j = 0 := by
  unfold wfun202
  split_ifs with h
  · omega
  · rfl

private theorem wfun202_range {L : ℕ} {w : Fin L → ZMod 2} {j : ℤ} (h : wfun202 w j = 1) :
    0 ≤ j ∧ j < L := by
  by_contra hc
  rw [wfun202_eq_zero w (by omega)] at h
  exact absurd h (by decide)

private theorem wfun202_nat {L : ℕ} (w : Fin L → ZMod 2) (m : ℕ) (hm : m < L) :
    wfun202 w (m : ℤ) = w ⟨m, hm⟩ := by
  have hj : 0 ≤ (m : ℤ) ∧ (m : ℤ) < L := ⟨by omega, by omega⟩
  simp only [wfun202, hj, and_self, ↓reduceDIte]
  congr 1

private theorem wfun202_no110 {L : ℕ} {w : Fin L → ZMod 2} (hno : No110 w) (x : ℤ)
    (h1 : wfun202 w x = 1) (h2 : wfun202 w (x + 1) = 1) (hx : x + 2 < L) :
    wfun202 w (x + 2) = 1 := by
  by_contra hc
  have h0 : wfun202 w (x + 2) = 0 := (zmod2_cases202 _).resolve_right hc
  have hx0 : 0 ≤ x := by
    by_contra hneg
    rw [wfun202_eq_zero w (Or.inl (by omega))] at h1
    exact absurd h1 (by decide)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = m := ⟨x.toNat, by omega⟩
  rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    wfun202_nat w (m + 1) (by omega)] at h2
  rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
    wfun202_nat w (m + 2) (by omega)] at h0
  rw [wfun202_nat w m (by omega)] at h1
  exact hno m (by omega) ⟨h1, h2, h0⟩

/-- The linking state of a window: a run of two at the cells `0`, `1`, the window at the cells
`3` to `L + 2`, and a run of two at the cells `L + 3`, `L + 4`. -/
private noncomputable def linkState202 {L : ℕ} (w : Fin L → ZMod 2) : FiniteConfiguration :=
  boxState202 (L + 4)
    (fun i => if i = 0 ∨ i = 1 ∨ i = L + 3 ∨ i = L + 4 then 1 else wfun202 w (i - 3))

private theorem linkState202_eq_one_iff {L : ℕ} (w : Fin L → ZMod 2) (i : ℤ) :
    linkState202 w i = 1 ↔
      (i = 0 ∨ i = 1 ∨ i = L + 3 ∨ i = L + 4) ∨ (3 ≤ i ∧ i ≤ L + 2 ∧ wfun202 w (i - 3) = 1) := by
  simp only [linkState202, boxState202_apply]
  push_cast
  by_cases h1 : 0 ≤ i ∧ i ≤ (L : ℤ) + 4
  · by_cases h2 : i = 0 ∨ i = 1 ∨ i = (L : ℤ) + 3 ∨ i = (L : ℤ) + 4
    · simp [h1, h2]
    · simp only [h1, h2, and_self, ↓reduceIte, false_or]
      constructor
      · intro h
        have := wfun202_range h
        exact ⟨by omega, by omega, h⟩
      · rintro ⟨-, -, h⟩
        exact h
  · simp only [h1, ↓reduceIte]
    constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      rcases h with h | ⟨h3, h4, -⟩ <;> omega

/-- The only runs of two or more set cells of a linking state of a window with no `110` end at the
cells `1` and `L + 4`. -/
private theorem linkState202_p110 {L : ℕ} {w : Fin L → ZMod 2} (hno : No110 w) {j : ℤ}
    (h : P110 (linkState202 w) j) : j = 1 ∨ j = L + 4 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [linkState202_eq_one_iff] at h1 h2
  have h3' : ¬linkState202 w (j + 1) = 1 := fun h => by rw [h] at h3; exact absurd h3 (by decide)
  rw [linkState202_eq_one_iff] at h3'
  by_contra hne
  push Not at hne
  rcases h2 with hs | ⟨hm, hm', hw⟩
  · rcases (by omega : j = 0 ∨ j = L + 3) with rfl | rfl
    · rcases h1 with h | ⟨h, -⟩ <;> omega
    · exact h3' (Or.inl (by omega))
  · rcases h1 with hs1 | ⟨hm1, hm1', hw1⟩
    · omega
    · by_cases hj : j = L + 2
      · exact h3' (Or.inl (by omega))
      · have := wfun202_no110 hno (j - 1 - 3) hw1
          (by rw [show j - 1 - 3 + 1 = j - 3 by ring]; exact hw) (by omega)
        exact h3' (Or.inr ⟨by omega, by omega, by
          rw [show j + 1 - 3 = j - 1 - 3 + 2 by ring]; exact this⟩)

private theorem linkState202_apply_mid {L : ℕ} (w : Fin L → ZMod 2) (k : Fin L) :
    linkState202 w (3 + (k : ℕ)) = w k := by
  have hk := k.isLt
  simp only [linkState202, boxState202_apply]
  have h1 : 0 ≤ (3 : ℤ) + (k : ℕ) ∧ (3 : ℤ) + (k : ℕ) ≤ (L : ℤ) + 4 := by omega
  have h2 : ¬((3 : ℤ) + (k : ℕ) = 0 ∨ (3 : ℤ) + (k : ℕ) = 1 ∨ (3 : ℤ) + (k : ℕ) = (L : ℤ) + 3 ∨
      (3 : ℤ) + (k : ℕ) = (L : ℤ) + 4) := by omega
  push_cast
  simp only [h1, h2, and_self, ↓reduceIte]
  rw [show (3 : ℤ) + (k : ℕ) - 3 = (k : ℕ) by ring]
  exact wfun202_coe w k

private theorem linkState202_support {L : ℕ} (w : Fin L → ZMod 2) (i : ℤ)
    (h : linkState202 w i = 1) : 0 ≤ i ∧ i ≤ L + 4 := by
  rw [linkState202_eq_one_iff] at h
  rcases h with h | ⟨h1, h2, -⟩ <;> omega

private theorem no110_zero (L : ℕ) : No110 (0 : Fin L → ZMod 2) := by
  rintro m hm ⟨h1, -, -⟩
  simp at h1

/-- **A linking state settles**: the state settles from some step on to the left run grown out `k`
cells, one clear cell, and the right run. -/
private theorem link_settles {L : ℕ} {w : Fin L → ZMod 2} (hno : No110 w) :
    ∃ T : ℕ, ∀ k, T ≤ k → ∀ i,
      (LocalRule.finRule f202 hq202)^[k] (linkState202 w) i = settled202 0 (L + 4) k i := by
  have hs := fun i => linkState202_eq_one_iff w i
  have h0 : linkState202 w 0 = 1 := (hs 0).mpr (Or.inl (Or.inl rfl))
  have h1 : linkState202 w (0 + 1) = 1 := (hs _).mpr (Or.inl (Or.inr (Or.inl (by ring))))
  have h2 : linkState202 w (0 + 2) = 0 := by
    refine (zmod2_cases202 _).resolve_right fun h => ?_
    rw [hs] at h
    rcases h with h | ⟨h1, h2, h3⟩ <;> omega
  have hl : ∀ i, i < 0 → linkState202 w i = 0 := fun i hi =>
    (zmod2_cases202 _).resolve_right fun h => by have := linkState202_support w i h; omega
  have hR1 : linkState202 w ((L : ℤ) + 4 - 1) = 1 :=
    (hs _).mpr (Or.inl (Or.inr (Or.inr (Or.inl (by ring)))))
  have hR : linkState202 w ((L : ℤ) + 4) = 1 := (hs _).mpr (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have hR0 : ∀ i, (L : ℤ) + 4 < i → linkState202 w i = 0 := fun i hi =>
    (zmod2_cases202 _).resolve_right fun h => by have := linkState202_support w i h; omega
  refine settle202 h0 h1 h2 hl hR1 hR hR0 (by omega) (fun j hj => ?_)
  rcases linkState202_p110 hno hj with h | h
  · left
    omega
  · right
    exact h

/-- **A window with no `110` and the zero window link**: the states of the two windows merge. -/
private theorem merges_link {L : ℕ} {w : Fin L → ZMod 2} (hno : No110 w) :
    Nonautonomous.Merges (LocalRule.finRule f202 hq202) (linkState202 w)
      (linkState202 (0 : Fin L → ZMod 2)) := by
  obtain ⟨Ta, hTa⟩ := link_settles hno
  obtain ⟨Tb, hTb⟩ := link_settles (no110_zero L)
  refine ⟨max Ta Tb, ?_⟩
  ext i
  rw [hTa _ (le_max_left _ _) i, hTb _ (le_max_right _ _) i]

/-! ## The code's local rule vanishes on the windows with no `110` -/

/-- **Two merging states of the fiber have equal readings at every window**, for a code whose
readings agree at two merging states of the growing part of the light cone, which an injective law
semiconjugate on it forces. -/
private theorem reading_eq_of_merge {f : LocalRule} {hq : f 0 0 0 = 0} (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (hmerge : ∀ T : ℕ, ∀ x ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam,
      ∀ y ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam,
      Nonautonomous.Merges (LocalRule.finRule f hq) x y →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y)
    {a b : FiniteConfiguration} (t : ℕ)
    (ha : a ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam)
    (hb : b ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f hq) FiniteConfiguration.diam)
    (hm : Nonautonomous.Merges (LocalRule.finRule f hq) a b) (i : ℤ) :
    g (fun k : Fin L => a (i + (k : ℕ))) = g (fun k : Fin L => b (i + (k : ℕ))) := by
  have h := hmerge t a ha b hb hm
  have h0 := congrArg (fun y : FiniteConfiguration => y i) h
  simpa only [FiniteConfiguration.blockCode_apply] using h0

private theorem mem_lightCone_of_bound (n N : ℕ) (y : FiniteConfiguration)
    (hy : ∀ i, y i = 1 → -(N : ℤ) ≤ i ∧ i ≤ N) : y ∈ lightCone n (N + 1) := by
  intro i hi
  have := hy i ((zmod2_cases202 _).resolve_left (Finsupp.mem_support_iff.mp hi))
  push_cast
  omega

/-- **At table `202` the code's local rule vanishes on every window with no `110`**, for a sliding
block code with an injective law, semiconjugate on the growing part of the light cone. -/
private theorem vanish202 (n : ℕ) {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (hmerge : ∀ T : ℕ, ∀ x ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam,
      ∀ y ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam,
      Nonautonomous.Merges (LocalRule.finRule f202 hq202) x y →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y)
    (w : Fin L → ZMod 2) (hno : No110 w) : g w = 0 := by
  have hmem : ∀ v : Fin L → ZMod 2, linkState202 v ∈ lightCone n (L + 4 + 1) ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam := by
    intro v
    refine ⟨mem_lightCone_of_bound n (L + 4) _ fun i hi => ?_, ?_⟩
    · have := linkState202_support v i hi
      push_cast
      omega
    · rw [growingPart_f202_eq]
      refine ⟨0, (linkState202_eq_one_iff v 0).mpr (Or.inl (Or.inl rfl)), ?_⟩
      exact (linkState202_eq_one_iff v _).mpr (Or.inl (Or.inr (Or.inl (by ring))))
  have h := reading_eq_of_merge n g hg hmerge (L + 4 + 1) (hmem w) (hmem 0) (merges_link hno) 3
  have ea : (fun k : Fin L => linkState202 w ((3 : ℤ) + (k : ℕ))) = w := by
    funext k
    exact linkState202_apply_mid w k
  have eb : (fun k : Fin L => linkState202 (0 : Fin L → ZMod 2) ((3 : ℤ) + (k : ℕ))) = 0 := by
    funext k
    exact linkState202_apply_mid 0 k
  rw [ea, eb] at h
  rw [h, hg]

/-! ## The statements at table `202` -/

/-- **Table `202` fixes every reading of a conserved code under an injective law**: a sliding block
code of any window, with an injective law, a semiconjugacy from the table's update on the light cone
of any window restricted to the growing part, is unchanged by a step at every state of the fiber.
The code's local rule is zero on every window with no `110`, and from some step on a step changes
only cells left of every `110` ([RuleSpace] §2 Proposition 2.6, the merge invariance and the
reduction). -/
theorem blockCode_finRule_eq_of_injective_law_f202 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f202 hq202) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCode L g hg (LocalRule.finRule f202 hq202 s) =
      FiniteConfiguration.blockCode L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f202 hq202 n)
  obtain ⟨k, hk'⟩ := reading202 (L := L) s
  have hk := hk' g hg (vanish202 n g hg (Nonautonomous.Semiconj.merges_invariant hF hadv hsq))
  refine Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs k 1 ?_
  rw [← Function.iterate_add_apply]
  exact hk

/-- **The law is the identity on the image of the code**: at table `202`, with the hypotheses of
`blockCode_finRule_eq_of_injective_law_f202`, the injective law fixes the code of every state of the
fiber. -/
theorem law_apply_blockCode_eq_of_injective_law_f202 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f202 hq202) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam) :
    F (FiniteConfiguration.blockCode L g hg s) = FiniteConfiguration.blockCode L g hg s :=
  (hsq t s hs).symm.trans (blockCode_finRule_eq_of_injective_law_f202 n g hg hF hsq t s hs)

/-- **The hypotheses hold together**, at table `202` with the code of the pattern `110`, which is
not zero, and the identity as the law: the local rule sends the zero window to zero, the law is
injective, the code closes the semiconjugacy on the light cone restricted to the growing part, and
a state with two adjacent set cells lies in the fiber at time `2`. -/
theorem blockCode_finRule_eq_of_injective_law_f202_nonvacuous (n : ℕ) :
    (∃ w : Fin 3 → ZMod 2, codeF202 w ≠ 0) ∧ codeF202 0 = 0 ∧
      Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f202 hq202) id
        (fun _ => FiniteConfiguration.blockCode 3 codeF202 codeF202_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (1 : ℤ) (1 : ZMod 2) ∈
        lightCone n 2 ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f202 hq202) FiniteConfiguration.diam := by
  refine ⟨⟨fun k => if k = 2 then 0 else 1, by decide⟩, codeF202_zero, Function.injective_id,
    fun t s _ => blockCode_finRule_f202 s, ?_, ?_⟩
  · intro i hi
    have h01 : i = 0 ∨ i = 1 := by
      by_contra hne
      push Not at hne
      exact (Finsupp.mem_support_iff.mp hi) (by
        simp [Ne.symm hne.1, Ne.symm hne.2])
    push_cast
    rcases h01 with rfl | rfl <;> omega
  · rw [growingPart_f202_eq]
    exact ⟨0, by simp, by simp⟩

/-! ## Table `216` as the mirror image of table `202` -/

/-- The mirror image of a finite configuration. -/
private noncomputable def mirror216 (s : FiniteConfiguration) : FiniteConfiguration :=
  Finsupp.equivMapDomain (Equiv.neg ℤ) s

private theorem mirror216_apply (s : FiniteConfiguration) (i : ℤ) : mirror216 s i = s (-i) := by
  simp [mirror216, Finsupp.equivMapDomain_apply]

private theorem mirror216_mirror216 (s : FiniteConfiguration) : mirror216 (mirror216 s) = s := by
  ext i
  simp [mirror216_apply]

/-- **A step at table `216` of the mirror image is the mirror image of a step at table `202`.** -/
private theorem finRule_mirror216 (s : FiniteConfiguration) :
    LocalRule.finRule f216 hq216 (mirror216 s) = mirror216 (LocalRule.finRule f202 hq202 s) := by
  ext i
  simp only [LocalRule.finRule_apply, mirror216_apply]
  rw [show -(i - 1) = -i + 1 by ring, show -(i + 1) = -i - 1 by ring]
  generalize s (-i + 1) = a
  generalize s (-i) = b
  generalize s (-i - 1) = c
  revert a b c
  decide

private theorem iterate_mirror216 (m : ℕ) (s : FiniteConfiguration) :
    (LocalRule.finRule f216 hq216)^[m] (mirror216 s) =
      mirror216 ((LocalRule.finRule f202 hq202)^[m] s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, finRule_mirror216]

/-- The window read backwards. -/
private def revWindow {L : ℕ} (w : Fin L → ZMod 2) : Fin L → ZMod 2 := fun m => w (Fin.rev m)

private theorem revWindow_revWindow {L : ℕ} (w : Fin L → ZMod 2) : revWindow (revWindow w) = w := by
  funext m
  simp [revWindow]

private theorem revWindow_zero (L : ℕ) : revWindow (0 : Fin L → ZMod 2) = 0 := by
  funext m
  simp [revWindow]

/-- The sliding block code's local rule read backwards. -/
private def revCode {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2) : (Fin L → ZMod 2) → ZMod 2 :=
  fun w => g (revWindow w)

private theorem revCode_zero {L : ℕ} {g : (Fin L → ZMod 2) → ZMod 2} (hg : g 0 = 0) :
    revCode g 0 = 0 := by
  simp [revCode, revWindow_zero, hg]

/-- **The code of the mirror image is the code read backwards, mirrored.** -/
private theorem blockCode_mirror216 {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (z : FiniteConfiguration) (i : ℤ) :
    FiniteConfiguration.blockCode L g hg (mirror216 z) i =
      FiniteConfiguration.blockCode L (revCode g) (revCode_zero hg) z (-i - L + 1) := by
  rw [FiniteConfiguration.blockCode_apply, FiniteConfiguration.blockCode_apply]
  unfold revCode revWindow
  congr 1
  funext m
  rw [mirror216_apply]
  congr 1
  have := m.isLt
  rw [Fin.val_rev]
  omega

/-- A window has no `011`: its reading backwards has no `110`. -/
private def No011 {L : ℕ} (w : Fin L → ZMod 2) : Prop := No110 (revWindow w)

/-- **At table `216` the code's local rule vanishes on every window with no `011`**, the mirror of
`vanish202`: the mirror images of the linking states of the windows read backwards link the
windows. -/
private theorem vanish216 (n : ℕ) {L : ℕ} (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    (hmerge : ∀ T : ℕ, ∀ x ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam,
      ∀ y ∈ lightCone n T ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam,
      Nonautonomous.Merges (LocalRule.finRule f216 hq216) x y →
        FiniteConfiguration.blockCode L g hg x = FiniteConfiguration.blockCode L g hg y)
    (w : Fin L → ZMod 2) (hno : No011 w) : g w = 0 := by
  have hmem : ∀ v : Fin L → ZMod 2, mirror216 (linkState202 v) ∈ lightCone n (L + 4 + 1) ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam := by
    intro v
    refine ⟨mem_lightCone_of_bound n (L + 4) _ fun i hi => ?_, ?_⟩
    · rw [mirror216_apply] at hi
      have := linkState202_support v (-i) hi
      omega
    · rw [growingPart_f216_eq]
      refine ⟨-1, ?_, ?_⟩
      · rw [mirror216_apply, neg_neg]
        exact (linkState202_eq_one_iff v 1).mpr (Or.inl (Or.inr (Or.inl rfl)))
      · rw [mirror216_apply, show -(-1 + 1) = (0 : ℤ) by ring]
        exact (linkState202_eq_one_iff v 0).mpr (Or.inl (Or.inl rfl))
  obtain ⟨k, hk⟩ := merges_link hno
  have hm : Nonautonomous.Merges (LocalRule.finRule f216 hq216)
      (mirror216 (linkState202 (revWindow w))) (mirror216 (linkState202 0)) :=
    ⟨k, by rw [iterate_mirror216, iterate_mirror216, hk]⟩
  have h := reading_eq_of_merge n g hg hmerge (L + 4 + 1) (hmem (revWindow w)) (hmem 0) hm
    (-(L : ℤ) - 2)
  have hrev : ∀ k : Fin L, -(-(L : ℤ) - 2 + (k : ℕ)) = 3 + ((Fin.rev k : Fin L) : ℕ) := by
    intro k
    rw [Fin.val_rev]
    have := k.isLt
    omega
  have ea : (fun k : Fin L => mirror216 (linkState202 (revWindow w)) (-(L : ℤ) - 2 + (k : ℕ))) =
      w := by
    funext k
    rw [mirror216_apply, hrev, linkState202_apply_mid]
    simp [revWindow]
  have eb : (fun k : Fin L => mirror216 (linkState202 (0 : Fin L → ZMod 2))
      (-(L : ℤ) - 2 + (k : ℕ))) = 0 := by
    funext k
    rw [mirror216_apply, hrev, linkState202_apply_mid]
    rfl
  rw [ea, eb] at h
  rw [h, hg]

/-- **The readings after `k + 1` and after `k` steps agree**, for some `k` the same for every code,
at every state, when the code's local rule vanishes on the windows with no `011`. -/
private theorem reading216 {L : ℕ} (u : FiniteConfiguration) :
    ∃ k, ∀ (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0), (∀ w, No011 w → g w = 0) →
      FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f216 hq216)^[k + 1] u) =
        FiniteConfiguration.blockCode L g hg ((LocalRule.finRule f216 hq216)^[k] u) := by
  obtain ⟨k, hk'⟩ := reading202 (L := L) (mirror216 u)
  refine ⟨k, fun g hg hwin => ?_⟩
  have hk := hk' (revCode g) (revCode_zero hg)
    (fun w hw => hwin (revWindow w) (by unfold No011; rw [revWindow_revWindow]; exact hw))
  have e : ∀ m, (LocalRule.finRule f216 hq216)^[m] u =
      mirror216 ((LocalRule.finRule f202 hq202)^[m] (mirror216 u)) := fun m => by
    rw [← iterate_mirror216, mirror216_mirror216]
  rw [e, e]
  ext i
  rw [blockCode_mirror216, blockCode_mirror216]
  exact congrArg (fun y : FiniteConfiguration => y (-i - L + 1)) hk

/-! ## The statements at table `216` -/

/-- **Table `216` fixes every reading of a conserved code under an injective law**: the statement
of `blockCode_finRule_eq_of_injective_law_f202` at table `216`, the mirror image of table `202`,
whose code marks the pattern `011`. -/
theorem blockCode_finRule_eq_of_injective_law_f216 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f216 hq216) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam) :
    FiniteConfiguration.blockCode L g hg (LocalRule.finRule f216 hq216 s) =
      FiniteConfiguration.blockCode L g hg s := by
  have hadv := Nonautonomous.positivelyInvariant_growingPart
    (size := FiniteConfiguration.diam) (positivelyInvariant_lightCone_finRule f216 hq216 n)
  obtain ⟨k, hk'⟩ := reading216 (L := L) s
  have hk := hk' g hg (vanish216 n g hg (Nonautonomous.Semiconj.merges_invariant hF hadv hsq))
  refine Nonautonomous.Semiconj.eq_of_iterate_eq hF hadv hsq hs k 1 ?_
  rw [← Function.iterate_add_apply]
  exact hk

/-- **The law is the identity on the image of the code**: at table `216`, with the hypotheses of
`blockCode_finRule_eq_of_injective_law_f216`, the injective law fixes the code of every state of the
fiber. -/
theorem law_apply_blockCode_eq_of_injective_law_f216 (n : ℕ) {L : ℕ}
    (g : (Fin L → ZMod 2) → ZMod 2) (hg : g 0 = 0)
    {F : FiniteConfiguration → FiniteConfiguration} (hF : Function.Injective F)
    (hsq : Nonautonomous.Semiconj (LocalRule.finRule f216 hq216) F
      (fun _ => FiniteConfiguration.blockCode L g hg)
      (fun t => lightCone n t ∩
        Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam))
    (t : ℕ) (s : FiniteConfiguration)
    (hs : s ∈ lightCone n t ∩
      Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam) :
    F (FiniteConfiguration.blockCode L g hg s) = FiniteConfiguration.blockCode L g hg s :=
  (hsq t s hs).symm.trans (blockCode_finRule_eq_of_injective_law_f216 n g hg hF hsq t s hs)

/-- **The hypotheses hold together**, at table `216` with the code of the pattern `011`, which is
not zero, and the identity as the law: the statement of
`blockCode_finRule_eq_of_injective_law_f202_nonvacuous` at table `216`. -/
theorem blockCode_finRule_eq_of_injective_law_f216_nonvacuous (n : ℕ) :
    (∃ w : Fin 3 → ZMod 2, codeF216 w ≠ 0) ∧ codeF216 0 = 0 ∧
      Function.Injective (id : FiniteConfiguration → FiniteConfiguration) ∧
      Nonautonomous.Semiconj (LocalRule.finRule f216 hq216) id
        (fun _ => FiniteConfiguration.blockCode 3 codeF216 codeF216_zero)
        (fun t => lightCone n t ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam) ∧
      Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single (1 : ℤ) (1 : ZMod 2) ∈
        lightCone n 2 ∩
          Nonautonomous.GrowingPart (LocalRule.finRule f216 hq216) FiniteConfiguration.diam := by
  refine ⟨⟨fun k => if k = 0 then 0 else 1, by decide⟩, codeF216_zero, Function.injective_id,
    fun t s _ => blockCode_finRule_f216 s, ?_, ?_⟩
  · intro i hi
    have h01 : i = 0 ∨ i = 1 := by
      by_contra hne
      push Not at hne
      exact (Finsupp.mem_support_iff.mp hi) (by
        simp [Ne.symm hne.1, Ne.symm hne.2])
    push_cast
    rcases h01 with rfl | rfl <;> omega
  · rw [growingPart_f216_eq]
    exact ⟨0, by simp, by simp⟩

end ECA

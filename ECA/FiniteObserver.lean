module

public import Combinatorics.LinearlyRecurrentWord
public import ECA.ObservedColumn
public import ECA.Rule150Rays
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# A finite-state observer at a linearly recurrent word, and at a column of rule `150`
([RuleSpace] §4)

An **observer** with a set of states `σ` predicts the next letter of a word from its present state,
then reads the letter and moves. At a linearly recurrent word with no period the errors of every
observer with finitely many states are at least a fixed fraction of the letters read, the fraction
falling with the number of states, and some observer with of order `N` states errs on at most a
fraction of order `1 / N`. The column of rule `150` at cell `1` from the single seed is such a
word, with constant `8`: its letter at time `t` is the parity of the exponent of `2` in `t + 1`.
That the column is this word is in Wolfram, S. (2002), *A New Kind of Science*, note to rule `150`,
p. 885.

## Main results

* `observerState`, `observerErrors` — the run of an observer and the letters it predicts wrongly.
* `div_le_observerErrors` — with `S` states, at least one error in any `(L + 1) * S + L` letters.
* `exists_observerErrors_mul_le` — for every `N` an observer with at most `2 * (L + 1) * N` states
  and, at every time `t`, errors times `N` at most `4 * L ^ 2 * t + 2 * L * N`.
* `observedColumn_f150_single_one` — the column doubles: `0` at even times, and at time `2 * t + 1`
  the complement of the letter at `t`.
* `linearlyRecurrent_observedColumn_f150_single_one`,
  `not_periodic_observedColumn_f150_single_one` — the column is linearly recurrent with constant
  `8` and has no period.
* `observerErrors_observedColumn_f150_single_one` — both bounds at the column, where the
  hypotheses of both are met.
-/

@[expose] public section

namespace ECA

open LocalRule

/-! ## The observer -/

/-- The state of the observer before it reads the letter at `t`. -/
def observerState {σ α : Type*} (δ : σ → α → σ) (q : σ) (s : ℕ → α) : ℕ → σ
  | 0 => q
  | t + 1 => δ (observerState δ q s t) (s t)

/-- The number of letters before `t` the observer predicts wrongly. -/
def observerErrors {σ α : Type*} [DecidableEq α] (δ : σ → α → σ) (o : σ → α) (q : σ) (s : ℕ → α)
    (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun i => o (observerState δ q s i) ≠ s i).card

/-! ## The errors no finite observer avoids -/

/-- On a stretch of `(L + 1) * S + L` letters, `S` the number of states, the observer errs. -/
private theorem exists_observer_error {σ α : Type*} [Fintype σ] {L : ℕ} {s : ℕ → α}
    (hs : LinearlyRecurrent L s) (hp : ¬ ∃ g, 0 < g ∧ ∀ i, s (i + g) = s i) (δ : σ → α → σ)
    (o : σ → α) (q : σ) (a : ℕ) :
    ∃ i, a ≤ i ∧ i < a + ((L + 1) * Fintype.card σ + L) ∧ o (observerState δ q s i) ≠ s i := by
  by_contra hcon
  have hok : ∀ i, a ≤ i → i < a + ((L + 1) * Fintype.card σ + L) →
      o (observerState δ q s i) = s i := fun i h1 h2 => by
    by_contra h
    exact hcon ⟨i, h1, h2, h⟩
  set S := Fintype.card σ with hS
  set x := observerState δ q s with hx
  obtain ⟨j, g, hg, hjg, heq⟩ : ∃ j g, 0 < g ∧ j + g ≤ S ∧ x (a + j) = x (a + j + g) := by
    obtain ⟨u, v, huv, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun u : Fin (S + 1) => x (a + u)) (by rw [Fintype.card_fin, ← hS]; omega)
    have hne : (u : ℕ) ≠ v := fun e => huv (Fin.ext e)
    have hu := u.isLt
    have hv := v.isLt
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨u, v - u, by omega, by omega, ?_⟩
      rw [show a + (u : ℕ) + ((v : ℕ) - u) = a + v by omega]
      exact h
    · refine ⟨v, u - v, by omega, by omega, ?_⟩
      rw [show a + (v : ℕ) + ((u : ℕ) - v) = a + u by omega]
      exact h.symm
  have hSB : S ≤ (L + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos L)
  have hstates : ∀ m, j + g + m < (L + 1) * S + L + 1 → x (a + j + m) = x (a + j + g + m) := by
    intro m
    induction m with
    | zero => exact fun _ => heq
    | succ m ih =>
      intro hm
      have h1 := hok (a + j + m) (by omega) (by omega)
      have h2 := hok (a + j + g + m) (by omega) (by omega)
      have h3 := ih (by omega)
      change δ (x (a + j + m)) (s (a + j + m)) = δ (x (a + j + g + m)) (s (a + j + g + m))
      rw [← h1, ← h2, h3]
  have hper : ∀ k, a + j ≤ k → k < a + j + ((L + 1) * S + L - j - g) → s (k + g) = s k := by
    intro k hk hk'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 := hok (a + j + m) (by omega) (by omega)
    have h2 := hok (a + j + g + m) (by omega) (by omega)
    rw [show a + j + m + g = a + j + g + m by omega, ← h1, ← h2, hstates m (by omega)]
  have hlt := hs.lt_of_period_stretch hp hg hper
  have h1 : (L + 1) * (j + g) ≤ (L + 1) * S := Nat.mul_le_mul_left _ hjg
  have h2 : (L + 1) * (j + g) = L * j + L * g + j + g := by ring
  have h3 : L * (g + 1) = L * g + L := by ring
  omega

/-- **At a linearly recurrent word with no period every finite observer errs at least once in any
`(L + 1) * S + L` letters**, `S` its number of states. -/
theorem div_le_observerErrors {σ α : Type*} [Fintype σ] [DecidableEq α] {L : ℕ} {s : ℕ → α}
    (hs : LinearlyRecurrent L s) (hp : ¬ ∃ g, 0 < g ∧ ∀ i, s (i + g) = s i) (δ : σ → α → σ)
    (o : σ → α) (q : σ) (t : ℕ) :
    t / ((L + 1) * Fintype.card σ + L) ≤ observerErrors δ o q s t := by
  set B := (L + 1) * Fintype.card σ + L with hB
  choose e he1 he2 he3 using fun m : ℕ => exists_observer_error hs hp δ o q (m * B)
  rw [← hB] at he2
  have he2' : ∀ m, e m < (m + 1) * B := fun m => by
    rw [Nat.add_mul, one_mul]
    exact he2 m
  have hmono : StrictMono e := fun m n h =>
    (he2' m).trans_le ((Nat.mul_le_mul_right B h).trans (he1 n))
  refine le_trans (by simp) (Finset.card_le_card_of_injOn e (s := Finset.range (t / B))
    (fun m hm => ?_) hmono.injective.injOn)
  rw [Finset.coe_filter]
  refine ⟨Finset.mem_range.2 ?_, he3 m⟩
  have hm' : m + 1 ≤ t / B := Finset.mem_range.1 hm
  exact (he2' m).trans_le ((Nat.mul_le_mul_right B hm').trans (Nat.div_mul_le_self t B))

/-! ## An observer that remembers the last `n` letters -/

/-- The factors of length `n`. -/
private def factorsOf {α : Type*} (s : ℕ → α) (n : ℕ) : Set (Fin n → α) :=
  {w | ∃ i, ∀ m : Fin n, w m = s (i + m)}

/-- The factor of length `n` at `i`. -/
private def factorAt {α : Type*} (s : ℕ → α) (n i : ℕ) : Fin n → α := fun m => s (i + m)

private theorem factorAt_mem {α : Type*} (s : ℕ → α) (n i : ℕ) : factorAt s n i ∈ factorsOf s n :=
  ⟨i, fun _ => rfl⟩

/-- The factors of length `n` followed by two different letters somewhere in the word. -/
private def specialFactors {α : Type*} (s : ℕ → α) (n : ℕ) : Set (Fin n → α) :=
  {w | ∃ i j, factorAt s n i = w ∧ factorAt s n j = w ∧ s (i + n) ≠ s (j + n)}

private theorem specialFactors_subset {α : Type*} (s : ℕ → α) (n : ℕ) :
    specialFactors s n ⊆ factorsOf s n := by
  rintro w ⟨i, -, rfl, -⟩
  exact factorAt_mem s n i

private theorem ncard_factorsOf_add_special_le {α : Type*} {s : ℕ → α} {n : ℕ}
    (hfin : (factorsOf s (n + 1)).Finite) :
    (factorsOf s n).ncard + (specialFactors s n).ncard ≤ (factorsOf s (n + 1)).ncard := by
  classical
  choose at_ hat using fun w : factorsOf s n => w.property
  have hat' : ∀ w : factorsOf s n, factorAt s n (at_ w) = w.val := fun w =>
    funext fun m => (hat w m).symm
  set P : Set (Fin (n + 1) → α) := Set.range fun w => factorAt s (n + 1) (at_ w) with hP
  have hinit : ∀ i, Fin.init (factorAt s (n + 1) i) = factorAt s n i := fun i => rfl
  have hPsub : P ⊆ factorsOf s (n + 1) := by
    rintro _ ⟨w, rfl⟩
    exact factorAt_mem _ _ _
  have hPcard : (factorsOf s n).ncard ≤ P.ncard := by
    have hsub : factorsOf s n ⊆ Fin.init '' P := fun w hw =>
      ⟨_, ⟨⟨w, hw⟩, rfl⟩, by rw [hinit, hat']⟩
    exact (Set.ncard_le_ncard hsub ((hfin.subset hPsub).image _)).trans
      (Set.ncard_image_le (hfin.subset hPsub))
  have hScard : (specialFactors s n).ncard ≤ (factorsOf s (n + 1) \ P).ncard := by
    have hsub : specialFactors s n ⊆ Fin.init '' (factorsOf s (n + 1) \ P) := by
      intro w hw
      have hw' := specialFactors_subset s n hw
      obtain ⟨i, j, hi, hj, hne⟩ := hw
      obtain ⟨k, hk, hkne⟩ : ∃ k, factorAt s n k = w ∧ s (k + n) ≠ s (at_ ⟨w, hw'⟩ + n) := by
        by_cases h : s (i + n) = s (at_ ⟨w, hw'⟩ + n)
        · exact ⟨j, hj, fun h' => hne (h.trans h'.symm)⟩
        · exact ⟨i, hi, h⟩
      refine ⟨factorAt s (n + 1) k, ⟨factorAt_mem _ _ _, ?_⟩, by rw [hinit, hk]⟩
      rintro ⟨v, hv⟩
      have hvw : v = ⟨w, hw'⟩ := by
        refine Subtype.ext ?_
        have := congrArg Fin.init hv
        rwa [hinit, hinit, hat', hk] at this
      subst hvw
      exact hkne (congrFun hv (Fin.last n)).symm
    exact (Set.ncard_le_ncard hsub (hfin.sdiff.image _)).trans (Set.ncard_image_le hfin.sdiff)
  have := Set.ncard_sdiff_add_ncard_of_subset hPsub hfin
  omega

/-- A length in `[N, 2 * N)` at which at most `2 * L` factors are followed by two letters. -/
private theorem exists_length_few_special {α : Type*} {L : ℕ} {s : ℕ → α}
    (hs : LinearlyRecurrent L s) {N : ℕ} (hN : 0 < N) :
    ∃ n, N ≤ n ∧ n < 2 * N ∧ (specialFactors s n).ncard ≤ 2 * L := by
  by_contra hcon
  have hstep : ∀ k, k ≤ N → (2 * L + 1) * k ≤ (factorsOf s (N + k)).ncard := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : 2 * L < (specialFactors s (N + k)).ncard := by
        by_contra h
        exact hcon ⟨N + k, by omega, by omega, by omega⟩
      have h3 := ncard_factorsOf_add_special_le
        (s := s) (n := N + k) (hs.ncard_factors_le (Nat.succ_pos _)).2
      rw [Nat.mul_add, mul_one, ← add_assoc N k 1]
      omega
  have h1 := hstep N le_rfl
  have h2 : (factorsOf s (N + N)).ncard ≤ L * (N + N) :=
    (hs.ncard_factors_le (n := N + N) (by omega)).1
  have h3 : (2 * L + 1) * N = L * (N + N) + N := by ring
  omega

/-- Starts before `t` at pairwise distances `g` with `N ≤ M * g` are few. -/
private theorem card_mul_le_of_separated (A : Finset ℕ) {M N t : ℕ} (hN : 0 < N)
    (hA : ∀ a ∈ A, a < t) (hsep : ∀ a ∈ A, ∀ b ∈ A, a < b → N ≤ M * (b - a)) :
    A.card * N ≤ M * t + N := by
  have hmono : ∀ a ∈ A, ∀ b ∈ A, a < b → M * a / N < M * b / N := by
    intro a ha b hb hab
    have h1 := hsep a ha b hb hab
    have h2 : M * b = M * a + M * (b - a) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hab.le]
    calc M * a / N < M * a / N + 1 := Nat.lt_succ_self _
      _ = (M * a + N) / N := (Nat.add_div_right _ hN).symm
      _ ≤ M * b / N := Nat.div_le_div_right (by omega)
  have hcard : A.card ≤ M * t / N + 1 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun a => M * a / N)
      (t := Finset.range (M * t / N + 1)) (fun a ha => ?_) (fun a ha b hb h => ?_))
      (Finset.card_range _).le
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.mul_le_mul_left M (hA a ha).le)))
    · rcases lt_trichotomy a b with hab | hab | hab
      · exact absurd h (hmono a ha b hb hab).ne
      · exact hab
      · exact absurd h (hmono b hb a ha hab).ne'
  refine (Nat.mul_le_mul_right N hcard).trans ?_
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) N

/-- Renaming the states of an observer changes none of its errors. -/
private theorem observerErrors_equiv {σ τ α : Type*} [DecidableEq α] (e : σ ≃ τ) (δ : σ → α → σ)
    (o : σ → α) (q : σ) (s : ℕ → α) (t : ℕ) :
    observerErrors (fun x a => e (δ (e.symm x) a)) (fun x => o (e.symm x)) (e q) s t =
      observerErrors δ o q s t := by
  have h : ∀ i, observerState (fun x a => e (δ (e.symm x) a)) (e q) s i =
      e (observerState δ q s i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp only [observerState, ih, Equiv.symm_apply_apply]
  simp only [observerErrors, h, Equiv.symm_apply_apply]

/-- The observer whose states are the prefixes of length less than `n` and the factors of length
`n`: it errs only after a factor followed by two letters. -/
private theorem exists_window_observer {α : Type*} {L : ℕ} {s : ℕ → α}
    (hs : LinearlyRecurrent L s) {n : ℕ} (hn : 0 < n) :
    ∃ (σ : Type) (_ : Fintype σ), Fintype.card σ ≤ n + L * n ∧
      ∃ (δ : σ → α → σ) (o : σ → α) (q : σ), ∀ t i, i < t →
        o (observerState δ q s i) ≠ s i → n ≤ i ∧ factorAt s n (i - n) ∈ specialFactors s n := by
  classical
  obtain ⟨hcard, hfin⟩ := hs.ncard_factors_le hn
  have : Fintype (factorsOf s n) := Set.Finite.fintype hfin
  have hF : Fintype.card (factorsOf s n) ≤ L * n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard
  let e := Fintype.equivFin (factorsOf s n)
  choose at_ hat using fun w : factorsOf s n => w.property
  have hat' : ∀ w : factorsOf s n, factorAt s n (at_ w) = w.val := fun w =>
    funext fun m => (hat w m).symm
  let code : ℕ → Fin (Fintype.card (factorsOf s n)) := fun i => e ⟨_, factorAt_mem s n i⟩
  let next : Fin (Fintype.card (factorsOf s n)) → α := fun c => s (at_ (e.symm c) + n)
  let shift : (Fin n → α) → α → Fin n → α := fun w a m =>
    if h : (m : ℕ) + 1 < n then w ⟨m + 1, h⟩ else a
  let δ : Fin n ⊕ Fin (Fintype.card (factorsOf s n)) → α →
      Fin n ⊕ Fin (Fintype.card (factorsOf s n)) := fun x a =>
    match x with
    | .inl m => if h : (m : ℕ) + 1 < n then .inl ⟨m + 1, h⟩ else .inr (code 0)
    | .inr c =>
      if h : shift (e.symm c).val a ∈ factorsOf s n then .inr (e ⟨_, h⟩) else .inr c
  let o : Fin n ⊕ Fin (Fintype.card (factorsOf s n)) → α := Sum.elim (fun m => s m) next
  have hrun : ∀ i, observerState δ (.inl ⟨0, hn⟩) s i =
      if h : i < n then .inl ⟨i, h⟩ else .inr (code (i - n)) := by
    intro i
    induction i with
    | zero => simp [observerState, hn]
    | succ i ih =>
      rw [observerState, ih]
      by_cases h : i < n
      · rw [dite_eq_left h]
        by_cases h' : i + 1 < n
        · simp only [δ, dite_eq_left h']
        · simp only [δ, dite_eq_right h', show i + 1 - n = 0 by omega]
      · have h' : ¬ i + 1 < n := by omega
        rw [dite_eq_right h, dite_eq_right h']
        have hsh : shift (e.symm (code (i - n))).val (s i) = factorAt s n (i + 1 - n) := by
          funext m
          simp only [code, Equiv.symm_apply_apply, shift, factorAt]
          have hm := m.isLt
          split_ifs with h2
          · change s (i - n + ((m : ℕ) + 1)) = s (i + 1 - n + m)
            congr 1
            omega
          · congr 1
            omega
        have hmem : shift (e.symm (code (i - n))).val (s i) ∈ factorsOf s n := by
          rw [hsh]
          exact factorAt_mem _ _ _
        simp only [δ, dite_eq_left hmem, code]
        exact congrArg (fun w => Sum.inr (e w)) (Subtype.ext hsh)
  refine ⟨Fin n ⊕ Fin (Fintype.card (factorsOf s n)), inferInstance, ?_, δ, o, .inl ⟨0, hn⟩,
    fun t i _ herr => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [hrun] at herr
    by_cases h : i < n
    · rw [dite_eq_left h] at herr
      exact absurd rfl herr
    · rw [dite_eq_right h] at herr
      refine ⟨by omega, at_ (e.symm (code (i - n))), i - n, ?_, rfl, ?_⟩
      · rw [hat']
        simp only [code, Equiv.symm_apply_apply]
      · rw [show i - n + n = i by omega]
        exact herr

/-- **At a linearly recurrent word with no period some observer with at most `2 * (L + 1) * N`
states errs on a fraction of order `1 / N` of the letters.** -/
theorem exists_observerErrors_mul_le {α : Type*} [DecidableEq α] {L : ℕ} {s : ℕ → α}
    (hs : LinearlyRecurrent L s) (hp : ¬ ∃ g, 0 < g ∧ ∀ i, s (i + g) = s i) {N : ℕ}
    (hN : 0 < N) :
    ∃ k, k ≤ 2 * (L + 1) * N ∧ ∃ (δ : Fin k → α → Fin k) (o : Fin k → α) (q : Fin k),
      ∀ t, observerErrors δ o q s t * N ≤ 4 * L ^ 2 * t + 2 * L * N := by
  classical
  rcases lt_or_ge N L with hNL | hLN
  · refine ⟨1, Nat.mul_pos (by omega) hN, fun _ _ => 0, fun _ => s 0, 0, fun t => ?_⟩
    have h1 : observerErrors (fun _ _ => (0 : Fin 1)) (fun _ => s 0) 0 s t ≤ t :=
      (Finset.card_filter_le _ _).trans (Finset.card_range t).le
    have h2 : N ≤ 4 * L ^ 2 := by
      have : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
      omega
    calc _ ≤ t * (4 * L ^ 2) := Nat.mul_le_mul h1 h2
      _ = 4 * L ^ 2 * t := Nat.mul_comm _ _
      _ ≤ _ := Nat.le_add_right _ _
  obtain ⟨n, hNn, hn2, hspec⟩ := exists_length_few_special hs hN
  have hn : 0 < n := by omega
  obtain ⟨σ, _, hσ, δ, o, q, herr⟩ := exists_window_observer hs hn
  refine ⟨Fintype.card σ, ?_, fun x a => Fintype.equivFin σ (δ ((Fintype.equivFin σ).symm x) a),
    fun x => o ((Fintype.equivFin σ).symm x), Fintype.equivFin σ q, fun t => ?_⟩
  · refine hσ.trans ?_
    have h1 : n + L * n = (L + 1) * n := by ring
    have h2 : 2 * (L + 1) * N = (L + 1) * (2 * N) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ hn2.le
  rw [observerErrors_equiv]
  have hSfin : (specialFactors s n).Finite :=
    (hs.ncard_factors_le hn).2.subset (specialFactors_subset s n)
  set W := hSfin.toFinset with hW
  set occ : (Fin n → α) → Finset ℕ := fun w => (Finset.range t).filter fun j => factorAt s n j = w
    with hocc
  have hsub : ((Finset.range t).filter fun i => o (observerState δ q s i) ≠ s i) ⊆
      (W.biUnion occ).image (· + n) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hni, hmem⟩ := herr t i hi.1 hi.2
    refine Finset.mem_image.2 ⟨i - n, Finset.mem_biUnion.2 ⟨_, hSfin.mem_toFinset.2 hmem, ?_⟩,
      by omega⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), rfl⟩
  have hone : ∀ w ∈ W, (occ w).card * N ≤ 2 * L * t + N := by
    intro w _
    refine card_mul_le_of_separated _ hN
      (fun a ha => Finset.mem_range.1 (Finset.mem_filter.1 ha).1) fun a ha b hb hab => ?_
    have heq : factorAt s n b = factorAt s n a :=
      (Finset.mem_filter.1 hb).2.trans (Finset.mem_filter.1 ha).2.symm
    have hper : ∀ k, a ≤ k → k < a + n → s (k + (b - a)) = s k := by
      intro k hk hk'
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have := congrFun heq ⟨m, by omega⟩
      rwa [show a + m + (b - a) = b + m by omega]
    have h1 := hs.lt_of_period_stretch hp (by omega : 0 < b - a) hper
    have h2 : L * (b - a + 1) ≤ 2 * L * (b - a) := by
      rw [mul_comm 2 L, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hWcard : W.card ≤ 2 * L := by
    rw [hW, ← Set.ncard_eq_toFinset_card _ hSfin]
    exact hspec
  calc observerErrors δ o q s t * N
      ≤ (∑ w ∈ W, (occ w).card) * N :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans Finset.card_biUnion_le))
    _ = ∑ w ∈ W, (occ w).card * N := Finset.sum_mul _ _ _
    _ ≤ ∑ _w ∈ W, (2 * L * t + N) := Finset.sum_le_sum hone
    _ = W.card * (2 * L * t + N) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * L * (2 * L * t + N) := Nat.mul_le_mul_right _ hWcard
    _ = 4 * L ^ 2 * t + 2 * L * N := by ring

/-! ## The column of rule `150` at cell `1` -/

/-- The column of rule `150` at cell `1`, from the single seed at cell `0`. -/
local notation "c₁" =>
  observedColumn (finRule f150 hq150) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) 1

/-- Two steps of rule `150` from a state spread over the even cells are the spread of one step. -/
private theorem f150_two_steps_spread (y : FiniteConfiguration) :
    (finRule f150 hq150)^[2] (Finsupp.mapDomain (fun i : ℤ => 2 * i) y) =
      Finsupp.mapDomain (fun i : ℤ => 2 * i) (finRule f150 hq150 y) := by
  have hinj : Function.Injective (fun i : ℤ => 2 * i) := fun a b h => by
    simp only at h
    omega
  have hodd : ∀ (z : FiniteConfiguration) (m : ℤ),
      Finsupp.mapDomain (fun i : ℤ => 2 * i) z (2 * m + 1) = 0 := fun z m =>
    Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨x, hx⟩
      simp only at hx
      omega)
  ext i
  have h2 := iterate_two_pow_f150 1 (Finsupp.mapDomain (fun i : ℤ => 2 * i) y) i
  rw [pow_one, pow_one] at h2
  rw [h2]
  rcases Int.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rw [show 2 * m - 2 = 2 * (m - 1) by ring, show 2 * m + 2 = 2 * (m + 1) by ring,
      Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj,
      Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj,
      finRule_apply]
    rfl
  · rw [show 2 * m + 1 - 2 = 2 * (m - 1) + 1 by ring,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, hodd, hodd, hodd, hodd]
    simp

/-- The row at an even time is the row at half the time spread over the even cells. -/
private theorem f150_single_two_mul (t : ℕ) :
    (finRule f150 hq150)^[2 * t] (Finsupp.single (0 : ℤ) (1 : ZMod 2)) =
      Finsupp.mapDomain (fun i : ℤ => 2 * i)
        ((finRule f150 hq150)^[t] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 + 2 * t by ring, Function.iterate_add_apply, ih,
      f150_two_steps_spread, Function.iterate_succ_apply']

/-- **The column doubles**: it reads `0` at the even times, and at time `2 * t + 1` the complement
of its letter at `t`. -/
theorem observedColumn_f150_single_one (t : ℕ) : c₁ (2 * t) = 0 ∧ c₁ (2 * t + 1) = 1 + c₁ t := by
  have hinj : Function.Injective (fun i : ℤ => 2 * i) := fun a b h => by
    simp only at h
    omega
  have hodd : ∀ z : FiniteConfiguration, Finsupp.mapDomain (fun i : ℤ => 2 * i) z 1 = 0 :=
    fun z => Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨x, hx⟩
      simp only at hx
      omega)
  refine ⟨?_, ?_⟩
  · simp only [observedColumn, f150_single_two_mul, hodd]
  · simp only [observedColumn]
    rw [Function.iterate_succ_apply', f150_single_two_mul, finRule_apply]
    set y := (finRule f150 hq150)^[t] (Finsupp.single (0 : ℤ) (1 : ZMod 2)) with hy
    have h0 : Finsupp.mapDomain (fun i : ℤ => 2 * i) y (1 - 1) = y 0 := by
      rw [show (1 : ℤ) - 1 = 2 * 0 by ring, Finsupp.mapDomain_apply_of_injective hinj]
    have h2 : Finsupp.mapDomain (fun i : ℤ => 2 * i) y (1 + 1) = y 1 := by
      rw [show (1 : ℤ) + 1 = 2 * 1 by ring, Finsupp.mapDomain_apply_of_injective hinj]
    rw [h0, h2, hodd, show y 0 = 1 from f150_single_apply_zero t]
    simp [f150]

/-- Doubling raises the exponent of `2` by one. -/
private theorem factorization_two_mul {n : ℕ} (hn : n ≠ 0) :
    (2 * n).factorization 2 = n.factorization 2 + 1 := by
  rw [Nat.factorization_mul two_ne_zero hn, add_apply, Nat.prime_two.factorization_self,
    add_comm]

/-- The letter at time `t` is the parity of the exponent of `2` in `t + 1`. -/
private theorem observedColumn_f150_eq_factorization (t : ℕ) :
    c₁ t = ((t + 1).factorization 2 : ZMod 2) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · rw [(observedColumn_f150_single_one m).1,
        Nat.factorization_eq_zero_of_not_dvd (by omega), Nat.cast_zero]
    · rw [(observedColumn_f150_single_one m).2, ih m (by omega),
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        factorization_two_mul (Nat.succ_ne_zero m)]
      push_cast
      ring

/-- Among four consecutive whole numbers the exponent of `2` has both parities. -/
private theorem exists_factorization_parity {u v : ℕ} (_hv : 0 < v) :
    ∃ w, v ≤ w ∧ w < v + 4 ∧ (w.factorization 2 : ZMod 2) = (u.factorization 2 : ZMod 2) := by
  have hb : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hb (u.factorization 2 : ZMod 2) with h | h
  · obtain ⟨w, h1, h2, h3⟩ : ∃ w, v ≤ w ∧ w < v + 4 ∧ w % 2 = 1 :=
      ⟨v + (v + 1) % 2, by omega, by omega, by omega⟩
    refine ⟨w, h1, h2, ?_⟩
    rw [h, Nat.factorization_eq_zero_of_not_dvd (by omega), Nat.cast_zero]
  · obtain ⟨m, h1, h2⟩ : ∃ m, v ≤ 2 * (2 * m + 1) ∧ 2 * (2 * m + 1) < v + 4 :=
      ⟨(v + 1) / 4, by omega, by omega⟩
    refine ⟨_, h1, h2, ?_⟩
    rw [h, factorization_two_mul (by omega),
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * m + 1), zero_add,
      Nat.cast_one]

/-- **The column of rule `150` at cell `1` from the single seed is linearly recurrent** with
constant `8`. -/
theorem linearlyRecurrent_observedColumn_f150_single_one : LinearlyRecurrent 8 c₁ := by
  intro n hn i j
  obtain ⟨k, hnk, hk⟩ : ∃ k, n ≤ 2 ^ k ∧ 2 ^ k < 2 * n := by
    refine ⟨Nat.clog 2 n, Nat.le_pow_clog one_lt_two n, ?_⟩
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hn.ne') with h | h
    · simp [← h]
    · have h1 := Nat.pow_pred_clog_lt_self 2 h
      have h2 : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h2, pow_succ]
      omega
  set P := 2 ^ k with hP
  have hPpos : 0 < P := by positivity
  -- the letter at a place not divisible by `P` depends on the place modulo `P`
  have hsmall : ∀ x y : ℕ, 0 < x → ¬ P ∣ x → x % P = y % P →
      x.factorization 2 = y.factorization 2 := by
    intro x y hx hxP hxy
    have hy : y ≠ 0 := by
      rintro rfl
      exact hxP (Nat.dvd_of_mod_eq_zero (by simpa using hxy))
    have hv : ∀ d, d ≤ k → (2 ^ d ∣ x ↔ 2 ^ d ∣ y) := fun d hd =>
      Nat.ModEq.dvd_iff (Nat.ModEq.of_dvd (pow_dvd_pow 2 hd) hxy) dvd_rfl
    have hxk : x.factorization 2 < k := by
      by_contra h
      exact hxP ((Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').2 (not_lt.1 h))
    have h1 : x.factorization 2 ≤ y.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hy).1 ((hv _ hxk.le).1 (Nat.ordProj_dvd x 2))
    have h2 : ¬ x.factorization 2 + 1 ≤ y.factorization 2 := fun h => by
      have h3 : 2 ^ (x.factorization 2 + 1) ∣ y :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hy).2 h
      exact Nat.pow_succ_factorization_not_dvd hx.ne' Nat.prime_two ((hv _ hxk).2 h3)
    omega
  -- the one place of the factor divisible by `P`, if any, and the start matching its letter
  obtain ⟨d, hd1, hd2, hspecial⟩ : ∃ d : ℕ, i ≤ j % P + P * d ∧ j % P + P * d < i + 8 * n ∧
      ∀ m < n, P ∣ j + m + 1 →
        ((j % P + P * d + m + 1).factorization 2 : ZMod 2) = (j + m + 1).factorization 2 := by
    have hjmod := Nat.mod_add_div j P
    have hjlt : j % P < P := Nat.mod_lt _ hPpos
    by_cases h : ∃ m < n, P ∣ j + m + 1
    · obtain ⟨m, hm, u, hu⟩ := h
      set v := (i + m + P) / P with hv
      have hvpos : 0 < v := Nat.div_pos (by omega) hPpos
      obtain ⟨w, hw1, hw2, hw⟩ := exists_factorization_parity (u := u) hvpos
      have hvlo : i + m + 1 ≤ P * v := by
        have := Nat.lt_mul_div_succ (i + m + P) hPpos
        rw [← hv, Nat.mul_add, mul_one] at this
        omega
      have hvhi : P * v ≤ i + m + P := Nat.mul_div_le _ _
      have hPw : P * v ≤ P * w := Nat.mul_le_mul_left _ hw1
      have hPw' : P * w ≤ P * v + 3 * P := by
        rw [mul_comm 3 P, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      -- the start: the place `P * w` less the offset `m + 1`
      have hstart : j % P + m + 1 = P * ((j % P + m + 1) / P) := by
        refine (Nat.mul_div_cancel' ?_).symm
        have : P ∣ P * (j / P) + (j % P + m + 1) := by
          rw [show P * (j / P) + (j % P + m + 1) = j + m + 1 by omega, hu]
          exact dvd_mul_right _ _
        exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 this
      set e := (j % P + m + 1) / P with he
      have hew : e ≤ w := by
        have h1 : P * e < P * (w + 1) := by
          rw [Nat.mul_add, mul_one]
          omega
        exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left h1)
      have hsum : j % P + P * (w - e) + m + 1 = P * w := by
        have : P * (w - e) + P * e = P * w := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hew]
        omega
      refine ⟨w - e, by omega, by omega, fun m' hm' h' => ?_⟩
      have hmm : m' = m := by
        have h1 : (j + m' + 1) % P = (j + m + 1) % P := by
          rw [Nat.mod_eq_zero_of_dvd h', hu, Nat.mul_mod_right]
        have h2 : m' ≡ m [MOD P] := Nat.ModEq.add_left_cancel' j (Nat.ModEq.add_right_cancel' 1 h1)
        exact Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega)
      rw [hmm, hsum, hu, Nat.factorization_mul hPpos.ne' (by omega : w ≠ 0),
        Nat.factorization_mul hPpos.ne' (by rintro rfl; omega : u ≠ 0), add_apply,
        add_apply, Nat.cast_add, Nat.cast_add, hw]
    · refine ⟨(i + P - 1) / P, ?_, ?_, fun m hm h' => absurd ⟨m, hm, h'⟩ h⟩
      · have := Nat.lt_mul_div_succ (i + P - 1) hPpos
        rw [Nat.mul_add, mul_one] at this
        omega
      · have : P * ((i + P - 1) / P) ≤ i + P - 1 := Nat.mul_div_le _ _
        omega
  refine ⟨j % P + P * d, hd1, hd2, fun m hm => ?_⟩
  have hmod : (j + m + 1) % P = (j % P + P * d + m + 1) % P := by
    rw [show j % P + P * d + m + 1 = (j % P + (m + 1)) + P * d by ring,
      Nat.add_mul_mod_self_left, Nat.mod_add_mod, add_assoc]
  rw [observedColumn_f150_eq_factorization, observedColumn_f150_eq_factorization]
  by_cases h : P ∣ j + m + 1
  · exact hspecial m hm h
  · rw [hsmall _ _ (Nat.succ_pos _) h hmod]

/-- **The column of rule `150` at cell `1` from the single seed has no period.** -/
theorem not_periodic_observedColumn_f150_single_one :
    ¬ ∃ g, 0 < g ∧ ∀ i, c₁ (i + g) = c₁ i := by
  rintro ⟨g, hg, h⟩
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hg.ne'
  have hbo := Nat.odd_iff.1 hb
  -- `e` is odd and `e + b` is twice an odd number
  obtain ⟨e, m, he, hm⟩ : ∃ e m : ℕ, e % 2 = 1 ∧ e + b = 2 * (2 * m + 1) := by
    rcases (by omega : b % 4 = 1 ∨ b % 4 = 3) with h4 | h4
    · exact ⟨1, b / 4, rfl, by omega⟩
    · exact ⟨3, b / 4 + 1, rfl, by omega⟩
  have he0 : e ≠ 0 := by omega
  have hpos : 0 < 2 ^ a * e := Nat.mul_pos (by positivity) (by omega)
  have hbad := h (2 ^ a * e - 1)
  rw [observedColumn_f150_eq_factorization, observedColumn_f150_eq_factorization] at hbad
  have h1 : 2 ^ a * e - 1 + 2 ^ a * b + 1 = 2 ^ a * (2 * (2 * m + 1)) := by
    rw [← hm, Nat.mul_add]
    omega
  have h2 : 2 ^ a * e - 1 + 1 = 2 ^ a * e := by omega
  have hpa : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hpow : (2 ^ a : ℕ).factorization 2 = a := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  rw [h1, h2, Nat.factorization_mul hpa (by omega), Nat.factorization_mul hpa he0,
    add_apply, add_apply, factorization_two_mul (by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * m + 1 by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ e by omega), hpow] at hbad
  push_cast at hbad
  rw [add_zero] at hbad
  exact one_ne_zero (add_eq_left.1 hbad)

/-- **The observers at the column of rule `150` at cell `1` from the single seed**: with `S`
states at least one error in any `9 * S + 8` letters, and for every `N` an observer with at most
`18 * N` states whose errors times `N` are at most `256 * t + 16 * N`. -/
theorem observerErrors_observedColumn_f150_single_one :
    (∀ (S : ℕ) (δ : Fin S → ZMod 2 → Fin S) (o : Fin S → ZMod 2) (q : Fin S) (t : ℕ),
      t / (9 * S + 8) ≤ observerErrors δ o q c₁ t) ∧
    ∀ N, 0 < N → ∃ k, k ≤ 18 * N ∧ ∃ (δ : Fin k → ZMod 2 → Fin k) (o : Fin k → ZMod 2)
      (q : Fin k), ∀ t, observerErrors δ o q c₁ t * N ≤ 256 * t + 16 * N := by
  refine ⟨fun S δ o q t => ?_, fun N hN => ?_⟩
  · have h := div_le_observerErrors linearlyRecurrent_observedColumn_f150_single_one
      not_periodic_observedColumn_f150_single_one δ o q t
    rwa [Fintype.card_fin] at h
  · exact exists_observerErrors_mul_le linearlyRecurrent_observedColumn_f150_single_one
      not_periodic_observedColumn_f150_single_one hN

end ECA

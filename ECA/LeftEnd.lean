module

public import ECA.Rule22Parity
public import ECA.ParityEmulation

/-!
# The left end of a finite configuration, at rules `18`, `146` and `22`
([RuleSpace] §5 Proposition 5.62)

A finite configuration read from its first set cell `p` is read at `t` steps from the cell `p - t`,
where the first set cell of the `t`-th iterate stands. In that frame, at rules `18` and `146` the
cells at the odd offsets below any bound are clear from some step on. At rule `22` two steps on a
state clear at the odd cells are one step of rule `146` on its reduction, so if at some step the
first `k` cells are clear at the odd offsets, then at every later step of the same parity, from
some step on, they are clear at every offset that is not a multiple of `4`.

## Main results

* `exists_forall_odd_offset_eq_zero_f18`, `exists_forall_odd_offset_eq_zero_f146` — the left end
  comes to one parity at every width.
* `exists_forall_off_four_eq_zero_f22` — at rule `22` a left end of one parity comes to one coset
  of `4ℤ`.
-/

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## The frame that moves with the left end -/

/-- One step of a quiescent rule moves the bound of a clear left part out by at most one cell. -/
private theorem leftEnd_step (f : LocalRule) (hq : f 0 0 0 = 0) {s : FiniteConfiguration} {q : ℤ}
    (hlo : ∀ i, i < q → s i = 0) : ∀ i, i < q - 1 → finRule f hq s i = 0 := by
  intro i hi
  rw [finRule_apply, hlo (i - 1) (by omega), hlo i (by omega), hlo (i + 1) (by omega), hq]

private theorem leftEnd_clear (f : LocalRule) (hq : f 0 0 0 = 0) {s : FiniteConfiguration} {q : ℤ}
    (hlo : ∀ i, i < q → s i = 0) (t : ℕ) :
    ∀ i, i < q - t → (finRule f hq)^[t] s i = 0 := by
  induction t with
  | zero => simpa using hlo
  | succ t ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    exact leftEnd_step f hq ih i (by omega)

private theorem leftEnd_set (f : LocalRule) (hq : f 0 0 0 = 0) (h001 : f 0 0 1 = 1)
    {s : FiniteConfiguration} {q : ℤ} (hlo : ∀ i, i < q → s i = 0) (hs : s q = 1) (t : ℕ) :
    (finRule f hq)^[t] s (q - t) = 1 := by
  induction t with
  | zero => simpa using hs
  | succ t ih =>
    have hc := leftEnd_clear f hq hlo t
    rw [Function.iterate_succ_apply', finRule_apply,
      hc (q - ((t + 1 : ℕ) : ℤ) - 1) (by omega), hc (q - ((t + 1 : ℕ) : ℤ)) (by omega),
      show q - ((t + 1 : ℕ) : ℤ) + 1 = q - t by omega, ih, h001]

/-- Two states clear left of their ends and agreeing on the first `k` cells from those ends agree
on the first `k` cells of the moving frames at every later step. -/
private theorem leftEnd_agree (f : LocalRule) (hq : f 0 0 0 = 0) {s u : FiniteConfiguration}
    {q r : ℤ} {k : ℕ} (hs : ∀ i, i < q → s i = 0) (hu : ∀ i, i < r → u i = 0)
    (h : ∀ j : ℕ, j < k → s (q + j) = u (r + j)) (n : ℕ) :
    ∀ j : ℕ, j < k → (finRule f hq)^[n] s (q - n + j) = (finRule f hq)^[n] u (r - n + j) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro j hj
    have cs := leftEnd_clear f hq hs n
    have cu := leftEnd_clear f hq hu n
    have key : ∀ d : ℕ, d ≤ 2 →
        (finRule f hq)^[n] s (q - n + j - d) = (finRule f hq)^[n] u (r - n + j - d) := by
      intro d _
      by_cases hd : d ≤ j
      · have e := ih (j - d) (by omega)
        rwa [show q - (n : ℤ) + ((j - d : ℕ) : ℤ) = q - n + j - d by omega,
          show r - (n : ℤ) + ((j - d : ℕ) : ℤ) = r - n + j - d by omega] at e
      · rw [cs _ (by omega), cu _ (by omega)]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', finRule_apply, finRule_apply,
      show q - ((n + 1 : ℕ) : ℤ) + j - 1 = q - n + j - (2 : ℕ) by omega,
      show r - ((n + 1 : ℕ) : ℤ) + j - 1 = r - n + j - (2 : ℕ) by omega,
      show q - ((n + 1 : ℕ) : ℤ) + j = q - n + j - (1 : ℕ) by omega,
      show r - ((n + 1 : ℕ) : ℤ) + j = r - n + j - (1 : ℕ) by omega,
      show q - (n : ℤ) + j - (1 : ℕ) + 1 = q - n + j - (0 : ℕ) by omega,
      show r - (n : ℤ) + j - (1 : ℕ) + 1 = r - n + j - (0 : ℕ) by omega,
      key 2 le_rfl, key 1 (by omega), key 0 (by omega)]

/-! ## Rules `18` and `146` -/

/-- The left end of a rule that sets a cell right of a clear pair, clears a cell right of a clear
cell with its own set, and adds the outer cells when the middle one is clear comes to be clear at
the odd offsets below any bound. -/
private theorem exists_forall_odd_offset_eq_zero (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : f 0 0 1 = 1) (h01 : ∀ c, f 0 1 c = 0) (h0 : ∀ a c, f a 0 c = a + c)
    (z : FiniteConfiguration) (p : ℤ) (hp : z p ≠ 0) (hlo : ∀ i, i < p → z i = 0) (k : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ j : ℕ, j < k → Odd j → (finRule f hq)^[t] z (p - t + j) = 0 := by
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have two : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  set c : ℕ → ℤ → ZMod 2 := fun t j => (finRule f hq)^[t] z (p - t + j) with hc
  have hneg : ∀ t (j : ℤ), j < 0 → c t j = 0 := fun t j hj =>
    leftEnd_clear f hq hlo t _ (by omega)
  have h00 : ∀ t, c t 0 = 1 := fun t => by
    simp only [hc, add_zero]
    exact leftEnd_set f hq h001 hlo (one _ hp) t
  have hrec : ∀ t (j : ℤ), c (t + 1) j = f (c t (j - 2)) (c t (j - 1)) (c t j) := by
    intro t j
    simp only [hc]
    rw [Function.iterate_succ_apply', finRule_apply,
      show p - ((t + 1 : ℕ) : ℤ) + j - 1 = p - t + (j - 2) by omega,
      show p - ((t + 1 : ℕ) : ℤ) + j = p - t + (j - 1) by omega,
      show p - (t : ℤ) + (j - 1) + 1 = p - t + j by omega]
  have main : ∀ i : ℕ, ∃ T : ℕ, ∀ t, T ≤ t → ∀ l : ℕ, l < i → c t (2 * l + 1) = 0 := by
    intro i
    induction i with
    | zero => exact ⟨0, fun t _ l hl => absurd hl (by omega)⟩
    | succ i ih =>
      obtain ⟨T, hT⟩ := ih
      -- the cell left of an even offset is clear
      have hleft : ∀ t, T ≤ t → ∀ m : ℕ, m ≤ i → c t (2 * m - 1) = 0 := by
        intro t ht m hm
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact hneg t _ (by omega)
        · have := hT t ht (m - 1) (by omega)
          rwa [show (2 : ℤ) * ((m - 1 : ℕ) : ℤ) + 1 = 2 * m - 1 by omega] at this
      have heven : ∀ t, T ≤ t → ∀ m : ℕ, m ≤ i →
          c (t + 1) (2 * m) = c t (2 * m - 2) + c t (2 * m) := by
        intro t ht m hm
        rw [hrec, hleft t ht m hm, h0]
      have hodd : ∀ t, T ≤ t → c (t + 1) (2 * i + 1) = f 0 (c t (2 * i)) (c t (2 * i + 1)) := by
        intro t ht
        rw [hrec, show (2 : ℤ) * i + 1 - 2 = 2 * i - 1 by ring,
          show (2 : ℤ) * i + 1 - 1 = 2 * i by ring, hleft t ht i le_rfl]
      -- the cell at offset `2 * i` is set within `i` steps
      have hset : ∃ t0, T ≤ t0 ∧ t0 ≤ T + i ∧ c t0 (2 * i) = 1 := by
        set m := Nat.findGreatest (fun m : ℕ => c T (2 * m) = 1) i with hm
        have hmi : m ≤ i := Nat.findGreatest_le i
        have hm1 : c T (2 * m) = 1 :=
          Nat.findGreatest_spec (P := fun m : ℕ => c T (2 * m) = 1) (Nat.zero_le i)
            (by simpa using h00 T)
        have hm0 : ∀ m' : ℕ, m < m' → m' ≤ i → c T (2 * m') = 0 := fun m' h1 h2 =>
          two _ (Nat.findGreatest_is_greatest (P := fun m : ℕ => c T (2 * m) = 1) h1 h2)
        have front : ∀ s : ℕ, m + s ≤ i → c (T + s) (2 * ((m + s : ℕ) : ℤ)) = 1 ∧
            ∀ m' : ℕ, m + s < m' → m' ≤ i → c (T + s) (2 * m') = 0 := by
          intro s
          induction s with
          | zero => intro _; exact ⟨hm1, hm0⟩
          | succ s ihs =>
            intro hs
            obtain ⟨a, b⟩ := ihs (by omega)
            refine ⟨?_, fun m' h1 h2 => ?_⟩
            · rw [← Nat.add_assoc T, heven _ (by omega) _ hs,
                show (2 : ℤ) * ((m + (s + 1) : ℕ) : ℤ) - 2 = 2 * ((m + s : ℕ) : ℤ) by omega, a,
                b _ (by omega) hs, add_zero]
            · have e := b (m' - 1) (by omega) (by omega)
              rw [show (2 : ℤ) * ((m' - 1 : ℕ) : ℤ) = 2 * (m' : ℤ) - 2 by omega] at e
              rw [← Nat.add_assoc T, heven _ (by omega) _ h2, e, b m' (by omega) h2, add_zero]
        refine ⟨T + (i - m), by omega, by omega, ?_⟩
        have := (front (i - m) (by omega)).1
        rwa [show m + (i - m) = i by omega] at this
      obtain ⟨t0, ht0, ht0', hone⟩ := hset
      have hlast : ∀ d : ℕ, c (t0 + 1 + d) (2 * i + 1) = 0 := by
        intro d
        induction d with
        | zero => rw [add_zero, hodd t0 ht0, hone, h01]
        | succ d ihd =>
          rw [← Nat.add_assoc, hodd _ (by omega), ihd]
          rcases eq_or_ne (c (t0 + 1 + d) (2 * i)) 1 with h | h
          · rw [h, h01]
          · rw [two _ h, hq]
      refine ⟨T + i + 1, fun t ht l hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · exact hT t (by omega) l hl'
      · have := hlast (t - (t0 + 1))
        rwa [show t0 + 1 + (t - (t0 + 1)) = t by omega] at this
  obtain ⟨T, hT⟩ := main k
  refine ⟨T, fun t ht j hj hjodd => ?_⟩
  obtain ⟨l, rfl⟩ := hjodd
  have := hT t ht l (by omega)
  simpa only [hc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using this

/-- **At rule `18` the left end comes to one parity at every width**: read from the first set cell
of the `t`-th iterate, the cells at the odd offsets below any bound are clear from some step on
([RuleSpace] §5 Proposition 5.62). -/
theorem exists_forall_odd_offset_eq_zero_f18 (z : FiniteConfiguration) (p : ℤ)
    (hp : z p ≠ 0) (hlo : ∀ i, i < p → z i = 0) (k : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ j : ℕ, j < k → Odd j →
      (finRule f18 hq18)^[t] z (p - t + j) = 0 :=
  exists_forall_odd_offset_eq_zero f18 hq18 (by decide) (by decide) (by decide) z p hp hlo k

/-- **At rule `146` the left end comes to one parity at every width**: read from the first set cell
of the `t`-th iterate, the cells at the odd offsets below any bound are clear from some step on
([RuleSpace] §5 Proposition 5.62). -/
theorem exists_forall_odd_offset_eq_zero_f146 (z : FiniteConfiguration) (p : ℤ)
    (hp : z p ≠ 0) (hlo : ∀ i, i < p → z i = 0) (k : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ j : ℕ, j < k → Odd j →
      (finRule f146 hq146)^[t] z (p - t + j) = 0 :=
  exists_forall_odd_offset_eq_zero f146 hq146 (by decide) (by decide) (by decide) z p hp hlo k

/-! ## Rule `22` -/

/-- **At rule `22` a left end of one parity comes to one coset of `4ℤ`**: if at some step the first
`k` cells from the first set cell are clear at the odd offsets, then at every later step of the
same parity, from some step on, they are clear at every offset that is not a multiple of `4`
([RuleSpace] §5 Proposition 5.62). -/
theorem exists_forall_off_four_eq_zero_f22 (z : FiniteConfiguration) (p : ℤ)
    (hp : z p ≠ 0) (hlo : ∀ i, i < p → z i = 0) (k t₀ : ℕ)
    (hpar : ∀ j : ℕ, j < k → Odd j → (finRule f22 hq22)^[t₀] z (p - t₀ + j) = 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℕ, j < k → ¬ (4 ∣ j) →
      (finRule f22 hq22)^[t₀ + 2 * n] z (p - ((t₀ + 2 * n : ℕ) : ℤ) + j) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, fun n _ j hj => absurd hj (by omega)⟩
  have one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  set y := (finRule f22 hq22)^[t₀] z with hy
  set q : ℤ := p - t₀ with hq
  have hylo : ∀ i, i < q → y i = 0 := leftEnd_clear f22 hq22 hlo t₀
  have hyq : y q = 1 := leftEnd_set f22 hq22 (by decide) hlo (one _ hp) t₀
  -- the first `k` cells of `y`, moved to start at the cell `0`
  set w : FiniteConfiguration := Finsupp.onFinset (Finset.Ico 0 (k : ℤ))
    (fun j => if 0 ≤ j ∧ j < k then y (q + j) else 0) (fun j hj => by
      rw [Finset.mem_Ico]
      by_contra h
      exact hj (ite_eq_right h)) with hw
  have hwapp : ∀ j, w j = if 0 ≤ j ∧ j < k then y (q + j) else 0 := fun j => by
    rw [hw, Finsupp.onFinset_apply]
  have hwlo : ∀ i : ℤ, i < 0 → w i = 0 := fun i hi => by
    rw [hwapp, ite_eq_right]
    omega
  have hwodd : ∀ j : ℤ, Odd j → w j = 0 := by
    intro j hj
    rw [hwapp]
    split_ifs with h
    · have e : ((j.toNat : ℕ) : ℤ) = j := by omega
      have hn : Odd j.toNat := by
        rw [Nat.odd_iff]
        rw [Int.odd_iff] at hj
        omega
      have := hpar j.toNat (by omega) hn
      rwa [e] at this
    · rfl
  have hr0 : reduction w 0 ≠ 0 := by
    rw [reduction_apply, hwapp, ite_eq_left (by omega), show q + 2 * 0 = q by ring, hyq]
    decide
  have hrlo : ∀ i : ℤ, i < 0 → reduction w i = 0 := fun i hi => by
    rw [reduction_apply]
    exact hwlo _ (by omega)
  obtain ⟨T, hT⟩ := exists_forall_odd_offset_eq_zero_f146 (reduction w) 0 hr0 hrlo k
  refine ⟨T, fun n hn j hj h4 => ?_⟩
  have hag := leftEnd_agree f22 hq22 (s := y) (u := w) (q := q) (r := 0) (k := k) hylo hwlo
    (fun j hj => by
      rw [zero_add, hwapp, ite_eq_left (by omega)]) (2 * n) j hj
  have e : (finRule f22 hq22)^[t₀ + 2 * n] z = (finRule f22 hq22)^[2 * n] y := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  rw [e, show p - ((t₀ + 2 * n : ℕ) : ℤ) + j = q - ((2 * n : ℕ) : ℤ) + j by omega, hag]
  obtain ⟨h1, h2⟩ := finRule_f22_iterate_two_mul_reduction w hwodd n
  rcases Nat.even_or_odd j with he | ho
  · rw [Nat.even_iff] at he
    have hj2 : Odd (j / 2) := by
      rw [Nat.odd_iff]
      omega
    have h := hT n hn (j / 2) (by omega) hj2
    rw [← h2, reduction_apply] at h
    rwa [show (0 : ℤ) - ((2 * n : ℕ) : ℤ) + j = 2 * (0 - (n : ℤ) + ((j / 2 : ℕ) : ℤ)) by omega]
  · refine h1 _ ?_
    rw [Nat.odd_iff] at ho
    rw [Int.odd_iff]
    omega

/-! ## Witnesses -/

/-- The two adjacent set cells `0` and `1`. -/
private noncomputable def twoCells : FiniteConfiguration :=
  Finsupp.single 0 (1 : ZMod 2) + Finsupp.single 1 (1 : ZMod 2)

private theorem twoCells_apply (x : ℤ) : twoCells x = if x = 0 ∨ x = 1 then 1 else 0 := by
  simp only [twoCells, add_apply, Finsupp.single_apply]
  split_ifs <;> first | (exfalso; omega) | decide

private theorem twoCells_props : twoCells 0 ≠ 0 ∧ (∀ i, i < 0 → twoCells i = 0) ∧
    twoCells 1 ≠ 0 ∧ ¬ OneParity twoCells := by
  have h0 : twoCells 0 ≠ 0 := by simp [twoCells_apply]
  have h1 : twoCells 1 ≠ 0 := by simp [twoCells_apply]
  refine ⟨h0, fun i hi => ?_, h1, fun h => ?_⟩
  · rw [twoCells_apply, ite_eq_right]
    omega
  · have := h 0 1 h0 h1
    rw [Int.even_iff] at this
    omega

/-- The two adjacent cells `0` and `1`, not of one parity, meet the hypotheses on a left end, and
at rule `18` the cells at the offsets `1` and `3` are clear from some step on. -/
theorem exists_forall_odd_offset_eq_zero_f18_nonvacuous :
    ∃ (z : FiniteConfiguration) (p : ℤ), z p ≠ 0 ∧ (∀ i, i < p → z i = 0) ∧ p = 0 ∧
      z (p + 1) ≠ 0 ∧ ¬ OneParity z ∧
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ j : ℕ, j < 4 → Odd j →
        (finRule f18 hq18)^[t] z (p - t + j) = 0 := by
  obtain ⟨h0, hlo, h1, hpar⟩ := twoCells_props
  exact ⟨twoCells, 0, h0, hlo, rfl, h1, hpar,
    exists_forall_odd_offset_eq_zero_f18 twoCells 0 h0 hlo 4⟩

/-- The two adjacent cells `0` and `1`, not of one parity, meet the hypotheses on a left end, and
at rule `146` the cells at the offsets `1` and `3` are clear from some step on. -/
theorem exists_forall_odd_offset_eq_zero_f146_nonvacuous :
    ∃ (z : FiniteConfiguration) (p : ℤ), z p ≠ 0 ∧ (∀ i, i < p → z i = 0) ∧ p = 0 ∧
      z (p + 1) ≠ 0 ∧ ¬ OneParity z ∧
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ j : ℕ, j < 4 → Odd j →
        (finRule f146 hq146)^[t] z (p - t + j) = 0 := by
  obtain ⟨h0, hlo, h1, hpar⟩ := twoCells_props
  exact ⟨twoCells, 0, h0, hlo, rfl, h1, hpar,
    exists_forall_odd_offset_eq_zero_f146 twoCells 0 h0 hlo 4⟩

/-- The three adjacent set cells `0`, `1` and `2`. -/
private noncomputable def threeAdjacent : FiniteConfiguration :=
  Finsupp.single 0 (1 : ZMod 2) + Finsupp.single 1 (1 : ZMod 2) + Finsupp.single 2 (1 : ZMod 2)

private theorem threeAdjacent_apply (x : ℤ) :
    threeAdjacent x = if x = 0 ∨ x = 1 ∨ x = 2 then 1 else 0 := by
  simp only [threeAdjacent, add_apply, Finsupp.single_apply]
  split_ifs <;> first | (exfalso; omega) | decide

/-- The three adjacent cells `0`, `1` and `2` meet the hypotheses at rule `22` with the first five
cells and the step `1`, where they read `10001`, though the start itself is not clear at the odd
offsets. -/
theorem exists_forall_off_four_eq_zero_f22_nonvacuous :
    ∃ (z : FiniteConfiguration) (p : ℤ) (k t₀ : ℕ), z p ≠ 0 ∧ (∀ i, i < p → z i = 0) ∧
      (∀ j : ℕ, j < k → Odd j → (finRule f22 hq22)^[t₀] z (p - t₀ + j) = 0) ∧
      p = 0 ∧ k = 5 ∧ t₀ = 1 ∧ z (p + 1) ≠ 0 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℕ, j < k → ¬ (4 ∣ j) →
        (finRule f22 hq22)^[t₀ + 2 * n] z (p - ((t₀ + 2 * n : ℕ) : ℤ) + j) = 0 := by
  have h0 : threeAdjacent 0 ≠ 0 := by simp [threeAdjacent_apply]
  have hlo : ∀ i, i < 0 → threeAdjacent i = 0 := fun i hi => by
    rw [threeAdjacent_apply, ite_eq_right]
    omega
  have hpar : ∀ j : ℕ, j < 5 → Odd j →
      (finRule f22 hq22)^[1] threeAdjacent (0 - ((1 : ℕ) : ℤ) + j) = 0 := by
    intro j hj hjo
    have : j = 1 ∨ j = 3 := by
      rw [Nat.odd_iff] at hjo
      omega
    rcases this with rfl | rfl <;>
      rw [Function.iterate_one, finRule_apply] <;>
      simp only [threeAdjacent_apply] <;> decide
  refine ⟨threeAdjacent, 0, 5, 1, h0, hlo, hpar, rfl, rfl, rfl, by simp [threeAdjacent_apply],
    exists_forall_off_four_eq_zero_f22 threeAdjacent 0 h0 hlo 5 1 hpar⟩

end ECA

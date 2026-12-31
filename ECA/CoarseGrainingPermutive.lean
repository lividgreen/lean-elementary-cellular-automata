module

public import ECA.CoarseGraining
public import ECA.EndpointClasses
public import ECA.PersistentWord

/-!
# The supercell rule at a rule permutive at its left end

A rule `f` permutive at its left end (`LocalRule.LeftPermutive`) is, over `ZMod 2`, a rule
`f a b c = a + f 0 b c`. Its supercell rule, read through the finite rows that `N` steps of the rule
see, has the last cell of its image depend on the first cell of the second row as soon as the
quadratic term `f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1` of the rule is nonzero.

The rows are lists of cells. `LocalRule.rowStep` is one step of the rule on a finite row, which
loses its two end cells, and `LocalRule.rowTop` is the single cell left after `t` steps of a row of
`2 t + 1` cells.

## Main results

* `ECA.LocalRule.superRule_eq_rowTop` — cell `j` of the supercell rule is `rowTop` of the `2 N + 1`
  cells of the row of the three rows starting at cell `j`.
* `ECA.LocalRule.LeftPermutive.exists_preimage` — a rule permutive at its left end has a preimage of
  every row under one step, ending in any two given cells.
* `ECA.LocalRule.LeftPermutive.exists_edge` — at such a rule, with a middle cell `β` at which the
  last input changes the output, the top cell of a row of `2 t + 1` cells changes with its last cell
  for a suitable inner row, whatever the first cell is.
* `ECA.LocalRule.secondSlotSeesFirstCell_of_leftPermutive` — a rule permutive at its left end with
  the quadratic term nonzero has its supercell rule's last cell change with the first cell of the
  second row.
* `ECA.LocalRule.secondSlotSeesFirstCell_of_leftPermutive_nonvacuous` — rule `30` meets both
  hypotheses.
* `ECA.LocalRule.not_secondSlotSeesFirstCell_rule90` — the guard: the affine rule `90`, whose
  quadratic term is zero, does not.

## Scope

The theorem is a sufficient condition on the rule. Whether a rule outside the class has the property
is not stated here.
-/

@[expose] public section

namespace ECA

namespace LocalRule

/-- One step of the rule on a finite row, which loses its two end cells: cell `i` of the result is
`f` of the cells `i`, `i + 1`, `i + 2`. -/
def rowStep (f : LocalRule) : List (ZMod 2) → List (ZMod 2)
  | a :: b :: c :: r => f a b c :: rowStep f (b :: c :: r)
  | _ => []

/-- The first cell of `t` steps of the rule on a finite row: the one cell left when the row has
`2 t + 1` cells. -/
def rowTop (f : LocalRule) (t : ℕ) (w : List (ZMod 2)) : ZMod 2 :=
  ((rowStep f)^[t] w).headD 0

theorem rowStep_cons_cons_cons (f : LocalRule) (a b c : ZMod 2) (r : List (ZMod 2)) :
    rowStep f (a :: b :: c :: r) = f a b c :: rowStep f (b :: c :: r) := rfl

theorem rowStep_length (f : LocalRule) (w : List (ZMod 2)) :
    (rowStep f w).length = w.length - 2 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      cases w with
      | nil => rfl
      | cons c r =>
        rw [rowStep_cons_cons_cons, List.length_cons, ih]
        simp only [List.length_cons]
        omega

theorem rowTop_zero (f : LocalRule) (w : List (ZMod 2)) : rowTop f 0 w = w.headD 0 := rfl

theorem rowTop_succ (f : LocalRule) (t : ℕ) (w : List (ZMod 2)) :
    rowTop f (t + 1) w = rowTop f t (rowStep f w) := by
  simp only [rowTop, Function.iterate_succ_apply]

/-- A row ending in three cells `b, c, e` steps to the step of the row without `e`, followed by one
more cell. -/
theorem rowStep_append_three (f : LocalRule) (r : List (ZMod 2)) (b c e : ZMod 2) :
    rowStep f (r ++ [b, c, e]) = rowStep f (r ++ [b, c]) ++ [f b c e] := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    cases r with
    | nil => rfl
    | cons y r =>
      cases r with
      | nil => rfl
      | cons z r =>
        simp only [List.cons_append] at ih ⊢
        rw [rowStep_cons_cons_cons, rowStep_cons_cons_cons, ih]
        rfl

/-! ### The supercell rule read on finite rows -/

/-- The cells of `c` at `a, a + 1, …, a + L - 1`. -/
private def window (c : Configuration) (a : ℤ) : ℕ → List (ZMod 2)
  | 0 => []
  | L + 1 => c a :: window c (a + 1) L

private theorem window_length (c : Configuration) (a : ℤ) (L : ℕ) :
    (window c a L).length = L := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih => simp only [window, List.length_cons, ih]

private theorem window_getElem (c : Configuration) (a : ℤ) (L k : ℕ)
    (hk : k < (window c a L).length) : (window c a L)[k] = c (a + k) := by
  induction L generalizing a k with
  | zero => simp [window] at hk
  | succ L ih =>
    cases k with
    | zero => simp [window]
    | succ k =>
      simp only [window, List.getElem_cons_succ]
      rw [ih (a + 1) k (by simpa [window_length] using hk)]
      push_cast
      ring_nf

private theorem rowStep_window (f : LocalRule) (c : Configuration) (L : ℕ) (a : ℤ) :
    rowStep f (window c a (L + 2)) = window (f.lineRule c) (a + 1) L := by
  induction L generalizing a with
  | zero => rfl
  | succ L ih =>
    have h : window c a (L + 1 + 2) = c a :: window c (a + 1) (L + 2) := rfl
    have h2 : window c (a + 1) (L + 2) = c (a + 1) :: c (a + 1 + 1) :: window c (a + 1 + 1 + 1) L :=
      rfl
    rw [h, h2, rowStep_cons_cons_cons, ← h2, ih (a + 1)]
    change _ = _ :: _
    simp only [LocalRule.lineRule, add_sub_cancel_right]

private theorem lineRule_iterate_eq_rowTop (f : LocalRule) (t : ℕ) :
    ∀ (c : Configuration) (i : ℤ),
      (f.lineRule)^[t] c i = rowTop f t (window c (i - t) (2 * t + 1)) := by
  induction t with
  | zero => intro c i; simp [rowTop, window]
  | succ t ih =>
    intro c i
    rw [Function.iterate_succ_apply, ih, rowTop_succ,
      show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, rowStep_window]
    congr 2
    push_cast
    ring

private theorem superConfiguration_eq (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2) (i : ℕ)
    (hi : i < 3 * N) :
    superConfiguration N x₁ x₂ x₃ (i : ℤ) =
      (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃).getD i 0 := by
  have hc : 0 ≤ (i : ℤ) ∧ (i : ℤ) < 3 * (N : ℤ) := ⟨by positivity, by omega⟩
  unfold superConfiguration
  simp only [hc, and_self, dite_true, Int.toNat_natCast, List.getD_eq_getElem?_getD]
  by_cases h1 : i < N
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    simp [h1]
  · by_cases h2 : i < 2 * N
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
      have hlt : i - N < N := by omega
      simp only [h1, h2, List.getElem?_ofFn, dite_false, dite_true, List.length_ofFn, hlt,
        Option.getD_some]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [h1, h2, List.getElem?_ofFn, dite_false, List.length_append, List.length_ofFn]
      have hlt : i - (N + N) < N := by omega
      simp only [hlt, dite_true, Option.getD_some]
      congr 2
      omega

/-- **The supercell rule on finite rows**: cell `j` of the supercell rule is `rowTop` of the
`2 N + 1` cells, starting at cell `j`, of the three rows laid end to end. -/
theorem superRule_eq_rowTop (f : LocalRule) (N : ℕ) (x₁ x₂ x₃ : Fin N → ZMod 2) (j : Fin N) :
    f.superRule N x₁ x₂ x₃ j =
      rowTop f N (((List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃).drop j).take (2 * N + 1)) := by
  have hj := j.isLt
  unfold superRule
  rw [lineRule_iterate_eq_rowTop]
  congr 1
  rw [show ((N : ℤ) + (j : ℕ) - N) = ((j : ℕ) : ℤ) by ring]
  apply List.ext_getElem
  · simp only [window_length, List.length_take, List.length_drop, List.length_append,
      List.length_ofFn]
    omega
  · intro k hk1 hk2
    rw [window_getElem _ _ _ _ hk1, List.getElem_take, List.getElem_drop]
    have hk : k < 2 * N + 1 := by rwa [window_length] at hk1
    have hlen : (j : ℕ) + k < 3 * N := by omega
    have hlt : (j : ℕ) + k < (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃).length := by
      simp only [List.length_append, List.length_ofFn]; omega
    rw [show ((j : ℕ) : ℤ) + (k : ℤ) = (((j : ℕ) + k : ℕ) : ℤ) by push_cast; ring,
      superConfiguration_eq N x₁ x₂ x₃ _ hlen, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt]
    rfl

/-- **The last cell of the supercell rule on a given row**: if the cells of the three rows from the
last cell of the first row on are those of the list `L` of `2 N + 1` cells, the last cell of the
image is `rowTop` of `L`. -/
theorem superRule_last_eq (f : LocalRule) (N : ℕ) (hN : 1 ≤ N) (L : List (ZMod 2))
    (hL : L.length = 2 * N + 1) (x₁ x₂ x₃ : Fin N → ZMod 2)
    (h₁ : x₁ ⟨N - 1, by omega⟩ = L.getD 0 0) (h₂ : ∀ i : Fin N, x₂ i = L.getD (1 + i) 0)
    (h₃ : ∀ i : Fin N, x₃ i = L.getD (N + 1 + i) 0) :
    f.superRule N x₁ x₂ x₃ ⟨N - 1, by omega⟩ = rowTop f N L := by
  rw [superRule_eq_rowTop]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_append, List.length_ofFn, hL]
    omega
  · intro k hk1 hk2
    have hk : k < 2 * N + 1 := by omega
    have hlt : N - 1 + k < (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃).length := by
      simp only [List.length_append, List.length_ofFn]; omega
    rw [List.getElem_take, List.getElem_drop]
    simp only
    have hg : (List.ofFn x₁ ++ List.ofFn x₂ ++ List.ofFn x₃)[N - 1 + k] =
        superConfiguration N x₁ x₂ x₃ ((N - 1 + k : ℕ) : ℤ) := by
      rw [superConfiguration_eq N x₁ x₂ x₃ _ (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt]
      rfl
    rw [hg]
    have hc : 0 ≤ ((N - 1 + k : ℕ) : ℤ) ∧ ((N - 1 + k : ℕ) : ℤ) < 3 * (N : ℤ) :=
      ⟨by positivity, by omega⟩
    have hLk : L[k] = L.getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hLk]
    unfold superConfiguration
    simp only [hc, and_self, dite_true, Int.toNat_natCast]
    by_cases hA : N - 1 + k < N
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [hA, dite_true]
      simpa using h₁
    · by_cases hB : N - 1 + k < 2 * N
      · have h2 := h₂ ⟨N - 1 + k - N, by omega⟩
        simp only [hA, hB, dite_false, dite_true]
        rw [h2]
        simp only
        congr 2
        omega
      · have h3 := h₃ ⟨N - 1 + k - 2 * N, by omega⟩
        simp only [hA, hB, dite_false]
        rw [h3]
        simp only
        congr 2
        omega

/-! ### Rows of a rule permutive at its left end -/

/-- Two different cells of `ZMod 2` differ by one. -/
theorem zmod2_eq_add_one_of_ne {x y : ZMod 2} (h : x ≠ y) : y = x + 1 := by
  revert x y
  decide

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

/-- Over `ZMod 2`, a rule permutive at its left end is `f a b c = a + f 0 b c`. -/
theorem LeftPermutive.apply_eq {f : LocalRule} (hf : f.LeftPermutive) (a b c : ZMod 2) :
    f a b c = a + f 0 b c := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · simp
  · rw [add_comm]
    exact zmod2_eq_add_one_of_ne (hf b c)

/-- At a rule permutive at its left end, the top cell of a row of `2 t + 1` cells or more is
additive in its first cell. -/
theorem LeftPermutive.rowTop_cons {f : LocalRule} (hf : f.LeftPermutive) (t : ℕ) :
    ∀ (a : ZMod 2) (r : List (ZMod 2)), 2 * t ≤ r.length →
      rowTop f t (a :: r) = a + rowTop f t (0 :: r) := by
  induction t with
  | zero => intro a r _; simp [rowTop_zero]
  | succ t ih =>
    intro a r hr
    rcases r with _ | ⟨y, _ | ⟨z, r'⟩⟩
    · exfalso; simp only [List.length_nil] at hr; omega
    · exfalso; simp only [List.length_cons, List.length_nil] at hr; omega
    · rw [rowTop_succ, rowTop_succ, rowStep_cons_cons_cons, rowStep_cons_cons_cons,
        hf.apply_eq a y z]
      have hS : 2 * t ≤ (rowStep f (y :: z :: r')).length := by
        rw [rowStep_length]
        simp only [List.length_cons] at hr ⊢
        omega
      rw [ih _ _ hS, ih (f 0 y z) _ hS, add_assoc]

/-- **Preimages**: at a rule permutive at its left end, every row `v` is the step of a row of
`v.length + 2` cells ending in any two given cells `b, c`. -/
theorem LeftPermutive.exists_preimage {f : LocalRule} (hf : f.LeftPermutive)
    (v : List (ZMod 2)) (b c : ZMod 2) :
    ∃ u : List (ZMod 2), u.length = v.length ∧ rowStep f (u ++ [b, c]) = v := by
  induction v with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons v₀ v ih =>
    obtain ⟨u, hl, hu⟩ := ih
    obtain ⟨p, q, rest, hw⟩ : ∃ p q rest, u ++ [b, c] = p :: q :: rest := by
      rcases u with _ | ⟨x, _ | ⟨y, u'⟩⟩
      · exact ⟨b, c, [], rfl⟩
      · exact ⟨x, b, [c], rfl⟩
      · exact ⟨x, y, u' ++ [b, c], by simp⟩
    refine ⟨(v₀ + f 0 p q) :: u, by simp [hl], ?_⟩
    rw [List.cons_append, hw, rowStep_cons_cons_cons, ← hw, hu, hf.apply_eq]
    have : ∀ x y : ZMod 2, x + y + y = x := by decide
    rw [this]

/-- Splitting `u ++ [z, c]` into its first cells. -/
theorem exists_cons_cons (u : List (ZMod 2)) (z c : ZMod 2) :
    ∃ a b rest, u ++ [z, c] = a :: b :: rest := by
  rcases u with _ | ⟨x, _ | ⟨y, u'⟩⟩
  · exact ⟨z, c, [], rfl⟩
  · exact ⟨x, z, [c], rfl⟩
  · exact ⟨x, y, u' ++ [z, c], by simp⟩

/-- One step of a row `p, u, z, c, e`: the step of the row without `e`, followed by `f z c e`. -/
private theorem rowStep_cons_snoc (f : LocalRule) (p : ZMod 2) {u : List (ZMod 2)} {z c : ZMod 2}
    {a b : ZMod 2} {rest : List (ZMod 2)} (hw : u ++ [z, c] = a :: b :: rest) (e : ZMod 2) :
    rowStep f (p :: ((u ++ [z, c]) ++ [e])) =
      f p a b :: (rowStep f (u ++ [z, c]) ++ [f z c e]) := by
  have h1 : (u ++ [z, c]) ++ [e] = a :: b :: (rest ++ [e]) := by rw [hw]; rfl
  have h2 : (u ++ [z, c]) ++ [e] = u ++ [z, c, e] := by simp
  rw [h1, rowStep_cons_cons_cons, ← h1, h2, rowStep_append_three]

/-- One step of a row `p, q, u, z, c, e`: the step of the row without `e`, followed by
`f z c e`. -/
theorem rowStep_cons_cons_snoc (f : LocalRule) (p q : ZMod 2) {u : List (ZMod 2)}
    {z c : ZMod 2} {a b : ZMod 2} {rest : List (ZMod 2)} (hw : u ++ [z, c] = a :: b :: rest)
    (e : ZMod 2) :
    rowStep f (p :: q :: ((u ++ [z, c]) ++ [e])) =
      f p q a :: f q a b :: (rowStep f (u ++ [z, c]) ++ [f z c e]) := by
  have h1 : (u ++ [z, c]) ++ [e] = a :: b :: (rest ++ [e]) := by rw [hw]; rfl
  rw [h1, rowStep_cons_cons_cons, ← h1, rowStep_cons_snoc f q hw e]

/-- A nonzero quadratic term gives a middle cell at which the last input changes the output. -/
theorem exists_middle {f : LocalRule} (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) :
    ∃ β : ZMod 2, f 0 β 0 ≠ f 0 β 1 := by
  by_contra h
  push Not at h
  apply hq
  rw [h 0, h 1, zmod2_add_self, zmod2_add_self]

/-- If the last input changes the output at the middle cell `β`, so does its flip. -/
theorem step_ne {f : LocalRule} {β : ZMod 2} (hβ : f 0 β 0 ≠ f 0 β 1) (e : ZMod 2) :
    f 0 β e ≠ f 0 β (e + 1) := by
  rcases (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) e with rfl | rfl
  · simpa using hβ
  · rw [show (1 : ZMod 2) + 1 = 0 by decide]
    exact hβ.symm

/-- **The edge**: at a rule permutive at its left end, with a middle cell `β` at which the last
input changes the output, there is for every `s` a row `u` of `2 s + 1` cells such that the top cell
of `p, u, e`, of `2 (s + 1) + 1` cells, changes with the last cell `e`, whatever the first cell
`p` is. -/
theorem LeftPermutive.exists_edge {f : LocalRule} (hf : f.LeftPermutive) {β : ZMod 2}
    (hβ : f 0 β 0 ≠ f 0 β 1) (s : ℕ) :
    ∃ u : List (ZMod 2), u.length = 2 * s + 1 ∧ ∀ p e : ZMod 2,
      rowTop f (s + 1) (p :: (u ++ [e])) ≠ rowTop f (s + 1) (p :: (u ++ [e + 1])) := by
  induction s with
  | zero =>
    refine ⟨[β], rfl, fun p e => ?_⟩
    change f p β e ≠ f p β (e + 1)
    rw [hf.apply_eq p β e, hf.apply_eq p β (e + 1)]
    exact fun h => step_ne hβ e (add_left_cancel h)
  | succ s ih =>
    obtain ⟨u, hul, hu⟩ := ih
    obtain ⟨u', hl', hs'⟩ := hf.exists_preimage u 0 β
    obtain ⟨a, b, rest, hw⟩ := exists_cons_cons u' 0 β
    refine ⟨u' ++ [0, β], by simp [hl', hul]; ring, fun p e => ?_⟩
    rw [rowTop_succ f (s + 1) (p :: _), rowTop_succ f (s + 1) (p :: _),
      rowStep_cons_snoc f p hw, rowStep_cons_snoc f p hw, hs']
    rw [zmod2_eq_add_one_of_ne (step_ne hβ e)]
    exact hu _ _

/-- The flip claim: for every `s` there is a row `m` of `2 s` cells such that the sum of the top
cells of `w₀, w₁, m, e` and of `w₀, w₁ + 1, m, e` changes with the last cell `e`. -/
private theorem exists_flip {f : LocalRule} (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) (s : ℕ) :
    ∃ m : List (ZMod 2), m.length = 2 * s ∧ ∀ w₀ w₁ e : ZMod 2,
      rowTop f (s + 1) (w₀ :: w₁ :: (m ++ [e])) + rowTop f (s + 1) (w₀ :: (w₁ + 1) :: (m ++ [e])) ≠
      rowTop f (s + 1) (w₀ :: w₁ :: (m ++ [e + 1])) +
        rowTop f (s + 1) (w₀ :: (w₁ + 1) :: (m ++ [e + 1])) := by
  obtain ⟨β, hβ⟩ := exists_middle hq
  induction s with
  | zero =>
    refine ⟨[], rfl, fun w₀ w₁ e => ?_⟩
    change f w₀ w₁ e + f w₀ (w₁ + 1) e ≠ f w₀ w₁ (e + 1) + f w₀ (w₁ + 1) (e + 1)
    have hsum : ∀ (w₀ w₁ e : ZMod 2), f w₀ w₁ e + f w₀ (w₁ + 1) e = f 0 0 e + f 0 1 e := by
      intro w₀ w₁ e
      rw [hf.apply_eq w₀ w₁ e, hf.apply_eq w₀ (w₁ + 1) e]
      rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) w₁ with rfl | rfl
      · rw [zero_add]
        generalize f 0 0 e = x
        generalize f 0 1 e = y
        generalize w₀ = w
        revert x y w
        decide
      · rw [show (1 : ZMod 2) + 1 = 0 by decide]
        generalize f 0 0 e = x
        generalize f 0 1 e = y
        generalize w₀ = w
        revert x y w
        decide
    rw [hsum, hsum]
    have alg : ∀ a b c d : ZMod 2, a + b ≠ c + d → a + c ≠ b + d := by decide
    have h01 := alg _ _ _ _ hq
    rcases (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) e with rfl | rfl
    · rw [zero_add]
      exact h01
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]
      exact h01.symm
  | succ s ih =>
    obtain ⟨m, hml, hm⟩ := ih
    obtain ⟨u', hl', hs'⟩ := hf.exists_preimage m 0 β
    obtain ⟨a, b, rest, hw⟩ := exists_cons_cons u' 0 β
    refine ⟨u' ++ [0, β], by simp [hl', hml]; ring, fun w₀ w₁ e => ?_⟩
    have key : ∀ e' : ZMod 2,
        rowTop f (s + 1 + 1) (w₀ :: w₁ :: ((u' ++ [0, β]) ++ [e'])) +
          rowTop f (s + 1 + 1) (w₀ :: (w₁ + 1) :: ((u' ++ [0, β]) ++ [e'])) =
        (f w₀ w₁ a + f w₀ (w₁ + 1) a) +
          (rowTop f (s + 1) (0 :: f w₁ a b :: (m ++ [f 0 β e'])) +
            rowTop f (s + 1) (0 :: (f w₁ a b + 1) :: (m ++ [f 0 β e']))) := by
      intro e'
      rw [rowTop_succ f (s + 1) (w₀ :: w₁ :: _), rowTop_succ f (s + 1) (w₀ :: (w₁ + 1) :: _),
        rowStep_cons_cons_snoc f w₀ w₁ hw, rowStep_cons_cons_snoc f w₀ (w₁ + 1) hw, hs']
      have hY : f (w₁ + 1) a b = f w₁ a b + 1 := by
        rw [hf.apply_eq (w₁ + 1), hf.apply_eq w₁]
        ring
      rw [hY]
      have hlen : 2 * (s + 1) ≤ (f w₁ a b :: (m ++ [f 0 β e'])).length := by
        simp only [List.length_cons, List.length_append, hml]; omega
      have hlen' : 2 * (s + 1) ≤ ((f w₁ a b + 1) :: (m ++ [f 0 β e'])).length := by
        simp only [List.length_cons, List.length_append, hml]; omega
      rw [hf.rowTop_cons (s + 1) _ _ hlen, hf.rowTop_cons (s + 1) _ _ hlen']
      ring
    rw [key e, key (e + 1), zmod2_eq_add_one_of_ne (step_ne hβ e)]
    intro h
    exact hm 0 (f w₁ a b) (f 0 β e) (add_left_cancel h)

/-- **The second slot sees the first cell**: at a rule permutive at its left end whose quadratic
term `f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1` is nonzero, from two cells on, the last cell of the
supercell rule changes with the first cell of the second row. -/
theorem secondSlotSeesFirstCell_of_leftPermutive (f : LocalRule) (hf : f.LeftPermutive)
    (hq : f 0 0 0 + f 0 0 1 ≠ f 0 1 0 + f 0 1 1) : f.SecondSlotSeesFirstCell := by
  intro N hN
  obtain ⟨m, hml, hm⟩ := exists_flip hf hq (N - 1)
  rw [show N - 1 + 1 = N by omega] at hm
  have hex : ∃ e : ZMod 2, rowTop f N (0 :: 0 :: (m ++ [e])) ≠
      rowTop f N (0 :: (0 + 1) :: (m ++ [e])) := by
    by_contra h
    push Not at h
    apply hm 0 0 0
    rw [h 0, h (0 + 1), zmod2_add_self, zmod2_add_self]
  obtain ⟨e, he⟩ := hex
  set L : List (ZMod 2) := 0 :: 0 :: (m ++ [e]) with hL
  set L' : List (ZMod 2) := 0 :: (0 + 1) :: (m ++ [e]) with hL'
  have hLlen : L.length = 2 * N + 1 := by simp [hL, hml]; omega
  have hL'len : L'.length = 2 * N + 1 := by simp [hL', hml]; omega
  have hget : ∀ k : ℕ, L.getD (k + 2) 0 = L'.getD (k + 2) 0 := by
    intro k
    simp [hL, hL']
  refine ⟨fun _ => 0, fun i => L.getD (1 + i) 0, fun i => L'.getD (1 + i) 0,
    fun i => L.getD (N + 1 + i) 0, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    change L.getD (1 + j) 0 = L'.getD (1 + j) 0
    rw [show 1 + (j : ℕ) = k + 2 by omega]
    exact hget k
  · rw [superRule_last_eq f N (by omega) L hLlen _ _ _ (by simp [hL]) (fun _ => rfl) (fun _ => rfl),
      superRule_last_eq f N (by omega) L' hL'len _ _ _ (by simp [hL']) (fun _ => rfl)
        (fun i => by
          obtain ⟨k, hk⟩ : ∃ k, N + 1 + (i : ℕ) = k + 2 := ⟨N - 1 + i, by omega⟩
          rw [hk]
          exact hget k)]
    exact he

/-- Rule `30` meets both hypotheses of `secondSlotSeesFirstCell_of_leftPermutive`: it is permutive
at its left end and its quadratic term is nonzero. -/
theorem secondSlotSeesFirstCell_of_leftPermutive_nonvacuous :
    f30.LeftPermutive ∧ f30 0 0 0 + f30 0 0 1 ≠ f30 0 1 0 + f30 0 1 1 := by
  refine ⟨?_, ?_⟩
  · intro b c
    revert b c
    decide
  · decide

/-- **The guard**: the affine rule `90`, whose quadratic term is zero, does not have the property:
at two cells, the last cell of the image does not depend on the second row at all. -/
theorem not_secondSlotSeesFirstCell_rule90 : ¬ f90.SecondSlotSeesFirstCell := by
  intro h
  obtain ⟨x₁, x₂, x₂', x₃, -, hne⟩ := h 2 le_rfl
  have key : ∀ y₁ y₂ y₃ : Fin 2 → ZMod 2,
      f90.superRule 2 y₁ y₂ y₃ ⟨2 - 1, by omega⟩ = y₁ 1 + y₃ 1 := by
    decide +kernel
  exact hne (by rw [key, key])

end LocalRule

end ECA

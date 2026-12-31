module

public import ECA.StretchColumns
import all ECA.StretchColumns

/-!
# A certificate by pieces makes every column eventually periodic
([RuleSpace] §4)

A local rule acts on the configurations of the line. Take finitely many **pieces**
`E 0, …, E k`, each of which `P i` steps of the rule move `D i` cells to the left, so that
`E i` read `D i` cells to the right is the configuration after `P i` steps. Between `E i` and
`E (i + 1)` stands a **background** `B i` of some spatial period `q i`, which `E i` equals from a
cell `b i` on and `E (i + 1)` equals left of a cell `a (i + 1)`. Suppose the backgrounds are wide
enough (the cell `a (i + 1)` is at least `P i + P (i + 1) + D i + 1` cells beyond `b i`), that the
speeds fall from left to right (`D (i + 1) * P i ≤ D i * P (i + 1)`), that every piece but the last
moves and that the last one rests. Then every state that is `E i` on the cells from `b (i - 1)` up
to `b i` has **every column eventually periodic**, with the period `P k` of the last piece.

The proof follows each piece through its own tail. A background moves with each piece beside it;
the orbit of a piece agrees with the orbit of the background to its right from a cell that
moves left by at most `P i` cells in `P i` steps and by `D i` cells per period, and the same
holds to the left; the two agreements overlap because the backgrounds are wide enough and the
speeds fall, so the orbit of the glued state is the orbit of each piece on the cells the glue
leaves to it. Left of a cell moving left at a positive speed the glued state is the orbit of the
last piece, which repeats in place.

## Main results

* `eventuallyPeriodic_column_of_pieces` — **the conditional theorem**: the hypotheses above give
  every column of the glued state eventually periodic.
* `eventuallyPeriodic_column_of_pieces_nonvacuous` — the theorem at an instance with two pieces:
  the rule of Wolfram's number `2`, which moves a single cell one cell to the left at each step.
-/

@[expose] public section

namespace ECA

open LocalRule

/-! ## Translates, locality and the decomposition of a time -/

private theorem iterate_step_shift (f : LocalRule) (v : Configuration) (d : ℤ) (n : ℕ) (x : ℤ) :
    (LocalRuleColumns.step f)^[n] (fun y => v (y + d)) x =
      (LocalRuleColumns.step f)^[n] v (x + d) :=
  iterate_step_local f d _ _ n x (fun _ _ _ => rfl)

private theorem iterate_step_congr (f : LocalRule) (u v : Configuration) (n : ℕ) (x : ℤ)
    (h : ∀ y, x - n ≤ y → y ≤ x + n → u y = v y) :
    (LocalRuleColumns.step f)^[n] u x = (LocalRuleColumns.step f)^[n] v x := by
  simpa using iterate_step_local f 0 u v n x (fun y h1 h2 => by simpa using h y h1 h2)

/-- **A configuration that moves `D` cells to the left in `P` steps**: after `r + n P` steps it is
the configuration after `r` steps, read `n D` cells to the right. -/
private theorem iterate_decomp (f : LocalRule) (E : Configuration) (P D : ℕ)
    (hper : ∀ x, (LocalRuleColumns.step f)^[P] E x = E (x + D)) (r n : ℕ) (x : ℤ) :
    (LocalRuleColumns.step f)^[r + n * P] E x =
      (LocalRuleColumns.step f)^[r] E (x + (n : ℤ) * D) := by
  have hmv : ∀ n : ℕ, ∀ x, (LocalRuleColumns.step f)^[n * P] E x = E (x + (n : ℤ) * D) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have h1 : (LocalRuleColumns.step f)^[P] E = fun y => E (y + D) := funext hper
      rw [show (n + 1) * P = n * P + P by ring, Function.iterate_add_apply, h1,
        iterate_step_shift, ih]
      push_cast
      ring_nf
  rw [Function.iterate_add_apply]
  have h2 : (LocalRuleColumns.step f)^[n * P] E = fun y => E (y + (n : ℤ) * D) :=
    funext (hmv n)
  rw [h2, iterate_step_shift]

/-- **Two configurations that move alike and agree from a cell on** agree from a later cell on at
every time: from `b + r - n D` on after `r + n P` steps. -/
private theorem iterate_eq_right_of_agree (f : LocalRule) (E V : Configuration) (P D : ℕ) (b : ℤ)
    (hE : ∀ x, (LocalRuleColumns.step f)^[P] E x = E (x + D))
    (hV : ∀ x, (LocalRuleColumns.step f)^[P] V x = V (x + D))
    (hEV : ∀ x, b ≤ x → E x = V x) (r n : ℕ) (x : ℤ)
    (hx : b + (r : ℤ) - (n : ℤ) * D ≤ x) :
    (LocalRuleColumns.step f)^[r + n * P] E x = (LocalRuleColumns.step f)^[r + n * P] V x := by
  rw [iterate_decomp f E P D hE, iterate_decomp f V P D hV]
  exact iterate_step_congr f _ _ _ _ (fun y h1 _ => hEV y (by omega))

/-- The mirror image: two configurations that move alike and agree left of a cell agree at
every time on the cells left of `a - 1 - r - n D` after `r + n P` steps. -/
private theorem iterate_eq_left_of_agree (f : LocalRule) (E V : Configuration) (P D : ℕ) (a : ℤ)
    (hE : ∀ x, (LocalRuleColumns.step f)^[P] E x = E (x + D))
    (hV : ∀ x, (LocalRuleColumns.step f)^[P] V x = V (x + D))
    (hEV : ∀ x, x < a → E x = V x) (r n : ℕ) (x : ℤ)
    (hx : x ≤ a - 1 - (r : ℤ) - (n : ℤ) * D) :
    (LocalRuleColumns.step f)^[r + n * P] E x = (LocalRuleColumns.step f)^[r + n * P] V x := by
  rw [iterate_decomp f E P D hE, iterate_decomp f V P D hV]
  exact iterate_step_congr f _ _ _ _ (fun y _ h2 => hEV y (by omega))

/-! ## The bounds of the two tails -/

/-- The cell from which, at time `t`, a piece that moves `D` cells in `P` steps agrees with the
background to its right, given that the two agree from the cell `b` on at time `0`. -/
private def alphaAt (b : ℤ) (P D t : ℕ) : ℤ := b + ((t % P : ℕ) : ℤ) - ((t / P : ℕ) : ℤ) * D

/-- The cell up to which, at time `t`, a piece that moves `D` cells in `P` steps agrees with the
background to its left, given that the two agree left of the cell `a` at time `0`. -/
private def betaAt (a : ℤ) (P D t : ℕ) : ℤ := a - 1 - ((t % P : ℕ) : ℤ) - ((t / P : ℕ) : ℤ) * D

private theorem iterate_eq_right (f : LocalRule) (E V : Configuration) (P D : ℕ)
    (b : ℤ) (hE : ∀ x, (LocalRuleColumns.step f)^[P] E x = E (x + D))
    (hV : ∀ x, (LocalRuleColumns.step f)^[P] V x = V (x + D))
    (hEV : ∀ x, b ≤ x → E x = V x) (t : ℕ) (x : ℤ) (hx : alphaAt b P D t ≤ x) :
    (LocalRuleColumns.step f)^[t] E x = (LocalRuleColumns.step f)^[t] V x := by
  have := iterate_eq_right_of_agree f E V P D b hE hV hEV (t % P) (t / P) x (by
    unfold alphaAt at hx; exact hx)
  rwa [Nat.mod_add_div'] at this

private theorem iterate_eq_left (f : LocalRule) (E V : Configuration) (P D : ℕ)
    (a : ℤ) (hE : ∀ x, (LocalRuleColumns.step f)^[P] E x = E (x + D))
    (hV : ∀ x, (LocalRuleColumns.step f)^[P] V x = V (x + D))
    (hEV : ∀ x, x < a → E x = V x) (t : ℕ) (x : ℤ) (hx : x ≤ betaAt a P D t) :
    (LocalRuleColumns.step f)^[t] E x = (LocalRuleColumns.step f)^[t] V x := by
  have := iterate_eq_left_of_agree f E V P D a hE hV hEV (t % P) (t / P) x (by
    unfold betaAt at hx; exact hx)
  rwa [Nat.mod_add_div'] at this

private theorem mod_div_succ (P t : ℕ) (hP : 0 < P) :
    ((t + 1) % P = t % P + 1 ∧ (t + 1) / P = t / P) ∨
    (t % P + 1 = P ∧ (t + 1) % P = 0 ∧ (t + 1) / P = t / P + 1) := by
  have h1 := Nat.mod_add_div t P
  have h2 := Nat.mod_lt t hP
  by_cases hc : t % P + 1 < P
  · left
    have : (t + 1) / P = t / P ∧ (t + 1) % P = t % P + 1 :=
      (Nat.div_mod_unique hP).mpr ⟨by omega, hc⟩
    exact ⟨this.2, this.1⟩
  · right
    have e : t % P + 1 = P := by omega
    have : (t + 1) / P = t / P + 1 ∧ (t + 1) % P = 0 :=
      (Nat.div_mod_unique hP).mpr ⟨by rw [Nat.mul_add]; omega, hP⟩
    exact ⟨e, this.2, this.1⟩

private theorem alphaAt_succ (b : ℤ) (P D : ℕ) (hP : 0 < P) (t : ℕ) :
    alphaAt b P D (t + 1) ≤ alphaAt b P D t + 1 := by
  unfold alphaAt
  have h0 : (0 : ℤ) ≤ D := Nat.cast_nonneg _
  have h1 : (0 : ℤ) ≤ ((t % P : ℕ) : ℤ) := Nat.cast_nonneg _
  rcases mod_div_succ P t hP with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
  · rw [h2, h3]; push_cast; linarith
  · rw [h3, h4]; push_cast; nlinarith

private theorem betaAt_succ (a : ℤ) (P D : ℕ) (hP : 0 < P) (hDP : D ≤ P) (t : ℕ) :
    betaAt a P D t ≤ betaAt a P D (t + 1) + 1 := by
  unfold betaAt
  have h0 : (D : ℤ) ≤ P := by exact_mod_cast hDP
  rcases mod_div_succ P t hP with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
  · rw [h2, h3]; push_cast; linarith
  · rw [h3, h4]
    have h5 : ((t % P : ℕ) : ℤ) + 1 = P := by exact_mod_cast h2
    push_cast
    nlinarith

/-- **The quotients of two times by two periods**: if `D' P ≤ D P'`, then `⌊t / P'⌋ D'` is at most
`⌊t / P⌋ D + D`. -/
private theorem div_mul_le (P P' D D' t : ℕ) (hP : 0 < P) (hvel : D' * P ≤ D * P') :
    (t / P') * D' ≤ (t / P) * D + D := by
  have h1 : (t / P') * D' * P ≤ (t / P' * P') * D := by
    calc t / P' * D' * P = t / P' * (D' * P) := by ring
      _ ≤ t / P' * (D * P') := Nat.mul_le_mul_left _ hvel
      _ = (t / P' * P') * D := by ring
  have h2 : (t / P' * P') * D ≤ t * D := Nat.mul_le_mul_right _ (Nat.div_mul_le_self t P')
  have h3 : t * D ≤ ((t / P + 1) * P) * D := by
    have h4 := Nat.mod_add_div t P
    have h5 := Nat.mod_lt t hP
    apply Nat.mul_le_mul_right
    calc t ≤ P * (t / P) + P := by omega
      _ = (t / P + 1) * P := by ring
  have h6 : (t / P') * D' * P ≤ ((t / P + 1) * D) * P := by
    calc (t / P') * D' * P ≤ ((t / P + 1) * P) * D := le_trans h1 (le_trans h2 h3)
      _ = ((t / P + 1) * D) * P := by ring
  have := Nat.le_of_mul_le_mul_right h6 hP
  rw [Nat.add_mul, one_mul] at this
  exact this

/-! ## A background moves with each piece beside it -/

private theorem periodic_mul (V : Configuration) (q : ℕ) (hV : ∀ x, V (x + q) = V x) (m : ℕ)
    (x : ℤ) : V (x + (m : ℤ) * q) = V x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x + ((m + 1 : ℕ) : ℤ) * q = (x + (m : ℤ) * q) + q by push_cast; ring, hV, ih]

private theorem iterate_periodic (f : LocalRule) (V : Configuration) (q : ℕ)
    (hV : ∀ x, V (x + q) = V x) (n m : ℕ) (x : ℤ) :
    (LocalRuleColumns.step f)^[n] V (x + (m : ℤ) * q) = (LocalRuleColumns.step f)^[n] V x := by
  have h : (fun y => V (y + (m : ℤ) * q)) = V := funext fun y => periodic_mul V q hV m y
  rw [← iterate_step_shift f V ((m : ℤ) * q) n x, h]

/-- **A background moves with the piece on its left**: if a piece moves `D` cells in `P` steps and
equals a periodic background from a cell `b` on, the background moves alike. -/
private theorem background_moves_right (f : LocalRule) (E V : Configuration) (P D q : ℕ) (b : ℤ)
    (hq : 0 < q) (hV : ∀ x, V (x + q) = V x) (hEV : ∀ x, b ≤ x → E x = V x)
    (hE : ∀ x, (LocalRuleColumns.step f)^[P] E x = E (x + D)) :
    ∀ x, (LocalRuleColumns.step f)^[P] V x = V (x + D) := by
  intro x
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b + P ≤ x + (m : ℤ) * q := by
    refine ⟨(b + P - x).toNat, ?_⟩
    have h1 := Int.self_le_toNat (b + P - x)
    have h2 : (((b + P - x).toNat : ℕ) : ℤ) ≤ ((b + P - x).toNat : ℤ) * q :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hq1
    linarith
  rw [← iterate_periodic f V q hV P m x, ← periodic_mul V q hV m (x + D)]
  have e1 : (LocalRuleColumns.step f)^[P] V (x + (m : ℤ) * q) =
      (LocalRuleColumns.step f)^[P] E (x + (m : ℤ) * q) :=
    (iterate_step_congr f E V P _ (fun y h1 _ => hEV y (by omega))).symm
  rw [e1, hE, show x + (D : ℤ) + (m : ℤ) * q = x + (m : ℤ) * q + D by ring]
  exact hEV _ (by omega)

/-- **A background moves with the piece on its right**: if a piece moves `D ≤ P` cells in `P`
steps and equals a periodic background left of a cell `a`, the background moves alike. -/
private theorem background_moves_left (f : LocalRule) (E V : Configuration) (P D q : ℕ) (a : ℤ)
    (hq : 0 < q) (hDP : D ≤ P) (hV : ∀ x, V (x + q) = V x) (hEV : ∀ x, x < a → E x = V x)
    (hE : ∀ x, (LocalRuleColumns.step f)^[P] E x = E (x + D)) :
    ∀ x, (LocalRuleColumns.step f)^[P] V x = V (x + D) := by
  intro x
  have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, x - (m : ℤ) * q + P < a := by
    refine ⟨(x + P - a + 1).toNat, ?_⟩
    have h1 := Int.self_le_toNat (x + P - a + 1)
    have h2 : (((x + P - a + 1).toNat : ℕ) : ℤ) ≤ ((x + P - a + 1).toNat : ℤ) * q :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hq1
    linarith
  have e0 : (LocalRuleColumns.step f)^[P] V x =
      (LocalRuleColumns.step f)^[P] V (x - (m : ℤ) * q) := by
    have := iterate_periodic f V q hV P m (x - (m : ℤ) * q)
    rw [sub_add_cancel] at this
    exact this
  have e1 : (LocalRuleColumns.step f)^[P] V (x - (m : ℤ) * q) =
      (LocalRuleColumns.step f)^[P] E (x - (m : ℤ) * q) :=
    (iterate_step_congr f E V P _ (fun y _ h2 => hEV y (by omega))).symm
  have e2 : V (x + D) = V (x - (m : ℤ) * q + D) := by
    have := periodic_mul V q hV m (x - (m : ℤ) * q + D)
    rw [show x - (m : ℤ) * q + D + (m : ℤ) * q = x + D by ring] at this
    exact this
  rw [e0, e1, hE, e2]
  exact hEV _ (by omega)

/-! ## The glue of two orbits -/

/-- **Gluing two orbits**: let two configurations `X` and `Y` have orbits that agree on the cells
from `α t` to `β t` at every time `t`, with `α` rising and `β` falling by at most one a step and
`α t + 2 ≤ β t`. Then the configuration that is `X` left of a cell `c` and `Y` from `c` on, with
`α 0 ≤ c ≤ β 0 + 1`, has the orbit of `X` on the cells up to `β t` and the orbit of `Y` on the
cells from `α t`. -/
private theorem glue_orbit (f : LocalRule) (X Y : Configuration) (α β : ℕ → ℤ) (c : ℤ)
    (hag : ∀ t x, α t ≤ x → x ≤ β t →
      (LocalRuleColumns.step f)^[t] X x = (LocalRuleColumns.step f)^[t] Y x)
    (hα : ∀ t, α (t + 1) ≤ α t + 1) (hβ : ∀ t, β t ≤ β (t + 1) + 1)
    (hαβ : ∀ t, α t + 2 ≤ β t) (hc1 : α 0 ≤ c) (hc2 : c ≤ β 0 + 1) :
    ∀ t, (∀ x, x ≤ β t → (LocalRuleColumns.step f)^[t] (fun y => if y < c then X y else Y y) x =
        (LocalRuleColumns.step f)^[t] X x) ∧
      (∀ x, α t ≤ x → (LocalRuleColumns.step f)^[t] (fun y => if y < c then X y else Y y) x =
        (LocalRuleColumns.step f)^[t] Y x) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Function.iterate_zero, id_eq]
      by_cases h : x < c
      · simp [h]
      · have := hag 0 x (by omega) hx
        simp only [Function.iterate_zero, id_eq] at this
        simp [h, this]
    · simp only [Function.iterate_zero, id_eq]
      by_cases h : x < c
      · have := hag 0 x hx (by omega)
        simp only [Function.iterate_zero, id_eq] at this
        simp [h, this]
      · simp [h]
  | succ t ih =>
    have hs : ∀ (u : Configuration) (y : ℤ), (LocalRuleColumns.step f)^[t + 1] u y =
        f ((LocalRuleColumns.step f)^[t] u (y - 1)) ((LocalRuleColumns.step f)^[t] u y)
          ((LocalRuleColumns.step f)^[t] u (y + 1)) := fun u y => by
      rw [Function.iterate_succ_apply']; rfl
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases h : x + 1 ≤ β t
      · rw [hs, hs, ih.1 (x - 1) (by omega), ih.1 x (by omega), ih.1 (x + 1) h]
      · have e : (LocalRuleColumns.step f)^[t + 1] (fun y => if y < c then X y else Y y) x =
            (LocalRuleColumns.step f)^[t + 1] Y x := by
          rw [hs, hs, ih.2 (x - 1) (by have := hαβ t; omega), ih.2 x (by have := hαβ t; omega),
            ih.2 (x + 1) (by have := hαβ t; omega)]
        rw [e]
        exact (hag (t + 1) x (by have := hα t; have := hαβ t; omega) hx).symm
    · by_cases h : α t ≤ x - 1
      · rw [hs, hs, ih.2 (x - 1) h, ih.2 x (by omega), ih.2 (x + 1) (by omega)]
      · have e : (LocalRuleColumns.step f)^[t + 1] (fun y => if y < c then X y else Y y) x =
            (LocalRuleColumns.step f)^[t + 1] X x := by
          rw [hs, hs, ih.1 (x - 1) (by have := hαβ t; omega), ih.1 x (by have := hαβ t; omega),
            ih.1 (x + 1) (by have := hαβ t; omega)]
        rw [e]
        exact hag (t + 1) x hx (by have := hβ t; have := hαβ t; omega)

/-- **The states glued from the left**: `E 0` up to the cell `b 0`, then `E 1` up to the cell
`b 1`, and so on, ending in `E m` from `b (m - 1)` on. -/
private def glueSeq (E : ℕ → Configuration) (b : ℕ → ℤ) : ℕ → Configuration
  | 0 => E 0
  | m + 1 => fun x => if x < b m then glueSeq E b m x else E (m + 1) x

/-- Where the glued state of `m + 1` pieces is `E (m + 1)`: the cells from the left edge of the
tail of the background it was glued along. -/
private theorem glueSeq_agrees (f : LocalRule) (k : ℕ) (E B : ℕ → Configuration) (b : ℕ → ℤ)
    (α β : ℕ → ℕ → ℤ)
    (hα : ∀ i < k, ∀ t x, α i t ≤ x →
      (LocalRuleColumns.step f)^[t] (E i) x = (LocalRuleColumns.step f)^[t] (B i) x)
    (hβ : ∀ i < k, ∀ t x, x ≤ β i t →
      (LocalRuleColumns.step f)^[t] (E (i + 1)) x = (LocalRuleColumns.step f)^[t] (B i) x)
    (hαs : ∀ i < k, ∀ t, α i (t + 1) ≤ α i t + 1)
    (hβs : ∀ i < k, ∀ t, β i t ≤ β i (t + 1) + 1)
    (hαβ : ∀ i < k, ∀ t, α i t + 2 ≤ β i t)
    (hβα : ∀ i, i + 1 < k → ∀ t, β i t < α (i + 1) t)
    (hc1 : ∀ i < k, α i 0 ≤ b i) (hc2 : ∀ i < k, b i ≤ β i 0 + 1) :
    ∀ m, m < k → ∀ t x, α m t ≤ x →
      (LocalRuleColumns.step f)^[t] (glueSeq E b (m + 1)) x =
        (LocalRuleColumns.step f)^[t] (E (m + 1)) x := by
  intro m
  induction m with
  | zero =>
    intro hm t x hx
    have hX : ∀ t x, α 0 t ≤ x → x ≤ β 0 t →
        (LocalRuleColumns.step f)^[t] (glueSeq E b 0) x =
          (LocalRuleColumns.step f)^[t] (E 1) x := fun t x h1 h2 =>
      (hα 0 hm t x h1).trans (hβ 0 hm t x h2).symm
    exact (glue_orbit f (glueSeq E b 0) (E 1) (α 0) (β 0) (b 0) hX (hαs 0 hm) (hβs 0 hm)
      (hαβ 0 hm) (hc1 0 hm) (hc2 0 hm) t).2 x hx
  | succ m ih =>
    intro hm t x hx
    have hX : ∀ t x, α (m + 1) t ≤ x → x ≤ β (m + 1) t →
        (LocalRuleColumns.step f)^[t] (glueSeq E b (m + 1)) x =
          (LocalRuleColumns.step f)^[t] (E (m + 1 + 1)) x := fun t x h1 h2 => by
      have h3 := hαβ m (by omega) t
      have h4 := hβα m hm t
      rw [ih (by omega) t x (by omega), hα (m + 1) hm t x h1]
      exact (hβ (m + 1) hm t x h2).symm
    exact (glue_orbit f (glueSeq E b (m + 1)) (E (m + 1 + 1)) (α (m + 1)) (β (m + 1)) (b (m + 1))
      hX (hαs (m + 1) hm) (hβs (m + 1) hm) (hαβ (m + 1) hm) (hc1 (m + 1) hm)
      (hc2 (m + 1) hm) t).2 x hx

/-! ## The conditional theorem -/

/-- **A certificate by pieces makes every column eventually periodic.** Let `E 0, …, E k` be
configurations of the line such that `P i` steps of the rule move `E i` by `D i` cells to the left
(`hper`), with `0 < P i` and `D i ≤ P i`. For `i < k`, let `B i` be a configuration of spatial
period `q i` that `E i` equals from the cell `b i` on and `E (i + 1)` equals left of the cell
`a (i + 1)`, the backgrounds being wide enough (`hgap`), the speeds falling from left to right
(`hvel`), every piece but the last moving (`hmove`) and the last one resting (`hrest`). Then every
configuration `s` that is `E i` on the cells from `b (i - 1)` up to `b i` has every column
eventually periodic. A background moves with each piece beside it, the orbit of a piece agrees
with that of each background beside it outside a region that moves left at the piece's own speed,
the two agreements overlap, and the glued state has the orbit of the last piece, which repeats in
place, on every cell once the region moves past it. -/
theorem eventuallyPeriodic_column_of_pieces (f : LocalRule) (k : ℕ)
    (E B : ℕ → Configuration) (a b : ℕ → ℤ) (P D q : ℕ → ℕ) (s : Configuration)
    (hP : ∀ i ≤ k, 0 < P i) (hDP : ∀ i ≤ k, D i ≤ P i) (hab : ∀ i ≤ k, a i ≤ b i)
    (hper : ∀ i ≤ k, ∀ x, (LocalRuleColumns.step f)^[P i] (E i) x = E i (x + D i))
    (hq : ∀ i < k, 0 < q i) (hB : ∀ i < k, ∀ x, B i (x + q i) = B i x)
    (hright : ∀ i < k, ∀ x, b i ≤ x → E i x = B i x)
    (hleft : ∀ i < k, ∀ x, x < a (i + 1) → E (i + 1) x = B i x)
    (hgap : ∀ i < k, b i + P i + P (i + 1) + D i + 1 ≤ a (i + 1))
    (hvel : ∀ i < k, D (i + 1) * P i ≤ D i * P (i + 1))
    (hmove : ∀ i < k, 0 < D i) (hrest : D k = 0)
    (hs : ∀ i ≤ k, ∀ x, (i = 0 ∨ b (i - 1) ≤ x) → (i = k ∨ x < b i) → s x = E i x)
    (j : ℤ) :
    DrivenColumns.EventuallyPeriodic (LocalRuleColumns.column f s j) := by
  -- the backgrounds move with the pieces beside them
  have hBr : ∀ i < k, ∀ x, (LocalRuleColumns.step f)^[P i] (B i) x = B i (x + D i) :=
    fun i hi => background_moves_right f (E i) (B i) (P i) (D i) (q i) (b i) (hq i hi) (hB i hi)
      (hright i hi) (hper i hi.le)
  have hBl : ∀ i < k, ∀ x, (LocalRuleColumns.step f)^[P (i + 1)] (B i) x =
      B i (x + D (i + 1)) :=
    fun i hi => background_moves_left f (E (i + 1)) (B i) (P (i + 1)) (D (i + 1)) (q i)
      (a (i + 1)) (hq i hi) (hDP (i + 1) hi) (hB i hi) (hleft i hi) (hper (i + 1) hi)
  -- the two tails of a piece
  have hα : ∀ i < k, ∀ t x, alphaAt (b i) (P i) (D i) t ≤ x →
      (LocalRuleColumns.step f)^[t] (E i) x = (LocalRuleColumns.step f)^[t] (B i) x :=
    fun i hi t x hx => iterate_eq_right f (E i) (B i) (P i) (D i) (b i)
      (hper i hi.le) (hBr i hi) (hright i hi) t x hx
  have hβ : ∀ i < k, ∀ t x, x ≤ betaAt (a (i + 1)) (P (i + 1)) (D (i + 1)) t →
      (LocalRuleColumns.step f)^[t] (E (i + 1)) x = (LocalRuleColumns.step f)^[t] (B i) x :=
    fun i hi t x hx => iterate_eq_left f (E (i + 1)) (B i) (P (i + 1)) (D (i + 1))
      (a (i + 1)) (hper (i + 1) hi) (hBl i hi) (hleft i hi) t x hx
  -- the arithmetic of the two tails
  have hαβ : ∀ i < k, ∀ t, alphaAt (b i) (P i) (D i) t + 2 ≤
      betaAt (a (i + 1)) (P (i + 1)) (D (i + 1)) t := by
    intro i hi t
    have h1 := div_mul_le (P i) (P (i + 1)) (D i) (D (i + 1)) t (hP i hi.le) (hvel i hi)
    have h2 : (((t / P (i + 1) : ℕ) : ℤ) * ((D (i + 1) : ℕ) : ℤ)) ≤
        ((t / P i : ℕ) : ℤ) * ((D i : ℕ) : ℤ) + ((D i : ℕ) : ℤ) := by exact_mod_cast h1
    have h3 := Nat.mod_lt t (hP i hi.le)
    have h4 := Nat.mod_lt t (hP (i + 1) hi)
    have h5 := hgap i hi
    unfold alphaAt betaAt
    omega
  have hβα : ∀ i, i + 1 < k → ∀ t, betaAt (a (i + 1)) (P (i + 1)) (D (i + 1)) t <
      alphaAt (b (i + 1)) (P (i + 1)) (D (i + 1)) t := by
    intro i hi t
    have h1 := hab (i + 1) (by omega)
    have h2 : (0 : ℤ) ≤ ((t % P (i + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
    unfold alphaAt betaAt
    linarith
  have hgl := glueSeq_agrees f k E B b (fun i t => alphaAt (b i) (P i) (D i) t)
    (fun i t => betaAt (a (i + 1)) (P (i + 1)) (D (i + 1)) t) hα hβ
    (fun i hi t => alphaAt_succ (b i) (P i) (D i) (hP i hi.le) t)
    (fun i hi t => betaAt_succ (a (i + 1)) (P (i + 1)) (D (i + 1)) (hP (i + 1) hi)
      (hDP (i + 1) hi) t)
    hαβ hβα
    (fun i _ => by unfold alphaAt; simp)
    (fun i hi => by
      have := hgap i hi
      unfold betaAt
      simp only [Nat.zero_mod, Nat.zero_div, Nat.cast_zero, zero_mul, sub_zero]
      have h1 : (0 : ℤ) ≤ P i := Nat.cast_nonneg _
      have h2 : (0 : ℤ) ≤ P (i + 1) := Nat.cast_nonneg _
      have h3 : (0 : ℤ) ≤ D i := Nat.cast_nonneg _
      omega)
  -- the glued state is the given one
  have hG : ∀ m ≤ k, ∀ x, (m = k ∨ x < b m) → glueSeq E b m x = s x := by
    intro m
    induction m with
    | zero =>
      intro hm x hx
      exact (hs 0 hm x (Or.inl rfl) hx).symm
    | succ m ih =>
      intro hm x hx
      by_cases h : x < b m
      · change (if x < b m then glueSeq E b m x else E (m + 1) x) = s x
        simp only [h, ↓reduceIte]
        exact ih (by omega) x (Or.inr h)
      · change (if x < b m then glueSeq E b m x else E (m + 1) x) = s x
        simp only [h, ↓reduceIte]
        exact (hs (m + 1) hm x (Or.inr (by simpa using not_lt.mp h)) hx).symm
  -- every cell is in the end read in the last piece
  have hlast : ∃ N : ℕ, ∀ t, N ≤ t →
      (LocalRuleColumns.step f)^[t] s j = (LocalRuleColumns.step f)^[t] (E k) j := by
    cases k with
    | zero =>
      refine ⟨0, fun t _ => ?_⟩
      have : s = E 0 := funext fun x => hs 0 le_rfl x (Or.inl rfl) (Or.inl rfl)
      rw [this]
    | succ m =>
      have hsG : glueSeq E b (m + 1) = s :=
        funext fun x => hG (m + 1) le_rfl x (Or.inl rfl)
      have hm : m < m + 1 := Nat.lt_succ_self m
      refine ⟨((b m + P m - j).toNat) * P m, fun t ht => ?_⟩
      rw [← hsG]
      refine hgl m hm t j ?_
      have h1 := Nat.mod_lt t (hP m hm.le)
      have h2 : (b m + P m - j).toNat ≤ t / P m :=
        (Nat.le_div_iff_mul_le (hP m hm.le)).mpr ht
      have h3 : t / P m ≤ t / P m * D m := Nat.le_mul_of_pos_right _ (hmove m hm)
      have h4 := Int.self_le_toNat (b m + P m - j)
      have h5 : (((b m + P m - j).toNat : ℕ) : ℤ) ≤ ((t / P m : ℕ) : ℤ) * ((D m : ℕ) : ℤ) := by
        exact_mod_cast h2.trans h3
      unfold alphaAt
      omega
  obtain ⟨N, hN⟩ := hlast
  refine ⟨P k, N, hP k le_rfl, fun u hu => ?_⟩
  change (LocalRuleColumns.step f)^[u + P k] s j = (LocalRuleColumns.step f)^[u] s j
  have hfix : (LocalRuleColumns.step f)^[P k] (E k) = E k := by
    funext x
    rw [hper k le_rfl, hrest]
    simp
  rw [hN u hu, hN (u + P k) (by omega), Function.iterate_add_apply, hfix]

/-! ## An instance -/

/-- **The theorem at an instance with two pieces**: the rule of Wolfram's number `2`, under which a
single cell moves one cell to the left at each step, with the single cell `E 0` and the empty
configuration `E 1` as the two pieces, the empty configuration as their background, and
`P i = 1`, `D 0 = 1`, `D 1 = 0`, `a 1 = b 1 = 5`, `b 0 = 1`. Every hypothesis of the conditional
theorem holds at once, so every column of the rule from the single cell is eventually
periodic. -/
theorem eventuallyPeriodic_column_of_pieces_nonvacuous (j : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (LocalRuleColumns.column (wolframRule 2) (fun x : ℤ => if x = 0 then (1 : ZMod 2) else 0)
        j) := by
  have key : ∀ a b c : ZMod 2, wolframRule 2 a b c = if a = 0 ∧ b = 0 ∧ c = 1 then 1 else 0 := by
    decide
  have hmove1 : (LocalRuleColumns.step (wolframRule 2))^[1]
      (fun x : ℤ => if x = 0 then (1 : ZMod 2) else 0) =
      fun x => if x + 1 = 0 then (1 : ZMod 2) else 0 := by
    funext x
    simp only [Function.iterate_one, LocalRuleColumns.step, key]
    by_cases h0 : x + 1 = 0
    · have h1 : x = -1 := by omega
      subst h1
      simp
    · have h1 : x ≠ -1 := by omega
      by_cases h2 : x - 1 = 0
      · simp [h2, h0]
      · by_cases h3 : x = 0 <;> simp [h0, h2, h3]
  have hzero : ∀ x : ℤ, (LocalRuleColumns.step (wolframRule 2))^[1] (fun _ : ℤ => (0 : ZMod 2))
      x = 0 := fun x => by
    simp only [Function.iterate_one, LocalRuleColumns.step, key]
    simp
  refine eventuallyPeriodic_column_of_pieces (wolframRule 2) 1
    (fun i => if i = 0 then (fun x : ℤ => if x = 0 then (1 : ZMod 2) else 0) else fun _ => 0)
    (fun _ => fun _ => 0) (fun i => if i = 0 then 0 else 5) (fun i => if i = 0 then 1 else 5)
    (fun _ => 1) (fun i => if i = 0 then 1 else 0) (fun _ => 1)
    (fun x : ℤ => if x = 0 then (1 : ZMod 2) else 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j
  · intro i _; exact Nat.one_pos
  · intro i _; split_ifs <;> omega
  · intro i _; split_ifs <;> omega
  · intro i hi x
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [ite_true]
      rw [hmove1]
      simp
    · simp only [Nat.one_ne_zero, ite_false]
      rw [hzero]
  · intro _ _; exact Nat.one_pos
  · intro _ _ _; rfl
  · intro i hi x hx
    obtain rfl : i = 0 := by omega
    have : x ≠ 0 := by simp at hx; omega
    simp [this]
  · intro i hi x hx
    obtain rfl : i = 0 := by omega
    simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp
  · simp
  · intro i hi x h1 h2
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp
    · have : x ≠ 0 := by
        rcases h1 with h1 | h1
        · omega
        · simp at h1; omega
      simp [this]

end ECA

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_column_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_column_of_pieces

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_column_of_pieces_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_column_of_pieces_nonvacuous

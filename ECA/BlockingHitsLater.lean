module

public import ECA.BlockingHits
public import Batteries.Tactic.OpenPrivate
import all ECA.BlockingHits
import Mathlib.Data.Fintype.EquivFin

/-!
# Blocking words that several rare changes make ([RuleSpace] §6)

At seven more elementary rules the second-order rule has a blocking word that no single change
writes and a few changes do, at every block length `g`, so any two finite states are brought to one
state.

* At rules `6`, `20`, `22`, `38`, `52` and `54` the word is `(1, 1) (1, 1)` on two cells. A first
  change writes the pair `(0, 1)` at one cell; after `g` steps one of the two cells next to the edge
  of the light cone holds `(1, 1)`, and a second change writes the other one.
* At rule `146` the word is `(1, 1) (0, 0) (1, 1)` on three cells, and four changes write it: the
  rows the changes leave behind are known in closed form.

At a quiescent rule of any radius that is permutive in its leftmost cell every finite word is
written by a run from the clear state, at every `g`: the word of the cells behind the front of the
light cone is carried one-to-one from each step to the next.

## Main results

* `exists_reachesBy_common_secondOrder_later` — the second-order rules of `6`, `20`, `22`, `38`,
  `52`, `54` and `146`.
* `exists_reachesWithChange_word_of_leftPermutive` — every finite word is written at a rule
  permutive in its leftmost cell.
* `exists_reachesWithChange_word_of_leftPermutive_nonvacuous` — rule `30` meets the hypotheses, and
  it is not additive.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

open private bh_so bh_so_quiescent bh_so_injective bh_join bh_join_surjective bh_so_run bh_window
  bh_word_two bh_word_three bh_finMap_zero from ECA.BlockingHits

/-! ## Runs with one more change -/

/-- One more block and one change at the cell `c`. -/
private theorem bhl_change {α : Type*} [Zero α] {U : (ℤ →₀ α) → ℤ →₀ α} {x y : ℤ →₀ α} {k : ℕ}
    (h : ReachesWithChange U x k y) (c : ℤ) (v : α) :
    ReachesWithChange U x (k + 1) ((U y).update c v) := by
  refine ⟨y, h, Set.encard_le_one_iff.2 fun i j hi hj => ?_⟩
  have key : ∀ i, (U y).update c v i ≠ U y i → i = c := fun i hi => by
    by_contra hc
    exact hi (by rw [Finsupp.coe_update, Function.update_of_ne hc])
  rw [key i hi, key j hj]

private theorem bhl_update_self {α : Type*} [Zero α] (s : ℤ →₀ α) (c : ℤ) (v : α) :
    (s.update c v) c = v := by simp

private theorem bhl_update_ne {α : Type*} [Zero α] (s : ℤ →₀ α) {c i : ℤ} (v : α) (h : i ≠ c) :
    (s.update c v) i = s i := by rw [Finsupp.coe_update, Function.update_of_ne h]

/-! ## The word `(1, 1) (1, 1)` -/

/-- A first change at cell `0` moves a pattern outwards in the direction `e`: after `g ≥ 1` steps
the outermost three cells are known, with period two in `g`. -/
private theorem bhl_front (f : LocalRule) (hq : f 0 0 0 = 0) (h : LocalRule) (e : ℤ)
    (he : e = 1 ∨ e = -1)
    (hstep : ∀ (s : ℤ →₀ ZMod 2 × ZMod 2) (i : ℤ),
      (bh_so f).finMap (bh_so_quiescent hq) s i
        = ((s i).2, h (s (i + e)).2 (s i).2 (s (i - e)).2 + (s i).1))
    (h000 : h 0 0 0 = 0) (h001 : h 0 0 1 = 1) (h010 : h 0 1 0 = 1) (hr : ∀ a, h a 1 1 = 0)
    (hl : ∀ a, h 1 1 a = 0) (s₀ : ℤ →₀ ZMod 2 × ZMod 2) (hs0 : s₀ 0 = (0, 1))
    (hs : ∀ i, i ≠ 0 → s₀ i = 0) (g : ℕ) (hg : 1 ≤ g) :
    ((bh_so f).finMap (bh_so_quiescent hq))^[g] s₀ (e * g) = (0, 1) ∧
      (g % 2 = 1 →
        ((bh_so f).finMap (bh_so_quiescent hq))^[g] s₀ (e * (g - 1)) = (1, 1)) ∧
      (g % 2 = 0 →
        ((bh_so f).finMap (bh_so_quiescent hq))^[g] s₀ (e * (g - 1)) = (1, 0) ∧
        ((bh_so f).finMap (bh_so_quiescent hq))^[g] s₀ (e * (g - 2)) = (1, 1)) := by
  set F := (bh_so f).finMap (bh_so_quiescent hq) with hF
  have hclear : ∀ (t : ℕ) (i : ℤ), (t : ℤ) < i ∨ i < -(t : ℤ) → F^[t] s₀ i = 0 := by
    intro t
    induction t with
    | zero => exact fun i hi => hs i (by omega)
    | succ t ih =>
      intro i hi
      push_cast at hi
      have he1 : e = 1 ∨ e = -1 := he
      rw [Function.iterate_succ_apply', hstep, ih i (by omega), ih (i + e) (by omega),
        ih (i - e) (by omega)]
      simp [h000]
  have hout : ∀ (t : ℕ) (m : ℤ), (t : ℤ) < m → F^[t] s₀ (e * m) = 0 := by
    intro t m hm
    refine hclear t _ ?_
    rcases he with rfl | rfl <;> omega
  have hnext : ∀ (t : ℕ) (m : ℤ), F^[t + 1] s₀ (e * m)
      = ((F^[t] s₀ (e * m)).2, h (F^[t] s₀ (e * (m + 1))).2 (F^[t] s₀ (e * m)).2
          (F^[t] s₀ (e * (m - 1))).2 + (F^[t] s₀ (e * m)).1) := by
    intro t m
    rw [Function.iterate_succ_apply', hstep, show e * m + e = e * (m + 1) by ring,
      show e * m - e = e * (m - 1) by ring]
  induction g, hg using Nat.le_induction with
  | base =>
    have c0 : F^[0] s₀ (e * 0) = (0, 1) := by simpa using hs0
    have c1 : F^[0] s₀ (e * 1) = 0 := by
      refine hs _ ?_
      rcases he with rfl | rfl <;> norm_num
    have c1' : F^[0] s₀ (e * -1) = 0 := by
      refine hs _ ?_
      rcases he with rfl | rfl <;> norm_num
    have c2 : F^[0] s₀ (e * 2) = 0 := by
      refine hs _ ?_
      rcases he with rfl | rfl <;> norm_num
    refine ⟨?_, fun _ => ?_, fun h => by omega⟩
    · rw [hnext 0, Nat.cast_one, show (1 : ℤ) + 1 = 2 by norm_num, sub_self, c0, c1, c2]
      simp [h001]
    · rw [hnext 0, Nat.cast_one, sub_self, zero_add, zero_sub, c0, c1, c1']
      simp [h010]
  | succ g hg ih =>
    obtain ⟨i0, iodd, ieven⟩ := ih
    have z1 : F^[g] s₀ (e * (g + 1)) = 0 := hout g _ (by omega)
    have z2 : F^[g] s₀ (e * (g + 2)) = 0 := hout g _ (by omega)
    have n0 : F^[g + 1] s₀ (e * ((g + 1 : ℕ) : ℤ)) = (0, 1) := by
      rw [hnext g, Nat.cast_add, Nat.cast_one, show (g : ℤ) + 1 + 1 = g + 2 by ring,
        add_sub_cancel_right, z1, z2, i0]
      simp [h001]
    have e1 : e * (((g + 1 : ℕ) : ℤ) - 1) = e * g := by push_cast; ring
    have e2 : e * (((g + 1 : ℕ) : ℤ) - 2) = e * (g - 1) := by push_cast; ring
    have n1 : F^[g + 1] s₀ (e * g) = (1, h 0 1 (F^[g] s₀ (e * (g - 1))).2) := by
      rw [hnext g, z1, i0]
      simp
    refine ⟨n0, fun hodd => ?_, fun heven => ?_⟩
    · have := (ieven (by omega)).1
      rw [e1, n1, this]
      simp [h010]
    · have := iodd (by omega)
      refine ⟨?_, ?_⟩
      · rw [e1, n1, this]
        simp [hr]
      · rw [e2, hnext g, show (g : ℤ) - 1 + 1 = g by ring, i0, this]
        simp [hl]

/-- Two changes write the word `(1, 1) (1, 1)` on two cells, at every `g`. -/
private theorem bhl_plant_two (f : LocalRule) (hq : f 0 0 0 = 0) (h : LocalRule) (e : ℤ)
    (he : e = 1 ∨ e = -1)
    (hstep : ∀ (s : ℤ →₀ ZMod 2 × ZMod 2) (i : ℤ),
      (bh_so f).finMap (bh_so_quiescent hq) s i
        = ((s i).2, h (s (i + e)).2 (s i).2 (s (i - e)).2 + (s i).1))
    (h000 : h 0 0 0 = 0) (h001 : h 0 0 1 = 1) (h010 : h 0 1 0 = 1) (hr : ∀ a, h a 1 1 = 0)
    (hl : ∀ a, h 1 1 a = 0) (g : ℕ) :
    ∃ (a : ℤ) (k : ℕ) (p : ℤ →₀ ZMod 2 × ZMod 2),
      ReachesWithChange ((bh_so f).finMap (bh_so_quiescent hq))^[g] 0 k p ∧
      p a = (1, 1) ∧ p (a + 1) = (1, 1) := by
  set F := (bh_so f).finMap (bh_so_quiescent hq) with hF
  have h0 : F^[g] 0 = 0 := Function.iterate_fixed (bh_finMap_zero _ _) g
  have run0 : ReachesWithChange F^[g] 0 0 0 := rfl
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    have r1 := bhl_change run0 0 ((1, 1) : ZMod 2 × ZMod 2)
    have r2 := bhl_change r1 1 ((1, 1) : ZMod 2 × ZMod 2)
    refine ⟨0, _, _, r2, ?_, ?_⟩
    · rw [bhl_update_ne _ _ (by omega)]
      simp
    · simp
  · have r1 := bhl_change run0 0 ((0, 1) : ZMod 2 × ZMod 2)
    rw [h0] at r1
    set s₀ : ℤ →₀ ZMod 2 × ZMod 2 := Finsupp.update 0 0 (0, 1) with hs0
    have key := bhl_front f hq h e he hstep h000 h001 h010 hr hl s₀ (bhl_update_self _ _ _)
      (fun i hi => by rw [hs0, bhl_update_ne _ _ hi]; rfl) g hg
    have hne : e * ((g : ℤ) - 1) ≠ e * ((g : ℤ) - 2) := by
      rcases he with rfl | rfl <;> omega
    have pair : ∀ p : ℤ →₀ ZMod 2 × ZMod 2, p (e * (g - 1)) = (1, 1) → p (e * (g - 2)) = (1, 1) →
        ∃ a : ℤ, p a = (1, 1) ∧ p (a + 1) = (1, 1) := by
      intro p h1 h2
      rcases he with rfl | rfl
      · refine ⟨(g : ℤ) - 2, ?_, ?_⟩
        · rwa [one_mul] at h2
        · rwa [one_mul, show (g : ℤ) - 1 = g - 2 + 1 by ring] at h1
      · refine ⟨-((g : ℤ) - 1), ?_, ?_⟩
        · rwa [neg_one_mul] at h1
        · rwa [neg_one_mul, show -((g : ℤ) - 2) = -((g : ℤ) - 1) + 1 by ring] at h2
    rcases Nat.mod_two_eq_zero_or_one g with hp | hp
    · have r2 := bhl_change r1 (e * (g - 1)) ((1, 1) : ZMod 2 × ZMod 2)
      obtain ⟨a, ha, ha'⟩ := pair ((F^[g] s₀).update (e * (g - 1)) (1, 1))
        (bhl_update_self _ _ _)
        (by rw [bhl_update_ne _ _ hne.symm]; exact (key.2.2 hp).2)
      exact ⟨a, _, _, r2, ha, ha'⟩
    · have r2 := bhl_change r1 (e * (g - 2)) ((1, 1) : ZMod 2 × ZMod 2)
      obtain ⟨a, ha, ha'⟩ := pair ((F^[g] s₀).update (e * (g - 2)) (1, 1))
        (by rw [bhl_update_ne _ _ hne]; exact key.2.1 hp)
        (bhl_update_self _ _ _)
      exact ⟨a, _, _, r2, ha, ha'⟩

/-! ## Rule `146`: the rows after three changes -/

/-- The row `t` steps after a change in the past row at cell `0` of the clear state. -/
private def bhl_cone (t i : ℤ) : Prop := -(t - 1) ≤ i ∧ i ≤ t - 1 ∧ (i - t + 1) % 2 = 0

/-- The row `t` steps after the second change, at the cell `-g`. -/
private def bhl_two (g t i : ℤ) : Prop :=
  (-g - t ≤ i ∧ i ≤ -g ∧ (i - g - t) % 2 = 0) ∨
    ((i - g - t + 1) % 2 = 0 ∧ i ≤ g + t - 1 ∧ -g + 1 - t % 2 ≤ i)

private instance (t i : ℤ) : Decidable (bhl_cone t i) := by unfold bhl_cone; infer_instance

private instance (g t i : ℤ) : Decidable (bhl_two g t i) := by unfold bhl_two; infer_instance

private def bhl_ind (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0

/-- The rows of the three stages. -/
private def bhl_row₁ : ℕ → ℤ → ZMod 2
  | 0, i => bhl_ind (i = 0)
  | t + 1, i => bhl_ind (bhl_cone t i)

private def bhl_row₂ (g : ℤ) : ℕ → ℤ → ZMod 2
  | 0, i => bhl_ind (bhl_cone (g - 1) i ∨ i = -g)
  | t + 1, i => bhl_ind (bhl_two g t i)

private def bhl_row₃ (g : ℤ) : ℕ → ℤ → ZMod 2
  | 0, i => bhl_ind (bhl_two g (g - 1) i ∧ i ≠ 0)
  | t + 1, i => bhl_ind (bhl_two g (g + t) i ∧ ¬ bhl_cone t i)

/-- Rows that obey the second-order recurrence are the rows of the run. -/
private theorem bhl_rows (f : LocalRule) (hq : f 0 0 0 = 0) (r : ℕ → ℤ → ZMod 2) (T : ℕ)
    (hrec : ∀ t < T, ∀ i, r (t + 2) i = f (r (t + 1) (i - 1)) (r (t + 1) i) (r (t + 1) (i + 1))
      + r t i)
    (s : ℤ →₀ ZMod 2 × ZMod 2) (hs : ∀ i, s i = (r 0 i, r 1 i)) :
    ∀ t ≤ T, ∀ i, ((bh_so f).finMap (bh_so_quiescent hq))^[t] s i = (r t i, r (t + 1) i) := by
  intro t
  induction t with
  | zero => exact fun _ i => hs i
  | succ t ih =>
    intro ht i
    rw [Function.iterate_succ_apply', bh_window f hq, ih (by omega), ih (by omega),
      ih (by omega), hrec t (by omega)]

private theorem bhl_rec₁ (f : LocalRule)
    (hf : ∀ a b c, f a b c = c + b * c + a + a * b + a * b * c) (t : ℕ) (i : ℤ) :
    bhl_row₁ (t + 2) i = f (bhl_row₁ (t + 1) (i - 1)) (bhl_row₁ (t + 1) i)
      (bhl_row₁ (t + 1) (i + 1)) + bhl_row₁ t i := by
  rw [hf]
  cases t with
  | zero =>
    simp only [bhl_row₁, bhl_ind, bhl_cone]
    split_ifs <;> first | decide | (exfalso; omega)
  | succ t =>
    simp only [bhl_row₁, bhl_ind, bhl_cone]
    push_cast
    split_ifs <;> first | decide | (exfalso; omega)

/-! ### The rows by parity -/

private theorem bhl_two_even {g t j : ℤ} (h : (j - g - t) % 2 = 0) :
    bhl_two g t j ↔ -g - t ≤ j ∧ j ≤ -g := by
  unfold bhl_two
  omega

private theorem bhl_two_odd {g t j : ℤ} (h : (j - g - t) % 2 = 1) :
    bhl_two g t j ↔ j ≤ g + t - 1 ∧ -g + 1 - t % 2 ≤ j := by
  unfold bhl_two
  omega

private theorem bhl_cone_on {t j : ℤ} (h : (j - t) % 2 = 1) :
    bhl_cone t j ↔ -(t - 1) ≤ j ∧ j ≤ t - 1 := by
  unfold bhl_cone
  omega

private theorem bhl_cone_off {t j : ℤ} (h : (j - t) % 2 = 0) : bhl_cone t j ↔ False := by
  rw [iff_false]
  unfold bhl_cone
  omega

private theorem bhl_rec₂ (f : LocalRule)
    (hf : ∀ a b c, f a b c = c + b * c + a + a * b + a * b * c) (g : ℕ) (hg : 1 ≤ g) (t : ℕ)
    (i : ℤ) :
    bhl_row₂ g (t + 2) i = f (bhl_row₂ g (t + 1) (i - 1)) (bhl_row₂ g (t + 1) i)
      (bhl_row₂ g (t + 1) (i + 1)) + bhl_row₂ g t i := by
  rw [hf]
  cases t with
  | zero =>
    simp only [bhl_row₂, bhl_ind]
    push_cast
    rcases Int.emod_two_eq_zero_or_one (i - g) with p | p
    · have h1 : bhl_two g 1 i ↔ i ≤ g + 1 - 1 ∧ -(g : ℤ) + 1 - 1 % 2 ≤ i :=
        bhl_two_odd (by omega)
      have h2 : bhl_two g 0 (i - 1) ↔ i - 1 ≤ g + 0 - 1 ∧ -(g : ℤ) + 1 - 0 % 2 ≤ i - 1 :=
        bhl_two_odd (by omega)
      have h3 : bhl_two g 0 i ↔ -(g : ℤ) - 0 ≤ i ∧ i ≤ -g := bhl_two_even (by omega)
      have h4 : bhl_two g 0 (i + 1) ↔ i + 1 ≤ g + 0 - 1 ∧ -(g : ℤ) + 1 - 0 % 2 ≤ i + 1 :=
        bhl_two_odd (by omega)
      have h5 : bhl_cone ((g : ℤ) - 1) i ↔ -((g : ℤ) - 1 - 1) ≤ i ∧ i ≤ g - 1 - 1 :=
        bhl_cone_on (by omega)
      simp only [h1, h2, h3, h4, h5]
      split_ifs <;> first | decide | (exfalso; omega)
    · have h1 : bhl_two g 1 i ↔ -(g : ℤ) - 1 ≤ i ∧ i ≤ -g := bhl_two_even (by omega)
      have h2 : bhl_two g 0 (i - 1) ↔ -(g : ℤ) - 0 ≤ i - 1 ∧ i - 1 ≤ -g :=
        bhl_two_even (by omega)
      have h3 : bhl_two g 0 i ↔ i ≤ g + 0 - 1 ∧ -(g : ℤ) + 1 - 0 % 2 ≤ i :=
        bhl_two_odd (by omega)
      have h4 : bhl_two g 0 (i + 1) ↔ -(g : ℤ) - 0 ≤ i + 1 ∧ i + 1 ≤ -g :=
        bhl_two_even (by omega)
      have h5 : bhl_cone ((g : ℤ) - 1) i ↔ False := bhl_cone_off (by omega)
      simp only [h1, h2, h3, h4, h5, false_or]
      split_ifs <;> first | decide | (exfalso; omega)
  | succ t =>
    simp only [bhl_row₂, bhl_ind]
    push_cast
    rcases Int.emod_two_eq_zero_or_one (i - g - t) with p | p
    · have h1 : bhl_two g (t + 2) i ↔ -(g : ℤ) - (t + 2) ≤ i ∧ i ≤ -g :=
        bhl_two_even (by omega)
      have h2 : bhl_two g (t + 1) (i - 1) ↔ -(g : ℤ) - (t + 1) ≤ i - 1 ∧ i - 1 ≤ -g :=
        bhl_two_even (by omega)
      have h3 : bhl_two g (t + 1) i ↔
          i ≤ g + (t + 1) - 1 ∧ -(g : ℤ) + 1 - ((t : ℤ) + 1) % 2 ≤ i := bhl_two_odd (by omega)
      have h4 : bhl_two g (t + 1) (i + 1) ↔ -(g : ℤ) - (t + 1) ≤ i + 1 ∧ i + 1 ≤ -g :=
        bhl_two_even (by omega)
      have h5 : bhl_two g t i ↔ -(g : ℤ) - t ≤ i ∧ i ≤ -g := bhl_two_even (by omega)
      simp only [h1, h2, h3, h4, h5]
      split_ifs <;> first | decide | (exfalso; omega)
    · have h1 : bhl_two g (t + 2) i ↔
          i ≤ g + (t + 2) - 1 ∧ -(g : ℤ) + 1 - ((t : ℤ) + 2) % 2 ≤ i :=
        bhl_two_odd (by omega)
      have h2 : bhl_two g (t + 1) (i - 1) ↔
          i - 1 ≤ g + (t + 1) - 1 ∧ -(g : ℤ) + 1 - ((t : ℤ) + 1) % 2 ≤ i - 1 :=
        bhl_two_odd (by omega)
      have h3 : bhl_two g (t + 1) i ↔ -(g : ℤ) - (t + 1) ≤ i ∧ i ≤ -g := bhl_two_even (by omega)
      have h4 : bhl_two g (t + 1) (i + 1) ↔
          i + 1 ≤ g + (t + 1) - 1 ∧ -(g : ℤ) + 1 - ((t : ℤ) + 1) % 2 ≤ i + 1 :=
        bhl_two_odd (by omega)
      have h5 : bhl_two g t i ↔ i ≤ g + t - 1 ∧ -(g : ℤ) + 1 - (t : ℤ) % 2 ≤ i :=
        bhl_two_odd (by omega)
      simp only [h1, h2, h3, h4, h5]
      split_ifs <;> first | decide | (exfalso; omega)

private theorem bhl_rec₃ (f : LocalRule)
    (hf : ∀ a b c, f a b c = c + b * c + a + a * b + a * b * c) (g : ℕ) (hg : 1 ≤ g) (t : ℕ)
    (ht : t < g) (i : ℤ) :
    bhl_row₃ g (t + 2) i = f (bhl_row₃ g (t + 1) (i - 1)) (bhl_row₃ g (t + 1) i)
      (bhl_row₃ g (t + 1) (i + 1)) + bhl_row₃ g t i := by
  rw [hf]
  cases t with
  | zero =>
    simp only [bhl_row₃, bhl_ind]
    push_cast
    simp only [add_zero]
    rcases Int.emod_two_eq_zero_or_one i with p | p
    · have h1 : bhl_two g (g + 1) i ↔
          i ≤ g + (g + 1) - 1 ∧ -(g : ℤ) + 1 - ((g : ℤ) + 1) % 2 ≤ i := bhl_two_odd (by omega)
      have h2 : bhl_two g g (i - 1) ↔ i - 1 ≤ g + g - 1 ∧ -(g : ℤ) + 1 - (g : ℤ) % 2 ≤ i - 1 :=
        bhl_two_odd (by omega)
      have h3 : bhl_two g g i ↔ -(g : ℤ) - g ≤ i ∧ i ≤ -g := bhl_two_even (by omega)
      have h4 : bhl_two g g (i + 1) ↔ i + 1 ≤ g + g - 1 ∧ -(g : ℤ) + 1 - (g : ℤ) % 2 ≤ i + 1 :=
        bhl_two_odd (by omega)
      have h5 : bhl_two g ((g : ℤ) - 1) i ↔
          i ≤ g + ((g : ℤ) - 1) - 1 ∧ -(g : ℤ) + 1 - ((g : ℤ) - 1) % 2 ≤ i :=
        bhl_two_odd (by omega)
      have c1 : bhl_cone 1 i ↔ -((1 : ℤ) - 1) ≤ i ∧ i ≤ 1 - 1 := bhl_cone_on (by omega)
      have c2 : bhl_cone 0 (i - 1) ↔ -((0 : ℤ) - 1) ≤ i - 1 ∧ i - 1 ≤ 0 - 1 :=
        bhl_cone_on (by omega)
      have c3 : bhl_cone 0 i ↔ False := bhl_cone_off (by omega)
      have c4 : bhl_cone 0 (i + 1) ↔ -((0 : ℤ) - 1) ≤ i + 1 ∧ i + 1 ≤ 0 - 1 :=
        bhl_cone_on (by omega)
      simp only [h1, h2, h3, h4, h5, c1, c2, c3, c4, not_false_eq_true, and_true]
      split_ifs <;> first | decide | (exfalso; omega)
    · have h1 : bhl_two g (g + 1) i ↔ -(g : ℤ) - (g + 1) ≤ i ∧ i ≤ -g := bhl_two_even (by omega)
      have h2 : bhl_two g g (i - 1) ↔ -(g : ℤ) - g ≤ i - 1 ∧ i - 1 ≤ -g := bhl_two_even (by omega)
      have h3 : bhl_two g g i ↔ i ≤ g + g - 1 ∧ -(g : ℤ) + 1 - (g : ℤ) % 2 ≤ i :=
        bhl_two_odd (by omega)
      have h4 : bhl_two g g (i + 1) ↔ -(g : ℤ) - g ≤ i + 1 ∧ i + 1 ≤ -g := bhl_two_even (by omega)
      have h5 : bhl_two g ((g : ℤ) - 1) i ↔ -(g : ℤ) - ((g : ℤ) - 1) ≤ i ∧ i ≤ -g :=
        bhl_two_even (by omega)
      have c1 : bhl_cone 1 i ↔ False := bhl_cone_off (by omega)
      have c2 : bhl_cone 0 (i - 1) ↔ False := bhl_cone_off (by omega)
      have c3 : bhl_cone 0 i ↔ -((0 : ℤ) - 1) ≤ i ∧ i ≤ 0 - 1 := bhl_cone_on (by omega)
      have c4 : bhl_cone 0 (i + 1) ↔ False := bhl_cone_off (by omega)
      simp only [h1, h2, h3, h4, h5, c1, c2, c3, c4, not_false_eq_true, and_true]
      split_ifs <;> first | decide | (exfalso; omega)
  | succ t =>
    simp only [bhl_row₃, bhl_ind]
    push_cast
    rcases Int.emod_two_eq_zero_or_one (i - t) with p | p
    · have h1 : bhl_two g (g + (t + 2)) i ↔
          -(g : ℤ) - (g + (t + 2)) ≤ i ∧ i ≤ -g := bhl_two_even (by omega)
      have h2 : bhl_two g (g + (t + 1)) (i - 1) ↔
          -(g : ℤ) - (g + (t + 1)) ≤ i - 1 ∧ i - 1 ≤ -g := bhl_two_even (by omega)
      have h3 : bhl_two g (g + (t + 1)) i ↔ i ≤ g + (g + (t + 1)) - 1 ∧
          -(g : ℤ) + 1 - ((g : ℤ) + (t + 1)) % 2 ≤ i := bhl_two_odd (by omega)
      have h4 : bhl_two g (g + (t + 1)) (i + 1) ↔
          -(g : ℤ) - (g + (t + 1)) ≤ i + 1 ∧ i + 1 ≤ -g := bhl_two_even (by omega)
      have h5 : bhl_two g (g + t) i ↔ -(g : ℤ) - (g + t) ≤ i ∧ i ≤ -g := bhl_two_even (by omega)
      have c1 : bhl_cone (t + 2) i ↔ False := bhl_cone_off (by omega)
      have c2 : bhl_cone (t + 1) (i - 1) ↔ False := bhl_cone_off (by omega)
      have c3 : bhl_cone (t + 1) i ↔ -((t : ℤ) + 1 - 1) ≤ i ∧ i ≤ t + 1 - 1 :=
        bhl_cone_on (by omega)
      have c4 : bhl_cone (t + 1) (i + 1) ↔ False := bhl_cone_off (by omega)
      have c5 : bhl_cone t i ↔ False := bhl_cone_off (by omega)
      simp only [h1, h2, h3, h4, h5, c1, c2, c3, c4, c5, not_false_eq_true, and_true]
      split_ifs <;> first | decide | (exfalso; omega)
    · have h1 : bhl_two g (g + (t + 2)) i ↔ i ≤ g + (g + (t + 2)) - 1 ∧
          -(g : ℤ) + 1 - ((g : ℤ) + (t + 2)) % 2 ≤ i := bhl_two_odd (by omega)
      have h2 : bhl_two g (g + (t + 1)) (i - 1) ↔ i - 1 ≤ g + (g + (t + 1)) - 1 ∧
          -(g : ℤ) + 1 - ((g : ℤ) + (t + 1)) % 2 ≤ i - 1 := bhl_two_odd (by omega)
      have h3 : bhl_two g (g + (t + 1)) i ↔ -(g : ℤ) - (g + (t + 1)) ≤ i ∧ i ≤ -g :=
        bhl_two_even (by omega)
      have h4 : bhl_two g (g + (t + 1)) (i + 1) ↔ i + 1 ≤ g + (g + (t + 1)) - 1 ∧
          -(g : ℤ) + 1 - ((g : ℤ) + (t + 1)) % 2 ≤ i + 1 := bhl_two_odd (by omega)
      have h5 : bhl_two g (g + t) i ↔ i ≤ g + (g + t) - 1 ∧
          -(g : ℤ) + 1 - ((g : ℤ) + t) % 2 ≤ i := bhl_two_odd (by omega)
      have c1 : bhl_cone (t + 2) i ↔ -((t : ℤ) + 2 - 1) ≤ i ∧ i ≤ t + 2 - 1 :=
        bhl_cone_on (by omega)
      have c2 : bhl_cone (t + 1) (i - 1) ↔ -((t : ℤ) + 1 - 1) ≤ i - 1 ∧ i - 1 ≤ t + 1 - 1 :=
        bhl_cone_on (by omega)
      have c3 : bhl_cone (t + 1) i ↔ False := bhl_cone_off (by omega)
      have c4 : bhl_cone (t + 1) (i + 1) ↔ -((t : ℤ) + 1 - 1) ≤ i + 1 ∧ i + 1 ≤ t + 1 - 1 :=
        bhl_cone_on (by omega)
      have c5 : bhl_cone t i ↔ -((t : ℤ) - 1) ≤ i ∧ i ≤ t - 1 := bhl_cone_on (by omega)
      simp only [h1, h2, h3, h4, h5, c1, c2, c3, c4, c5, not_false_eq_true, and_true]
      split_ifs <;> first | decide | (exfalso; omega)

/-- Four changes write the word `(1, 1) (0, 0) (1, 1)` on three cells at rule `146`. -/
private theorem bhl_plant_three (f : LocalRule) (hq : f 0 0 0 = 0)
    (hf : ∀ a b c, f a b c = c + b * c + a + a * b + a * b * c) (g : ℕ) :
    ∃ (k : ℕ) (p : ℤ →₀ ZMod 2 × ZMod 2),
      ReachesWithChange ((bh_so f).finMap (bh_so_quiescent hq))^[g] 0 k p ∧
      p (-g) = (1, 1) ∧ p (-g + 1) = (0, 0) ∧ p (-g + 2) = (1, 1) := by
  set F := (bh_so f).finMap (bh_so_quiescent hq) with hF
  have h0 : F^[g] 0 = 0 := Function.iterate_fixed (bh_finMap_zero _ _) g
  have run0 : ReachesWithChange F^[g] 0 0 0 := rfl
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    have r1 := bhl_change run0 0 ((1, 1) : ZMod 2 × ZMod 2)
    have r2 := bhl_change r1 2 ((1, 1) : ZMod 2 × ZMod 2)
    refine ⟨_, _, r2, ?_, ?_, ?_⟩
    · rw [bhl_update_ne _ _ (by omega)]
      simp
    · rw [bhl_update_ne _ _ (by omega)]
      change (Finsupp.update 0 0 ((1, 1) : ZMod 2 × ZMod 2)) (-((0 : ℕ) : ℤ) + 1) = (0, 0)
      rw [bhl_update_ne _ _ (by omega)]
      rfl
    · simp
  -- the first change
  have r1 := bhl_change run0 0 ((1, 0) : ZMod 2 × ZMod 2)
  rw [h0] at r1
  set p₁ : ℤ →₀ ZMod 2 × ZMod 2 := Finsupp.update 0 0 (1, 0) with hp₁
  have s1 : ∀ i, p₁ i = (bhl_row₁ 0 i, bhl_row₁ 1 i) := by
    intro i
    have h1 : bhl_row₁ 1 i = 0 := by
      simp only [bhl_row₁, bhl_ind, bhl_cone, Nat.cast_zero]
      rw [ite_eq_right (by omega)]
    rw [h1]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hp₁, bhl_update_self]
      rfl
    · rw [hp₁, bhl_update_ne _ _ hi]
      simp only [bhl_row₁, bhl_ind, ite_eq_right hi]
      rfl
  have t1 : ∀ i, F^[g] p₁ i = (bhl_row₁ g i, bhl_row₁ (g + 1) i) :=
    bhl_rows f hq bhl_row₁ g (fun t _ i => bhl_rec₁ f hf t i) p₁ s1 g le_rfl
  obtain ⟨m, hm⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  have hmz : (m : ℤ) = (g : ℤ) - 1 := by omega
  -- the second change
  have r2 := bhl_change r1 (-g) ((1, 1) : ZMod 2 × ZMod 2)
  set p₂ := (F^[g] p₁).update (-g) ((1, 1) : ZMod 2 × ZMod 2) with hp₂
  have s2 : ∀ i, p₂ i = (bhl_row₂ g 0 i, bhl_row₂ g 1 i) := by
    intro i
    rcases eq_or_ne i (-g) with rfl | hi
    · have a : bhl_row₂ g 0 (-g) = 1 := by
        simp only [bhl_row₂, bhl_ind, or_true, ite_true]
      have b : bhl_row₂ g 1 (-g) = 1 := by
        simp only [bhl_row₂, bhl_ind, bhl_two, Nat.cast_zero]
        rw [ite_eq_left (by omega)]
      rw [hp₂, bhl_update_self, a, b]
    · have a : bhl_row₂ g 0 i = bhl_row₁ g i := by
        simp only [bhl_row₂, hm, bhl_row₁, bhl_ind]
        rw [show (((m + 1 : ℕ) : ℤ)) - 1 = m by push_cast; ring]
        refine ite_congr (propext ⟨fun h => h.resolve_right ?_, Or.inl⟩) (fun _ => rfl)
          (fun _ => rfl)
        omega
      have b : bhl_row₂ g 1 i = bhl_row₁ (g + 1) i := by
        simp only [bhl_row₂, bhl_row₁, bhl_ind, bhl_two, bhl_cone, Nat.cast_zero]
        refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        omega
      rw [hp₂, bhl_update_ne _ _ hi, t1, a, b]
  have t2 : ∀ i, F^[g] p₂ i = (bhl_row₂ g g i, bhl_row₂ g (g + 1) i) :=
    bhl_rows f hq (bhl_row₂ g) g (fun t _ i => bhl_rec₂ f hf g hg t i) p₂ s2 g le_rfl
  have t2a : ∀ i, bhl_row₂ g g i = bhl_ind (bhl_two g (g - 1) i) := fun i => by
    rw [← hmz]
    exact congrArg (fun t => bhl_row₂ (g : ℤ) t i) hm
  have t2b : ∀ i, bhl_row₂ g (g + 1) i = bhl_ind (bhl_two g g i) := fun i => rfl
  -- the third change
  have r3 := bhl_change r2 0 (0 : ZMod 2 × ZMod 2)
  set p₃ := (F^[g] p₂).update 0 (0 : ZMod 2 × ZMod 2) with hp₃
  have s3 : ∀ i, p₃ i = (bhl_row₃ g 0 i, bhl_row₃ g 1 i) := by
    intro i
    have b : bhl_row₃ g 1 i = bhl_ind (bhl_two g g i) := by
      simp only [bhl_row₃, bhl_ind, Nat.cast_zero, add_zero]
      refine ite_congr (propext ⟨And.left, fun h => ⟨h, ?_⟩⟩) (fun _ => rfl) (fun _ => rfl)
      unfold bhl_cone
      omega
    rcases eq_or_ne i 0 with rfl | hi
    · have a : bhl_row₃ g 0 0 = 0 := by
        simp [bhl_row₃, bhl_ind]
      have c : bhl_ind (bhl_two g g 0) = 0 := by
        unfold bhl_ind bhl_two
        rw [ite_eq_right (by omega)]
      rw [hp₃, bhl_update_self, a, b, c]
      rfl
    · have a : bhl_row₃ g 0 i = bhl_ind (bhl_two g (g - 1) i) := by
        simp only [bhl_row₃, bhl_ind]
        exact ite_congr (propext (and_iff_left hi)) (fun _ => rfl) (fun _ => rfl)
      rw [hp₃, bhl_update_ne _ _ hi, t2, t2a, t2b, a, b]
  have t3 : ∀ i, F^[g] p₃ i = (bhl_row₃ g g i, bhl_row₃ g (g + 1) i) :=
    bhl_rows f hq (bhl_row₃ g) g (fun t ht i => bhl_rec₃ f hf g hg t ht i) p₃ s3 g le_rfl
  have t3a : ∀ i, bhl_row₃ g g i
      = bhl_ind (bhl_two g (g + m) i ∧ ¬ bhl_cone m i) := fun i =>
    congrArg (fun t => bhl_row₃ (g : ℤ) t i) hm
  have t3b : ∀ i, bhl_row₃ g (g + 1) i
      = bhl_ind (bhl_two g (g + g) i ∧ ¬ bhl_cone g i) := fun i => rfl
  -- the fourth change
  have r4 := bhl_change r3 (-g + 2) ((1, 1) : ZMod 2 × ZMod 2)
  refine ⟨_, _, r4, ?_, ?_, bhl_update_self _ _ _⟩
  · have a : bhl_ind (bhl_two g (g + m) (-g) ∧ ¬ bhl_cone m (-g)) = 1 := by
      unfold bhl_ind bhl_two bhl_cone
      rw [ite_eq_left (by omega)]
    have b : bhl_ind (bhl_two g (g + g) (-g) ∧ ¬ bhl_cone g (-g)) = 1 := by
      unfold bhl_ind bhl_two bhl_cone
      rw [ite_eq_left (by omega)]
    rw [bhl_update_ne _ _ (by omega), t3, t3a, t3b, a, b]
  · have a : bhl_ind (bhl_two g (g + m) (-g + 1) ∧ ¬ bhl_cone m (-g + 1)) = 0 := by
      unfold bhl_ind bhl_two bhl_cone
      rw [ite_eq_right (by omega)]
    have b : bhl_ind (bhl_two g (g + g) (-g + 1) ∧ ¬ bhl_cone g (-g + 1)) = 0 := by
      unfold bhl_ind bhl_two bhl_cone
      rw [ite_eq_right (by omega)]
    rw [bhl_update_ne _ _ (by omega), t3, t3a, t3b, a, b]

/-! ## The seven rules -/

/-- From a blocking word that changes make at this `g`, the second-order rule brings any two
finite states to one. -/
private theorem bhl_common (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ) {a : ℤ} {w : ℕ}
    {u : ℕ → ℤ → ZMod 2 × ZMod 2} (hw : (bh_so f).IsBlocking (bh_so_quiescent hq) a w u)
    (hplant : ∃ k p, ReachesWithChange ((bh_so f).finMap (bh_so_quiescent hq))^[g] 0 k p ∧
      ∀ i, a ≤ i → i < a + w → p i = u 0 i)
    (x y : FiniteConfiguration × FiniteConfiguration) :
    ∃ k z, ReachesBy PairChange (f.secondOrder hq)^[g] x k z ∧
      ReachesBy PairChange (f.secondOrder hq)^[g] y k z := by
  obtain ⟨k, s, hx, hy⟩ := exists_reachesWithChange_common_of_isBlocking _ (bh_so_quiescent hq)
    (bh_so_injective _ hq) g hw hplant (bh_join x) (bh_join y)
  obtain ⟨z, hz⟩ := bh_join_surjective s
  exact ⟨k, z, bh_so_run _ hq g k x hx z hz, bh_so_run _ hq g k y hy z hz⟩

/-- **The second-order rules of `6`, `20`, `22`, `38`, `52`, `54` and `146` bring any two finite
states to one state** ([RuleSpace] §6), with a change of at most one cell after each `g`-th step,
for every `g`. The blocking word is written by two changes at the first six and by four at
`146`. -/
theorem exists_reachesBy_common_secondOrder_later {n : Fin 256}
    (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (hn : n ∈ ({6, 20, 22, 38, 52, 54, 146} : Finset (Fin 256)))
    (g : ℕ) (x y : FiniteConfiguration × FiniteConfiguration) :
    ∃ k z, ReachesBy PairChange ((LocalRule.ofWolfram n).secondOrder hq)^[g] x k z ∧
      ReachesBy PairChange ((LocalRule.ofWolfram n).secondOrder hq)^[g] y k z := by
  have two : ∀ (f : LocalRule) (hq : f 0 0 0 = 0) (h : LocalRule) (e : ℤ), (e = 1 ∨ e = -1) →
      (∀ (s : ℤ →₀ ZMod 2 × ZMod 2) (i : ℤ), (bh_so f).finMap (bh_so_quiescent hq) s i
        = ((s i).2, h (s (i + e)).2 (s i).2 (s (i - e)).2 + (s i).1)) →
      h 0 0 0 = 0 → h 0 0 1 = 1 → h 0 1 0 = 1 → (∀ a, h a 1 1 = 0) → (∀ a, h 1 1 a = 0) →
      (∀ a, f a 1 1 = 0) → (∀ a, f 1 1 a = 0) →
      ∃ k z, ReachesBy PairChange (f.secondOrder hq)^[g] x k z ∧
        ReachesBy PairChange (f.secondOrder hq)^[g] y k z := by
    intro f hq h e he hstep h000 h001 h010 hr hl fr fl
    obtain ⟨a, k, p, hrun, ha, ha'⟩ :=
      bhl_plant_two f hq h e he hstep h000 h001 h010 hr hl g
    refine bhl_common f hq g (bh_word_two f hq a (1, 1) (1, 1) (fun l => by simp [fr])
      (fun l => by simp [fl])) ⟨k, p, hrun, fun i hi hi' => ?_⟩ x y
    rcases (show i = a ∨ i = a + 1 by omega) with rfl | rfl
    · simpa using ha
    · rw [ite_eq_right (by omega)]
      exact ha'
  have left : ∀ m ∈ ({6, 22, 38, 54} : Finset (Fin 256)),
      LocalRule.ofWolfram m 0 0 1 = 1 ∧ LocalRule.ofWolfram m 0 1 0 = 1 ∧
      (∀ a : ZMod 2, LocalRule.ofWolfram m a 1 1 = 0) ∧
      ∀ a : ZMod 2, LocalRule.ofWolfram m 1 1 a = 0 := by
    decide +kernel
  have right : ∀ m ∈ ({20, 52} : Finset (Fin 256)),
      LocalRule.ofWolfram m 1 0 0 = 1 ∧ LocalRule.ofWolfram m 0 1 0 = 1 ∧
      (∀ a : ZMod 2, LocalRule.ofWolfram m a 1 1 = 0) ∧
      ∀ a : ZMod 2, LocalRule.ofWolfram m 1 1 a = 0 := by
    decide +kernel
  have split : ({6, 20, 22, 38, 52, 54, 146} : Finset (Fin 256))
      ⊆ {6, 22, 38, 54} ∪ {20, 52} ∪ {146} := by decide +kernel
  have h := split hn
  simp only [Finset.mem_union, Finset.mem_singleton] at h
  rcases h with (h | h) | h
  · obtain ⟨c1, c2, c3, c4⟩ := left n h
    refine two _ hq (LocalRule.ofWolfram n) (-1) (Or.inr rfl) (fun s i => ?_) hq c1 c2 c3 c4 c3 c4
    rw [bh_window _ hq, show i + -1 = i - 1 by ring, sub_neg_eq_add]
  · obtain ⟨c1, c2, c3, c4⟩ := right n h
    refine two _ hq (fun a b c => LocalRule.ofWolfram n c b a) 1 (Or.inl rfl) (fun s i => ?_)
      hq c1 c2 (fun a => c4 a) (fun a => c3 a) c3 c4
    rw [bh_window _ hq]
  · subst h
    have hf : ∀ a b c, LocalRule.ofWolfram 146 a b c
        = c + b * c + a + a * b + a * b * c := by decide
    obtain ⟨k, p, hrun, p0, p1, p2⟩ := bhl_plant_three _ hq hf g
    have h10 : ∀ a : ZMod 2, LocalRule.ofWolfram 146 a 1 0 = 0 := by decide
    have h01 : ∀ a : ZMod 2, LocalRule.ofWolfram 146 0 1 a = 0 := by decide
    have h101 : LocalRule.ofWolfram 146 1 0 1 = 0 := by decide
    have word := bh_word_three _ hq (fun _ => (1, 1)) (fun _ => (0, 0)) (fun _ => (1, 1))
      (fun _ l => by simp [h10]) (fun _ => by simp [h101]) (fun _ l => by simp [h01])
    refine bhl_common _ hq g (word.translate (-g + 1)) ⟨k, p, hrun, fun i hi hi' => ?_⟩ x y
    rcases (show i = -g ∨ i = -g + 1 ∨ i = -g + 2 by omega) with rfl | rfl | rfl
    · rw [ite_eq_left (by omega)]
      exact p0
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact p1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact p2

/-! ## Every word at a permutive rule -/

/-- **Every finite word is written at a rule permutive in its leftmost cell** ([RuleSpace] §6): at
a quiescent rule of any radius over finitely many states, a run from the clear state with blocks of
`g` steps and one change after each writes any word, somewhere on the line, at every `g`. -/
theorem exists_reachesWithChange_word_of_leftPermutive {α : Type*} {r : ℕ} [Zero α] [Finite α]
    (f : RadiusRule r α) (hf : f.Quiescent)
    (hperm : ∀ w w' : Fin (2 * r + 1) → α, (∀ j, j ≠ 0 → w j = w' j) → f w = f w' → w 0 = w' 0)
    (g D : ℕ) (u : ℤ → α) :
    ∃ k p a, ReachesWithChange (f.finMap hf)^[g] 0 k p ∧ ∀ i, 0 ≤ i → i < D → p (a + i) = u i := by
  classical
  -- the word of the `D` cells that end at `c`
  set win : ℤ → (ℤ →₀ α) → Fin D → α := fun c s j => s (c - D + 1 + j) with hwin
  set clear : ℤ → (ℤ →₀ α) → Prop := fun c s => ∀ i, c < i → s i = 0 with hclear
  -- the map that carries a word to the next one
  set Φ : (Fin D → α) → Fin D → α := fun v j =>
    f (fun l => if h : (j : ℕ) + l < D then v ⟨j + l, h⟩ else 0) with hΦ
  have hstep : ∀ (c : ℤ) (s : ℤ →₀ α), clear c s →
      clear (c + r) (f.finMap hf s) ∧ win (c + r) (f.finMap hf s) = Φ (win c s) := by
    intro c s hs
    constructor
    · intro i hi
      rw [RadiusRule.finMap_apply]
      have : (fun j : Fin (2 * r + 1) => s (i - r + j)) = fun _ => 0 := by
        funext j
        exact hs _ (by omega)
      rw [this]
      exact hf
    · funext j
      simp only [hwin, hΦ]
      rw [RadiusRule.finMap_apply]
      congr 1
      funext l
      split_ifs with h
      · push_cast
        congr 1
        ring
      · refine hs _ ?_
        omega
  have hsteps : ∀ (m : ℕ) (c : ℤ) (s : ℤ →₀ α), clear c s →
      clear (c + (r * m : ℕ)) ((f.finMap hf)^[m] s) ∧
        win (c + (r * m : ℕ)) ((f.finMap hf)^[m] s) = Φ^[m] (win c s) := by
    intro m
    induction m with
    | zero =>
      intro c s hs
      simp only [Nat.mul_zero, Nat.cast_zero, add_zero, Function.iterate_zero, id_eq]
      exact ⟨hs, trivial⟩
    | succ m ih =>
      intro c s hs
      obtain ⟨h1, h2⟩ := ih c s hs
      have h3 := hstep _ _ h1
      have e : c + ((r * (m + 1) : ℕ) : ℤ) = c + (r * m : ℕ) + r := by push_cast; ring
      rw [e, Function.iterate_succ_apply', Function.iterate_succ_apply', ← h2]
      exact h3
  have hΦinj : Function.Injective Φ := by
    intro v v' h
    have key : ∀ (n : ℕ) (j : Fin D), D - (j : ℕ) ≤ n → v j = v' j := by
      intro n
      induction n with
      | zero => exact fun j hj => by have := j.isLt; omega
      | succ n ih =>
        intro j hj
        have hj0 : (j : ℕ) + ((0 : Fin (2 * r + 1)) : ℕ) < D := by simp
        have := hperm (fun l => if h : (j : ℕ) + l < D then v ⟨j + l, h⟩ else 0)
          (fun l => if h : (j : ℕ) + l < D then v' ⟨j + l, h⟩ else 0) (fun l hl => by
            have hl' : 0 < (l : ℕ) := Nat.pos_of_ne_zero fun h => hl (Fin.ext h)
            split_ifs with hlt
            · exact ih _ (show D - ((j : ℕ) + l) ≤ n by omega)
            · rfl) (congrFun h j)
        rw [dite_eq_left hj0, dite_eq_left hj0] at this
        simpa using this
    exact funext fun j => key _ j le_rfl
  -- the words that the runs write
  set R : Set (Fin D → α) := {v | ∃ k p, ReachesWithChange (f.finMap hf)^[g] 0 k p ∧
    clear ((r * (g * k) : ℕ) : ℤ) p ∧ win ((r * (g * k) : ℕ) : ℤ) p = v} with hR
  have h0 : (0 : Fin D → α) ∈ R := ⟨0, 0, rfl, fun _ _ => rfl, rfl⟩
  -- the block followed by a permutation of the states at one cell of the window
  have hmove : ∀ (c : Fin D) (σ : Equiv.Perm α), ∀ v ∈ R,
      Function.update (Φ^[g] v) c (σ (Φ^[g] v c)) ∈ R := by
    rintro c σ _ ⟨k, p, hrun, hcl, rfl⟩
    obtain ⟨h1, h2⟩ := hsteps g _ p hcl
    have e : ((r * (g * (k + 1)) : ℕ) : ℤ) = ((r * (g * k) : ℕ) : ℤ) + (r * g : ℕ) := by
      push_cast; ring
    set N : ℤ := ((r * (g * k) : ℕ) : ℤ) + (r * g : ℕ) with hN
    set d : ℤ := N - D + 1 + c with hd
    have hdN : d ≤ N := by have := c.isLt; omega
    refine ⟨k + 1, ((f.finMap hf)^[g] p).update d (σ ((f.finMap hf)^[g] p d)),
      bhl_change hrun _ _, ?_, ?_⟩
    · intro i hi
      rw [e] at hi
      rw [bhl_update_ne _ _ (by omega)]
      exact h1 i hi
    · rw [e, ← h2]
      funext j
      simp only [hwin]
      rcases eq_or_ne j c with rfl | hj
      · rw [Function.update_self, ← hd, bhl_update_self]
      · rw [Function.update_of_ne hj, bhl_update_ne]
        intro h
        exact hj (Fin.ext (by omega))
  have hPinj : ∀ (c : Fin D) (σ : Equiv.Perm α), Function.Injective fun v : Fin D → α =>
      Function.update (Φ^[g] v) c (σ (Φ^[g] v c)) := by
    intro c σ v v' h
    refine hΦinj.iterate g (funext fun j => ?_)
    rcases eq_or_ne j c with rfl | hj
    · have := congrFun h j
      simpa using this
    · have := congrFun h j
      simpa [Function.update_of_ne hj] using this
  have hΦR : ∀ v ∈ R, Φ^[g] v ∈ R := by
    intro v hv
    rcases isEmpty_or_nonempty (Fin D) with hD | ⟨⟨c⟩⟩
    · rwa [Subsingleton.elim (Φ^[g] v) 0]
    · simpa using hmove c (Equiv.refl α) v hv
  have hRfin : R.Finite := Set.toFinite _
  have hsurj : R ⊆ Φ^[g] '' R := by
    have himg : Φ^[g] '' R = R := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ hRfin
      · rintro _ ⟨v, hv, rfl⟩
        exact hΦR v hv
      · rw [Set.ncard_image_of_injective _ (hΦinj.iterate g)]
    exact himg.ge
  have hchange : ∀ (c : Fin D) (a : α), ∀ v ∈ R, Function.update v c a ∈ R := by
    intro c a v hv
    obtain ⟨v', hv', rfl⟩ := hsurj hv
    have := hmove c (Equiv.swap (Φ^[g] v' c) a) v' hv'
    rwa [Equiv.swap_apply_left] at this
  have hall : ∀ (v : Fin D → α), v ∈ R := by
    intro v
    have : ∀ T : Finset (Fin D), ∀ v : Fin D → α, (∀ j ∉ T, v j = 0) → v ∈ R := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro v hv
        have : v = 0 := funext fun j => hv j (by simp)
        exact this ▸ h0
      | insert c T hc ih =>
        intro v hv
        have h1 := ih (Function.update v c 0) fun j hj => by
          rcases eq_or_ne j c with rfl | hjc
          · simp
          · rw [Function.update_of_ne hjc]
            exact hv j (by simp [hjc, hj])
        have h2 := hchange c (v c) _ h1
        rwa [Function.update_idem, Function.update_eq_self] at h2
    exact this Finset.univ v fun j hj => absurd (Finset.mem_univ j) hj
  obtain ⟨k, p, hrun, -, hp⟩ := hall fun j => u j
  exact ⟨k, p, ((r * (g * k) : ℕ) : ℤ) - D + 1, hrun, fun i _ hi => congrFun hp ⟨i, hi⟩⟩

/-- **The hypotheses hold together** at rule `30`: it is quiescent and permutive in its leftmost
cell, and it is not additive. -/
theorem exists_reachesWithChange_word_of_leftPermutive_nonvacuous :
    ∃ hf : (RadiusRule.ofLocalRule (LocalRule.ofWolfram 30)).Quiescent,
      (∀ w w' : Fin (2 * 1 + 1) → ZMod 2, (∀ j, j ≠ 0 → w j = w' j) →
        RadiusRule.ofLocalRule (LocalRule.ofWolfram 30) w
          = RadiusRule.ofLocalRule (LocalRule.ofWolfram 30) w' → w 0 = w' 0) ∧
      (¬ ∃ p q s : ZMod 2, ∀ a b c, LocalRule.ofWolfram 30 a b c = p * a + q * b + s * c) ∧
      ∀ (g D : ℕ) (u : ℤ → ZMod 2), ∃ k p a,
        ReachesWithChange
          ((RadiusRule.ofLocalRule (LocalRule.ofWolfram 30)).finMap hf)^[g] 0 k p ∧
        ∀ i, 0 ≤ i → i < D → p (a + i) = u i := by
  have hq : (RadiusRule.ofLocalRule (LocalRule.ofWolfram 30)).Quiescent := by
    change LocalRule.ofWolfram 30 0 0 0 = 0
    decide
  have hperm : ∀ w w' : Fin (2 * 1 + 1) → ZMod 2, (∀ j, j ≠ 0 → w j = w' j) →
      RadiusRule.ofLocalRule (LocalRule.ofWolfram 30) w
        = RadiusRule.ofLocalRule (LocalRule.ofWolfram 30) w' → w 0 = w' 0 := by
    have key : ∀ a a' b c : ZMod 2,
        LocalRule.ofWolfram 30 a b c = LocalRule.ofWolfram 30 a' b c → a = a' := by decide
    intro w w' h he
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    unfold RadiusRule.ofLocalRule at he
    rw [← h1, ← h2] at he
    exact key _ _ _ _ he
  have hadd : ¬ ∃ p q s : ZMod 2, ∀ a b c,
      LocalRule.ofWolfram 30 a b c = p * a + q * b + s * c := by decide
  exact ⟨hq, hperm, hadd,
    fun g D u => exists_reachesWithChange_word_of_leftPermutive _ hq hperm g D u⟩

end ECA

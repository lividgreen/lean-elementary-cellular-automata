module

public import ECA.ScheduleCount
public import ECA.SecondOrder

/-!
# Changes read backwards, and a count that never rises ([RuleSpace] §6)

A run of blocks of a map with a move after each block can be read backwards when the map is undone
by itself seen through an involution. At the second-order rule of an elementary rule the
involution exchanges the two rows, so what rare changes can make from the zero state is what they
can clear to it. And a map that never raises a count which one changed cell always lowers is
cleared by one change after every block.

## Main results

* `ReachesBy` — a run of `k` steps of a map, each followed by a move along a relation.
* `reachesBy_iff_mirror` — such a run from `x` to `z` is a run from `R (G z)` to `R (G x)`, for an
  involution `R` with `R ∘ G` an involution and the relation reversed by `R`.
* `PairChange` — two pairs of finite rows differ in at most one cell.
* `secondOrder_reachesBy_iff_mirror`, `secondOrder_forall_made_iff_forall_cleared` — the reading
  at the second-order rule of a quiescent elementary rule.
* `reachesWithChange_zero_of_count` — a count that never rises and that one changed cell lowers
  brings every state to the zero state; `RadiusRule.reachesWithChange_zero_of_card_support_le` is
  the number of set cells of a rule of any radius ([RuleSpace] §6 Proposition 6.6), and
  `reachesWithChange_zero_of_count_nonvacuous` meets the hypotheses at rule `170`.
-/

@[expose] public section

namespace ECA

open LocalRule

/-! ## Runs read backwards -/

/-- `z` is reached from `x` in `k` steps of `G`, each followed by a move along `r`. -/
def ReachesBy {X : Type*} (r : X → X → Prop) (G : X → X) (x : X) : ℕ → X → Prop
  | 0, z => z = x
  | k + 1, z => ∃ y, ReachesBy r G x k y ∧ r (G y) z

/-- A run of `k + 1` steps is its first step followed by a run of `k`. -/
private theorem reachesBy_succ_iff_first {X : Type*} {r : X → X → Prop} {G : X → X} {x z : X}
    {k : ℕ} : ReachesBy r G x (k + 1) z ↔ ∃ y, r (G x) y ∧ ReachesBy r G y k z := by
  induction k generalizing z with
  | zero =>
    constructor
    · rintro ⟨y, rfl, h⟩
      exact ⟨z, h, rfl⟩
    · rintro ⟨y, h, rfl⟩
      exact ⟨x, rfl, h⟩
  | succ k ih =>
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨w, hw, hwy⟩ := ih.1 hy
      exact ⟨w, hw, y, hwy, h⟩
    · rintro ⟨w, hw, y, hwy, h⟩
      exact ⟨y, ih.2 ⟨w, hw, hwy⟩, h⟩

/-- A run read backwards through `R` is a run. -/
private theorem reachesBy_mirror {X : Type*} {r : X → X → Prop} {G R : X → X}
    (hR : ∀ x, R (R x) = x) (hG : ∀ x, R (G (R (G x))) = x)
    (hr : ∀ x y, r x y → r (R y) (R x)) {x z : X} {k : ℕ} (h : ReachesBy r G x k z) :
    ReachesBy r G (R (G z)) k (R (G x)) := by
  have hGR : ∀ y, G (R (G y)) = R y := fun y => by
    conv_rhs => rw [← hG y]
    rw [hR]
  induction k generalizing z with
  | zero =>
    obtain rfl : z = x := h
    rfl
  | succ k ih =>
    obtain ⟨y, hy, hyz⟩ := h
    refine reachesBy_succ_iff_first.2 ⟨R (G y), ?_, ih hy⟩
    rw [hGR]
    exact hr _ _ hyz

/-- **A run read backwards**: when `R` and `R ∘ G` are involutions and `R` reverses the moves, `z`
is reached from `x` in `k` steps exactly when `R (G x)` is reached from `R (G z)` in `k` steps. -/
theorem reachesBy_iff_mirror {X : Type*} {r : X → X → Prop} {G R : X → X}
    (hR : ∀ x, R (R x) = x) (hG : ∀ x, R (G (R (G x))) = x)
    (hr : ∀ x y, r x y → r (R y) (R x)) (x z : X) (k : ℕ) :
    ReachesBy r G x k z ↔ ReachesBy r G (R (G z)) k (R (G x)) := by
  refine ⟨reachesBy_mirror hR hG hr, fun h => ?_⟩
  have := reachesBy_mirror hR hG hr h
  rwa [hG, hG] at this

/-! ## The second-order rule -/

/-- Two pairs of rows differ in at most one cell. -/
def PairChange (a b : FiniteConfiguration × FiniteConfiguration) : Prop :=
  {i | a.1 i ≠ b.1 i ∨ a.2 i ≠ b.2 i}.encard ≤ 1

/-- Exchanging the rows of both pairs, and the pairs, keeps the cells that differ. -/
private theorem pairChange_swap {a b : FiniteConfiguration × FiniteConfiguration}
    (h : PairChange a b) : PairChange b.swap a.swap := by
  unfold PairChange at *
  refine le_of_eq_of_le (congrArg Set.encard ?_) h
  ext i
  simp only [Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap, ne_comm, or_comm]

/-- Blocks of the second-order rule are undone by the same blocks between two exchanges of the
rows. -/
private theorem swap_secondOrder_iterate (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ)
    (x : FiniteConfiguration × FiniteConfiguration) :
    ((f.secondOrder hq)^[g] ((f.secondOrder hq)^[g] x).swap).swap = x := by
  have h1 : ∀ p : FiniteConfiguration × FiniteConfiguration,
      (f.secondOrder hq (f.secondOrder hq p).swap).swap = p := fun p => by
    refine Prod.ext ?_ rfl
    change finRule f hq p.2 + (finRule f hq p.2 + p.1) = p.1
    ext i
    simp only [add_apply]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  induction g generalizing x with
  | zero => exact Prod.swap_swap x
  | succ g ih =>
    rw [Function.iterate_succ_apply' (f.secondOrder hq) g x,
      Function.iterate_succ_apply (f.secondOrder hq) g]
    have h2 : f.secondOrder hq (f.secondOrder hq ((f.secondOrder hq)^[g] x)).swap =
        ((f.secondOrder hq)^[g] x).swap := by
      rw [← Prod.swap_swap (f.secondOrder hq (f.secondOrder hq ((f.secondOrder hq)^[g] x)).swap),
        h1]
    rw [h2]
    exact ih x

/-- **Changes read backwards at the second-order rule**: `z` is reached from `x` with a change of
at most one cell after each `g`-th step exactly when the exchange of the rows of the block's image
of `x` is so reached from that of `z`. -/
theorem secondOrder_reachesBy_iff_mirror (f : LocalRule) (hq : f 0 0 0 = 0) (g k : ℕ)
    (x z : FiniteConfiguration × FiniteConfiguration) :
    ReachesBy PairChange (f.secondOrder hq)^[g] x k z ↔
      ReachesBy PairChange (f.secondOrder hq)^[g] ((f.secondOrder hq)^[g] z).swap k
        ((f.secondOrder hq)^[g] x).swap :=
  reachesBy_iff_mirror (r := PairChange) (R := Prod.swap) Prod.swap_swap
    (swap_secondOrder_iterate f hq g) (fun _ _ => pairChange_swap) x z k

/-- **At the second-order rule every state is made from the zero state exactly when every state is
cleared to it**, with a change of at most one cell after each `g`-th step. -/
theorem secondOrder_forall_made_iff_forall_cleared (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ) :
    (∀ z, ∃ k, ReachesBy PairChange (f.secondOrder hq)^[g] 0 k z) ↔
      ∀ x, ∃ k, ReachesBy PairChange (f.secondOrder hq)^[g] x k 0 := by
  have hfin : finRule f hq 0 = 0 := by
    ext i
    rw [finRule_apply]
    exact hq
  have h0 : (f.secondOrder hq)^[g] 0 = 0 := by
    refine Function.iterate_fixed ?_ g
    exact Prod.ext rfl ((congrArg (· + (0 : FiniteConfiguration)) hfin).trans (add_zero 0))
  have h0s : (0 : FiniteConfiguration × FiniteConfiguration).swap = 0 := rfl
  have hswap := swap_secondOrder_iterate f hq g
  constructor
  · intro h x
    obtain ⟨k, hk⟩ := h ((f.secondOrder hq)^[g] x).swap
    rw [secondOrder_reachesBy_iff_mirror, hswap, h0, h0s] at hk
    exact ⟨k, hk⟩
  · intro h z
    obtain ⟨k, hk⟩ := h ((f.secondOrder hq)^[g] z).swap
    refine ⟨k, (secondOrder_reachesBy_iff_mirror f hq g k 0 z).2 ?_⟩
    rwa [h0, h0s]

/-! ## A count that never rises -/

/-- A run with changes of `k + 1` steps from its first step. -/
private theorem reachesWithChange_of_first {α : Type*} [Zero α] {U : (ℤ →₀ α) → ℤ →₀ α}
    {x y z : ℤ →₀ α} {k : ℕ} (h1 : {i | y i ≠ U x i}.encard ≤ 1)
    (h2 : ReachesWithChange U y k z) : ReachesWithChange U x (k + 1) z := by
  induction k generalizing z with
  | zero =>
    obtain rfl : z = y := h2
    exact ⟨x, rfl, h1⟩
  | succ k ih =>
    obtain ⟨w, hw, hwz⟩ := h2
    exact ⟨w, ih hw, hwz⟩

/-- **A count that never rises and that one changed cell lowers brings every state to the zero
state**, in any number of blocks no smaller than the count of the state. -/
theorem reachesWithChange_zero_of_count {α : Type*} [Zero α] {U : (ℤ →₀ α) → ℤ →₀ α}
    (E : (ℤ →₀ α) → ℕ) (hE : ∀ x, E (U x) ≤ E x) (h0 : ∀ x, E x = 0 ↔ x = 0)
    (hlow : ∀ x, x ≠ 0 → ∃ y : ℤ →₀ α, {i | y i ≠ x i}.encard ≤ 1 ∧ E y < E x) (g : ℕ)
    (x : ℤ →₀ α) {k : ℕ} (hk : E x ≤ k) : ReachesWithChange U^[g] x k 0 := by
  have hit : ∀ n y, E (U^[n] y) ≤ E y := by
    intro n
    induction n with
    | zero => exact fun _ => le_rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply']
      exact (hE _).trans (ih y)
  induction k generalizing x with
  | zero => exact ((h0 x).1 (Nat.le_zero.1 hk)).symm
  | succ k ih =>
    have hle : E (U^[g] x) ≤ k + 1 := (hit g x).trans hk
    obtain ⟨y, hy, hyk⟩ : ∃ y : ℤ →₀ α, {i | y i ≠ (U^[g] x) i}.encard ≤ 1 ∧ E y ≤ k := by
      by_cases h : U^[g] x = 0
      · refine ⟨0, by simp [h], ?_⟩
        rw [(h0 0).2 rfl]
        exact Nat.zero_le k
      · obtain ⟨y, hy, hlt⟩ := hlow _ h
        exact ⟨y, hy, by omega⟩
    exact reachesWithChange_of_first hy (ih y hyk)

/-- One changed cell lowers the number of set cells of a nonzero finite state. -/
private theorem exists_card_support_lt {α : Type*} [Zero α] (x : ℤ →₀ α) (hx : x ≠ 0) :
    ∃ y : ℤ →₀ α, {i | y i ≠ x i}.encard ≤ 1 ∧ y.support.card < x.support.card := by
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hx
  refine ⟨x.erase p, ?_, ?_⟩
  · refine (Set.encard_le_encard (t := {p}) fun i hi => ?_).trans (Set.encard_singleton p).le
    by_contra h
    exact hi (Finsupp.erase_ne h)
  · rw [Finsupp.support_erase]
    exact Finset.card_erase_lt_of_mem hp

/-- **A quiescent rule of any radius that never raises the number of set cells is cleared** with
one change after every `g`-th step ([RuleSpace] §6 Proposition 6.6). -/
theorem RadiusRule.reachesWithChange_zero_of_card_support_le {α : Type*} [Zero α] {r : ℕ}
    (f : RadiusRule r α) (hf : f.Quiescent)
    (h : ∀ s, (f.finMap hf s).support.card ≤ s.support.card) (g : ℕ) (x : ℤ →₀ α) {k : ℕ}
    (hk : x.support.card ≤ k) : ReachesWithChange (f.finMap hf)^[g] x k 0 :=
  reachesWithChange_zero_of_count (fun s => s.support.card) h
    (fun _ => Finset.card_eq_zero.trans Finsupp.support_eq_empty) exists_card_support_lt g x hk

/-- The hypotheses of `reachesWithChange_zero_of_count` hold together at the number of set cells
and the shift, rule `170`, whose map is not the identity. -/
theorem reachesWithChange_zero_of_count_nonvacuous :
    ∃ hf : (RadiusRule.ofLocalRule f170).Quiescent,
      (∀ x : FiniteConfiguration,
        ((RadiusRule.ofLocalRule f170).finMap hf x).support.card ≤ x.support.card) ∧
      (∀ x : FiniteConfiguration, x.support.card = 0 ↔ x = 0) ∧
      (∀ x : FiniteConfiguration, x ≠ 0 →
        ∃ y : FiniteConfiguration, {i | y i ≠ x i}.encard ≤ 1 ∧
          y.support.card < x.support.card) ∧
      (RadiusRule.ofLocalRule f170).finMap hf ≠ id := by
  have hf : (RadiusRule.ofLocalRule f170).Quiescent := hq170
  have app : ∀ (s : FiniteConfiguration) (i : ℤ),
      (RadiusRule.ofLocalRule f170).finMap hf s i = s (i + 1) := fun s i => by
    rw [RadiusRule.finMap_ofLocalRule f170 hq170, finRule_apply]
    rfl
  refine ⟨hf, fun x => ?_, fun x => Finset.card_eq_zero.trans Finsupp.support_eq_empty,
    exists_card_support_lt, fun h => ?_⟩
  · refine Finset.card_le_card_of_injOn (fun i => i + 1) (fun i hi => ?_)
      (add_left_injective (1 : ℤ)).injOn
    rw [Finset.mem_coe, Finsupp.mem_support_iff, app] at hi
    exact Finsupp.mem_support_iff.2 hi
  · have h' := congrArg
      (fun m : FiniteConfiguration → FiniteConfiguration => m (Finsupp.single 0 1) (-1)) h
    simp only [app, id_eq] at h'
    norm_num [Finsupp.single_apply] at h'

end ECA

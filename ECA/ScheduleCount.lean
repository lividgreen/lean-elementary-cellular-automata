module

public import ECA.EndpointClasses
public import ECA.HitErasure
public import ECA.PermutiveWidth
public import ECA.RadiusRule
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Changes rarer than one a step bring some two states to one: schedules against states
([RuleSpace] §6)

A local rule of radius `r` over `q` states is run in blocks of `g` steps, each followed by one
change at one cell of a finite set `P`. After `K` blocks there are `|P| ^ K` schedules, and the
states they end in are supported on an interval that widens by `r g` on each side a block, so
when the set of cells is larger than `q ^ (2 r g)` two different schedules end in one state.

## Main results

* `changedRun`: the run under a schedule of cells.
* `RadiusRule.exists_changedRun_eq_of_lt`: the count, with its number of blocks.
* `RadiusRule.exists_changedRun_eq`: two schedules meet at every `g`.
* `RadiusRule.exists_ne_reachesWithChange`: at a rule one-to-one on the finite states, two states
  reached by changing at most one cell after each step stay apart with no further change and yet
  are brought to one state by further changes. Some two starts are brought to one state; whether
  some pair is kept apart is not decided by it.
* `exists_apart_iff_exists_apart_runs`: at a map onto the finite states, some two starts are kept
  apart if and only if one start has two runs whose ends are kept apart.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

variable {α : Type*} {r : ℕ}

/-! ## Runs under a schedule -/

/-- The run of `U` from `x` under the schedule `σ`: after each step the cell the schedule names has
its state changed by `c`. -/
noncomputable def changedRun [Zero α] (U : (ℤ →₀ α) → ℤ →₀ α) (c : α → α) (x : ℤ →₀ α)
    (σ : List ℤ) : ℤ →₀ α :=
  σ.foldl (fun s e => (U s).update e (c (U s e))) x

/-- The run under `σ ++ τ` is the run under `τ` from the run under `σ`. -/
theorem changedRun_append [Zero α] (U : (ℤ →₀ α) → ℤ →₀ α) (c : α → α) (x : ℤ →₀ α)
    (σ τ : List ℤ) : changedRun U c x (σ ++ τ) = changedRun U c (changedRun U c x σ) τ :=
  List.foldl_append

/-- The first block of a run: one step, one change, and the rest of the schedule. -/
theorem changedRun_cons [Zero α] (U : (ℤ →₀ α) → ℤ →₀ α) (c : α → α) (x : ℤ →₀ α) (e : ℤ)
    (σ : List ℤ) :
    changedRun U c x (e :: σ) = changedRun U c ((U x).update e (c (U x e))) σ :=
  rfl

/-! ## The count -/

private theorem sc_support_finMap [Zero α] (f : RadiusRule r α) (hf : f.Quiescent)
    {s : ℤ →₀ α} {a b : ℤ} (hs : s.support ⊆ Finset.Ico a b) :
    (f.finMap hf s).support ⊆ Finset.Ico (a - r) (b + r) := by
  intro i hi
  rw [Finsupp.mem_support_iff, RadiusRule.finMap_apply] at hi
  rw [Finset.mem_Ico]
  by_contra hcon
  apply hi
  have h0 : (fun j : Fin (2 * r + 1) => s (i - r + j)) = fun _ => 0 := by
    funext j
    by_contra hj
    have := Finset.mem_Ico.1 (hs (Finsupp.mem_support_iff.2 hj))
    have := j.isLt
    omega
  rw [h0]
  exact hf

private theorem sc_support_iterate [Zero α] (f : RadiusRule r α) (hf : f.Quiescent)
    {s : ℤ →₀ α} {a b : ℤ} (hs : s.support ⊆ Finset.Ico a b) (g : ℕ) :
    ((f.finMap hf)^[g] s).support ⊆ Finset.Ico (a - r * g) (b + r * g) := by
  induction g with
  | zero => simpa using hs
  | succ g ih =>
    rw [Function.iterate_succ_apply']
    refine (sc_support_finMap f hf ih).trans (Finset.Ico_subset_Ico ?_ ?_)
    · push_cast
      rw [mul_add]
      omega
    · push_cast
      rw [mul_add]
      omega

private theorem sc_support_changedRun [Zero α] (f : RadiusRule r α) (hf : f.Quiescent) (g : ℕ)
    (c : α → α) (a : ℤ) (w : ℕ) (σ : List ℤ) (x : ℤ →₀ α) (n : ℕ)
    (hx : x.support ⊆ Finset.Ico (a - r * g * n) (a + w + r * g * n))
    (hσ : ∀ e ∈ σ, e ∈ Finset.Ico a (a + w)) :
    (changedRun (f.finMap hf)^[g] c x σ).support ⊆
      Finset.Ico (a - r * g * (n + σ.length : ℕ)) (a + w + r * g * (n + σ.length : ℕ)) := by
  induction σ generalizing x n with
  | nil => simpa [changedRun] using hx
  | cons e σ ih =>
    rw [changedRun_cons]
    have hstep : ((f.finMap hf)^[g] x).support ⊆
        Finset.Ico (a - r * g * (n + 1 : ℕ)) (a + w + r * g * (n + 1 : ℕ)) := by
      refine (sc_support_iterate f hf hx g).trans (Finset.Ico_subset_Ico ?_ ?_)
      · push_cast
        rw [mul_add, mul_one]
        omega
      · push_cast
        rw [mul_add, mul_one]
        omega
    have he : e ∈ Finset.Ico (a - r * g * (n + 1 : ℕ)) (a + w + r * g * (n + 1 : ℕ)) := by
      have h := Finset.mem_Ico.1 (hσ e List.mem_cons_self)
      have h0 : (0 : ℤ) ≤ r * g * (n + 1 : ℕ) := by positivity
      rw [Finset.mem_Ico]
      omega
    have hup : (((f.finMap hf)^[g] x).update e (c ((f.finMap hf)^[g] x e))).support ⊆
        Finset.Ico (a - r * g * (n + 1 : ℕ)) (a + w + r * g * (n + 1 : ℕ)) := by
      intro i hi
      rcases eq_or_ne i e with rfl | hie
      · exact he
      · refine hstep ?_
        rw [Finsupp.mem_support_iff] at hi ⊢
        rwa [Finsupp.coe_update, Function.update_of_ne hie] at hi
    have := ih _ (n + 1) hup (fun e' he' => hσ e' (List.mem_cons_of_mem _ he'))
    rwa [show n + (e :: σ).length = n + 1 + σ.length by simp [List.length_cons]; omega]

private theorem sc_first_difference {β : Type*} {l₁ l₂ : List β} (hlen : l₁.length = l₂.length)
    (hne : l₁ ≠ l₂) : ∃ σ τ τ' : List β, ∃ e e' : β, e ≠ e' ∧ l₁ = σ ++ e :: τ ∧
      l₂ = σ ++ e' :: τ' ∧ τ'.length = τ.length := by
  induction l₁ generalizing l₂ with
  | nil => exact absurd (List.length_eq_zero_iff.1 hlen.symm).symm hne
  | cons x l ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons y m =>
      have hlen' : l.length = m.length := by simpa using hlen
      by_cases h : x = y
      · subst h
        obtain ⟨σ, τ, τ', e, e', hee, h1, h2, h3⟩ := ih hlen' (fun hc => hne (by rw [hc]))
        exact ⟨x :: σ, τ, τ', e, e', hee, by rw [h1, List.cons_append],
          by rw [h2, List.cons_append], h3⟩
      · exact ⟨[], l, m, x, y, h, rfl, rfl, hlen'.symm⟩

/-- **The count of schedules against states.** When the start and the cells `P` lie in `w`
consecutive cells and `q ^ (w + 2 r g K) < |P| ^ K`, two schedules of `K` blocks that first differ
at one block end in one state. -/
theorem RadiusRule.exists_changedRun_eq_of_lt [Fintype α] [Zero α] (f : RadiusRule r α)
    (hf : f.Quiescent) (g : ℕ) (c : α → α) (P : Finset ℤ) (x : ℤ →₀ α) (a : ℤ) (w K : ℕ)
    (hx : x.support ⊆ Finset.Ico a (a + w)) (hP : P ⊆ Finset.Ico a (a + w))
    (hK : Fintype.card α ^ (w + 2 * r * g * K) < P.card ^ K) :
    ∃ σ τ τ' : List ℤ, ∃ e ∈ P, ∃ e' ∈ P, e ≠ e' ∧ (∀ i ∈ σ ++ τ ++ τ', i ∈ P) ∧
      σ.length + 1 + τ.length = K ∧ τ'.length = τ.length ∧
      changedRun (f.finMap hf)^[g] c x (σ ++ e :: τ) =
        changedRun (f.finMap hf)^[g] c x (σ ++ e' :: τ') := by
  classical
  set I : Finset ℤ := Finset.Ico (a - r * g * K) (a + w + r * g * K) with hI
  set run : (Fin K → P) → (ℤ →₀ α) := fun s =>
    changedRun (f.finMap hf)^[g] c x (List.ofFn fun i => (s i : ℤ)) with hrun
  have hmem : ∀ s : Fin K → P, ∀ e ∈ List.ofFn (fun i => (s i : ℤ)), e ∈ P := by
    intro s e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    exact (s i).property
  have hsupp : ∀ s, (run s).support ⊆ I := by
    intro s
    have h := sc_support_changedRun f hf g c a w (List.ofFn fun i => (s i : ℤ)) x 0
      (by simpa using hx) (fun e he => hP (hmem s e he))
    simpa only [Nat.zero_add, List.length_ofFn] using h
  have hcard : I.card = w + 2 * r * g * K := by
    rw [hI, Int.card_Ico]
    have : a + w + r * g * K - (a - r * g * K) = ((w + 2 * r * g * K : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  have hlt : Fintype.card (I → α) < Fintype.card (Fin K → P) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin,
      hcard]
    exact hK
  obtain ⟨s, t, hst, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin K → P => fun i : I => run s i) hlt
  have hrunEq : run s = run t := by
    ext i
    by_cases hi : i ∈ I
    · exact congrFun heq ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 (fun h => hi (hsupp s h)),
        Finsupp.notMem_support_iff.1 (fun h => hi (hsupp t h))]
  have hne : List.ofFn (fun i => (s i : ℤ)) ≠ List.ofFn (fun i => (t i : ℤ)) := by
    intro h
    apply hst
    funext i
    exact Subtype.ext (congrFun (List.ofFn_injective h) i)
  obtain ⟨σ, τ, τ', e, e', hee, h1, h2, h3⟩ := sc_first_difference (by simp) hne
  have m1 : ∀ i ∈ σ ++ e :: τ, i ∈ P := h1 ▸ hmem s
  have m2 : ∀ i ∈ σ ++ e' :: τ', i ∈ P := h2 ▸ hmem t
  refine ⟨σ, τ, τ', e, m1 e (by simp), e', m2 e' (by simp), hee, ?_, ?_, h3, ?_⟩
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact m1 i (List.mem_append_left _ hi)
      · exact m1 i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    · exact m2 i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  · have := congrArg List.length h1
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this
    omega
  · rw [← h1, ← h2]
    exact hrunEq

/-- The hypotheses of `RadiusRule.exists_changedRun_eq_of_lt` hold together: rule `150`, `g = 1`,
the zero start, five cells and `K = 16`. -/
theorem RadiusRule.exists_changedRun_eq_of_lt_nonvacuous :
    (RadiusRule.ofLocalRule f150).Quiescent ∧
      (0 : FiniteConfiguration).support ⊆ Finset.Ico (0 : ℤ) (0 + (5 : ℕ)) ∧
      Finset.Ico (0 : ℤ) 5 ⊆ Finset.Ico (0 : ℤ) (0 + (5 : ℕ)) ∧
      Fintype.card (ZMod 2) ^ (5 + 2 * 1 * 1 * 16) < (Finset.Ico (0 : ℤ) 5).card ^ 16 := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · simp [RadiusRule.Quiescent, RadiusRule.ofLocalRule, f150]
  · rw [ZMod.card, Int.card_Ico]
    norm_num

/-! ## At every rate -/

private theorem sc_exists_pow_lt (q B n w : ℕ) (hB : 0 < B) (h : B < n) :
    ∃ K : ℕ, q ^ w * B ^ K < n ^ K := by
  have hBr : (0 : ℚ) < B := by exact_mod_cast hB
  have h1 : (1 : ℚ) < n / B := by
    rw [one_lt_div hBr]
    exact_mod_cast h
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((q : ℚ) ^ w) h1
  refine ⟨K, ?_⟩
  rw [div_pow, lt_div_iff₀ (pow_pos hBr K)] at hK
  exact_mod_cast hK

/-- **At every rate**, when `P` has more than `q ^ (2 r g)` cells: two different schedules over
`P` end in one state. -/
theorem RadiusRule.exists_changedRun_eq [Fintype α] [Zero α] (f : RadiusRule r α)
    (hf : f.Quiescent) (g : ℕ) (c : α → α) (P : Finset ℤ)
    (hP : Fintype.card α ^ (2 * r * g) < P.card) (x : ℤ →₀ α) :
    ∃ σ τ τ' : List ℤ, ∃ e ∈ P, ∃ e' ∈ P, e ≠ e' ∧ (∀ i ∈ σ ++ τ ++ τ', i ∈ P) ∧
      τ'.length = τ.length ∧
      changedRun (f.finMap hf)^[g] c x (σ ++ e :: τ) =
        changedRun (f.finMap hf)^[g] c x (σ ++ e' :: τ') := by
  set N : ℕ := (x.support ∪ P).sup Int.natAbs with hN
  have hbound : x.support ∪ P ⊆ Finset.Ico (-(N : ℤ)) (-(N : ℤ) + (2 * N + 1 : ℕ)) := by
    intro i hi
    have : i.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hi
    rw [Finset.mem_Ico]
    omega
  have hq : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨0⟩
  obtain ⟨K, hK⟩ := sc_exists_pow_lt (Fintype.card α) (Fintype.card α ^ (2 * r * g)) P.card
    (2 * N + 1) (pow_pos hq _) hP
  obtain ⟨σ, τ, τ', e, he, e', he', hee, hall, -, hlen, heq⟩ :=
    f.exists_changedRun_eq_of_lt hf g c P x (-(N : ℤ)) (2 * N + 1) K
      (Finset.subset_union_left.trans hbound) (Finset.subset_union_right.trans hbound)
      (by rwa [pow_add, pow_mul _ (2 * r * g)])
  exact ⟨σ, τ, τ', e, he, e', he', hee, hall, hlen, heq⟩

/-- The hypotheses of `RadiusRule.exists_changedRun_eq` hold together: rule `150`, `g = 1` and
five cells. -/
theorem RadiusRule.exists_changedRun_eq_nonvacuous :
    (RadiusRule.ofLocalRule f150).Quiescent ∧
      Fintype.card (ZMod 2) ^ (2 * 1 * 1) < (Finset.Ico (0 : ℤ) 5).card := by
  refine ⟨exists_changedRun_eq_of_lt_nonvacuous.1, ?_⟩
  rw [ZMod.card, Int.card_Ico]
  norm_num

/-! ## At a rule one-to-one on the finite states -/

/-- `z` is reached from `x` in `k` steps of `U` with at most one cell changed after each step. -/
def ReachesWithChange [Zero α] (U : (ℤ →₀ α) → ℤ →₀ α) (x : ℤ →₀ α) : ℕ → (ℤ →₀ α) → Prop
  | 0, z => z = x
  | k + 1, z => ∃ y, ReachesWithChange U x k y ∧ {i | z i ≠ U y i}.encard ≤ 1

/-- Over two states, a run with at most one cell changed a step is a run with at most one cell
flipped a step. -/
theorem reachesWithChange_iff_reachesWithHits
    {U : FiniteConfiguration → FiniteConfiguration} {x z : FiniteConfiguration} {k : ℕ} :
    ReachesWithChange U x k z ↔ ReachesWithHits U x k z := by
  have key : ∀ a b : FiniteConfiguration,
      {i | a i ≠ b i}.encard ≤ 1 ↔ (a - b).support.card ≤ 1 := by
    intro a b
    have : {i | a i ≠ b i} = ((a - b).support : Set ℤ) := by
      ext i
      simp [sub_eq_zero]
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le_one]
  induction k generalizing z with
  | zero => exact Iff.rfl
  | succ k ih =>
    exact exists_congr fun y => and_congr ih (key z (U y))

/-- The run under a schedule `σ` is reached in `σ.length` steps. -/
theorem reachesWithChange_changedRun [Zero α] (U : (ℤ →₀ α) → ℤ →₀ α) (c : α → α)
    (x : ℤ →₀ α) (σ : List ℤ) : ReachesWithChange U x σ.length (changedRun U c x σ) := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ e ih =>
    rw [List.length_append, List.length_singleton, changedRun_append]
    refine ⟨_, ih, ?_⟩
    refine (Set.encard_le_encard (t := {e}) fun i hi => ?_).trans (Set.encard_singleton e).le
    by_contra hie
    apply hi
    rw [changedRun_cons]
    change (Finsupp.update _ e _) i = _
    rw [Finsupp.coe_update, Function.update_of_ne hie]

/-- **At a rule one-to-one on the finite states**, two states reached from `x` with at most one
cell changed after each `g`-th step stay apart with no further change, and further changes bring
them to one state. Some two starts are brought to one state; whether some pair is kept apart is
not decided by it. -/
theorem RadiusRule.exists_ne_reachesWithChange [Finite α] [Zero α] [Nontrivial α]
    (f : RadiusRule r α) (hf : f.Quiescent) (hinj : Function.Injective (f.finMap hf)) (g : ℕ)
    (x : ℤ →₀ α) :
    ∃ j u v, ReachesWithChange (f.finMap hf)^[g] x j u ∧ ReachesWithChange (f.finMap hf)^[g] x j v ∧
      (∀ n, (f.finMap hf)^[n] u ≠ (f.finMap hf)^[n] v) ∧
      ∃ k z, ReachesWithChange (f.finMap hf)^[g] u k z ∧
        ReachesWithChange (f.finMap hf)^[g] v k z := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  set c : α → α := fun y => if y = a then b else a with hc
  have hcne : ∀ y, c y ≠ y := by
    intro y
    simp only [hc]
    split_ifs with h
    · rw [h]
      exact hab.symm
    · exact Ne.symm h
  set P : Finset ℤ :=
    (Finset.range (Fintype.card α ^ (2 * r * g) + 1)).map Nat.castEmbedding with hPdef
  have hP : Fintype.card α ^ (2 * r * g) < P.card := by
    rw [hPdef, Finset.card_map, Finset.card_range]
    omega
  obtain ⟨σ, τ, τ', e, -, e', -, hee, -, hlen, heq⟩ := f.exists_changedRun_eq hf g c P hP x
  set U := (f.finMap hf)^[g] with hU
  set y := U (changedRun U c x σ) with hy
  have hsplit : ∀ (d : ℤ) (ρ : List ℤ),
      changedRun U c x (σ ++ d :: ρ) = changedRun U c (y.update d (c (y d))) ρ := by
    intro d ρ
    rw [changedRun_append, changedRun_cons]
  have hreach : ∀ d : ℤ,
      ReachesWithChange U x (σ.length + 1) (y.update d (c (y d))) := by
    intro d
    have h := reachesWithChange_changedRun U c x (σ ++ [d])
    rwa [List.length_append, List.length_singleton, hsplit d []] at h
  refine ⟨σ.length + 1, y.update e (c (y e)), y.update e' (c (y e')), hreach e, hreach e', ?_,
    τ.length, changedRun U c (y.update e (c (y e))) τ,
    reachesWithChange_changedRun U c _ τ, ?_⟩
  · intro n h
    have h' := congrArg (fun s : ℤ →₀ α => s e) (hinj.iterate n h)
    simp only [Finsupp.coe_update, Function.update_self, Function.update_of_ne hee] at h'
    exact hcne _ h'
  · rw [← hsplit e τ, heq, hsplit e' τ', ← hlen]
    exact reachesWithChange_changedRun U c _ τ'

/-- The hypotheses of `RadiusRule.exists_ne_reachesWithChange` hold together at rule `150`: it is
quiescent and one-to-one on the finite states. -/
theorem RadiusRule.exists_ne_reachesWithChange_nonvacuous :
    ∃ hf : (RadiusRule.ofLocalRule f150).Quiescent,
      Function.Injective ((RadiusRule.ofLocalRule f150).finMap hf) := by
  have hf := exists_changedRun_eq_of_lt_nonvacuous.1
  have hq : f150 0 0 0 = 0 := by decide
  refine ⟨hf, ?_⟩
  rw [show (RadiusRule.ofLocalRule f150).finMap hf = LocalRule.finRule f150 hq from
    funext (RadiusRule.finMap_ofLocalRule f150 hq hf)]
  exact LocalRule.finRule_injective_of_leftPermutive hq (g := fun b c => b + c)
    (fun a b c => by simp [f150, add_assoc])

/-! ## One start with two runs kept apart -/

private theorem reachesWithChange_add [Zero α] {U : (ℤ →₀ α) → ℤ →₀ α} {x y z : ℤ →₀ α}
    {j k : ℕ} (h1 : ReachesWithChange U x j y) (h2 : ReachesWithChange U y k z) :
    ReachesWithChange U x (j + k) z := by
  induction k generalizing z with
  | zero =>
    change z = y at h2
    subst h2
    exact h1
  | succ k ih =>
    obtain ⟨w, hw, hc⟩ := h2
    exact ⟨w, ih hw, hc⟩

private theorem reachesWithChange_iterate [Zero α] (U : (ℤ →₀ α) → ℤ →₀ α) (x : ℤ →₀ α)
    (k : ℕ) : ReachesWithChange U x k (U^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ⟨U^[k] x, ih, ?_⟩
    rw [Function.iterate_succ_apply']
    simp

/-- One block reaches any state that differs from the image in at most one cell. -/
private theorem reachesWithChange_one [Zero α] {U : (ℤ →₀ α) → ℤ →₀ α} (u : ℤ →₀ α)
    {z : ℤ →₀ α} (h : {i | z i ≠ U u i}.encard ≤ 1) : ReachesWithChange U u 1 z :=
  ⟨u, rfl, h⟩

/-- Along a chain of states that change one cell at a time, from `x` to a state outside `P`, two
consecutive states differ in at most one cell, the first in `P` and the second not. -/
private theorem exists_step_out_of [Zero α] {x : ℤ →₀ α} {P : (ℤ →₀ α) → Prop} (hx : P x)
    (s : Finset ℤ) : ∀ y : ℤ →₀ α, (∀ i ∉ s, y i = x i) → ¬ P y →
      ∃ z' z : ℤ →₀ α, {i | z i ≠ z' i}.encard ≤ 1 ∧ P z' ∧ ¬ P z := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro y h hy
    have e : y = x := Finsupp.ext fun i => h i (Finset.notMem_empty i)
    exact absurd (e ▸ hx) hy
  | insert a s _ ih =>
    intro y h hy
    by_cases c : P (y.update a (x a))
    · refine ⟨_, y, ?_, c, hy⟩
      refine (Set.encard_le_encard (t := {a}) fun i hi => ?_).trans (by simp)
      by_contra ne
      apply hi
      rw [Finsupp.coe_update, Function.update_of_ne (by simpa using ne)]
    · refine ih _ (fun i hi => ?_) c
      rw [Finsupp.coe_update]
      by_cases e : i = a
      · rw [e, Function.update_self]
      · rw [Function.update_of_ne e]
        exact h i (by simp [e, hi])

/-- At a map `U` of the finite states onto themselves and at every `g`, some two starts are kept
apart under at most one change after each block of `g` steps if and only if one start has two
runs, of equal length, whose ends are kept apart. It decides at no rule whether a pair is kept
apart ([RuleSpace] §6). -/
theorem exists_apart_iff_exists_apart_runs [Zero α] {U : (ℤ →₀ α) → ℤ →₀ α}
    (hU : Function.Surjective U) (g : ℕ) :
    (∃ x y, ∀ k z, ReachesWithChange U^[g] x k z → ¬ ReachesWithChange U^[g] y k z) ↔
      ∃ u n v w, ReachesWithChange U^[g] u n v ∧ ReachesWithChange U^[g] u n w ∧
        ∀ k z, ReachesWithChange U^[g] v k z → ¬ ReachesWithChange U^[g] w k z := by
  constructor
  swap
  · rintro ⟨_, _, v, w, _, _, h⟩
    exact ⟨v, w, h⟩
  rintro ⟨x, y, hxy⟩
  classical
  set V := U^[g] with hV
  have hVs : Function.Surjective V := hU.iterate g
  -- `P z`: `z` is brought to one state with `x`
  set P : (ℤ →₀ α) → Prop := fun z => ∃ k w, ReachesWithChange V x k w ∧ ReachesWithChange V z k w
    with hP
  have hx : P x := ⟨0, x, rfl, rfl⟩
  have hy : ¬ P y := fun ⟨k, w, h1, h2⟩ => hxy k w h1 h2
  have hs : ∀ i ∉ x.support ∪ y.support, y i = x i := fun i hi => by
    rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hi
    rw [hi.1, hi.2]
  obtain ⟨z', z, hd, ⟨n, w, hxw, hz'w⟩, hz⟩ := exists_step_out_of hx _ y hs hy
  obtain ⟨u, hu⟩ := hVs z'
  have h1 : ReachesWithChange V u 1 z' := reachesWithChange_one u (by simp [hu])
  have h2 : ReachesWithChange V u 1 z := reachesWithChange_one u (by rwa [hu])
  refine ⟨u, 1 + n, w, V^[n] z, reachesWithChange_add h1 hz'w,
    reachesWithChange_add h2 (reachesWithChange_iterate V z n), fun k z0 a b => hz ?_⟩
  exact ⟨n + k, z0, reachesWithChange_add hxw a,
    reachesWithChange_add (reachesWithChange_iterate V z n) b⟩

/-- The hypothesis of `exists_apart_iff_exists_apart_runs` is met by a local rule other than the
identity: the shift that reads the right neighbour. -/
theorem exists_apart_iff_exists_apart_runs_nonvacuous :
    ∃ (f : RadiusRule 1 (ZMod 2)) (hf : f.Quiescent),
      Function.Surjective (f.finMap hf) ∧ f.finMap hf ≠ id := by
  let f : RadiusRule 1 (ZMod 2) := fun w => w 2
  have hf : f.Quiescent := rfl
  have app : ∀ (s : ℤ →₀ ZMod 2) (i : ℤ), f.finMap hf s i = s (i + 1) := fun s i => by
    rw [RadiusRule.finMap_apply]
    change s (i - (1 : ℕ) + ((2 : Fin 3) : ℕ)) = s (i + 1)
    congr 1
    norm_num
    ring
  refine ⟨f, hf, fun t => ?_, fun h => ?_⟩
  · refine ⟨t.comapDomain (fun i => i - 1) (sub_left_injective.injOn), ?_⟩
    ext i
    rw [app, Finsupp.comapDomain_apply, add_sub_cancel_right]
  · have h' := congrArg (fun m : (ℤ →₀ ZMod 2) → ℤ →₀ ZMod 2 => m (Finsupp.single 0 1) (-1)) h
    simp only [app, id_eq] at h'
    norm_num [Finsupp.single_apply] at h'

end ECA

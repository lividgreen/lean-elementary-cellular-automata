module

public import ECA.MirrorHits
public import ECA.ScheduleCount
public import Mathlib.Data.Set.Card

/-!
# Rare changes that make a blocking word ([RuleSpace] §6)

A local rule of any radius is run in blocks of `g` steps, each followed by a change at one cell.
A word on at least `r` consecutive cells is **blocking** here when its cells at all times are fixed
by the word, whatever stands beside it. This is a blocking word in the literature's sense (J. Kari,
*Cellular automata*, lecture notes, University of Turku, the definition before Lemma 87), with the
whole word as the blocked segment. At a rule whose global map is one-to-one on the finite states,
when a run from the clear state can write such a word, any two finite states are brought to one
state: the word is written on each side of both, what lies between is a finite set of cells, and
on it the states that the changes reach can only grow in number until they are all of them.

The second-order rules of `46` elementary rules have such a word, written by at most one change:
the clear word, or a word around one cell in state `(1, 1)`.

## Main results

* `RadiusRule.IsBlocking` — the definition; `RadiusRule.IsBlocking.translate` and
  `RadiusRule.isBlocking_zero` are its two basic properties.
* `exists_reachesWithChange_common_of_isBlocking` — any two finite states are brought to one state.
* `exists_reachesWithChange_common_of_isBlocking_nonvacuous` — the hypotheses hold together at the
  second-order rule of `18`, by a blocking word that is not the clear word.
* `exists_reachesBy_common_secondOrder` — the second-order rules of `46` elementary rules.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

variable {α : Type*} {r : ℕ}

/-! ## Blocking words -/

/-- A **blocking word** from cell `a` on, at least `r` cells wide, given with its word at each step:
a state holding the word of step `t` there holds the word of step `t + 1` there after a step,
whatever stands beside it ([RuleSpace] §6). -/
def RadiusRule.IsBlocking [Zero α] (f : RadiusRule r α) (hf : f.Quiescent) (a : ℤ) (w : ℕ)
    (u : ℕ → ℤ → α) : Prop :=
  r ≤ w ∧ ∀ (t : ℕ) (s : ℤ →₀ α), (∀ i, a ≤ i → i < a + w → s i = u t i) →
    ∀ i, a ≤ i → i < a + w → f.finMap hf s i = u (t + 1) i

/-- The finite state `s` moved `d` cells to the right. -/
private noncomputable def bh_shift [Zero α] (d : ℤ) (s : ℤ →₀ α) : ℤ →₀ α :=
  Finsupp.equivMapDomain (Equiv.addRight d) s

private theorem bh_shift_apply [Zero α] (d : ℤ) (s : ℤ →₀ α) (i : ℤ) :
    bh_shift d s i = s (i - d) := by
  simp [bh_shift, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

private theorem bh_shift_zero [Zero α] (d : ℤ) : bh_shift d (0 : ℤ →₀ α) = 0 := by
  ext i
  simp [bh_shift_apply]

private theorem bh_finMap_shift [Zero α] (f : RadiusRule r α) (hf : f.Quiescent) (d : ℤ)
    (s : ℤ →₀ α) : f.finMap hf (bh_shift d s) = bh_shift d (f.finMap hf s) := by
  ext i
  rw [bh_shift_apply, RadiusRule.finMap_apply, RadiusRule.finMap_apply]
  congr 1
  funext j
  rw [bh_shift_apply]
  congr 1
  omega

private theorem bh_finMap_zero [Zero α] (f : RadiusRule r α) (hf : f.Quiescent) :
    f.finMap hf 0 = 0 := by
  ext i
  rw [RadiusRule.finMap_apply]
  exact hf

/-- A translate of a blocking word is blocking. -/
theorem RadiusRule.IsBlocking.translate [Zero α] {f : RadiusRule r α} {hf : f.Quiescent} {a : ℤ}
    {w : ℕ} {u : ℕ → ℤ → α} (h : f.IsBlocking hf a w u) (d : ℤ) :
    f.IsBlocking hf (a + d) w (fun t i => u t (i - d)) := by
  refine ⟨h.1, fun t s hs i hi hi' => ?_⟩
  have key := h.2 t (bh_shift (-d) s) (fun j hj hj' => by
    rw [bh_shift_apply, sub_neg_eq_add, hs (j + d) (by omega) (by omega)]
    exact congrArg (u t) (add_sub_cancel_right j d))
    (i - d) (by omega) (by omega)
  rwa [bh_finMap_shift, bh_shift_apply, sub_neg_eq_add, sub_add_cancel] at key

/-- The clear word on at least `r` cells is blocking when a state that is clear there is clear there
after a step. -/
theorem RadiusRule.isBlocking_zero [Zero α] {f : RadiusRule r α} {hf : f.Quiescent} {a : ℤ} {w : ℕ}
    (hw : r ≤ w) (h : ∀ s : ℤ →₀ α, (∀ i, a ≤ i → i < a + w → s i = 0) →
      ∀ i, a ≤ i → i < a + w → f.finMap hf s i = 0) :
    f.IsBlocking hf a w 0 :=
  ⟨hw, fun _ s hs => h s hs⟩

private theorem bh_word_iterate [Zero α] {f : RadiusRule r α} {hf : f.Quiescent} {a : ℤ} {w : ℕ}
    {u : ℕ → ℤ → α} (h : f.IsBlocking hf a w u) (t m : ℕ) (s : ℤ →₀ α)
    (hs : ∀ i, a ≤ i → i < a + w → s i = u t i) :
    ∀ i, a ≤ i → i < a + w → (f.finMap hf)^[m] s i = u (t + m) i := by
  induction m with
  | zero => simpa using hs
  | succ m ih =>
    intro i hi hi'
    rw [Function.iterate_succ_apply']
    exact h.2 (t + m) _ ih i hi hi'

/-! ## The light cone -/

private theorem bh_cone [Zero α] (f : RadiusRule r α) (hf : f.Quiescent) (n : ℕ)
    (s t : ℤ →₀ α) (i : ℤ)
    (h : ∀ i', i - ((r * n : ℕ) : ℤ) ≤ i' → i' ≤ i + ((r * n : ℕ) : ℤ) → s i' = t i') :
    (f.finMap hf)^[n] s i = (f.finMap hf)^[n] t i := by
  induction n generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', RadiusRule.finMap_apply,
      RadiusRule.finMap_apply]
    congr 1
    funext j
    have := j.isLt
    refine ih _ fun i' h1 h2 => h i' ?_ ?_
    · rw [Nat.mul_succ]
      push_cast at h1 ⊢
      omega
    · rw [Nat.mul_succ]
      push_cast at h2 ⊢
      omega

/-! ## Runs -/

private theorem bh_run_add [Zero α] {U : (ℤ →₀ α) → ℤ →₀ α} {x y z : ℤ →₀ α} {k m : ℕ}
    (h : ReachesWithChange U x k y) (h' : ReachesWithChange U y m z) :
    ReachesWithChange U x (k + m) z := by
  induction m generalizing z with
  | zero =>
    change z = y at h'
    exact h' ▸ h
  | succ m ih =>
    obtain ⟨v, hv, hc⟩ := h'
    exact ⟨v, ih hv, hc⟩

private theorem bh_run_shift [Zero α] {U : (ℤ →₀ α) → ℤ →₀ α} {d : ℤ}
    (hU : ∀ s, U (bh_shift d s) = bh_shift d (U s)) {y z : ℤ →₀ α} {k : ℕ}
    (h : ReachesWithChange U y k z) :
    ReachesWithChange U (bh_shift d y) k (bh_shift d z) := by
  induction k generalizing z with
  | zero => exact congrArg (bh_shift d) h
  | succ k ih =>
    obtain ⟨v, hv, hc⟩ := h
    refine ⟨bh_shift d v, ih hv, ?_⟩
    rw [hU]
    have : {i | bh_shift d z i ≠ bh_shift d (U v) i}
        = (Equiv.addRight d) '' {i | z i ≠ U v i} := by
      ext i
      rw [Equiv.image_eq_preimage_symm]
      simp [bh_shift_apply, sub_eq_add_neg]
    rw [this, (Equiv.addRight d).injective.encard_image]
    exact hc

/-- A run from `y` to `z` is replayed from a state `s` that agrees with `y` on a region `A 0`: the
result agrees with `z` on the region `A k`, and on a region `B k` away from the changes it is the
state `s` left alone. -/
private theorem bh_splice [Zero α] (f : RadiusRule r α) (hf : f.Quiescent) (g k : ℕ)
    (A B : ℕ → Set ℤ)
    (hA : ∀ j < k, ∀ i ∈ A (j + 1), ∀ i', i - ((r * g : ℕ) : ℤ) ≤ i' →
      i' ≤ i + ((r * g : ℕ) : ℤ) → i' ∈ A j)
    (hB : ∀ j < k, ∀ i ∈ B (j + 1), ∀ i', i - ((r * g : ℕ) : ℤ) ≤ i' →
      i' ≤ i + ((r * g : ℕ) : ℤ) → i' ∈ B j)
    (hd : ∀ j < k, ∀ i ∈ A (j + 1), i ∉ B (j + 1))
    (y z s : ℤ →₀ α) (h : ReachesWithChange (f.finMap hf)^[g] y k z)
    (h0 : ∀ i ∈ A 0, s i = y i) :
    ∃ s', ReachesWithChange (f.finMap hf)^[g] s k s' ∧ (∀ i ∈ A k, s' i = z i) ∧
      ∀ i ∈ B k, s' i = ((f.finMap hf)^[g])^[k] s i := by
  classical
  induction k generalizing z with
  | zero =>
    change z = y at h
    subst h
    exact ⟨s, rfl, h0, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨v, hv, hc⟩ := h
    obtain ⟨s1, h1, h2, h3⟩ := ih (fun j hj => hA j (by omega)) (fun j hj => hB j (by omega))
      (fun j hj => hd j (by omega)) v hv
    have hcA : ∀ i ∈ A (k + 1), (f.finMap hf)^[g] s1 i = (f.finMap hf)^[g] v i := fun i hi =>
      bh_cone f hf g _ _ i fun i' a b => h2 i' (hA k (by omega) i hi i' a b)
    have hcB : ∀ i ∈ B (k + 1),
        (f.finMap hf)^[g] s1 i = ((f.finMap hf)^[g])^[k + 1] s i := fun i hi => by
      rw [Function.iterate_succ_apply']
      exact bh_cone f hf g _ _ i fun i' a b => h3 i' (hB k (by omega) i hi i' a b)
    by_cases he : ∃ e ∈ A (k + 1), z e ≠ (f.finMap hf)^[g] v e
    · obtain ⟨e, heA, hne⟩ := he
      have huniq : ∀ i, i ≠ e → z i = (f.finMap hf)^[g] v i := by
        intro i hie
        by_contra hcon
        exact hie (Set.encard_le_one_iff.1 hc i e hcon hne)
      refine ⟨((f.finMap hf)^[g] s1).update e (z e), ⟨s1, h1, ?_⟩, ?_, ?_⟩
      · refine Set.encard_le_one_iff.2 fun i j hi hj => ?_
        have key : ∀ i, ((f.finMap hf)^[g] s1).update e (z e) i ≠ (f.finMap hf)^[g] s1 i →
            i = e := fun i hi => by
          by_contra hie
          exact hi (by rw [Finsupp.coe_update, Function.update_of_ne hie])
        rw [key i hi, key j hj]
      · intro i hi
        rcases eq_or_ne i e with rfl | hie
        · simp
        · rw [Finsupp.coe_update, Function.update_of_ne hie, hcA i hi, huniq i hie]
      · intro i hi
        have hie : i ≠ e := fun e' => hd k (by omega) e heA (e' ▸ hi)
        rw [Finsupp.coe_update, Function.update_of_ne hie, hcB i hi]
    · push Not at he
      refine ⟨(f.finMap hf)^[g] s1, ⟨s1, h1, by simp⟩, ?_, hcB⟩
      intro i hi
      rw [hcA i hi, he i hi]

/-! ## Between two blocking words -/

/-- Over finitely many states, two finite states that hold blocking words on both sides and agree
outside the cells between them are brought to a common state, and the same states serve at every
late block. -/
private theorem bh_fill [Zero α] [Finite α] (U : (ℤ →₀ α) → ℤ →₀ α)
    (hinj : Function.Injective U) (I : Finset ℤ) (H : ℕ → (ℤ →₀ α) → Prop)
    (hH : ∀ n s, H n s → H (n + 1) (U s))
    (hH' : ∀ n s s', H n s → (∀ i ∉ I, s' i = s i) → H n s')
    (hconf : ∀ n s s', H n s → H n s' → (∀ i ∉ I, s i = s' i) → ∀ i ∉ I, U s i = U s' i)
    (x : ℤ →₀ α) (hx : H 0 x) :
    ∃ n0, ∀ n ≥ n0, ∀ z : ℤ →₀ α, (∀ i ∉ I, z i = U^[n + 1] x i) →
      ReachesWithChange U x (n + 1) z := by
  classical
  have hHx : ∀ n, H n (U^[n] x) := fun n => by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hH n _ ih
  -- the states that agree with the free run outside `I`
  set S : ℕ → Set (ℤ →₀ α) := fun n => {z | ∀ i ∉ I, z i = U^[n] x i} with hS
  have hres : ∀ n, Set.InjOn (fun z : ℤ →₀ α => fun i : I => z i) (S n) := by
    intro n z hz z' hz' h
    ext i
    by_cases hi : i ∈ I
    · exact congrFun h ⟨i, hi⟩
    · rw [hz i hi, hz' i hi]
  have hsurj : ∀ n, (fun z : ℤ →₀ α => fun i : I => z i) '' S n = Set.univ := by
    intro n
    refine Set.eq_univ_of_forall fun v => ?_
    set z : ℤ →₀ α := Finsupp.onFinset (I ∪ (U^[n] x).support)
      (fun i => if h : i ∈ I then v ⟨i, h⟩ else U^[n] x i) (fun i hi => by
        rw [Finset.mem_union]
        by_cases h : i ∈ I
        · exact Or.inl h
        · rw [dite_eq_right h] at hi
          exact Or.inr (Finsupp.mem_support_iff.2 hi)) with hz
    refine ⟨z, fun i hi => ?_, ?_⟩
    · rw [hz, Finsupp.onFinset_apply, dite_eq_right hi]
    · funext i
      change z i = v i
      rw [hz, Finsupp.onFinset_apply, dite_eq_left i.property]
  have hSfin : ∀ n, (S n).Finite := fun n =>
    Set.Finite.of_finite_image (Set.toFinite _) (hres n)
  have hScard : ∀ n, (S n).ncard = (Set.univ : Set (I → α)).ncard := fun n => by
    rw [← hsurj n, (hres n).ncard_image]
  -- the states reached in `n` blocks
  set A : ℕ → Set (ℤ →₀ α) := fun n => Nat.rec (motive := fun _ => Set (ℤ →₀ α)) {x}
    (fun _ T => U '' T ∪ {z | ∃ v ∈ T, ∃ e ∈ I, ∀ i, i ≠ e → z i = U v i}) n with hA
  have hA0 : A 0 = {x} := rfl
  have hAs : ∀ n, A (n + 1) = U '' A n ∪ {z | ∃ v ∈ A n, ∃ e ∈ I, ∀ i, i ≠ e → z i = U v i} :=
    fun n => rfl
  have hinv : ∀ n, ∀ z ∈ A n, H n z ∧ z ∈ S n ∧ ReachesWithChange U x n z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [hA0, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hx, fun _ _ => rfl, rfl⟩
    | succ n ih =>
      intro z hz
      rw [hAs] at hz
      have hstep : ∀ v ∈ A n, ∀ i ∉ I, U v i = U^[n + 1] x i := by
        intro v hv i hi
        rw [Function.iterate_succ_apply']
        exact hconf n v _ (ih v hv).1 (hHx n) (ih v hv).2.1 i hi
      rcases hz with ⟨v, hv, rfl⟩ | ⟨v, hv, e, he, hz⟩
      · exact ⟨hH n v (ih v hv).1, hstep v hv, v, (ih v hv).2.2, by simp⟩
      · have hoff : ∀ i ∉ I, z i = U v i := fun i hi => hz i (fun h => hi (h ▸ he))
        refine ⟨hH' _ _ _ (hH n v (ih v hv).1) hoff, fun i hi => ?_, v, (ih v hv).2.2, ?_⟩
        · rw [hoff i hi, hstep v hv i hi]
        · refine Set.encard_le_one_iff.2 fun i j hi hj => ?_
          have key : ∀ i, z i ≠ U v i → i = e := fun i hi => by
            by_contra hie
            exact hi (hz i hie)
          rw [key i hi, key j hj]
  have hAfin : ∀ n, (A n).Finite := fun n => (hSfin n).subset fun z hz => (hinv n z hz).2.1
  have hAne : ∀ n, (A n).Nonempty := by
    intro n
    induction n with
    | zero => exact ⟨x, rfl⟩
    | succ n ih =>
      rw [hAs]
      exact (ih.image U).mono Set.subset_union_left
  have himg : ∀ n, (U '' A n).ncard = (A n).ncard := fun n =>
    Set.ncard_image_of_injective _ hinj
  have hmono : Monotone fun n => (A n).ncard := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [← himg n, hAs]
    exact Set.ncard_le_ncard Set.subset_union_left (hAs n ▸ hAfin (n + 1))
  have hbound : ∀ n, (A n).ncard ≤ (Set.univ : Set (I → α)).ncard := fun n =>
    (Set.ncard_le_ncard (fun z hz => (hinv n z hz).2.1) (hSfin n)).trans_eq (hScard n)
  obtain ⟨n0, hn0⟩ : ∃ n0, ∀ n ≥ n0, (A n).ncard = (A n0).ncard := by
    have hfin : (Set.range fun n => (A n).ncard).Finite :=
      (Set.finite_Iic (Set.univ : Set (I → α)).ncard).subset (by
        rintro _ ⟨n, rfl⟩
        exact hbound n)
    obtain ⟨_, ⟨n0, rfl⟩, hmax⟩ := Set.exists_max_image _ id hfin (Set.range_nonempty _)
    exact ⟨n0, fun n hn => le_antisymm (hmax _ ⟨n, rfl⟩) (hmono hn)⟩
  refine ⟨n0, fun n hn z hz => ?_⟩
  -- past `n0` the image is closed under changes inside `I`
  have heq : U '' A n = A (n + 1) := by
    refine Set.eq_of_subset_of_ncard_le (hAs n ▸ Set.subset_union_left) ?_ (hAfin (n + 1))
    rw [himg, hn0 n hn, hn0 (n + 1) (by omega)]
  have hclosed : ∀ v ∈ A (n + 1), ∀ e ∈ I, ∀ v' : ℤ →₀ α, (∀ i, i ≠ e → v' i = v i) →
      v' ∈ A (n + 1) := by
    intro v hv e he v' hv'
    rw [← heq] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    rw [hAs]
    exact Or.inr ⟨p, hp, e, he, hv'⟩
  have hall : ∀ T ⊆ I, ∀ v ∈ A (n + 1), ∀ v' : ℤ →₀ α, (∀ i ∉ T, v' i = v i) →
      v' ∈ A (n + 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ v hv v' h
      have : v' = v := Finsupp.ext fun i => h i (by simp)
      exact this ▸ hv
    | insert e T he ih =>
      intro hsub v hv v' h
      have hmid := ih (fun i hi => hsub (Finset.mem_insert_of_mem hi)) v hv
        (v'.update e (v e)) (fun i hi => by
          rcases eq_or_ne i e with rfl | hie
          · simp
          · rw [Finsupp.coe_update, Function.update_of_ne hie]
            exact h i (by simp [hie, hi]))
      refine hclosed _ hmid e (hsub (Finset.mem_insert_self _ _)) v' fun i hie => ?_
      rw [Finsupp.coe_update, Function.update_of_ne hie]
  obtain ⟨v, hv⟩ := hAne (n + 1)
  have hzA : z ∈ A (n + 1) := hall I subset_rfl v hv z fun i hi => by
    rw [hz i hi, (hinv (n + 1) v hv).2.1 i hi]
  exact (hinv (n + 1) z hzA).2.2

private theorem bh_bounds [Zero α] (s t : ℤ →₀ α) :
    ∃ M N : ℤ, (∀ i < M, s i = 0 ∧ t i = 0) ∧ ∀ i, N < i → s i = 0 ∧ t i = 0 := by
  classical
  obtain ⟨M, hM⟩ := (s.support ∪ t.support).bddBelow
  obtain ⟨N, hN⟩ := (s.support ∪ t.support).bddAbove
  have key : ∀ i, i ∉ s.support ∪ t.support → s i = 0 ∧ t i = 0 := fun i hi => by
    rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hi
    exact hi
  exact ⟨M, N, fun i hi => key i fun h => not_le.2 hi (hM h),
    fun i hi => key i fun h => not_le.2 hi (hN h)⟩

/-- **Any two finite states are brought to one state** ([RuleSpace] §6): at a rule of any radius
over finitely many states that is one-to-one on the finite states, when a run from the clear state,
with blocks of `g` steps and one change after each, writes a blocking word. -/
theorem exists_reachesWithChange_common_of_isBlocking [Zero α] [Finite α] (f : RadiusRule r α)
    (hf : f.Quiescent) (hinj : Function.Injective (f.finMap hf)) (g : ℕ) {a : ℤ} {w : ℕ}
    {u : ℕ → ℤ → α} (hw : f.IsBlocking hf a w u)
    (hplant : ∃ k p, ReachesWithChange (f.finMap hf)^[g] 0 k p ∧
      ∀ i, a ≤ i → i < a + w → p i = u 0 i)
    (x y : ℤ →₀ α) :
    ∃ k z, ReachesWithChange (f.finMap hf)^[g] x k z ∧
      ReachesWithChange (f.finMap hf)^[g] y k z := by
  obtain ⟨K, p, hrun, hp⟩ := hplant
  set F := f.finMap hf with hF
  set U := F^[g] with hU
  set c : ℕ := r * g with hc
  have hUshift : ∀ (d : ℤ) s, U (bh_shift d s) = bh_shift d (U s) := fun d s => by
    have h : Function.Commute F (bh_shift d) := fun v => bh_finMap_shift f hf d v
    exact (h.iterate_left g).eq s
  have hplanted : ∀ d : ℤ, ReachesWithChange U 0 K (bh_shift d p) := fun d => by
    have := bh_run_shift (hUshift d) hrun
    rwa [bh_shift_zero] at this
  -- the left blocking word
  obtain ⟨M, N, hM, -⟩ := bh_bounds x y
  set d₁ : ℤ := M - 2 * (K * c : ℕ) - a - w with hd₁
  have left : ∀ v : ℤ →₀ α, (∀ i < M, v i = 0) → ∃ v', ReachesWithChange U v K v' ∧
      ∀ i < M - (K * c : ℕ), v' i = bh_shift d₁ p i := by
    intro v hv
    have hmul : ∀ j : ℕ, (((j + 1) * c : ℕ) : ℤ) = (j * c : ℕ) + (c : ℤ) := fun j => by
      push_cast
      ring
    obtain ⟨v', h1, h2, -⟩ := bh_splice f hf g K (fun j => Set.Iio (M - (j * c : ℕ)))
      (fun _ => ∅)
      (fun j _ i hi i' _ h => by
        simp only [Set.mem_Iio, ← hc] at hi h ⊢
        rw [hmul] at hi
        omega)
      (fun _ _ i hi => hi.elim) (fun _ _ _ _ h => h) 0 _ v (hplanted d₁)
      (fun i hi => by
        simp only [Set.mem_Iio, Nat.zero_mul, Nat.cast_zero, sub_zero] at hi
        rw [hv i hi, zero_apply])
    exact ⟨v', h1, h2⟩
  obtain ⟨x₁, hx₁, hx₁p⟩ := left x fun i hi => (hM i hi).1
  obtain ⟨y₁, hy₁, hy₁p⟩ := left y fun i hi => (hM i hi).2
  -- the right blocking word
  obtain ⟨-, N', -, hN'⟩ := bh_bounds x₁ y₁
  set C : ℤ := max N' M with hC
  set d₂ : ℤ := C + (K * c : ℕ) - a + 1 with hd₂
  have right : ∀ v : ℤ →₀ α, (∀ i, C < i → v i = 0) → ∃ v', ReachesWithChange U v K v' ∧
      (∀ i, C + (K * c : ℕ) < i → v' i = bh_shift d₂ p i) ∧
      ∀ i < C - (K * c : ℕ), v' i = U^[K] v i := by
    intro v hv
    have hmul : ∀ j : ℕ, (((j + 1) * c : ℕ) : ℤ) = (j * c : ℕ) + (c : ℤ) := fun j => by
      push_cast
      ring
    obtain ⟨v', h1, h2, h3⟩ := bh_splice f hf g K (fun j => Set.Ioi (C + (j * c : ℕ)))
      (fun j => Set.Iio (C - (j * c : ℕ)))
      (fun j _ i hi i' h _ => by
        simp only [Set.mem_Ioi, ← hc] at hi h ⊢
        rw [hmul] at hi
        omega)
      (fun j _ i hi i' _ h => by
        simp only [Set.mem_Iio, ← hc] at hi h ⊢
        rw [hmul] at hi
        omega)
      (fun j _ i hi h => by
        simp only [Set.mem_Ioi, Set.mem_Iio] at hi h
        omega)
      0 _ v (hplanted d₂)
      (fun i hi => by
        simp only [Set.mem_Ioi, Nat.zero_mul, Nat.cast_zero, add_zero] at hi
        rw [hv i hi, zero_apply])
    exact ⟨v', h1, h2, h3⟩
  obtain ⟨x₂, hx₂, hx₂p, hx₂f⟩ := right x₁ fun i hi =>
    (hN' i (lt_of_le_of_lt (le_max_left _ _) hi)).1
  obtain ⟨y₂, hy₂, hy₂p, hy₂f⟩ := right y₁ fun i hi =>
    (hN' i (lt_of_le_of_lt (le_max_left _ _) hi)).2
  have hMC : M ≤ C := le_max_right _ _
  -- the two blocking words and the cells between them
  set I : Finset ℤ := Finset.Ico (a + d₁ + w) (a + d₂) with hI
  have hL : ∀ (v v₁ v₂ : ℤ →₀ α), (∀ i < M - (K * c : ℕ), v₁ i = bh_shift d₁ p i) →
      (∀ i < C - (K * c : ℕ), v₂ i = U^[K] v₁ i) →
      ∀ i, a + d₁ ≤ i → i < a + d₁ + w → v₂ i = u (K * g) (i - d₁) := by
    intro _ v₁ v₂ h1 h2 i hi hi'
    have hW := hw.translate d₁
    have hhold : ∀ j, a + d₁ ≤ j → j < a + d₁ + w → v₁ j = u 0 (j - d₁) := fun j hj hj' => by
      rw [h1 j (by omega), bh_shift_apply, hp _ (by omega) (by omega)]
    rw [h2 i (by omega), hU, ← Function.iterate_mul,
      bh_word_iterate hW 0 (g * K) v₁ hhold i hi hi', zero_add, mul_comm]
  have hR : ∀ v₂ : ℤ →₀ α, (∀ i, C + (K * c : ℕ) < i → v₂ i = bh_shift d₂ p i) →
      ∀ i, a + d₂ ≤ i → i < a + d₂ + w → v₂ i = u 0 (i - d₂) := by
    intro v₂ h i hi hi'
    rw [h i (by omega), bh_shift_apply, hp _ (by omega) (by omega)]
  set H : ℕ → (ℤ →₀ α) → Prop := fun t s =>
    (∀ i, a + d₁ ≤ i → i < a + d₁ + w → s i = u (K * g + t) (i - d₁)) ∧
      ∀ i, a + d₂ ≤ i → i < a + d₂ + w → s i = u t (i - d₂) with hHdef
  have hHF : ∀ t s, H t s → H (t + 1) (F s) := fun t s h =>
    ⟨fun i hi hi' => (hw.translate d₁).2 (K * g + t) s h.1 i hi hi',
      fun i hi hi' => (hw.translate d₂).2 t s h.2 i hi hi'⟩
  have hHoff : ∀ t s s', H t s → (∀ i ∉ I, s' i = s i) → H t s' := by
    intro t s s' h hs
    refine ⟨fun i hi hi' => ?_, fun i hi hi' => ?_⟩
    · rw [hs i (by rw [hI, Finset.mem_Ico]; omega), h.1 i hi hi']
    · rw [hs i (by rw [hI, Finset.mem_Ico]; omega), h.2 i hi hi']
  have hconfF : ∀ t s s', H t s → H t s' → (∀ i ∉ I, s i = s' i) → ∀ i ∉ I, F s i = F s' i := by
    intro t s s' h h' hag i hi
    have h1 := hHF t s h
    have h2 := hHF t s' h'
    by_cases hiL : a + d₁ ≤ i ∧ i < a + d₁ + w
    · rw [h1.1 i hiL.1 hiL.2, h2.1 i hiL.1 hiL.2]
    by_cases hiR : a + d₂ ≤ i ∧ i < a + d₂ + w
    · rw [h1.2 i hiR.1 hiR.2, h2.2 i hiR.1 hiR.2]
    have hrw := hw.1
    rw [hI, Finset.mem_Ico] at hi
    rw [hF, RadiusRule.finMap_apply, RadiusRule.finMap_apply]
    congr 1
    funext j
    have := j.isLt
    apply hag
    rw [hI, Finset.mem_Ico]
    omega
  have hHU : ∀ (m t : ℕ) s, H t s → H (t + m) (F^[m] s) := by
    intro m
    induction m with
    | zero => exact fun t s h => h
    | succ m ih =>
      intro t s h
      rw [Function.iterate_succ_apply']
      exact hHF _ _ (ih t s h)
  have hconfm : ∀ (m t : ℕ) s s', H t s → H t s' → (∀ i ∉ I, s i = s' i) →
      ∀ i ∉ I, F^[m] s i = F^[m] s' i := by
    intro m
    induction m with
    | zero => exact fun t s s' _ _ h => h
    | succ m ih =>
      intro t s s' h h' hag
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hconfF _ _ _ (hHU m t s h) (hHU m t s' h') (ih t s s' h h' hag)
  set G : ℕ → (ℤ →₀ α) → Prop := fun n s => H (n * g) s with hG
  have hGU : ∀ n s, G n s → G (n + 1) (U s) := fun n s h => by
    simp only [hG, Nat.succ_mul]
    exact hHU g _ _ h
  have hGoff : ∀ n s s', G n s → (∀ i ∉ I, s' i = s i) → G n s' := fun n => hHoff (n * g)
  have hGconf : ∀ n s s', G n s → G n s' → (∀ i ∉ I, s i = s' i) → ∀ i ∉ I, U s i = U s' i :=
    fun n => hconfm g (n * g)
  have hx₂G : G 0 x₂ := by
    simp only [hG, Nat.zero_mul]
    exact ⟨fun i hi hi' => by simpa using hL x x₁ x₂ hx₁p hx₂f i hi hi', hR x₂ hx₂p⟩
  have hy₂G : G 0 y₂ := by
    simp only [hG, Nat.zero_mul]
    exact ⟨fun i hi hi' => by simpa using hL y y₁ y₂ hy₁p hy₂f i hi hi', hR y₂ hy₂p⟩
  have hxy : ∀ i ∉ I, x₂ i = y₂ i := by
    intro i hi
    rw [hI, Finset.mem_Ico, not_and_or, not_le, not_lt] at hi
    rcases hi with hi | hi
    · have h1 : i < C - (K * c : ℕ) := by omega
      rw [hx₂f i h1, hy₂f i h1, hU, ← Function.iterate_mul]
      refine bh_cone f hf _ _ _ i fun i' _ h => ?_
      have hcast : ((r * (g * K) : ℕ) : ℤ) = (K * c : ℕ) := by
        rw [hc]
        push_cast
        ring
      have h2 : i' < M - (K * c : ℕ) := by omega
      rw [hx₁p i' h2, hy₁p i' h2]
    · have h1 : C + (K * c : ℕ) < i := by omega
      rw [hx₂p i h1, hy₂p i h1]
  have hfree : ∀ n, ∀ i ∉ I, U^[n] x₂ i = U^[n] y₂ i := by
    intro n i hi
    have hGn : ∀ v, G 0 v → ∀ m, G m (U^[m] v) := by
      intro v hv m
      induction m with
      | zero => exact hv
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact hGU m _ ih
    have : ∀ m, ∀ i ∉ I, U^[m] x₂ i = U^[m] y₂ i := by
      intro m
      induction m with
      | zero => exact hxy
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hGconf m _ _ (hGn _ hx₂G m) (hGn _ hy₂G m) ih
    exact this n i hi
  have hUinj : Function.Injective U := hinj.iterate g
  obtain ⟨n₁, h₁⟩ := bh_fill U hUinj I G hGU hGoff hGconf x₂ hx₂G
  obtain ⟨n₂, h₂⟩ := bh_fill U hUinj I G hGU hGoff hGconf y₂ hy₂G
  set n := max n₁ n₂ with hn
  refine ⟨K + K + (n + 1), U^[n + 1] x₂,
    bh_run_add (bh_run_add hx₁ hx₂) (h₁ n (le_max_left _ _) _ fun _ _ => rfl),
    bh_run_add (bh_run_add hy₁ hy₂) (h₂ n (le_max_right _ _) _ fun i hi => hfree _ i hi)⟩

/-! ## The second-order rules -/

/-- The second-order rule of an elementary rule as a rule of radius one over pairs. -/
private def bh_so (f : LocalRule) : RadiusRule 1 (ZMod 2 × ZMod 2) :=
  fun w => ((w 1).2, f (w 0).2 (w 1).2 (w 2).2 + (w 1).1)

private theorem bh_so_quiescent {f : LocalRule} (hq : f 0 0 0 = 0) :
    (bh_so f).Quiescent := by
  simp [RadiusRule.Quiescent, bh_so, hq]

/-- A pair of finite rows as a finite row of pairs. -/
private noncomputable def bh_join (p : FiniteConfiguration × FiniteConfiguration) :
    ℤ →₀ ZMod 2 × ZMod 2 :=
  Finsupp.zipWith Prod.mk rfl p.1 p.2

private theorem bh_join_apply (p : FiniteConfiguration × FiniteConfiguration) (i : ℤ) :
    bh_join p i = (p.1 i, p.2 i) := Finsupp.zipWith_apply ..

private theorem bh_join_surjective : Function.Surjective bh_join := fun s =>
  ⟨(s.mapRange Prod.fst rfl, s.mapRange Prod.snd rfl), by
    ext i <;> simp [bh_join_apply]⟩

private theorem bh_join_injective : Function.Injective bh_join := fun p q h => by
  have key : ∀ i, (p.1 i, p.2 i) = (q.1 i, q.2 i) := fun i => by
    rw [← bh_join_apply, ← bh_join_apply, h]
  exact Prod.ext (Finsupp.ext fun i => (Prod.ext_iff.1 (key i)).1)
    (Finsupp.ext fun i => (Prod.ext_iff.1 (key i)).2)

private theorem bh_so_join (f : LocalRule) (hq : f 0 0 0 = 0)
    (p : FiniteConfiguration × FiniteConfiguration) :
    (bh_so f).finMap (bh_so_quiescent hq) (bh_join p) = bh_join (f.secondOrder hq p) := by
  ext1 i
  rw [RadiusRule.finMap_apply, bh_join_apply]
  simp [bh_so, bh_join_apply, LocalRule.secondOrder, LocalRule.finRule_apply,
    show i - 1 + 2 = i + 1 by ring]

private theorem bh_so_injective (f : LocalRule) (hq : f 0 0 0 = 0) :
    Function.Injective ((bh_so f).finMap (bh_so_quiescent hq)) := by
  intro s t h
  obtain ⟨p, rfl⟩ := bh_join_surjective s
  obtain ⟨q, rfl⟩ := bh_join_surjective t
  rw [bh_so_join f hq, bh_so_join f hq] at h
  rw [(f.secondOrder_bijective hq).1 (bh_join_injective h)]

private theorem bh_so_iterate (f : LocalRule) (hq : f 0 0 0 = 0) (g : ℕ)
    (p : FiniteConfiguration × FiniteConfiguration) :
    ((bh_so f).finMap (bh_so_quiescent hq))^[g] (bh_join p)
      = bh_join ((f.secondOrder hq)^[g] p) := by
  have h : Function.Semiconj bh_join (f.secondOrder hq)
      ((bh_so f).finMap (bh_so_quiescent hq)) := fun p => (bh_so_join f hq p).symm
  exact ((h.iterate_right g).eq p).symm

/-- A run of the rule over pairs is a run of the second-order rule. -/
private theorem bh_so_run (f : LocalRule) (hq : f 0 0 0 = 0) (g k : ℕ)
    (x : FiniteConfiguration × FiniteConfiguration) {s : ℤ →₀ ZMod 2 × ZMod 2}
    (h : ReachesWithChange ((bh_so f).finMap (bh_so_quiescent hq))^[g] (bh_join x) k s)
    (z : FiniteConfiguration × FiniteConfiguration) (hz : bh_join z = s) :
    ReachesBy PairChange (f.secondOrder hq)^[g] x k z := by
  induction k generalizing s z with
  | zero => exact bh_join_injective (hz.trans h)
  | succ k ih =>
    obtain ⟨v, hv, hc⟩ := h
    obtain ⟨y, rfl⟩ := bh_join_surjective v
    refine ⟨y, ih hv y rfl, ?_⟩
    rw [bh_so_iterate f hq] at hc
    subst hz
    have : {i | bh_join z i ≠ bh_join ((f.secondOrder hq)^[g] y) i}
        = {i | ((f.secondOrder hq)^[g] y).1 i ≠ z.1 i ∨
          ((f.secondOrder hq)^[g] y).2 i ≠ z.2 i} := by
      ext i
      simp only [bh_join_apply, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, not_and_or,
        eq_comm (a := z.1 i), eq_comm (a := z.2 i)]
    rw [this] at hc
    exact hc

/-- The window of a rule of radius one at cell `i`. -/
private theorem bh_window (f : LocalRule) (hq : f 0 0 0 = 0) (s : ℤ →₀ ZMod 2 × ZMod 2) (i : ℤ) :
    (bh_so f).finMap (bh_so_quiescent hq) s i
      = ((s i).2, f (s (i - 1)).2 (s i).2 (s (i + 1)).2 + (s i).1) := by
  rw [RadiusRule.finMap_apply]
  simp [bh_so, show i - 1 + 2 = i + 1 by ring]

private theorem bh_word_one (f : LocalRule) (hq : f 0 0 0 = 0) (v : ℕ → ZMod 2 × ZMod 2)
    (h : ∀ t, ∀ a b : ZMod 2 × ZMod 2, ((v t).2, f a.2 (v t).2 b.2 + (v t).1) = v (t + 1)) :
    (bh_so f).IsBlocking (bh_so_quiescent hq) 0 1 (fun t _ => v t) := by
  refine ⟨le_rfl, fun t s hs i hi hi' => ?_⟩
  obtain rfl : i = 0 := by omega
  rw [bh_window f hq, hs 0 (by omega) (by omega)]
  exact h t _ _

private theorem bh_word_two (f : LocalRule) (hq : f 0 0 0 = 0) (a : ℤ)
    (v₀ v₁ : ZMod 2 × ZMod 2)
    (h₀ : ∀ l : ZMod 2 × ZMod 2, (v₀.2, f l.2 v₀.2 v₁.2 + v₀.1) = v₀)
    (h₁ : ∀ l : ZMod 2 × ZMod 2, (v₁.2, f v₀.2 v₁.2 l.2 + v₁.1) = v₁) :
    (bh_so f).IsBlocking (bh_so_quiescent hq) a 2 (fun _ i => if i = a then v₀ else v₁) := by
  refine ⟨by omega, fun t s hs i hi hi' => ?_⟩
  have e0 : s a = v₀ := (hs a le_rfl (by omega)).trans (ite_eq_left rfl)
  have e1 : s (a + 1) = v₁ :=
    (hs (a + 1) (by omega) (by omega)).trans (ite_eq_right (by omega))
  rcases (show i = a ∨ i = a + 1 by omega) with rfl | rfl
  · rw [bh_window f hq, e0, e1]
    exact (h₀ _).trans (ite_eq_left rfl).symm
  · rw [bh_window f hq, show a + 1 - 1 = a by ring, e0, e1]
    exact (h₁ _).trans (ite_eq_right (by omega : ¬ a + 1 = a)).symm

private theorem bh_word_three (f : LocalRule) (hq : f 0 0 0 = 0)
    (v₀ v₁ v₂ : ℕ → ZMod 2 × ZMod 2)
    (h₀ : ∀ t, ∀ l : ZMod 2 × ZMod 2,
      ((v₀ t).2, f l.2 (v₀ t).2 (v₁ t).2 + (v₀ t).1) = v₀ (t + 1))
    (h₁ : ∀ t, ((v₁ t).2, f (v₀ t).2 (v₁ t).2 (v₂ t).2 + (v₁ t).1) = v₁ (t + 1))
    (h₂ : ∀ t, ∀ l : ZMod 2 × ZMod 2,
      ((v₂ t).2, f (v₁ t).2 (v₂ t).2 l.2 + (v₂ t).1) = v₂ (t + 1)) :
    (bh_so f).IsBlocking (bh_so_quiescent hq) (-1) 3
      (fun t i => if i = -1 then v₀ t else if i = 0 then v₁ t else v₂ t) := by
  refine ⟨by omega, fun t s hs i hi hi' => ?_⟩
  have e0 : s (-1) = v₀ t := (hs (-1) le_rfl (by omega)).trans (ite_eq_left rfl)
  have e1 : s 0 = v₁ t := (hs 0 (by omega) (by omega)).trans
    ((ite_eq_right (by omega)).trans (ite_eq_left rfl))
  have e2 : s 1 = v₂ t := (hs 1 (by omega) (by omega)).trans
    ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl
  · rw [bh_window f hq, show (-1 : ℤ) + 1 = 0 by ring, e0, e1]
    exact (h₀ t _).trans (ite_eq_left rfl).symm
  · rw [bh_window f hq, show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring, e0, e1, e2]
    exact (h₁ t).trans
      ((ite_eq_right (by omega : ¬ (0 : ℤ) = -1)).trans (ite_eq_left rfl)).symm
  · rw [bh_window f hq, show (1 : ℤ) - 1 = 0 by ring, e1, e2]
    exact (h₂ t _).trans ((ite_eq_right (by omega : ¬ (1 : ℤ) = -1)).trans
      (ite_eq_right (by omega : ¬ (1 : ℤ) = 0))).symm

/-- What the second-order rule of `f` needs: a blocking word that a run from the clear state
writes, at every `g`. -/
private def bh_Planted (f : LocalRule) (hq : f 0 0 0 = 0) : Prop :=
  ∃ (a : ℤ) (w : ℕ) (u : ℕ → ℤ → ZMod 2 × ZMod 2),
    (bh_so f).IsBlocking (bh_so_quiescent hq) a w u ∧
    ∀ g, ∃ k p, ReachesWithChange ((bh_so f).finMap (bh_so_quiescent hq))^[g] 0 k p ∧
      ∀ i, a ≤ i → i < a + w → p i = u 0 i

/-- The clear state holds the clear word. -/
private theorem bh_plant_clear (f : LocalRule) (hq : f 0 0 0 = 0) {a : ℤ} {w : ℕ}
    (h : (bh_so f).IsBlocking (bh_so_quiescent hq) a w 0) : bh_Planted f hq :=
  ⟨a, w, 0, h, fun _ => ⟨0, 0, rfl, fun _ _ _ => rfl⟩⟩

/-- One change after one block writes a single cell in state `(1, 1)`. -/
private theorem bh_plant_one (f : LocalRule) (hq : f 0 0 0 = 0) {a : ℤ} {w : ℕ}
    {u : ℕ → ℤ → ZMod 2 × ZMod 2} (h : (bh_so f).IsBlocking (bh_so_quiescent hq) a w u)
    (h0 : ∀ i, a ≤ i → i < a + w → (Finsupp.single (0 : ℤ) ((1, 1) : ZMod 2 × ZMod 2)) i = u 0 i) :
    bh_Planted f hq := by
  refine ⟨a, w, u, h, fun g => ⟨1, Finsupp.single 0 (1, 1), ⟨0, rfl, ?_⟩, h0⟩⟩
  have hz : ((bh_so f).finMap (bh_so_quiescent hq))^[g] 0 = 0 :=
    Function.iterate_fixed (bh_finMap_zero _ _) g
  rw [hz]
  refine Set.encard_le_one_iff.2 fun i j hi hj => ?_
  have key : ∀ i : ℤ, (Finsupp.single (0 : ℤ) ((1, 1) : ZMod 2 × ZMod 2)) i ≠
      (0 : ℤ →₀ ZMod 2 × ZMod 2) i → i = 0 := fun i hi => by
    by_contra hc
    exact hi (by rw [Finsupp.single_eq_of_ne hc, zero_apply])
  rw [key i hi, key j hj]

/-- A row of the table: the clear word on one cell. -/
private theorem bh_clear_one (f : LocalRule) (hq : f 0 0 0 = 0)
    (h : ∀ a b : ZMod 2, f a 0 b = 0) : bh_Planted f hq := by
  refine bh_plant_clear f hq (a := 0) (w := 1)
    (RadiusRule.isBlocking_zero le_rfl fun s hs i hi hi' => ?_)
  obtain rfl : i = 0 := by omega
  rw [bh_window f hq, hs 0 (by omega) (by omega)]
  simp [h]

/-- A row of the table: the clear word on three cells. -/
private theorem bh_clear_three (f : LocalRule) (hq : f 0 0 0 = 0)
    (h₀ : ∀ a : ZMod 2, f a 0 0 = 0) (h₂ : ∀ a : ZMod 2, f 0 0 a = 0) : bh_Planted f hq := by
  refine bh_plant_clear f hq (a := -1) (w := 3)
    (RadiusRule.isBlocking_zero (by omega) fun s hs i hi hi' => ?_)
  have e0 : s (-1) = 0 := hs _ le_rfl (by omega)
  have e1 : s 0 = 0 := hs _ (by omega) (by omega)
  have e2 : s 1 = 0 := hs _ (by omega) (by omega)
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl
  · rw [bh_window f hq, show (-1 : ℤ) + 1 = 0 by ring, e0, e1]
    simp [h₀]
  · rw [bh_window f hq, show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring, e0, e1, e2]
    simp [hq]
  · rw [bh_window f hq, show (1 : ℤ) - 1 = 0 by ring, e1, e2]
    simp [h₂]

/-- A row of the table: one cell in state `(1, 1)`. -/
private theorem bh_spike_one (f : LocalRule) (hq : f 0 0 0 = 0)
    (h : ∀ a b : ZMod 2, f a 1 b = 0) : bh_Planted f hq := by
  refine bh_plant_one f hq (bh_word_one f hq (fun _ => (1, 1)) fun _ a b => by simp [h])
    fun i hi hi' => ?_
  obtain rfl : i = 0 := by omega
  simp

/-- A row of the table: the word `(1, 1) (0, 0)` on the cells `0` and `1`. -/
private theorem bh_spike_right (f : LocalRule) (hq : f 0 0 0 = 0)
    (h₀ : ∀ a : ZMod 2, f a 1 0 = 0) (h₁ : ∀ a : ZMod 2, f 1 0 a = 0) : bh_Planted f hq := by
  refine bh_plant_one f hq (bh_word_two f hq 0 (1, 1) (0, 0) (fun l => by simp [h₀])
    (fun l => by simp [h₁])) fun i hi hi' => ?_
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp
  · rw [Finsupp.single_eq_of_ne (by omega), ite_eq_right (by omega)]
    rfl

/-- A row of the table: the word `(0, 0) (1, 1)` on the cells `-1` and `0`. -/
private theorem bh_spike_left (f : LocalRule) (hq : f 0 0 0 = 0)
    (h₀ : ∀ a : ZMod 2, f a 0 1 = 0) (h₁ : ∀ a : ZMod 2, f 0 1 a = 0) : bh_Planted f hq := by
  refine bh_plant_one f hq (bh_word_two f hq (-1) (0, 0) (1, 1) (fun l => by simp [h₀])
    (fun l => by simp [h₁])) fun i hi hi' => ?_
  rcases (show i = -1 ∨ i = 0 by omega) with rfl | rfl
  · rw [Finsupp.single_eq_of_ne (by omega), ite_eq_left rfl]
    rfl
  · simp

/-- The word of period `4` at the step `t`, on the cell `0` and on its neighbours. -/
private def bh_mid (t : ℕ) : ZMod 2 × ZMod 2 :=
  if t % 4 = 0 then (1, 1) else if t % 4 = 1 then (1, 0)
  else if t % 4 = 2 then (0, 0) else (0, 1)

private def bh_side (t : ℕ) : ZMod 2 × ZMod 2 := bh_mid (t + 2)

/-- A row of the table: the word of period `4` on three cells. -/
private theorem bh_spike_period (f : LocalRule) (hq : f 0 0 0 = 0)
    (h001 : ∀ a : ZMod 2, f a 0 1 = 1) (h100 : ∀ a : ZMod 2, f 1 0 a = 1)
    (h010 : ∀ a : ZMod 2, f a 1 0 = 1) (h01 : ∀ a : ZMod 2, f 0 1 a = 1) : bh_Planted f hq := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hcases : ∀ t : ℕ, (t % 4 = 0 ∧ (t + 1) % 4 = 1 ∧ (t + 2) % 4 = 2 ∧ (t + 1 + 2) % 4 = 3) ∨
      (t % 4 = 1 ∧ (t + 1) % 4 = 2 ∧ (t + 2) % 4 = 3 ∧ (t + 1 + 2) % 4 = 0) ∨
      (t % 4 = 2 ∧ (t + 1) % 4 = 3 ∧ (t + 2) % 4 = 0 ∧ (t + 1 + 2) % 4 = 1) ∨
      (t % 4 = 3 ∧ (t + 1) % 4 = 0 ∧ (t + 2) % 4 = 1 ∧ (t + 1 + 2) % 4 = 2) := fun t => by omega
  refine bh_plant_one f hq (bh_word_three f hq bh_side bh_mid bh_side
    (fun t l => ?_) (fun t => ?_) (fun t l => ?_)) fun i hi hi' => ?_
  · rcases h2 l.2 with hl | hl <;>
      rcases hcases t with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp [bh_side, bh_mid, a, c, d, hl, h001, h010, CharTwo.add_self_eq_zero]
  · rcases hcases t with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp [bh_side, bh_mid, a, b, c, h01, h100, CharTwo.add_self_eq_zero]
  · rcases h2 l.2 with hl | hl <;>
      rcases hcases t with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp [bh_side, bh_mid, a, c, d, hl, h100, h01, CharTwo.add_self_eq_zero]
  · rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl
    · rw [Finsupp.single_eq_of_ne (by omega)]
      rfl
    · rw [Finsupp.single_eq_same]
      rfl
    · rw [Finsupp.single_eq_of_ne (by omega)]
      rfl

private theorem bh_table (n : Fin 256) (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (hn : n ∈ ({0, 2, 4, 8, 10, 12, 16, 18, 32, 34, 36, 40, 44, 48, 50, 64, 68, 72, 76, 80, 96,
      100, 104, 108, 126, 128, 130, 132, 136, 138, 140, 144, 160, 164, 168, 172, 192, 196, 200,
      204, 208, 224, 228, 232, 236, 254} : Finset (Fin 256))) :
    bh_Planted (LocalRule.ofWolfram n) hq := by
  have h1 : ∀ m ∈ ({0, 4, 8, 12, 64, 68, 72, 76, 128, 132, 136, 140, 192, 196, 200,
      204} : Finset (Fin 256)), ∀ a b : ZMod 2, LocalRule.ofWolfram m a 0 b = 0 := by
    decide +kernel
  have h3 : ∀ m ∈ ({32, 36, 40, 44, 96, 100, 104, 108, 160, 164, 168, 172, 224, 228, 232,
      236} : Finset (Fin 256)), (∀ a : ZMod 2, LocalRule.ofWolfram m a 0 0 = 0) ∧
      ∀ a : ZMod 2, LocalRule.ofWolfram m 0 0 a = 0 := by
    decide +kernel
  have s1 : ∀ m ∈ ({2, 16, 18, 34, 48, 50} : Finset (Fin 256)),
      ∀ a b : ZMod 2, LocalRule.ofWolfram m a 1 b = 0 := by
    decide +kernel
  have sr : ∀ m ∈ ({10, 130, 138} : Finset (Fin 256)),
      (∀ a : ZMod 2, LocalRule.ofWolfram m a 1 0 = 0) ∧
      ∀ a : ZMod 2, LocalRule.ofWolfram m 1 0 a = 0 := by
    decide +kernel
  have sl : ∀ m ∈ ({80, 144, 208} : Finset (Fin 256)),
      (∀ a : ZMod 2, LocalRule.ofWolfram m a 0 1 = 0) ∧
      ∀ a : ZMod 2, LocalRule.ofWolfram m 0 1 a = 0 := by
    decide +kernel
  have sp : ∀ m ∈ ({126, 254} : Finset (Fin 256)),
      (∀ a : ZMod 2, LocalRule.ofWolfram m a 0 1 = 1) ∧
      (∀ a : ZMod 2, LocalRule.ofWolfram m 1 0 a = 1) ∧
      (∀ a : ZMod 2, LocalRule.ofWolfram m a 1 0 = 1) ∧
      ∀ a : ZMod 2, LocalRule.ofWolfram m 0 1 a = 1 := by
    decide +kernel
  have split : ({0, 2, 4, 8, 10, 12, 16, 18, 32, 34, 36, 40, 44, 48, 50, 64, 68, 72, 76, 80, 96,
      100, 104, 108, 126, 128, 130, 132, 136, 138, 140, 144, 160, 164, 168, 172, 192, 196, 200,
      204, 208, 224, 228, 232, 236, 254} : Finset (Fin 256))
      ⊆ {0, 4, 8, 12, 64, 68, 72, 76, 128, 132, 136, 140, 192, 196, 200, 204}
        ∪ {32, 36, 40, 44, 96, 100, 104, 108, 160, 164, 168, 172, 224, 228, 232, 236}
        ∪ {2, 16, 18, 34, 48, 50} ∪ {10, 130, 138} ∪ {80, 144, 208} ∪ {126, 254} := by
    decide +kernel
  have h := split hn
  simp only [Finset.mem_union] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact bh_clear_one _ hq (h1 n h)
  · exact bh_clear_three _ hq (h3 n h).1 (h3 n h).2
  · exact bh_spike_one _ hq (s1 n h)
  · exact bh_spike_right _ hq (sr n h).1 (sr n h).2
  · exact bh_spike_left _ hq (sl n h).1 (sl n h).2
  · obtain ⟨a, b, c, d⟩ := sp n h
    exact bh_spike_period _ hq a b c d

/-- **The second-order rules of `46` elementary rules bring any two finite states to one state**
([RuleSpace] §6), with a change of at most one cell after each `g`-th step, for every `g`. -/
theorem exists_reachesBy_common_secondOrder {n : Fin 256}
    (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (hn : n ∈ ({0, 2, 4, 8, 10, 12, 16, 18, 32, 34, 36, 40, 44, 48, 50, 64, 68, 72, 76, 80, 96,
      100, 104, 108, 126, 128, 130, 132, 136, 138, 140, 144, 160, 164, 168, 172, 192, 196, 200,
      204, 208, 224, 228, 232, 236, 254} : Finset (Fin 256)))
    (g : ℕ) (x y : FiniteConfiguration × FiniteConfiguration) :
    ∃ k z, ReachesBy PairChange ((LocalRule.ofWolfram n).secondOrder hq)^[g] x k z ∧
      ReachesBy PairChange ((LocalRule.ofWolfram n).secondOrder hq)^[g] y k z := by
  obtain ⟨a, w, u, hw, hplant⟩ := bh_table n hq hn
  obtain ⟨k, s, hx, hy⟩ := exists_reachesWithChange_common_of_isBlocking _ (bh_so_quiescent hq)
    (bh_so_injective _ hq) g hw (hplant g) (bh_join x) (bh_join y)
  obtain ⟨z, hz⟩ := bh_join_surjective s
  exact ⟨k, z, bh_so_run _ hq g k x hx z hz, bh_so_run _ hq g k y hy z hz⟩

/-- **The hypotheses hold together** at the second-order rule of `18`: it is one-to-one on the
finite states and has a blocking word, not the clear one, that a run from the clear
state writes at every `g`. -/
theorem exists_reachesWithChange_common_of_isBlocking_nonvacuous :
    ∃ (f : RadiusRule 1 (ZMod 2 × ZMod 2)) (hf : f.Quiescent),
      (f = fun w => ((w 1).2, LocalRule.ofWolfram 18 (w 0).2 (w 1).2 (w 2).2 + (w 1).1)) ∧
      Function.Injective (f.finMap hf) ∧
      ∃ (a : ℤ) (w : ℕ) (u : ℕ → ℤ → ZMod 2 × ZMod 2), f.IsBlocking hf a w u ∧
        (∀ g, ∃ k p, ReachesWithChange (f.finMap hf)^[g] 0 k p ∧
          ∀ i, a ≤ i → i < a + w → p i = u 0 i) ∧
        ∃ i, a ≤ i ∧ i < a + w ∧ u 0 i ≠ 0 := by
  have hq : LocalRule.ofWolfram 18 0 0 0 = 0 := by decide
  have h : ∀ a b : ZMod 2, LocalRule.ofWolfram 18 a 1 b = 0 := by decide
  refine ⟨bh_so (LocalRule.ofWolfram 18), bh_so_quiescent hq, rfl, bh_so_injective _ hq,
    0, 1, fun _ _ => (1, 1), bh_word_one _ hq (fun _ => (1, 1)) (fun _ a b => by simp [h]),
    fun g => ?_, 0, le_rfl, by simp, by decide⟩
  refine ⟨1, Finsupp.single 0 (1, 1), ⟨0, rfl, ?_⟩, fun i hi hi' => ?_⟩
  · rw [Function.iterate_fixed (bh_finMap_zero _ _) g]
    refine Set.encard_le_one_iff.2 fun i j hi hj => ?_
    have key : ∀ i : ℤ, (Finsupp.single (0 : ℤ) ((1, 1) : ZMod 2 × ZMod 2)) i ≠
        (0 : ℤ →₀ ZMod 2 × ZMod 2) i → i = 0 := fun i hi => by
      by_contra hc
      exact hi (by rw [Finsupp.single_eq_of_ne hc, zero_apply])
    rw [key i hi, key j hj]
  · obtain rfl : i = 0 := by omega
    simp

end ECA

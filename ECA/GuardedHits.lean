module

public import ECA.AdditiveHits
public import ECA.HitErasure
import all ECA.AdditiveHits

/-!
# Runs with guarded settings, and a normal form for the rule with two adjacent neighbours
([RuleSpace] §6)

A *guarded setting* sets one clear cell that has a set neighbour. A run with guarded settings
(`ReachesWithSets`) is, block by block, one application of a map followed by at most one guarded
setting, so it is a run with flips (`ReachesWithHits`) in which the zero state has no cell to set.

* `ReachesWithSets` — the run with guarded settings.
* `ReachesWithSets.reachesWithHits`, `reachesWithSets_iterate`, `reachesWithSets_zero_iff`,
  `reachesWithSets_add_iff` — how it compares with `ReachesWithHits`, and how runs compose.
* `exists_forall_reachesWithSets_twoNeighbourRule` — the normal form: for the additive rule
  `twoNeighbourRule 0 1` run `g` steps a block, one number of blocks and one state serve every
  state whose lowest set cell is `lo` and whose set cells end at `hi`.
* `not_exists_reachesWithSets_common_zero_single` — the zero state is never brought to one state
  with a single cell.
* `exists_reachesWithSets_common_twoNeighbourRule` — any two nonzero states are brought to one
  state.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## Runs with guarded settings -/

/-- **A run with guarded settings**: `z` is reached from `x` in `k` blocks, a block being one
application of `U` followed by at most one setting, of a clear cell that has a set neighbour. -/
def ReachesWithSets (U : FiniteConfiguration → FiniteConfiguration) (x : FiniteConfiguration) :
    ℕ → FiniteConfiguration → Prop
  | 0, z => z = x
  | k + 1, z => ∃ y, ReachesWithSets U x k y ∧
      (z = U y ∨ ∃ i : ℤ, U y i = 0 ∧ (U y (i - 1) = 1 ∨ U y (i + 1) = 1) ∧
        z = U y + Finsupp.single i 1)

/-- A run with guarded settings is a run with flips. -/
theorem ReachesWithSets.reachesWithHits {U : FiniteConfiguration → FiniteConfiguration}
    {x z : FiniteConfiguration} {k : ℕ} (h : ReachesWithSets U x k z) :
    ReachesWithHits U x k z := by
  induction k generalizing z with
  | zero => exact h
  | succ k ih =>
    obtain ⟨y, hy, hz⟩ := h
    refine ⟨y, ih hy, ?_⟩
    rcases hz with rfl | ⟨i, -, -, rfl⟩
    · rw [sub_self]
      simp
    · rw [add_sub_cancel_left]
      exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

/-- The run that sets nothing is a run with guarded settings. -/
theorem reachesWithSets_iterate (U : FiniteConfiguration → FiniteConfiguration)
    (x : FiniteConfiguration) (k : ℕ) : ReachesWithSets U x k (U^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨U^[k] x, ih, Or.inl (Function.iterate_succ_apply' U k x)⟩

/-- From the zero state, at a map that keeps it, only the zero state is reached: it has no cell
to set. -/
theorem reachesWithSets_zero_iff {U : FiniteConfiguration → FiniteConfiguration} (hU : U 0 = 0)
    {z : FiniteConfiguration} {k : ℕ} : ReachesWithSets U 0 k z ↔ z = 0 := by
  constructor
  · intro h
    induction k generalizing z with
    | zero => exact h
    | succ k ih =>
      obtain ⟨y, hy, hz⟩ := h
      obtain rfl := ih hy
      rcases hz with rfl | ⟨i, -, hn, -⟩
      · exact hU
      · rw [hU] at hn
        rcases hn with hn | hn <;> exact absurd hn zero_ne_one
  · rintro rfl
    have := reachesWithSets_iterate U 0 k
    rwa [Function.iterate_fixed hU] at this

/-- Runs with guarded settings compose: a run of `j + k` blocks is a run of `j` blocks followed
by one of `k`. -/
theorem reachesWithSets_add_iff {U : FiniteConfiguration → FiniteConfiguration}
    {x z : FiniteConfiguration} {j k : ℕ} : ReachesWithSets U x (j + k) z ↔
      ∃ y, ReachesWithSets U x j y ∧ ReachesWithSets U y k z := by
  induction k generalizing z with
  | zero =>
    exact ⟨fun h => ⟨z, h, rfl⟩, fun ⟨y, h1, h2⟩ => by
      change z = y at h2
      subst h2
      exact h1⟩
  | succ k ih =>
    constructor
    · rintro ⟨w, hw, hc⟩
      obtain ⟨y, h1, h2⟩ := ih.1 hw
      exact ⟨y, h1, w, h2, hc⟩
    · rintro ⟨y, h1, w, h2, hc⟩
      exact ⟨w, ih.2 ⟨y, h1, h2⟩, hc⟩

/-! ## The rule `twoNeighbourRule 0 1` -/

private noncomputable abbrev ghW : FiniteConfiguration → FiniteConfiguration :=
  twoNeighbourRule 0 1

private theorem gh_W_apply (q : FiniteConfiguration) (i : ℤ) : ghW q i = q i + q (i - 1) := by
  rw [twoNeighbourRule_apply, sub_zero]

private theorem gh_two_pow (s : ℕ) (q : FiniteConfiguration) (i : ℤ) :
    ghW^[2 ^ s] q i = q i + q (i - 2 ^ s) := by
  rw [twoNeighbourRule_iterate_two_pow, zero_mul, sub_zero, one_mul]

private theorem gh_iterate_sum (s k : ℕ) (q : FiniteConfiguration) (i : ℤ) :
    ghW^[2 ^ s * (2 ^ k - 1)] q i = ∑ u ∈ Finset.range (2 ^ k), q (i - (u : ℤ) * 2 ^ s) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have e : 2 ^ s * (2 ^ (k + 1) - 1) = 2 ^ s * (2 ^ k - 1) + 2 ^ (s + k) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ 2 k, pow_add 2 s k, ← Nat.mul_add]
      congr 1
      omega
    rw [e, Function.iterate_add_apply, ih, pow_succ, mul_two, Finset.sum_range_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [gh_two_pow]
    congr 2
    push_cast
    ring

private theorem gh_add (n : ℕ) (x y : FiniteConfiguration) :
    ghW^[n] (x + y) = ghW^[n] x + ghW^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [show ghW (x + y) = ghW x + ghW y from twoNeighbourRule_add 0 1 x y, ih]

private theorem gh_iterate_zero (n : ℕ) : ghW^[n] 0 = 0 := by
  have h := gh_add n 0 0
  rw [add_zero] at h
  simpa using h

private theorem gh_sum {ι : Type*} (n : ℕ) (t : Finset ι) (f : ι → FiniteConfiguration) :
    ghW^[n] (∑ i ∈ t, f i) = ∑ i ∈ t, ghW^[n] (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [gh_iterate_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gh_add, ih]

/-- No cell below the lowest set cell is ever set, and the lowest set cell keeps its value. -/
private theorem gh_low {q : FiniteConfiguration} {c : ℤ} (h : ∀ i, i < c → q i = 0) (n : ℕ) :
    (∀ i, i < c → ghW^[n] q i = 0) ∧ ghW^[n] q c = q c := by
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Function.iterate_succ_apply', gh_W_apply, h1 i hi, h1 (i - 1) (by omega), add_zero]
    · rw [Function.iterate_succ_apply', gh_W_apply, h2, h1 (c - 1) (by omega), add_zero]

/-- The highest set cell moves up by at most one a step. -/
private theorem gh_high {q : FiniteConfiguration} {c : ℤ} (h : ∀ i, c < i → q i = 0) (n : ℕ) :
    ∀ i, c + n < i → ghW^[n] q i = 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro i hi
    push_cast at hi
    rw [Function.iterate_succ_apply', gh_W_apply, ih i (by omega), ih (i - 1) (by omega),
      add_zero]

private theorem gh_single_apply (a i : ℤ) (v : ZMod 2) :
    (Finsupp.single a v : FiniteConfiguration) i = if a = i then v else 0 := by
  classical
  simp [Finsupp.single_apply, eq_comm]

private theorem gh_single_low (a : ℤ) (n : ℕ) :
    (∀ i, i < a → ghW^[n] (Finsupp.single a 1) i = 0) ∧ ghW^[n] (Finsupp.single a 1) a = 1 := by
  have h := gh_low (q := Finsupp.single a 1) (c := a)
    (fun i hi => by rw [gh_single_apply, ite_eq_right (by omega)]) n
  exact ⟨h.1, by rw [h.2, gh_single_apply, ite_eq_left rfl]⟩

/-! ## The arithmetic of the schedule -/

private theorem gh_dvd {α g' e : ℕ} (hodd : Odd g') (he : Nat.totient g' ∣ e) :
    2 ^ α * g' ∣ 2 ^ α * (2 ^ e - 1) := by
  refine Nat.mul_dvd_mul_left _ ?_
  obtain ⟨t, rfl⟩ := he
  have hcop : Nat.Coprime 2 g' := Nat.coprime_two_left.2 hodd
  have h1 : 2 ^ (Nat.totient g' * t) ≡ 1 [MOD g'] := by
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient hcop).pow t
  exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 h1.symm

/-! ## The guarded run -/

/-- A guarded setting at a later multiple of the block length. -/
private theorem gh_step {g : ℕ} (hg : 0 < g) {y z : FiniteConfiguration} {t t' : ℕ}
    (ht : g ∣ t) (ht' : g ∣ t') (hlt : t < t')
    (h : ReachesWithSets (ghW^[g]) y (t / g) z) (i : ℤ) (h0 : ghW^[t' - t] z i = 0)
    (h1 : ghW^[t' - t] z (i - 1) = 1 ∨ ghW^[t' - t] z (i + 1) = 1) :
    ReachesWithSets (ghW^[g]) y (t' / g) (ghW^[t' - t] z + Finsupp.single i 1) := by
  obtain ⟨b, rfl⟩ := ht
  obtain ⟨b', rfl⟩ := ht'
  rw [Nat.mul_div_cancel_left _ hg] at h ⊢
  have hbb : b < b' := Nat.lt_of_mul_lt_mul_left hlt
  obtain ⟨d, rfl⟩ : ∃ d, b' = b + d + 1 := ⟨b' - b - 1, by omega⟩
  have e : ghW^[g * (b + d + 1) - g * b] z = ghW^[g] ((ghW^[g])^[d] z) := by
    rw [← Function.iterate_succ_apply' (ghW^[g]), ← Function.iterate_mul]
    congr 2
    rw [Nat.add_assoc, Nat.mul_add, Nat.add_sub_cancel_left]
  rw [e] at h0 h1 ⊢
  rw [Nat.add_assoc]
  refine reachesWithSets_add_iff.2 ⟨z, h, reachesWithSets_add_iff.2
    ⟨(ghW^[g])^[d] z, reachesWithSets_iterate _ _ _, _, rfl, Or.inr ⟨i, h0, h1, rfl⟩⟩⟩

/-- The numbers of the schedule. -/
private theorem gh_numbers {α o κ e : ℕ} (hκ2 : e ≤ 2 ^ κ) (he1 : 1 ≤ e) (k N L : ℕ → ℕ)
    (hk : k = fun i => κ + (2 ^ α - 1 - i) * o) (hN : N = fun j => 2 ^ (α + k 0 + j * o))
    (hL : L = fun i => 2 ^ α * (2 ^ k i - 1)) :
    (∀ j, N 0 ≤ N j) ∧ (∀ j, N (j + 1) = N j * 2 ^ o) ∧ (∀ i j, i ≤ j → k j ≤ k i) ∧
      (∀ i, e ≤ 2 ^ k i) ∧ (∀ i, L i + 2 ^ α ≤ N 0) ∧ e - 1 + 2 ^ α ≤ N 0 := by
  have hα : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  have hNmono : ∀ j, N 0 ≤ N j := fun j => by
    simp only [hN]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have hNsucc : ∀ j, N (j + 1) = N j * 2 ^ o := fun j => by
    simp only [hN]
    rw [← pow_add]
    congr 1
    ring
  have hkmono : ∀ i j, i ≤ j → k j ≤ k i := fun i j h => by
    simp only [hk]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h2k : ∀ i, e ≤ 2 ^ k i := fun i => by
    refine hκ2.trans (Nat.pow_le_pow_right two_pos ?_)
    simp only [hk]
    exact Nat.le_add_right _ _
  have hN0 : N 0 = 2 ^ α * 2 ^ k 0 := by
    simp only [hN, zero_mul, pow_add, pow_zero, mul_one]
  have hLN : ∀ i, L i + 2 ^ α ≤ N 0 := fun i => by
    have h1 : 2 ^ α * 2 ^ k i ≤ N 0 := by
      rw [hN0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hkmono 0 i (Nat.zero_le _)))
    have h2 : L i + 2 ^ α = 2 ^ α * 2 ^ k i := by
      simp only [hL]
      rw [← Nat.mul_add_one, Nat.sub_add_cancel Nat.one_le_two_pow]
    omega
  refine ⟨hNmono, hNsucc, hkmono, h2k, hLN, ?_⟩
  have h1 : 2 ^ α * e ≤ N 0 := by
    rw [hN0]
    exact Nat.mul_le_mul_left _ (h2k 0)
  obtain ⟨a, ha⟩ : ∃ a, 2 ^ α = a + 1 := ⟨2 ^ α - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, e = b + 1 := ⟨e - 1, by omega⟩
  rw [ha, hb] at h1 ⊢
  rw [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (a * b)]

/-! ## The common part of the sweep -/

/-- Four facts about the part of the state that no start enters: ones on the window from `lo - 1`
to `H + 1`, the swept cells one period further on, and nothing outside. -/
private theorem gh_facts {lo H : ℤ} {α o κ e : ℕ} (hloH : lo ≤ H)
    (heH : (e : ℤ) = H - lo + 3) (hκ2 : e ≤ 2 ^ κ) (k N L : ℕ → ℕ)
    (hk : k = fun i => κ + (2 ^ α - 1 - i) * o) (hN : N = fun j => 2 ^ (α + k 0 + j * o))
    (hL : L = fun i => 2 ^ α * (2 ^ k i - 1)) (m p : ℕ → ℤ) (hm : m = fun i : ℕ => lo - 1 - i)
    (hp : p = fun j : ℕ => lo + j) (E C : ℕ → FiniteConfiguration)
    (hE : E = fun i => Finsupp.single (m i) 1)
    (hC0 : C 0 = ∑ i ∈ Finset.range (2 ^ α), ghW^[L i] (E i))
    (hCs : ∀ j, C (j + 1) = ghW^[N (j + 1) - N j] (C j + Finsupp.single (p j + N j) 1)) :
    ∀ j : ℕ, lo + j ≤ H + 1 →
      (∀ c, lo - 1 ≤ c → c ≤ H + 1 → C j c = 1) ∧
      (∀ c, lo - 1 ≤ c → c ≤ H + 1 → C j (c + N j) = if lo ≤ c ∧ c < p j then 1 else 0) ∧
      (∀ i, i < lo - (2 ^ α : ℕ) → C j i = 0) ∧
      (∀ i, H + 1 + N j < i → C j i = 0) := by
  have hα : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  obtain ⟨hNmono, hNsucc, hkmono, h2k, hLN, hNbig⟩ :=
    gh_numbers (o := o) hκ2 (by omega) k N L hk hN hL
  have hNbigZ : H - lo + 2 + (2 ^ α : ℕ) ≤ (N 0 : ℕ) := by omega
  have hLbig : ∀ i, H + 1 - lo < (L i : ℕ) := fun i => by
    have h1 : 2 ^ α * (e - 1) ≤ L i := by
      simp only [hL]
      exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (h2k i) 1)
    have h2 : e - 1 ≤ 2 ^ α * (e - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hNdiff : ∀ j, N (j + 1) - N j = 2 ^ (α + k 0 + j * o) * (2 ^ o - 1) := fun j => by
    rw [hNsucc, Nat.mul_sub_one]
    simp only [hN]
  intro j
  induction j with
  | zero =>
    intro _
    have term : ∀ i c, ghW^[L i] (E i) c
        = ∑ u ∈ Finset.range (2 ^ k i), if m i = c - (u : ℤ) * 2 ^ α then 1 else 0 := by
      intro i c
      simp only [hL, gh_iterate_sum, hE, gh_single_apply]
    have zero_above : ∀ i c, i < 2 ^ α → lo - 1 + N 0 - (2 ^ α : ℕ) < c →
        ghW^[L i] (E i) c = 0 := by
      intro i c hi hc
      rw [term]
      refine Finset.sum_eq_zero fun u hu => ite_eq_right fun h => ?_
      rw [Finset.mem_range] at hu
      have h1 : u * 2 ^ α ≤ L i := by
        simp only [hL]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      have h2 : (u : ℤ) * 2 ^ α ≤ (L i : ℤ) := by exact_mod_cast h1
      have h3 := hLN i
      simp only [hm] at h
      omega
    have zero_high : ∀ c, lo - 1 + N 0 - (2 ^ α : ℕ) < c → C 0 c = 0 := by
      intro c hc
      rw [hC0, sum_apply]
      exact Finset.sum_eq_zero fun i hi => zero_above i c (Finset.mem_range.1 hi) hc
    refine ⟨fun c hc1 hc2 => ?_, fun c hc1 hc2 => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have hP : (0 : ℤ) < (2 ^ α : ℕ) := by exact_mod_cast hα
      set i0 := ((lo - 1 - c) % (2 ^ α : ℕ)).toNat with hi0
      have hmod0 := Int.emod_nonneg (lo - 1 - c) hP.ne'
      have hmod1 := Int.emod_lt_of_pos (lo - 1 - c) hP
      have hi0Z : (i0 : ℤ) = (lo - 1 - c) % (2 ^ α : ℕ) := by omega
      have hi0lt : i0 < 2 ^ α := by omega
      rw [hC0, sum_apply,
        Finset.sum_eq_single_of_mem i0 (Finset.mem_range.2 hi0lt)]
      · have hq : (lo - 1 - c) / (2 ^ α : ℕ) ≤ 0 := by
          have : (lo - 1 - c) / (2 ^ α : ℕ) < 1 := Int.ediv_lt_of_lt_mul hP (by omega)
          omega
        set u0 := (-((lo - 1 - c) / (2 ^ α : ℕ))).toNat with hu0
        have hu0Z : (u0 : ℤ) = -((lo - 1 - c) / (2 ^ α : ℕ)) := by omega
        have hkey : (u0 : ℤ) * (2 ^ α : ℕ) = c - m i0 := by
          have := Int.emod_add_mul_ediv (lo - 1 - c) (2 ^ α : ℕ)
          simp only [hm]
          rw [hu0Z, hi0Z, neg_mul, mul_comm]
          omega
        have hu0lt : u0 < 2 ^ k i0 := by
          have h1 : (u0 : ℤ) * (2 ^ α : ℕ) < (2 ^ k i0 : ℕ) * (2 ^ α : ℕ) := by
            have h2 := hLbig i0
            have h3 : L i0 + 2 ^ α = 2 ^ k i0 * 2 ^ α := by
              simp only [hL]
              rw [← Nat.mul_add_one, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mul_comm]
            have h4 : (L i0 : ℤ) + (2 ^ α : ℕ) = (2 ^ k i0 : ℕ) * (2 ^ α : ℕ) := by
              exact_mod_cast h3
            rw [hkey]
            simp only [hm]
            omega
          exact_mod_cast lt_of_mul_lt_mul_right h1 hP.le
        rw [term, Finset.sum_eq_single_of_mem u0 (Finset.mem_range.2 hu0lt)]
        · refine ite_eq_left ?_
          have : (u0 : ℤ) * 2 ^ α = c - m i0 := by exact_mod_cast hkey
          omega
        · intro u _ hu
          refine ite_eq_right fun h => hu ?_
          have h1 : (u : ℤ) * (2 ^ α : ℕ) = (u0 : ℤ) * (2 ^ α : ℕ) := by
            rw [hkey]
            push_cast
            omega
          exact_mod_cast mul_right_cancel₀ hP.ne' h1
      · intro i hi hne
        rw [term]
        refine Finset.sum_eq_zero fun u _ => ite_eq_right fun h => hne ?_
        rw [Finset.mem_range] at hi
        have h1 : (lo - 1 - c) % (2 ^ α : ℕ) = i := by
          have h2 : lo - 1 - c = (i : ℤ) + (2 ^ α : ℕ) * (-(u : ℤ)) := by
            simp only [hm] at h
            push_cast
            rw [mul_neg, mul_comm (2 ^ α : ℤ)]
            omega
          rw [h2, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)
        omega
    · rw [ite_eq_right (by simp only [hp]; omega)]
      exact zero_high _ (by omega)
    · rw [hC0, sum_apply]
      refine Finset.sum_eq_zero fun i' hi' => ?_
      rw [Finset.mem_range] at hi'
      simp only [hE]
      exact (gh_single_low (m i') (L i')).1 i (by simp only [hm]; omega)
    · exact zero_high _ (by omega)
  | succ j ih =>
    intro hj
    obtain ⟨ha, hb, hc, hd⟩ := ih (by push_cast at hj ⊢; omega)
    have hNj := hNmono j
    have hpj : lo - 1 ≤ p j ∧ p j ≤ H + 1 := by
      push_cast at hj
      simp only [hp]
      omega
    set D := C j + Finsupp.single (p j + N j) 1 with hD
    have hDapp : ∀ i, D i = C j i + if p j + N j = i then 1 else 0 := fun i => by
      rw [hD, add_apply, gh_single_apply]
    have hsum : ∀ i, C (j + 1) i
        = ∑ u ∈ Finset.range (2 ^ o), D (i - (u : ℤ) * (N j : ℕ)) := by
      intro i
      rw [hCs, hNdiff, gh_iterate_sum, ← hD]
      simp only [hN, Nat.cast_pow, Nat.cast_ofNat]
    have h2o : 1 ≤ 2 ^ o := Nat.one_le_two_pow
    have hNs : (N (j + 1) : ℤ) = (2 ^ o : ℕ) * (N j : ℤ) := by
      rw [hNsucc]
      push_cast
      ring
    have hN0j : (N 0 : ℤ) ≤ N j := by exact_mod_cast hNj
    refine ⟨fun c hc1 hc2 => ?_, fun c hc1 hc2 => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hsum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 h2o)]
      · rw [Nat.cast_zero, zero_mul, sub_zero, hDapp, ha c hc1 hc2,
          ite_eq_right (by simp only [hp]; omega), add_zero]
      · intro u _ hu
        have h1 : (N j : ℤ) ≤ (u : ℤ) * (N j : ℕ) :=
          le_mul_of_one_le_left (by positivity) (by omega)
        rw [hDapp, hc _ (by omega), ite_eq_right (by simp only [hp]; omega), add_zero]
    · rw [hsum, Finset.sum_eq_single_of_mem (2 ^ o - 1) (Finset.mem_range.2 (by omega))]
      · have e1 : c + (N (j + 1) : ℤ) - ((2 ^ o - 1 : ℕ) : ℤ) * (N j : ℕ) = c + N j := by
          rw [hNs, Nat.cast_sub h2o]
          push_cast
          ring
        rw [e1, hDapp, hb c hc1 hc2]
        by_cases h : p j = c
        · rw [ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_left (by simp only [hp] at h ⊢; push_cast; omega), zero_add]
        · rw [ite_eq_right (show ¬ p j + N j = c + N j by omega), add_zero]
          refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
          simp only [hp] at h ⊢
          push_cast
          omega
      · intro u hu hne
        rw [Finset.mem_range] at hu
        have h1 : c + (N (j + 1) : ℤ) - (u : ℤ) * (N j : ℕ)
            = c + ((2 ^ o : ℕ) - (u : ℤ)) * (N j : ℕ) := by
          rw [hNs]
          ring
        have h2 : (2 : ℤ) * (N j : ℕ) ≤ ((2 ^ o : ℕ) - (u : ℤ)) * (N j : ℕ) :=
          mul_le_mul_of_nonneg_right (by omega) (by positivity)
        rw [h1, hDapp, hd _ (by omega), ite_eq_right (by omega), add_zero]
    · rw [hCs]
      refine (gh_low (c := lo - (2 ^ α : ℕ)) (fun i' hi' => ?_) _).1 i hi
      rw [← hD, hDapp, hc i' hi', ite_eq_right (by simp only [hp]; omega), add_zero]
    · rw [hCs]
      have hle : N j ≤ N (j + 1) := by
        rw [hNsucc]
        exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
      refine gh_high (c := H + 1 + N j) (fun i' hi' => ?_) _ i (by omega)
      rw [← hD, hDapp, hd i' hi', ite_eq_right (by omega), add_zero]

/-! ## The settings of the schedule -/

/-- The first settings, one cell below `lo` for each residue: the state after the `i`-th. -/
private theorem gh_scaffold {g : ℕ} (hg : 0 < g) {lo : ℤ} {y : FiniteConfiguration}
    (hy1 : y lo = 1) (hy0 : ∀ i, i < lo → y i = 0) {α r N0 : ℕ} (L σ : ℕ → ℕ) (m : ℕ → ℤ)
    (E : ℕ → FiniteConfiguration) (hm : m = fun i : ℕ => lo - 1 - i)
    (hE : E = fun i => Finsupp.single (m i) 1) (hσdef : ∀ i, σ i = r + N0 - L i)
    (hdvdr : g ∣ r + N0) (hdvdL : ∀ i, g ∣ L i) (hLN : ∀ i, L i + 2 ^ α ≤ N0)
    (hLanti : ∀ i i', i' ≤ i → L i ≤ L i') (hLlt : ∀ i, i + 1 < 2 ^ α → L (i + 1) < L i) :
    ∀ i, i < 2 ^ α → ReachesWithSets (ghW^[g]) y (σ i / g)
      (ghW^[σ i] y + ∑ i' ∈ Finset.range (i + 1), ghW^[σ i - σ i'] (E i')) := by
  intro i hi
  have hσdvd : ∀ i, g ∣ σ i := fun i => by
    rw [hσdef]
    exact Nat.dvd_sub hdvdr (hdvdL i)
  have hylow := fun n => gh_low hy0 n
  induction i with
  | zero =>
    have hσ0 : 0 < σ 0 := by
      rw [hσdef]
      have := hLN 0
      omega
    have hstep := gh_step hg (y := y) (z := y) (t := 0) (t' := σ 0) (dvd_zero _)
      (hσdvd 0) hσ0 (by rw [Nat.zero_div]; rfl) (m 0)
    rw [Nat.sub_zero] at hstep
    have h := hstep ((hylow _).1 _ (by simp only [hm]; omega))
      (Or.inr (by
        rw [show m 0 + 1 = lo by simp only [hm]; omega, (hylow _).2, hy1]))
    rw [Finset.sum_range_one, Nat.sub_self, Function.iterate_zero_apply]
    simp only [hE]
    exact h
  | succ i ih =>
    have hlt : σ i < σ (i + 1) := by
      have h1 := hLlt i hi
      have h2 := hLN i
      rw [hσdef, hσdef]
      omega
    have hmono : ∀ i', i' ≤ i → σ i' ≤ σ i := fun i' h => by
      have h1 := hLanti i i' h
      rw [hσdef, hσdef]
      omega
    have eq : ghW^[σ (i + 1) - σ i]
          (ghW^[σ i] y + ∑ i' ∈ Finset.range (i + 1), ghW^[σ i - σ i'] (E i'))
        = ghW^[σ (i + 1)] y
          + ∑ i' ∈ Finset.range (i + 1), ghW^[σ (i + 1) - σ i'] (E i') := by
      rw [gh_add, gh_sum, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      refine congrArg _ (Finset.sum_congr rfl fun i' hi' => ?_)
      have := hmono i' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi'))
      rw [← Function.iterate_add_apply]
      congr 2
      omega
    have hstep := gh_step hg (hσdvd i) (hσdvd (i + 1)) hlt (ih (by omega)) (m (i + 1))
    rw [eq] at hstep
    have hzero : ∀ i' x, x < m i' → ghW^[σ (i + 1) - σ i'] (E i') x = 0 :=
      fun i' x h => by
        simp only [hE]
        exact (gh_single_low (m i') _).1 x h
    have h := hstep ?_ (Or.inr ?_)
    · rw [Finset.sum_range_succ, Nat.sub_self, Function.iterate_zero_apply, ← add_assoc]
      simp only [hE] at h ⊢
      exact h
    · rw [add_apply, sum_apply,
        (hylow _).1 _ (by simp only [hm]; omega), zero_add]
      refine Finset.sum_eq_zero fun i' hi' => hzero _ _ ?_
      rw [Finset.mem_range] at hi'
      simp only [hm]
      omega
    · have hnext : m (i + 1) + 1 = m i := by
        simp only [hm]
        push_cast
        ring
      rw [hnext, add_apply, sum_apply,
        (hylow _).1 _ (by simp only [hm]; omega), zero_add,
        Finset.sum_eq_single_of_mem i (Finset.self_mem_range_succ i)]
      · simp only [hE]
        exact (gh_single_low (m i) _).2
      · intro i' hi' hne
        rw [Finset.mem_range] at hi'
        refine hzero _ _ ?_
        simp only [hm]
        omega

/-- A sweep setting, at the time `t' = 2 ^ s + r`, is guarded: it removes the cell `lo + j` of
the start's part of the state. -/
private theorem gh_sweep_set {g : ℕ} (hg : 0 < g) {lo H : ℤ} {j s r t : ℕ} {y a z C :
    FiniteConfiguration} (hj : lo + j ≤ H) (hs : H - lo + 2 ≤ (2 ^ s : ℕ)) (ha1 : a lo = 1)
    (ha2 : ∀ i, H < i → a i = 0) (A : ℕ → FiniteConfiguration)
    (hA : A = fun j : ℕ => a.filter (fun i => lo + j ≤ i))
    (hc1 : ∀ c, lo - 1 ≤ c → c ≤ H + 1 → C c = 1)
    (hc2 : ∀ c, lo - 1 ≤ c → c ≤ H + 1 →
      C (c + (2 ^ s : ℕ)) = if lo ≤ c ∧ c < lo + j then 1 else 0)
    (ht : g ∣ t) (hT : g ∣ r + 2 ^ s) (htlt : t < r + 2 ^ s)
    (hreach : ReachesWithSets (ghW^[g]) y (t / g) z)
    (hz : ghW^[r + 2 ^ s - t] z = ghW^[2 ^ s] (A j) + C) :
    ReachesWithSets (ghW^[g]) y ((r + 2 ^ s) / g)
      (ghW^[2 ^ s] (A (j + 1)) + C + Finsupp.single (lo + j + (2 ^ s : ℕ)) 1) := by
  have hAapp : ∀ j i, A j i = if lo + (j : ℤ) ≤ i then a i else 0 := fun j i => by
    simp only [hA, Finsupp.filter_apply]
  have hAs : ∀ j : ℕ, A j = A (j + 1) + Finsupp.single (lo + j) (a (lo + j)) := by
    intro j
    ext i
    rw [add_apply, hAapp, hAapp, gh_single_apply]
    have hp1 : lo + ((j + 1 : ℕ) : ℤ) = lo + j + 1 := by
      push_cast
      ring
    rw [hp1]
    rcases eq_or_ne (lo + (j : ℤ)) i with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by omega), ite_eq_left h, zero_add, h]
    · rw [ite_eq_right h, add_zero]
      exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)
  set p : ℕ → ℤ := fun j => lo + j with hp
  set N : ℕ → ℕ := fun _ => 2 ^ s with hN
  change ReachesWithSets (ghW^[g]) y ((r + N j) / g)
    (ghW^[N j] (A (j + 1)) + C + Finsupp.single (p j + N j) 1)
  change ghW^[r + N j - t] z = ghW^[N j] (A j) + C at hz
  change ∀ c, lo - 1 ≤ c → c ≤ H + 1 →
    C (c + N j) = if lo ≤ c ∧ c < p j then 1 else 0 at hc2
  change g ∣ r + N j at hT
  change t < r + N j at htlt
  change H - lo + 2 ≤ (N j : ℕ) at hs
  have hpj : p j = lo + j := rfl
  have hR : ∀ x, (ghW^[N j] (A j) + C) x = A j x + A j (x - N j) + C x := by
    intro x
    rw [add_apply]
    congr 1
    simp only [hN]
    rw [gh_two_pow]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hAlow : ∀ x, x < p j → A j x = 0 := fun x hx => by
    rw [hAapp, ite_eq_right (by simp only [hp] at hx; omega)]
  have hAhigh : ∀ x, H < x → A j x = 0 := fun x hx => by
    rw [hAapp]
    split_ifs
    · exact ha2 x hx
    · rfl
  have hR1 : ∀ c, lo - 1 ≤ c → c ≤ H + 1 → (ghW^[N j] (A j) + C) c = A j c + 1 := by
    intro c h1 h2
    rw [hR, hAlow (c - N j) (by omega), add_zero, hc1 c h1 h2]
  have hR2 : ∀ c, lo - 1 ≤ c → c ≤ H + 1 → (ghW^[N j] (A j) + C) (c + N j)
      = A j c + if lo ≤ c ∧ c < p j then 1 else 0 := by
    intro c h1 h2
    rw [hR, hAhigh (c + N j) (by omega), zero_add, add_sub_cancel_right, hc2 c h1 h2]
  have hAp : A j (p j) = a (p j) := by rw [hAapp, ite_eq_left le_rfl]
  have hAp1 : A j (p j - 1) = 0 := hAlow _ (by omega)
  have h01 : a (p j) = 0 ∨ a (p j) = 1 := by
    generalize a (p j) = x
    revert x
    decide
  have hplo : lo ≤ p j := by omega
  have hpH : p j ≤ H := by omega
  rcases h01 with h0 | h1
  · have hne : lo < p j := by
      rcases hplo.lt_or_eq with h | h
      · exact h
      · rw [← h, ha1] at h0
        exact absurd h0 one_ne_zero
    have hclear : (ghW^[N j] (A j) + C) (p j + N j) = 0 := by
      rw [hR2 _ (by omega) (by omega), hAp, h0, ite_eq_right (by omega), add_zero]
    have hnbr : (ghW^[N j] (A j) + C) (p j + N j - 1) = 1 := by
      rw [show p j + N j - 1 = p j - 1 + N j by ring, hR2 _ (by omega) (by omega), hAp1,
        ite_eq_left (by omega), zero_add]
    have h := gh_step hg ht (hT) htlt hreach (p j + N j) (by rw [hz]; exact hclear)
      (Or.inl (by rw [hz]; exact hnbr))
    rwa [hz, hAs j, h0, Finsupp.single_zero, add_zero] at h
  · have hclear : (ghW^[N j] (A j) + C) (p j) = 0 := by
      rw [hR1 _ (by omega) (by omega), hAp, h1]
      decide
    have hnbr : (ghW^[N j] (A j) + C) (p j - 1) = 1 := by
      rw [hR1 _ (by omega) (by omega), hAp1, zero_add]
    have h := gh_step hg ht (hT) htlt hreach (p j) (by rw [hz]; exact hclear)
      (Or.inl (by rw [hz]; exact hnbr))
    have eq : ghW^[N j] (A j) + C + Finsupp.single (p j) 1
        = ghW^[N j] (A (j + 1)) + C + Finsupp.single (p j + N j) 1 := by
      have hs : ghW^[N j] (Finsupp.single (p j) 1)
          = Finsupp.single (p j) 1 + Finsupp.single (p j + N j) 1 := by
        ext x
        simp only [hN]
        rw [gh_two_pow, add_apply]
        simp only [gh_single_apply, Nat.cast_pow, Nat.cast_ofNat]
        exact congrArg _ (ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl))
      have h2 : ∀ x : FiniteConfiguration, x + x = 0 := fun x => by
        ext i
        exact CharTwo.add_self_eq_zero _
      have h3 : ∀ u v w : FiniteConfiguration, u + (w + v) + w + w = u + w + v := by
        intro u v w
        rw [add_assoc (u + (w + v)), h2, add_zero, add_assoc]
      rw [hAs j, h1, gh_add, hs]
      calc ghW^[N j] (A (j + 1))
              + (Finsupp.single (p j) 1 + Finsupp.single (p j + N j) 1) + C
              + Finsupp.single (p j) 1
          = ghW^[N j] (A (j + 1)) + C + Finsupp.single (p j + N j) 1
              + (Finsupp.single (p j) 1 + Finsupp.single (p j) 1) := by abel
        _ = _ := by rw [h2, add_zero]
    rwa [hz, eq] at h

/-- **The normal form**: run `g` steps of the additive rule `twoNeighbourRule 0 1` a block, with
guarded settings. One number of blocks and one state serve every state whose lowest set cell is
`lo` and which has no set cell beyond `hi` ([RuleSpace] §6). -/
theorem exists_forall_reachesWithSets_twoNeighbourRule {g : ℕ} (hg : 0 < g) {lo hi : ℤ}
    (hlh : lo ≤ hi) :
    ∃ (n : ℕ) (Z : FiniteConfiguration), ∀ y : FiniteConfiguration,
      y lo = 1 → (∀ i, i < lo → y i = 0) → (∀ i, hi < i → y i = 0) →
      ReachesWithSets ((twoNeighbourRule 0 1)^[g]) y n Z := by
  change ∃ (n : ℕ) (Z : FiniteConfiguration), ∀ y : FiniteConfiguration,
      y lo = 1 → (∀ i, i < lo → y i = 0) → (∀ i, hi < i → y i = 0) →
      ReachesWithSets (ghW^[g]) y n Z
  -- the parameters
  obtain ⟨α, g', hodd, hgg⟩ := Nat.exists_eq_two_pow_mul_odd hg.ne'
  set o := Nat.totient g' with ho
  have ho0 : 0 < o := Nat.totient_pos.2 hodd.pos
  set H : ℤ := hi + g - 1 with hH
  have hloH : lo ≤ H := by omega
  set J : ℕ := (H - lo + 1).toNat with hJ
  have hJ1 : 1 ≤ J := by omega
  have hJH : (J : ℤ) = H - lo + 1 := by omega
  set e : ℕ := (H - lo + 3).toNat with he
  have heH : (e : ℤ) = H - lo + 3 := by omega
  set κ := o * e with hκ
  have hκ2 : e ≤ 2 ^ κ := by
    have h1 : e ≤ κ := Nat.le_mul_of_pos_left e ho0
    exact h1.trans Nat.lt_two_pow_self.le
  set k : ℕ → ℕ := fun i => κ + (2 ^ α - 1 - i) * o with hk
  set N : ℕ → ℕ := fun j => 2 ^ (α + k 0 + j * o) with hN
  set L : ℕ → ℕ := fun i => 2 ^ α * (2 ^ k i - 1) with hL
  set r : ℕ := (g - N 0 % g) % g with hr
  have hrg : r < g := Nat.mod_lt _ hg
  have hα : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  -- (P1), (P2)
  have hdvdr : g ∣ r + N 0 := by
    apply Nat.modEq_zero_iff_dvd.1
    have h3 : N 0 % g + (g - N 0 % g) % g ≡ 0 [MOD g] := by
      have hlt := Nat.mod_lt (N 0) hg
      refine (Nat.ModEq.add_left _ (Nat.mod_modEq _ g)).trans ?_
      rw [show N 0 % g + (g - N 0 % g) = g by omega]
      exact Nat.modEq_zero_iff_dvd.2 dvd_rfl
    rw [Nat.add_comm]
    exact (Nat.ModEq.add_right _ (Nat.mod_modEq (N 0) g).symm).trans h3
  obtain ⟨hNmono, hNsucc, hkmono, h2k, hLN, hNbig⟩ :=
    gh_numbers (o := o) hκ2 (by omega) k N L hk hN hL
  have hNdiff : ∀ j, N (j + 1) - N j = 2 ^ (α + k 0 + j * o) * (2 ^ o - 1) := fun j => by
    rw [hNsucc, Nat.mul_sub_one]
  have hdvdN : ∀ j, g ∣ r + N j := by
    intro j
    induction j with
    | zero => exact hdvdr
    | succ j ih =>
      have h1 : g ∣ N (j + 1) - N j := by
        rw [hNdiff, show α + k 0 + j * o = α + (k 0 + j * o) by ring, pow_add, mul_assoc,
          mul_comm (2 ^ (k 0 + j * o)), ← mul_assoc, hgg]
        exact (gh_dvd hodd (dvd_of_eq ho.symm)).mul_right _
      have h2 : N j ≤ N (j + 1) := by
        rw [hNsucc]
        exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
      rw [show r + N (j + 1) = r + N j + (N (j + 1) - N j) by omega]
      exact Nat.dvd_add ih h1
  have hok : ∀ i, o ∣ k i := fun i => by
    simp only [hk, hκ]
    exact Nat.dvd_add (Dvd.intro _ rfl) (Dvd.intro_left _ rfl)
  have hdvdL : ∀ i, g ∣ L i := fun i => by
    have h := gh_dvd (α := α) hodd (e := k i) (ho ▸ hok i)
    rwa [← hgg] at h
  -- the common part
  set m : ℕ → ℤ := fun i => lo - 1 - i with hm
  set E : ℕ → FiniteConfiguration := fun i => Finsupp.single (m i) 1 with hE
  set p : ℕ → ℤ := fun j => lo + j with hp
  set C : ℕ → FiniteConfiguration := fun j =>
    Nat.rec (∑ i ∈ Finset.range (2 ^ α), ghW^[L i] (E i))
      (fun j Cj => ghW^[N (j + 1) - N j] (Cj + Finsupp.single (p j + N j) 1)) j with hC
  have hC0 : C 0 = ∑ i ∈ Finset.range (2 ^ α), ghW^[L i] (E i) := rfl
  have hCs : ∀ j, C (j + 1) = ghW^[N (j + 1) - N j] (C j + Finsupp.single (p j + N j) 1) :=
    fun j => rfl
  clear_value C
  have facts := gh_facts (o := o) hloH heH hκ2 k N L hk hN hL m p hm hp E C hE hC0 hCs
  -- the sweep
  refine ⟨(r + N (J - 1)) / g,
    C (J - 1) + Finsupp.single (p (J - 1) + N (J - 1)) 1, fun y hy1 hy0 hy2 => ?_⟩
  set a := ghW^[r] y with ha
  have halow := gh_low hy0 r
  have ha0 : ∀ i, i < lo → a i = 0 := halow.1
  have ha1 : a lo = 1 := halow.2.trans hy1
  have ha2 : ∀ i, H < i → a i = 0 := fun i hi' =>
    gh_high hy2 r i (by omega)
  set A : ℕ → FiniteConfiguration := fun j => a.filter (fun i => lo + (j : ℤ) ≤ i) with hA
  have hAapp : ∀ j i, A j i = if lo + (j : ℤ) ≤ i then a i else 0 := fun j i => by
    simp only [hA, Finsupp.filter_apply]
  have hA0 : A 0 = a := by
    ext i
    rw [hAapp]
    split_ifs with h
    · rfl
    · exact (ha0 i (by omega)).symm
  have hAJ : A J = 0 := by
    ext i
    rw [hAapp, FunLike.coe_zero, Pi.zero_apply]
    split_ifs with h
    · exact ha2 i (by omega)
    · rfl
  have hLanti : ∀ i i', i' ≤ i → L i ≤ L i' := fun i i' h => by
    simp only [hL]
    exact Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (hkmono _ _ h)) 1)
  have hLlt : ∀ i, i + 1 < 2 ^ α → L (i + 1) < L i := fun i hi => by
    simp only [hL]
    refine Nat.mul_lt_mul_of_pos_left (Nat.sub_lt_sub_right Nat.one_le_two_pow ?_) (by omega)
    refine Nat.pow_lt_pow_right one_lt_two ?_
    simp only [hk]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) ho0) _
  have hsweep : ∀ j, j < J → ReachesWithSets (ghW^[g]) y ((r + N j) / g)
      (ghW^[N j] (A (j + 1)) + C j + Finsupp.single (p j + N j) 1) := by
    intro j
    -- the guarded setting at time `r + N j`
    have key : ∀ j, j < J → ∀ (t : ℕ) (z : FiniteConfiguration), g ∣ t → t < r + N j →
        ReachesWithSets (ghW^[g]) y (t / g) z →
        ghW^[r + N j - t] z = ghW^[N j] (A j) + C j →
        ReachesWithSets (ghW^[g]) y ((r + N j) / g)
          (ghW^[N j] (A (j + 1)) + C j + Finsupp.single (p j + N j) 1) := by
      intro j hj t z ht htlt hreach hz
      obtain ⟨hc1, hc2, -, -⟩ := facts j (by omega)
      have hNj : H - lo + 2 ≤ (N j : ℕ) := by
        have := hNmono j
        have : 1 ≤ 2 ^ α := Nat.one_le_two_pow
        omega
      have hT := hdvdN j
      have hjH : lo + (j : ℤ) ≤ H := by omega
      simp only [hp] at hc2 ⊢
      simp only [hN] at hc2 hNj hT htlt hz ⊢
      exact gh_sweep_set hg hjH hNj ha1 ha2 A hA hc1 hc2 ht hT htlt hreach hz
    induction j with
    | zero =>
      intro hj
      set σ : ℕ → ℕ := fun i => r + N 0 - L i with hσdef
      have hlast := gh_scaffold hg hy1 hy0 L σ m E hm hE (fun _ => rfl) hdvdr hdvdL hLN hLanti
        hLlt (2 ^ α - 1) (by have : 1 ≤ 2 ^ α := Nat.one_le_two_pow; omega)
      rw [show 2 ^ α - 1 + 1 = 2 ^ α by
        have : 1 ≤ 2 ^ α := Nat.one_le_two_pow
        omega] at hlast
      have hσle : ∀ i, i < 2 ^ α → σ i ≤ σ (2 ^ α - 1) := fun i hi => by
        have h1 := hLanti (2 ^ α - 1) i (by omega)
        simp only [hσdef]
        omega
      have hLpos : ∀ i, 0 < L i := fun i => by
        have h1 : 2 ≤ 2 ^ k i := le_trans (by omega) (h2k i)
        simp only [hL]
        exact Nat.mul_pos (by positivity) (by omega)
      have hσlt : σ (2 ^ α - 1) < r + N 0 := by
        have h1 := hLpos (2 ^ α - 1)
        have h2 := hLN (2 ^ α - 1)
        simp only [hσdef]
        omega
      refine key 0 hj _ _ (Nat.dvd_sub hdvdr (hdvdL _)) hσlt hlast ?_
      rw [gh_add, gh_sum, ← Function.iterate_add_apply, Nat.sub_add_cancel hσlt.le, hA0, hC0,
        ha, ← Function.iterate_add_apply, Nat.add_comm (N 0)]
      refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
      rw [← Function.iterate_add_apply]
      congr 2
      have h1 := hσle i (Finset.mem_range.1 hi)
      have h2 := hLN i
      simp only [hσdef] at h1 ⊢
      omega
    | succ j ih =>
      intro hj
      have hle : N j < N (j + 1) := by
        rw [hNsucc]
        exact lt_mul_of_one_lt_right (by positivity) (Nat.one_lt_two_pow ho0.ne')
      refine key (j + 1) hj _ _ (hdvdN j) (by omega) (ih (by omega)) ?_
      have e1 : r + N (j + 1) - (r + N j) = N (j + 1) - N j := by omega
      rw [e1, add_assoc, gh_add, ← hCs, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hle.le]
  have h := hsweep (J - 1) (by omega)
  rw [show J - 1 + 1 = J by omega, hAJ, gh_iterate_zero, zero_add] at h
  exact h

/-- The hypotheses of `exists_forall_reachesWithSets_twoNeighbourRule` hold together: `g = 1` and
the two cells `0` and `1`. -/
theorem exists_forall_reachesWithSets_twoNeighbourRule_nonvacuous :
    ∃ (g : ℕ) (lo hi : ℤ) (y : FiniteConfiguration), 0 < g ∧ lo < hi ∧ y lo = 1 ∧ y hi = 1 ∧
      (∀ i, i < lo → y i = 0) ∧ (∀ i, hi < i → y i = 0) := by
  refine ⟨1, 0, 1, Finsupp.single 0 1 + Finsupp.single 1 1, one_pos, one_pos, ?_, ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [add_apply, gh_single_apply, gh_single_apply]
    decide
  · rw [add_apply, gh_single_apply, gh_single_apply]
    decide
  · rw [add_apply, gh_single_apply, gh_single_apply, ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero]
  · rw [add_apply, gh_single_apply, gh_single_apply, ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero]

/-! ## Two states -/

private theorem gh_exists_low {x : FiniteConfiguration} (hx : x ≠ 0) :
    ∃ l, x l = 1 ∧ ∀ i, i < l → x i = 0 := by
  have hs : x.support.Nonempty := Finsupp.support_nonempty_iff.2 hx
  refine ⟨x.support.min' hs, ?_, fun i hi => ?_⟩
  · have h := Finsupp.mem_support_iff.1 (Finset.min'_mem _ hs)
    revert h
    generalize x (x.support.min' hs) = v
    revert v
    decide
  · by_contra c
    exact absurd (Finset.min'_le _ i (Finsupp.mem_support_iff.2 c)) (not_le.2 hi)

private theorem gh_ne_zero_of_reaches {g : ℕ} {x z : FiniteConfiguration} {k : ℕ} (hx : x ≠ 0)
    (h : ReachesWithSets (ghW^[g]) x k z) : z ≠ 0 := by
  induction k generalizing z with
  | zero =>
    change z = x at h
    rwa [h]
  | succ k ih =>
    obtain ⟨y, hy, hz⟩ := h
    have hy0 := ih hy
    rcases hz with rfl | ⟨i, h0, -, rfl⟩
    · obtain ⟨l, h1, h2⟩ := gh_exists_low hy0
      intro e
      have h3 := (gh_low h2 g).2
      rw [e, h1] at h3
      exact zero_ne_one h3
    · intro e
      have h3 := DFunLike.congr_fun e i
      rw [add_apply, h0, zero_add, gh_single_apply, ite_eq_left rfl] at h3
      exact one_ne_zero h3

/-- **The zero state and a single cell are never brought to one state** by guarded settings, so the
normal form needs its lowest cell. -/
theorem not_exists_reachesWithSets_common_zero_single {g : ℕ} :
    ¬ ∃ k z, ReachesWithSets ((twoNeighbourRule 0 1)^[g]) 0 k z ∧
      ReachesWithSets ((twoNeighbourRule 0 1)^[g]) (Finsupp.single 0 1) k z := by
  change ¬ ∃ k z, ReachesWithSets (ghW^[g]) 0 k z ∧ ReachesWithSets (ghW^[g]) _ k z
  rintro ⟨k, z, h0, h1⟩
  have hz := (reachesWithSets_zero_iff (gh_iterate_zero g)).1 h0
  exact gh_ne_zero_of_reaches (by simp) h1 hz

/-- Guarded settings move the lowest set cell down by one a block. -/
private theorem gh_lower {g : ℕ} {x : FiniteConfiguration} {l : ℤ} (h1 : x l = 1)
    (h0 : ∀ i, i < l → x i = 0) (d : ℕ) :
    ∃ z, ReachesWithSets (ghW^[g]) x d z ∧ z (l - d) = 1 ∧ ∀ i, i < l - d → z i = 0 := by
  induction d with
  | zero => exact ⟨x, rfl, by simpa using h1, by simpa using h0⟩
  | succ d ih =>
    obtain ⟨z, hz, z1, z0⟩ := ih
    have hlow := gh_low z0 g
    have hc : l - ((d + 1 : ℕ) : ℤ) = l - d - 1 := by
      push_cast
      ring
    refine ⟨ghW^[g] z + Finsupp.single (l - d - 1) 1, ⟨z, hz, Or.inr ⟨l - d - 1,
      hlow.1 _ (by omega), Or.inr (by rw [sub_add_cancel, hlow.2, z1]), rfl⟩⟩, ?_, fun i hi => ?_⟩
    · rw [hc, add_apply, hlow.1 _ (by omega), zero_add, gh_single_apply,
        ite_eq_left rfl]
    · rw [hc] at hi
      rw [add_apply, hlow.1 _ (by omega), zero_add, gh_single_apply,
        ite_eq_right (by omega)]

/-- **Any two nonzero states are brought to one state** by guarded settings, at the additive rule
`twoNeighbourRule 0 1` run `g ≥ 1` steps a block ([RuleSpace] §6). -/
theorem exists_reachesWithSets_common_twoNeighbourRule {g : ℕ} (hg : 0 < g)
    {x y : FiniteConfiguration} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ k z, ReachesWithSets ((twoNeighbourRule 0 1)^[g]) x k z ∧
      ReachesWithSets ((twoNeighbourRule 0 1)^[g]) y k z := by
  change ∃ k z, ReachesWithSets (ghW^[g]) x k z ∧ ReachesWithSets (ghW^[g]) y k z
  obtain ⟨lx, x1, x0⟩ := gh_exists_low hx
  obtain ⟨ly, y1, y0⟩ := gh_exists_low hy
  wlog hle : ly ≤ lx generalizing x y lx ly with H
  · obtain ⟨k, z, h1, h2⟩ := H hy hx ly y1 y0 lx x1 x0 (by omega)
    exact ⟨k, z, h2, h1⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = lx - ly := ⟨(lx - ly).toNat, by omega⟩
  obtain ⟨x', hx', x'1, x'0⟩ := gh_lower (g := g) x1 x0 d
  rw [show lx - (d : ℤ) = ly by omega] at x'1 x'0
  set y' := (ghW^[g])^[d] y with hy'
  have hy'low : (∀ i, i < ly → y' i = 0) ∧ y' ly = y ly := by
    rw [hy', ← Function.iterate_mul]
    exact gh_low y0 _
  have y'1 : y' ly = 1 := hy'low.2.trans y1
  have hs : (x'.support ∪ y'.support).Nonempty :=
    ⟨ly, Finset.mem_union_left _ (Finsupp.mem_support_iff.2 (by rw [x'1]; exact one_ne_zero))⟩
  set hi := (x'.support ∪ y'.support).max' hs with hhi
  have hlh : ly ≤ hi := Finset.le_max' _ _
    (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 (by rw [x'1]; exact one_ne_zero)))
  have above : ∀ w : FiniteConfiguration, w.support ⊆ x'.support ∪ y'.support →
      ∀ i, hi < i → w i = 0 := by
    intro w hw i h
    by_contra c
    exact absurd (Finset.le_max' _ i (hw (Finsupp.mem_support_iff.2 c))) (not_le.2 h)
  obtain ⟨n, Z, hZ⟩ := exists_forall_reachesWithSets_twoNeighbourRule hg hlh
  exact ⟨d + n, Z,
    reachesWithSets_add_iff.2 ⟨x', hx',
      hZ x' x'1 x'0 (above x' Finset.subset_union_left)⟩,
    reachesWithSets_add_iff.2 ⟨y', reachesWithSets_iterate _ _ _,
      hZ y' y'1 hy'low.1 (above y' Finset.subset_union_right)⟩⟩

/-- The hypotheses of `exists_reachesWithSets_common_twoNeighbourRule` hold together: two
different single cells. -/
theorem exists_reachesWithSets_common_twoNeighbourRule_nonvacuous :
    ∃ (g : ℕ) (x y : FiniteConfiguration), 0 < g ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
  refine ⟨1, Finsupp.single 0 1, Finsupp.single 1 1, one_pos, by simp, by simp, fun h => ?_⟩
  have h0 := DFunLike.congr_fun h 0
  rw [gh_single_apply, gh_single_apply, ite_eq_left rfl, ite_eq_right one_ne_zero] at h0
  exact one_ne_zero h0

end ECA

module

public import ECA.HitErasure
public import ECA.WolframNumber
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Finsupp
import Mathlib.FieldTheory.Finite.Basic

/-!
# Additive rules with at most two neighbours under rare flips
([RuleSpace] §6 Proposition 6.5)

A rule is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`. For the additive rules with at most two neighbours, at any radius, any
two finite starts are brought to one state, for every `g`.

* `twoNeighbourRule` — the additive rule whose new cell `i` is the sum of the old cells `i - a`
  and `i - b`.
* `exists_reachesWithHits_common_twoNeighbourRule` — the class statement, for every `g ≥ 1`.
* `exists_reachesWithHits_common_translate` — the case of one neighbour, a translation.
* `exists_reachesWithHits_common_of_additive` — the elementary rules `60`, `90`, `102`, `170`,
  `204` and `240`.
* `exists_reachesWithHits_common_of_single` — for an additive map that commutes with translations
  and obeys the squaring identity, the meeting of any two finite starts from the meeting of one
  pair, the single cell left alone for one block and the clear state
  ([RuleSpace] §6 Proposition 6.12).
* `exists_reachesWithHits_common_of_pair` — for an additive map that commutes with translations,
  the meeting of any two finite starts from one pair of set cells: the two cells left alone for
  `w` blocks can be brought to one state with the clear state, for every `w`
  ([RuleSpace] §6 Proposition 6.13).
* `exists_reachesWithHits_common_of_finset` — the same from a finite set of cells, of which some
  two distinct ones serve each `w` ([RuleSpace] §6 Proposition 6.13).
* `exists_reachesWithHits_image_single_of_single` — under the squaring identity, the meeting of
  the single cell and the clear state gives that of the image of the single cell under one block
  and the clear state ([RuleSpace] §6 Proposition 6.12).
* `exists_reachesWithHits_single_two_pow_mul` — under the squaring identity that pair's meeting at
  rate `m` gives it at rate `m * 2 ^ r` ([RuleSpace] §6 Proposition 6.12).

For two neighbours the argument plays the difference of the two runs: after `2 ^ s` steps a single
cell of the difference has two images, `a * 2 ^ s` and `b * 2 ^ s` away, and `2 ^ s` can be taken
arbitrarily large with a fixed residue modulo `g`, so two flips remove one cell.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## Two starts that meet, told by their difference -/

/-- Every two starts with difference `δ` reach a common state in the same number of steps. -/
private def Meets (U : FiniteConfiguration → FiniteConfiguration) (δ : FiniteConfiguration) :
    Prop :=
  ∀ x y, x - y = δ → ∃ k z, ReachesWithHits U x k z ∧ ReachesWithHits U y k z

private theorem meets_zero (U : FiniteConfiguration → FiniteConfiguration) : Meets U 0 := by
  intro x y h
  obtain rfl := sub_eq_zero.1 h
  exact ⟨0, x, rfl, rfl⟩

private theorem exists_split_of_card_le_two {m : FiniteConfiguration} (hm : m.support.card ≤ 2) :
    ∃ m₁ m₂ : FiniteConfiguration, m = m₁ + m₂ ∧ m₁.support.card ≤ 1 ∧ m₂.support.card ≤ 1 := by
  rcases m.support.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · exact ⟨m, 0, (add_zero m).symm, by simp [he], by simp⟩
  · refine ⟨Finsupp.single i (m i), m.erase i, (Finsupp.single_add_erase i m).symm,
      (Finset.card_le_card Finsupp.support_single_subset).trans (by simp), ?_⟩
    rw [Finsupp.support_erase, Finset.card_erase_of_mem hi]
    omega

/-- For an additive `U`, one step with a change of at most two cells of the difference is one step
of each of the two runs with at most one flip. -/
private theorem meets_of_meets_step {U : FiniteConfiguration → FiniteConfiguration}
    (hU : ∀ x y, U (x - y) = U x - U y) {δ m : FiniteConfiguration} (hm : m.support.card ≤ 2)
    (h : Meets U (U δ + m)) : Meets U δ := by
  intro x y hxy
  obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := exists_split_of_card_le_two hm
  have step : ∀ v e : FiniteConfiguration, e.support.card ≤ 1 →
      ReachesWithHits U v 1 (U v + e) := fun v e he =>
    ⟨v, rfl, by rwa [add_sub_cancel_left]⟩
  obtain ⟨k, z, hx, hy⟩ := h (U x + m₁) (U y + -m₂) (by
    rw [← hxy, hU]
    abel)
  refine ⟨1 + k, z, reachesWithHits_add_iff.2 ⟨_, step x m₁ h₁, hx⟩,
    reachesWithHits_add_iff.2 ⟨_, step y (-m₂) (by rwa [Finsupp.support_neg]), hy⟩⟩

private theorem meets_of_meets_iterate {U : FiniteConfiguration → FiniteConfiguration}
    (hU : ∀ x y, U (x - y) = U x - U y) (n : ℕ) {δ : FiniteConfiguration}
    (h : Meets U (U^[n] δ)) : Meets U δ := by
  induction n generalizing δ with
  | zero => exact h
  | succ n ih =>
    refine meets_of_meets_step hU (m := 0) (by simp) ?_
    rw [add_zero]
    exact ih (by rwa [← Function.iterate_succ_apply])

/-! ## The rule with two neighbours -/

/-- The additive rule whose new cell `i` is the sum of the old cells `i - a` and `i - b`. -/
noncomputable def twoNeighbourRule (a b : ℤ) (x : FiniteConfiguration) : FiniteConfiguration :=
  FiniteConfiguration.translate a x + FiniteConfiguration.translate b x

private theorem ah_translate_apply (k i : ℤ) (s : FiniteConfiguration) :
    FiniteConfiguration.translate k s i = s (i - k) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective k) s (i - k)
  rw [sub_add_cancel] at h
  exact h

/-- The new cell `i` of `twoNeighbourRule a b` is the sum of the old cells `i - a` and `i - b`. -/
theorem twoNeighbourRule_apply (a b : ℤ) (x : FiniteConfiguration) (i : ℤ) :
    twoNeighbourRule a b x i = x (i - a) + x (i - b) := by
  rw [twoNeighbourRule, add_apply, ah_translate_apply, ah_translate_apply]

/-- The rule `twoNeighbourRule a b` is additive. -/
theorem twoNeighbourRule_add (a b : ℤ) (x y : FiniteConfiguration) :
    twoNeighbourRule a b (x + y) = twoNeighbourRule a b x + twoNeighbourRule a b y := by
  ext i
  simp only [twoNeighbourRule_apply, add_apply]
  abel

private theorem twoNeighbourRule_sub (a b : ℤ) (x y : FiniteConfiguration) :
    twoNeighbourRule a b (x - y) = twoNeighbourRule a b x - twoNeighbourRule a b y := by
  ext i
  simp only [twoNeighbourRule_apply, sub_apply]
  abel

private theorem twoNeighbourRule_iterate_sub (a b : ℤ) (n : ℕ) (x y : FiniteConfiguration) :
    (twoNeighbourRule a b)^[n] (x - y)
      = (twoNeighbourRule a b)^[n] x - (twoNeighbourRule a b)^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, twoNeighbourRule_sub, ih]

/-- After `2 ^ s` steps each cell is again a sum of two old cells. -/
private theorem twoNeighbourRule_iterate_two_pow (a b : ℤ) (s : ℕ) (q : FiniteConfiguration)
    (i : ℤ) : (twoNeighbourRule a b)^[2 ^ s] q i = q (i - a * 2 ^ s) + q (i - b * 2 ^ s) := by
  induction s generalizing q i with
  | zero => simp [twoNeighbourRule_apply]
  | succ s ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih, ih]
    have e₁ : i - a * 2 ^ s - a * 2 ^ s = i - a * 2 ^ (s + 1) := by ring
    have e₂ : i - b * 2 ^ s - b * 2 ^ s = i - b * 2 ^ (s + 1) := by ring
    have e₃ : i - b * 2 ^ s - a * 2 ^ s = i - a * 2 ^ s - b * 2 ^ s := by ring
    rw [e₁, e₂, e₃, add_assoc, ← add_assoc (q (i - a * 2 ^ s - b * 2 ^ s)),
      CharTwo.add_self_eq_zero, zero_add]

/-- Some `r < g` has `g ∣ 2 ^ s + r` for arbitrarily large `s`. -/
private theorem exists_two_pow_dvd_add {g : ℕ} (hg : 0 < g) :
    ∃ r < g, ∀ e : ℕ, ∃ s, e < 2 ^ s ∧ g ∣ 2 ^ s + r := by
  obtain ⟨v, o, ho, hgo⟩ := Nat.exists_eq_two_pow_mul_odd hg.ne'
  have ho0 : 0 < o := ho.pos
  have hcop : Nat.Coprime 2 o := Nat.coprime_two_left.2 ho
  refine ⟨(g - 2 ^ v % g) % g, Nat.mod_lt _ hg, fun e => ?_⟩
  set s := v + Nat.totient o * (e + 1) with hs
  have hle : e + 1 ≤ s := by
    have : 1 * (e + 1) ≤ Nat.totient o * (e + 1) :=
      Nat.mul_le_mul_right _ (Nat.totient_pos.2 ho0)
    omega
  have hmod : 2 ^ s ≡ 2 ^ v [MOD g] := by
    have h1 : 2 ^ (Nat.totient o * (e + 1)) ≡ 1 [MOD o] := by
      rw [pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop).pow (e + 1)
    have h2 := h1.mul_left' (2 ^ v)
    rwa [mul_one, ← pow_add, ← hgo] at h2
  refine ⟨s, lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right two_pos (by omega)), ?_⟩
  have h3 : 2 ^ v % g + (g - 2 ^ v % g) % g ≡ 0 [MOD g] := by
    have hlt := Nat.mod_lt (2 ^ v) hg
    refine (Nat.ModEq.add_left _ (Nat.mod_modEq _ g)).trans ?_
    rw [show 2 ^ v % g + (g - 2 ^ v % g) = g by omega]
    exact Nat.modEq_zero_iff_dvd.2 dvd_rfl
  exact Nat.modEq_zero_iff_dvd.1
    ((Nat.ModEq.add_right _ (hmod.trans (Nat.mod_modEq _ g).symm)).trans h3)

/-- The difference `W^[e] q` is brought to zero whenever `e` has the right residue. -/
private theorem meets_twoNeighbourRule_iterate (a b : ℤ) {g r : ℕ}
    (hr : ∀ e : ℕ, ∃ s, e < 2 ^ s ∧ g ∣ 2 ^ s + r) (q : FiniteConfiguration) (e : ℕ)
    (he : g ∣ e + r) :
    Meets ((twoNeighbourRule a b)^[g]) ((twoNeighbourRule a b)^[e] q) := by
  induction hn : q.support.card generalizing q e with
  | zero =>
    obtain rfl := Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 hn)
    have h0 : ∀ n, (twoNeighbourRule a b)^[n] 0 = 0 := fun n => by
      simpa using twoNeighbourRule_iterate_sub a b n 0 0
    rw [h0]
    exact meets_zero _
  | succ n ih =>
    set W := twoNeighbourRule a b with hW
    have hadd : ∀ x y, W^[g] (x - y) = W^[g] x - W^[g] y := twoNeighbourRule_iterate_sub a b g
    obtain ⟨c, hc⟩ : q.support.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨s, hes, hs⟩ := hr e
    have hdvd : g ∣ 2 ^ s - e := by
      have := Nat.dvd_sub hs he
      rwa [show 2 ^ s + r - (e + r) = 2 ^ s - e by omega] at this
    obtain ⟨j, hj⟩ := hdvd
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := by
      refine ⟨j - 1, ?_⟩
      rcases j with _ | j
      · rw [mul_zero] at hj
        omega
      · rfl
    refine meets_of_meets_iterate hadd j ?_
    set m : FiniteConfiguration :=
      Finsupp.single (c + a * 2 ^ s) 1 + Finsupp.single (c + b * 2 ^ s) 1 with hm
    have hmc : m.support.card ≤ 2 :=
      (Finset.card_le_card Finsupp.support_add).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add
          ((Finset.card_le_card Finsupp.support_single_subset).trans
            (Finset.card_singleton _).le)
          ((Finset.card_le_card Finsupp.support_single_subset).trans
            (Finset.card_singleton _).le)))
    refine meets_of_meets_step hadd (m := m) hmc ?_
    have hq1 : q c = 1 :=
      (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ (Finsupp.mem_support_iff.1 hc)
    have key : W^[g] ((W^[g])^[j] (W^[e] q)) + m = W^[2 ^ s] (q - Finsupp.single c 1) := by
      have h1 : W^[g] ((W^[g])^[j] (W^[e] q)) = W^[2 ^ s] q := by
        rw [← Function.iterate_succ_apply' (W^[g]), ← Function.iterate_mul,
          ← Function.iterate_add_apply,
          show g * (j + 1) + e = 2 ^ s by omega]
      rw [h1]
      ext i
      have single_shift : ∀ d : ℤ,
          (Finsupp.single (c + d) 1 : FiniteConfiguration) i = Finsupp.single c 1 (i - d) := by
        intro d
        classical
        simp only [Finsupp.single_apply]
        exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)
      simp only [hm, hW, add_apply, twoNeighbourRule_iterate_two_pow, sub_apply, single_shift,
        CharTwo.sub_eq_add]
      abel
    rw [key]
    have herase : q - Finsupp.single c 1 = q.erase c := by
      rw [Finsupp.erase_eq_sub_single, hq1]
    refine ih _ _ hs ?_
    rw [herase, Finsupp.support_erase, Finset.card_erase_of_mem hc, hn]
    omega

/-- **The additive rules with two neighbours under a flip after every `g`-th step**: any two finite
starts are brought to one state, for every `g ≥ 1` and at any two offsets `a`, `b`. -/
theorem exists_reachesWithHits_common_twoNeighbourRule (a b : ℤ) {g : ℕ} (hg : 0 < g)
    (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((twoNeighbourRule a b)^[g]) x k z ∧
      ReachesWithHits ((twoNeighbourRule a b)^[g]) y k z := by
  obtain ⟨r, hrg, hr⟩ := exists_two_pow_dvd_add hg
  have main : Meets ((twoNeighbourRule a b)^[g]) (x - y) := by
    refine meets_of_meets_iterate (twoNeighbourRule_iterate_sub a b g) 1 ?_
    have e : (twoNeighbourRule a b)^[g] (x - y)
        = (twoNeighbourRule a b)^[g - r] ((twoNeighbourRule a b)^[r] (x - y)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrg.le]
    rw [Function.iterate_one, e]
    exact meets_twoNeighbourRule_iterate a b hr _ _ (by rw [Nat.sub_add_cancel hrg.le])
  exact main x y rfl

/-! ## The rule with one neighbour -/

private theorem ah_translate_sub (k : ℤ) (x y : FiniteConfiguration) :
    FiniteConfiguration.translate k (x - y)
      = FiniteConfiguration.translate k x - FiniteConfiguration.translate k y := by
  ext i
  simp only [sub_apply, ah_translate_apply]

private theorem ah_card_translate (k : ℤ) (s : FiniteConfiguration) :
    (FiniteConfiguration.translate k s).support.card = s.support.card := by
  unfold FiniteConfiguration.translate
  rw [Finsupp.mapDomain_support_of_injective (add_left_injective k)]
  exact Finset.card_image_of_injective _ (add_left_injective k)

private theorem ah_iterate_translate_sub (a : ℤ) (g : ℕ) (x y : FiniteConfiguration) :
    (FiniteConfiguration.translate a)^[g] (x - y)
      = (FiniteConfiguration.translate a)^[g] x - (FiniteConfiguration.translate a)^[g] y := by
  induction g generalizing x y with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ah_translate_sub, ih]

private theorem ah_card_iterate_translate (a : ℤ) (g : ℕ) (s : FiniteConfiguration) :
    ((FiniteConfiguration.translate a)^[g] s).support.card = s.support.card := by
  induction g generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, ah_card_translate]

/-- **A translation under a flip after every `g`-th step** brings any two finite starts to one
state, at every `g`. -/
theorem exists_reachesWithHits_common_translate (a : ℤ) (g : ℕ) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((FiniteConfiguration.translate a)^[g]) x k z ∧
      ReachesWithHits ((FiniteConfiguration.translate a)^[g]) y k z := by
  have main : ∀ n (δ : FiniteConfiguration), δ.support.card = n →
      Meets ((FiniteConfiguration.translate a)^[g]) δ := by
    intro n
    induction n with
    | zero =>
      intro δ hδ
      obtain rfl := Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 hδ)
      exact meets_zero _
    | succ n ih =>
      intro δ hδ
      have h1 : ((FiniteConfiguration.translate a)^[g] δ).support.card = n + 1 := by
        rw [ah_card_iterate_translate, hδ]
      obtain ⟨c, hc⟩ : ((FiniteConfiguration.translate a)^[g] δ).support.Nonempty :=
        Finset.card_pos.1 (by omega)
      refine meets_of_meets_step (ah_iterate_translate_sub a g)
        (m := -Finsupp.single c ((FiniteConfiguration.translate a)^[g] δ c)) ?_ (ih _ ?_)
      · rw [Finsupp.support_neg]
        exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
      · rw [← sub_eq_add_neg, ← Finsupp.erase_eq_sub_single, Finsupp.support_erase,
          Finset.card_erase_of_mem hc, h1]
        omega
  exact main _ (x - y) rfl x y rfl

/-! ## The elementary rules -/

private theorem finRule_eq_twoNeighbourRule (f : LocalRule) (hq : f 0 0 0 = 0) (a b : ℤ)
    (h : ∀ x : FiniteConfiguration, ∀ i : ℤ,
      f (x (i - 1)) (x i) (x (i + 1)) = x (i - a) + x (i - b)) :
    finRule f hq = twoNeighbourRule a b := by
  funext x
  ext i
  rw [LocalRule.finRule_apply, twoNeighbourRule_apply, h]

private theorem finRule_eq_translate (f : LocalRule) (hq : f 0 0 0 = 0) (a : ℤ)
    (h : ∀ x : FiniteConfiguration, ∀ i : ℤ, f (x (i - 1)) (x i) (x (i + 1)) = x (i - a)) :
    finRule f hq = FiniteConfiguration.translate a := by
  funext x
  ext i
  rw [LocalRule.finRule_apply, ah_translate_apply, h]

private theorem additive_values : ∀ a b c : ZMod 2,
    LocalRule.ofWolfram 60 a b c = a + b ∧ LocalRule.ofWolfram 90 a b c = a + c ∧
    LocalRule.ofWolfram 102 a b c = b + c ∧ LocalRule.ofWolfram 170 a b c = c ∧
    LocalRule.ofWolfram 204 a b c = b ∧ LocalRule.ofWolfram 240 a b c = a := by
  decide +kernel

/-- **The elementary rules `60`, `90`, `102`, `170`, `204` and `240` under a flip after every
`g`-th step** bring any two finite starts to one state, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_of_additive {n : Fin 256}
    (hn : n ∈ ({60, 90, 102, 170, 204, 240} : Finset (Fin 256)))
    (hq : LocalRule.ofWolfram n 0 0 0 = 0) {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [finRule_eq_twoNeighbourRule _ hq 1 0 fun s i => by
      rw [(additive_values _ _ _).1, sub_zero]]
    exact exists_reachesWithHits_common_twoNeighbourRule 1 0 hg x y
  · rw [finRule_eq_twoNeighbourRule _ hq 1 (-1) fun s i => by
      rw [(additive_values _ _ _).2.1, sub_neg_eq_add]]
    exact exists_reachesWithHits_common_twoNeighbourRule 1 (-1) hg x y
  · rw [finRule_eq_twoNeighbourRule _ hq 0 (-1) fun s i => by
      rw [(additive_values _ _ _).2.2.1, sub_zero, sub_neg_eq_add]]
    exact exists_reachesWithHits_common_twoNeighbourRule 0 (-1) hg x y
  · rw [finRule_eq_translate _ hq (-1) fun s i => by
      rw [(additive_values _ _ _).2.2.2.1, sub_neg_eq_add]]
    exact exists_reachesWithHits_common_translate (-1) g x y
  · rw [finRule_eq_translate _ hq 0 fun s i => by
      rw [(additive_values _ _ _).2.2.2.2.1, sub_zero]]
    exact exists_reachesWithHits_common_translate 0 g x y
  · rw [finRule_eq_translate _ hq 1 fun s i => by
      rw [(additive_values _ _ _).2.2.2.2.2]]
    exact exists_reachesWithHits_common_translate 1 g x y

/-- The hypotheses of `exists_reachesWithHits_common_of_additive` hold together. -/
theorem exists_reachesWithHits_common_of_additive_nonvacuous :
    ∃ (n : Fin 256) (g : ℕ), n ∈ ({60, 90, 102, 170, 204, 240} : Finset (Fin 256)) ∧
      LocalRule.ofWolfram n 0 0 0 = 0 ∧ 0 < g :=
  ⟨90, 1, by decide, by decide +kernel, one_pos⟩

/-! ## Additive maps: the difference of two runs is brought to zero from one pair of starts -/

/-- For an additive `G`, the run from a start shifted by `d` takes the same flips and ends shifted
by `G^[k] d`. -/
private theorem ah_run_shift {G : FiniteConfiguration → FiniteConfiguration}
    (hG : ∀ x y, G (x + y) = G x + G y) {a z : FiniteConfiguration} {k : ℕ}
    (d : FiniteConfiguration) (h : ReachesWithHits G a k z) :
    ReachesWithHits G (a + d) k (z + G^[k] d) := by
  induction k generalizing z with
  | zero =>
    change z = a at h
    subst h
    rfl
  | succ k ih =>
    obtain ⟨y, hy, hc⟩ := h
    refine ⟨y + G^[k] d, ih hy, ?_⟩
    rwa [hG, Function.iterate_succ_apply', add_sub_add_right_eq_sub]

/-- Runs of one pair of starts that meet give a meeting of every pair with the same difference. -/
private theorem ah_meets_of_runs {G : FiniteConfiguration → FiniteConfiguration}
    (hG : ∀ x y, G (x + y) = G x + G y) {a b : FiniteConfiguration}
    (h : ∃ k z, ReachesWithHits G a k z ∧ ReachesWithHits G b k z) : Meets G (a - b) := by
  obtain ⟨k, z, ha, hb⟩ := h
  intro x y hxy
  have ex : a + (y - b) = x := by
    rw [sub_eq_iff_eq_add.1 hxy]
    abel
  have ey : b + (y - b) = y := add_sub_cancel b y
  refine ⟨k, z + G^[k] (y - b), ?_, ?_⟩
  · have := ah_run_shift hG (y - b) ha
    rwa [ex] at this
  · have := ah_run_shift hG (y - b) hb
    rwa [ey] at this

/-- Runs are carried by a map that respects differences and the number of set cells and takes a
step of `G` to a step of `H`. -/
private theorem ah_run_map {G H : FiniteConfiguration → FiniteConfiguration}
    (φ : FiniteConfiguration → FiniteConfiguration) (hsub : ∀ a b, φ (a - b) = φ a - φ b)
    (hcard : ∀ a, (φ a).support.card = a.support.card) (hstep : ∀ a, φ (G a) = H (φ a))
    {x z : FiniteConfiguration} {k : ℕ} (h : ReachesWithHits G x k z) :
    ReachesWithHits H (φ x) k (φ z) := by
  induction k generalizing z with
  | zero => exact congrArg φ h
  | succ k ih =>
    obtain ⟨y, hy, hc⟩ := h
    refine ⟨φ y, ih hy, ?_⟩
    rwa [← hstep, ← hsub, hcard]

/-- The spread of a finite configuration to the even cells. -/
private noncomputable def ah_spread (x : FiniteConfiguration) : FiniteConfiguration :=
  Finsupp.mapDomain (fun i : ℤ => 2 * i) x

private theorem ah_two_mul_injective : Function.Injective (fun i : ℤ => 2 * i) :=
  mul_right_injective₀ two_ne_zero

private theorem ah_spread_sub (x y : FiniteConfiguration) :
    ah_spread (x - y) = ah_spread x - ah_spread y :=
  map_sub (Finsupp.mapDomain.addMonoidHom (fun i : ℤ => 2 * i)) x y

private theorem ah_spread_card (x : FiniteConfiguration) :
    (ah_spread x).support.card = x.support.card := by
  rw [ah_spread, Finsupp.mapDomain_support_of_injective ah_two_mul_injective]
  exact Finset.card_image_of_injective _ ah_two_mul_injective

private theorem ah_spread_zero : ah_spread 0 = 0 := Finsupp.mapDomain_zero

/-- The single cell at `0` is fixed by the spread. -/
private theorem ah_spread_single : ah_spread (Finsupp.single 0 1) = Finsupp.single 0 1 := by
  rw [ah_spread, Finsupp.mapDomain_single, mul_zero]

/-- The squaring identity for an iterate: `n` steps on a state, spread, are `2 * n` steps on the
spread state. -/
private theorem ah_spread_iterate {U : FiniteConfiguration → FiniteConfiguration}
    (hsq : ∀ x, U (U (ah_spread x)) = ah_spread (U x)) (n : ℕ) (x : FiniteConfiguration) :
    ah_spread (U^[n] x) = U^[2 * n] (ah_spread x) := by
  have h : Function.Semiconj ah_spread U (U^[2]) := fun y => (hsq y).symm
  rw [Function.iterate_mul]
  exact (h.iterate_right n).eq x

/-- A run spread to the even cells takes two blocks for each one, the flip spread with it. -/
private theorem ah_run_spread {G : FiniteConfiguration → FiniteConfiguration}
    (hsq : ∀ x, G (G (ah_spread x)) = ah_spread (G x)) {x z : FiniteConfiguration} {k : ℕ}
    (h : ReachesWithHits G x k z) : ReachesWithHits G (ah_spread x) (2 * k) (ah_spread z) := by
  induction k generalizing z with
  | zero => exact congrArg ah_spread h
  | succ k ih =>
    obtain ⟨y, hy, hc⟩ := h
    refine ⟨G (ah_spread y), ⟨ah_spread y, ih hy, by simp⟩, ?_⟩
    rw [hsq, ← ah_spread_sub, ah_spread_card]
    exact hc

/-- The blocks of a map that commutes with translations commute with them. -/
private theorem ah_iterate_translate_comm {U : FiniteConfiguration → FiniteConfiguration}
    (htr : ∀ (a : ℤ) (x : FiniteConfiguration),
      U (FiniteConfiguration.translate a x) = FiniteConfiguration.translate a (U x))
    (g : ℕ) (a : ℤ) (j : ℕ) (v : FiniteConfiguration) :
    (U^[g])^[j] (FiniteConfiguration.translate a v)
      = FiniteConfiguration.translate a ((U^[g])^[j] v) := by
  have h1 : Function.Commute U (FiniteConfiguration.translate a) := htr a
  exact ((h1.iterate_left g).iterate_left j).eq v

/-- A translate of a merged difference is merged. -/
private theorem ah_meets_translate {G : FiniteConfiguration → FiniteConfiguration}
    (hG : ∀ x y, G (x + y) = G x + G y) {a : ℤ}
    (hcomm : ∀ v, G (FiniteConfiguration.translate a v) = FiniteConfiguration.translate a (G v))
    {δ : FiniteConfiguration} (hδ : Meets G δ) :
    Meets G (FiniteConfiguration.translate a δ) := by
  obtain ⟨k, z, h1, h2⟩ := hδ δ 0 (sub_zero _)
  have hstep : ∀ v, FiniteConfiguration.translate a (G v)
      = G (FiniteConfiguration.translate a v) := fun v => (hcomm v).symm
  have h1' := ah_run_map (H := G) _ (ah_translate_sub a) (ah_card_translate a) hstep h1
  have h2' := ah_run_map (H := G) _ (ah_translate_sub a) (ah_card_translate a) hstep h2
  have h0 : FiniteConfiguration.translate a 0 = 0 := Finsupp.mapDomain_zero
  rw [h0] at h2'
  have := ah_meets_of_runs hG ⟨k, _, h1', h2'⟩
  rwa [sub_zero] at this

/-- The differences whose image under every number of blocks is merged are closed under sums. -/
private theorem ah_meets_iterate_add {G : FiniteConfiguration → FiniteConfiguration}
    (hG : ∀ x y, G (x + y) = G x + G y) {δ₁ δ₂ : FiniteConfiguration}
    (ih₁ : ∀ j, Meets G (G^[j] δ₁)) (ih₂ : ∀ j, Meets G (G^[j] δ₂)) (j : ℕ) :
    Meets G (G^[j] (δ₁ + δ₂)) := by
  have hGiadd : ∀ (n : ℕ) x y, G^[n] (x + y) = G^[n] x + G^[n] y := fun n x y =>
    iterate_map_add (AddMonoidHom.mk' G hG) n x y
  intro x y hxy
  obtain ⟨k, z, h1, h2⟩ := ih₁ j (G^[j] δ₁) 0 (sub_zero _)
  have hx : G^[j] δ₁ + (G^[j] δ₂ + y) = x := by
    rw [sub_eq_iff_eq_add.1 hxy, hGiadd, add_assoc]
  have r1 := ah_run_shift hG (G^[j] δ₂ + y) h1
  rw [hx] at r1
  have r2 := ah_run_shift hG y h2
  rw [zero_add] at r2
  have hd : (z + G^[k] (G^[j] δ₂ + y)) - (z + G^[k] y) = G^[k + j] δ₂ := by
    rw [hGiadd, Function.iterate_add_apply]
    abel
  obtain ⟨k', w, s1, s2⟩ := ih₂ (k + j) _ _ hd
  exact ⟨k + k', w, reachesWithHits_add_iff.2 ⟨_, r1, s1⟩,
    reachesWithHits_add_iff.2 ⟨_, r2, s2⟩⟩

/-- **One pair of starts is enough for an additive map**: if `U` is additive (`hadd`), commutes
with translations (`htr`) and obeys the squaring identity, two steps on a state spread to the even
cells being one step, spread (`hsq`), and the run from the single cell `Finsupp.single 0 1` left
alone for one block of `g` steps and the run from the clear state `0` are brought to one state at
rate `g` (`h`), then any two finite starts are ([RuleSpace] §6 Proposition 6.12). -/
theorem exists_reachesWithHits_common_of_single
    (U : FiniteConfiguration → FiniteConfiguration)
    (hadd : ∀ x y, U (x + y) = U x + U y)
    (htr : ∀ (a : ℤ) (x : FiniteConfiguration),
      U (FiniteConfiguration.translate a x) = FiniteConfiguration.translate a (U x))
    (hsq : ∀ x : FiniteConfiguration,
      U (U (Finsupp.mapDomain (fun i : ℤ => 2 * i) x))
        = Finsupp.mapDomain (fun i : ℤ => 2 * i) (U x))
    (g : ℕ)
    (h : ∃ k z, ReachesWithHits (U^[g]) (U^[g] (Finsupp.single 0 1)) k z ∧
      ReachesWithHits (U^[g]) 0 k z)
    (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits (U^[g]) x k z ∧ ReachesWithHits (U^[g]) y k z := by
  set G := U^[g] with hG
  set e : FiniteConfiguration := Finsupp.single 0 1 with he
  have hGadd : ∀ x y, G (x + y) = G x + G y := fun x y =>
    iterate_map_add (AddMonoidHom.mk' U hadd) g x y
  have hGsub : ∀ x y, G (x - y) = G x - G y := fun x y => map_sub (AddMonoidHom.mk' G hGadd) x y
  have hGiadd : ∀ (n : ℕ) x y, G^[n] (x + y) = G^[n] x + G^[n] y := fun n x y =>
    iterate_map_add (AddMonoidHom.mk' G hGadd) n x y
  have hspread : ∀ n v, ah_spread (G^[n] v) = G^[2 * n] (ah_spread v) := by
    have h1 : ∀ v, G (G (ah_spread v)) = ah_spread (G v) := fun v => by
      have := ah_spread_iterate (U := U) hsq g v
      rw [this, two_mul, Function.iterate_add_apply]
    exact ah_spread_iterate h1
  have hsqG : ∀ v, G (G (ah_spread v)) = ah_spread (G v) := fun v => by
    simpa [Function.iterate_succ_apply] using (hspread 1 v).symm
  have htwo : ∀ r, Meets G (G^[2 ^ r] e) := by
    intro r
    induction r with
    | zero =>
      have := ah_meets_of_runs hGadd h
      rwa [sub_zero] at this
    | succ r ih =>
      obtain ⟨k, z, h1, h2⟩ := ih (G^[2 ^ r] e) 0 (sub_zero _)
      have h2' := ah_run_spread hsqG h2
      rw [ah_spread_zero] at h2'
      have := ah_meets_of_runs hGadd ⟨2 * k, ah_spread z, ah_run_spread hsqG h1, h2'⟩
      rwa [sub_zero, hspread, he, ah_spread_single, ← he, ← pow_succ'] at this
  have hsingle : ∀ j, Meets G (G^[j] e) := by
    intro j
    refine meets_of_meets_iterate hGsub (2 ^ j - j) ?_
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel Nat.lt_two_pow_self.le]
    exact htwo j
  have hcomm : ∀ (a : ℤ) (j : ℕ) v,
      G^[j] (FiniteConfiguration.translate a v) = FiniteConfiguration.translate a (G^[j] v) :=
    ah_iterate_translate_comm htr g
  have htrans : ∀ (a : ℤ) (δ : FiniteConfiguration), Meets G δ →
      Meets G (FiniteConfiguration.translate a δ) := fun a _ hδ =>
    ah_meets_translate hGadd (fun v => hcomm a 1 v) hδ
  have all : ∀ δ : FiniteConfiguration, ∀ j, Meets G (G^[j] δ) := by
    intro δ
    induction δ using Finsupp.induction_linear with
    | zero =>
      intro j
      rw [show G^[j] 0 = 0 from iterate_map_zero (AddMonoidHom.mk' G hGadd) j]
      exact meets_zero _
    | single a b =>
      intro j
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) b with rfl | rfl
      · rw [Finsupp.single_zero,
          show G^[j] 0 = 0 from iterate_map_zero (AddMonoidHom.mk' G hGadd) j]
        exact meets_zero _
      · have ea : (Finsupp.single a 1 : FiniteConfiguration)
            = FiniteConfiguration.translate a e := by
          rw [he, FiniteConfiguration.translate, Finsupp.mapDomain_single, zero_add]
        rw [ea, hcomm]
        exact htrans a _ (hsingle j)
    | add δ₁ δ₂ ih₁ ih₂ => exact ah_meets_iterate_add hGadd ih₁ ih₂
  exact all (x - y) 0 x y rfl

/-! ## Additive maps: the same from pairs of set cells that serve every wait -/

/-- Over `ZMod 2` the middle state of two sums cancels. -/
private theorem ah_add_add_add_cancel (a b c : FiniteConfiguration) :
    (a + b) + (b + c) = a + c := by
  rw [add_assoc, ← add_assoc b, ZModModule.add_self, zero_add]

/-- The set cells `j` and `j + m * d` make a difference in a class closed under sums that holds
every pair of set cells `d` apart. -/
private theorem ah_periodic_pairs {Z : FiniteConfiguration → Prop} (h0 : Z 0)
    (hadd : ∀ δ₁ δ₂, Z δ₁ → Z δ₂ → Z (δ₁ + δ₂)) {d : ℤ}
    (hd : ∀ j : ℤ, Z (Finsupp.single j 1 + Finsupp.single (j + d) 1)) (j m : ℤ) :
    Z (Finsupp.single (j + m * d) 1 + Finsupp.single j 1) := by
  induction m using Int.induction_on with
  | zero => rwa [zero_mul, add_zero, ZModModule.add_self]
  | succ n ih =>
    have h := hadd _ _ (hd (j + n * d)) ih
    rw [show j + n * d + d = j + (n + 1) * d by ring, add_comm (Finsupp.single (j + n * d) 1),
      ah_add_add_add_cancel] at h
    exact h
  | pred n ih =>
    have h := hadd _ _ (hd (j + (-(n : ℤ) - 1) * d)) ih
    rw [show j + (-(n : ℤ) - 1) * d + d = j + -(n : ℤ) * d by ring, ah_add_add_add_cancel] at h
    exact h

/-- **One pair of set cells that serves every wait**: if `U` is additive (`hadd`), commutes with
translations (`htr`), and for every `w` the run from the two distinct set cells `e` and `e'`
(`hne`) left alone for `w` blocks of `g` steps and the run from the clear state `0` are brought to
one state at rate `g` (`h`), then any two finite starts are ([RuleSpace] §6 Proposition 6.13).
Nothing bounds the number of blocks, and no map or rate is shown to have such a pair beyond the one
of `exists_reachesWithHits_common_of_finset_nonvacuous`. -/
theorem exists_reachesWithHits_common_of_pair
    (U : FiniteConfiguration → FiniteConfiguration)
    (hadd : ∀ x y, U (x + y) = U x + U y)
    (htr : ∀ (a : ℤ) (x : FiniteConfiguration),
      U (FiniteConfiguration.translate a x) = FiniteConfiguration.translate a (U x))
    (g : ℕ) {e e' : ℤ} (hne : e ≠ e')
    (h : ∀ w : ℕ, ∃ k z,
      ReachesWithHits (U^[g]) ((U^[g])^[w] (Finsupp.single e 1 + Finsupp.single e' 1)) k z ∧
      ReachesWithHits (U^[g]) 0 k z)
    (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits (U^[g]) x k z ∧ ReachesWithHits (U^[g]) y k z := by
  set G := U^[g] with hG
  set b : FiniteConfiguration := Finsupp.single e 1 + Finsupp.single e' 1 with hb
  set c : FiniteConfiguration := Finsupp.single 0 1 with hc
  have hGadd : ∀ x y, G (x + y) = G x + G y := fun x y =>
    iterate_map_add (AddMonoidHom.mk' U hadd) g x y
  have hGsub : ∀ x y, G (x - y) = G x - G y := fun x y => map_sub (AddMonoidHom.mk' G hGadd) x y
  have hGiadd : ∀ (n : ℕ) x y, G^[n] (x + y) = G^[n] x + G^[n] y := fun n x y =>
    iterate_map_add (AddMonoidHom.mk' G hGadd) n x y
  have hGizero : ∀ n : ℕ, G^[n] 0 = 0 := fun n => iterate_map_zero (AddMonoidHom.mk' G hGadd) n
  -- the differences whose image under every number of blocks is merged
  set Z : FiniteConfiguration → Prop := fun δ => ∀ n, Meets G (G^[n] δ) with hZ
  have Zzero : Z 0 := fun n => by
    rw [hGizero]
    exact meets_zero _
  have Zadd : ∀ δ₁ δ₂, Z δ₁ → Z δ₂ → Z (δ₁ + δ₂) := fun δ₁ δ₂ h₁ h₂ =>
    ah_meets_iterate_add hGadd h₁ h₂
  have Zrefl : ∀ (i : ℕ) δ, Z (G^[i] δ) → Z δ := by
    intro i δ hδ n
    refine meets_of_meets_iterate hGsub i ?_
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact hδ n
  have Zmap : ∀ (i : ℕ) δ, Z δ → Z (G^[i] δ) := by
    intro i δ hδ n
    rw [← Function.iterate_add_apply]
    exact hδ (n + i)
  have Ztrans : ∀ (a : ℤ) δ, Z δ → Z (FiniteConfiguration.translate a δ) := by
    intro a δ hδ n
    rw [hG, ah_iterate_translate_comm htr, ← hG]
    exact ah_meets_translate hGadd (fun v => ah_iterate_translate_comm htr g a 1 v) (hδ n)
  have Zb : Z b := fun w => by
    have := ah_meets_of_runs hGadd (h w)
    rwa [sub_zero] at this
  -- every two set cells `e' - e` apart
  have Zgap : ∀ j : ℤ, Z (Finsupp.single j 1 + Finsupp.single (j + (e' - e)) 1) := by
    intro j
    have h1 := Ztrans (j - e) b Zb
    rwa [hb, FiniteConfiguration.translate, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, add_sub_cancel, show e' + (j - e) = j + (e' - e) by ring] at h1
  -- each state differs by a merged one from its reduction to a window
  set d : ℤ := e' - e with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set σ : FiniteConfiguration → FiniteConfiguration :=
    Finsupp.mapDomain (fun i : ℤ => i % d) with hσ
  have Zσ : ∀ δ, Z (δ + σ δ) := by
    intro δ
    induction δ using Finsupp.induction_linear with
    | zero => simpa [hσ] using Zzero
    | add δ₁ δ₂ ih₁ ih₂ =>
      have := Zadd _ _ ih₁ ih₂
      rwa [show δ₁ + σ δ₁ + (δ₂ + σ δ₂) = δ₁ + δ₂ + σ (δ₁ + δ₂) by
        simp only [hσ, Finsupp.mapDomain_add]
        abel] at this
    | single a v =>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) v with rfl | rfl
      · simpa [hσ] using Zzero
      · have := ah_periodic_pairs Zzero Zadd Zgap (a % d) (a / d)
        simp only [hσ, Finsupp.mapDomain_single]
        rwa [Int.emod_add_ediv_mul] at this
  have hwindow : ∀ δ, σ δ ∈ (Finset.Ico 0 |d|).finsupp (fun _ => Finset.univ) := by
    intro δ
    refine Finset.mem_finsupp_iff.2 ⟨fun i hi => ?_, fun _ _ => Finset.mem_univ _⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hi)
    exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hd0, Int.emod_lt_abs _ hd0⟩
  -- two block images of the single cell have one reduction
  obtain ⟨i, p, hp, hrep⟩ : ∃ i p : ℕ, 0 < p ∧ σ (G^[i] c) = σ (G^[i + p] c) := by
    obtain ⟨i₁, i₂, hlt, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := fun i : ℕ => σ (G^[i] c))
      (t := ↑((Finset.Ico 0 |d|).finsupp (fun _ => (Finset.univ : Finset (ZMod 2)))))
      (fun i => hwindow _) (Finset.finite_toSet _)
    refine ⟨i₁, i₂ - i₁, by omega, ?_⟩
    rwa [show i₁ + (i₂ - i₁) = i₂ by omega]
  have Zp : Z (G^[p] c + c) := by
    refine Zrefl i _ ?_
    have h1 := Zadd _ _ (Zσ (G^[i + p] c)) (Zσ (G^[i] c))
    rw [← hrep, add_add_add_comm, ZModModule.add_self, add_zero] at h1
    rwa [hGiadd, ← Function.iterate_add_apply]
  have Zmul : ∀ n : ℕ, Z (G^[(n + 1) * p] c + c) := by
    intro n
    induction n with
    | zero => rwa [zero_add, one_mul]
    | succ n ih =>
      have h1 := Zadd _ _ (Zmap p _ ih) Zp
      rwa [hGiadd, ← Function.iterate_add_apply, ah_add_add_add_cancel,
        show p + (n + 1) * p = (n + 1 + 1) * p by ring] at h1
  have Zc : Z c := by
    intro w
    obtain ⟨N, hN⟩ : ∃ N, (w + 1) * p = N + 1 := ⟨(w + 1) * p - 1, by
      have : 0 < (w + 1) * p := Nat.mul_pos (Nat.succ_pos w) hp
      omega⟩
    have hwN : w ≤ N := by
      have := Nat.le_mul_of_pos_right (w + 1) hp
      omega
    have h1 := Zmul w 0
    rw [Function.iterate_zero_apply, hN, Function.iterate_succ_apply'] at h1
    have h2 : Meets G (G^[N] c) := meets_of_meets_step hGsub (m := c)
      ((Finset.card_le_card Finsupp.support_single_subset).trans (by simp)) h1
    refine meets_of_meets_iterate hGsub (N - w) ?_
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hwN]
  have all : ∀ δ, Z δ := by
    intro δ
    induction δ using Finsupp.induction_linear with
    | zero => exact Zzero
    | add δ₁ δ₂ ih₁ ih₂ => exact Zadd _ _ ih₁ ih₂
    | single a v =>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) v with rfl | rfl
      · rw [Finsupp.single_zero]
        exact Zzero
      · have := Ztrans a c Zc
        rwa [hc, FiniteConfiguration.translate, Finsupp.mapDomain_single, zero_add] at this
  exact all (x - y) 0 x y rfl

/-- **A finite set of cells that serves every wait**: if `U` is additive (`hadd`), commutes with
translations (`htr`), and for every `w` there are two distinct cells `e`, `e'` of the finite set
`P` such that the run from the two set cells left alone for `w` blocks of `g` steps and the run
from the clear state `0` are brought to one state at rate `g` (`h`), then any two finite starts
are ([RuleSpace] §6 Proposition 6.13). Nothing bounds the number of blocks, and no map or rate is
shown to have such a set beyond the one of
`exists_reachesWithHits_common_of_finset_nonvacuous`. -/
theorem exists_reachesWithHits_common_of_finset
    (U : FiniteConfiguration → FiniteConfiguration)
    (hadd : ∀ x y, U (x + y) = U x + U y)
    (htr : ∀ (a : ℤ) (x : FiniteConfiguration),
      U (FiniteConfiguration.translate a x) = FiniteConfiguration.translate a (U x))
    (g : ℕ) (P : Finset ℤ)
    (h : ∀ w : ℕ, ∃ e ∈ P, ∃ e' ∈ P, e ≠ e' ∧ ∃ k z,
      ReachesWithHits (U^[g]) ((U^[g])^[w] (Finsupp.single e 1 + Finsupp.single e' 1)) k z ∧
      ReachesWithHits (U^[g]) 0 k z)
    (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits (U^[g]) x k z ∧ ReachesWithHits (U^[g]) y k z := by
  choose e he e' he' hne hrun using h
  -- one pair serves infinitely many waits
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber
    (fun w => (⟨(e w, e' w), Finset.mk_mem_product (he w) (he' w)⟩ : ↥(P ×ˢ P)))
  have hfib := Set.infinite_coe_iff.1 hq
  have hpair : ∀ w, (⟨(e w, e' w), Finset.mk_mem_product (he w) (he' w)⟩ : ↥(P ×ˢ P)) = q →
      e w = q.val.1 ∧ e' w = q.val.2 := by
    rintro w rfl
    exact ⟨rfl, rfl⟩
  obtain ⟨w₀, hw₀⟩ := hfib.nonempty
  have hq12 : q.val.1 ≠ q.val.2 := by
    rw [← (hpair w₀ hw₀).1, ← (hpair w₀ hw₀).2]
    exact hne w₀
  refine exists_reachesWithHits_common_of_pair U hadd htr g hq12 (fun w => ?_) x y
  obtain ⟨w', hw', hlt⟩ := hfib.exists_gt w
  obtain ⟨k, z, h1, h2⟩ := hrun w'
  rw [(hpair w' hw').1, (hpair w' hw').2] at h1
  have h0 : (U^[g]) 0 = 0 :=
    iterate_map_zero (AddMonoidHom.mk' U hadd) g
  -- the first run waits `w' - w` blocks with no flip, and the clear state stays clear
  refine ⟨(w' - w) + k, z, reachesWithHits_add_iff.2 ⟨_, reachesWithHits_iterate _ _ _, ?_⟩,
    reachesWithHits_add_iff.2 ⟨_, reachesWithHits_iterate _ _ _, ?_⟩⟩
  · rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
  · rwa [Function.iterate_fixed h0]

/-! ## A rate reduces to its odd part -/

/-- A run of `k + 1` blocks spreads to `2 * k + 1` blocks from the image of the spread start: the
first block of the spread run flips nothing. -/
private theorem ah_run_spread_image {G : FiniteConfiguration → FiniteConfiguration}
    (hsq : ∀ x, G (G (ah_spread x)) = ah_spread (G x)) {x z : FiniteConfiguration} {k : ℕ}
    (h : ReachesWithHits G x (k + 1) z) :
    ReachesWithHits G (G (ah_spread x)) (2 * k + 1) (ah_spread z) := by
  induction k generalizing z with
  | zero =>
    obtain ⟨y, hy, hc⟩ := h
    change y = x at hy
    subst hy
    refine ⟨G (ah_spread y), rfl, ?_⟩
    rw [hsq, ← ah_spread_sub, ah_spread_card]
    exact hc
  | succ k ih =>
    obtain ⟨y, hy, hc⟩ := h
    refine ⟨G (ah_spread y), ⟨ah_spread y, ih hy, by simp⟩, ?_⟩
    rw [hsq, ← ah_spread_sub, ah_spread_card]
    exact hc

/-- **The single cell in place of its image**: if `U` fixes the clear state (`h0`) and obeys the
squaring identity, two steps on a state spread to the even cells being one step, spread (`hsq`),
and the runs from the single cell `Finsupp.single 0 1` and from the clear state `0` are brought to
one state at rate `g` (`h`), then so are the runs from the image of the single cell under one block
and from the clear state ([RuleSpace] §6 Proposition 6.12). -/
theorem exists_reachesWithHits_image_single_of_single
    (U : FiniteConfiguration → FiniteConfiguration) (h0 : U 0 = 0)
    (hsq : ∀ x : FiniteConfiguration,
      U (U (Finsupp.mapDomain (fun i : ℤ => 2 * i) x))
        = Finsupp.mapDomain (fun i : ℤ => 2 * i) (U x))
    (g : ℕ)
    (h : ∃ k z, ReachesWithHits (U^[g]) (Finsupp.single 0 1) k z ∧
      ReachesWithHits (U^[g]) 0 k z) :
    ∃ k z, ReachesWithHits (U^[g]) (U^[g] (Finsupp.single 0 1)) k z ∧
      ReachesWithHits (U^[g]) 0 k z := by
  obtain ⟨k, z, h1, h2⟩ := h
  cases k with
  | zero =>
    change z = Finsupp.single 0 1 at h1
    change z = 0 at h2
    exact absurd (h1.symm.trans h2) (Finsupp.single_ne_zero.2 one_ne_zero)
  | succ k =>
    have hsqG : ∀ v, U^[g] (U^[g] (ah_spread v)) = ah_spread (U^[g] v) := fun v => by
      rw [ah_spread_iterate (U := U) hsq, two_mul, Function.iterate_add_apply]
    have h1' := ah_run_spread_image hsqG h1
    have h2' := ah_run_spread_image hsqG h2
    rw [ah_spread_single] at h1'
    rw [ah_spread_zero, Function.iterate_fixed h0] at h2'
    exact ⟨_, _, h1', h2'⟩

/-- **A rate reduces to its odd part**: if `U` obeys the squaring identity, two steps on a state
spread to the even cells being one step, spread (`hsq`), and the run from the single cell
`Finsupp.single 0 1` left alone for one block of `m` steps and the run from the clear state `0`
are brought to one state at rate `m` (`h`), then they are at rate `m * 2 ^ r`
([RuleSpace] §6 Proposition 6.12). -/
theorem exists_reachesWithHits_single_two_pow_mul
    (U : FiniteConfiguration → FiniteConfiguration)
    (hsq : ∀ x : FiniteConfiguration,
      U (U (Finsupp.mapDomain (fun i : ℤ => 2 * i) x))
        = Finsupp.mapDomain (fun i : ℤ => 2 * i) (U x))
    (m r : ℕ)
    (h : ∃ k z, ReachesWithHits (U^[m]) (U^[m] (Finsupp.single 0 1)) k z ∧
      ReachesWithHits (U^[m]) 0 k z) :
    ∃ k z, ReachesWithHits (U^[m * 2 ^ r]) (U^[m * 2 ^ r] (Finsupp.single 0 1)) k z ∧
      ReachesWithHits (U^[m * 2 ^ r]) 0 k z := by
  obtain ⟨k, z, h1, h2⟩ := h
  have hstep : ∀ (r : ℕ) v, ah_spread^[r] (U^[m] v) = U^[m * 2 ^ r] (ah_spread^[r] v) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro v
      rw [Function.iterate_succ_apply', ih, ah_spread_iterate (U := U) hsq,
        ← Function.iterate_succ_apply' ah_spread,
        show m * 2 ^ (r + 1) = 2 * (m * 2 ^ r) by ring]
  have hsub : ∀ (r : ℕ) a b, ah_spread^[r] (a - b) = ah_spread^[r] a - ah_spread^[r] b := by
    intro r a b
    induction r with
    | zero => rfl
    | succ r ih => simp only [Function.iterate_succ_apply', ih, ah_spread_sub]
  have hcard : ∀ (r : ℕ) a, (ah_spread^[r] a).support.card = a.support.card := by
    intro r a
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ah_spread_card, ih]
  have h1' := ah_run_map (H := U^[m * 2 ^ r]) _ (hsub r) (hcard r) (hstep r) h1
  have h2' := ah_run_map (H := U^[m * 2 ^ r]) _ (hsub r) (hcard r) (hstep r) h2
  rw [hstep, Function.iterate_fixed ah_spread_single] at h1'
  rw [Function.iterate_fixed ah_spread_zero] at h2'
  exact ⟨k, _, h1', h2'⟩

end ECA

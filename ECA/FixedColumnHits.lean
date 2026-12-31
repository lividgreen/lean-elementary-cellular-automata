module

public import Batteries.Tactic.OpenPrivate
public import ECA.BlockCount
public import ECA.CheckerboardFront
public import ECA.EndsDetermine
public import ECA.ForcingTables
public import ECA.SeededHits
import all ECA.PatchHits

/-!
# Two starts brought to one state under rare flips, by columns that stay in place
([RuleSpace] §6)

A rule is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`. Read in a frame that moves by one cell a step, some rules have columns
that stay, or that depend only on columns on one side; a few flips then fix the two runs column by
column.

* `exists_reachesWithHits_parity_of_fixedColumns` — at the rules with `f 0 b c = c` and
  `f 1 1 0 = 0`, every state is brought to a nonzero state of one column parity, the parity being
  chosen.
* `exists_reachesWithHits_common_of_fixedColumns` — with `f 1 0 0 = 1` also, any two starts are
  brought to one state: rules `26`, `58`, `154` and `186`.
* `exists_forall_reachesWithHits_zero_f74` — rule `74` clears every finite state.
* `exists_reachesWithHits_common_f246`, `exists_reachesWithHits_common_f230` — rules `246` and
  `230`.
* `exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn` — by number, with the rules of
  `exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded` and the mirror images of the above;
  there are `111` of them (`card_common_rules_of_mem_or_fixedColumn`).
-/

open private ph_update_apply ph_flip ph_pad from ECA.PatchHits

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

private theorem fc_zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private theorem fc_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := (fc_zmod2 a).resolve_left h

/-! ## Frames that move by one cell a step -/

/-- One step of the rule, followed by a shift by `d`. -/
private noncomputable def fcStep (f : LocalRule) (hq : f 0 0 0 = 0) (d : ℤ)
    (w : FiniteConfiguration) : FiniteConfiguration :=
  FiniteConfiguration.translate d (finRule f hq w)

private theorem fc_translate_apply (k i : ℤ) (s : FiniteConfiguration) :
    FiniteConfiguration.translate k s i = s (i - k) := by
  have h := Finsupp.mapDomain_apply_of_injective
    (f := fun j : ℤ => j + k) (fun _ _ e => add_right_cancel e) s (i - k)
  rwa [sub_add_cancel] at h

private theorem fc_step_apply (f : LocalRule) (hq : f 0 0 0 = 0) (d : ℤ)
    (w : FiniteConfiguration) (j : ℤ) :
    fcStep f hq d w j = f (w (j - d - 1)) (w (j - d)) (w (j - d + 1)) := by
  rw [fcStep, fc_translate_apply, finRule_apply]

private theorem fc_left_apply (f : LocalRule) (hq : f 0 0 0 = 0) (w : FiniteConfiguration)
    (j : ℤ) : fcStep f hq 1 w j = f (w (j - 2)) (w (j - 1)) (w j) := by
  rw [fc_step_apply, show j - 1 - 1 = j - 2 by ring, sub_add_cancel]

private theorem fc_right_apply (f : LocalRule) (hq : f 0 0 0 = 0) (w : FiniteConfiguration)
    (j : ℤ) : fcStep f hq (-1) w j = f (w j) (w (j + 1)) (w (j + 2)) := by
  rw [fc_step_apply, show j - -1 - 1 = j by ring, show j - -1 = j + 1 by ring,
    show j + 1 + 1 = j + 2 by ring]

private theorem fc_translate_translate (a b : ℤ) (s : FiniteConfiguration) :
    FiniteConfiguration.translate a (FiniteConfiguration.translate b s)
      = FiniteConfiguration.translate (a + b) s := by
  ext x
  rw [fc_translate_apply, fc_translate_apply, fc_translate_apply, sub_sub]

private theorem fc_translate_zero (s : FiniteConfiguration) :
    FiniteConfiguration.translate 0 s = s := by
  ext x
  rw [fc_translate_apply, sub_zero]

private theorem fc_translate_iterate (f : LocalRule) (hq : f 0 0 0 = 0) (a : ℤ)
    (s : FiniteConfiguration) (n : ℕ) :
    (finRule f hq)^[n] (FiniteConfiguration.translate a s)
      = FiniteConfiguration.translate a ((finRule f hq)^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      LocalRule.finRule_translate]

private theorem fc_step_iterate (f : LocalRule) (hq : f 0 0 0 = 0) (d : ℤ)
    (w : FiniteConfiguration) (n : ℕ) :
    (fcStep f hq d)^[n] w = FiniteConfiguration.translate (n * d) ((finRule f hq)^[n] w) := by
  induction n with
  | zero => simp [fc_translate_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fcStep,
      LocalRule.finRule_translate, fc_translate_translate,
      show d + (n : ℤ) * d = ((n + 1 : ℕ) : ℤ) * d by push_cast; ring]

private theorem fc_translate_card (a : ℤ) (s : FiniteConfiguration) :
    (FiniteConfiguration.translate a s).support.card = s.support.card := by
  unfold FiniteConfiguration.translate
  have inj : Function.Injective fun j : ℤ => j + a := fun _ _ e => add_right_cancel e
  rw [Finsupp.mapDomain_support_of_injective inj]
  exact Finset.card_image_of_injective _ inj

/-- A run in a moving frame is a run on the line, read with the shift of its length. -/
private theorem fc_unframe (f : LocalRule) (hq : f 0 0 0 = 0) (d : ℤ) (g : ℕ)
    {x y : FiniteConfiguration} {k : ℕ} (h : ReachesWithHits ((fcStep f hq d)^[g]) x k y) :
    ReachesWithHits ((finRule f hq)^[g]) x k
      (FiniteConfiguration.translate (-((k * g : ℕ) * d)) y) := by
  induction k generalizing y with
  | zero =>
    change y = x at h
    subst h
    change _ = y
    rw [Nat.zero_mul, Nat.cast_zero, zero_mul, neg_zero, fc_translate_zero]
  | succ k ih =>
    obtain ⟨z, hz, hc⟩ := h
    refine ⟨_, ih hz, ?_⟩
    have e : (finRule f hq)^[g] (FiniteConfiguration.translate (-((k * g : ℕ) * d)) z)
        = FiniteConfiguration.translate (-(((k + 1) * g : ℕ) * d)) ((fcStep f hq d)^[g] z) := by
      rw [fc_translate_iterate, fc_step_iterate, fc_translate_translate]
      congr 2
      push_cast; ring
    have s : ∀ a b : FiniteConfiguration, ∀ c : ℤ,
        FiniteConfiguration.translate c a - FiniteConfiguration.translate c b
          = FiniteConfiguration.translate c (a - b) := by
      intro a b c
      ext x
      rw [sub_apply, fc_translate_apply, fc_translate_apply, fc_translate_apply,
        sub_apply]
    rw [e, s, fc_translate_card]
    exact hc

private theorem fc_common_unframe (f : LocalRule) (hq : f 0 0 0 = 0) (d : ℤ) (g : ℕ)
    {x y : FiniteConfiguration}
    (h : ∃ k z, ReachesWithHits ((fcStep f hq d)^[g]) x k z ∧
      ReachesWithHits ((fcStep f hq d)^[g]) y k z) :
    ∃ k z, ReachesWithHits ((finRule f hq)^[g]) x k z ∧
      ReachesWithHits ((finRule f hq)^[g]) y k z := by
  obtain ⟨k, z, a, b⟩ := h
  exact ⟨k, _, fc_unframe f hq d g a, fc_unframe f hq d g b⟩

private theorem fc_step_zero (f : LocalRule) (hq : f 0 0 0 = 0) (d : ℤ) :
    fcStep f hq d 0 = 0 := by
  ext j
  rw [fc_step_apply]
  simpa using hq

private theorem fc_pow_zero (f : LocalRule) (hq : f 0 0 0 = 0) (d : ℤ) (n : ℕ) :
    (fcStep f hq d)^[n] 0 = 0 :=
  Function.iterate_fixed (fc_step_zero f hq d) n

private theorem fc_iterate_keep {α : Type*} {F : α → α} {P : α → Prop} (h : ∀ a, P a → P (F a))
    {a : α} (ha : P a) (n : ℕ) : P (F^[n] a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

/-! ## The rules whose first columns are fixed -/

/-- The first set column. -/
private def FCFirst (a : ℤ) (w : FiniteConfiguration) : Prop := w a = 1 ∧ ∀ j < a, w j = 0

private theorem fc_first_exists {w : FiniteConfiguration} (h : w ≠ 0) : ∃ a, FCFirst a w := by
  have ne : w.support.Nonempty := Finsupp.support_nonempty_iff.2 h
  refine ⟨w.support.min' ne,
    fc_eq_one (Finsupp.mem_support_iff.1 (Finset.min'_mem _ ne)), fun j hj => ?_⟩
  by_contra c
  exact absurd (Finset.min'_le _ j (Finsupp.mem_support_iff.2 c)) (not_le.2 hj)

private theorem fc_first_ne {a : ℤ} {w : FiniteConfiguration} (h : FCFirst a w) : w ≠ 0 := by
  intro e
  have := h.1
  rw [e] at this
  exact zero_ne_one this

private theorem fc_keep {f : LocalRule} {hq : f 0 0 0 = 0} (h0 : ∀ b c, f 0 b c = c)
    {w : FiniteConfiguration} {j : ℤ} (h : w (j - 2) = 0) : fcStep f hq 1 w j = w j := by
  rw [fc_left_apply, h, h0]

private theorem fc_first_step {f : LocalRule} {hq : f 0 0 0 = 0} (h0 : ∀ b c, f 0 b c = c)
    {a : ℤ} {w : FiniteConfiguration} (h : FCFirst a w) : FCFirst a (fcStep f hq 1 w) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [fc_keep h0 (h.2 _ (by omega)), h.1]
  · rw [fc_keep h0 (h.2 _ (by omega)), h.2 j hj]

/-- All set columns have the parity of `e`. -/
private def FCClass (e : ℤ) (w : FiniteConfiguration) : Prop := ∀ i, w i ≠ 0 → Even (i - e)

private theorem fc_class_step {f : LocalRule} {hq : f 0 0 0 = 0} (h0 : ∀ b c, f 0 b c = c)
    {e : ℤ} {w : FiniteConfiguration} (h : FCClass e w) : FCClass e (fcStep f hq 1 w) := by
  intro i hi
  by_contra odd
  have z : ∀ j, ¬ Even (j - e) → w j = 0 := fun j hj => by
    by_contra c
    exact hj (h j c)
  have z2 : w (i - 2) = 0 := z _ (by rw [Int.even_iff] at odd ⊢; omega)
  rw [fc_keep h0 z2, z i odd] at hi
  exact hi rfl

/-- The first set column `a` and the first set column `o` of the other parity. -/
private structure FCTwo (a o : ℤ) (w : FiniteConfiguration) : Prop where
  first : FCFirst a w
  one : w o = 1
  lt : a < o
  odd : ¬ Even (o - a)
  clear : ∀ j < o, ¬ Even (j - a) → w j = 0

private theorem fc_two_step {f : LocalRule} {hq : f 0 0 0 = 0} (h0 : ∀ b c, f 0 b c = c)
    {a o : ℤ} {w : FiniteConfiguration} (h : FCTwo a o w) : FCTwo a o (fcStep f hq 1 w) := by
  have par : ∀ j, ¬ Even (j - a) → ¬ Even (j - 2 - a) := fun j hj => by
    rw [Int.even_iff] at hj ⊢; omega
  refine ⟨fc_first_step h0 h.first, ?_, h.lt, h.odd, fun j hj hp => ?_⟩
  · rw [fc_keep h0 (h.clear _ (by omega) (par o h.odd)), h.one]
  · rw [fc_keep h0 (h.clear _ (by omega) (par j hp)), h.clear j hj hp]

private theorem fc_two_exists {a : ℤ} {w : FiniteConfiguration} (h : FCFirst a w)
    (hn : ¬ FCClass a w) : ∃ o, FCTwo a o w := by
  have ne : (w.support.filter fun i => ¬ Even (i - a)).Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.1 hn
    obtain ⟨h1, h2⟩ := Classical.not_imp.1 hi
    exact ⟨i, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h1, h2⟩⟩
  have mem := Finset.min'_mem _ ne
  obtain ⟨m1, m2⟩ := Finset.mem_filter.1 mem
  have ow : w ((w.support.filter fun i => ¬ Even (i - a)).min' ne) = 1 :=
    fc_eq_one (Finsupp.mem_support_iff.1 m1)
  refine ⟨_, h, ow, ?_, m2, fun j hj hp => ?_⟩
  · refine lt_of_le_of_ne ?_ ?_
    · by_contra c
      rw [h.2 _ (by omega)] at ow
      exact zero_ne_one ow
    · intro e
      rw [← e, sub_self] at m2
      exact m2 Even.zero
  · by_contra c
    exact absurd (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, hp⟩))
      (not_le.2 hj)

/-! ### The kink count -/

private theorem fc_kink_translate (a : ℤ) (s : FiniteConfiguration) :
    kinkCount (FiniteConfiguration.translate a s) = kinkCount s := by
  have inj : Function.Injective fun j : ℤ => j + a := fun _ _ e => add_right_cancel e
  have sup : (FiniteConfiguration.translate a s).support = s.support.image (· + a) := by
    unfold FiniteConfiguration.translate
    exact Finsupp.mapDomain_support_of_injective inj _
  unfold kinkCount
  rw [sup, Finset.filter_image, Finset.card_image_of_injective _ inj]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  constructor
  · rintro ⟨j, hj, h1, h2, h3⟩
    obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
    refine ⟨j, hj', by omega, by rwa [add_sub_add_right_eq_sub] at h2, fun m hm => ?_⟩
    have := h3 (m + a) (Finset.mem_image_of_mem _ hm)
    omega
  · rintro ⟨j, hj, h1, h2, h3⟩
    refine ⟨j + a, Finset.mem_image_of_mem _ hj, by omega,
      by rwa [add_sub_add_right_eq_sub], fun m hm => ?_⟩
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    have := h3 m hm'
    omega

private theorem fc_mono {f : LocalRule} {hq : f 0 0 0 = 0} (h0 : ∀ b c, f 0 b c = c)
    (h110 : f 1 1 0 = 0) (w : FiniteConfiguration) (n : ℕ) :
    kinkCount ((fcStep f hq 1)^[n] w) ≤ kinkCount w := by
  have mono : KinkCountMono f hq := LocalRule.kinkCountMono_of_atMostOne f hq
    (by rw [h0]) (fun c => by rw [h110] at c; exact zero_ne_one c.2)
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', fcStep, fc_kink_translate]
    exact (mono _).trans ih

/-- Clearing the first set column does not raise the kink count, and lowers it at a kink. -/
private theorem fc_kink_clear {a : ℤ} {w : FiniteConfiguration} (h : FCFirst a w) :
    kinkCount (w.update a 0) ≤ kinkCount w ∧
      ((∃ j, w j = 1 ∧ a < j ∧ Odd (j - a) ∧ ∀ m, a < m → m < j → w m = 0) →
        kinkCount (w.update a 0) < kinkCount w) := by
  have sup : (w.update a 0).support = w.support.erase a :=
    Finsupp.support_update_zero w a
  have ge : ∀ i ∈ w.support, a ≤ i := fun i hi => by
    by_contra c
    exact Finsupp.mem_support_iff.1 hi (h.2 i (by omega))
  have e : kinkCount (w.update a 0) = ((w.support.filter fun i =>
      ∃ j ∈ w.support, i < j ∧ Odd (j - i) ∧ ∀ m ∈ w.support, m ≤ i ∨ j ≤ m).erase a).card := by
    unfold kinkCount
    rw [sup, ← Finset.filter_erase]
    refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
    obtain ⟨ia, iw⟩ := Finset.mem_erase.1 hi
    have := ge i iw
    constructor
    · rintro ⟨j, hj, h1, h2, h3⟩
      refine ⟨j, Finset.mem_of_mem_erase hj, h1, h2, fun m hm => ?_⟩
      by_cases ma : m = a
      · left; omega
      · exact h3 m (Finset.mem_erase.2 ⟨ma, hm⟩)
    · rintro ⟨j, hj, h1, h2, h3⟩
      exact ⟨j, Finset.mem_erase.2 ⟨by omega, hj⟩, h1, h2,
        fun m hm => h3 m (Finset.mem_of_mem_erase hm)⟩
  refine ⟨e ▸ Finset.card_erase_le, fun ⟨j, j1, j2, j3, j4⟩ => e ▸ ?_⟩
  refine Finset.card_erase_lt_of_mem (Finset.mem_filter.2
    ⟨Finsupp.mem_support_iff.2 (by rw [h.1]; exact one_ne_zero),
      j, Finsupp.mem_support_iff.2 (by rw [j1]; exact one_ne_zero), j2, j3, fun m hm => ?_⟩)
  by_contra c
  exact Finsupp.mem_support_iff.1 hm (j4 m (by omega) (by omega))

/-! ### To one parity -/

private theorem fc_reduce {f : LocalRule} {hq : f 0 0 0 = 0} (h0 : ∀ b c, f 0 b c = c)
    (h110 : f 1 1 0 = 0) (g : ℕ) (m : ℕ) (w : FiniteConfiguration) (a o : ℤ)
    (h : FCTwo a o w) (hm : kinkCount w = m) :
    ∃ n z, ReachesWithHits ((fcStep f hq 1)^[g]) w n z ∧ z ≠ 0 ∧
      ∃ e, FCClass e z ∧ (m ≤ 1 → Even (e - o)) := by
  induction m using Nat.strong_induction_on generalizing w a o with
  | _ m ih =>
    induction hd : (o - a).toNat using Nat.strong_induction_on generalizing w a o with
    | _ d ihd =>
      set v := (fcStep f hq 1)^[g] w with hv
      have tv : FCTwo a o v := by
        rw [hv]
        exact fc_iterate_keep (P := FCTwo a o) (fun _ t => fc_two_step h0 t) h g
      have kv : kinkCount v ≤ m := hm ▸ fc_mono h0 h110 w g
      set u := v.update a 0 with hu
      have run : ReachesWithHits ((fcStep f hq 1)^[g]) w 1 u :=
        ph_flip (U := (fcStep f hq 1)^[g]) (x := w) (y := w) (k := 0) rfl a 0
      have uat : ∀ i, u i = if i = a then 0 else v i := fun i => ph_update_apply v a i 0
      have uo : u o = 1 := by
        have := tv.lt
        rw [uat, ite_eq_right (by omega), tv.one]
      have une : u ≠ 0 := by
        intro e
        rw [e] at uo
        exact zero_ne_one uo
      obtain ⟨b, ub⟩ := fc_first_exists une
      have ab : a < b := by
        have := ub.1
        rw [uat] at this
        split_ifs at this with c
        · exact absurd this zero_ne_one
        by_contra cc
        rw [tv.first.2 b (by omega)] at this
        exact zero_ne_one this
      have bo : b ≤ o := by
        by_contra c
        rw [ub.2 o (by omega)] at uo
        exact zero_ne_one uo
      have vb : v b = 1 := by
        have := ub.1
        rwa [uat, ite_eq_right (by omega)] at this
      have ku := fc_kink_clear tv.first
      -- continue from `u`
      have go : (∃ n z, ReachesWithHits ((fcStep f hq 1)^[g]) u n z ∧ z ≠ 0 ∧
            ∃ e, FCClass e z ∧ (m ≤ 1 → Even (e - o))) →
          ∃ n z, ReachesWithHits ((fcStep f hq 1)^[g]) w n z ∧ z ≠ 0 ∧
            ∃ e, FCClass e z ∧ (m ≤ 1 → Even (e - o)) := by
        rintro ⟨n, z, r, rest⟩
        exact ⟨1 + n, z, reachesWithHits_add_iff.2 ⟨u, run, r⟩, rest⟩
      apply go
      rcases bo.lt_or_eq with bo | rfl
      · have even_ab : Even (b - a) := by
          by_contra c
          rw [tv.clear b bo c] at vb
          exact zero_ne_one vb
        have par : ∀ j, ¬ Even (j - b) → ¬ Even (j - a) := fun j hj => by
          rw [Int.even_iff] at even_ab hj ⊢; omega
        have tu : FCTwo b o u := by
          refine ⟨ub, uo, bo, ?_, fun j hj hp => ?_⟩
          · have := tv.odd
            rw [Int.even_iff] at this even_ab ⊢; omega
          · rw [uat, tv.clear j hj (par j hp), ite_self]
        have kum : kinkCount u ≤ m := ku.1.trans kv
        rcases kum.lt_or_eq with lt | eq
        · obtain ⟨n, z, r, zne, e, cl, pe⟩ := ih _ lt u b o tu rfl
          exact ⟨n, z, r, zne, e, cl, fun m1 => pe (by omega)⟩
        · exact ihd (o - b).toNat (by omega) u b o tu eq rfl
      · have kk : kinkCount u < m := by
          refine lt_of_lt_of_le (ku.2 ⟨b, vb, ab, Int.not_even_iff_odd.1 tv.odd,
            fun k k1 k2 => ?_⟩) kv
          have := ub.2 k k2
          rwa [uat, ite_eq_right (by omega)] at this
        by_cases cl : FCClass b u
        · exact ⟨0, u, rfl, une, b, cl, fun _ => by simp⟩
        obtain ⟨o', t'⟩ := fc_two_exists ub cl
        obtain ⟨n, z, r, zne, e, ce, _⟩ := ih _ kk u b o' t' rfl
        refine ⟨n, z, r, zne, e, ce, fun m1 => absurd ?_ cl⟩
        have k0 : kinkCount u = 0 := by omega
        have one := (kinkCount_eq_zero_iff u).1 k0
        intro i hi
        exact one i b hi (by rw [ub.1]; exact one_ne_zero)

/-- In the frame moving left, every state is brought to a nonzero state of a chosen parity. -/
private theorem fc_parity {f : LocalRule} {hq : f 0 0 0 = 0} (h0 : ∀ b c, f 0 b c = c)
    (h110 : f 1 1 0 = 0) (g : ℕ) (x : FiniteConfiguration) (c : ℤ) :
    ∃ k z, ReachesWithHits ((fcStep f hq 1)^[g]) x k z ∧ z ≠ 0 ∧ FCClass c z := by
  have start : x ≠ 0 → ∃ k z, ReachesWithHits ((fcStep f hq 1)^[g]) x k z ∧ z ≠ 0 ∧
      ∃ e, FCClass e z := by
    intro hx
    obtain ⟨a, ha⟩ := fc_first_exists hx
    by_cases cl : FCClass a x
    · exact ⟨0, x, rfl, hx, a, cl⟩
    obtain ⟨o, t⟩ := fc_two_exists ha cl
    obtain ⟨n, z, r, zne, e, ce, _⟩ := fc_reduce (hq := hq) h0 h110 g _ x a o t rfl
    exact ⟨n, z, r, zne, e, ce⟩
  by_cases hx : x = 0
  · have U0 : (fcStep f hq 1)^[g] x = 0 := by rw [hx]; exact fc_pow_zero f hq 1 g
    have run : ReachesWithHits ((fcStep f hq 1)^[g]) x 1
        (((fcStep f hq 1)^[g] x).update c 1) :=
      ph_flip (U := (fcStep f hq 1)^[g]) (x := x) (y := x) (k := 0) rfl c 1
    rw [U0] at run
    refine ⟨1, _, run, fun e => ?_, fun i hi => ?_⟩
    · have := DFunLike.congr_fun e c
      rw [ph_update_apply, ite_eq_left rfl] at this
      exact one_ne_zero this
    · rw [ph_update_apply] at hi
      split_ifs at hi with h
      · rw [h]; simp
      · exact absurd rfl hi
  obtain ⟨k, z, r, zne, e, ce⟩ := start hx
  by_cases ec : Even (e - c)
  · refine ⟨k, z, r, zne, fun i hi => ?_⟩
    have := ce i hi
    rw [Int.even_iff] at this ec ⊢; omega
  obtain ⟨a, ha⟩ := fc_first_exists zne
  set v := (fcStep f hq 1)^[g] z with hv
  have va : FCFirst a v := by
    rw [hv]
    exact fc_iterate_keep (P := FCFirst a) (fun _ t => fc_first_step h0 t) ha g
  have vc : FCClass e v := by
    rw [hv]
    exact fc_iterate_keep (P := FCClass e) (fun _ t => fc_class_step h0 t) ce g
  have ne : v.support.Nonempty := Finsupp.support_nonempty_iff.2 (fc_first_ne va)
  set M := v.support.max' ne with hM
  have vM : v M ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ ne)
  have above : ∀ i, M < i → v i = 0 := fun i hi => by
    by_contra h
    exact absurd (Finset.le_max' _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have aM : a ≤ M := Finset.le_max' _ a
    (Finsupp.mem_support_iff.2 (by rw [va.1]; exact one_ne_zero))
  set u := v.update (M + 1) 1 with hu
  have uat : ∀ i, u i = if i = M + 1 then 1 else v i := fun i => ph_update_apply v (M + 1) i 1
  have uold : ∀ i, u i ≠ 0 → i ≠ M + 1 → v i ≠ 0 := fun i hi ne => by
    rwa [uat, ite_eq_right ne] at hi
  have ea : Even (a - e) := vc a (by rw [va.1]; exact one_ne_zero)
  have eM : Even (M - e) := vc M vM
  have tu : FCTwo a (M + 1) u := by
    refine ⟨⟨?_, fun j hj => ?_⟩, ?_, by omega, ?_, fun j hj hp => ?_⟩
    · rw [uat, ite_eq_right (by omega), va.1]
    · rw [uat, ite_eq_right (by omega), va.2 j hj]
    · rw [uat, ite_eq_left rfl]
    · rw [Int.even_iff] at ea eM ⊢; omega
    · by_contra h
      have := vc j (uold j h (by omega))
      apply hp
      rw [Int.even_iff] at ea this ⊢; omega
  have kink : kinkCount u ≤ 1 := by
    unfold kinkCount
    refine (Finset.card_le_card (t := {M}) fun i hi => ?_).trans (by simp)
    obtain ⟨is, j, js, ij, odd, btw⟩ := Finset.mem_filter.1 hi
    rw [Finset.mem_singleton]
    have is' := Finsupp.mem_support_iff.1 is
    have js' := Finsupp.mem_support_iff.1 js
    have old : ∀ k, u k ≠ 0 → k ≠ M + 1 → k ≤ M := fun k hk ne => by
      by_contra h
      exact uold k hk ne (above k (by omega))
    have i1 : i ≠ M + 1 := by
      intro h
      by_cases j1 : j = M + 1
      · omega
      have := old j js' j1
      omega
    have iM := old i is' i1
    by_contra iM'
    have j1 : j = M + 1 := by
      by_contra j1
      have p := vc i (uold i is' i1)
      have q := vc j (uold j js' j1)
      rw [← Int.not_even_iff_odd] at odd
      apply odd
      rw [Int.even_iff] at p q ⊢; omega
    have := btw M (Finsupp.mem_support_iff.2 (by
      rw [uat, ite_eq_right (by omega)]; exact vM))
    omega
  obtain ⟨n, z', r', zne', e', ce', pe⟩ := fc_reduce (hq := hq) h0 h110 g _ u a (M + 1) tu rfl
  have run : ReachesWithHits ((fcStep f hq 1)^[g]) z 1 u :=
    ph_flip (U := (fcStep f hq 1)^[g]) (x := z) (y := z) (k := 0) rfl (M + 1) 1
  refine ⟨k + (1 + n), z', reachesWithHits_add_iff.2
    ⟨z, r, reachesWithHits_add_iff.2 ⟨u, run, r'⟩⟩, zne', fun i hi => ?_⟩
  have p := ce' i hi
  have q := pe kink
  rw [Int.even_iff] at p q eM ec ⊢; omega

/-- **To one parity, at the rules whose first columns are fixed** ([RuleSpace] §6): at a rule with
`f 0 b c = c` and `f 1 1 0 = 0`, under a flip after every `g`-th step, every finite state is
brought to a nonzero state whose set cells, read in the frame that moves left by one cell a step,
have the parity of `c`. -/
theorem exists_reachesWithHits_parity_of_fixedColumns (f : LocalRule) (hq : f 0 0 0 = 0)
    (h0 : ∀ b c, f 0 b c = c) (h110 : f 1 1 0 = 0) (g : ℕ) (x : FiniteConfiguration) (c : ℤ) :
    ∃ k y, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k y ∧ y ≠ 0 ∧
      ∀ i, y i ≠ 0 → Even (i + k * g - c) := by
  obtain ⟨k, z, r, zne, cl⟩ := fc_parity (hq := hq) h0 h110 g x c
  refine ⟨k, _, fc_unframe f hq 1 g r, fun e => zne ?_, fun i hi => ?_⟩
  · have := congrArg Finsupp.support e
    rw [Finsupp.support_zero, ← Finset.card_eq_zero, fc_translate_card, Finset.card_eq_zero,
      Finsupp.support_eq_empty] at this
    exact this
  · rw [fc_translate_apply] at hi
    have := cl _ hi
    rwa [show i - -(((k * g : ℕ) : ℤ) * 1) = i + k * g by push_cast; ring] at this

/-- The hypotheses of `exists_reachesWithHits_parity_of_fixedColumns` hold together at rule
`154`. -/
theorem exists_reachesWithHits_parity_of_fixedColumns_nonvacuous :
    ∃ (f : LocalRule) (_ : f 0 0 0 = 0), f = f154 ∧ (∀ b c, f 0 b c = c) ∧ f 1 1 0 = 0 :=
  ⟨f154, hq154, rfl, by unfold f154; decide, by unfold f154; decide⟩

/-! ## Two starts of one parity: the ends -/

/-- Every second cell from `p` to `q`, and no other. -/
private structure FCFull (p q : ℤ) (w : FiniteConfiguration) : Prop where
  le : p ≤ q
  even : Even (q - p)
  cells : ∀ i, w i ≠ 0 ↔ p ≤ i ∧ i ≤ q ∧ Even (i - p)

/-- On a state of one parity a cell's next value is the "or" of its two neighbours. -/
private theorem fc_or {f : LocalRule} (hq : f 0 0 0 = 0) (h0 : ∀ b c, f 0 b c = c)
    (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) {e : ℤ} {w : FiniteConfiguration} (h : FCClass e w)
    (i : ℤ) : finRule f hq w i ≠ 0 ↔ w (i - 1) ≠ 0 ∨ w (i + 1) ≠ 0 := by
  have key : w (i - 1) ≠ 0 ∨ w (i + 1) ≠ 0 → w i = 0 := fun c => by
    by_contra wi
    have := h i wi
    rcases c with c | c
    all_goals
      have := h _ c
      simp only [Int.even_iff] at *
      omega
  rw [finRule_apply]
  by_cases a : w (i - 1) = 0 <;> by_cases c : w (i + 1) = 0
  · rcases fc_zmod2 (w i) with b | b <;> simp [a, b, c, hq, h0]
  · rw [a, key (Or.inr c), fc_eq_one c, h0]
    simp
  · rw [c, key (Or.inl a), fc_eq_one a, h100]
    simp
  · rw [key (Or.inl a), fc_eq_one a, fc_eq_one c, h101]
    simp

private theorem fc_cone {f : LocalRule} (hq : f 0 0 0 = 0) (h0 : ∀ b c, f 0 b c = c)
    (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) {e : ℤ} {w : FiniteConfiguration} (h : FCClass e w)
    (n : ℕ) : FCClass (e + n) ((finRule f hq)^[n] w) ∧
      ∀ i, (finRule f hq)^[n] w i ≠ 0 ↔
        ∃ s, w s ≠ 0 ∧ -(n : ℤ) ≤ i - s ∧ i - s ≤ n ∧ Even (i - s - n) := by
  induction n with
  | zero =>
    refine ⟨by simpa using h, fun i => ⟨fun hi => ⟨i, hi, by simp, by simp, by simp⟩, ?_⟩⟩
    rintro ⟨s, hs, a, b, _⟩
    have : i = s := by simp at a b; omega
    exact this ▸ hs
  | succ n ih =>
    have iff : ∀ i, (finRule f hq)^[n + 1] w i ≠ 0 ↔
        ∃ s, w s ≠ 0 ∧ -((n + 1 : ℕ) : ℤ) ≤ i - s ∧ i - s ≤ (n + 1 : ℕ) ∧
          Even (i - s - (n + 1 : ℕ)) := by
      intro i
      rw [Function.iterate_succ_apply', fc_or hq h0 h100 h101 ih.1, ih.2, ih.2]
      constructor
      · rintro (⟨s, hs, a, b, c⟩ | ⟨s, hs, a, b, c⟩)
        all_goals
          rw [Int.even_iff] at c
          exact ⟨s, hs, by omega, by omega, by rw [Int.even_iff]; omega⟩
      · rintro ⟨s, hs, a, b, c⟩
        rw [Int.even_iff] at c
        by_cases d : i ≤ s
        · exact Or.inr ⟨s, hs, by omega, by omega, by rw [Int.even_iff]; omega⟩
        · exact Or.inl ⟨s, hs, by omega, by omega, by rw [Int.even_iff]; omega⟩
    refine ⟨fun i hi => ?_, iff⟩
    obtain ⟨s, hs, _, _, c⟩ := (iff i).1 hi
    have := h s hs
    rw [Int.even_iff] at this c ⊢; omega

/-- Enough blocks with no flip turn a nonzero state of one parity into a full one. -/
private theorem fc_fill {f : LocalRule} (hq : f 0 0 0 = 0) (h0 : ∀ b c, f 0 b c = c)
    (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) {e : ℤ} {w : FiniteConfiguration} (h : FCClass e w)
    (ne : w.support.Nonempty) {n : ℕ}
    (hn : w.support.max' ne - w.support.min' ne ≤ n) :
    FCFull (w.support.min' ne - n) (w.support.max' ne + n) ((finRule f hq)^[n] w) := by
  have wa := Finsupp.mem_support_iff.1 (Finset.min'_mem _ ne)
  have wb := Finsupp.mem_support_iff.1 (Finset.max'_mem _ ne)
  have le : w.support.min' ne ≤ w.support.max' ne := Finset.min'_le _ _ (Finset.max'_mem _ ne)
  have ea := h _ wa
  have eb := h _ wb
  refine ⟨by omega, by rw [Int.even_iff] at ea eb ⊢; omega, fun i => ?_⟩
  rw [(fc_cone hq h0 h100 h101 h n).2 i]
  constructor
  · rintro ⟨s, hs, a, b, c⟩
    have mem := Finsupp.mem_support_iff.2 hs
    have := Finset.min'_le _ s mem
    have := Finset.le_max' _ s mem
    have := h s hs
    exact ⟨by omega, by omega, by rw [Int.even_iff] at ea this c ⊢; omega⟩
  · rintro ⟨a, b, c⟩
    by_cases d : i ≤ w.support.min' ne + n
    · exact ⟨_, wa, by omega, by omega, by rw [Int.even_iff] at c ⊢; omega⟩
    · refine ⟨_, wb, by omega, by omega, ?_⟩
      rw [Int.even_iff] at c ea eb ⊢; omega

private theorem fc_full_step {f : LocalRule} (hq : f 0 0 0 = 0) (h0 : ∀ b c, f 0 b c = c)
    (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) {p q : ℤ} {w : FiniteConfiguration}
    (h : FCFull p q w) : FCFull (p - 1) (q + 1) (finRule f hq w) := by
  have cl : FCClass p w := fun i hi => ((h.cells i).1 hi).2.2
  have le := h.le
  have ev := h.even
  refine ⟨by omega, by rw [Int.even_iff] at ev ⊢; omega, fun i => ?_⟩
  rw [fc_or hq h0 h100 h101 cl, h.cells, h.cells]
  simp only [Int.even_iff] at ev ⊢
  omega

private theorem fc_full_blocks {f : LocalRule} (hq : f 0 0 0 = 0) (h0 : ∀ b c, f 0 b c = c)
    (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) {p q : ℤ} {w : FiniteConfiguration}
    (h : FCFull p q w) (n : ℕ) : FCFull (p - n) (q + n) ((finRule f hq)^[n] w) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := fc_full_step hq h0 h100 h101 ih
    rwa [show p - n - 1 = p - ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show q + n + 1 = q + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- A flip two cells outside an end lengthens a full state. -/
private theorem fc_full_set {p q j : ℤ} {w : FiniteConfiguration} (h : FCFull p q w) {p' q' : ℤ}
    (hj : j = p - 2 ∧ p' = p - 2 ∧ q' = q ∨ j = q + 2 ∧ p' = p ∧ q' = q + 2) :
    FCFull p' q' (w.update j 1) := by
  have le := h.le
  have ev := h.even
  rw [Int.even_iff] at ev
  refine ⟨by omega, by rw [Int.even_iff]; omega, fun i => ?_⟩
  rw [ph_update_apply]
  split_ifs with c
  · refine ⟨fun _ => ⟨by omega, by omega, by rw [Int.even_iff]; omega⟩, fun _ => one_ne_zero⟩
  · rw [h.cells]
    simp only [Int.even_iff]
    omega

private theorem fc_full_ext {p q : ℤ} {a b : FiniteConfiguration} (ha : FCFull p q a)
    (hb : FCFull p q b) : a = b := by
  ext i
  have h : a i ≠ 0 ↔ b i ≠ 0 := (ha.cells i).trans (hb.cells i).symm
  by_cases c : a i = 0
  · rw [c]
    by_contra d
    exact h.2 (Ne.symm d) c
  · rw [fc_eq_one c, fc_eq_one (h.1 c)]

/-- The ends of two full runs are brought together by flips. -/
private theorem fc_full_common {f : LocalRule} (hq : f 0 0 0 = 0) (h0 : ∀ b c, f 0 b c = c)
    (h100 : f 1 0 0 = 1) (h101 : f 1 0 1 = 1) (g : ℕ) (a b : FiniteConfiguration) (p q p' q' : ℤ)
    (ha : FCFull p q a) (hb : FCFull p' q' b) (par : Even (p - p')) :
    ∃ k z, ReachesWithHits ((finRule f hq)^[g]) a k z ∧
      ReachesWithHits ((finRule f hq)^[g]) b k z := by
  induction hn : (p - p').natAbs + (q - q').natAbs using Nat.strong_induction_on
    generalizing a b p q p' q' with
  | _ n ih =>
    set U := (finRule f hq)^[g] with hU
    have eq1 := ha.even
    have eq2 := hb.even
    have par' := par
    rw [Int.even_iff] at eq1 eq2 par'
    have ga : FCFull (p - g) (q + g) (U a) := fc_full_blocks hq h0 h100 h101 ha g
    have gb : FCFull (p' - g) (q' + g) (U b) := fc_full_blocks hq h0 h100 h101 hb g
    have stay : ∀ w : FiniteConfiguration, ReachesWithHits U w 1 (U w) := fun w =>
      reachesWithHits_iterate U w 1
    have flip : ∀ (w : FiniteConfiguration) (j : ℤ), ReachesWithHits U w 1 ((U w).update j 1) :=
      fun w j => ph_flip (U := U) (x := w) (y := w) (k := 0) rfl j 1
    have go : ∀ a' b' : FiniteConfiguration, ReachesWithHits U a 1 a' →
        ReachesWithHits U b 1 b' →
        (∃ k z, ReachesWithHits U a' k z ∧ ReachesWithHits U b' k z) →
        ∃ k z, ReachesWithHits U a k z ∧ ReachesWithHits U b k z := by
      rintro a' b' r1 r2 ⟨k, z, s1, s2⟩
      exact ⟨1 + k, z, reachesWithHits_add_iff.2 ⟨a', r1, s1⟩,
        reachesWithHits_add_iff.2 ⟨b', r2, s2⟩⟩
    by_cases c1 : p < p'
    · refine go _ _ (stay a) (flip b (p' - g - 2)) (ih _ ?_ _ _ (p - g) (q + g) (p' - g - 2)
        (q' + g) ga (fc_full_set gb (Or.inl ⟨rfl, rfl, rfl⟩))
        (by rw [Int.even_iff]; omega) rfl)
      omega
    by_cases c2 : p' < p
    · refine go _ _ (flip a (p - g - 2)) (stay b) (ih _ ?_ _ _ (p - g - 2) (q + g) (p' - g)
        (q' + g) (fc_full_set ga (Or.inl ⟨rfl, rfl, rfl⟩)) gb
        (by rw [Int.even_iff]; omega) rfl)
      omega
    have pp : p = p' := by omega
    by_cases c3 : q < q'
    · refine go _ _ (flip a (q + g + 2)) (stay b) (ih _ ?_ _ _ (p - g) (q + g + 2) (p' - g)
        (q' + g) (fc_full_set ga (Or.inr ⟨rfl, rfl, rfl⟩)) gb
        (by rw [Int.even_iff]; omega) rfl)
      omega
    by_cases c4 : q' < q
    · refine go _ _ (stay a) (flip b (q' + g + 2)) (ih _ ?_ _ _ (p - g) (q + g) (p' - g)
        (q' + g + 2) ga (fc_full_set gb (Or.inr ⟨rfl, rfl, rfl⟩))
        (by rw [Int.even_iff]; omega) rfl)
      omega
    have qq : q = q' := by omega
    subst pp qq
    obtain rfl := fc_full_ext ha hb
    exact ⟨0, a, rfl, rfl⟩

/-- **Any two starts at the rules with fixed first columns and `f 1 0 0 = 1`** ([RuleSpace] §6):
at a rule with `f 0 b c = c`, `f 1 1 0 = 0` and `f 1 0 0 = 1`, any two finite starts are brought
to one state under a flip after every `g`-th step, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_of_fixedColumns (f : LocalRule) (hq : f 0 0 0 = 0)
    (h0 : ∀ b c, f 0 b c = c) (h110 : f 1 1 0 = 0) (h100 : f 1 0 0 = 1) {g : ℕ} (hg : 0 < g)
    (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f hq)^[g]) y k z := by
  obtain ⟨k, z1, r1, n1, c1⟩ := fc_parity (hq := hq) h0 h110 g x 0
  obtain ⟨l, z2, r2, n2, c2⟩ := fc_parity (hq := hq) h0 h110 g y 0
  have pad : ∀ (w z : FiniteConfiguration) (k m : ℕ),
      ReachesWithHits ((fcStep f hq 1)^[g]) w k z → z ≠ 0 → FCClass 0 z →
      ∃ z', ReachesWithHits ((finRule f hq)^[g]) w (k + m) z' ∧ z' ≠ 0 ∧
        FCClass (-(((k + m) * g : ℕ) : ℤ)) z' := by
    intro w z k m r zne cl
    have r' := ph_pad r m
    set v := ((fcStep f hq 1)^[g])^[m] z with hv
    have vc : FCClass 0 v := by
      rw [hv, ← Function.iterate_mul]
      exact fc_iterate_keep (P := FCClass 0) (fun _ t => fc_class_step h0 t) cl _
    have vne : v ≠ 0 := by
      obtain ⟨a, ha⟩ := fc_first_exists zne
      refine fc_first_ne (a := a) ?_
      rw [hv, ← Function.iterate_mul]
      exact fc_iterate_keep (P := FCFirst a) (fun _ t => fc_first_step h0 t) ha _
    refine ⟨_, fc_unframe f hq 1 g r', fun e => vne ?_, fun i hi => ?_⟩
    · have := congrArg Finsupp.support e
      rw [Finsupp.support_zero, ← Finset.card_eq_zero, fc_translate_card, Finset.card_eq_zero,
        Finsupp.support_eq_empty] at this
      exact this
    · rw [fc_translate_apply] at hi
      have := vc _ hi
      rwa [show i - -((((k + m) * g : ℕ) : ℤ) * 1) - 0 = i - -(((k + m) * g : ℕ) : ℤ) by ring]
        at this
  obtain ⟨a, ra, na, ca⟩ := pad x z1 k (max k l - k) r1 n1 c1
  obtain ⟨b, rb, nb, cb⟩ := pad y z2 l (max k l - l) r2 n2 c2
  rw [show k + (max k l - k) = max k l by omega] at ra ca
  rw [show l + (max k l - l) = max k l by omega] at rb cb
  set e : ℤ := -((max k l * g : ℕ) : ℤ)
  have finish : (∃ m w, ReachesWithHits ((finRule f hq)^[g]) a m w ∧
        ReachesWithHits ((finRule f hq)^[g]) b m w) →
      ∃ k z, ReachesWithHits ((finRule f hq)^[g]) x k z ∧
        ReachesWithHits ((finRule f hq)^[g]) y k z := by
    rintro ⟨m, w, s1, s2⟩
    exact ⟨max k l + m, w, reachesWithHits_add_iff.2 ⟨a, ra, s1⟩,
      reachesWithHits_add_iff.2 ⟨b, rb, s2⟩⟩
  apply finish
  have same : ∀ i j, a i ≠ 0 → b j ≠ 0 → Even (i - j) := fun i j hi hj => by
    have p := ca i hi
    have q := cb j hj
    rw [Int.even_iff] at p q ⊢; omega
  rcases fc_zmod2 (f 1 0 1) with h101 | h101
  · have agree : f.AgreesOffAdjacent := ⟨hq, h0 0 1, h100, h0 1 0, h101⟩
    have one : ∀ (w : FiniteConfiguration), FCClass e w → w.OneParity := fun w cw i j hi hj => by
      have p := cw i hi
      have q := cw j hj
      rw [Int.even_iff] at p q ⊢; omega
    exact exists_reachesWithHits_common_of_oneParity f agree hg (one a ca) (one b cb) same
  · have fill : ∀ (w : FiniteConfiguration), w ≠ 0 → FCClass e w → ∃ N : ℕ, ∀ n, N ≤ n →
        ∃ p q, FCFull p q ((finRule f hq)^[n] w) ∧ Even (p - (e - n)) := by
      intro w wne cw
      have ne : w.support.Nonempty := Finsupp.support_nonempty_iff.2 wne
      refine ⟨(w.support.max' ne - w.support.min' ne).toNat, fun n hn => ?_⟩
      have full := fc_fill hq h0 h100 h101 cw ne (n := n) (by omega)
      refine ⟨_, _, full, ?_⟩
      have := cw _ (Finsupp.mem_support_iff.1 (Finset.min'_mem _ ne))
      rw [Int.even_iff] at this ⊢; omega
    obtain ⟨N1, full1⟩ := fill a na ca
    obtain ⟨N2, full2⟩ := fill b nb cb
    set m := max N1 N2 with hm
    have big : m ≤ g * m := Nat.le_mul_of_pos_left m hg
    obtain ⟨p, q, fa, pa⟩ := full1 (g * m) (le_trans (le_max_left _ _) big)
    obtain ⟨p', q', fb, pb⟩ := full2 (g * m) (le_trans (le_max_right _ _) big)
    rw [Function.iterate_mul] at fa fb
    have par : Even (p - p') := by
      rw [Int.even_iff] at pa pb ⊢; omega
    obtain ⟨n, w, s1, s2⟩ := fc_full_common hq h0 h100 h101 g _ _ p q p' q' fa fb par
    exact ⟨m + n, w,
      reachesWithHits_add_iff.2 ⟨_, reachesWithHits_iterate _ a m, s1⟩,
      reachesWithHits_add_iff.2 ⟨_, reachesWithHits_iterate _ b m, s2⟩⟩

/-- The hypotheses of `exists_reachesWithHits_common_of_fixedColumns` hold together at rule `58`
and `g = 1`. -/
theorem exists_reachesWithHits_common_of_fixedColumns_nonvacuous :
    ∃ (f : LocalRule) (_ : f 0 0 0 = 0) (g : ℕ), f = f58 ∧ g = 1 ∧ (∀ b c, f 0 b c = c) ∧
      f 1 1 0 = 0 ∧ f 1 0 0 = 1 ∧ 0 < g :=
  ⟨f58, hq58, 1, rfl, rfl, by unfold f58 wolframRule; decide,
    by unfold f58 wolframRule; decide, by unfold f58 wolframRule; decide, one_pos⟩

/-! ## Rule `74` -/

private noncomputable abbrev fc74 : FiniteConfiguration → FiniteConfiguration := fcStep f74 hq74 1

private theorem fc74_apply (w : FiniteConfiguration) (j : ℤ) :
    fc74 w j = f74 (w (j - 2)) (w (j - 1)) (w j) := fc_left_apply _ _ _ _

/-- No two adjacent set columns `j`, `j + 1` with `j < Q`. -/
private def FCNoPair (Q : ℤ) (w : FiniteConfiguration) : Prop :=
  ∀ j < Q, ¬ (w j = 1 ∧ w (j + 1) = 1)

private theorem fc74_le {Q : ℤ} {w : FiniteConfiguration} (h : FCNoPair Q w) {j : ℤ}
    (hj : j < Q + 2) (z : w j = 0) : fc74 w j = 0 := by
  rw [fc74_apply, z]
  rcases fc_zmod2 (w (j - 2)) with a | a
  · rw [a]
    have key : ∀ b : ZMod 2, f74 0 b 0 = 0 := by decide
    exact key _
  have b : w (j - 1) = 0 := (fc_zmod2 _).resolve_right fun b =>
    h (j - 2) (by omega) ⟨a, by rwa [show j - 2 + 1 = j - 1 by ring]⟩
  rw [a, b]
  decide

private theorem fc74_noPair_step {Q : ℤ} {w : FiniteConfiguration} (h : FCNoPair Q w) :
    FCNoPair Q (fc74 w) := by
  rintro j hj ⟨a, b⟩
  refine h j hj ⟨fc_eq_one fun c => ?_, fc_eq_one fun c => ?_⟩
  · rw [fc74_le h (by omega) c] at a
    exact zero_ne_one a
  · rw [fc74_le h (by omega) c] at b
    exact zero_ne_one b

private theorem fc74_noPair_iterate {Q : ℤ} {w : FiniteConfiguration} (h : FCNoPair Q w) (n : ℕ) :
    FCNoPair Q (fc74^[n] w) :=
  fc_iterate_keep (P := FCNoPair Q) (fun _ t => fc74_noPair_step t) h n

/-- Columns `Q - 2` and `Q - 1` stay clear. -/
private def FCClear (Q : ℤ) (w : FiniteConfiguration) : Prop :=
  ∀ n : ℕ, fc74^[n] w (Q - 2) = 0 ∧ fc74^[n] w (Q - 1) = 0

private theorem fc74_clear {Q : ℤ} {w : FiniteConfiguration} (h : FCNoPair Q w)
    (a : w (Q - 2) = 0) (b : w (Q - 1) = 0) : FCClear Q w := by
  intro n
  induction n with
  | zero => exact ⟨a, b⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hn := fc74_noPair_iterate h n
    exact ⟨fc74_le hn (by omega) ih.1, fc74_le hn (by omega) ih.2⟩

private theorem fc74_clear_iterate {Q : ℤ} {w : FiniteConfiguration} (h : FCClear Q w) (m : ℕ) :
    FCClear Q (fc74^[m] w) := fun n => by
  rw [← Function.iterate_add_apply]
  exact h _

/-- Beyond two columns that stay clear a run does not see what stands before them. -/
private theorem fc74_auto {Q : ℤ} {a b : FiniteConfiguration} (ha : FCClear Q a)
    (hb : FCClear Q b) (h : ∀ j, Q - 2 ≤ j → a j = b j) (n : ℕ) :
    ∀ j, Q - 2 ≤ j → fc74^[n] a j = fc74^[n] b j := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro j hj
    by_cases c1 : j = Q - 2
    · rw [c1, (ha (n + 1)).1, (hb (n + 1)).1]
    by_cases c2 : j = Q - 1
    · rw [c2, (ha (n + 1)).2, (hb (n + 1)).2]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fc74_apply, fc74_apply,
      ih _ (show Q - 2 ≤ j - 2 by omega), ih _ (show Q - 2 ≤ j - 1 by omega), ih _ hj]

/-- The four columns after a pair that stays. -/
private def fcFour (s : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  (f74 1 1 s.1, f74 1 s.1 s.2.1, f74 s.1 s.2.1 s.2.2.1, f74 s.2.1 s.2.2.1 s.2.2.2)

private theorem fc_four_six : ∀ s, (fcFour^[6] s).2.1 = 1 + (fcFour^[6] s).1 ∧
    (fcFour^[6] s).2.2.1 = 0 ∧ (fcFour^[6] s).2.2.2 = 0 := by decide

private theorem fc_four_keep : ∀ s : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
    (s.2.1 = 1 + s.1 ∧ s.2.2.1 = 0 ∧ s.2.2.2 = 0) →
      (fcFour s).2.1 = 1 + (fcFour s).1 ∧ (fcFour s).2.2.1 = 0 ∧ (fcFour s).2.2.2 = 0 := by
  decide

private theorem fc74_pattern {w : FiniteConfiguration} {P : ℤ}
    (h : ∀ n : ℕ, fc74^[n] w P = 1 ∧ fc74^[n] w (P + 1) = 1) (n : ℕ) (hn : 6 ≤ n) :
    fc74^[n] w (P + 3) = 1 + fc74^[n] w (P + 2) ∧ fc74^[n] w (P + 4) = 0 ∧
      fc74^[n] w (P + 5) = 0 := by
  set four : ℕ → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 := fun m =>
    (fc74^[m] w (P + 2), fc74^[m] w (P + 3), fc74^[m] w (P + 4), fc74^[m] w (P + 5)) with hf
  have step : ∀ m, four (m + 1) = fcFour (four m) := by
    intro m
    obtain ⟨a, b⟩ := h m
    simp only [hf, fcFour, Function.iterate_succ_apply', fc74_apply]
    rw [show P + 2 - 2 = P by ring, show P + 2 - 1 = P + 1 by ring,
      show P + 3 - 2 = P + 1 by ring, show P + 3 - 1 = P + 2 by ring,
      show P + 4 - 2 = P + 2 by ring, show P + 4 - 1 = P + 3 by ring,
      show P + 5 - 2 = P + 3 by ring, show P + 5 - 1 = P + 4 by ring, a, b]
  have all : ∀ m, four m = fcFour^[m] (four 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [step, ih, Function.iterate_succ_apply']
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 6 := ⟨n - 6, by omega⟩
  have := fc_iterate_keep
    (P := fun s : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 =>
      s.2.1 = 1 + s.1 ∧ s.2.2.1 = 0 ∧ s.2.2.2 = 0)
    fc_four_keep (fc_four_six (four 0)) t
  rw [← Function.iterate_add_apply, ← all] at this
  exact this

/-- A state with no pair is cleared, one first cell a block. -/
private theorem fc74_finish (g : ℕ) (w : FiniteConfiguration) (h : ∀ Q, FCNoPair Q w) :
    ∃ m, ReachesWithHits (fc74^[g]) w m 0 := by
  induction hn : w.support.card using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    set v := fc74^[g] w with hv
    have vn : ∀ Q, FCNoPair Q v := fun Q => fc74_noPair_iterate (h Q) g
    have sub : v.support ⊆ w.support := by
      have : ∀ m i, w i = 0 → fc74^[m] w i = 0 := by
        intro m i hi
        induction m with
        | zero => exact hi
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          exact fc74_le (fc74_noPair_iterate (h i) m) (by omega) ihm
      intro i hi
      rw [Finsupp.mem_support_iff] at hi ⊢
      exact fun c => hi (this g i c)
    by_cases v0 : v = 0
    · refine ⟨1, ?_⟩
      have := reachesWithHits_iterate (fc74^[g]) w 1
      rwa [Function.iterate_one, ← hv, v0] at this
    obtain ⟨a, va⟩ := fc_first_exists v0
    set u := v.update a 0 with hu
    have run : ReachesWithHits (fc74^[g]) w 1 u :=
      ph_flip (U := fc74^[g]) (x := w) (y := w) (k := 0) rfl a 0
    have un : ∀ Q, FCNoPair Q u := by
      rintro Q j hj ⟨p, q⟩
      have old : ∀ i, u i = 1 → v i = 1 := fun i hi => by
        rw [hu, ph_update_apply] at hi
        split_ifs at hi with c
        · exact absurd hi zero_ne_one
        · exact hi
      exact vn Q j hj ⟨old _ p, old _ q⟩
    have card : u.support.card < n := by
      have e : u.support = v.support.erase a := Finsupp.support_update_zero v a
      rw [e, ← hn]
      exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem
        (Finsupp.mem_support_iff.2 (by rw [va.1]; exact one_ne_zero))) (Finset.card_le_card sub)
    obtain ⟨m, r⟩ := ih _ card u un rfl
    exact ⟨1 + m, reachesWithHits_add_iff.2 ⟨u, run, r⟩⟩

/-- The pairs of a run are removed from the left by flips. `p` is the run with no flip, which `u`
agrees with beyond column `Q`. -/
private theorem fc74_sweep {g : ℕ} (hg : 0 < g) (x : FiniteConfiguration) (B : ℤ)
    (hB : ∀ (N : ℕ) (i : ℤ), fc74^[N] x i = 1 → i ≤ B) (n : ℕ) (u : FiniteConfiguration)
    (N : ℕ) (Q P0 : ℤ) (ag : ∀ j, Q - 2 ≤ j → u j = fc74^[N] x j) (cu : FCClear Q u)
    (cp : FCClear Q (fc74^[N] x)) (hQ : Q ≤ P0) (np : FCNoPair P0 u)
    (hn : (B + 1 - P0).toNat = n) : ∃ m, ReachesWithHits (fc74^[g]) u m 0 := by
  induction n using Nat.strong_induction_on generalizing u N Q P0 with
  | _ n ih =>
    by_cases free : ∀ i, ¬ (u i = 1 ∧ u (i + 1) = 1)
    · exact fc74_finish g u fun _ i _ => free i
    have ne : (u.support.filter fun i => u i = 1 ∧ u (i + 1) = 1).Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.1 free
      obtain ⟨a, b⟩ := not_not.1 hi
      exact ⟨i, Finset.mem_filter.2
        ⟨Finsupp.mem_support_iff.2 (by rw [a]; exact one_ne_zero), a, b⟩⟩
    set P := (u.support.filter fun i => u i = 1 ∧ u (i + 1) = 1).min' ne with hP
    have pair : u P = 1 ∧ u (P + 1) = 1 := (Finset.mem_filter.1 (Finset.min'_mem _ ne)).2
    have npP : FCNoPair P u := fun j hj ⟨a, b⟩ => by
      refine absurd (Finset.min'_le _ j (Finset.mem_filter.2
        ⟨Finsupp.mem_support_iff.2 (by rw [a]; exact one_ne_zero), a, b⟩)) (not_le.2 hj)
    have P0P : P0 ≤ P := by
      by_contra c
      exact np P (by omega) pair
    have PB : P ≤ B := hB N P (by rw [← ag P (by omega)]; exact pair.1)
    by_cases gt : P0 < P
    · exact ih (B + 1 - P).toNat (by omega) u N Q P ag cu cp (by omega) npP rfl
    have run6 : ∀ (m : ℕ) (w : FiniteConfiguration),
        ReachesWithHits (fc74^[g]) u m w → (∃ k, ReachesWithHits (fc74^[g]) w k 0) →
        ∃ k, ReachesWithHits (fc74^[g]) u k 0 := by
      rintro m w r ⟨k, s⟩
      exact ⟨m + k, reachesWithHits_add_iff.2 ⟨w, r, s⟩⟩
    by_cases stays : ∀ m : ℕ, fc74^[m] u P = 1 ∧ fc74^[m] u (P + 1) = 1
    · set v := fc74^[g * 6] u with hv
      have six : 6 ≤ g * 6 := Nat.le_mul_of_pos_left 6 hg
      have pat := fc74_pattern stays _ six
      have vP := stays (g * 6)
      rw [← hv] at pat vP
      have npv : FCNoPair P v := fc74_noPair_iterate npP _
      set w := v.update (P + 1) 0 with hw
      have wat : ∀ i, w i = if i = P + 1 then 0 else v i := fun i => ph_update_apply v (P + 1) i 0
      have run : ReachesWithHits (fc74^[g]) u 6 w := by
        have := ph_flip (U := fc74^[g]) (reachesWithHits_iterate (fc74^[g]) u 5) (P + 1) 0
        rwa [← Function.iterate_succ_apply' (fc74^[g]), ← Function.iterate_mul] at this
      have npw : FCNoPair (P + 6) w := by
        rintro j hj ⟨a, b⟩
        have old : ∀ i, w i = 1 → i ≠ P + 1 ∧ v i = 1 := fun i hi => by
          rw [wat] at hi
          split_ifs at hi with c
          · exact absurd hi zero_ne_one
          · exact ⟨c, hi⟩
        obtain ⟨a1, a2⟩ := old _ a
        obtain ⟨b1, b2⟩ := old _ b
        rcases lt_trichotomy j P with lt | rfl | gt
        · exact npv j lt ⟨a2, b2⟩
        · exact b1 rfl
        have : j = P + 2 ∨ j = P + 3 ∨ j = P + 4 ∨ j = P + 5 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · rw [show P + 2 + 1 = P + 3 by ring, pat.1, a2] at b2
          exact absurd b2 (by decide)
        · rw [show P + 3 + 1 = P + 4 by ring, pat.2.1] at b2
          exact zero_ne_one b2
        · rw [pat.2.1] at a2
          exact zero_ne_one a2
        · rw [pat.2.2] at a2
          exact zero_ne_one a2
      have cw : FCClear (P + 6) w := by
        refine fc74_clear npw ?_ ?_
        · rw [show P + 6 - 2 = P + 4 by ring, wat, ite_eq_right (by omega), pat.2.1]
        · rw [show P + 6 - 1 = P + 5 by ring, wat, ite_eq_right (by omega), pat.2.2]
      set p' := fc74^[g * 6 + N] x with hp'
      have pp : p' = fc74^[g * 6] (fc74^[N] x) := by rw [hp', Function.iterate_add_apply]
      have vp : ∀ (m : ℕ) (j : ℤ), Q - 2 ≤ j → fc74^[m] u j = fc74^[m] (fc74^[N] x) j :=
        fun m => fc74_auto cu cp ag m
      have agw : ∀ j, P + 6 - 2 ≤ j → w j = p' j := fun j hj => by
        rw [wat, ite_eq_right (by omega), hv, pp]
        exact vp _ j (by omega)
      have cp' : FCClear (P + 6) p' := fun m => by
        have e : fc74^[m] p' = fc74^[m] (fc74^[g * 6] (fc74^[N] x)) := by rw [pp]
        have later := fc74_pattern stays (m + g * 6) (by omega)
        rw [e, ← Function.iterate_add_apply, show P + 6 - 2 = P + 4 by ring,
          show P + 6 - 1 = P + 5 by ring, ← vp _ _ (by omega), ← vp _ _ (by omega)]
        exact ⟨later.2.1, later.2.2⟩
      exact run6 6 w run (ih (B + 1 - (P + 6)).toNat (by omega) w (g * 6 + N) (P + 6) (P + 6)
        agw cw cp' le_rfl npw rfl)
    · obtain ⟨m, hm⟩ := not_forall.1 stays
      have big : m ≤ g * m := Nat.le_mul_of_pos_left m hg
      have gone : FCNoPair (P + 1) (fc74^[m] u) := fun j hj => by
        rcases (show j ≤ P by omega).lt_or_eq with lt | rfl
        · exact fc74_noPair_iterate npP m j lt
        · exact hm
      have gone' : FCNoPair (P + 1) (fc74^[g * m] u) := by
        rw [show g * m = (g * m - m) + m by omega, Function.iterate_add_apply]
        exact fc74_noPair_iterate gone _
      have run : ReachesWithHits (fc74^[g]) u m (fc74^[g * m] u) := by
        rw [Function.iterate_mul]
        exact reachesWithHits_iterate _ u m
      refine run6 m _ run (ih (B + 1 - (P + 1)).toNat (by omega) _ (g * m + N) Q (P + 1) ?_
        (fc74_clear_iterate cu _) ?_ (by omega) gone' rfl)
      · rw [Function.iterate_add_apply]
        exact fc74_auto cu cp ag _
      · rw [Function.iterate_add_apply]
        exact fc74_clear_iterate cp _

/-- **Rule `74` clears every finite state** under a flip after every `g`-th step, for every
`g ≥ 1`, and keeps it clear ([RuleSpace] §6). -/
theorem exists_forall_reachesWithHits_zero_f74 {g : ℕ} (hg : 0 < g) (x : FiniteConfiguration) :
    ∃ K, ∀ k, K ≤ k → ReachesWithHits ((LocalRule.finRule f74 hq74)^[g]) x k 0 := by
  have main : ∃ m, ReachesWithHits (fc74^[g]) x m 0 := by
    by_cases hx : x = 0
    · exact ⟨0, hx.symm⟩
    obtain ⟨a, ha⟩ := fc_first_exists hx
    have first : ∀ N, FCFirst a (fc74^[N] x) := fun N =>
      fc_iterate_keep (P := FCFirst a)
        (fun _ t => fc_first_step (hq := hq74) (by decide) t) ha N
    have hB : ∀ (N : ℕ) (i : ℤ), fc74^[N] x i = 1 → i ≤ a + (8 * diam x + 19 : ℕ) := by
      intro N i hi
      have width : ∀ (s : FiniteConfiguration) (i j : ℤ), s i ≠ 0 → s j ≠ 0 →
          i - j < diam s := by
        intro s i j hi hj
        have ne : s.support.Nonempty := ⟨i, Finsupp.mem_support_iff.2 hi⟩
        have := Finset.le_max' _ i (Finsupp.mem_support_iff.2 hi)
        have := Finset.min'_le _ j (Finsupp.mem_support_iff.2 hj)
        rw [FiniteConfiguration.diam, dite_eq_left ne]
        omega
      have e : ∀ j, fc74^[N] x j = (finRule f74 hq74)^[N] x (j - N) := fun j => by
        rw [fc_step_iterate, fc_translate_apply, mul_one]
      have h1 := width ((finRule f74 hq74)^[N] x) (i - N) (a - N)
        (by rw [← e, hi]; exact one_ne_zero) (by rw [← e, (first N).1]; exact one_ne_zero)
      have h2 := diam_iterate_le_f74 x N
      omega
    refine fc74_sweep hg x _ hB _ x 0 a a (fun _ _ => rfl) ?_ ?_ le_rfl ?_ rfl
    all_goals
      have np : FCNoPair a x := fun j hj ⟨p, _⟩ => by
        rw [ha.2 j hj] at p
        exact zero_ne_one p
    · exact fc74_clear np (ha.2 _ (by omega)) (ha.2 _ (by omega))
    · exact fc74_clear np (ha.2 _ (by omega)) (ha.2 _ (by omega))
    · exact np
  obtain ⟨m, r⟩ := main
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, k = m + t := ⟨k - m, by omega⟩
  have r' := ph_pad r t
  rw [← Function.iterate_mul, fc_pow_zero] at r'
  have := fc_unframe f74 hq74 1 g r'
  have z : ∀ a : ℤ, FiniteConfiguration.translate a 0 = (0 : FiniteConfiguration) := fun a => by
    ext i
    rw [fc_translate_apply]
    rfl
  rwa [z] at this

/-! ## Rule `246` -/

private noncomputable abbrev fc246 : FiniteConfiguration → FiniteConfiguration :=
  fcStep f246 hq246 (-1)

private theorem fc246_apply (w : FiniteConfiguration) (j : ℤ) :
    fc246 w j = f246 (w j) (w (j + 1)) (w (j + 2)) := fc_right_apply _ _ _ _

private theorem f246_one : ∀ b c : ZMod 2, f246 1 b c = 1 := by
  unfold f246 wolframRule; decide

private theorem fc246_set {w : FiniteConfiguration} {j : ℤ} (h : w j = 1) (n : ℕ) :
    fc246^[n] w j = 1 :=
  fc_iterate_keep (P := fun w : FiniteConfiguration => w j = 1)
    (fun w t => by rw [fc246_apply, t, f246_one]) h n

/-- The cells after `n` steps up to column `N` depend on the columns up to `N + 2 n`. -/
private theorem fc246_cone {a b : FiniteConfiguration} {N : ℤ} (n : ℕ)
    (h : ∀ j ≤ N + 2 * n, a j = b j) : ∀ j ≤ N, fc246^[n] a j = fc246^[n] b j := by
  induction n generalizing N with
  | zero => simpa using h
  | succ n ih =>
    intro j hj
    have h' : ∀ j ≤ N + 2 + 2 * (n : ℤ), a j = b j := fun j hj => h j (by push_cast; omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fc246_apply, fc246_apply,
      ih h' j (by omega), ih h' (j + 1) (by omega), ih h' (j + 2) (by omega)]

/-- The cells after `n` steps from column `d` on depend on the columns from `d` on. -/
private theorem fc246_after {a b : FiniteConfiguration} {d : ℤ} (h : ∀ j, d < j → a j = b j)
    (n : ℕ) : ∀ j, d < j → fc246^[n] a j = fc246^[n] b j := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro j hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fc246_apply, fc246_apply,
      ih j hj, ih (j + 1) (by omega), ih (j + 2) (by omega)]

/-- Agreement left of `K`, with columns `K - 2` and `K - 1` set in both. -/
private structure FCTwin (K : ℤ) (a b : FiniteConfiguration) : Prop where
  same : ∀ j < K, a j = b j
  a2 : a (K - 2) = 1
  a1 : a (K - 1) = 1
  b2 : b (K - 2) = 1
  b1 : b (K - 1) = 1

private theorem fc246_twin_step {K : ℤ} {a b : FiniteConfiguration} (h : FCTwin K a b) :
    FCTwin K (fc246 a) (fc246 b) := by
  have set : ∀ (w : FiniteConfiguration) (j : ℤ), w j = 1 → fc246 w j = 1 := fun w j e => by
    rw [fc246_apply, e, f246_one]
  refine ⟨fun j hj => ?_, set _ _ h.a2, set _ _ h.a1, set _ _ h.b2, set _ _ h.b1⟩
  by_cases c1 : j = K - 1
  · rw [c1, set _ _ h.a1, set _ _ h.b1]
  by_cases c2 : j = K - 2
  · rw [c2, set _ _ h.a2, set _ _ h.b2]
  rw [fc246_apply, fc246_apply, h.same j hj, h.same (j + 1) (by omega),
    h.same (j + 2) (by omega)]

private theorem fc246_twin {K : ℤ} {a b : FiniteConfiguration} (h : FCTwin K a b) (n : ℕ) :
    FCTwin K (fc246^[n] a) (fc246^[n] b) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact fc246_twin_step ih

/-- Flips right of the agreeing columns, from the right, make two runs equal. -/
private theorem fc246_merge (g : ℕ) (K : ℤ) (n : ℕ) (a b : FiniteConfiguration)
    (h : FCTwin K a b) (d : ∀ j, K + n ≤ j → a j = b j) :
    ∃ k z, ReachesWithHits (fc246^[g]) a k z ∧ ReachesWithHits (fc246^[g]) b k z := by
  induction n generalizing a b with
  | zero =>
    have : a = b := by
      ext j
      by_cases c : j < K
      · exact h.same j c
      · exact d j (by push_cast; omega)
    subst this
    exact ⟨0, a, rfl, rfl⟩
  | succ n ih =>
    have t := fc246_twin h g
    have up : ∀ w : FiniteConfiguration, ReachesWithHits (fc246^[g]) w 1
        ((fc246^[g] w).update (K + n) 1) := fun w =>
      ph_flip (U := fc246^[g]) (x := w) (y := w) (k := 0) rfl (K + n) 1
    have low : ∀ (w : FiniteConfiguration) (j : ℤ), j < K + n →
        (fc246^[g] w).update (K + n) 1 j = fc246^[g] w j := fun w j hj => by
      rw [ph_update_apply, ite_eq_right (by omega)]
    have t' : FCTwin K ((fc246^[g] a).update (K + n) 1) ((fc246^[g] b).update (K + n) 1) := by
      refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_⟩
      · rw [low _ _ (by omega), low _ _ (by omega), t.same j hj]
      · rw [low _ _ (by omega), t.a2]
      · rw [low _ _ (by omega), t.a1]
      · rw [low _ _ (by omega), t.b2]
      · rw [low _ _ (by omega), t.b1]
    obtain ⟨k, z, r1, r2⟩ := ih _ _ t' fun j hj => by
      rw [ph_update_apply, ph_update_apply]
      split_ifs with c
      · rfl
      exact fc246_after (d := K + n) (fun i hi => d i (by push_cast; omega)) g j (by omega)
    exact ⟨1 + k, z, reachesWithHits_add_iff.2 ⟨_, up a, r1⟩,
      reachesWithHits_add_iff.2 ⟨_, up b, r2⟩⟩

private theorem fc_below (S : Finset ℤ) (c : ℕ) : ∃ s : ℤ, ∀ i ∈ S, s + c < i := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨0, fun i hi => by rw [h] at hi; exact absurd hi (Finset.notMem_empty _)⟩
  · refine ⟨S.min' h - c - 1, fun i hi => ?_⟩
    have := Finset.min'_le _ i hi
    omega

private theorem fc_above (S : Finset ℤ) (c : ℤ) : ∃ e : ℤ, c < e ∧ ∀ i ∈ S, i < e := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨c + 1, by omega, fun i hi => by rw [h] at hi; exact absurd hi (Finset.notMem_empty _)⟩
  · refine ⟨max c (S.max' h) + 1, by omega, fun i hi => ?_⟩
    have := Finset.le_max' _ i hi
    omega

/-- **Rule `246` brings any two finite starts to one state** under a flip after every `g`-th step,
for every `g ≥ 1` ([RuleSpace] §6). -/
theorem exists_reachesWithHits_common_f246 {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f246 hq246)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f246 hq246)^[g]) y k z := by
  refine fc_common_unframe f246 hq246 (-1) g ?_
  change ∃ k z, ReachesWithHits (fc246^[g]) x k z ∧ ReachesWithHits (fc246^[g]) y k z
  obtain ⟨s, hs⟩ := fc_below ((fc246^[g] x).support ∪ (fc246^[g] y).support) (2 * g)
  have zero : ∀ w : FiniteConfiguration, (∀ i ∈ (fc246^[g] w).support, s + ((2 * g : ℕ) : ℤ) < i) →
      ∀ j ≤ s + 2 * (g : ℤ), (fc246^[g] w).update s 1 j = if j = s then 1 else 0 := by
    intro w hw j hj
    rw [ph_update_apply]
    split_ifs with c
    · rfl
    by_contra ne
    have := hw j (Finsupp.mem_support_iff.2 ne)
    push_cast at this
    omega
  set a0 := (fc246^[g] x).update s 1 with ha0
  set b0 := (fc246^[g] y).update s 1 with hb0
  have za := zero x fun i hi => hs i (Finset.mem_union_left _ hi)
  have zb := zero y fun i hi => hs i (Finset.mem_union_right _ hi)
  rw [← ha0] at za
  rw [← hb0] at zb
  have up : ∀ (w : FiniteConfiguration) (j : ℤ), ReachesWithHits (fc246^[g]) w 1
      ((fc246^[g] w).update j 1) := fun w j =>
    ph_flip (U := fc246^[g]) (x := w) (y := w) (k := 0) rfl j 1
  set a1 := (fc246^[g] a0).update (s + 1) 1 with ha1
  set b1 := (fc246^[g] b0).update (s + 1) 1 with hb1
  have set_s : ∀ w : FiniteConfiguration, w s = 1 → (fc246^[g] w).update (s + 1) 1 s = 1 :=
    fun w h => by rw [ph_update_apply, ite_eq_right (by omega), fc246_set h]
  have set_s1 : ∀ w : FiniteConfiguration, (fc246^[g] w).update (s + 1) 1 (s + 1) = 1 :=
    fun w => by rw [ph_update_apply, ite_eq_left rfl]
  have a0s : a0 s = 1 := by rw [za s (by omega), ite_eq_left rfl]
  have b0s : b0 s = 1 := by rw [zb s (by omega), ite_eq_left rfl]
  have twin : FCTwin (s + 2) a1 b1 := by
    have e2 : s + 2 - 2 = s := by ring
    have e1 : s + 2 - 1 = s + 1 := by ring
    refine ⟨fun j hj => ?_, by rw [e2]; exact set_s a0 a0s, by rw [e1]; exact set_s1 a0,
      by rw [e2]; exact set_s b0 b0s, by rw [e1]; exact set_s1 b0⟩
    rcases (show j ≤ s + 1 by omega).lt_or_eq with lt | rfl
    swap
    · rw [ha1, hb1, set_s1, set_s1]
    rw [ha1, hb1, ph_update_apply, ph_update_apply, ite_eq_right (by omega),
      ite_eq_right (by omega)]
    exact fc246_cone (N := s) g (fun i hi => by rw [za i hi, zb i hi]) j (by omega)
  obtain ⟨e, _, he⟩ := fc_above (a1.support ∪ b1.support) 0
  obtain ⟨k, z, r1, r2⟩ := fc246_merge g (s + 2) (e - (s + 2)).toNat a1 b1 twin fun j hj => by
    have z1 : a1 j = 0 := by
      by_contra c
      have := he j (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 c))
      omega
    have z2 : b1 j = 0 := by
      by_contra c
      have := he j (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 c))
      omega
    rw [z1, z2]
  exact ⟨1 + (1 + k), z,
    reachesWithHits_add_iff.2 ⟨a0, up x s, reachesWithHits_add_iff.2 ⟨a1, up a0 (s + 1), r1⟩⟩,
    reachesWithHits_add_iff.2 ⟨b0, up y s, reachesWithHits_add_iff.2 ⟨b1, up b0 (s + 1), r2⟩⟩⟩

/-! ## Rule `230` -/

private noncomputable abbrev fc230 : FiniteConfiguration → FiniteConfiguration :=
  fcStep f230 hq230 1

private theorem fc230_apply (w : FiniteConfiguration) (j : ℤ) :
    fc230 w j = f230 (w (j - 2)) (w (j - 1)) (w j) := fc_left_apply _ _ _ _

private theorem f230_zero : ∀ b c : ZMod 2, f230 0 b c = b + c := by
  unfold f230 wolframRule; decide

private theorem f230_top : ∀ a : ZMod 2, f230 a 1 0 = 1 := by
  unfold f230 wolframRule; decide

private theorem f230_pair : ∀ c : ZMod 2, f230 1 1 c = 1 := by
  unfold f230 wolframRule; decide

private theorem f230_or : ∀ b c : ZMod 2, ¬ (b = 0 ∧ c = 0) → f230 1 b c = 1 := by
  unfold f230 wolframRule; decide

private theorem f230_gap : ∀ a b c d : ZMod 2, f230 a b c = 0 → f230 b c d = 0 →
    b = 0 ∧ c = 0 ∧ d = 0 := by
  unfold f230 wolframRule; decide

private theorem fc230_gap {w : FiniteConfiguration} {i : ℤ} (a : fc230 w i = 0)
    (b : fc230 w (i + 1) = 0) : w (i - 1) = 0 ∧ w i = 0 ∧ w (i + 1) = 0 := by
  rw [fc230_apply] at a b
  rw [show i + 1 - 2 = i - 1 by ring, add_sub_cancel_right] at b
  exact f230_gap _ _ _ _ a b

/-- Two clear columns after `n` steps come from `n + 2` clear columns. -/
private theorem fc230_back (w : FiniteConfiguration) (n : ℕ) (i : ℤ)
    (a : fc230^[n] w i = 0) (b : fc230^[n] w (i + 1) = 0) :
    ∀ j, i - n ≤ j → j ≤ i + 1 → w j = 0 := by
  induction n generalizing w with
  | zero =>
    intro j h1 h2
    rcases (show j = i ∨ j = i + 1 by simp at h1; omega) with rfl | rfl
    exacts [a, b]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at a b
    have h := ih (fc230 w) a b
    intro j h1 h2
    push_cast at h1
    have key : ∀ k, i - n ≤ k → k ≤ i → w (k - 1) = 0 ∧ w k = 0 ∧ w (k + 1) = 0 :=
      fun k k1 k2 => fc230_gap (h k k1 (by omega)) (h (k + 1) (by omega) (by omega))
    by_cases c : j < i - n
    · rw [show j = i - n - 1 by omega]
      exact (key _ le_rfl (by omega)).1
    by_cases d : j ≤ i
    · exact (key j (by omega) d).2.1
    · rw [show j = i + 1 by omega]
      exact (key i (by omega) le_rfl).2.2

/-- The first set column is `s`, the last is `M`. -/
private structure FCSpan (s M : ℤ) (w : FiniteConfiguration) : Prop where
  first : FCFirst s w
  last : w M = 1
  above : ∀ j, M < j → w j = 0
  le : s ≤ M

private theorem fc230_first {s : ℤ} {w : FiniteConfiguration} (h : FCFirst s w) :
    FCFirst s (fc230 w) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [fc230_apply, h.2 (s - 2) (by omega), h.2 (s - 1) (by omega), f230_zero, zero_add, h.1]
  · rw [fc230_apply, h.2 (j - 2) (by omega), h.2 (j - 1) (by omega), h.2 j hj]
    exact hq230

private theorem fc230_span {s M : ℤ} {w : FiniteConfiguration} (h : FCSpan s M w) :
    FCSpan s (M + 1) (fc230 w) := by
  refine ⟨fc230_first h.first, ?_, fun j hj => ?_, by have := h.le; omega⟩
  · rw [fc230_apply, add_sub_cancel_right, h.last, h.above (M + 1) (by omega), f230_top]
  · rw [fc230_apply, h.above (j - 1) (by omega), h.above j (by omega)]
    rcases (show M + 2 ≤ j by omega).lt_or_eq with lt | rfl
    · rw [h.above (j - 2) (by omega)]
      exact hq230
    · rw [add_sub_cancel_right, h.last, show f230 1 0 0 = 0 by
        unfold f230 wolframRule; decide]

private theorem fc230_span_iterate {s M : ℤ} {w : FiniteConfiguration} (h : FCSpan s M w)
    (n : ℕ) : FCSpan s (M + n) (fc230^[n] w) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := fc230_span ih
    rwa [show M + n + 1 = M + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this

/-- No two adjacent clear columns from `s` to `M`. -/
private def FCGapless (s M : ℤ) (w : FiniteConfiguration) : Prop :=
  ∀ j, s ≤ j → j + 1 ≤ M → ¬ (w j = 0 ∧ w (j + 1) = 0)

private theorem fc230_gapless {s M : ℤ} {w : FiniteConfiguration} (sp : FCSpan s M w)
    (h : FCGapless s M w) : FCGapless s (M + 1) (fc230 w) := by
  rintro j h1 h2 ⟨a, b⟩
  obtain ⟨c, d, e⟩ := fc230_gap a b
  rcases (show j ≤ M by omega).lt_or_eq with lt | rfl
  · exact h j h1 (by omega) ⟨d, e⟩
  · rw [sp.last] at d
    exact one_ne_zero d

/-- Enough steps leave no two adjacent clear columns inside. -/
private theorem fc230_fill {s M : ℤ} {w : FiniteConfiguration} (h : FCSpan s M w) {n : ℕ}
    (hn : M - s ≤ n) : FCGapless s (M + n) (fc230^[n] w) := by
  rintro j h1 h2 ⟨a, b⟩
  have clear := fc230_back w n j a b
  by_cases c : j ≤ s + n
  · have := clear s (by omega) (by omega)
    rw [h.first.1] at this
    exact one_ne_zero this
  · have := h.le
    have := clear M (by omega) (by omega)
    rw [h.last] at this
    exact one_ne_zero this

/-- Agreement left of `N`, with columns `N - 2` and `N - 1` set in both. -/
private structure FCFront (s N M : ℤ) (a b : FiniteConfiguration) : Prop where
  twin : FCTwin N a b
  sa : FCSpan s M a
  sb : FCSpan s M b
  ga : FCGapless s M a
  gb : FCGapless s M b
  le : s ≤ N

/-- Once the front passes the last set column the two states are equal. -/
private theorem fc230_done {s N M : ℤ} {a b : FiniteConfiguration} (h : FCFront s N M a b)
    (le : M ≤ N) : a = b := by
  ext j
  by_cases c : j < N
  · exact h.twin.same j c
  by_cases d : j = M
  · rw [d, h.sa.last, h.sb.last]
  rw [h.sa.above j (by omega), h.sb.above j (by omega)]

private theorem fc230_front {s N M : ℤ} {a b : FiniteConfiguration} (h : FCFront s N M a b)
    (lt : N < M) : FCFront s (N + 2) (M + 1) (fc230 a) (fc230 b) := by
  have at_N : ∀ w : FiniteConfiguration, w (N - 2) = 1 → w (N - 1) = 1 → fc230 w N = 1 :=
    fun w p q => by rw [fc230_apply, p, q, f230_pair]
  have at_N1 : ∀ w : FiniteConfiguration, w (N - 1) = 1 → FCGapless s M w →
      fc230 w (N + 1) = 1 := fun w p gl => by
    have := h.le
    rw [fc230_apply, show N + 1 - 2 = N - 1 by ring, add_sub_cancel_right, p,
      f230_or _ _ (gl N h.le (by omega))]
  have e2 : N + 2 - 2 = N := by ring
  have e1 : N + 2 - 1 = N + 1 := by ring
  refine ⟨⟨fun j hj => ?_, by rw [e2]; exact at_N a h.twin.a2 h.twin.a1,
    by rw [e1]; exact at_N1 a h.twin.a1 h.ga, by rw [e2]; exact at_N b h.twin.b2 h.twin.b1,
    by rw [e1]; exact at_N1 b h.twin.b1 h.gb⟩, fc230_span h.sa,
    fc230_span h.sb, fc230_gapless h.sa h.ga, fc230_gapless h.sb h.gb, by have := h.le; omega⟩
  by_cases c1 : j = N + 1
  · rw [c1, at_N1 a h.twin.a1 h.ga, at_N1 b h.twin.b1 h.gb]
  by_cases c2 : j = N
  · rw [c2, at_N a h.twin.a2 h.twin.a1, at_N b h.twin.b2 h.twin.b1]
  rw [fc230_apply, fc230_apply, h.twin.same (j - 2) (by omega), h.twin.same (j - 1) (by omega),
    h.twin.same j (by omega)]

private theorem fc230_meet {s N M : ℤ} {a b : FiniteConfiguration} (h : FCFront s N M a b)
    {n : ℕ} (hn : M - N ≤ n) : fc230^[n] a = fc230^[n] b := by
  have inv : ∀ m : ℕ, fc230^[m] a = fc230^[m] b ∨
      FCFront s (N + 2 * m) (M + m) (fc230^[m] a) (fc230^[m] b) := by
    intro m
    induction m with
    | zero => right; simpa using h
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      rcases ih with e | f
      · exact Or.inl (congrArg _ e)
      by_cases c : M + m ≤ N + 2 * m
      · exact Or.inl (congrArg _ (fc230_done f c))
      right
      have := fc230_front f (by omega)
      rwa [show N + 2 * (m : ℤ) + 2 = N + 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show M + (m : ℤ) + 1 = M + ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
  rcases inv n with e | f
  · exact e
  · exact fc230_done f (by omega)

/-- **Rule `230` brings any two finite starts to one state** under a flip after every `g`-th step,
for every `g ≥ 1` ([RuleSpace] §6). -/
theorem exists_reachesWithHits_common_f230 {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f230 hq230)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f230 hq230)^[g]) y k z := by
  refine fc_common_unframe f230 hq230 1 g ?_
  change ∃ k z, ReachesWithHits (fc230^[g]) x k z ∧ ReachesWithHits (fc230^[g]) y k z
  have up : ∀ (w : FiniteConfiguration) (j : ℤ), ReachesWithHits (fc230^[g]) w 1
      ((fc230^[g] w).update j 1) := fun w j =>
    ph_flip (U := fc230^[g]) (x := w) (y := w) (k := 0) rfl j 1
  -- a common first column
  obtain ⟨s, hs⟩ := fc_below ((fc230^[g] x).support ∪ (fc230^[g] y).support) 0
  set a0 := (fc230^[g] x).update s 1 with ha0
  set b0 := (fc230^[g] y).update s 1 with hb0
  have first : ∀ w : FiniteConfiguration, (∀ i ∈ (fc230^[g] w).support, s + ((0 : ℕ) : ℤ) < i) →
      FCFirst s ((fc230^[g] w).update s 1) := by
    intro w hw
    refine ⟨by rw [ph_update_apply, ite_eq_left rfl], fun j hj => ?_⟩
    rw [ph_update_apply, ite_eq_right (by omega)]
    by_contra ne
    have := hw j (Finsupp.mem_support_iff.2 ne)
    push_cast at this
    omega
  have fa : FCFirst s a0 := first x fun i hi => hs i (Finset.mem_union_left _ hi)
  have fb : FCFirst s b0 := first y fun i hi => hs i (Finset.mem_union_right _ hi)
  -- a common last column
  obtain ⟨e, se, he⟩ := fc_above ((fc230^[g] a0).support ∪ (fc230^[g] b0).support) s
  set a1 := (fc230^[g] a0).update e 1 with ha1
  set b1 := (fc230^[g] b0).update e 1 with hb1
  have span : ∀ w : FiniteConfiguration, FCFirst s w → (∀ i ∈ (fc230^[g] w).support, i < e) →
      FCSpan s e ((fc230^[g] w).update e 1) := by
    intro w fw hw
    have f' : FCFirst s (fc230^[g] w) :=
      fc_iterate_keep (P := FCFirst s) (fun _ t => fc230_first t) fw g
    refine ⟨⟨?_, fun j hj => ?_⟩, by rw [ph_update_apply, ite_eq_left rfl], fun j hj => ?_,
      by omega⟩
    · rw [ph_update_apply, ite_eq_right (by omega), f'.1]
    · rw [ph_update_apply, ite_eq_right (by omega), f'.2 j hj]
    · rw [ph_update_apply, ite_eq_right (by omega)]
      by_contra ne
      have := hw j (Finsupp.mem_support_iff.2 ne)
      omega
  have sa : FCSpan s e a1 := span a0 fa fun i hi => he i (Finset.mem_union_left _ hi)
  have sb : FCSpan s e b1 := span b0 fb fun i hi => he i (Finset.mem_union_right _ hi)
  -- wait until no two adjacent clear columns are left inside
  set n := (e - s).toNat with hn
  set a2 := fc230^[g * n] a1 with ha2
  set b2 := fc230^[g * n] b1 with hb2
  have big : n ≤ g * n := Nat.le_mul_of_pos_left n hg
  have wait : ∀ w : FiniteConfiguration,
      ReachesWithHits (fc230^[g]) w n (fc230^[g * n] w) := fun w => by
    rw [Function.iterate_mul]
    exact reachesWithHits_iterate _ w n
  have sa2 : FCSpan s (e + (g * n : ℕ)) a2 := fc230_span_iterate sa _
  have sb2 : FCSpan s (e + (g * n : ℕ)) b2 := fc230_span_iterate sb _
  have ga2 : FCGapless s (e + (g * n : ℕ)) a2 := fc230_fill sa (by omega)
  have gb2 : FCGapless s (e + (g * n : ℕ)) b2 := fc230_fill sb (by omega)
  -- the flip that sets the second column
  set M : ℤ := e + (g * n : ℕ) + g with hM
  set a3 := (fc230^[g] a2).update (s + 1) 1 with ha3
  set b3 := (fc230^[g] b2).update (s + 1) 1 with hb3
  have sM : s + 1 < M := by omega
  have third : ∀ w : FiniteConfiguration, FCSpan s (e + (g * n : ℕ)) w →
      FCGapless s (e + (g * n : ℕ)) w →
      FCSpan s M ((fc230^[g] w).update (s + 1) 1) ∧
        FCGapless s M ((fc230^[g] w).update (s + 1) 1) := by
    intro w sw gw
    have s' : FCSpan s M (fc230^[g] w) := fc230_span_iterate sw g
    have g' : FCGapless s M (fc230^[g] w) := by
      have : ∀ m : ℕ, FCGapless s (e + (g * n : ℕ) + m) (fc230^[m] w) := by
        intro m
        induction m with
        | zero => simpa using gw
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          have := fc230_gapless (fc230_span_iterate sw m) ih
          rwa [show e + ((g * n : ℕ) : ℤ) + m + 1
            = e + ((g * n : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this
      exact this g
    have old : ∀ j, j ≠ s + 1 → (fc230^[g] w).update (s + 1) 1 j = fc230^[g] w j := fun j hj => by
      rw [ph_update_apply, ite_eq_right hj]
    refine ⟨⟨⟨?_, fun j hj => ?_⟩, ?_, fun j hj => ?_, s'.le⟩, fun j h1 h2 ⟨p, q⟩ => ?_⟩
    · rw [old _ (by omega), s'.first.1]
    · rw [old _ (by omega), s'.first.2 j hj]
    · rw [old _ (by omega), s'.last]
    · rw [old _ (by omega), s'.above j hj]
    · have keep : ∀ i, (fc230^[g] w).update (s + 1) 1 i = 0 → fc230^[g] w i = 0 := fun i hi => by
        rw [ph_update_apply] at hi
        split_ifs at hi with c
        · exact absurd hi one_ne_zero
        · exact hi
      exact g' j h1 h2 ⟨keep _ p, keep _ q⟩
  obtain ⟨sa3, ga3⟩ := third a2 sa2 ga2
  obtain ⟨sb3, gb3⟩ := third b2 sb2 gb2
  have set1 : ∀ w : FiniteConfiguration, (fc230^[g] w).update (s + 1) 1 (s + 1) = 1 := fun w => by
    rw [ph_update_apply, ite_eq_left rfl]
  have front : FCFront s (s + 2) M a3 b3 := by
    have e2 : s + 2 - 2 = s := by ring
    have e1 : s + 2 - 1 = s + 1 := by ring
    refine ⟨⟨fun j hj => ?_, by rw [e2]; exact sa3.first.1, by rw [e1]; exact set1 a2,
      by rw [e2]; exact sb3.first.1, by rw [e1]; exact set1 b2⟩, sa3, sb3, ga3, gb3, by omega⟩
    rcases (show j ≤ s + 1 by omega).lt_or_eq with lt | rfl
    swap
    · rw [ha3, hb3, set1, set1]
    rcases (show j ≤ s by omega).lt_or_eq with lt | rfl
    · rw [sa3.first.2 j lt, sb3.first.2 j lt]
    · rw [sa3.first.1, sb3.first.1]
  -- and wait until the front reaches the last column
  set m := (M - (s + 2)).toNat with hm
  have bigm : m ≤ g * m := Nat.le_mul_of_pos_left m hg
  have meet : fc230^[g * m] a3 = fc230^[g * m] b3 := fc230_meet front (by omega)
  have runa : ReachesWithHits (fc230^[g]) x (1 + (1 + (n + (1 + m)))) (fc230^[g * m] a3) :=
    reachesWithHits_add_iff.2 ⟨a0, up x s, reachesWithHits_add_iff.2 ⟨a1, up a0 e,
      reachesWithHits_add_iff.2 ⟨a2, wait a1, reachesWithHits_add_iff.2
        ⟨a3, up a2 (s + 1), by
          rw [Function.iterate_mul]; exact reachesWithHits_iterate _ _ m⟩⟩⟩⟩
  have runb : ReachesWithHits (fc230^[g]) y (1 + (1 + (n + (1 + m)))) (fc230^[g * m] b3) :=
    reachesWithHits_add_iff.2 ⟨b0, up y s, reachesWithHits_add_iff.2 ⟨b1, up b0 e,
      reachesWithHits_add_iff.2 ⟨b2, wait b1, reachesWithHits_add_iff.2
        ⟨b3, up b2 (s + 1), by
          rw [Function.iterate_mul]; exact reachesWithHits_iterate _ _ m⟩⟩⟩⟩
  exact ⟨_, _, runa, meet ▸ runb⟩

/-! ## By number -/

/-- **The elementary rules with a common state, by number**: at the rules of
`exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded` and at `26`, `58`, `74`, `82`, `88`,
`114`, `154`, `186`, `188`, `190`, `210`, `230`, `242` and `246`, any two finite starts are brought
to one state under a flip after every `g`-th step, for every `g ≥ 1` ([RuleSpace] §6). -/
theorem exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn {n : Fin 256}
    (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (h : (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∨
      n ∈ ({6, 14, 18, 20, 26, 28, 38, 46, 50, 52, 58, 60, 70, 74, 78, 82, 84, 88, 90, 92, 102,
        114, 116, 134, 142, 146, 148, 154, 156, 166, 174, 178, 180, 186, 188, 190, 198, 202, 206,
        210, 212, 216, 218, 220, 222, 230, 234, 238, 242, 244, 246, 248, 250, 252,
        254} : Finset (Fin 256)))
    {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z := by
  have same : ∀ (f : LocalRule) (hf : f 0 0 0 = 0), f = LocalRule.ofWolfram n →
      (∀ u v : FiniteConfiguration,
        ∃ k z, ReachesWithHits ((LocalRule.finRule f hf)^[g]) u k z ∧
          ReachesWithHits ((LocalRule.finRule f hf)^[g]) v k z) →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z := by
    intro f hf e H
    subst e
    exact H x y
  have cols : ∀ (f : LocalRule) (hf : f 0 0 0 = 0), (∀ b c, f 0 b c = c) → f 1 1 0 = 0 →
      f 1 0 0 = 1 → ∀ u v : FiniteConfiguration,
        ∃ k z, ReachesWithHits ((LocalRule.finRule f hf)^[g]) u k z ∧
          ReachesWithHits ((LocalRule.finRule f hf)^[g]) v k z :=
    fun f hf a b c u v => exists_reachesWithHits_common_of_fixedColumns f hf a b c hg u v
  have c26 := cols f26 (by unfold f26; decide) (by unfold f26; decide) (by unfold f26; decide)
    (by unfold f26; decide)
  have c58 := cols f58 hq58 (by unfold f58 wolframRule; decide)
    (by unfold f58 wolframRule; decide) (by unfold f58 wolframRule; decide)
  have c154 := cols f154 hq154 (by unfold f154; decide) (by unfold f154; decide)
    (by unfold f154; decide)
  have c186 := cols f186 hq186 (by unfold f186 wolframRule; decide)
    (by unfold f186 wolframRule; decide) (by unfold f186 wolframRule; decide)
  have c74 : ∀ u v : FiniteConfiguration,
      ∃ k z, ReachesWithHits ((LocalRule.finRule f74 hq74)^[g]) u k z ∧
        ReachesWithHits ((LocalRule.finRule f74 hq74)^[g]) v k z := fun u v => by
    obtain ⟨K, hK⟩ := exists_forall_reachesWithHits_zero_f74 hg u
    obtain ⟨L, hL⟩ := exists_forall_reachesWithHits_zero_f74 hg v
    exact ⟨max K L, 0, hK _ (le_max_left _ _), hL _ (le_max_right _ _)⟩
  have c246 : ∀ u v : FiniteConfiguration,
      ∃ k z, ReachesWithHits ((LocalRule.finRule f246 hq246)^[g]) u k z ∧
        ReachesWithHits ((LocalRule.finRule f246 hq246)^[g]) v k z :=
    fun u v => exists_reachesWithHits_common_f246 hg u v
  have c230 : ∀ u v : FiniteConfiguration,
      ∃ k z, ReachesWithHits ((LocalRule.finRule f230 hq230)^[g]) u k z ∧
        ReachesWithHits ((LocalRule.finRule f230 hq230)^[g]) v k z :=
    fun u v => exists_reachesWithHits_common_f230 hg u v
  have e26 : f26 = LocalRule.ofWolfram 26 := LocalRule.ofWolfram_26.symm
  have e74 : f74 = LocalRule.ofWolfram 74 := LocalRule.ofWolfram_74.symm
  have e154 : f154 = LocalRule.ofWolfram 154 := LocalRule.ofWolfram_154.symm
  have e58 : f58 = LocalRule.ofWolfram 58 := by
    funext a b c; revert a b c; unfold f58 wolframRule; decide +kernel
  have e186 : f186 = LocalRule.ofWolfram 186 := by
    funext a b c; revert a b c; unfold f186 wolframRule; decide +kernel
  have e246 : f246 = LocalRule.ofWolfram 246 := by
    funext a b c; revert a b c; unfold f246 wolframRule; decide +kernel
  have e230 : f230 = LocalRule.ofWolfram 230 := by
    funext a b c; revert a b c; unfold f230 wolframRule; decide +kernel
  have mirror : ∀ (f : LocalRule) (hf : f 0 0 0 = 0),
      (∀ u v : FiniteConfiguration,
        ∃ k z, ReachesWithHits ((LocalRule.finRule f hf)^[g]) u k z ∧
          ReachesWithHits ((LocalRule.finRule f hf)^[g]) v k z) →
      LocalRule.mirrorRule f = LocalRule.ofWolfram n →
      ∃ k z, ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) x k z ∧
        ReachesWithHits ((LocalRule.finRule (LocalRule.ofWolfram n) hq)^[g]) y k z :=
    fun f hf H e => same (LocalRule.mirrorRule f) hf e
      (exists_reachesWithHits_common_mirrorRule f hf g H)
  have num : ∀ (f : LocalRule) (m : Fin 256), f = LocalRule.ofWolfram m →
      (∀ a b c, LocalRule.mirrorRule (LocalRule.ofWolfram m) a b c
        = LocalRule.ofWolfram n a b c) → LocalRule.mirrorRule f = LocalRule.ofWolfram n :=
    fun f m e t => by
      rw [e]
      funext a b c
      exact t a b c
  by_cases h26 : n = 26
  · subst h26; exact same f26 (by unfold f26; decide) e26 c26
  by_cases h58 : n = 58
  · subst h58; exact same f58 hq58 e58 c58
  by_cases h154 : n = 154
  · subst h154; exact same f154 hq154 e154 c154
  by_cases h186 : n = 186
  · subst h186; exact same f186 hq186 e186 c186
  by_cases h74 : n = 74
  · subst h74; exact same f74 hq74 e74 c74
  by_cases h246 : n = 246
  · subst h246; exact same f246 hq246 e246 c246
  by_cases h230 : n = 230
  · subst h230; exact same f230 hq230 e230 c230
  by_cases h82 : n = 82
  · subst h82
    exact mirror f26 (by unfold f26; decide) c26
      (num f26 26 e26 (by unfold LocalRule.mirrorRule; decide +kernel))
  by_cases h114 : n = 114
  · subst h114
    exact mirror f58 hq58 c58 (num f58 58 e58 (by unfold LocalRule.mirrorRule; decide +kernel))
  by_cases h210 : n = 210
  · subst h210
    exact mirror f154 hq154 c154
      (num f154 154 e154 (by unfold LocalRule.mirrorRule; decide +kernel))
  by_cases h242 : n = 242
  · subst h242
    exact mirror f186 hq186 c186
      (num f186 186 e186 (by unfold LocalRule.mirrorRule; decide +kernel))
  by_cases h88 : n = 88
  · subst h88
    exact mirror f74 hq74 c74 (num f74 74 e74 (by unfold LocalRule.mirrorRule; decide +kernel))
  by_cases h190 : n = 190
  · subst h190
    exact mirror f246 hq246 c246
      (num f246 246 e246 (by unfold LocalRule.mirrorRule; decide +kernel))
  by_cases h188 : n = 188
  · subst h188
    exact mirror f230 hq230 c230
      (num f230 230 e230 (by unfold LocalRule.mirrorRule; decide +kernel))
  refine exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded hq
    (h.imp_right (Or.imp_right fun m => ?_)) hg x y
  have key : ∀ n : Fin 256, n ≠ 26 → n ≠ 58 → n ≠ 154 → n ≠ 186 → n ≠ 74 → n ≠ 246 →
      n ≠ 230 → n ≠ 82 → n ≠ 114 → n ≠ 210 → n ≠ 242 → n ≠ 88 → n ≠ 190 → n ≠ 188 →
      n ∈ ({6, 14, 18, 20, 26, 28, 38, 46, 50, 52, 58, 60, 70, 74, 78, 82, 84, 88, 90, 92, 102,
        114, 116, 134, 142, 146, 148, 154, 156, 166, 174, 178, 180, 186, 188, 190, 198, 202, 206,
        210, 212, 216, 218, 220, 222, 230, 234, 238, 242, 244, 246, 248, 250, 252,
        254} : Finset (Fin 256)) →
      n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 78, 84, 90, 92, 102, 116, 134, 142, 146, 148,
        156, 166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248, 250,
        252, 254} : Finset (Fin 256)) := by decide +kernel
  exact key n h26 h58 h154 h186 h74 h246 h230 h82 h114 h210 h242 h88 h190 h188 m

/-- The hypotheses of `exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn` hold together
at rule `26`, which meets neither of the first two alternatives. -/
theorem exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn_nonvacuous :
    ∃ (n : Fin 256) (g : ℕ), n = 26 ∧ LocalRule.ofWolfram n 0 0 0 = 0 ∧
      ¬ (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∧
      ¬ (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∧
      n ∈ ({6, 14, 18, 20, 26, 28, 38, 46, 50, 52, 58, 60, 70, 74, 78, 82, 84, 88, 90, 92, 102,
        114, 116, 134, 142, 146, 148, 154, 156, 166, 174, 178, 180, 186, 188, 190, 198, 202, 206,
        210, 212, 216, 218, 220, 222, 230, 234, 238, 242, 244, 246, 248, 250, 252,
        254} : Finset (Fin 256)) ∧ 0 < g :=
  ⟨26, 1, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide, one_pos⟩

/-- **Exactly `111` of the elementary rules** are of the kinds of
`exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn`. -/
theorem card_common_rules_of_mem_or_fixedColumn :
    (Finset.univ.filter fun n : Fin 256 =>
      LocalRule.ofWolfram n 0 0 0 = 0 ∧
        ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
          (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
            ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤
              (LocalRule.ofWolfram m a b c).val) ∨
          n ∈ ({6, 14, 18, 20, 26, 28, 38, 46, 50, 52, 58, 60, 70, 74, 78, 82, 84, 88, 90, 92, 102,
            114, 116, 134, 142, 146, 148, 154, 156, 166, 174, 178, 180, 186, 188, 190, 198, 202,
            206, 210, 212, 216, 218, 220, 222, 230, 234, 238, 242, 244, 246, 248, 250, 252,
            254} : Finset (Fin 256)))).card = 111 := by
  decide +kernel

end ECA

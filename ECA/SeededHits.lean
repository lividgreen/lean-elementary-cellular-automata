module

public import Batteries.Tactic.OpenPrivate
public import ECA.BoundedHits
import all ECA.PatchHits

/-!
# Rules `78` and `92` bring any two starts to one state under rare flips
([RuleSpace] §6)

A rule is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`. At the rules `78` and `92`, mirror images of each other, any two finite
starts can be brought to one state, for every `g ≥ 1`.

* `f78`, `hq78`, `f78_values` — rule `78`, `b + c + b c + a c`; `LocalRule.ofWolfram_78` is its
  Wolfram number.
* `exists_reachesWithHits_common_f78` — any two starts at rule `78`.
* `exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded` — by number, with the rules of
  `exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded`; there are `97` of them
  (`card_common_rules_of_mem_or_seeded`).

A set cell followed by a clear cell stays at rule `78`. One flip far to the left of both starts
makes such a pair, the same in both runs, and everything left of it is then the run of a lone cell.
Between that pair and the last set cell, a run settles into blocks `10` and `110`, and a flip at the
rightmost `110` moves it to the right until only `10` blocks are left.
-/

open private ph_update_apply ph_flip ph_pad from ECA.PatchHits

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## Rule `78` -/

/-- Rule `78`: `b + c + b c + a c`. -/
def f78 : LocalRule := fun a b c => b + c + b * c + a * c

/-- Quiescence of `f78`. -/
theorem hq78 : f78 0 0 0 = 0 := by decide

/-- The eight values of `f78` in the order `000, 001, 010, 011, 100, 101, 110, 111`, which is
rule `78`. -/
theorem f78_values : f78 0 0 0 = 0 ∧ f78 0 0 1 = 1 ∧ f78 0 1 0 = 1 ∧ f78 0 1 1 = 1 ∧
    f78 1 0 0 = 0 ∧ f78 1 0 1 = 0 ∧ f78 1 1 0 = 1 ∧ f78 1 1 1 = 0 := by decide

/-- Wolfram number `78` is the rule `f78`. -/
theorem LocalRule.ofWolfram_78 : LocalRule.ofWolfram 78 = f78 := by
  funext a b c
  revert a b c
  decide

/-! ## One step, and the pairs that stay -/

private theorem sh_zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private noncomputable abbrev shStep : FiniteConfiguration → FiniteConfiguration := finRule f78 hq78

private theorem sh_apply (w : FiniteConfiguration) (i : ℤ) :
    shStep w i = f78 (w (i - 1)) (w i) (w (i + 1)) := finRule_apply _ _ _ _

private theorem sh_of_001 {w : FiniteConfiguration} {i : ℤ} (a : w (i - 1) = 0) (b : w i = 0)
    (c : w (i + 1) = 1) : shStep w i = 1 := by
  rw [sh_apply, a, b, c]; decide

private theorem sh_of_111 {w : FiniteConfiguration} {i : ℤ} (a : w (i - 1) = 1) (b : w i = 1)
    (c : w (i + 1) = 1) : shStep w i = 0 := by
  rw [sh_apply, a, b, c]; decide

private theorem sh_same {w : FiniteConfiguration} {i : ℤ}
    (h1 : ¬ (w (i - 1) = 0 ∧ w i = 0 ∧ w (i + 1) = 1))
    (h2 : ¬ (w (i - 1) = 1 ∧ w i = 1 ∧ w (i + 1) = 1)) : shStep w i = w i := by
  have key : ∀ a b c : ZMod 2, ¬ (a = 0 ∧ b = 0 ∧ c = 1) → ¬ (a = 1 ∧ b = 1 ∧ c = 1) →
      f78 a b c = b := by decide
  rw [sh_apply]
  exact key _ _ _ h1 h2

/-- A set cell followed by a clear cell stays. -/
private theorem sh_pair {w : FiniteConfiguration} {i : ℤ} (h : w i = 1) (h' : w (i + 1) = 0) :
    shStep w i = 1 ∧ shStep w (i + 1) = 0 := by
  have k1 : ∀ a : ZMod 2, f78 a 1 0 = 1 := by decide
  have k2 : ∀ c : ZMod 2, f78 1 0 c = 0 := by decide
  constructor
  · rw [sh_apply, h, h', k1]
  · rw [sh_apply, add_sub_cancel_right, h, h', k2]

/-! ## Agreement on one side of a pair -/

/-- A pair at `s`, the same cells up to `s + 1`. -/
private structure SHLeft (s : ℤ) (a b : FiniteConfiguration) : Prop where
  one : a s = 1
  zero : a (s + 1) = 0
  same : ∀ i ≤ s + 1, a i = b i

private theorem SHLeft.step {s : ℤ} {a b : FiniteConfiguration} (h : SHLeft s a b) :
    SHLeft s (shStep a) (shStep b) := by
  have pa := sh_pair h.one h.zero
  have pb := sh_pair (w := b) (i := s) (by rw [← h.same s (by omega)]; exact h.one)
    (by rw [← h.same (s + 1) le_rfl]; exact h.zero)
  refine ⟨pa.1, pa.2, fun i hi => ?_⟩
  rcases hi.lt_or_eq with hi | rfl
  · rw [sh_apply, sh_apply, h.same (i - 1) (by omega), h.same i (by omega),
      h.same (i + 1) (by omega)]
  · rw [pa.2, pb.2]

private theorem SHLeft.iterate {s : ℤ} {a b : FiniteConfiguration} (h : SHLeft s a b) (n : ℕ) :
    SHLeft s (shStep^[n] a) (shStep^[n] b) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.step

private theorem SHLeft.blocks {s : ℤ} {a b : FiniteConfiguration} (h : SHLeft s a b) (g n : ℕ) :
    SHLeft s ((shStep^[g])^[n] a) ((shStep^[g])^[n] b) := by
  rw [← Function.iterate_mul]
  exact h.iterate _

private theorem SHLeft.rfl' {s : ℤ} {a : FiniteConfiguration} (h1 : a s = 1)
    (h0 : a (s + 1) = 0) : SHLeft s a a := ⟨h1, h0, fun _ _ => rfl⟩

/-- Two states with a pair at `s` that agree from `s` on still agree from `s` on after a step. -/
private theorem sh_right_step {s : ℤ} {a b : FiniteConfiguration} (h1 : a s = 1)
    (h0 : a (s + 1) = 0) (h : ∀ i, s ≤ i → a i = b i) :
    ∀ i, s ≤ i → shStep a i = shStep b i := by
  intro i hi
  rcases hi.lt_or_eq with hi | rfl
  · rw [sh_apply, sh_apply, h (i - 1) (by omega), h i (by omega), h (i + 1) (by omega)]
  · rw [(sh_pair h1 h0).1, (sh_pair (w := b) (i := s) (by rw [← h s le_rfl]; exact h1)
      (by rw [← h (s + 1) (by omega)]; exact h0)).1]

/-! ## The stretch from the pair to the last set cell -/

/-- A pair at `s` and the last set cell at `R`. -/
private structure SHTail (s R : ℤ) (w : FiniteConfiguration) : Prop where
  one : w s = 1
  zero : w (s + 1) = 0
  le : s ≤ R
  last : w R = 1
  beyond : ∀ i, R < i → w i = 0

private theorem SHTail.step {s R : ℤ} {w : FiniteConfiguration} (h : SHTail s R w) :
    SHTail s R (shStep w) := by
  have p := sh_pair h.one h.zero
  have q := sh_pair h.last (h.beyond _ (by omega))
  refine ⟨p.1, p.2, h.le, q.1, fun i hi => ?_⟩
  rcases (show R + 1 ≤ i by omega).lt_or_eq with hi' | rfl
  · rw [sh_apply, h.beyond (i - 1) (by omega), h.beyond i (by omega),
      h.beyond (i + 1) (by omega), hq78]
  · exact q.2

private theorem SHTail.iterate {s R : ℤ} {w : FiniteConfiguration} (h : SHTail s R w) (n : ℕ) :
    SHTail s R (shStep^[n] w) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step

/-- No step changes a cell from `s` on. -/
private def SHFixed (s : ℤ) (w : FiniteConfiguration) : Prop := ∀ i, s ≤ i → shStep w i = w i

private theorem sh_fixed_iterate {s : ℤ} {w : FiniteConfiguration} (h1 : w s = 1)
    (h0 : w (s + 1) = 0) (h : SHFixed s w) (n : ℕ) : ∀ i, s ≤ i → (shStep^[n] w) i = w i := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply]
    have p := sh_pair h1 h0
    have : ∀ j, s ≤ j → (shStep^[n] (shStep w)) j = (shStep^[n] w) j := by
      clear ih hi i
      suffices ∀ m, (∀ j, s ≤ j → (shStep^[m] (shStep w)) j = (shStep^[m] w) j) ∧
          (shStep^[m] w) s = 1 ∧ (shStep^[m] w) (s + 1) = 0 from (this n).1
      intro m
      induction m with
      | zero => exact ⟨h, h1, h0⟩
      | succ m ihm =>
        obtain ⟨e, a, b⟩ := ihm
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have q := sh_pair a b
        refine ⟨sh_right_step ?_ ?_ e, q.1, q.2⟩
        · rw [e s le_rfl]; exact a
        · rw [e (s + 1) (by omega)]; exact b
    rw [this i hi, ih i hi]

/-- A state with no two clear cells and no three set cells in a row between `s` and `R` is
fixed. -/
private theorem sh_fixed_of {s R : ℤ} {w : FiniteConfiguration} (h : SHTail s R w)
    (h00 : ∀ i, s ≤ i → i < R → ¬ (w i = 0 ∧ w (i + 1) = 0))
    (h111 : ∀ i, s ≤ i → ¬ (w i = 1 ∧ w (i + 1) = 1 ∧ w (i + 1 + 1) = 1)) : SHFixed s w := by
  intro i hi
  rcases hi.lt_or_eq with hi | rfl
  swap
  · rw [(sh_pair h.one h.zero).1, h.one]
  by_cases hR : R < i
  · rw [h.step.beyond i hR, h.beyond i hR]
  refine sh_same (fun ⟨a, b, _⟩ => ?_) (fun ⟨a, b, c⟩ => ?_)
  · refine h00 (i - 1) (by omega) (by omega) ⟨a, ?_⟩
    rwa [sub_add_cancel]
  · refine h111 (i - 1) (by omega) ?_
    rw [sub_add_cancel]
    exact ⟨a, b, c⟩

private theorem sh_no111_of_fixed {s : ℤ} {w : FiniteConfiguration} (h : SHFixed s w) (i : ℤ)
    (hi : s ≤ i) : ¬ (w i = 1 ∧ w (i + 1) = 1 ∧ w (i + 1 + 1) = 1) := by
  intro ⟨a, b, c⟩
  have := h (i + 1) (by omega)
  rw [sh_of_111 (by rwa [add_sub_cancel_right]) b c, b] at this
  exact zero_ne_one this

private theorem sh_no00_of_fixed {s R : ℤ} {w : FiniteConfiguration} (ht : SHTail s R w)
    (h : SHFixed s w) (i : ℤ) (hi : s ≤ i) (hR : i < R) : ¬ (w i = 0 ∧ w (i + 1) = 0) := by
  intro ⟨a, b⟩
  have zeros : ∀ n : ℕ, w (i + n) = 0 ∧ w (i + n + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using ⟨a, b⟩
    | succ n ih =>
      obtain ⟨c, d⟩ := ih
      rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
      refine ⟨d, (sh_zmod2 _).resolve_right fun e => ?_⟩
      have := h (i + n + 1) (by omega)
      rw [sh_of_001 (by rwa [add_sub_cancel_right]) d e, d] at this
      exact one_ne_zero this
  have := (zeros (R - i).toNat).1
  rw [show i + ((R - i).toNat : ℤ) = R by omega, ht.last] at this
  exact one_ne_zero this

/-! ## Settling -/

/-- The cells from `s` to `R` in no pair. -/
private def shFree (s R : ℤ) (w : FiniteConfiguration) : Finset ℤ :=
  (Finset.Icc s R).filter fun i => w i = 0 ∧ w (i - 1) = 0 ∨ w i = 1 ∧ w (i + 1) = 1

/-- The clear cells from `s` to `R` in no pair. -/
private def shClear (s R : ℤ) (w : FiniteConfiguration) : Finset ℤ :=
  (Finset.Icc s R).filter fun i => w i = 0 ∧ w (i - 1) = 0

private def shMeasure (s R : ℤ) (w : FiniteConfiguration) : ℕ :=
  (shFree s R w).card * ((Finset.Icc s R).card + 1) + (shClear s R w).card

private theorem sh_free_step (s R : ℤ) (w : FiniteConfiguration) :
    shFree s R (shStep w) ⊆ shFree s R w := by
  intro i hi
  obtain ⟨hI, h⟩ := Finset.mem_filter.1 hi
  refine Finset.mem_filter.2 ⟨hI, ?_⟩
  by_contra hc
  rcases sh_zmod2 (w i) with e | e
  · have e' : w (i - 1) = 1 := (sh_zmod2 _).resolve_left fun z => hc (Or.inl ⟨e, z⟩)
    have p := sh_pair (w := w) (i := i - 1) e' (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at p
    rcases h with ⟨_, z⟩ | ⟨z, _⟩
    · rw [p.1] at z; exact one_ne_zero z
    · rw [p.2] at z; exact zero_ne_one z
  · have e' : w (i + 1) = 0 := (sh_zmod2 _).resolve_right fun z => hc (Or.inr ⟨e, z⟩)
    have p := sh_pair e e'
    rcases h with ⟨z, _⟩ | ⟨_, z⟩
    · rw [p.1] at z; exact one_ne_zero z
    · rw [p.2] at z; exact zero_ne_one z

/-- Three set cells in a row to the right of the pair have a first run cell. -/
private theorem sh_run_start {s : ℤ} {w : FiniteConfiguration} (h0 : w (s + 1) = 0) (n : ℕ) :
    w (s + 2 + n) = 1 → w (s + 3 + n) = 1 → w (s + 4 + n) = 1 →
      ∃ j, s + 2 ≤ j ∧ w (j - 1) = 0 ∧ w j = 1 ∧ w (j + 1) = 1 ∧ w (j + 1 + 1) = 1 := by
  induction n with
  | zero =>
    intro a b c
    simp only [Nat.cast_zero, add_zero] at a b c
    refine ⟨s + 2, le_rfl, ?_, a, ?_, ?_⟩
    · rwa [show s + 2 - 1 = s + 1 by ring]
    · rwa [show s + 2 + 1 = s + 3 by ring]
    · rwa [show s + 2 + 1 + 1 = s + 4 by ring]
  | succ n ih =>
    intro a b c
    rcases sh_zmod2 (w (s + 2 + n)) with e | e
    · refine ⟨s + 2 + ((n + 1 : ℕ) : ℤ), by omega, ?_, a, ?_, ?_⟩
      · rwa [show s + 2 + ((n + 1 : ℕ) : ℤ) - 1 = s + 2 + n by push_cast; ring]
      · rwa [show s + 2 + ((n + 1 : ℕ) : ℤ) + 1 = s + 3 + ((n + 1 : ℕ) : ℤ) by ring]
      · rwa [show s + 2 + ((n + 1 : ℕ) : ℤ) + 1 + 1 = s + 4 + ((n + 1 : ℕ) : ℤ) by ring]
    · refine ih e ?_ ?_
      · rwa [show s + 3 + (n : ℤ) = s + 2 + ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      · rwa [show s + 4 + (n : ℤ) = s + 3 + ((n + 1 : ℕ) : ℤ) by push_cast; ring]

/-- A step does not raise the measure, and lowers it if it changes a cell from `s` on. -/
private theorem sh_measure_step {s R : ℤ} {w : FiniteConfiguration} (h : SHTail s R w) :
    shMeasure s R (shStep w) ≤ shMeasure s R w ∧
      (¬ SHFixed s w → shMeasure s R (shStep w) < shMeasure s R w) := by
  have sub := sh_free_step s R w
  have cl : ∀ v, shClear s R v ⊆ shFree s R v := fun v i hi => by
    obtain ⟨hI, a⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hI, Or.inl a⟩
  have clI : (shClear s R (shStep w)).card ≤ (Finset.Icc s R).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  by_cases three : ∃ i, s ≤ i ∧ w (i - 1) = 1 ∧ w i = 1 ∧ w (i + 1) = 1
  · obtain ⟨i, hi, a, b, c⟩ := three
    have h1 : i ≠ s := by
      rintro rfl
      rw [h.zero] at c
      exact zero_ne_one c
    have h2 : i ≠ s + 1 := by
      rintro rfl
      rw [h.zero] at b
      exact zero_ne_one b
    have h3 : i ≠ s + 2 := by
      rintro rfl
      rw [show s + 2 - 1 = s + 1 by ring, h.zero] at a
      exact zero_ne_one a
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = s + 3 + n := ⟨(i - s - 3).toNat, by omega⟩
    obtain ⟨j, hj, z, o1, o2, o3⟩ := sh_run_start h.zero n
      (by rwa [show s + 3 + (n : ℤ) - 1 = s + 2 + n by ring] at a) b
      (by rwa [show s + 3 + (n : ℤ) + 1 = s + 4 + n by ring] at c)
    have jR : j ≤ R := by
      by_contra hc
      rw [h.beyond j (by omega)] at o1
      exact zero_ne_one o1
    have mem : j ∈ shFree s R w :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, jR⟩, Or.inr ⟨o1, o2⟩⟩
    have e1 : shStep w j = 1 := by rw [sh_apply, z, o1, o2]; decide
    have e2 : shStep w (j + 1) = 0 :=
      sh_of_111 (by rwa [add_sub_cancel_right]) o2 o3
    have not_mem : j ∉ shFree s R (shStep w) := by
      intro hm
      rcases (Finset.mem_filter.1 hm).2 with ⟨u, _⟩ | ⟨_, u⟩
      · rw [e1] at u; exact one_ne_zero u
      · rw [e2] at u; exact zero_ne_one u
    have lt : (shFree s R (shStep w)).card < (shFree s R w).card :=
      Finset.card_lt_card ⟨sub, fun back => not_mem (back mem)⟩
    have : shMeasure s R (shStep w) < shMeasure s R w := by
      have := Nat.mul_le_mul_right ((Finset.Icc s R).card + 1) lt
      rw [Nat.succ_mul] at this
      unfold shMeasure
      omega
    exact ⟨this.le, fun _ => this⟩
  have up : ∀ i, s ≤ i → shStep w i = 0 → w i = 0 := by
    intro i hi e
    refine (sh_zmod2 (w i)).resolve_right fun o => ?_
    have := sh_same (w := w) (i := i) (fun ⟨_, b, _⟩ => by rw [o] at b; exact one_ne_zero b)
      (fun t => three ⟨i, hi, t⟩)
    rw [e, o] at this
    exact zero_ne_one this
  have csub : shClear s R (shStep w) ⊆ shClear s R w := by
    intro i hi
    obtain ⟨hI, a, b⟩ := Finset.mem_filter.1 hi
    have i0 := (Finset.mem_Icc.1 hI).1
    have i1 : i ≠ s := by
      rintro rfl
      rw [h.step.one] at a
      exact one_ne_zero a
    exact Finset.mem_filter.2 ⟨hI, up i i0 a, up (i - 1) (by omega) b⟩
  have fc := Finset.card_le_card sub
  have le : shMeasure s R (shStep w) ≤ shMeasure s R w :=
    Nat.add_le_add (Nat.mul_le_mul_right _ fc) (Finset.card_le_card csub)
  refine ⟨le, fun nf => ?_⟩
  obtain ⟨i, hi⟩ := not_forall.1 nf
  obtain ⟨si, ne⟩ := Classical.not_imp.1 hi
  have h001 : w (i - 1) = 0 ∧ w i = 0 ∧ w (i + 1) = 1 := by
    by_contra hc
    exact ne (sh_same hc fun t => three ⟨i, si, t⟩)
  obtain ⟨a, b, c⟩ := h001
  have iR : i ≤ R := by
    by_contra hc
    rw [h.beyond (i + 1) (by omega)] at c
    exact zero_ne_one c
  have mem : i ∈ shClear s R w := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨si, iR⟩, b, a⟩
  have not_mem : i ∉ shClear s R (shStep w) := by
    intro hm
    have := (Finset.mem_filter.1 hm).2.1
    rw [sh_of_001 a b c] at this
    exact one_ne_zero this
  have lt : (shClear s R (shStep w)).card < (shClear s R w).card :=
    Finset.card_lt_card ⟨csub, fun back => not_mem (back mem)⟩
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ fc) lt

/-- Blocks with no flip bring a run to a fixed state. -/
private theorem sh_settle {s R : ℤ} {g : ℕ} (hg : 0 < g) (w : FiniteConfiguration)
    (h : SHTail s R w) : ∃ k, SHFixed s ((shStep^[g])^[k] w) := by
  suffices ∀ n w, SHTail s R w → shMeasure s R w = n → ∃ k, SHFixed s ((shStep^[g])^[k] w) from
    this _ w h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w h hn
    by_cases hf : SHFixed s w
    · exact ⟨0, hf⟩
    have down : ∀ t, shMeasure s R (shStep^[t + 1] w) < n := by
      intro t
      induction t with
      | zero => exact hn ▸ (sh_measure_step h).2 hf
      | succ t iht =>
        rw [Function.iterate_succ_apply']
        exact lt_of_le_of_lt (sh_measure_step (h.iterate _)).1 iht
    obtain ⟨t, rfl⟩ : ∃ t, g = t + 1 := ⟨g - 1, by omega⟩
    obtain ⟨k, hk⟩ := ih _ (down t) _ (h.iterate _) rfl
    exact ⟨k + 1, hk⟩

/-! ## The sweep -/

/-- Alternating from `s`, with `n` blocks `10` after the first cell, and nothing beyond. -/
private def SHAlt (s : ℤ) (n : ℕ) (w : FiniteConfiguration) : Prop :=
  ∀ i, s ≤ i → w i = if i ≤ s + 2 * n ∧ (i - s) % 2 = 0 then 1 else 0

/-- The second cells of the pairs of set cells between `s` and `R`. -/
private def shDefects (s R : ℤ) (w : FiniteConfiguration) : Finset ℤ :=
  (Finset.Icc (s + 1) R).filter fun d => w (d - 1) = 1 ∧ w d = 1

private def shPotential (s R : ℤ) (w : FiniteConfiguration) : ℕ :=
  ∑ d ∈ shDefects s R w, (R + 1 - d).toNat

/-- A run from `w` to an alternation, keeping the cells up to `s + 1` as without flips. -/
private def SHDone (g : ℕ) (s : ℤ) (w : FiniteConfiguration) : Prop :=
  ∃ k y n, ReachesWithHits (shStep^[g]) w k y ∧ SHLeft s y ((shStep^[g])^[k] w) ∧ SHAlt s n y

private theorem sh_done_of_reaches {g j : ℕ} {s : ℤ} {w v : FiniteConfiguration}
    (run : ReachesWithHits (shStep^[g]) w j v) (left : SHLeft s v ((shStep^[g])^[j] w))
    (h : SHDone g s v) : SHDone g s w := by
  obtain ⟨k, y, n, r, l, a⟩ := h
  refine ⟨j + k, y, n, reachesWithHits_add_iff.2 ⟨v, run, r⟩, ⟨l.one, l.zero, fun i hi => ?_⟩, a⟩
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact (l.same i hi).trans ((left.blocks g k).same i hi)

private theorem sh_alt_of_fixed {s R : ℤ} {w : FiniteConfiguration} (h : SHTail s R w)
    (hf : SHFixed s w) (hd : shDefects s R w = ∅) : ∃ n, SHAlt s n w := by
  have alt : ∀ m : ℕ, s + m ≤ R → w (s + m) = if m % 2 = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero => simpa using fun _ => h.one
    | succ m ih =>
      intro hm
      have prev := ih (by omega)
      have e : s + ((m + 1 : ℕ) : ℤ) = s + m + 1 := by push_cast; ring
      rw [e] at hm ⊢
      rcases Nat.mod_two_eq_zero_or_one m with p | p
      · rw [ite_eq_left p] at prev
        rw [ite_eq_right (by omega)]
        refine (sh_zmod2 _).resolve_right fun o => ?_
        have : s + m + 1 ∈ shDefects s R w := Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨by omega, hm⟩, by rwa [add_sub_cancel_right], o⟩
        rw [hd] at this
        exact absurd this (Finset.notMem_empty _)
      · rw [ite_eq_right (by omega)] at prev
        rw [ite_eq_left (by omega)]
        refine (sh_zmod2 _).resolve_left fun z => ?_
        exact sh_no00_of_fixed h hf (s + m) (by omega) (by omega) ⟨prev, z⟩
  have hle := h.le
  have parity : (R - s) % 2 = 0 := by
    have := alt (R - s).toNat (by omega)
    rw [show s + ((R - s).toNat : ℤ) = R by omega, h.last] at this
    split_ifs at this with c
    · omega
    · exact absurd this one_ne_zero
  refine ⟨((R - s) / 2).toNat, fun i hi => ?_⟩
  have hR : s + 2 * (((R - s) / 2).toNat : ℤ) = R := by omega
  rw [hR]
  by_cases hiR : i ≤ R
  · have := alt (i - s).toNat (by omega)
    rw [show s + ((i - s).toNat : ℤ) = i by omega] at this
    rw [this]
    refine if_congr ?_ rfl rfl
    omega
  · rw [h.beyond i (by omega), ite_eq_right (fun c => hiR c.1)]

/-- A flip that clears a cell away from the pair, after a block at a fixed state. -/
private theorem sh_flip_at {s d : ℤ} (g : ℕ) {w : FiniteConfiguration} (h1 : w s = 1)
    (h0 : w (s + 1) = 0) (hf : SHFixed s w) (hd : s + 2 ≤ d) :
    ReachesWithHits (shStep^[g]) w 1 ((shStep^[g] w).update d 0) ∧
      SHLeft s ((shStep^[g] w).update d 0) (shStep^[g] w) ∧
      ∀ i, s ≤ i → (shStep^[g] w).update d 0 i = if i = d then 0 else w i := by
  have same : ∀ i, s ≤ i → (shStep^[g] w) i = w i := sh_fixed_iterate h1 h0 hf g
  have l := (SHLeft.rfl' h1 h0).iterate g
  have off : ∀ i ≤ s + 1, (shStep^[g] w).update d 0 i = (shStep^[g] w) i := fun i hi => by
    rw [ph_update_apply, ite_eq_right (by omega)]
  refine ⟨ph_flip (U := shStep^[g]) (x := w) (y := w) (k := 0) rfl d 0,
    ⟨?_, ?_, off⟩, fun i hi => ?_⟩
  · rw [off s (by omega)]; exact l.one
  · rw [off (s + 1) le_rfl]; exact l.zero
  · rw [ph_update_apply]
    split_ifs
    · rfl
    · exact same i hi

/-- One move of the sweep: a run to a fixed state of smaller potential. -/
private def SHMove (g : ℕ) (s R : ℤ) (w : FiniteConfiguration) : Prop :=
  ∃ j v R', ReachesWithHits (shStep^[g]) w j v ∧ SHLeft s v ((shStep^[g])^[j] w) ∧
    SHTail s R' v ∧ SHFixed s v ∧ shPotential s R' v < shPotential s R w

/-- The move at the right end: the last set cell goes one cell left. -/
private theorem sh_move_end {s R d : ℤ} {g : ℕ} {w : FiniteConfiguration}
    (h : SHTail s R w) (hf : SHFixed s w) (dmem : d ∈ shDefects s R w) (d3 : s + 3 ≤ d)
    (_c : w (d + 1) = 0) (dR : d = R) : SHMove g s R w := by
  obtain ⟨dI, a, b⟩ := Finset.mem_filter.1 dmem
  obtain ⟨d0, _⟩ := Finset.mem_Icc.1 dI
  obtain ⟨run, left, vat⟩ := sh_flip_at g h.one h.zero hf (d := d) (by omega)
  set v := (shStep^[g] w).update d 0 with hv
  have vd : v d = 0 := by rw [vat d (by omega), ite_eq_left rfl]
  have vother : ∀ i, s ≤ i → i ≠ d → v i = w i := fun i hi hne => by
    rw [vat i hi, ite_eq_right hne]
  have pot : ∑ e ∈ (shDefects s R w).erase d, (R + 1 - e).toNat + (R + 1 - d).toNat
      = shPotential s R w := Finset.sum_erase_add _ _ dmem
  have ht : SHTail s (R - 1) v := by
    refine ⟨left.one, left.zero, by omega, ?_, fun i hi => ?_⟩
    · rw [vother _ (by omega) (by omega), ← dR]; exact a
    · rcases (show R ≤ i by omega).lt_or_eq with hi' | rfl
      · rw [vother _ (by omega) (by omega)]
        exact h.beyond i hi'
      · rw [← dR]; exact vd
  have hfv : SHFixed s v := by
    refine sh_fixed_of ht (fun i hi hiR ⟨p, q⟩ => ?_) (fun i hi ⟨p, q, r⟩ => ?_)
    · rw [vother _ hi (by omega)] at p
      rw [vother _ (by omega) (by omega)] at q
      exact sh_no00_of_fixed h hf i hi (by omega) ⟨p, q⟩
    · have key : ∀ j, s ≤ j → v j = 1 → w j = 1 := fun j hj e => by
        rw [vat j hj] at e
        split_ifs at e
        · exact absurd e zero_ne_one
        · exact e
      exact sh_no111_of_fixed hf i hi
        ⟨key i hi p, key _ (by omega) q, key _ (by omega) r⟩
  have lt : shPotential s (R - 1) v < shPotential s R w := by
    have sub : shDefects s (R - 1) v ⊆ (shDefects s R w).erase d := by
      intro e he
      obtain ⟨eI, p, q⟩ := Finset.mem_filter.1 he
      obtain ⟨e0, e1⟩ := Finset.mem_Icc.1 eI
      rw [vother _ (by omega) (by omega)] at p q
      exact Finset.mem_erase.2
        ⟨by omega, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨e0, by omega⟩, p, q⟩⟩
    have h1 : shPotential s (R - 1) v ≤ ∑ e ∈ (shDefects s R w).erase d, (R + 1 - e).toNat :=
      (Finset.sum_le_sum fun e _ => by omega).trans (Finset.sum_le_sum_of_subset sub)
    omega
  exact ⟨1, v, R - 1, run, left, ht, hfv, lt⟩

/-- The move inside: the pair of set cells goes two cells right. -/
private theorem sh_move_inner {s R d : ℤ} {g : ℕ} (hg : 0 < g) {w : FiniteConfiguration}
    (h : SHTail s R w) (hf : SHFixed s w) (dmem : d ∈ shDefects s R w) (d3 : s + 3 ≤ d)
    (c : w (d + 1) = 0) (dR : d < R)
    (hmax : ∀ e ∈ shDefects s R w, e ≤ d) : SHMove g s R w := by
  obtain ⟨dI, a, b⟩ := Finset.mem_filter.1 dmem
  obtain ⟨d0, _⟩ := Finset.mem_Icc.1 dI
  obtain ⟨run, left, vat⟩ := sh_flip_at g h.one h.zero hf (d := d) (by omega)
  set v := (shStep^[g] w).update d 0 with hv
  have vd : v d = 0 := by rw [vat d (by omega), ite_eq_left rfl]
  have vother : ∀ i, s ≤ i → i ≠ d → v i = w i := fun i hi hne => by
    rw [vat i hi, ite_eq_right hne]
  have pot : ∑ e ∈ (shDefects s R w).erase d, (R + 1 - e).toNat + (R + 1 - d).toNat
      = shPotential s R w := Finset.sum_erase_add _ _ dmem
  have c2 : w (d + 1 + 1) = 1 := by
    have d1R : d + 1 < R := by
      rcases (show d + 1 ≤ R by omega).lt_or_eq with h' | h'
      · exact h'
      · rw [h', h.last] at c
        exact absurd c one_ne_zero
    refine (sh_zmod2 _).resolve_left fun z => ?_
    exact sh_no00_of_fixed h hf (d + 1) (by omega) d1R ⟨c, z⟩
  have d2R : d + 1 + 1 ≤ R := by
    by_contra hc
    rw [h.beyond _ (by omega)] at c2
    exact zero_ne_one c2
  have c3 : w (d + 1 + 1 + 1) = 0 := by
    refine (sh_zmod2 _).resolve_right fun o => ?_
    have d3R : d + 1 + 1 + 1 ≤ R := by
      by_contra hc
      rw [h.beyond _ (by omega)] at o
      exact zero_ne_one o
    have : d + 1 + 1 + 1 ∈ shDefects s R w := Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 ⟨by omega, d3R⟩, by rwa [add_sub_cancel_right], o⟩
    have := hmax _ this
    omega
  set z := v.update (d + 1) 1 with hz
  have zat : ∀ i, s ≤ i → z i = if i = d + 1 then 1 else if i = d then 0 else w i := by
    intro i hi
    rw [hz, ph_update_apply]
    split_ifs with p q
    · rfl
    · rw [q]; exact vd
    · exact vother i hi q
  have zother : ∀ i, s ≤ i → i ≠ d → i ≠ d + 1 → z i = w i := fun i hi p q => by
    rw [zat i hi, ite_eq_right q, ite_eq_right p]
  have zd : z d = 0 := by rw [zat d (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have zd1 : z (d + 1) = 1 := by rw [zat _ (by omega), ite_eq_left rfl]
  have vz : ∀ i, s ≤ i → shStep v i = z i := by
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    swap
    · rw [(sh_pair left.one left.zero).1, zother s le_rfl (by omega) (by omega), h.one]
    by_cases e1 : i = d + 1
    · rw [e1, zd1]
      refine sh_of_001 ?_ ?_ ?_
      · rwa [add_sub_cancel_right]
      · rw [vother _ (by omega) (by omega)]; exact c
      · rw [vother _ (by omega) (by omega)]; exact c2
    by_cases e0 : i = d
    · rw [e0, zd, (show shStep v d = 0 from ?_)]
      have k : f78 1 0 0 = 0 := by decide
      rw [sh_apply, vother (d - 1) (by omega) (by omega), a, vd,
        vother (d + 1) (by omega) (by omega), c, k]
    rw [zother i (by omega) e0 e1]
    by_cases hR : R < i
    · have vb : ∀ j, R ≤ j → j ≠ R → v j = 0 := fun j hj hne => by
        rw [vother j (by omega) (by omega)]
        exact h.beyond j (by omega)
      rw [sh_apply, vb i (by omega) (by omega), vb (i + 1) (by omega) (by omega),
        h.beyond i hR]
      have k : ∀ x : ZMod 2, f78 x 0 0 = 0 := by decide
      exact k _
    have vi : v i = w i := vother i (by omega) e0
    rw [← vi]
    refine sh_same (fun ⟨p, q, r⟩ => ?_) (fun ⟨p, q, r⟩ => ?_)
    · -- no two clear cells and a set one here
      rw [vi] at q
      by_cases f : i - 1 = d
      · rw [show i = d + 1 by omega] at e1
        exact e1 rfl
      rw [vother _ (by omega) f] at p
      refine sh_no00_of_fixed h hf (i - 1) (by omega) (by omega) ⟨p, ?_⟩
      rwa [sub_add_cancel]
    · rw [vi] at q
      have key : ∀ j, s ≤ j → v j = 1 → w j = 1 := fun j hj e => by
        rw [vat j hj] at e
        split_ifs at e
        · exact absurd e zero_ne_one
        · exact e
      refine sh_no111_of_fixed hf (i - 1) (by omega) ?_
      rw [sub_add_cancel]
      exact ⟨key _ (by omega) p, q, key _ (by omega) r⟩
  have zt : SHTail s R z := by
    refine ⟨?_, ?_, h.le, ?_, fun i hi => ?_⟩
    · rw [zother s le_rfl (by omega) (by omega), h.one]
    · rw [zother (s + 1) (by omega) (by omega) (by omega), h.zero]
    · rw [zother R h.le (by omega) (by omega), h.last]
    · have := h.le
      rw [zother i (by omega) (by omega) (by omega), h.beyond i hi]
  have zf : SHFixed s z := by
    refine sh_fixed_of zt (fun i hi hiR ⟨p, q⟩ => ?_) (fun i hi ⟨p, q, r⟩ => ?_)
    · by_cases e0 : i = d
      · rw [e0, zd1] at q; exact one_ne_zero q
      by_cases e1 : i = d + 1
      · rw [e1, zd1] at p; exact one_ne_zero p
      by_cases e2 : i + 1 = d
      · rw [zother i hi e0 e1, show i = d - 1 by omega, a] at p
        exact one_ne_zero p
      rw [zother i hi e0 e1] at p
      rw [zother (i + 1) (by omega) e2 (by omega)] at q
      exact sh_no00_of_fixed h hf i hi hiR ⟨p, q⟩
    · have n1 : i ≠ d := by
        intro e; rw [e, zd] at p; exact zero_ne_one p
      have n2 : i + 1 ≠ d := by
        intro e; rw [e, zd] at q; exact zero_ne_one q
      have n3 : i + 1 + 1 ≠ d := by
        intro e; rw [e, zd] at r; exact zero_ne_one r
      have z3 : z (d + 1 + 1 + 1) = 0 := by
        rw [zother _ (by omega) (by omega) (by omega), c3]
      by_cases e1 : i = d + 1
      · rw [show i + 1 + 1 = d + 1 + 1 + 1 by omega, z3] at r
        exact zero_ne_one r
      by_cases e2 : i = d + 1 + 1
      · rw [show i + 1 = d + 1 + 1 + 1 by omega, z3] at q
        exact zero_ne_one q
      rw [zother i hi n1 e1] at p
      rw [zother (i + 1) (by omega) n2 (by omega)] at q
      rw [zother (i + 1 + 1) (by omega) n3 (by omega)] at r
      exact sh_no111_of_fixed hf i hi ⟨p, q, r⟩
  -- the block after the flip makes the move
  have moved : ∀ i, s ≤ i → (shStep^[g] v) i = z i := by
    intro i hi
    obtain ⟨t, ht⟩ : ∃ t, g = t + 1 := ⟨g - 1, by omega⟩
    have after : ∀ m j, s ≤ j → (shStep^[m] (shStep v)) j = z j := by
      intro m
      suffices (∀ j, s ≤ j → (shStep^[m] (shStep v)) j = (shStep^[m] z) j) from
        fun j hj => (this j hj).trans (sh_fixed_iterate zt.one zt.zero zf m j hj)
      induction m with
      | zero => exact vz
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have zm := zt.iterate m
        refine sh_right_step ?_ ?_ ihm
        · rw [ihm s le_rfl]; exact zm.one
        · rw [ihm (s + 1) (by omega)]; exact zm.zero
    rw [ht, Function.iterate_succ_apply]
    exact after t i hi
  set v2 := shStep^[g] v with hv2
  have run2 : ReachesWithHits (shStep^[g]) w 2 v2 :=
    reachesWithHits_add_iff.2 ⟨v, run, reachesWithHits_iterate _ v 1⟩
  have left2 : SHLeft s v2 ((shStep^[g])^[2] w) := left.blocks g 1
  have t2 : SHTail s R v2 := by
    refine ⟨left2.one, left2.zero, h.le, ?_, fun i hi => ?_⟩
    · rw [moved R h.le, zt.last]
    · have := h.le
      rw [moved i (by omega), zt.beyond i hi]
  have f2 : SHFixed s v2 := by
    intro i hi
    rw [sh_right_step t2.one t2.zero moved i hi, zf i hi, moved i hi]
  have lt : shPotential s R v2 < shPotential s R w := by
    have sub : shDefects s R v2 ⊆ insert (d + 1 + 1) ((shDefects s R w).erase d) := by
      intro e he
      obtain ⟨eI, p, q⟩ := Finset.mem_filter.1 he
      obtain ⟨e0, e1⟩ := Finset.mem_Icc.1 eI
      rw [moved _ (by omega)] at p q
      rw [Finset.mem_insert]
      by_cases k0 : e = d + 1 + 1
      · exact Or.inl k0
      have k1 : e ≠ d := by
        intro k; rw [k, zd] at q; exact zero_ne_one q
      have k2 : e ≠ d + 1 := by
        intro k; rw [k, add_sub_cancel_right, zd] at p; exact zero_ne_one p
      have k3 : e ≠ d + 1 + 1 + 1 := by
        intro k
        rw [k, zother _ (by omega) (by omega) (by omega), c3] at q
        exact zero_ne_one q
      rw [zother _ (by omega) k1 k2] at q
      rw [zother _ (by omega) (by omega) (by omega)] at p
      exact Or.inr (Finset.mem_erase.2 ⟨k1, Finset.mem_filter.2 ⟨eI, p, q⟩⟩)
    have h1 : shPotential s R v2 ≤ (R + 1 - (d + 1 + 1)).toNat
        + ∑ e ∈ (shDefects s R w).erase d, (R + 1 - e).toNat := by
      refine (Finset.sum_le_sum_of_subset sub).trans ?_
      by_cases m : d + 1 + 1 ∈ (shDefects s R w).erase d
      · rw [Finset.insert_eq_of_mem m]; omega
      · rw [Finset.sum_insert m]
    omega
  exact ⟨2, v2, R, run2, left2, t2, f2, lt⟩

/-- Flips at the rightmost pair of set cells bring a fixed state to an alternation. -/
private theorem sh_sweep {s R : ℤ} {g : ℕ} (hg : 0 < g) (w : FiniteConfiguration)
    (h : SHTail s R w) (hf : SHFixed s w) : SHDone g s w := by
  suffices ∀ n R w, SHTail s R w → SHFixed s w → shPotential s R w = n → SHDone g s w from
    this _ R w h hf rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R w h hf hn
    rcases (shDefects s R w).eq_empty_or_nonempty with hd | hd
    · obtain ⟨m, hm⟩ := sh_alt_of_fixed h hf hd
      exact ⟨0, w, m, rfl, SHLeft.rfl' h.one h.zero, hm⟩
    set d := (shDefects s R w).max' hd
    have dmem : d ∈ shDefects s R w := Finset.max'_mem _ _
    obtain ⟨dI, a, b⟩ := Finset.mem_filter.1 dmem
    obtain ⟨d0, dR⟩ := Finset.mem_Icc.1 dI
    have d1 : d ≠ s + 1 := by
      intro e
      rw [e, h.zero] at b
      exact zero_ne_one b
    have d2 : d ≠ s + 2 := by
      intro e
      rw [e, show s + 2 - 1 = s + 1 by ring, h.zero] at a
      exact zero_ne_one a
    have d3 : s + 3 ≤ d := by omega
    have c : w (d + 1) = 0 := by
      refine (sh_zmod2 _).resolve_right fun o => ?_
      refine sh_no111_of_fixed hf (d - 1) (by omega) ?_
      rw [sub_add_cancel]
      exact ⟨a, b, o⟩
    have move : SHMove g s R w := by
      rcases dR.lt_or_eq with lt | eq
      · exact sh_move_inner hg h hf dmem d3 c lt fun e he => Finset.le_max' _ _ he
      · exact sh_move_end h hf dmem d3 c eq
    obtain ⟨j, v, R', run, left, ht, hfv, lt⟩ := move
    exact sh_done_of_reaches run left (ih _ (hn ▸ lt) _ _ ht hfv rfl)

/-! ## Two runs -/

/-- One run from a state with a pair at `s` reaches an alternation. -/
private theorem sh_single {s R : ℤ} {g : ℕ} (hg : 0 < g) (w : FiniteConfiguration)
    (h : SHTail s R w) : SHDone g s w := by
  obtain ⟨k, hk⟩ := sh_settle hg w h
  have t : SHTail s R ((shStep^[g])^[k] w) := by
    rw [← Function.iterate_mul]
    exact h.iterate _
  exact sh_done_of_reaches (reachesWithHits_iterate _ w k)
    ((SHLeft.rfl' h.one h.zero).blocks g k) (sh_sweep hg _ t hk)

private theorem sh_alt_tail {s : ℤ} {n : ℕ} {y : FiniteConfiguration} (h0 : y (s + 1) = 0)
    (h : SHAlt s n y) : SHTail s (s + 2 * n) y := by
  refine ⟨?_, h0, by omega, ?_, fun i hi => ?_⟩
  · rw [h s le_rfl, ite_eq_left ⟨by omega, by omega⟩]
  · rw [h _ (by omega), ite_eq_left ⟨le_rfl, by omega⟩]
  · rw [h i (by omega), ite_eq_right (by omega)]

private theorem sh_alt_fixed {s : ℤ} {n : ℕ} {y : FiniteConfiguration} (h0 : y (s + 1) = 0)
    (h : SHAlt s n y) : SHFixed s y := by
  have alt : ∀ i, s ≤ i → y i = 1 → y (i + 1) = 0 := by
    intro i hi e
    rw [h i hi] at e
    split_ifs at e with c
    · rw [h _ (by omega), ite_eq_right (by omega)]
    · exact absurd e zero_ne_one
  refine sh_fixed_of (sh_alt_tail h0 h) (fun i hi hiR ⟨p, q⟩ => ?_) (fun i hi ⟨p, q, _⟩ => ?_)
  · rw [h i hi] at p
    rw [h _ (by omega)] at q
    split_ifs at p with c
    · exact one_ne_zero p
    split_ifs at q with c'
    · exact one_ne_zero q
    omega
  · rw [alt i hi p] at q
    exact zero_ne_one q

private theorem sh_alt_blocks {s : ℤ} {n : ℕ} {y : FiniteConfiguration} (h0 : y (s + 1) = 0)
    (h : SHAlt s n y) (g m : ℕ) : SHAlt s n ((shStep^[g])^[m] y) := by
  intro i hi
  rw [← Function.iterate_mul,
    sh_fixed_iterate (sh_alt_tail h0 h).one h0 (sh_alt_fixed h0 h) _ i hi, h i hi]

/-- An alternation can be lengthened, and waited at. -/
private theorem sh_pad_alt {s : ℤ} {g : ℕ} {w y : FiniteConfiguration} {k n : ℕ}
    (run : ReachesWithHits (shStep^[g]) w k y) (left : SHLeft s y ((shStep^[g])^[k] w))
    (alt : SHAlt s n y) (m j : ℕ) :
    ∃ z, ReachesWithHits (shStep^[g]) w (k + m + j) z ∧
      SHLeft s z ((shStep^[g])^[k + m + j] w) ∧ SHAlt s (n + m) z := by
  have longer : ∀ m, ∃ z, ReachesWithHits (shStep^[g]) w (k + m) z ∧
      SHLeft s z ((shStep^[g])^[k + m] w) ∧ SHAlt s (n + m) z := by
    intro m
    induction m with
    | zero => exact ⟨y, run, left, alt⟩
    | succ m ih =>
      obtain ⟨z, r, l, a⟩ := ih
      have a' := sh_alt_blocks l.zero a g 1
      have l' : SHLeft s (shStep^[g] z) ((shStep^[g])^[k + m + 1] w) := by
        rw [Function.iterate_succ_apply']
        exact l.iterate g
      refine ⟨(shStep^[g] z).update (s + 2 * ((n + m : ℕ) : ℤ) + 2) 1, ph_flip r _ _,
        ?_, fun i hi => ?_⟩
      · have off : ∀ i ≤ s + 1, ((shStep^[g] z).update (s + 2 * ((n + m : ℕ) : ℤ) + 2) 1) i
            = (shStep^[g] z) i := fun i hi => by
          rw [ph_update_apply, ite_eq_right (by omega)]
        refine ⟨?_, ?_, fun i hi => (off i hi).trans (l'.same i hi)⟩
        · rw [off s (by omega)]; exact l'.one
        · rw [off (s + 1) le_rfl]; exact l'.zero
      · rw [ph_update_apply, show n + (m + 1) = n + m + 1 by ring]
        split_ifs with p q q
        · rfl
        · exact absurd ⟨by omega, by omega⟩ q
        · rw [show (shStep^[g] z) i = _ from a' i hi, ite_eq_left ⟨by omega, q.2⟩]
        · rw [show (shStep^[g] z) i = _ from a' i hi, ite_eq_right (by omega)]
  obtain ⟨z, r, l, a⟩ := longer m
  refine ⟨_, ph_pad r j, ?_, sh_alt_blocks l.zero a g j⟩
  rw [Nat.add_comm (k + m), Function.iterate_add_apply]
  exact l.blocks g j

/-- **Rule `78` brings any two finite starts to one state** under a flip after every `g`-th step,
for every `g ≥ 1` ([RuleSpace] §6). -/
theorem exists_reachesWithHits_common_f78 {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f78 hq78)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f78 hq78)^[g]) y k z := by
  change ∃ k z, ReachesWithHits (shStep^[g]) x k z ∧ ReachesWithHits (shStep^[g]) y k z
  obtain ⟨s, hs⟩ : ∃ s : ℤ,
      ∀ i ∈ (shStep^[g] x).support ∪ (shStep^[g] y).support, s + 3 ≤ i := by
    rcases ((shStep^[g] x).support ∪ (shStep^[g] y).support).eq_empty_or_nonempty with h | h
    · exact ⟨0, fun i hi => by rw [h] at hi; exact absurd hi (Finset.notMem_empty _)⟩
    · refine ⟨((shStep^[g] x).support ∪ (shStep^[g] y).support).min' h - 3, fun i hi => ?_⟩
      have := Finset.min'_le _ i hi
      omega
  -- the flip that makes the pair at `s`
  have seed : ∀ u : FiniteConfiguration, (∀ i, (shStep^[g] u) i ≠ 0 → s + 3 ≤ i) →
      ∃ v R, ReachesWithHits (shStep^[g]) u 1 v ∧ SHTail s R v ∧
        ∀ i ≤ s + 1, v i = if i = s then 1 else 0 := by
    intro u hu
    set v := (shStep^[g] u).update s 1 with hv
    have low : ∀ i ≤ s + 1, v i = if i = s then 1 else 0 := by
      intro i hi
      rw [hv, ph_update_apply]
      split_ifs with c
      · rfl
      by_contra ne
      have := hu i ne
      omega
    have vs : v s = 1 := by rw [low s (by omega), ite_eq_left rfl]
    have mem : s ∈ v.support := Finsupp.mem_support_iff.2 (by rw [vs]; exact one_ne_zero)
    have ne : v.support.Nonempty := ⟨s, mem⟩
    have top := Finset.max'_mem _ ne
    refine ⟨v, v.support.max' ne, ph_flip (U := shStep^[g]) (x := u) (y := u) (k := 0) rfl s 1,
      ⟨vs, ?_, Finset.le_max' _ _ mem, ?_, fun i hi => ?_⟩, low⟩
    · rw [low _ le_rfl, ite_eq_right (by omega)]
    · exact (sh_zmod2 _).resolve_left (Finsupp.mem_support_iff.1 top)
    · by_contra c
      exact absurd (Finset.le_max' _ i (Finsupp.mem_support_iff.2 c)) (not_le.2 hi)
  obtain ⟨x1, R1, rx, tx, lx⟩ := seed x fun i hi =>
    hs i (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hi))
  obtain ⟨y1, R2, ry, ty, ly⟩ := seed y fun i hi =>
    hs i (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hi))
  have both : SHLeft s x1 y1 :=
    ⟨tx.one, tx.zero, fun i hi => (lx i hi).trans (ly i hi).symm⟩
  obtain ⟨k1, z1, n1, r1, l1, a1⟩ := sh_single hg x1 tx
  obtain ⟨k2, z2, n2, r2, l2, a2⟩ := sh_single hg y1 ty
  obtain ⟨m1, hm1⟩ : ∃ m, max n1 n2 = n1 + m := ⟨max n1 n2 - n1, by omega⟩
  obtain ⟨m2, hm2⟩ : ∃ m, max n1 n2 = n2 + m := ⟨max n1 n2 - n2, by omega⟩
  obtain ⟨u1, q1, e1, b1⟩ := sh_pad_alt r1 l1 a1 m1 (k2 + m2)
  obtain ⟨u2, q2, e2, b2⟩ := sh_pad_alt r2 l2 a2 m2 (k1 + m1)
  rw [show k2 + m2 + (k1 + m1) = k1 + m1 + (k2 + m2) by ring] at q2 e2
  have eq : u1 = u2 := by
    ext i
    by_cases hi : i ≤ s + 1
    · rw [e1.same i hi, e2.same i hi]
      exact (both.blocks g _).same i hi
    · rw [b1 i (by omega), b2 i (by omega), ← hm1, ← hm2]
  subst eq
  exact ⟨1 + (k1 + m1 + (k2 + m2)), u1, reachesWithHits_add_iff.2 ⟨x1, rx, q1⟩,
    reachesWithHits_add_iff.2 ⟨y1, ry, q2⟩⟩

/-! ## By number -/

/-- **The elementary rules with a common state, by number**: at the rules of
`exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded` and at `78` and `92`, any two finite
starts are brought to one state under a flip after every `g`-th step, for every `g ≥ 1`. -/
theorem exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded {n : Fin 256}
    (hq : LocalRule.ofWolfram n 0 0 0 = 0)
    (h : (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
      (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∨
      n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 78, 84, 90, 92, 102, 116, 134, 142, 146, 148,
        156, 166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248, 250,
        252, 254} : Finset (Fin 256)))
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
  by_cases h78 : n = 78
  · subst h78
    exact same f78 hq78 LocalRule.ofWolfram_78.symm
      (exists_reachesWithHits_common_f78 hg)
  by_cases h92 : n = 92
  · subst h92
    have e : LocalRule.mirrorRule f78 = LocalRule.ofWolfram 92 := by
      funext a b c
      revert a b c
      unfold LocalRule.mirrorRule
      decide +kernel
    exact same (LocalRule.mirrorRule f78) hq78 e
      (exists_reachesWithHits_common_mirrorRule f78 hq78 g
        (exists_reachesWithHits_common_f78 hg))
  refine exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded hq
    (h.imp_right (Or.imp_right fun m => ?_)) hg x y
  have key : ∀ n : Fin 256, n ≠ 78 → n ≠ 92 →
      n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 78, 84, 90, 92, 102, 116, 134, 142, 146,
        148, 156, 166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248,
        250, 252, 254} : Finset (Fin 256)) →
      n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 84, 90, 102, 116, 134, 142, 146, 148, 156,
        166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248, 250, 252,
        254} : Finset (Fin 256)) := by decide +kernel
  exact key n h78 h92 m

/-- The hypotheses of `exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded` hold together at
rule `78`, which meets neither of the first two alternatives. -/
theorem exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded_nonvacuous :
    ∃ (n : Fin 256) (g : ℕ), n = 78 ∧ LocalRule.ofWolfram n 0 0 0 = 0 ∧
      ¬ (LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∧
      ¬ (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
        ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤ (LocalRule.ofWolfram m a b c).val) ∧
      n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 78, 84, 90, 92, 102, 116, 134, 142, 146, 148,
        156, 166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244, 248, 250,
        252, 254} : Finset (Fin 256)) ∧ 0 < g :=
  ⟨78, 1, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide, one_pos⟩

/-- **Exactly `97` of the elementary rules** are of the kinds of
`exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded`. -/
theorem card_common_rules_of_mem_or_seeded :
    (Finset.univ.filter fun n : Fin 256 =>
      LocalRule.ofWolfram n 0 0 0 = 0 ∧
        ((LocalRule.ofWolfram n 0 0 1 = 0 ∧ LocalRule.ofWolfram n 1 0 0 = 0) ∨
          (∃ m ∈ ({170, 184, 204, 226, 240} : Finset (Fin 256)),
            ∀ a b c, (LocalRule.ofWolfram n a b c).val ≤
              (LocalRule.ofWolfram m a b c).val) ∨
          n ∈ ({6, 14, 18, 20, 28, 38, 46, 50, 52, 60, 70, 78, 84, 90, 92, 102, 116, 134, 142, 146,
            148, 156, 166, 174, 178, 180, 198, 202, 206, 212, 216, 218, 220, 222, 234, 238, 244,
            248, 250, 252, 254} : Finset (Fin 256)))).card = 97 := by
  decide +kernel

end ECA

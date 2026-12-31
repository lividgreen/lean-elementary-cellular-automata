module

public import ECA.AdditiveHits
public import ECA.Rule150Rays

/-!
# Rule `150` under a flip after every `g`-th step
([RuleSpace] §6 Proposition 6.12)

Rule `150` is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`. At every `g` whose odd part is `1`, `3`, `5` or `7`, any two finite
starts are brought to one state. Nothing is said here about a `g` whose odd part is `9` or more.

The rule is additive, commutes with translations and obeys the squaring identity, so one pair of
starts is enough, and a rate reduces to its odd part. For the four odd parts the pair is brought
to one state by a schedule of flips, replayed by the kernel on states held as natural numbers. At
the odd part `7` the schedule starts from the single cell itself, and the squaring identity carries
the meeting to the image of the single cell under one block.

## Main results

* `exists_reachesWithHits_single_f150` — at rates `1`, `3`, `5` and `7` the run from the single
  cell left alone for one block and the run from the clear state are brought to one state.
* `exists_reachesWithHits_common_f150` — **at every rate `m * 2 ^ r` with `m` equal to `1`, `3`,
  `5` or `7`, any two finite starts are brought to one state.**
* `exists_reachesWithHits_common_of_single_nonvacuous` and
  `exists_reachesWithHits_single_two_pow_mul_nonvacuous` — the hypotheses of the two general
  statements hold together at rule `150`.
* `exists_reachesWithHits_image_single_of_single_nonvacuous` — so do those of the statement that
  trades the single cell for its image.
* `exists_reachesWithHits_common_of_finset_nonvacuous` — so do those of the statement that asks a
  finite set of cells to serve every wait.
-/

@[expose] public section

namespace ECA

open LocalRule

/-! ## The three properties of rule `150` -/

private theorem f150_finRule_add (x y : FiniteConfiguration) :
    finRule f150 hq150 (x + y) = finRule f150 hq150 x + finRule f150 hq150 y := by
  ext i
  simp only [add_apply, finRule_apply, f150]
  abel

private theorem f150_finRule_zero : finRule f150 hq150 0 = 0 := by
  have h := f150_finRule_add 0 0
  rw [add_zero] at h
  exact right_eq_add.1 h

private theorem f150_finRule_translate (a : ℤ) (x : FiniteConfiguration) :
    finRule f150 hq150 (FiniteConfiguration.translate a x)
      = FiniteConfiguration.translate a (finRule f150 hq150 x) :=
  LocalRule.finRule_translate f150 hq150 a x

private theorem f150_finRule_squaring (x : FiniteConfiguration) :
    finRule f150 hq150 (finRule f150 hq150 (Finsupp.mapDomain (fun i : ℤ => 2 * i) x))
      = Finsupp.mapDomain (fun i : ℤ => 2 * i) (finRule f150 hq150 x) := by
  have hinj : Function.Injective (fun i : ℤ => 2 * i) := mul_right_injective₀ two_ne_zero
  have heven : ∀ (s : FiniteConfiguration) (n : ℤ),
      Finsupp.mapDomain (fun i : ℤ => 2 * i) s (2 * n) = s n := fun s n =>
    Finsupp.mapDomain_apply_of_injective hinj s n
  have hodd : ∀ (s : FiniteConfiguration) (n : ℤ),
      Finsupp.mapDomain (fun i : ℤ => 2 * i) s (2 * n + 1) = 0 := fun s n =>
    Finsupp.mapDomain_of_notMem_range s _ (by
      rintro ⟨j, hj⟩
      change 2 * j = 2 * n + 1 at hj
      omega)
  ext i
  have h2 := iterate_two_pow_f150 1 (Finsupp.mapDomain (fun i : ℤ => 2 * i) x) i
  rw [show (2 : ℕ) ^ 1 = 1 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one,
    pow_one] at h2
  rw [h2]
  obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' i
  · rw [show 2 * n - 2 = 2 * (n - 1) by ring, show 2 * n + 2 = 2 * (n + 1) by ring,
      heven, heven, heven, heven, finRule_apply]
    rfl
  · rw [show 2 * n + 1 - 2 = 2 * (n - 1) + 1 by ring,
      show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by ring, hodd, hodd, hodd, hodd]
    simp

/-! ## Runs on states held as natural numbers -/

/-- The cell held at the bit `p` of a number; `0` at a negative position. -/
private def cellBit150 (N : ℕ) (p : ℤ) : ZMod 2 :=
  if 0 ≤ p ∧ N.testBit p.toNat = true then 1 else 0

/-- The number `N` holds the state `s`: the cell `i` of `s` is the bit `i + off` of `N`. -/
private def Holds150 (off N : ℕ) (s : FiniteConfiguration) : Prop :=
  ∀ i : ℤ, s i = cellBit150 N (i + off)

private theorem cellBit150_xor (a b : ℕ) (p : ℤ) :
    cellBit150 (a ^^^ b) p = cellBit150 a p + cellBit150 b p := by
  unfold cellBit150
  by_cases hp : 0 ≤ p
  · simp only [hp, true_and, Nat.testBit_xor]
    cases a.testBit p.toNat <;> cases b.testBit p.toNat <;> decide
  · simp [hp]

private theorem cellBit150_shiftLeft (N k : ℕ) (p : ℤ) :
    cellBit150 (N <<< k) p = cellBit150 N (p - k) := by
  unfold cellBit150
  refine if_congr ?_ rfl rfl
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, hk, ht⟩
    refine ⟨by omega, ?_⟩
    rwa [show (p - k).toNat = p.toNat - k by omega]
  · rintro ⟨hp, ht⟩
    refine ⟨by omega, by omega, ?_⟩
    rwa [show p.toNat - k = (p - k).toNat by omega]

/-- One step of rule `150` on a number: the bit `p` of the result is the sum of the bits `p - 2`,
`p - 1` and `p`, so the offset of the state held grows by one. -/
private def natStep150 (N : ℕ) : ℕ := N ^^^ (N <<< 1) ^^^ (N <<< 2)

private theorem holds150_step {off N : ℕ} {s : FiniteConfiguration} (h : Holds150 off N s) :
    Holds150 (off + 1) (natStep150 N) (finRule f150 hq150 s) := by
  intro i
  rw [finRule_apply, h, h, h, natStep150, cellBit150_xor, cellBit150_xor, cellBit150_shiftLeft,
    cellBit150_shiftLeft]
  have e1 : i - 1 + (off : ℤ) = i + ((off + 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) := by push_cast; ring
  have e2 : i + (off : ℤ) = i + ((off + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) := by push_cast; ring
  have e3 : i + 1 + (off : ℤ) = i + ((off + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3]
  simp only [f150]
  abel

private theorem holds150_iterate {off N : ℕ} {s : FiniteConfiguration} (h : Holds150 off N s)
    (m : ℕ) : Holds150 (off + m) (natStep150^[m] N) ((finRule f150 hq150)^[m] s) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← Nat.add_assoc]
    exact holds150_step ih

private theorem holds150_zero (off : ℕ) : Holds150 off 0 0 := by
  intro i
  simp [cellBit150]

private theorem holds150_single (off : ℕ) (c : ℤ) (hc : 0 ≤ c + off) :
    Holds150 off (2 ^ (c + off).toNat) (Finsupp.single c 1) := by
  intro i
  classical
  rw [Finsupp.single_apply]
  unfold cellBit150
  refine if_congr ?_ rfl rfl
  rw [Nat.testBit_two_pow, decide_eq_true_eq]
  omega

/-- The flip of a block: at most one cell. -/
private noncomputable def flip150 : Option ℤ → FiniteConfiguration
  | none => 0
  | some c => Finsupp.single c 1

/-- The flip of a block on a number holding a state at the offset `off`. -/
private def natFlip150 (off : ℕ) : Option ℤ → ℕ → ℕ
  | none, N => N
  | some c, N => N ^^^ 2 ^ (c + off).toNat

private theorem holds150_flip {off N : ℕ} {s : FiniteConfiguration} (h : Holds150 off N s)
    (c : Option ℤ) (hc : 0 ≤ c.getD 0 + off) :
    Holds150 off (natFlip150 off c N) (s + flip150 c) := by
  cases c with
  | none => simpa [natFlip150, flip150] using h
  | some c =>
    intro i
    rw [add_apply, natFlip150, flip150, cellBit150_xor, h i,
      holds150_single off c (by simpa using hc) i]

/-- The run of blocks of `m` steps with the listed flips. -/
private noncomputable def run150 (m : ℕ) :
    FiniteConfiguration → List (Option ℤ) → FiniteConfiguration
  | s, [] => s
  | s, c :: l => run150 m ((finRule f150 hq150)^[m] s + flip150 c) l

/-- The same run on a number, from the offset `off`. -/
private def natRun150 (m : ℕ) : ℕ → ℕ → List (Option ℤ) → ℕ
  | _, N, [] => N
  | off, N, c :: l => natRun150 m (off + m) (natFlip150 (off + m) c (natStep150^[m] N)) l

private theorem reachesWithHits_run150 (m : ℕ) (l : List (Option ℤ)) (s : FiniteConfiguration) :
    ReachesWithHits ((finRule f150 hq150)^[m]) s l.length (run150 m s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih =>
    rw [List.length_cons, Nat.add_comm]
    refine reachesWithHits_add_iff.2
      ⟨(finRule f150 hq150)^[m] s + flip150 c, ⟨s, rfl, ?_⟩, ih _⟩
    rw [add_sub_cancel_left]
    cases c with
    | none => simp [flip150]
    | some c => exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

private theorem holds150_run (m K : ℕ) (l : List (Option ℤ)) {off N : ℕ}
    {s : FiniteConfiguration} (hK : K ≤ off) (hl : ∀ c ∈ l, -(K : ℤ) ≤ c.getD 0)
    (h : Holds150 off N s) :
    Holds150 (off + m * l.length) (natRun150 m off N l) (run150 m s l) := by
  induction l generalizing off N s with
  | nil => exact h
  | cons c l ih =>
    have hc := hl c List.mem_cons_self
    have h' := holds150_flip (holds150_iterate h m) c (by omega)
    have := ih (off := off + m) (by omega) (fun d hd => hl d (List.mem_cons_of_mem _ hd)) h'
    rwa [show off + m + m * l.length = off + m * (c :: l).length by
      rw [List.length_cons]; ring] at this

/-! ## The certificates -/

/-- The check of a schedule at the rate `m`: every listed cell is at or right of `-300`, and the
run from the single cell left alone for one block, with the first flips, and the run from the
clear state, with the second, end at one number. -/
private def check150 (m : ℕ) (L : List (ℤ × Option ℤ)) : Bool :=
  (L.map fun b => some b.1).all (fun c => decide (-300 ≤ c.getD 0)) &&
  (L.map Prod.snd).all (fun c => decide (-300 ≤ c.getD 0)) &&
  natRun150 m (300 + m) (natStep150^[m] (2 ^ 300)) (L.map fun b => some b.1)
    == natRun150 m (300 + m) 0 (L.map Prod.snd)

private theorem meet_of_check150 (m : ℕ) (L : List (ℤ × Option ℤ)) (h : check150 m L = true) :
    ∃ k z, ReachesWithHits ((finRule f150 hq150)^[m])
        ((finRule f150 hq150)^[m] (Finsupp.single 0 1)) k z ∧
      ReachesWithHits ((finRule f150 hq150)^[m]) 0 k z := by
  simp only [check150, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have he : Holds150 300 (2 ^ 300) (Finsupp.single 0 1) := by
    have := holds150_single 300 0 (by omega)
    rwa [show ((0 : ℤ) + (300 : ℕ)).toNat = 300 by omega] at this
  have hx := holds150_run m 300 _ (Nat.le_add_right _ _) h1 (holds150_iterate he m)
  have hy := holds150_run m 300 _ (Nat.le_add_right _ m) h2 (holds150_zero (300 + m))
  have heq : run150 m ((finRule f150 hq150)^[m] (Finsupp.single 0 1)) (L.map fun b => some b.1)
      = run150 m 0 (L.map Prod.snd) := by
    ext i
    rw [hx i, hy i, h3, List.length_map, List.length_map]
  have r1 := reachesWithHits_run150 m (L.map fun b => some b.1)
    ((finRule f150 hq150)^[m] (Finsupp.single 0 1))
  have r2 := reachesWithHits_run150 m (L.map Prod.snd) 0
  rw [heq, List.length_map] at r1
  rw [List.length_map] at r2
  exact ⟨_, _, r1, r2⟩

/-- The flip of the run from the single cell at the entry `k` of a schedule of integers: the cell
`k`, and nothing at a negative entry. -/
private def flipSingle150 (k : ℤ) : Option ℤ := if 0 ≤ k then some k else none

/-- The flip of the run from the clear state at the entry `k` of a schedule of integers: the cell
`-k` at a positive entry, and nothing otherwise. -/
private def flipClear150 (k : ℤ) : Option ℤ := if 0 < k then some (-k) else none

/-- The check of a schedule of integers at the rate `m`: every listed cell is at or right of
`-400`, and the runs from the single cell and from the clear state end at one number. -/
private def checkSingle150 (m : ℕ) (L : List ℤ) : Bool :=
  (L.map flipSingle150).all (fun c => decide (-400 ≤ c.getD 0)) &&
  (L.map flipClear150).all (fun c => decide (-400 ≤ c.getD 0)) &&
  natRun150 m 400 (2 ^ 400) (L.map flipSingle150) == natRun150 m 400 0 (L.map flipClear150)

private theorem meet_of_checkSingle150 (m : ℕ) (L : List ℤ) (h : checkSingle150 m L = true) :
    ∃ k z, ReachesWithHits ((finRule f150 hq150)^[m]) (Finsupp.single 0 1) k z ∧
      ReachesWithHits ((finRule f150 hq150)^[m]) 0 k z := by
  simp only [checkSingle150, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have he : Holds150 400 (2 ^ 400) (Finsupp.single 0 1) := by
    have := holds150_single 400 0 (by omega)
    rwa [show ((0 : ℤ) + (400 : ℕ)).toNat = 400 by omega] at this
  have hx := holds150_run m 400 _ le_rfl h1 he
  have hy := holds150_run m 400 _ le_rfl h2 (holds150_zero 400)
  have heq : run150 m (Finsupp.single 0 1) (L.map flipSingle150)
      = run150 m 0 (L.map flipClear150) := by
    ext i
    rw [hx i, hy i, h3, List.length_map, List.length_map]
  have r1 := reachesWithHits_run150 m (L.map flipSingle150) (Finsupp.single 0 1)
  have r2 := reachesWithHits_run150 m (L.map flipClear150) 0
  rw [heq, List.length_map] at r1
  rw [List.length_map] at r2
  exact ⟨_, _, r1, r2⟩

/-- The single cell and the clear state at rate `7`, by a schedule of 82 blocks. -/
private theorem meet_single_clear_seven :
    ∃ k z, ReachesWithHits ((finRule f150 hq150)^[7]) (Finsupp.single 0 1) k z ∧
      ReachesWithHits ((finRule f150 hq150)^[7]) 0 k z :=
  meet_of_checkSingle150 7
    [0, 3, 8, 2, 31, -1, 5, 16, 47, 22, 10, 86, 20, 34, 66, 93, 55, 5, 62, 88, 2, 111, 2, 87,
      162, 77, 120, 153, 190, 27, 194, 211, 215, 36, 5, 15, 197, 249, 178, 95, 40, 296, 185, 145,
      255, 104, 16, 14, 141, 24, 1, 228, 96, 123, 381, 72, 72, 240, 384, 192, 387, 387, 195, 360,
      216, 24, 192, -1, -1, 192, -1, 384, 384, -1, -1, -1, 384, -1, 192, 384, -1, 192]
    (by decide +kernel)

/-- **Rule `150` at rates `1`, `3`, `5` and `7`**: the run from the single cell `Finsupp.single 0 1`
left alone for one block of `m` steps and the run from the clear state `0` are brought to one
state ([RuleSpace] §6 Proposition 6.12). -/
theorem exists_reachesWithHits_single_f150 {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f150 hq150)^[m])
        ((LocalRule.finRule f150 hq150)^[m] (Finsupp.single 0 1)) k z ∧
      ReachesWithHits ((LocalRule.finRule f150 hq150)^[m]) 0 k z := by
  rcases hm with rfl | rfl | rfl | rfl
  · exact meet_of_check150 1 [(-3, none), (-4, some (-1)), (-2, some 4)] (by decide +kernel)
  · exact meet_of_check150 3 [(-2, none), (-9, some (-6)), (-11, some 10), (-11, some 1),
      (-6, some 18)] (by decide +kernel)
  · exact meet_of_check150 5
      [(6, some 14), (0, some 18), (-12, some 20), (-11, some (-2)), (-2, some 23),
        (6, some 16), (-15, some 45), (-37, some 33), (-39, some 36), (33, some 41),
        (-18, some 43), (-12, some 4), (-23, some 44), (-77, some 31), (-15, some 70),
        (-74, some 59), (-41, some 57), (-31, some 26), (50, some 107), (47, some 113),
        (47, some 109), (-17, some 69), (-98, none), (9, some 74), (0, some 4),
        (-128, some 113), (-37, some 103), (-113, some 5), (81, some 159), (-102, some (-3)),
        (-2, some 0), (-155, some 173), (-151, some 46), (-130, some 106), (-40, some 156),
        (-100, some (-11)), (-180, some (-148)), (-171, some 32), (75, some 125),
        (-95, some (-89)), (-175, some 221), (122, some 198), (59, some 190),
        (-231, some 118), (-231, some (-106)), (-243, some 3), (-249, some 255),
        (-256, some (-160)), (-117, some 267), (-271, some 17), (-105, some 279),
        (-282, some (-186)), (-287, some 289)]
      (by decide +kernel)
  · exact exists_reachesWithHits_image_single_of_single _
      f150_finRule_zero f150_finRule_squaring 7 meet_single_clear_seven

/-- **Rule `150` under a flip after every `m * 2 ^ r`-th step, `m` equal to `1`, `3`, `5` or `7`**,
any two finite starts are brought to one state ([RuleSpace] §6 Proposition 6.12). Nothing is said
of a rate whose odd part is `9` or more. -/
theorem exists_reachesWithHits_common_f150 {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) (r : ℕ)
    (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f150 hq150)^[m * 2 ^ r]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f150 hq150)^[m * 2 ^ r]) y k z :=
  exists_reachesWithHits_common_of_single _ f150_finRule_add f150_finRule_translate
    f150_finRule_squaring _
    (exists_reachesWithHits_single_two_pow_mul _ f150_finRule_squaring m r
      (exists_reachesWithHits_single_f150 hm)) x y

/-! ## The hypotheses hold together -/

/-- The hypotheses of `exists_reachesWithHits_common_of_single` hold together at rule `150` and
rate `5`. -/
theorem exists_reachesWithHits_common_of_single_nonvacuous :
    (∀ x y : FiniteConfiguration, LocalRule.finRule f150 hq150 (x + y)
      = LocalRule.finRule f150 hq150 x + LocalRule.finRule f150 hq150 y) ∧
    (∀ (a : ℤ) (x : FiniteConfiguration),
      LocalRule.finRule f150 hq150 (FiniteConfiguration.translate a x)
        = FiniteConfiguration.translate a (LocalRule.finRule f150 hq150 x)) ∧
    (∀ x : FiniteConfiguration,
      LocalRule.finRule f150 hq150
          (LocalRule.finRule f150 hq150 (Finsupp.mapDomain (fun i : ℤ => 2 * i) x))
        = Finsupp.mapDomain (fun i : ℤ => 2 * i) (LocalRule.finRule f150 hq150 x)) ∧
    ∃ k z, ReachesWithHits ((LocalRule.finRule f150 hq150)^[5])
        ((LocalRule.finRule f150 hq150)^[5] (Finsupp.single 0 1)) k z ∧
      ReachesWithHits ((LocalRule.finRule f150 hq150)^[5]) 0 k z :=
  ⟨f150_finRule_add, f150_finRule_translate, f150_finRule_squaring,
    exists_reachesWithHits_single_f150 (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- The hypotheses of `exists_reachesWithHits_single_two_pow_mul` hold together at rule `150` and
rate `3`. -/
theorem exists_reachesWithHits_single_two_pow_mul_nonvacuous :
    (∀ x : FiniteConfiguration,
      LocalRule.finRule f150 hq150
          (LocalRule.finRule f150 hq150 (Finsupp.mapDomain (fun i : ℤ => 2 * i) x))
        = Finsupp.mapDomain (fun i : ℤ => 2 * i) (LocalRule.finRule f150 hq150 x)) ∧
    ∃ k z, ReachesWithHits ((LocalRule.finRule f150 hq150)^[3])
        ((LocalRule.finRule f150 hq150)^[3] (Finsupp.single 0 1)) k z ∧
      ReachesWithHits ((LocalRule.finRule f150 hq150)^[3]) 0 k z :=
  ⟨f150_finRule_squaring, exists_reachesWithHits_single_f150 (Or.inr (Or.inl rfl))⟩

/-- The hypotheses of `exists_reachesWithHits_image_single_of_single` hold together at rule `150`
and rate `7`. -/
theorem exists_reachesWithHits_image_single_of_single_nonvacuous :
    LocalRule.finRule f150 hq150 0 = 0 ∧
    (∀ x : FiniteConfiguration,
      LocalRule.finRule f150 hq150
          (LocalRule.finRule f150 hq150 (Finsupp.mapDomain (fun i : ℤ => 2 * i) x))
        = Finsupp.mapDomain (fun i : ℤ => 2 * i) (LocalRule.finRule f150 hq150 x)) ∧
    ∃ k z, ReachesWithHits ((LocalRule.finRule f150 hq150)^[7]) (Finsupp.single 0 1) k z ∧
      ReachesWithHits ((LocalRule.finRule f150 hq150)^[7]) 0 k z :=
  ⟨f150_finRule_zero, f150_finRule_squaring, meet_single_clear_seven⟩

/-- The hypotheses of `exists_reachesWithHits_common_of_finset` hold together, at rule `150`,
rate `1` and the cells `0` and `1`; those of `exists_reachesWithHits_common_of_pair` are these at
a fixed pair ([RuleSpace] §6 Proposition 6.13). -/
theorem exists_reachesWithHits_common_of_finset_nonvacuous :
    ∃ (U : FiniteConfiguration → FiniteConfiguration) (g : ℕ) (P : Finset ℤ),
      (∀ x y, U (x + y) = U x + U y) ∧
      (∀ (a : ℤ) (x : FiniteConfiguration),
        U (FiniteConfiguration.translate a x) = FiniteConfiguration.translate a (U x)) ∧
      ∀ w : ℕ, ∃ e ∈ P, ∃ e' ∈ P, e ≠ e' ∧ ∃ k z,
        ReachesWithHits (U^[g]) ((U^[g])^[w] (Finsupp.single e 1 + Finsupp.single e' 1)) k z ∧
        ReachesWithHits (U^[g]) 0 k z := by
  refine ⟨LocalRule.finRule f150 hq150, 1, {0, 1}, f150_finRule_add, f150_finRule_translate,
    fun w => ⟨0, by simp, 1, by simp, zero_ne_one, ?_⟩⟩
  have h := exists_reachesWithHits_common_f150 (m := 1) (Or.inl rfl) 0
    (((LocalRule.finRule f150 hq150)^[1])^[w] (Finsupp.single 0 1 + Finsupp.single 1 1)) 0
  rwa [pow_zero, mul_one] at h

end ECA

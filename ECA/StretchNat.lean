module

public import ECA.StretchColumns
import all ECA.StretchColumns

/-!
# A stretch check on states held as natural numbers
([RuleSpace] §4 Proposition 4.6)

The decided form of the stretch theorem (`eventuallyPeriodic_observedColumn_of_stretchCheck`)
simulates the rule on a list of cells and compares the orbit cell by cell. This module decides the
same hypotheses on states held as natural numbers, so that one step of the rule is a fixed number
of shifts and bitwise operations on one big number and a comparison is one comparison of numbers.

A state is a natural number `N` and an offset `off`: the bit `p` of `N` is the cell `p - off`, so
the cells from `-off` on are read, and every cell left of `-off` is `0`. A seed list is read from
cell `0` on (`listNat`: the bit `i` of the number is the entry `i` of the list, set exactly when
the entry is `1`, shifted by the offset). One step of a quiescent rule is `natStep`: the rule of
Wolfram's number `n` is written in its algebraic normal form over the two-element field, a sum of
the monomials in the left neighbour, the cell and the right neighbour, whose coefficients are
read off the bits of `n`, and each monomial is a bitwise product of the number with its two
shifts. `natRun` runs it a number of steps, and the check `natStretchCheck` computes the states at
the times `T` and `T + P` once each and compares them, as numbers, with the stretch of the state at
time `T` (`natStretch`) and, on the two bands of width `2 P` at the seams, the cells with their
shifts. The offset the check chooses is the least one that keeps the cells it reads
at or right of `-off`: at least `T + P + dL + 2 P + max 0 (-lo)`.

## Main results

* `natStretchCheck` — **the check**, on the number the seed list gives.
* `eventuallyPeriodic_observedColumn_of_natStretchCheck` — **the decided theorem**: if the check
  accepts, every observed column of the seed `listSeed seed` at the rule `wolframRule n` is
  eventually periodic. The only hypothesis besides the check is the quiescence of the rule.
* `eventuallyPeriodic_observedColumn_of_natStretchCheck_nonvacuous` — the check accepts the
  instance of the list-based check, rule `50` from the single seed, and
  `natStretchCheck_wolframRule50_eq_stretchCheck` says the two checks agree there.
* `natStretchCheck_wolframRule110_seed11` — the check rejects rule `110` from the seed `11` at the
  parameters the three seeds below pass.
* `eventuallyPeriodic_observedColumn_wolframRule110_seed101`,
  `eventuallyPeriodic_observedColumn_wolframRule110_seed1111` and
  `eventuallyPeriodic_observedColumn_wolframRule110_seed11001` — **every column of rule `110`
  from each of the seeds `101`, `1111` and `11001` is eventually periodic.** After `600` steps the
  state `160` steps later is the state with everything left of cell `-200` moved `160` cells left,
  the `320` cells left of `-200` repeating with period `160`, and the cells from `-200` on
  unchanged.
-/

open private coe_iterate_listSeed coe_listSeed listConfig_of_lt from ECA.StretchColumns

@[expose] public section

namespace ECA

open LocalRule

/-! ## The states as numbers -/

/-- The number that holds a list of cells: its bit `i` is set exactly when the entry `i` of the
list is `1`, and the bits from the length of the list on are clear. -/
def listNat : List (ZMod 2) → ℕ
  | [] => 0
  | x :: xs => Nat.bit (decide (x = 1)) (listNat xs)

/-- **One step of a quiescent rule on a state held as a number.** With `A`, `N` and `C` the state
shifted one cell to the right, the state and the state shifted one cell to the left, the cell at
bit `p` of the new state is the rule of Wolfram's number `n` at the bits `p` of `A`, `N` and `C`,
written in its algebraic normal form over the two-element field, a sum of monomials in them without
a constant term: the coefficient of each monomial is the sum, in the two-element field, of the
bits of `n` at the subsets of its variables. -/
def natStep (n N : ℕ) : ℕ :=
  let A := N <<< 1
  let C := N >>> 1
  let t := fun (i : ℕ) => n.testBit i
  let c1 := t 1 ^^ t 0
  let c2 := t 2 ^^ t 0
  let c4 := t 4 ^^ t 0
  let c3 := t 3 ^^ t 2 ^^ t 1 ^^ t 0
  let c5 := t 5 ^^ t 4 ^^ t 1 ^^ t 0
  let c6 := t 6 ^^ t 4 ^^ t 2 ^^ t 0
  let c7 := t 7 ^^ t 6 ^^ t 5 ^^ t 4 ^^ t 3 ^^ t 2 ^^ t 1 ^^ t 0
  (if c1 then C else 0) ^^^ (if c2 then N else 0) ^^^ (if c4 then A else 0) ^^^
  (if c3 then N &&& C else 0) ^^^ (if c5 then A &&& C else 0) ^^^ (if c6 then A &&& N else 0) ^^^
  (if c7 then A &&& N &&& C else 0)

/-- **`t` steps of a quiescent rule on a state held as a number**, each state computed once. -/
def natRun (n : ℕ) : ℕ → ℕ → ℕ
  | 0, N => N
  | t + 1, N => natRun n t (natStep n N)

/-- **The stretch of a state held as a number** with the offset `off`: the bit `p` is the cell
`p - off`; the cells left of `lo` are read `dL` cells to the right, the cells from `lo` to `hi` are
kept, and the cells from `hi` on are read `dR` cells to the left. -/
def natStretch (lo hi : ℤ) (off dL dR : ℕ) (N : ℕ) : ℕ :=
  let a := (lo + off).toNat
  let b := (hi + off).toNat
  ((N >>> dL) % 2 ^ a) ||| (((N >>> a) % 2 ^ (b - a)) <<< a) ||| (((N <<< dR) >>> b) <<< b)

/-- **Proposition 4.6's hypotheses, decided on states held as numbers.** The seed list is read from
cell `0` on, at the offset `T + P + dL + 2 P + max 0 (-lo)`; the check computes the state at time
`T` and the state `P` steps later, and accepts when `0 < P`, `dL` and `dR` are at most `hi - lo`,
the later state is the stretch of the earlier one, and the earlier state repeats itself under the
left shift on the `2 P` cells from `lo - 2 P` and under the right shift on the `2 P` cells from
`hi`. The rule is the one of Wolfram's number `n`, quiescent when `n` is even. -/
def natStretchCheck (n : ℕ) (seed : List (ZMod 2)) (T P : ℕ) (lo hi : ℤ) (dL dR : ℕ) : Bool :=
  let off : ℕ := T + P + dL + 2 * P + (-lo).toNat
  let N0 := natRun n T (listNat seed <<< off)
  let N1 := natRun n P N0
  let s := (lo - 2 * P + off).toNat
  let b := (hi + off).toNat
  let b' := (hi - dR + off).toNat
  decide (0 < P) && decide ((dL : ℤ) ≤ hi - lo) && decide ((dR : ℤ) ≤ hi - lo) &&
  (N1 == natStretch lo hi off dL dR N0) &&
  ((N0 >>> s) % 2 ^ (2 * P) == (N0 >>> (s + dL)) % 2 ^ (2 * P)) &&
  ((N0 >>> b) % 2 ^ (2 * P) == (N0 >>> b') % 2 ^ (2 * P))

/-! ## The bits of a step -/

private def boolZ (b : Bool) : ZMod 2 := if b then 1 else 0

private def cellBit (off N : ℕ) (x : ℤ) : Bool := decide (0 ≤ x + off) && N.testBit (x + off).toNat

private def cellZ (off N : ℕ) (x : ℤ) : ZMod 2 := boolZ (cellBit off N x)

private def natTable (n : ℕ) (a b c : Bool) : Bool :=
  n.testBit (4 * a.toNat + 2 * b.toNat + c.toNat)

private theorem boolZ_val (b : Bool) : (boolZ b).val = b.toNat := by
  cases b <;> rfl

private theorem boolZ_decide (a : ZMod 2) : boolZ (decide (a = 1)) = a := by
  fin_cases a <;> rfl

private theorem natCast_div_mod (n i : ℕ) :
    ((n / 2 ^ i % 2 : ℕ) : ZMod 2) = boolZ (n.testBit i) := by
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;>
    simp [boolZ, Nat.testBit_eq_decide_div_mod_eq, h]

private theorem wolframRule_boolZ (n : ℕ) (a b c : Bool) :
    wolframRule n (boolZ a) (boolZ b) (boolZ c) = boolZ (natTable n a b c) := by
  simp only [wolframRule, boolZ_val, natTable]
  exact natCast_div_mod n _

private theorem testBit_zero_of_quiescent (n : ℕ) (hq : wolframRule n 0 0 0 = 0) :
    n.testBit 0 = false := by
  have h := wolframRule_boolZ n false false false
  have h0 : boolZ false = 0 := rfl
  rw [h0, hq] at h
  cases hb : natTable n false false false
  · simpa [natTable] using hb
  · rw [hb] at h
    exact absurd h.symm (by decide)

private theorem testBit_ite_zero (c : Bool) (X p : ℕ) :
    (if c then X else 0).testBit p = (c && X.testBit p) := by
  cases c <;> simp

private theorem anf_correct (t : ℕ → Bool) (h0 : t 0 = false) (a b c : Bool) :
    ((((t 1 ^^ t 0) && c) ^^ ((t 2 ^^ t 0) && b) ^^ ((t 4 ^^ t 0) && a) ^^
      ((t 3 ^^ t 2 ^^ t 1 ^^ t 0) && (b && c)) ^^ ((t 5 ^^ t 4 ^^ t 1 ^^ t 0) && (a && c)) ^^
      ((t 6 ^^ t 4 ^^ t 2 ^^ t 0) && (a && b)) ^^
      ((t 7 ^^ t 6 ^^ t 5 ^^ t 4 ^^ t 3 ^^ t 2 ^^ t 1 ^^ t 0) && (a && b && c)))) =
      t (4 * a.toNat + 2 * b.toNat + c.toNat) := by
  cases a <;> cases b <;> cases c <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.reduceMul, Nat.reduceAdd, h0]
  all_goals
    generalize t 1 = t1
    generalize t 2 = t2
    generalize t 3 = t3
    generalize t 4 = t4
    generalize t 5 = t5
    generalize t 6 = t6
    generalize t 7 = t7
    revert t1 t2 t3 t4 t5 t6 t7
    decide

private theorem natStep_testBit (n N p : ℕ) (h0 : n.testBit 0 = false) :
    (natStep n N).testBit p =
      natTable n (decide (1 ≤ p) && N.testBit (p - 1)) (N.testBit p) (N.testBit (p + 1)) := by
  simp only [natStep, Nat.testBit_xor, testBit_ite_zero, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, ge_iff_le, add_comm 1 p]
  exact anf_correct (fun i => n.testBit i) h0 _ _ _

private theorem cellBit_natStep (n N off : ℕ) (x : ℤ) (h0 : n.testBit 0 = false)
    (hx : 0 ≤ x + off) :
    cellBit off (natStep n N) x =
      natTable n (cellBit off N (x - 1)) (cellBit off N x) (cellBit off N (x + 1)) := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = x + off := ⟨(x + off).toNat, by omega⟩
  have e0 : (x + off).toNat = p := by omega
  have e2 : (x + 1 + off).toNat = p + 1 := by omega
  have e3 : decide (0 ≤ x + 1 + (off : ℤ)) = true := by simp; omega
  have e4 : decide (0 ≤ x + (off : ℤ)) = true := by simp; omega
  have e5 : decide (0 ≤ x - 1 + (off : ℤ)) = decide (1 ≤ p) := by
    apply decide_eq_decide.mpr; omega
  have e6 : (x - 1 + off).toNat = p - 1 := by omega
  simp only [cellBit, natStep_testBit n N p h0, e0, e2, e3, e4, e5, e6, Bool.true_and]

private theorem listNat_testBit (L : List (ZMod 2)) (i : ℕ) :
    (listNat L).testBit i = decide (L.getD i 0 = 1) := by
  induction L generalizing i with
  | nil => simp [listNat]
  | cons x xs ih =>
    cases i with
    | zero => simp [listNat]
    | succ i => simp [listNat, Nat.testBit_bit_succ, ih]

private theorem natRun_succ (n : ℕ) (t N : ℕ) : natRun n (t + 1) N = natStep n (natRun n t N) := by
  induction t generalizing N with
  | zero => rfl
  | succ t ih => rw [natRun, ih, natRun]

private theorem natRun_add (n : ℕ) (a b N : ℕ) :
    natRun n (a + b) N = natRun n b (natRun n a N) := by
  induction a generalizing N with
  | zero => simp [natRun]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring]
    change natRun n (a + b) (natStep n N) = natRun n b (natRun n a (natStep n N))
    exact ih _

/-! ## The run holds the orbit -/

private theorem iterate_zero_of_lt (f : LocalRule) (hq : f 0 0 0 = 0) (seed : List (ZMod 2))
    (t : ℕ) (x : ℤ) (h : x < -(t : ℤ)) :
    ⇑((finRule f hq)^[t] (listSeed seed)) x = 0 := by
  rw [coe_iterate_listSeed]
  exact listConfig_of_lt _ _ _ (by omega)

private theorem cellZ_initial (seed : List (ZMod 2)) (off : ℕ) (x : ℤ) :
    cellZ off (listNat seed <<< off) x = ⇑(listSeed seed) x := by
  rw [coe_listSeed]
  simp only [cellZ, cellBit, listConfig, listVal, sub_zero, Nat.testBit_shiftLeft,
    listNat_testBit]
  by_cases hx : 0 ≤ x
  · have h1 : decide (0 ≤ x + (off : ℤ)) = true := by simp; omega
    have h2 : decide ((x + off).toNat ≥ off) = true := by simp; omega
    have h3 : (x + off).toNat - off = x.toNat := by omega
    simp only [h1, h2, h3, hx, Bool.true_and, ite_true]
    exact boolZ_decide _
  · by_cases hx2 : 0 ≤ x + (off : ℤ)
    · have h2 : decide ((x + off).toNat ≥ off) = false := by simp; omega
      simp [h2, hx, boolZ]
    · have h1 : decide (0 ≤ x + (off : ℤ)) = false := by simp; omega
      simp [h1, hx, boolZ]

private theorem cellZ_natRun (n : ℕ) (hq : wolframRule n 0 0 0 = 0) (seed : List (ZMod 2))
    (off : ℕ) :
    ∀ t : ℕ, t ≤ off → ∀ x : ℤ, cellZ off (natRun n t (listNat seed <<< off)) x =
      ⇑((finRule (wolframRule n) hq)^[t] (listSeed seed)) x := by
  have h0 := testBit_zero_of_quiescent n hq
  intro t
  induction t with
  | zero => intro _ x; exact cellZ_initial seed off x
  | succ t ih =>
    intro ht x
    have ih' := ih (by omega)
    rw [coe_finRule_iterate, Function.iterate_succ_apply']
    change _ = wolframRule n _ _ _
    rw [← coe_finRule_iterate (wolframRule n) hq]
    by_cases hx : 0 ≤ x + off
    · rw [natRun_succ]
      simp only [cellZ, cellBit_natStep n _ off x h0 hx]
      rw [← ih' (x - 1), ← ih' x, ← ih' (x + 1)]
      exact (wolframRule_boolZ n _ _ _).symm
    · have h1 : cellZ off (natRun n (t + 1) (listNat seed <<< off)) x = 0 := by
        have : decide (0 ≤ x + (off : ℤ)) = false := by simp; omega
        simp [cellZ, cellBit, this, boolZ]
      rw [h1, iterate_zero_of_lt (wolframRule n) hq seed t (x - 1) (by omega),
        iterate_zero_of_lt (wolframRule n) hq seed t x (by omega),
        iterate_zero_of_lt (wolframRule n) hq seed t (x + 1) (by omega), hq]

/-! ## The stretch of a number -/

private theorem cellZ_natStretch (lo hi : ℤ) (off dL dR N : ℕ) (hlh : lo ≤ hi) (x : ℤ)
    (hx : 0 ≤ x + off) :
    cellZ off (natStretch lo hi off dL dR N) x = stretch lo hi dL dR (cellZ off N) x := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = x + off := ⟨(x + off).toNat, by omega⟩
  have e0 : (x + off).toNat = p := by omega
  have e1 : decide (0 ≤ x + (off : ℤ)) = true := by simp; omega
  simp only [cellZ, cellBit, natStretch, stretch, e0, e1, Bool.true_and, Nat.testBit_or,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h1 : x < lo
  · have a1 : decide (p < (lo + ↑off).toNat) = true := by simp; omega
    have a2 : decide (p ≥ (lo + ↑off).toNat) = false := by simp; omega
    have a3 : decide (p ≥ (hi + ↑off).toNat) = false := by simp; omega
    have a4 : decide (0 ≤ x + (dL : ℤ) + off) = true := by simp; omega
    have a5 : (x + dL + off).toNat = dL + p := by omega
    simp only [h1, ↓reduceIte, a1, a2, a3, a4, a5, Bool.true_and, Bool.false_and,
      Bool.or_false]
  · by_cases h2 : x < hi
    · have b1 : decide (p < (lo + ↑off).toNat) = false := by simp; omega
      have b2 : decide (p ≥ (lo + ↑off).toNat) = true := by simp; omega
      have b3 : decide (p - (lo + ↑off).toNat < (hi + ↑off).toNat - (lo + ↑off).toNat) = true := by
        simp; omega
      have b4 : decide (p ≥ (hi + ↑off).toNat) = false := by simp; omega
      have b5 : (lo + ↑off).toNat + (p - (lo + ↑off).toNat) = p := by omega
      simp only [h1, h2, ↓reduceIte, b1, b2, b3, b4, b5, Bool.true_and, Bool.false_and,
        Bool.or_false, Bool.false_or]
    · have c1 : decide (p < (lo + ↑off).toNat) = false := by simp; omega
      have c2 : decide (p ≥ (lo + ↑off).toNat) = true := by simp; omega
      have c3 : decide (p - (lo + ↑off).toNat < (hi + ↑off).toNat - (lo + ↑off).toNat) = false := by
        simp; omega
      have c4 : decide (p ≥ (hi + ↑off).toNat) = true := by simp; omega
      have c5 : (hi + ↑off).toNat + (p - (hi + ↑off).toNat) = p := by omega
      simp only [h1, h2, ↓reduceIte, c1, c2, c3, c4, c5, Bool.true_and, Bool.false_and,
        Bool.or_false, Bool.false_or]
      by_cases hc : dR ≤ p
      · have d1 : decide (p ≥ dR) = true := by simp; omega
        have d2 : decide (0 ≤ x - (dR : ℤ) + off) = true := by simp; omega
        have d3 : (x - dR + off).toNat = p - dR := by omega
        simp only [d1, d2, d3, Bool.true_and]
      · have d1 : decide (p ≥ dR) = false := by simp; omega
        have d2 : decide (0 ≤ x - (dR : ℤ) + off) = false := by simp; omega
        simp only [d1, d2, Bool.false_and]

/-! ## The bands -/

private theorem cellZ_band (N off P : ℕ) (u v : ℤ) (hu : 0 ≤ u + off) (hv : 0 ≤ v + off)
    (h : (N >>> (u + off).toNat) % 2 ^ (2 * P) = (N >>> (v + off).toNat) % 2 ^ (2 * P)) (y : ℤ)
    (h1 : u ≤ y) (h2 : y < u + 2 * P) : cellZ off N y = cellZ off N (y + (v - u)) := by
  have hk := congrArg (fun m => m.testBit (y - u).toNat) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hk
  have a1 : decide ((y - u).toNat < 2 * P) = true := by simp; omega
  have a2 : decide (0 ≤ y + (off : ℤ)) = true := by simp; omega
  have a3 : decide (0 ≤ y + (v - u) + (off : ℤ)) = true := by simp; omega
  have a4 : (u + off).toNat + (y - u).toNat = (y + off).toNat := by omega
  have a5 : (v + off).toNat + (y - u).toNat = (y + (v - u) + off).toNat := by omega
  simp only [a1, a4, a5, Bool.true_and] at hk
  simp only [cellZ, cellBit, a2, a3, hk, Bool.true_and]

/-! ## The decided theorem -/

/-- **A decided stretch on numbers makes every observed column eventually periodic.** If
`natStretchCheck` accepts the parameters at a seed list, the three hypotheses of the conditional
theorem hold for the seed it reads, at the rule of Wolfram's number `n`, which is quiescent: the
run of the rule on numbers holds the orbit cell by cell with `0` left of the offset, the stretch
and the two bands are compared there, and the cells left of the offset are `0` on both sides of
the stretch. -/
theorem eventuallyPeriodic_observedColumn_of_natStretchCheck (n : ℕ)
    (hq : wolframRule n 0 0 0 = 0) (seed : List (ZMod 2)) (T P : ℕ) (lo hi : ℤ) (dL dR : ℕ)
    (h : natStretchCheck n seed T P lo hi dL dR = true) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule n) hq) (listSeed seed) i) := by
  simp only [natStretchCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hP, hdL⟩, hdR⟩, hst⟩, hbl⟩, hbr⟩ := h
  set off : ℕ := T + P + dL + 2 * P + (-lo).toNat with hoff
  have hrun0 := cellZ_natRun n hq seed off T (by omega)
  have hrun1 := cellZ_natRun n hq seed off (T + P) (by omega)
  rw [natRun_add] at hrun1
  set N0 := natRun n T (listNat seed <<< off) with hN0
  set N1 := natRun n P N0 with hN1
  have hfun : ⇑((finRule (wolframRule n) hq)^[T] (listSeed seed)) = cellZ off N0 :=
    funext fun x => (hrun0 x).symm
  refine eventuallyPeriodic_observedColumn_of_stretch (wolframRule n) hq (listSeed seed) T P hP lo
    hi dL dR hdL hdR ?_ ?_ ?_ i
  · intro x
    by_cases hx : 0 ≤ x + off
    · rw [hfun, ← hrun1 x, hst, cellZ_natStretch _ _ _ _ _ _ (by omega) x hx]
    · rw [iterate_zero_of_lt (wolframRule n) hq seed (T + P) x (by omega)]
      unfold stretch
      split_ifs
      · exact (iterate_zero_of_lt (wolframRule n) hq seed T _ (by omega)).symm
      · exact (iterate_zero_of_lt (wolframRule n) hq seed T _ (by omega)).symm
      · exact (iterate_zero_of_lt (wolframRule n) hq seed T _ (by omega)).symm
  · intro y h1 h2
    rw [hfun]
    have e : (lo - 2 * P + dL + off).toNat = (lo - 2 * P + off).toNat + dL := by omega
    rw [← e] at hbl
    have := cellZ_band N0 off P (lo - 2 * P) (lo - 2 * P + dL) (by omega) (by omega) hbl y h1
      (by omega)
    rwa [show y + (lo - 2 * P + dL - (lo - 2 * P)) = y + dL by ring] at this
  · intro y h1 h2
    rw [hfun]
    have := cellZ_band N0 off P hi (hi - dR) (by omega) (by omega) hbr y h1 h2
    rwa [show y + (hi - dR - hi) = y - dR by ring] at this

/-! ## Instances -/

/-- **The check accepts at an instance**: rule `50` from the single seed with `T = 16`, `P = 2`,
seams `-4` and `5` and shifts `2` and `2`, where the rule is quiescent and the list-based check
accepts as well, so the decided theorem applies there. -/
theorem eventuallyPeriodic_observedColumn_of_natStretchCheck_nonvacuous :
    wolframRule 50 0 0 0 = 0 ∧ natStretchCheck 50 [1] 16 2 (-4) 5 2 2 = true :=
  ⟨by decide, by decide +kernel⟩

/-- The check on numbers and the check on lists agree at rule `50` from the single seed with
`T = 16`, `P = 2`, seams `-4` and `5` and shifts `2` and `2`. -/
theorem natStretchCheck_wolframRule50_eq_stretchCheck :
    natStretchCheck 50 [1] 16 2 (-4) 5 2 2 = stretchCheck (wolframRule 50) [1] 16 2 (-4) 5 2 2 := by
  decide +kernel

/-- **The check rejects**: rule `110` from the seed `11` at `T = 600`, `P = 160`, seams `-200`
and `-40` and shifts `160` and `0`, the parameters at which the seeds `101`, `1111` and `11001`
pass; one moving structure is left behind the front. -/
theorem natStretchCheck_wolframRule110_seed11 :
    natStretchCheck 110 [1, 1] 600 160 (-200) (-40) 160 0 = false := by
  decide +kernel

/-- **Every column of rule `110` from the seed `101` is eventually periodic.** After `600` steps
the state `160` steps later is the state with everything left of cell `-200` moved `160` cells
left, the `320` cells left of `-200` repeating with period `160`, and the cells from `-200` on
unchanged. The three hypotheses of the stretch theorem are decided on states held as numbers. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed101
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 0, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natStretchCheck 110 hq [1, 0, 1] 600 160 (-200) (-40) 160 0
    (by decide +kernel) i

/-- **Every column of rule `110` from the seed `1111` is eventually periodic**, by the same
stretch as for the seed `101`: after `600` steps the state `160` steps later is the state with
everything left of cell `-200` moved `160` cells left, the `320` cells left of `-200` repeating
with period `160`, and the cells from `-200` on unchanged. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed1111
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 1, 1, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natStretchCheck 110 hq [1, 1, 1, 1] 600 160 (-200) (-40)
    160 0 (by decide +kernel) i

/-- **Every column of rule `110` from the seed `11001` is eventually periodic**, by the same
stretch as for the seed `101`: after `600` steps the state `160` steps later is the state with
everything left of cell `-200` moved `160` cells left, the `320` cells left of `-200` repeating
with period `160`, and the cells from `-200` on unchanged. -/
theorem eventuallyPeriodic_observedColumn_wolframRule110_seed11001
    (hq : wolframRule 110 0 0 0 = 0) (i : ℤ) :
    DrivenColumns.EventuallyPeriodic
      (observedColumn (finRule (wolframRule 110) hq) (listSeed [1, 1, 0, 0, 1]) i) :=
  eventuallyPeriodic_observedColumn_of_natStretchCheck 110 hq [1, 1, 0, 0, 1] 600 160 (-200) (-40)
    160 0 (by decide +kernel) i

end ECA

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_of_natStretchCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_of_natStretchCheck

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_of_natStretchCheck_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_of_natStretchCheck_nonvacuous

set_option linter.style.longLine false in
/-- info: 'ECA.natStretchCheck_wolframRule50_eq_stretchCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.natStretchCheck_wolframRule50_eq_stretchCheck

set_option linter.style.longLine false in
/-- info: 'ECA.natStretchCheck_wolframRule110_seed11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.natStretchCheck_wolframRule110_seed11

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed101' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed101

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1111' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed1111

set_option linter.style.longLine false in
/-- info: 'ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11001' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.eventuallyPeriodic_observedColumn_wolframRule110_seed11001

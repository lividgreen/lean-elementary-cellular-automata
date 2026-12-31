module

public import ECA.CoarseGrainingRight

/-!
# A congruence of the supercell rule at every elementary rule outside the sixteen

Israeli and Goldenfeld (Phys. Rev. E 73 (2006) 026203) coarse-grain a cellular automaton by
grouping cells into supercells and asking for a projection of the supercell values that a coarse
rule commutes with; the kernel of such a projection is a congruence of the supercell rule
(`ECA.LocalRule.IsSuperCongruence`). Song and Grochow (arXiv:2012.12153) list among their open
questions whether the sixteen rules Israeli and Goldenfeld could not coarse-grain can be
coarse-grained at all. The sixteen rules permutive at one end with
a nonzero quadratic term have none, at every supercell size
(`ECA.isSuperCongruence_trivial_wolframRule`); this module shows that each of the other `240`
Wolfram numbers below `256` has one, at a supercell size of at most six cells.

## Main results

* `ECA.exists_nontrivial_superCongruence_wolframRule` — at every Wolfram number below `256` outside
  the sixteen there is a supercell size and a congruence of the supercell rule relating two
  distinct rows and not every pair of rows.
* `ECA.exists_nontrivial_superCongruence_wolframRule_nonvacuous` — the hypotheses hold at `110`.
* `ECA.exists_nontrivial_superCongruence_wolframRule_iff` — the characterization over the `256`
  rules: such a congruence exists exactly outside the sixteen.
* `ECA.exists_coarseGraining_wolframRule_iff` — the same in the literature's form, a projection of
  the rows that a coarse rule commutes with, neither injective nor constant.

## Method

For each of the `240` rules a table `P` assigns to each row of `N` cells a class, and a list `Rl`
holds a row of each class; the tables were found by a search and are checked by the kernel. The
check of one table is a decision over `Nat` encodings: for each slot of the supercell rule and each
row `x` with its class representative `y`, the supercell rule at the triples with that slot `x`
and at the triples with that slot `y` give rows of the same class. All triples of rows are run at
once: the cells of the line are held as bit vectors over the `2 ^ (3 N)` triples, packed in one
number, and one step of the rule is a bitwise operation on that number
(proved equal cell by cell to the line rule). A class check then reads each of the two
resulting rows through the table, again bitwise. Soundness gives, from a table that passes, a
projection to `Fin k` with a coarse rule that the supercell rule commutes with.
-/

@[expose] public section

-- The certificate checks run one after another: run together they need about nineteen gigabytes,
-- in turn about three, in the same time.
set_option Elab.async false

namespace ECA

open LocalRule


private def tz (b : Bool) : ZMod 2 := if b then 1 else 0

private def fvec (n M l v r : ℕ) : ℕ :=
  let nl := M ^^^ l
  let nv := M ^^^ v
  let nr := M ^^^ r
  (if n.testBit 0 then nl &&& nv &&& nr else 0) |||
  (if n.testBit 1 then nl &&& nv &&& r else 0) |||
  (if n.testBit 2 then nl &&& v &&& nr else 0) |||
  (if n.testBit 3 then nl &&& v &&& r else 0) |||
  (if n.testBit 4 then l &&& nv &&& nr else 0) |||
  (if n.testBit 5 then l &&& nv &&& r else 0) |||
  (if n.testBit 6 then l &&& v &&& nr else 0) |||
  (if n.testBit 7 then l &&& v &&& r else 0)

private theorem testBit_ite (b : Bool) (X i : ℕ) :
    (if b then X else 0).testBit i = (b && X.testBit i) := by
  cases b <;> simp

private theorem fvec_testBit (n T l v r t : ℕ) (ht : t < T) :
    (fvec n (2 ^ T - 1) l v r).testBit t =
      n.testBit (4 * (l.testBit t).toNat + 2 * (v.testBit t).toNat + (r.testBit t).toNat) := by
  have hM : (2 ^ T - 1).testBit t = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using ht
  unfold fvec
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_ite, hM]
  generalize l.testBit t = la
  generalize v.testBit t = lb
  generalize r.testBit t = lc
  cases la <;> cases lb <;> cases lc <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.xor_true, Bool.xor_false, Bool.and_true,
      Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_true]

/-- One step of the cell vectors, all `W` of them stored in one number, `T` bits each: the rule
applied bitwise to the vectors of the neighbouring cells. -/
private def stepG (n T W Y : ℕ) : ℕ :=
  fvec n (2 ^ (W * T) - 1) ((Y <<< T) &&& (2 ^ (W * T) - 1)) Y (Y >>> T)

private theorem stepG_testBit (n T W Y p : ℕ) (hp1 : T ≤ p) (hp2 : p < W * T) :
    (stepG n T W Y).testBit p =
      n.testBit (4 * (Y.testBit (p - T)).toNat + 2 * (Y.testBit p).toNat +
        (Y.testBit (p + T)).toNat) := by
  unfold stepG
  rw [fvec_testBit n (W * T) _ _ _ p hp2]
  have hM : (2 ^ (W * T) - 1).testBit p = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hp2
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, hM, Nat.testBit_shiftRight]
  simp [hp1, Nat.add_comm]

private theorem tz_wolfram (n : ℕ) (la lb lc : Bool) :
    wolframRule n (tz la) (tz lb) (tz lc) =
      tz (n.testBit (4 * la.toNat + 2 * lb.toNat + lc.toNat)) := by
  have key : ∀ k : ℕ, ((n / 2 ^ k % 2 : ℕ) : ZMod 2) = tz (n.testBit k) := by
    intro k
    rw [Nat.testBit_eq_decide_div_mod_eq]
    unfold tz
    have : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : n / 2 ^ k % 2 = 0 ∨ n / 2 ^ k % 2 = 1) with h | h <;> simp [h]
  unfold wolframRule
  have e : ∀ b : Bool, (tz b).val = b.toNat := by intro b; cases b <;> decide
  rw [e, e, e]
  exact key _

/-- The cell vectors simulate the line rule, for every triple at once. -/
private theorem iterate_cells (n W T Y : ℕ)
    (c : ℕ → Configuration) (v0 : ℕ → ℕ)
    (hv : ∀ t, t < T → ∀ m, m < W → Y.testBit (m * T + t) = (v0 t).testBit m)
    (hc : ∀ t, t < T → ∀ m : ℕ, m < W → c t (m : ℤ) = tz ((v0 t).testBit m)) (s : ℕ) :
    ∀ t, t < T → ∀ m : ℕ, s ≤ m → m + s < W →
      ((wolframRule n).lineRule)^[s] (c t) (m : ℤ) =
        tz ((((stepG n T W)^[s] Y)).testBit (m * T + t)) := by
  induction s with
  | zero =>
    intro t ht m _ hm
    simp only [Function.iterate_zero, id_eq]
    rw [hc t ht m (by omega), hv t ht m (by omega)]
  | succ s ih =>
    intro t ht m h1 h2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change wolframRule n _ _ _ = _
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e1 : (((m' + 1 : ℕ) : ℤ) - 1) = ((m' : ℕ) : ℤ) := by push_cast; ring
    have e3 : (((m' + 1 : ℕ) : ℤ) + 1) = ((m' + 2 : ℕ) : ℤ) := by push_cast; ring
    have hW : (m' + 2) * T ≤ W * T := Nat.mul_le_mul_right T (by omega)
    have hsm : (m' + 1) * T = m' * T + T := Nat.succ_mul m' T
    have hsm2 : (m' + 2) * T = m' * T + T + T := by rw [Nat.add_mul]; ring
    rw [e1, e3, ih t ht m' (by omega) (by omega), ih t ht (m' + 1) (by omega) (by omega),
      ih t ht (m' + 2) (by omega) (by omega), tz_wolfram,
      stepG_testBit n T W _ ((m' + 1) * T + t) (by omega) (by omega)]
    have e4 : (m' + 1) * T + t - T = m' * T + t := by omega
    have e5 : (m' + 1) * T + t + T = (m' + 2) * T + t := by omega
    rw [e4, e5]

/-- The block `w` of `len` bits repeated `2 ^ j` times. -/
private def rep2 (len w : ℕ) : ℕ → ℕ
  | 0 => w
  | j + 1 => rep2 len w j ||| (rep2 len w j <<< (len * 2 ^ j))

private theorem rep2_testBit (len w : ℕ) (hw : w < 2 ^ len) (j t : ℕ) :
    (rep2 len w j).testBit t = (decide (t < len * 2 ^ j) && w.testBit (t % len)) := by
  induction j generalizing t with
  | zero =>
    simp only [rep2, pow_zero, mul_one]
    by_cases h : t < len
    · simp [h, Nat.mod_eq_of_lt h]
    · have : w.testBit t = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h, this]
  | succ j ih =>
    simp only [rep2, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    have e2 : len * 2 ^ (j + 1) = len * 2 ^ j + len * 2 ^ j := by ring
    by_cases h1 : t < len * 2 ^ j
    · have : ¬ (t ≥ len * 2 ^ j) := by omega
      have h3 : t < len * 2 ^ (j + 1) := by omega
      simp [h1, h3, this]
    · have h2 : t ≥ len * 2 ^ j := by omega
      have e : (t - len * 2 ^ j) % len = t % len := by
        have := Nat.add_mul_mod_self_left (t - len * 2 ^ j) len (2 ^ j)
        rw [Nat.sub_add_cancel h2] at this
        exact this.symm
      rw [e]
      by_cases h3 : t < len * 2 ^ (j + 1)
      · have : t - len * 2 ^ j < len * 2 ^ j := by omega
        simp [h1, h2, h3, this]
      · have : ¬ (t - len * 2 ^ j < len * 2 ^ j) := by omega
        simp [h1, h3, this]


/-- The vector over the `2 ^ D` indices `t` whose bit `t` is bit `q` of `t`. -/
private def bitVec (D q : ℕ) : ℕ :=
  rep2 (2 ^ (q + 1)) (((2 ^ (2 ^ q) - 1) <<< 2 ^ q)) (D - q - 1)

private theorem testBit_blockWord (q r : ℕ) (hr : r < 2 ^ (q + 1)) :
    (((2 ^ (2 ^ q) - 1) <<< 2 ^ q)).testBit r = r.testBit q := by
  have hp : 0 < 2 ^ q := by positivity
  have h2 : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by ring
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : r < 2 ^ q
  · have : r / 2 ^ q = 0 := Nat.div_eq_of_lt h
    simp [this, show ¬ (r ≥ 2 ^ q) by omega]
  · have : r / 2 ^ q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [this, show r ≥ 2 ^ q by omega, show r - 2 ^ q < 2 ^ q by omega]

private theorem bitVec_testBit (D q t : ℕ) (hq : q < D) (ht : t < 2 ^ D) :
    (bitVec D q).testBit t = t.testBit q := by
  unfold bitVec
  have hw : (((2 ^ (2 ^ q) - 1) <<< 2 ^ q)) < 2 ^ (2 ^ (q + 1)) := by
    rw [Nat.shiftLeft_eq]
    have h1 : 2 ^ (2 ^ q) - 1 < 2 ^ (2 ^ q) := by
      have : 0 < 2 ^ (2 ^ q) := by positivity
      omega
    have h2 : 2 ^ (2 ^ (q + 1)) = 2 ^ (2 ^ q) * 2 ^ (2 ^ q) := by
      rw [← pow_add]; congr 1; ring
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  rw [rep2_testBit _ _ hw]
  have e : 2 ^ (q + 1) * 2 ^ (D - q - 1) = 2 ^ D := by
    rw [← pow_add]; congr 1; omega
  rw [e, testBit_blockWord q _ (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]
  simp [ht]

/-- Three rows of `N` cells in one number. -/
private theorem row3_testBit (N a b c m : ℕ) (hb : b < 2 ^ N) (ha : a < 2 ^ N) (hc : c < 2 ^ N) :
    (a ||| (b <<< N) ||| (c <<< (2 * N))).testBit m =
      if m < N then a.testBit m else if m < 2 * N then b.testBit (m - N)
        else c.testBit (m - 2 * N) := by
  have fa : ∀ k, N ≤ k → a.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hk))
  have fb : ∀ k, N ≤ k → b.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hk))
  have fc : ∀ k, N ≤ k → c.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hk))
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h1 : m < N
  · simp [h1, show ¬ (m ≥ N) by omega, show ¬ (m ≥ 2 * N) by omega]
  · by_cases h2 : m < 2 * N
    · simp [h1, h2, fa m (by omega), show ¬ (m ≥ 2 * N) by omega, show m ≥ N by omega]
    · simp [h1, h2, fa m (by omega), fb (m - N) (by omega), show m ≥ N by omega,
        show m ≥ 2 * N by omega]


private def cellInit (N s x m : ℕ) : ℕ :=
  if s * N ≤ m ∧ m < (s + 1) * N then
    (if x.testBit (m - s * N) then 2 ^ (2 ^ (3 * N)) - 1 else 0)
  else bitVec (3 * N) m

private def slotRow (N s x t k : ℕ) : ℕ := if s = k then x else (t >>> (k * N)) % 2 ^ N

private def tripleOf (N s x t : ℕ) : ℕ :=
  slotRow N s x t 0 ||| (slotRow N s x t 1 <<< N) ||| (slotRow N s x t 2 <<< (2 * N))

private theorem slotRow_lt (N s x t k : ℕ) (hx : x < 2 ^ N) : slotRow N s x t k < 2 ^ N := by
  unfold slotRow
  split_ifs
  · exact hx
  · exact Nat.mod_lt _ (by positivity)

private theorem slotRow_testBit (N s x t k j : ℕ) (hj : j < N) :
    (slotRow N s x t k).testBit j = if s = k then x.testBit j else t.testBit (k * N + j) := by
  unfold slotRow
  split_ifs with h
  · rfl
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [hj, Nat.add_comm]

private def yInit (f : ℕ → ℕ) (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => yInit f T k ||| (f k <<< (k * T))

private theorem yInit_testBit (f : ℕ → ℕ) (T k : ℕ) (hf : ∀ m, m < k → f m < 2 ^ T) (t : ℕ)
    (ht : t < T) (m : ℕ) :
    (yInit f T k).testBit (m * T + t) = (decide (m < k) && (f m).testBit t) := by
  induction k with
  | zero => simp [yInit]
  | succ k ih =>
    rw [yInit, Nat.testBit_or, ih (fun m hm => hf m (by omega)), Nat.testBit_shiftLeft]
    by_cases hmk : m < k
    · have h1 : (m + 1) * T ≤ k * T := Nat.mul_le_mul_right T hmk
      have h2 : (m + 1) * T = m * T + T := Nat.succ_mul m T
      have : ¬ (m * T + t ≥ k * T) := by omega
      simp [hmk, this, show m < k + 1 by omega]
    · by_cases hmk' : m = k
      · subst hmk'
        simp
      · have hgt : k < m := by omega
        have h1 : (k + 1) * T ≤ m * T := Nat.mul_le_mul_right T hgt
        have h2 : (k + 1) * T = k * T + T := Nat.succ_mul k T
        have : (f k).testBit (m * T + t - k * T) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf k (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [hmk, show ¬ (m < k + 1) by omega, this]

/-- The `W` cell vectors held in `Y`, `T` bits each, as a list. -/
private def cellsOf (Y T W : ℕ) : List ℕ := (List.range W).map fun c => (Y >>> (c * T)) % 2 ^ T

private theorem cellsOf_testBit (Y T W c t : ℕ) (hc : c < W) (ht : t < T) :
    ((cellsOf Y T W).getD c 0).testBit t = Y.testBit (c * T + t) := by
  simp only [cellsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hc,
    Option.map_some, Option.getD_some]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [ht, Nat.add_comm]

private theorem bitVec_lt (D q : ℕ) (hq : q < D) : bitVec D q < 2 ^ (2 ^ D) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold bitVec
  have hw : (((2 ^ (2 ^ q) - 1) <<< 2 ^ q)) < 2 ^ (2 ^ (q + 1)) := by
    rw [Nat.shiftLeft_eq]
    have h1 : 2 ^ (2 ^ q) - 1 < 2 ^ (2 ^ q) := by
      have : 0 < 2 ^ (2 ^ q) := by positivity
      omega
    have h2 : 2 ^ (2 ^ (q + 1)) = 2 ^ (2 ^ q) * 2 ^ (2 ^ q) := by
      rw [← pow_add]; congr 1; ring
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  rw [rep2_testBit _ _ hw]
  have e : 2 ^ (q + 1) * 2 ^ (D - q - 1) = 2 ^ D := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  simp [hi]

private theorem cellInit_lt (N s x m : ℕ) (hm : m < 3 * N) :
    cellInit N s x m < 2 ^ (2 ^ (3 * N)) := by
  unfold cellInit
  split_ifs
  · have : 0 < 2 ^ (2 ^ (3 * N)) := by positivity
    omega
  · positivity
  · exact bitVec_lt _ _ hm

private theorem slotRow_testBit' (N s x t k j : ℕ) (hx : x < 2 ^ N) :
    (slotRow N s x t k).testBit j =
      (decide (j < N) && if s = k then x.testBit j else t.testBit (k * N + j)) := by
  by_cases hj : j < N
  · simp [hj, slotRow_testBit N s x t k j hj]
  · have : (slotRow N s x t k).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (slotRow_lt N s x t k hx)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this, hj]

/-- The cell vectors of the triples with slot `s` replaced by `x`, all in one number. -/
private def initY (N s x : ℕ) : ℕ := yInit (cellInit N s x) (2 ^ (3 * N)) (3 * N)

private theorem initY_testBit (N s x t m : ℕ) (hs : s < 3) (hx : x < 2 ^ N)
    (ht : t < 2 ^ (3 * N)) (hm : m < 3 * N) :
    (initY N s x).testBit (m * 2 ^ (3 * N) + t) = (tripleOf N s x t).testBit m := by
  have hT : (2 ^ (2 ^ (3 * N)) - 1).testBit t = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using ht
  unfold initY
  rw [yInit_testBit _ _ _ (fun m hm => cellInit_lt N s x m hm) t ht m]
  simp only [hm, decide_true, Bool.true_and]
  unfold tripleOf
  rw [row3_testBit N _ _ _ m (slotRow_lt N s x t 1 hx) (slotRow_lt N s x t 0 hx)
    (slotRow_lt N s x t 2 hx)]
  have hb : (bitVec (3 * N) m).testBit t = t.testBit m := bitVec_testBit _ _ _ hm ht
  have hL : (cellInit N s x m).testBit t =
      if s * N ≤ m ∧ m < (s + 1) * N then x.testBit (m - s * N) else t.testBit m := by
    unfold cellInit
    split_ifs with h1 h2
    · rw [hT]; exact h2.symm
    · simpa using h2
    · exact hb
  rw [hL, slotRow_testBit' N s x t 0 _ hx, slotRow_testBit' N s x t 1 _ hx,
    slotRow_testBit' N s x t 2 _ hx]
  have e1 : N ≤ m → N + (m - N) = m := fun h => by omega
  have e2 : 2 * N ≤ m → 2 * N + (m - 2 * N) = m := fun h => by omega
  have d1 : N ≤ m → m < 2 * N → decide (m - N < N) = true := fun h h' => by simp; omega
  have d2 : 2 * N ≤ m → m < 3 * N → decide (m - 2 * N < N) = true := fun h h' => by simp; omega
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
  · by_cases h1 : m < N
    · have n1 : ¬ N ≤ m := by omega
      have n2 : ¬ 2 * N ≤ m := by omega
      have l2 : m < 2 * N := by omega
      simp [h1, n1, n2, l2, hm]
    · by_cases h2 : m < 2 * N
      · have n2 : ¬ 2 * N ≤ m := by omega
        have g1 : N ≤ m := by omega
        simp [h1, h2, n2, g1, e1 g1, d1 g1 h2, hm]
      · have g1 : N ≤ m := by omega
        have g2 : 2 * N ≤ m := by omega
        simp [h1, h2, g1, g2, e2 g2, d2 g2 hm, hm]

/-- The row of `N` cells whose cell `j` is bit `j` of `u`. -/
private def dec (N u : ℕ) : Fin N → ZMod 2 := fun j => tz (u.testBit j)

private theorem superConfiguration_dec (N a b c : ℕ) (ha : a < 2 ^ N) (hb : b < 2 ^ N)
    (hc : c < 2 ^ N) (m : ℕ) (hm : m < 3 * N) :
    superConfiguration N (dec N a) (dec N b) (dec N c) (m : ℤ) =
      tz ((a ||| (b <<< N) ||| (c <<< (2 * N))).testBit m) := by
  have fa : ∀ k, N ≤ k → a.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hk))
  have fb : ∀ k, N ≤ k → b.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hk))
  have fc : ∀ k, N ≤ k → c.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hk))
  unfold superConfiguration
  rw [dite_eq_left (by omega)]
  simp only [Int.toNat_natCast, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h1 : m < N
  · rw [dite_eq_left h1]
    have : ¬ (m ≥ N) := by omega
    have : ¬ (m ≥ 2 * N) := by omega
    simp [dec, *]
  · by_cases h2 : m < 2 * N
    · rw [dite_eq_right h1, dite_eq_left h2]
      have e1 : m ≥ N := by omega
      have : ¬ (m ≥ 2 * N) := by omega
      simp [dec, fa m e1, *]
    · rw [dite_eq_right h1, dite_eq_right h2]
      have e1 : m ≥ N := by omega
      have e2 : m ≥ 2 * N := by omega
      simp [dec, fa m e1, fb (m - N) (by omega), *]


/-- The final cell vectors of the triples with slot `s` replaced by `x`. -/
private def finalCells (n N s x : ℕ) : List ℕ :=
  cellsOf ((stepG n (2 ^ (3 * N)) (3 * N))^[N] (initY N s x)) (2 ^ (3 * N)) (3 * N)

private theorem run_sim (n N s x t j : ℕ) (hs : s < 3) (hx : x < 2 ^ N) (ht : t < 2 ^ (3 * N))
    (hj : j < N) :
    (wolframRule n).superRule N (dec N (slotRow N s x t 0)) (dec N (slotRow N s x t 1))
        (dec N (slotRow N s x t 2)) ⟨j, hj⟩ =
      tz (((finalCells n N s x).getD (N + j) 0).testBit t) := by
  unfold LocalRule.superRule finalCells
  rw [cellsOf_testBit _ _ _ _ _ (by omega) ht]
  have := iterate_cells n (3 * N) (2 ^ (3 * N)) (initY N s x)
    (fun t => superConfiguration N (dec N (slotRow N s x t 0)) (dec N (slotRow N s x t 1))
        (dec N (slotRow N s x t 2)))
    (fun t => tripleOf N s x t)
    (fun t ht m hm => initY_testBit N s x t m hs hx ht hm)
    (fun t ht m hm => superConfiguration_dec N _ _ _ (slotRow_lt N s x t 0 hx)
      (slotRow_lt N s x t 1 hx) (slotRow_lt N s x t 2 hx) m hm) N t ht (N + j) (by omega)
    (by omega)
  have e : ((N : ℤ) + j) = ((N + j : ℕ) : ℤ) := by push_cast; rfl
  simp only [e]
  exact this

private theorem tz_inj {a b : Bool} (h : tz a = tz b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

private theorem dec_injOn (N u v : ℕ) (hu : u < 2 ^ N) (hv : v < 2 ^ N) (h : dec N u = dec N v) :
    u = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < N
  · exact tz_inj (congrFun h ⟨i, hi⟩)
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private theorem dec_surj (N : ℕ) (x : Fin N → ZMod 2) : ∃ u, u < 2 ^ N ∧ dec N u = x := by
  let φ : Fin (2 ^ N) → (Fin N → ZMod 2) := fun u => dec N u
  have hinj : Function.Injective φ := fun u v h =>
    Fin.ext (dec_injOn N u v u.isLt v.isLt h)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, by simp⟩
  obtain ⟨u, hu⟩ := hbij.2 x
  exact ⟨u, u.isLt, hu⟩

private noncomputable def enc (N : ℕ) (x : Fin N → ZMod 2) : ℕ := Classical.choose (dec_surj N x)

private theorem enc_lt (N : ℕ) (x : Fin N → ZMod 2) : enc N x < 2 ^ N :=
  (Classical.choose_spec (dec_surj N x)).1

private theorem dec_enc (N : ℕ) (x : Fin N → ZMod 2) : dec N (enc N x) = x :=
  (Classical.choose_spec (dec_surj N x)).2

private theorem enc_dec (N u : ℕ) (hu : u < 2 ^ N) : enc N (dec N u) = u :=
  dec_injOn N _ _ (enc_lt N _) hu (dec_enc N _)

private def mtRec (M : ℕ) (Y : List ℕ) (N r : ℕ) : ℕ → ℕ
  | 0 => M
  | k + 1 => mtRec M Y N r k &&&
      (if r.testBit k then Y.getD (N + k) 0 else M ^^^ Y.getD (N + k) 0)

private theorem mtRec_testBit (T : ℕ) (Y : List ℕ) (N r t : ℕ) (ht : t < T) (k : ℕ) :
    (mtRec (2 ^ T - 1) Y N r k).testBit t = true ↔
      ∀ j, j < k → (Y.getD (N + j) 0).testBit t = r.testBit j := by
  have hM : (2 ^ T - 1).testBit t = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using ht
  induction k with
  | zero => simp [mtRec, hM]
  | succ k ih =>
    rw [mtRec, Nat.testBit_and, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih.1 h1 j hj
      · cases hr : r.testBit j
        · simp only [hr, Bool.false_eq_true, ite_false, Nat.testBit_xor, hM] at h2
          cases hy : (Y.getD (N + j) 0).testBit t <;> simp_all
        · simp only [hr, ite_true] at h2
          exact h2
    · intro h
      refine ⟨ih.2 fun j hj => h j (by omega), ?_⟩
      have := h k (by omega)
      cases hr : r.testBit k
      · rw [hr] at this
        simp only [Bool.false_eq_true, ite_false, Nat.testBit_xor, hM, this, Bool.xor_false]
      · rw [hr] at this
        simp only [ite_true, this]

private def clsRec (M : ℕ) (P Y : List ℕ) (N i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => clsRec M P Y N i k ||| (if (P.getD k 0).testBit i then mtRec M Y N k N else 0)

private theorem clsRec_testBit (T : ℕ) (P Y : List ℕ) (N i t : ℕ) (ht : t < T) (k : ℕ) :
    (clsRec (2 ^ T - 1) P Y N i k).testBit t = true ↔
      ∃ r, r < k ∧ (P.getD r 0).testBit i = true ∧
        ∀ j, j < N → (Y.getD (N + j) 0).testBit t = r.testBit j := by
  induction k with
  | zero => simp [clsRec]
  | succ k ih =>
    rw [clsRec, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨r, hr, h1, h2⟩ | h)
      · exact ⟨r, by omega, h1, h2⟩
      · by_cases hb : (P.getD k 0).testBit i = true
        · rw [ite_eq_left hb, mtRec_testBit T Y N k t ht N] at h
          exact ⟨k, by omega, hb, h⟩
        · rw [ite_eq_right hb] at h; simp at h
    · rintro ⟨r, hr, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
      · exact Or.inl ⟨r, hr, h1, h2⟩
      · refine Or.inr ?_
        rw [ite_eq_left h1, mtRec_testBit T Y N r t ht N]
        exact h2


private def rowAt (N : ℕ) (Y : List ℕ) (t : ℕ) : Fin N → ZMod 2 :=
  fun j => tz ((Y.getD (N + j) 0).testBit t)

private theorem cls_iff (T : ℕ) (P Y : List ℕ) (N i t : ℕ) (ht : t < T) :
    (clsRec (2 ^ T - 1) P Y N i (2 ^ N)).testBit t = true ↔
      (P.getD (enc N (rowAt N Y t)) 0).testBit i = true := by
  rw [clsRec_testBit T P Y N i t ht]
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    have : dec N r = rowAt N Y t := by
      funext j
      unfold dec rowAt
      rw [h2 j j.isLt]
    rw [← enc_dec N r hr, this] at h1
    exact h1
  · intro h
    refine ⟨enc N (rowAt N Y t), enc_lt N _, h, fun j hj => ?_⟩
    have := congrFun (dec_enc N (rowAt N Y t)) ⟨j, hj⟩
    unfold dec rowAt at this
    exact (tz_inj this).symm

private theorem class_eq (T : ℕ) (P YA YB : List ℕ) (N : ℕ) (hP : ∀ i, P.getD i 0 < 2 ^ N)
    (h : ∀ i, i < N → clsRec (2 ^ T - 1) P YA N i (2 ^ N) = clsRec (2 ^ T - 1) P YB N i (2 ^ N))
    (t : ℕ) (ht : t < T) :
    P.getD (enc N (rowAt N YA t)) 0 = P.getD (enc N (rowAt N YB t)) 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < N
  · have := cls_iff T P YA N i t ht
    have h2 := cls_iff T P YB N i t ht
    rw [h i hi] at this
    rw [Bool.eq_iff_iff, ← this, ← h2]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hP _) (Nat.pow_le_pow_right (by norm_num)
      (by omega))), Nat.testBit_lt_two_pow (lt_of_lt_of_le (hP _) (Nat.pow_le_pow_right
      (by norm_num) (by omega)))]

private def pairOK (n N : ℕ) (P : List ℕ) (s x y : ℕ) : Bool :=
  (List.range N).all fun i =>
    clsRec (2 ^ (2 ^ (3 * N)) - 1) P (finalCells n N s x) N i (2 ^ N) ==
      clsRec (2 ^ (2 ^ (3 * N)) - 1) P (finalCells n N s y) N i (2 ^ N)

private theorem pairOK_sound (n N : ℕ) (P : List ℕ) (s x y : ℕ) (hs : s < 3) (hx : x < 2 ^ N)
    (hy : y < 2 ^ N) (hP : ∀ i, P.getD i 0 < 2 ^ N) (h : pairOK n N P s x y = true) (t : ℕ)
    (ht : t < 2 ^ (3 * N)) :
    P.getD (enc N ((wolframRule n).superRule N (dec N (slotRow N s x t 0))
        (dec N (slotRow N s x t 1)) (dec N (slotRow N s x t 2))) ) 0 =
      P.getD (enc N ((wolframRule n).superRule N (dec N (slotRow N s y t 0))
        (dec N (slotRow N s y t 1)) (dec N (slotRow N s y t 2)))) 0 := by
  have e : ∀ z, z < 2 ^ N → (wolframRule n).superRule N (dec N (slotRow N s z t 0))
      (dec N (slotRow N s z t 1)) (dec N (slotRow N s z t 2)) =
      rowAt N (finalCells n N s z) t := by
    intro z hz
    funext j
    exact run_sim n N s z t j hs hz ht j.isLt
  rw [e x hx, e y hy]
  refine class_eq (2 ^ (3 * N)) P _ _ N hP ?_ t ht
  intro i hi
  unfold pairOK at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.2 hi)
  simpa using this


private theorem triple_extract (N a b c : ℕ) (ha : a < 2 ^ N) (hb : b < 2 ^ N) (hc : c < 2 ^ N) :
    (a ||| (b <<< N) ||| (c <<< (2 * N))) < 2 ^ (3 * N) ∧
    (((a ||| (b <<< N) ||| (c <<< (2 * N))) >>> (0 * N)) % 2 ^ N = a) ∧
    (((a ||| (b <<< N) ||| (c <<< (2 * N))) >>> (1 * N)) % 2 ^ N = b) ∧
    (((a ||| (b <<< N) ||| (c <<< (2 * N))) >>> (2 * N)) % 2 ^ N = c) := by
  have fa : ∀ k, N ≤ k → a.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hk))
  have fb : ∀ k, N ≤ k → b.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hk))
  have fc : ∀ k, N ≤ k → c.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hk))
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [row3_testBit N a b c i hb ha hc]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact fc _ (by omega)
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, row3_testBit N a b c _ hb ha hc]
    by_cases hi : i < N
    · simp [hi]
    · simp [hi, fa i (by omega)]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, row3_testBit N a b c _ hb ha hc]
    by_cases hi : i < N
    · have e : 1 * N + i - N = i := by omega
      rw [ite_eq_right (by omega), ite_eq_left (by omega), e]; simp [hi]
    · simp [hi, fb i (by omega)]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, row3_testBit N a b c _ hb ha hc]
    by_cases hi : i < N
    · have e : 2 * N + i - 2 * N = i := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), e]; simp [hi]
    · simp [hi, fc i (by omega)]

/-- The class of a row under the table `P`. -/
private noncomputable def Pf (N : ℕ) (P : List ℕ) (x : Fin N → ZMod 2) : ℕ := P.getD (enc N x) 0

private theorem slot_eq0 (n N : ℕ) (P : List ℕ) (x y : ℕ) (hx : x < 2 ^ N) (hy : y < 2 ^ N)
    (hP : ∀ i, P.getD i 0 < 2 ^ N) (h : pairOK n N P 0 x y = true) (b c : ℕ) (hb : b < 2 ^ N)
    (hc : c < 2 ^ N) :
    Pf N P ((wolframRule n).superRule N (dec N x) (dec N b) (dec N c)) =
      Pf N P ((wolframRule n).superRule N (dec N y) (dec N b) (dec N c)) := by
  obtain ⟨h0, e0, e1, e2⟩ := triple_extract N 0 b c (by positivity) hb hc
  have := pairOK_sound n N P 0 x y (by norm_num) hx hy hP h _ h0
  simp only [slotRow, e1, e2, ite_true, show (0 : ℕ) ≠ 1 by norm_num, show (0 : ℕ) ≠ 2 by norm_num,
    ite_false] at this
  exact this

private theorem slot_eq1 (n N : ℕ) (P : List ℕ) (x y : ℕ) (hx : x < 2 ^ N) (hy : y < 2 ^ N)
    (hP : ∀ i, P.getD i 0 < 2 ^ N) (h : pairOK n N P 1 x y = true) (a c : ℕ) (ha : a < 2 ^ N)
    (hc : c < 2 ^ N) :
    Pf N P ((wolframRule n).superRule N (dec N a) (dec N x) (dec N c)) =
      Pf N P ((wolframRule n).superRule N (dec N a) (dec N y) (dec N c)) := by
  obtain ⟨h0, e0, e1, e2⟩ := triple_extract N a 0 c ha (by positivity) hc
  have := pairOK_sound n N P 1 x y (by norm_num) hx hy hP h _ h0
  simp only [slotRow, e0, e2, ite_true, show (1 : ℕ) ≠ 0 by norm_num, show (1 : ℕ) ≠ 2 by norm_num,
    ite_false] at this
  exact this

private theorem slot_eq2 (n N : ℕ) (P : List ℕ) (x y : ℕ) (hx : x < 2 ^ N) (hy : y < 2 ^ N)
    (hP : ∀ i, P.getD i 0 < 2 ^ N) (h : pairOK n N P 2 x y = true) (a b : ℕ) (ha : a < 2 ^ N)
    (hb : b < 2 ^ N) :
    Pf N P ((wolframRule n).superRule N (dec N a) (dec N b) (dec N x)) =
      Pf N P ((wolframRule n).superRule N (dec N a) (dec N b) (dec N y)) := by
  obtain ⟨h0, e0, e1, e2⟩ := triple_extract N a b 0 ha hb (by positivity)
  have := pairOK_sound n N P 2 x y (by norm_num) hx hy hP h _ h0
  simp only [slotRow, e0, e1, ite_true, show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
    ite_false] at this
  exact this


/-- A certificate: the rule number, the number of cells, the class of each row, a row of each
class, and two rows of one class. -/
private structure Cert where
  n : ℕ
  N : ℕ
  P : List ℕ
  Rl : List ℕ
  u : ℕ
  v : ℕ

private def Cert.check (c : Cert) : Bool :=
  c.P.all (· < c.Rl.length) && decide (c.Rl.length ≤ 2 ^ c.N) && c.Rl.all (· < 2 ^ c.N) &&
  (List.range c.Rl.length).all (fun p => c.P.getD (c.Rl.getD p 0) 0 == p) &&
  decide (c.u < 2 ^ c.N) && decide (c.v < 2 ^ c.N) && (c.u != c.v) &&
  (c.P.getD c.u 0 == c.P.getD c.v 0) && decide (2 ≤ c.Rl.length) &&
  (List.range 3).all fun s => (List.range (2 ^ c.N)).all fun x =>
    (x == c.Rl.getD (c.P.getD x 0) 0) ||
      pairOK c.n c.N c.P s x (c.Rl.getD (c.P.getD x 0) 0)

private theorem Cert.sound (c : Cert) (h : c.check = true) :
    ∃ (k : ℕ) (Q : (Fin c.N → ZMod 2) → Fin k) (g : Fin k → Fin k → Fin k → Fin k),
      (∀ x₁ x₂ x₃, Q ((wolframRule c.n).superRule c.N x₁ x₂ x₃) = g (Q x₁) (Q x₂) (Q x₃)) ∧
      ¬ Function.Injective Q ∧ ∃ x y, Q x ≠ Q y := by
  obtain ⟨n, N, P, Rl, u, v⟩ := c
  unfold Cert.check at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne,
    ne_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hPk', hkle⟩, hRl'⟩, hRP⟩, hu⟩, hv⟩, huv⟩, hPuv⟩, hk2⟩, hslots⟩ := h
  have hk0 : 0 < Rl.length := by omega
  have hPk : ∀ i, P.getD i 0 < Rl.length := by
    intro i
    by_cases hi : i < P.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hPk' _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact hk0
  have hP2 : ∀ i, P.getD i 0 < 2 ^ N := fun i => lt_of_lt_of_le (hPk i) hkle
  have hRl : ∀ p, Rl.getD p 0 < 2 ^ N := by
    intro p
    by_cases hp : p < Rl.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
      exact hRl' _ (List.getElem_mem hp)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; positivity
  set rep : ℕ → ℕ := fun x => Rl.getD (P.getD x 0) 0 with hrep
  have hrep_lt : ∀ x, rep x < 2 ^ N := fun x => hRl _
  have S0 : ∀ x, x < 2 ^ N → ∀ b c, b < 2 ^ N → c < 2 ^ N →
      Pf N P ((wolframRule n).superRule N (dec N x) (dec N b) (dec N c)) =
        Pf N P ((wolframRule n).superRule N (dec N (rep x)) (dec N b) (dec N c)) := by
    intro x hx b c hb hc
    rcases hslots 0 (by norm_num) x hx with he | hp
    · rw [← congrArg (dec N) he]
    · exact slot_eq0 n N P x (rep x) hx (hrep_lt x) hP2 hp b c hb hc
  have S1 : ∀ x, x < 2 ^ N → ∀ a c, a < 2 ^ N → c < 2 ^ N →
      Pf N P ((wolframRule n).superRule N (dec N a) (dec N x) (dec N c)) =
        Pf N P ((wolframRule n).superRule N (dec N a) (dec N (rep x)) (dec N c)) := by
    intro x hx a c ha hc
    rcases hslots 1 (by norm_num) x hx with he | hp
    · rw [← congrArg (dec N) he]
    · exact slot_eq1 n N P x (rep x) hx (hrep_lt x) hP2 hp a c ha hc
  have S2 : ∀ x, x < 2 ^ N → ∀ a b, a < 2 ^ N → b < 2 ^ N →
      Pf N P ((wolframRule n).superRule N (dec N a) (dec N b) (dec N x)) =
        Pf N P ((wolframRule n).superRule N (dec N a) (dec N b) (dec N (rep x))) := by
    intro x hx a b ha hb
    rcases hslots 2 (by norm_num) x hx with he | hp
    · rw [← congrArg (dec N) he]
    · exact slot_eq2 n N P x (rep x) hx (hrep_lt x) hP2 hp a b ha hb
  have hPf : ∀ u, u < 2 ^ N → Pf N P (dec N u) = P.getD u 0 := by
    intro u hu; unfold Pf; rw [enc_dec N u hu]
  have key' : ∀ u₁ u₂ u₃, u₁ < 2 ^ N → u₂ < 2 ^ N → u₃ < 2 ^ N →
      Pf N P ((wolframRule n).superRule N (dec N u₁) (dec N u₂) (dec N u₃)) =
        Pf N P ((wolframRule n).superRule N (dec N (rep u₁)) (dec N (rep u₂))
          (dec N (rep u₃))) := by
    intro u₁ u₂ u₃ l1 l2 l3
    exact (S0 u₁ l1 u₂ u₃ l2 l3).trans
      ((S1 u₂ l2 (rep u₁) u₃ (hrep_lt u₁) l3).trans
        (S2 u₃ l3 (rep u₁) (rep u₂) (hrep_lt u₁) (hrep_lt u₂)))
  have key : ∀ x₁ x₂ x₃ : Fin N → ZMod 2,
      Pf N P ((wolframRule n).superRule N x₁ x₂ x₃) =
        Pf N P ((wolframRule n).superRule N (dec N (Rl.getD (Pf N P x₁) 0))
          (dec N (Rl.getD (Pf N P x₂) 0)) (dec N (Rl.getD (Pf N P x₃) 0))) := by
    intro x₁ x₂ x₃
    calc Pf N P ((wolframRule n).superRule N x₁ x₂ x₃)
        = Pf N P ((wolframRule n).superRule N (dec N (enc N x₁)) (dec N (enc N x₂))
            (dec N (enc N x₃))) := by rw [dec_enc, dec_enc, dec_enc]
      _ = _ := key' _ _ _ (enc_lt N x₁) (enc_lt N x₂) (enc_lt N x₃)
  have hbd : ∀ x, Pf N P x < Rl.length := fun x => hPk _
  refine ⟨Rl.length, fun x => ⟨Pf N P x, hbd x⟩,
    fun p q r => ⟨Pf N P ((wolframRule n).superRule N (dec N (Rl.getD p 0))
      (dec N (Rl.getD q 0)) (dec N (Rl.getD r 0))), hbd _⟩, ?_, ?_, ?_⟩
  · intro x₁ x₂ x₃
    exact Fin.ext (key x₁ x₂ x₃)
  · intro hinj
    have := hinj (a₁ := dec N u) (a₂ := dec N v) (Fin.ext (by
      change Pf N P (dec N u) = Pf N P (dec N v)
      rw [hPf u hu, hPf v hv, hPuv]))
    exact huv (dec_injOn N u v hu hv this)
  · refine ⟨dec N (Rl.getD 0 0), dec N (Rl.getD 1 0), ?_⟩
    intro hq
    have h0 := hRP 0 (by omega)
    have h1 := hRP 1 hk2
    have := congrArg Fin.val hq
    simp only [] at this
    rw [hPf _ (hRl 0), hPf _ (hRl 1), h0, h1] at this
    omega


private def rowCert0 : Cert :=
  ⟨0, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert1 : Cert :=
  ⟨1, 3,
  [0, 1, 2, 3, 4, 5, 6, 5],
  [0, 1, 2, 3, 4, 5, 6],
  5, 7⟩

private def rowCert2 : Cert :=
  ⟨2, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert3 : Cert :=
  ⟨3, 3,
  [0, 1, 2, 3, 4, 5, 6, 5],
  [0, 1, 2, 3, 4, 5, 6],
  5, 7⟩

private def rowCert4 : Cert :=
  ⟨4, 2,
  [0, 0, 0, 1],
  [0, 3],
  0, 1⟩

private def rowCert5 : Cert :=
  ⟨5, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert6 : Cert :=
  ⟨6, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert7 : Cert :=
  ⟨7, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 9],
  0, 1⟩

private def rowCert8 : Cert :=
  ⟨8, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert9 : Cert :=
  ⟨9, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 13],
  0, 1⟩

private def rowCert10 : Cert :=
  ⟨10, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert11 : Cert :=
  ⟨11, 3,
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 5],
  0, 1⟩

private def rowCert12 : Cert :=
  ⟨12, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert13 : Cert :=
  ⟨13, 4,
  [0, 1, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  1, 5⟩

private def rowCert14 : Cert :=
  ⟨14, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert15 : Cert :=
  ⟨15, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert16 : Cert :=
  ⟨16, 2,
  [0, 1, 0, 2],
  [0, 1, 3],
  0, 2⟩

private def rowCert17 : Cert :=
  ⟨17, 3,
  [0, 1, 2, 3, 4, 5, 6, 5],
  [0, 1, 2, 3, 4, 5, 6],
  5, 7⟩

private def rowCert18 : Cert :=
  ⟨18, 3,
  [0, 1, 2, 3, 4, 5, 6, 5],
  [0, 1, 2, 3, 4, 5, 6],
  5, 7⟩

private def rowCert19 : Cert :=
  ⟨19, 3,
  [0, 1, 2, 3, 4, 5, 6, 5],
  [0, 1, 2, 3, 4, 5, 6],
  5, 7⟩

private def rowCert20 : Cert :=
  ⟨20, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert21 : Cert :=
  ⟨21, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 9],
  0, 1⟩

private def rowCert22 : Cert :=
  ⟨22, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 27],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30],
  27, 31⟩

private def rowCert23 : Cert :=
  ⟨23, 3,
  [0, 0, 1, 0, 0, 2, 0, 0],
  [0, 2, 5],
  0, 1⟩

private def rowCert24 : Cert :=
  ⟨24, 2,
  [0, 0, 0, 1],
  [0, 3],
  0, 1⟩

private def rowCert25 : Cert :=
  ⟨25, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  11, 15⟩

private def rowCert26 : Cert :=
  ⟨26, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 15],
  0, 1⟩

private def rowCert27 : Cert :=
  ⟨27, 4,
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  4, 6⟩

private def rowCert28 : Cert :=
  ⟨28, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert29 : Cert :=
  ⟨29, 2,
  [0, 1, 1, 2],
  [0, 1, 3],
  1, 2⟩

private def rowCert31 : Cert :=
  ⟨31, 4,
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 6],
  0, 1⟩

private def rowCert32 : Cert :=
  ⟨32, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert33 : Cert :=
  ⟨33, 4,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  9, 15⟩

private def rowCert34 : Cert :=
  ⟨34, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert35 : Cert :=
  ⟨35, 4,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15],
  9, 11⟩

private def rowCert36 : Cert :=
  ⟨36, 2,
  [0, 0, 0, 1],
  [0, 3],
  0, 1⟩

private def rowCert37 : Cert :=
  ⟨37, 6,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 51],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62],
  51, 63⟩

private def rowCert38 : Cert :=
  ⟨38, 2,
  [0, 0, 1, 0],
  [0, 2],
  0, 1⟩

private def rowCert39 : Cert :=
  ⟨39, 4,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15],
  9, 11⟩

private def rowCert40 : Cert :=
  ⟨40, 3,
  [0, 0, 1, 2, 3, 4, 5, 6],
  [0, 2, 3, 4, 5, 6, 7],
  0, 1⟩

private def rowCert41 : Cert :=
  ⟨41, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
   0],
  [0, 29],
  0, 1⟩

private def rowCert42 : Cert :=
  ⟨42, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert43 : Cert :=
  ⟨43, 4,
  [0, 1, 2, 3, 4, 5, 6, 3, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15],
  3, 7⟩

private def rowCert44 : Cert :=
  ⟨44, 3,
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 5],
  0, 1⟩

private def rowCert46 : Cert :=
  ⟨46, 2,
  [0, 1, 2, 0],
  [0, 1, 2],
  0, 3⟩

private def rowCert47 : Cert :=
  ⟨47, 3,
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 2],
  0, 1⟩

private def rowCert48 : Cert :=
  ⟨48, 2,
  [0, 1, 0, 2],
  [0, 1, 3],
  0, 2⟩

private def rowCert49 : Cert :=
  ⟨49, 4,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 9, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15],
  9, 13⟩

private def rowCert50 : Cert :=
  ⟨50, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert51 : Cert :=
  ⟨51, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert52 : Cert :=
  ⟨52, 2,
  [0, 1, 0, 0],
  [0, 1],
  0, 2⟩

private def rowCert53 : Cert :=
  ⟨53, 4,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 9, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15],
  9, 13⟩

private def rowCert54 : Cert :=
  ⟨54, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 13, 21, 22],
  0, 1⟩

private def rowCert55 : Cert :=
  ⟨55, 3,
  [0, 1, 0, 2, 3, 4, 5, 6],
  [0, 1, 3, 4, 5, 6, 7],
  0, 2⟩

private def rowCert56 : Cert :=
  ⟨56, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert57 : Cert :=
  ⟨57, 5,
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 4, 0, 0,
   0],
  [0, 2, 23, 24, 28],
  0, 1⟩

private def rowCert58 : Cert :=
  ⟨58, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 15],
  0, 1⟩

private def rowCert59 : Cert :=
  ⟨59, 4,
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  4, 6⟩

private def rowCert60 : Cert :=
  ⟨60, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert61 : Cert :=
  ⟨61, 5,
  [0, 1, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  1, 5⟩

private def rowCert62 : Cert :=
  ⟨62, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 10],
  0, 1⟩

private def rowCert63 : Cert :=
  ⟨63, 3,
  [0, 1, 0, 2, 3, 4, 5, 6],
  [0, 1, 3, 4, 5, 6, 7],
  0, 2⟩

private def rowCert64 : Cert :=
  ⟨64, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert65 : Cert :=
  ⟨65, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 11],
  0, 1⟩

private def rowCert66 : Cert :=
  ⟨66, 2,
  [0, 0, 0, 1],
  [0, 3],
  0, 1⟩

private def rowCert67 : Cert :=
  ⟨67, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 26, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 31],
  26, 30⟩

private def rowCert68 : Cert :=
  ⟨68, 2,
  [0, 1, 0, 2],
  [0, 1, 3],
  0, 2⟩

private def rowCert69 : Cert :=
  ⟨69, 4,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15],
  8, 10⟩

private def rowCert70 : Cert :=
  ⟨70, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert71 : Cert :=
  ⟨71, 2,
  [0, 1, 1, 2],
  [0, 1, 3],
  1, 2⟩

private def rowCert72 : Cert :=
  ⟨72, 2,
  [0, 1, 2, 0],
  [0, 1, 2],
  0, 3⟩

private def rowCert73 : Cert :=
  ⟨73, 6,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 33, 45, 46,
   47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48,
   49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
  33, 45⟩

private def rowCert74 : Cert :=
  ⟨74, 4,
  [0, 1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  0, 2⟩

private def rowCert76 : Cert :=
  ⟨76, 3,
  [0, 1, 0, 2, 3, 4, 5, 6],
  [0, 1, 3, 4, 5, 6, 7],
  0, 2⟩

private def rowCert77 : Cert :=
  ⟨77, 3,
  [0, 1, 1, 1, 1, 1, 1, 2],
  [0, 1, 7],
  1, 2⟩

private def rowCert78 : Cert :=
  ⟨78, 4,
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  [0, 4, 15],
  0, 1⟩

private def rowCert79 : Cert :=
  ⟨79, 4,
  [0, 1, 2, 3, 4, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  4, 6⟩

private def rowCert80 : Cert :=
  ⟨80, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert81 : Cert :=
  ⟨81, 3,
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 5],
  0, 1⟩

private def rowCert82 : Cert :=
  ⟨82, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 15],
  0, 1⟩

private def rowCert83 : Cert :=
  ⟨83, 4,
  [0, 1, 2, 3, 4, 5, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  2, 6⟩

private def rowCert84 : Cert :=
  ⟨84, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert85 : Cert :=
  ⟨85, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert87 : Cert :=
  ⟨87, 4,
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 6],
  0, 1⟩

private def rowCert88 : Cert :=
  ⟨88, 4,
  [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  0, 4⟩

private def rowCert90 : Cert :=
  ⟨90, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert91 : Cert :=
  ⟨91, 6,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
  0, 12⟩

private def rowCert92 : Cert :=
  ⟨92, 4,
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  [0, 2, 15],
  0, 1⟩

private def rowCert93 : Cert :=
  ⟨93, 4,
  [0, 1, 2, 3, 4, 5, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  2, 6⟩

private def rowCert94 : Cert :=
  ⟨94, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  10, 14⟩

private def rowCert95 : Cert :=
  ⟨95, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert96 : Cert :=
  ⟨96, 3,
  [0, 1, 2, 3, 0, 4, 5, 6],
  [0, 1, 2, 3, 5, 6, 7],
  0, 4⟩

private def rowCert97 : Cert :=
  ⟨97, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 23],
  0, 1⟩

private def rowCert98 : Cert :=
  ⟨98, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert99 : Cert :=
  ⟨99, 5,
  [0, 0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0,
   0],
  [0, 3, 7, 8, 29],
  0, 1⟩

private def rowCert100 : Cert :=
  ⟨100, 3,
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 5],
  0, 1⟩

private def rowCert102 : Cert :=
  ⟨102, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert103 : Cert :=
  ⟨103, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 16, 20, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  16, 20⟩

private def rowCert104 : Cert :=
  ⟨104, 5,
  [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  0, 4⟩

private def rowCert105 : Cert :=
  ⟨105, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert107 : Cert :=
  ⟨107, 5,
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 2],
  0, 1⟩

private def rowCert108 : Cert :=
  ⟨108, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 15],
  0, 1⟩

private def rowCert109 : Cert :=
  ⟨109, 6,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 18, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
   47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63],
  18, 30⟩

private def rowCert110 : Cert :=
  ⟨110, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 10],
  0, 1⟩

private def rowCert111 : Cert :=
  ⟨111, 4,
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 2],
  0, 1⟩

private def rowCert112 : Cert :=
  ⟨112, 2,
  [0, 1, 0, 2],
  [0, 1, 3],
  0, 2⟩

private def rowCert113 : Cert :=
  ⟨113, 4,
  [0, 1, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  1, 3⟩

private def rowCert114 : Cert :=
  ⟨114, 4,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 15],
  0, 1⟩

private def rowCert115 : Cert :=
  ⟨115, 4,
  [0, 1, 2, 3, 4, 5, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  2, 6⟩

private def rowCert116 : Cert :=
  ⟨116, 2,
  [0, 1, 2, 0],
  [0, 1, 2],
  0, 3⟩

private def rowCert117 : Cert :=
  ⟨117, 3,
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 2],
  0, 1⟩

private def rowCert118 : Cert :=
  ⟨118, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 10],
  0, 1⟩

private def rowCert119 : Cert :=
  ⟨119, 3,
  [0, 1, 0, 2, 3, 4, 5, 6],
  [0, 1, 3, 4, 5, 6, 7],
  0, 2⟩

private def rowCert121 : Cert :=
  ⟨121, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 8],
  0, 1⟩

private def rowCert122 : Cert :=
  ⟨122, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 17, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  17, 21⟩

private def rowCert123 : Cert :=
  ⟨123, 4,
  [0, 1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  0, 6⟩

private def rowCert124 : Cert :=
  ⟨124, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 10],
  0, 1⟩

private def rowCert125 : Cert :=
  ⟨125, 4,
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 4],
  0, 1⟩

private def rowCert126 : Cert :=
  ⟨126, 3,
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 2],
  0, 1⟩

private def rowCert127 : Cert :=
  ⟨127, 3,
  [0, 1, 0, 2, 3, 4, 5, 6],
  [0, 1, 3, 4, 5, 6, 7],
  0, 2⟩

private def rowCert128 : Cert :=
  ⟨128, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert129 : Cert :=
  ⟨129, 3,
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 5],
  0, 1⟩

private def rowCert130 : Cert :=
  ⟨130, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert131 : Cert :=
  ⟨131, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 21],
  0, 1⟩

private def rowCert132 : Cert :=
  ⟨132, 2,
  [0, 0, 0, 1],
  [0, 3],
  0, 1⟩

private def rowCert133 : Cert :=
  ⟨133, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 17, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  17, 21⟩

private def rowCert134 : Cert :=
  ⟨134, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert136 : Cert :=
  ⟨136, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert137 : Cert :=
  ⟨137, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 21],
  0, 1⟩

private def rowCert138 : Cert :=
  ⟨138, 2,
  [0, 1, 0, 2],
  [0, 1, 3],
  0, 2⟩

private def rowCert139 : Cert :=
  ⟨139, 2,
  [0, 1, 2, 0],
  [0, 1, 2],
  0, 3⟩

private def rowCert140 : Cert :=
  ⟨140, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert141 : Cert :=
  ⟨141, 4,
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1],
  [0, 1, 11],
  1, 2⟩

private def rowCert142 : Cert :=
  ⟨142, 4,
  [0, 1, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  1, 3⟩

private def rowCert143 : Cert :=
  ⟨143, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert144 : Cert :=
  ⟨144, 2,
  [0, 1, 0, 2],
  [0, 1, 3],
  0, 2⟩

private def rowCert145 : Cert :=
  ⟨145, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 21],
  0, 1⟩

private def rowCert146 : Cert :=
  ⟨146, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert147 : Cert :=
  ⟨147, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 9, 10, 18],
  0, 1⟩

private def rowCert148 : Cert :=
  ⟨148, 3,
  [0, 0, 0, 0, 0, 0, 0, 1],
  [0, 7],
  0, 1⟩

private def rowCert150 : Cert :=
  ⟨150, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert151 : Cert :=
  ⟨151, 5,
  [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  0, 4⟩

private def rowCert152 : Cert :=
  ⟨152, 2,
  [0, 0, 0, 1],
  [0, 3],
  0, 1⟩

private def rowCert153 : Cert :=
  ⟨153, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert155 : Cert :=
  ⟨155, 2,
  [0, 1, 0, 0],
  [0, 1],
  0, 2⟩

private def rowCert156 : Cert :=
  ⟨156, 3,
  [0, 1, 1, 1, 1, 1, 1, 2],
  [0, 1, 7],
  1, 2⟩

private def rowCert157 : Cert :=
  ⟨157, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert158 : Cert :=
  ⟨158, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert159 : Cert :=
  ⟨159, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert160 : Cert :=
  ⟨160, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert161 : Cert :=
  ⟨161, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  10, 14⟩

private def rowCert162 : Cert :=
  ⟨162, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert163 : Cert :=
  ⟨163, 4,
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert164 : Cert :=
  ⟨164, 5,
  [0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30],
  [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
   26, 27, 28, 29, 30, 31],
  0, 4⟩

private def rowCert165 : Cert :=
  ⟨165, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert167 : Cert :=
  ⟨167, 4,
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert168 : Cert :=
  ⟨168, 3,
  [0, 0, 1, 2, 3, 4, 5, 6],
  [0, 2, 3, 4, 5, 6, 7],
  0, 1⟩

private def rowCert170 : Cert :=
  ⟨170, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert171 : Cert :=
  ⟨171, 2,
  [0, 1, 2, 2],
  [0, 1, 2],
  2, 3⟩

private def rowCert172 : Cert :=
  ⟨172, 3,
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 4],
  0, 1⟩

private def rowCert173 : Cert :=
  ⟨173, 4,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  13, 15⟩

private def rowCert174 : Cert :=
  ⟨174, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert175 : Cert :=
  ⟨175, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert176 : Cert :=
  ⟨176, 2,
  [0, 1, 0, 2],
  [0, 1, 3],
  0, 2⟩

private def rowCert177 : Cert :=
  ⟨177, 4,
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert178 : Cert :=
  ⟨178, 3,
  [0, 1, 1, 1, 1, 1, 1, 2],
  [0, 1, 7],
  1, 2⟩

private def rowCert179 : Cert :=
  ⟨179, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert181 : Cert :=
  ⟨181, 4,
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert182 : Cert :=
  ⟨182, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert183 : Cert :=
  ⟨183, 3,
  [0, 1, 0, 2, 3, 4, 5, 6],
  [0, 1, 3, 4, 5, 6, 7],
  0, 2⟩

private def rowCert184 : Cert :=
  ⟨184, 2,
  [0, 1, 1, 2],
  [0, 1, 3],
  1, 2⟩

private def rowCert185 : Cert :=
  ⟨185, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert186 : Cert :=
  ⟨186, 2,
  [0, 1, 2, 2],
  [0, 1, 2],
  2, 3⟩

private def rowCert187 : Cert :=
  ⟨187, 2,
  [0, 1, 2, 2],
  [0, 1, 2],
  2, 3⟩

private def rowCert188 : Cert :=
  ⟨188, 2,
  [0, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert189 : Cert :=
  ⟨189, 2,
  [0, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert190 : Cert :=
  ⟨190, 2,
  [0, 1, 2, 2],
  [0, 1, 2],
  2, 3⟩

private def rowCert191 : Cert :=
  ⟨191, 2,
  [0, 1, 2, 2],
  [0, 1, 2],
  2, 3⟩

private def rowCert192 : Cert :=
  ⟨192, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert193 : Cert :=
  ⟨193, 5,
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0],
  [0, 21],
  0, 1⟩

private def rowCert194 : Cert :=
  ⟨194, 2,
  [0, 0, 0, 1],
  [0, 3],
  0, 1⟩

private def rowCert195 : Cert :=
  ⟨195, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert196 : Cert :=
  ⟨196, 2,
  [0, 1, 0, 2],
  [0, 1, 3],
  0, 2⟩

private def rowCert197 : Cert :=
  ⟨197, 4,
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1],
  [0, 1, 13],
  1, 2⟩

private def rowCert198 : Cert :=
  ⟨198, 3,
  [0, 1, 1, 1, 1, 1, 1, 2],
  [0, 1, 7],
  1, 2⟩

private def rowCert199 : Cert :=
  ⟨199, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert200 : Cert :=
  ⟨200, 2,
  [0, 0, 0, 1],
  [0, 3],
  0, 1⟩

private def rowCert201 : Cert :=
  ⟨201, 4,
  [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert202 : Cert :=
  ⟨202, 3,
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 3],
  0, 1⟩

private def rowCert203 : Cert :=
  ⟨203, 3,
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 2],
  0, 1⟩

private def rowCert204 : Cert :=
  ⟨204, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert205 : Cert :=
  ⟨205, 3,
  [0, 1, 2, 3, 4, 5, 6, 5],
  [0, 1, 2, 3, 4, 5, 6],
  5, 7⟩

private def rowCert206 : Cert :=
  ⟨206, 2,
  [0, 1, 2, 2],
  [0, 1, 2],
  2, 3⟩

private def rowCert207 : Cert :=
  ⟨207, 2,
  [0, 1, 2, 2],
  [0, 1, 2],
  2, 3⟩

private def rowCert208 : Cert :=
  ⟨208, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert209 : Cert :=
  ⟨209, 2,
  [0, 1, 2, 0],
  [0, 1, 2],
  0, 3⟩

private def rowCert211 : Cert :=
  ⟨211, 2,
  [0, 0, 1, 0],
  [0, 2],
  0, 1⟩

private def rowCert212 : Cert :=
  ⟨212, 4,
  [0, 1, 2, 3, 4, 5, 6, 3, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15],
  3, 7⟩

private def rowCert213 : Cert :=
  ⟨213, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert214 : Cert :=
  ⟨214, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert215 : Cert :=
  ⟨215, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert216 : Cert :=
  ⟨216, 3,
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 6],
  0, 1⟩

private def rowCert217 : Cert :=
  ⟨217, 3,
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 2],
  0, 1⟩

private def rowCert218 : Cert :=
  ⟨218, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 27],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30],
  27, 31⟩

private def rowCert219 : Cert :=
  ⟨219, 2,
  [0, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert220 : Cert :=
  ⟨220, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert221 : Cert :=
  ⟨221, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert222 : Cert :=
  ⟨222, 2,
  [0, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert223 : Cert :=
  ⟨223, 2,
  [0, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert224 : Cert :=
  ⟨224, 3,
  [0, 1, 2, 3, 0, 4, 5, 6],
  [0, 1, 2, 3, 5, 6, 7],
  0, 4⟩

private def rowCert226 : Cert :=
  ⟨226, 2,
  [0, 1, 1, 2],
  [0, 1, 3],
  1, 2⟩

private def rowCert227 : Cert :=
  ⟨227, 3,
  [0, 1, 1, 1, 1, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert228 : Cert :=
  ⟨228, 3,
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 1],
  0, 2⟩

private def rowCert229 : Cert :=
  ⟨229, 4,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  11, 15⟩

private def rowCert230 : Cert :=
  ⟨230, 2,
  [0, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert231 : Cert :=
  ⟨231, 2,
  [0, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert232 : Cert :=
  ⟨232, 3,
  [0, 0, 1, 0, 0, 2, 0, 0],
  [0, 2, 5],
  0, 1⟩

private def rowCert233 : Cert :=
  ⟨233, 5,
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 27],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30],
  27, 31⟩

private def rowCert234 : Cert :=
  ⟨234, 3,
  [0, 1, 2, 3, 4, 5, 6, 6],
  [0, 1, 2, 3, 4, 5, 6],
  6, 7⟩

private def rowCert235 : Cert :=
  ⟨235, 3,
  [0, 1, 2, 3, 4, 5, 6, 6],
  [0, 1, 2, 3, 4, 5, 6],
  6, 7⟩

private def rowCert236 : Cert :=
  ⟨236, 2,
  [0, 1, 1, 1],
  [0, 1],
  1, 2⟩

private def rowCert237 : Cert :=
  ⟨237, 2,
  [0, 1, 2, 0],
  [0, 1, 2],
  0, 3⟩

private def rowCert238 : Cert :=
  ⟨238, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert239 : Cert :=
  ⟨239, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert240 : Cert :=
  ⟨240, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert241 : Cert :=
  ⟨241, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert242 : Cert :=
  ⟨242, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert243 : Cert :=
  ⟨243, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert244 : Cert :=
  ⟨244, 2,
  [0, 1, 2, 2],
  [0, 1, 2],
  2, 3⟩

private def rowCert245 : Cert :=
  ⟨245, 2,
  [0, 0, 1, 1],
  [0, 2],
  0, 1⟩

private def rowCert246 : Cert :=
  ⟨246, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert247 : Cert :=
  ⟨247, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert248 : Cert :=
  ⟨248, 3,
  [0, 1, 2, 3, 4, 5, 6, 3],
  [0, 1, 2, 3, 4, 5, 6],
  3, 7⟩

private def rowCert249 : Cert :=
  ⟨249, 3,
  [0, 1, 2, 3, 4, 5, 6, 3],
  [0, 1, 2, 3, 4, 5, 6],
  3, 7⟩

private def rowCert250 : Cert :=
  ⟨250, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert251 : Cert :=
  ⟨251, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert252 : Cert :=
  ⟨252, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert253 : Cert :=
  ⟨253, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCert254 : Cert :=
  ⟨254, 2,
  [0, 1, 2, 1],
  [0, 1, 2],
  1, 3⟩

private def rowCert255 : Cert :=
  ⟨255, 2,
  [0, 0, 1, 2],
  [0, 2, 3],
  0, 1⟩

private def rowCerts0 : List Cert :=
  [rowCert0, rowCert2, rowCert4, rowCert5, rowCert8, rowCert10, rowCert12, rowCert15,
   rowCert16, rowCert24, rowCert29, rowCert32, rowCert34, rowCert36, rowCert38, rowCert42,
   rowCert46, rowCert48, rowCert51, rowCert52, rowCert60, rowCert64, rowCert66, rowCert68,
   rowCert71, rowCert72, rowCert80, rowCert85, rowCert90, rowCert95, rowCert102, rowCert105,
   rowCert112, rowCert116, rowCert128, rowCert130, rowCert132, rowCert136, rowCert138,
   rowCert139, rowCert140, rowCert144, rowCert150, rowCert152, rowCert153, rowCert155,
   rowCert160, rowCert162, rowCert165, rowCert170, rowCert171, rowCert174, rowCert175,
   rowCert176, rowCert184, rowCert186, rowCert187, rowCert188, rowCert189, rowCert190,
   rowCert191, rowCert192, rowCert194, rowCert195, rowCert196, rowCert200, rowCert204,
   rowCert206, rowCert207, rowCert208, rowCert209, rowCert211, rowCert219, rowCert220,
   rowCert221, rowCert222, rowCert223, rowCert226, rowCert230, rowCert231, rowCert236,
   rowCert237, rowCert238, rowCert239, rowCert240, rowCert241, rowCert242, rowCert243,
   rowCert244, rowCert245, rowCert246, rowCert247, rowCert250, rowCert251, rowCert252,
   rowCert253, rowCert254, rowCert255]

private def rowCerts1 : List Cert :=
  [rowCert1, rowCert3, rowCert6, rowCert11, rowCert14, rowCert17, rowCert18, rowCert19,
   rowCert20, rowCert23, rowCert28, rowCert40, rowCert44]

private def rowCerts2 : List Cert :=
  [rowCert47, rowCert50, rowCert55, rowCert56, rowCert63, rowCert70, rowCert76, rowCert77,
   rowCert81, rowCert84, rowCert96]

private def rowCerts3 : List Cert :=
  [rowCert98, rowCert100, rowCert117, rowCert119, rowCert126, rowCert127, rowCert129,
   rowCert134, rowCert143, rowCert146]

private def rowCerts4 : List Cert :=
  [rowCert148, rowCert156, rowCert157, rowCert158, rowCert159, rowCert168, rowCert172,
   rowCert178, rowCert179]

private def rowCerts5 : List Cert :=
  [rowCert182, rowCert183, rowCert185, rowCert198, rowCert199, rowCert202, rowCert203,
   rowCert205, rowCert213, rowCert214]

private def rowCerts6 : List Cert :=
  [rowCert215, rowCert216, rowCert217, rowCert224, rowCert227, rowCert228, rowCert232,
   rowCert234, rowCert235, rowCert248, rowCert249]

private def rowCerts7 : List Cert :=
  [rowCert7]

private def rowCerts8 : List Cert :=
  [rowCert9]

private def rowCerts9 : List Cert :=
  [rowCert13]

private def rowCerts10 : List Cert :=
  [rowCert21]

private def rowCerts11 : List Cert :=
  [rowCert26]

private def rowCerts12 : List Cert :=
  [rowCert27]

private def rowCerts13 : List Cert :=
  [rowCert31]

private def rowCerts14 : List Cert :=
  [rowCert33, rowCert35, rowCert39, rowCert43, rowCert49, rowCert53]

private def rowCerts15 : List Cert :=
  [rowCert58]

private def rowCerts16 : List Cert :=
  [rowCert59]

private def rowCerts17 : List Cert :=
  [rowCert65]

private def rowCerts18 : List Cert :=
  [rowCert69, rowCert74]

private def rowCerts19 : List Cert :=
  [rowCert78]

private def rowCerts20 : List Cert :=
  [rowCert79]

private def rowCerts21 : List Cert :=
  [rowCert82]

private def rowCerts22 : List Cert :=
  [rowCert83]

private def rowCerts23 : List Cert :=
  [rowCert87]

private def rowCerts24 : List Cert :=
  [rowCert88]

private def rowCerts25 : List Cert :=
  [rowCert92]

private def rowCerts26 : List Cert :=
  [rowCert93]

private def rowCerts27 : List Cert :=
  [rowCert108]

private def rowCerts28 : List Cert :=
  [rowCert111]

private def rowCerts29 : List Cert :=
  [rowCert113]

private def rowCerts30 : List Cert :=
  [rowCert114]

private def rowCerts31 : List Cert :=
  [rowCert115, rowCert123]

private def rowCerts32 : List Cert :=
  [rowCert125]

private def rowCerts33 : List Cert :=
  [rowCert141]

private def rowCerts34 : List Cert :=
  [rowCert142]

private def rowCerts35 : List Cert :=
  [rowCert163]

private def rowCerts36 : List Cert :=
  [rowCert167]

private def rowCerts37 : List Cert :=
  [rowCert173]

private def rowCerts38 : List Cert :=
  [rowCert177]

private def rowCerts39 : List Cert :=
  [rowCert181]

private def rowCerts40 : List Cert :=
  [rowCert197]

private def rowCerts41 : List Cert :=
  [rowCert201]

private def rowCerts42 : List Cert :=
  [rowCert212, rowCert229]

private def rowCerts43 : List Cert :=
  [rowCert22, rowCert25]

private def rowCerts44 : List Cert :=
  [rowCert41]

private def rowCerts45 : List Cert :=
  [rowCert54]

private def rowCerts46 : List Cert :=
  [rowCert57]

private def rowCerts47 : List Cert :=
  [rowCert61]

private def rowCerts48 : List Cert :=
  [rowCert62]

private def rowCerts49 : List Cert :=
  [rowCert67, rowCert94]

private def rowCerts50 : List Cert :=
  [rowCert97]

private def rowCerts51 : List Cert :=
  [rowCert99]

private def rowCerts52 : List Cert :=
  [rowCert103, rowCert104]

private def rowCerts53 : List Cert :=
  [rowCert107]

private def rowCerts54 : List Cert :=
  [rowCert110]

private def rowCerts55 : List Cert :=
  [rowCert118]

private def rowCerts56 : List Cert :=
  [rowCert121]

private def rowCerts57 : List Cert :=
  [rowCert122]

private def rowCerts58 : List Cert :=
  [rowCert124]

private def rowCerts59 : List Cert :=
  [rowCert131]

private def rowCerts60 : List Cert :=
  [rowCert133]

private def rowCerts61 : List Cert :=
  [rowCert137]

private def rowCerts62 : List Cert :=
  [rowCert145]

private def rowCerts63 : List Cert :=
  [rowCert147]

private def rowCerts64 : List Cert :=
  [rowCert151, rowCert161, rowCert164]

private def rowCerts65 : List Cert :=
  [rowCert193]

private def rowCerts66 : List Cert :=
  [rowCert218, rowCert233]

private def rowCerts67 : List Cert :=
  [rowCert37]

private def rowCerts68 : List Cert :=
  [rowCert73]

private def rowCerts69 : List Cert :=
  [rowCert91]

private def rowCerts70 : List Cert :=
  [rowCert109]

private def allCerts : List Cert :=
  rowCerts0 ++ rowCerts1 ++ rowCerts2 ++ rowCerts3 ++ rowCerts4 ++ rowCerts5 ++ rowCerts6 ++
    rowCerts7 ++ rowCerts8 ++ rowCerts9 ++ rowCerts10 ++ rowCerts11 ++ rowCerts12 ++
    rowCerts13 ++ rowCerts14 ++ rowCerts15 ++ rowCerts16 ++ rowCerts17 ++ rowCerts18 ++
    rowCerts19 ++ rowCerts20 ++ rowCerts21 ++ rowCerts22 ++ rowCerts23 ++ rowCerts24 ++
    rowCerts25 ++ rowCerts26 ++ rowCerts27 ++ rowCerts28 ++ rowCerts29 ++ rowCerts30 ++
    rowCerts31 ++ rowCerts32 ++ rowCerts33 ++ rowCerts34 ++ rowCerts35 ++ rowCerts36 ++
    rowCerts37 ++ rowCerts38 ++ rowCerts39 ++ rowCerts40 ++ rowCerts41 ++ rowCerts42 ++
    rowCerts43 ++ rowCerts44 ++ rowCerts45 ++ rowCerts46 ++ rowCerts47 ++ rowCerts48 ++
    rowCerts49 ++ rowCerts50 ++ rowCerts51 ++ rowCerts52 ++ rowCerts53 ++ rowCerts54 ++
    rowCerts55 ++ rowCerts56 ++ rowCerts57 ++ rowCerts58 ++ rowCerts59 ++ rowCerts60 ++
    rowCerts61 ++ rowCerts62 ++ rowCerts63 ++ rowCerts64 ++ rowCerts65 ++ rowCerts66 ++
    rowCerts67 ++ rowCerts68 ++ rowCerts69 ++ rowCerts70

private theorem rowCerts0_check : rowCerts0.all Cert.check = true := by decide +kernel

private theorem rowCerts1_check : rowCerts1.all Cert.check = true := by decide +kernel

private theorem rowCerts2_check : rowCerts2.all Cert.check = true := by decide +kernel

private theorem rowCerts3_check : rowCerts3.all Cert.check = true := by decide +kernel

private theorem rowCerts4_check : rowCerts4.all Cert.check = true := by decide +kernel

private theorem rowCerts5_check : rowCerts5.all Cert.check = true := by decide +kernel

private theorem rowCerts6_check : rowCerts6.all Cert.check = true := by decide +kernel

private theorem rowCerts7_check : rowCerts7.all Cert.check = true := by decide +kernel

private theorem rowCerts8_check : rowCerts8.all Cert.check = true := by decide +kernel

private theorem rowCerts9_check : rowCerts9.all Cert.check = true := by decide +kernel

private theorem rowCerts10_check : rowCerts10.all Cert.check = true := by decide +kernel

private theorem rowCerts11_check : rowCerts11.all Cert.check = true := by decide +kernel

private theorem rowCerts12_check : rowCerts12.all Cert.check = true := by decide +kernel

private theorem rowCerts13_check : rowCerts13.all Cert.check = true := by decide +kernel

private theorem rowCerts14_check : rowCerts14.all Cert.check = true := by decide +kernel

private theorem rowCerts15_check : rowCerts15.all Cert.check = true := by decide +kernel

private theorem rowCerts16_check : rowCerts16.all Cert.check = true := by decide +kernel

private theorem rowCerts17_check : rowCerts17.all Cert.check = true := by decide +kernel

private theorem rowCerts18_check : rowCerts18.all Cert.check = true := by decide +kernel

private theorem rowCerts19_check : rowCerts19.all Cert.check = true := by decide +kernel

private theorem rowCerts20_check : rowCerts20.all Cert.check = true := by decide +kernel

private theorem rowCerts21_check : rowCerts21.all Cert.check = true := by decide +kernel

private theorem rowCerts22_check : rowCerts22.all Cert.check = true := by decide +kernel

private theorem rowCerts23_check : rowCerts23.all Cert.check = true := by decide +kernel

private theorem rowCerts24_check : rowCerts24.all Cert.check = true := by decide +kernel

private theorem rowCerts25_check : rowCerts25.all Cert.check = true := by decide +kernel

private theorem rowCerts26_check : rowCerts26.all Cert.check = true := by decide +kernel

private theorem rowCerts27_check : rowCerts27.all Cert.check = true := by decide +kernel

private theorem rowCerts28_check : rowCerts28.all Cert.check = true := by decide +kernel

private theorem rowCerts29_check : rowCerts29.all Cert.check = true := by decide +kernel

private theorem rowCerts30_check : rowCerts30.all Cert.check = true := by decide +kernel

private theorem rowCerts31_check : rowCerts31.all Cert.check = true := by decide +kernel

private theorem rowCerts32_check : rowCerts32.all Cert.check = true := by decide +kernel

private theorem rowCerts33_check : rowCerts33.all Cert.check = true := by decide +kernel

private theorem rowCerts34_check : rowCerts34.all Cert.check = true := by decide +kernel

private theorem rowCerts35_check : rowCerts35.all Cert.check = true := by decide +kernel

private theorem rowCerts36_check : rowCerts36.all Cert.check = true := by decide +kernel

private theorem rowCerts37_check : rowCerts37.all Cert.check = true := by decide +kernel

private theorem rowCerts38_check : rowCerts38.all Cert.check = true := by decide +kernel

private theorem rowCerts39_check : rowCerts39.all Cert.check = true := by decide +kernel

private theorem rowCerts40_check : rowCerts40.all Cert.check = true := by decide +kernel

private theorem rowCerts41_check : rowCerts41.all Cert.check = true := by decide +kernel

private theorem rowCerts42_check : rowCerts42.all Cert.check = true := by decide +kernel

private theorem rowCerts43_check : rowCerts43.all Cert.check = true := by decide +kernel

private theorem rowCerts44_check : rowCerts44.all Cert.check = true := by decide +kernel

private theorem rowCerts45_check : rowCerts45.all Cert.check = true := by decide +kernel

private theorem rowCerts46_check : rowCerts46.all Cert.check = true := by decide +kernel

private theorem rowCerts47_check : rowCerts47.all Cert.check = true := by decide +kernel

private theorem rowCerts48_check : rowCerts48.all Cert.check = true := by decide +kernel

private theorem rowCerts49_check : rowCerts49.all Cert.check = true := by decide +kernel

private theorem rowCerts50_check : rowCerts50.all Cert.check = true := by decide +kernel

private theorem rowCerts51_check : rowCerts51.all Cert.check = true := by decide +kernel

private theorem rowCerts52_check : rowCerts52.all Cert.check = true := by decide +kernel

private theorem rowCerts53_check : rowCerts53.all Cert.check = true := by decide +kernel

private theorem rowCerts54_check : rowCerts54.all Cert.check = true := by decide +kernel

private theorem rowCerts55_check : rowCerts55.all Cert.check = true := by decide +kernel

private theorem rowCerts56_check : rowCerts56.all Cert.check = true := by decide +kernel

private theorem rowCerts57_check : rowCerts57.all Cert.check = true := by decide +kernel

private theorem rowCerts58_check : rowCerts58.all Cert.check = true := by decide +kernel

private theorem rowCerts59_check : rowCerts59.all Cert.check = true := by decide +kernel

private theorem rowCerts60_check : rowCerts60.all Cert.check = true := by decide +kernel

private theorem rowCerts61_check : rowCerts61.all Cert.check = true := by decide +kernel

private theorem rowCerts62_check : rowCerts62.all Cert.check = true := by decide +kernel

private theorem rowCerts63_check : rowCerts63.all Cert.check = true := by decide +kernel

private theorem rowCerts64_check : rowCerts64.all Cert.check = true := by decide +kernel

private theorem rowCerts65_check : rowCerts65.all Cert.check = true := by decide +kernel

private theorem rowCerts66_check : rowCerts66.all Cert.check = true := by decide +kernel

private theorem rowCerts67_check : rowCerts67.all Cert.check = true := by decide +kernel

private theorem rowCerts68_check : rowCerts68.all Cert.check = true := by decide +kernel

private theorem rowCerts69_check : rowCerts69.all Cert.check = true := by decide +kernel

private theorem rowCerts70_check : rowCerts70.all Cert.check = true := by decide +kernel

private theorem allCerts_check : allCerts.all Cert.check = true := by
  simp only [allCerts, List.all_append, Bool.and_eq_true,
    rowCerts0_check, rowCerts1_check, rowCerts2_check, rowCerts3_check, rowCerts4_check,
    rowCerts5_check, rowCerts6_check, rowCerts7_check, rowCerts8_check, rowCerts9_check,
    rowCerts10_check, rowCerts11_check, rowCerts12_check, rowCerts13_check, rowCerts14_check,
    rowCerts15_check, rowCerts16_check, rowCerts17_check, rowCerts18_check, rowCerts19_check,
    rowCerts20_check, rowCerts21_check, rowCerts22_check, rowCerts23_check, rowCerts24_check,
    rowCerts25_check, rowCerts26_check, rowCerts27_check, rowCerts28_check, rowCerts29_check,
    rowCerts30_check, rowCerts31_check, rowCerts32_check, rowCerts33_check, rowCerts34_check,
    rowCerts35_check, rowCerts36_check, rowCerts37_check, rowCerts38_check, rowCerts39_check,
    rowCerts40_check, rowCerts41_check, rowCerts42_check, rowCerts43_check, rowCerts44_check,
    rowCerts45_check, rowCerts46_check, rowCerts47_check, rowCerts48_check, rowCerts49_check,
    rowCerts50_check, rowCerts51_check, rowCerts52_check, rowCerts53_check, rowCerts54_check,
    rowCerts55_check, rowCerts56_check, rowCerts57_check, rowCerts58_check, rowCerts59_check,
    rowCerts60_check, rowCerts61_check, rowCerts62_check, rowCerts63_check, rowCerts64_check,
    rowCerts65_check, rowCerts66_check, rowCerts67_check, rowCerts68_check, rowCerts69_check,
    rowCerts70_check, and_self]

/-- The sixteen Wolfram numbers, as a list. -/
private def sixteen : List ℕ :=
  [30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225]

private theorem allCerts_cover :
    ((List.range 256).all fun n => sixteen.contains n || allCerts.any fun c => c.n == n) =
      true := by
  decide +kernel

private theorem exists_cert (n : ℕ) (hn : n < 256) (h : n ∉ sixteen) :
    ∃ c ∈ allCerts, c.n = n ∧ c.check = true := by
  have := allCerts_cover
  rw [List.all_eq_true] at this
  have h2 := this n (List.mem_range.2 hn)
  have h3 : sixteen.contains n = false := by simpa using h
  rw [h3, Bool.false_or, List.any_eq_true] at h2
  obtain ⟨c, hc, hcn⟩ := h2
  refine ⟨c, hc, by simpa using hcn, ?_⟩
  have := allCerts_check
  rw [List.all_eq_true] at this
  exact this c hc

private theorem exists_projection_of_not_mem (n : ℕ) (hn : n < 256) (h : n ∉ sixteen) :
    ∃ (N k : ℕ) (P : (Fin N → ZMod 2) → Fin k) (g : Fin k → Fin k → Fin k → Fin k),
      (∀ x₁ x₂ x₃, P ((wolframRule n).superRule N x₁ x₂ x₃) = g (P x₁) (P x₂) (P x₃)) ∧
      ¬ Function.Injective P ∧ ∃ x y, P x ≠ P y := by
  obtain ⟨c, -, hcn, hc⟩ := exists_cert n hn h
  obtain ⟨k, Q, g, h1, h2, h3⟩ := c.sound hc
  subst hcn
  exact ⟨c.N, k, Q, g, h1, h2, h3⟩

private theorem not_mem_sixteen_iff (n : ℕ) :
    n ∉ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
      Finset ℕ) ↔ n ∉ sixteen := by
  simp [sixteen]

/-- **A congruence of the supercell rule that is neither the equality nor total, at every rule
outside the sixteen.** At each Wolfram number below `256` other than `30`, `45`, `75`, `86`, `89`,
`101`, `106`, `120`, `135`, `149`, `154`, `166`, `169`, `180`, `210` and `225`, there is a
supercell size at which the supercell rule has a congruence that relates two distinct rows and
does not relate every pair of rows. The congruences are kernels of projections found by a search
over the supercell sizes up to six cells and checked by the kernel on the rows of `N` cells. -/
theorem exists_nontrivial_superCongruence_wolframRule (n : ℕ) (hn : n < 256)
    (h : n ∉ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
      Finset ℕ)) :
    ∃ (N : ℕ) (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop),
      (wolframRule n).IsSuperCongruence N R ∧ (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y) := by
  obtain ⟨N, k, P, g, hc, hni, x, y, hxy⟩ :=
    exists_projection_of_not_mem n hn ((not_mem_sixteen_iff n).1 h)
  refine ⟨N, fun x y => P x = P y, LocalRule.isSuperCongruence_of_projection _ N P g hc, ?_,
    ⟨x, y, hxy⟩⟩
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  exact ⟨a, b, hab, hne⟩

/-- Both hypotheses of `exists_nontrivial_superCongruence_wolframRule` hold at `110`. -/
theorem exists_nontrivial_superCongruence_wolframRule_nonvacuous :
    110 < 256 ∧ 110 ∉ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
      Finset ℕ) := by
  decide

/-- **The rules with a congruence of the supercell rule that is neither the equality nor total.**
Of the Wolfram numbers below `256`, those at which some supercell size has such a congruence are
exactly those outside the sixteen of `permutive_quadratic_wolframRule_iff`. -/
theorem exists_nontrivial_superCongruence_wolframRule_iff (n : ℕ) (hn : n < 256) :
    (∃ (N : ℕ) (R : (Fin N → ZMod 2) → (Fin N → ZMod 2) → Prop),
      (wolframRule n).IsSuperCongruence N R ∧ (∃ x y, R x y ∧ x ≠ y) ∧ (∃ x y, ¬ R x y)) ↔
      n ∉ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
        Finset ℕ) := by
  refine ⟨?_, exists_nontrivial_superCongruence_wolframRule n hn⟩
  rintro ⟨N, R, hR, ⟨x, y, hxy, hne⟩, a, b, hab⟩ hmem
  rcases isSuperCongruence_trivial_wolframRule n hmem N R hR with h | h
  · exact hne (h x y hxy)
  · exact hab (h a b)

/-- **The rules with a coarse-graining in the sense of Israeli and Goldenfeld.** Of the Wolfram
numbers below `256`, those at which some supercell size has a projection of the rows that a
coarse rule commutes with, neither injective nor constant, are exactly those outside the sixteen of
`permutive_quadratic_wolframRule_iff`. -/
theorem exists_coarseGraining_wolframRule_iff (n : ℕ) (hn : n < 256) :
    (∃ (N k : ℕ) (P : (Fin N → ZMod 2) → Fin k) (g : Fin k → Fin k → Fin k → Fin k),
      (∀ x₁ x₂ x₃, P ((wolframRule n).superRule N x₁ x₂ x₃) = g (P x₁) (P x₂) (P x₃)) ∧
      ¬ Function.Injective P ∧ ∃ x y, P x ≠ P y) ↔
      n ∉ ({30, 45, 75, 86, 89, 101, 106, 120, 135, 149, 154, 166, 169, 180, 210, 225} :
        Finset ℕ) := by
  refine ⟨?_, fun h => exists_projection_of_not_mem n hn ((not_mem_sixteen_iff n).1 h)⟩
  rintro ⟨N, k, P, g, hc, hni, x, y, hxy⟩ hmem
  rcases projection_injective_or_const_wolframRule n hmem N P g hc with h | h
  · exact hni h
  · exact hxy (h x y)

end ECA

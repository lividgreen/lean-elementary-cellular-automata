module

public import ECA.Doubling
public import ECA.HitErasure
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Two starts brought to one state under rare flips at rule `94`
([RuleSpace] §6)

Rule `94` is run with a flip of at most one cell after every `g`-th step, that is, as
`ReachesWithHits (U^[g])`.

* `exists_reachesWithHits_common_f94` — at every `g > 0` any two finite starts are brought to one
  state.

The proof builds a barrier of the word `101` at each side of both starts, which no step changes and
behind which the two runs agree for ever. Between the barriers the state is made a concatenation of
the pieces `01` and `101`, which every step fixes; two flips move a piece `101` past a piece `01`,
and two flips and a wait turn two pieces `101` with one `01` between them into four pieces `01`.
-/

@[expose] public section

namespace ECA

open ECA ECA.LocalRule ECA.FiniteConfiguration

/-! ## The rule and the words that stay -/

private theorem r94_one_left : ∀ c : ZMod 2, f94 0 1 c = 1 := by decide

private theorem r94_one_right : ∀ a : ZMod 2, f94 a 1 0 = 1 := by decide

private theorem r94_zero : f94 1 0 1 = 0 := by decide

private noncomputable abbrev r94F (s : FiniteConfiguration) : FiniteConfiguration :=
  finRule f94 hq94 s

private theorem r94_apply (s : FiniteConfiguration) (i : ℤ) :
    r94F s i = f94 (s (i - 1)) (s i) (s (i + 1)) :=
  finRule_apply ..

/-- The word `101` on the three cells ending at `q`. -/
private def R94S (s : FiniteConfiguration) (q : ℤ) : Prop :=
  s (q - 2) = 1 ∧ s (q - 1) = 0 ∧ s q = 1

private theorem r94S_step {s : FiniteConfiguration} {q : ℤ} (h : R94S s q) :
    R94S (r94F s) q := by
  obtain ⟨h2, h1, h0⟩ := h
  have e1 : q - 2 + 1 = q - 1 := by ring
  have e2 : q - 1 - 1 = q - 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [r94_apply, h2, e1, h1]
    exact r94_one_right _
  · rw [r94_apply, e2, h2, h1, sub_add_cancel, h0]
    exact r94_zero
  · rw [r94_apply, h1, h0]
    exact r94_one_left _

private theorem r94S_iterate {s : FiniteConfiguration} {q : ℤ} (h : R94S s q) (n : ℕ) :
    R94S (r94F^[n] s) q := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact r94S_step ih

/-! ## Light cones -/

private theorem r94_cone_left {a b : FiniteConfiguration} {h : ℤ} (hab : ∀ i ≤ h, a i = b i)
    (n : ℕ) : ∀ i, i + n ≤ h → r94F^[n] a i = r94F^[n] b i := by
  induction n with
  | zero => intro i hi; exact hab i (by simpa using hi)
  | succ n ih =>
    intro i hi
    push_cast at hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', r94_apply, r94_apply,
      ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]

private theorem r94_cone_right {a b : FiniteConfiguration} {l : ℤ} (hab : ∀ i, l ≤ i → a i = b i)
    (n : ℕ) : ∀ i, l + n ≤ i → r94F^[n] a i = r94F^[n] b i := by
  induction n with
  | zero => intro i hi; exact hab i (by simpa using hi)
  | succ n ih =>
    intro i hi
    push_cast at hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', r94_apply, r94_apply,
      ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]

private theorem r94_iterate_zero (n : ℕ) : r94F^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [r94_apply]
    exact hq94

/-! ## The lone cell -/

private def r94Z (d : ℤ → ZMod 2) (j : ℤ) : ZMod 2 := f94 (d (j - 1)) (d j) (d (j + 1))

private theorem r94_cone_word {s : FiniteConfiguration} {c : ℤ} {d : ℤ → ZMod 2} (n : ℕ) :
    ∀ m : ℤ, (∀ j, -(n + m) ≤ j → j ≤ n + m → s (c + j) = d j) →
      ∀ j, -m ≤ j → j ≤ m → r94F^[n] s (c + j) = r94Z^[n] d j := by
  induction n with
  | zero =>
    intro m h j h1 h2
    exact h j (by simpa using h1) (by simpa using h2)
  | succ n ih =>
    intro m h j h1 h2
    have ih' := ih (m + 1) (fun j a b => h j (by push_cast; omega) (by push_cast; omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', r94_apply,
      add_sub_assoc, add_assoc, ih' (j - 1) (by omega) (by omega), ih' j (by omega) (by omega),
      ih' (j + 1) (by omega) (by omega)]
    rfl

private theorem r94_seed_word :
    r94Z^[4] (fun j => if j = 0 then 1 else 0) (-3) = 1 ∧
    r94Z^[4] (fun j => if j = 0 then 1 else 0) (-2) = 0 ∧
    r94Z^[4] (fun j => if j = 0 then 1 else 0) (-1) = 1 ∧
    r94Z^[4] (fun j => if j = 0 then 1 else 0) 0 = 0 ∧
    r94Z^[4] (fun j => if j = 0 then 1 else 0) 1 = 1 ∧
    r94Z^[4] (fun j => if j = 0 then 1 else 0) 2 = 0 ∧
    r94Z^[4] (fun j => if j = 0 then 1 else 0) 3 = 1 := by decide

/-- A lone `1` gives the word `1010101` around it after four steps, and it stays. -/
private theorem r94_seed {s : FiniteConfiguration} {c : ℤ}
    (h : ∀ j : ℤ, -7 ≤ j → j ≤ 7 → s (c + j) = if j = 0 then 1 else 0) {n : ℕ} (hn : 4 ≤ n) :
    R94S (r94F^[n] s) (c - 1) ∧ R94S (r94F^[n] s) (c + 1) ∧ R94S (r94F^[n] s) (c + 3) := by
  have key := r94_cone_word (s := s) (c := c) (d := fun j => if j = 0 then 1 else 0) 4 3
    (fun j a b => h j (by simpa using a) (by simpa using b))
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := r94_seed_word
  have k : ∀ j : ℤ, -3 ≤ j → j ≤ 3 →
      r94F^[4] s (c + j) = r94Z^[4] (fun j => if j = 0 then 1 else 0) j := fun j a b => key j a b
  have v1 := (k (-3) (by omega) (by omega)).trans w1
  have v2 := (k (-2) (by omega) (by omega)).trans w2
  have v3 := (k (-1) (by omega) (by omega)).trans w3
  have v4 := (k 0 (by omega) (by omega)).trans w4
  have v5 := (k 1 (by omega) (by omega)).trans w5
  have v6 := (k 2 (by omega) (by omega)).trans w6
  have v7 := (k 3 (by omega) (by omega)).trans w7
  rw [add_zero] at v4
  have e : r94F^[n] s = r94F^[n - 4] (r94F^[4] s) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn]
  rw [e]
  refine ⟨r94S_iterate ?_ _, r94S_iterate ?_ _, r94S_iterate ?_ _⟩
  · exact ⟨by rwa [show c - 1 - 2 = c + -3 by ring], by rwa [show c - 1 - 1 = c + -2 by ring],
      by rwa [show c - 1 = c + -1 by ring]⟩
  · exact ⟨by rwa [show c + 1 - 2 = c + -1 by ring], by rwa [add_sub_cancel_right], v5⟩
  · exact ⟨by rwa [show c + 3 - 2 = c + 1 by ring], by rwa [show c + 3 - 1 = c + 2 by ring], v7⟩

/-! ## Runs between two barriers -/

/-- The two barriers: the word `101` ending at `A` and the word `101` ending at `B`. -/
private def R94W (A B : ℤ) (s : FiniteConfiguration) : Prop := R94S s A ∧ R94S s B

/-- Two states agree on the barriers and outside them. -/
private def R94Out (A B : ℤ) (s t : FiniteConfiguration) : Prop :=
  ∀ i : ℤ, i ≤ A ∨ B - 2 ≤ i → s i = t i

private theorem r94W_iterate {A B : ℤ} {s : FiniteConfiguration} (h : R94W A B s) (n : ℕ) :
    R94W A B (r94F^[n] s) :=
  ⟨r94S_iterate h.1 n, r94S_iterate h.2 n⟩

private theorem r94W_of_out {A B : ℤ} {s t : FiniteConfiguration} (hs : R94W A B s)
    (h : R94Out A B t s) : R94W A B t := by
  obtain ⟨⟨a2, a1, a0⟩, b2, b1, b0⟩ := hs
  exact ⟨⟨(h _ (by omega)).trans a2, (h _ (by omega)).trans a1, (h _ (by omega)).trans a0⟩,
    (h _ (by omega)).trans b2, (h _ (by omega)).trans b1, (h _ (by omega)).trans b0⟩

private theorem r94Out_step {A B : ℤ} {a b : FiniteConfiguration} (ha : R94W A B a)
    (hb : R94W A B b) (h : R94Out A B a b) : R94Out A B (r94F a) (r94F b) := by
  intro i hi
  by_cases h1 : i = A
  · rw [h1, (r94S_step ha.1).2.2, (r94S_step hb.1).2.2]
  by_cases h2 : i = B - 2
  · rw [h2, (r94S_step ha.2).1, (r94S_step hb.2).1]
  rw [r94_apply, r94_apply]
  rcases hi with hi | hi
  · rw [h (i - 1) (by omega), h i (by omega), h (i + 1) (by omega)]
  · rw [h (i - 1) (by omega), h i (by omega), h (i + 1) (by omega)]

private theorem r94Out_iterate {A B : ℤ} {a b : FiniteConfiguration} (ha : R94W A B a)
    (hb : R94W A B b) (h : R94Out A B a b) (n : ℕ) : R94Out A B (r94F^[n] a) (r94F^[n] b) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact r94Out_step (r94W_iterate ha n) (r94W_iterate hb n) ih

/-- `t` is reached from `s` by blocks of `g` steps with flips, and agrees outside the barriers with
the run from `s` with no flip. -/
private def R94G (g : ℕ) (A B : ℤ) (s t : FiniteConfiguration) : Prop :=
  ∃ k, ReachesWithHits (r94F^[g]) s k t ∧ R94Out A B t ((r94F^[g])^[k] s)

private theorem r94W_block {g : ℕ} {A B : ℤ} {s : FiniteConfiguration} (h : R94W A B s) (k : ℕ) :
    R94W A B ((r94F^[g])^[k] s) := by
  rw [← Function.iterate_mul]
  exact r94W_iterate h _

private theorem r94G_W {g : ℕ} {A B : ℤ} {s t : FiniteConfiguration} (hs : R94W A B s)
    (h : R94G g A B s t) : R94W A B t := by
  obtain ⟨k, _, ho⟩ := h
  exact r94W_of_out (r94W_block hs k) ho

private theorem r94G_trans {g : ℕ} {A B : ℤ} {s t u : FiniteConfiguration} (hs : R94W A B s)
    (h1 : R94G g A B s t) (h2 : R94G g A B t u) : R94G g A B s u := by
  have ht := r94G_W hs h1
  obtain ⟨j, a1, o1⟩ := h1
  obtain ⟨k, a2, o2⟩ := h2
  refine ⟨j + k, reachesWithHits_add_iff.2 ⟨t, a1, a2⟩, fun i hi => ?_⟩
  rw [add_comm, Function.iterate_add_apply]
  refine (o2 i hi).trans ?_
  have := r94Out_iterate ht (r94W_block hs j) o1 (g * k)
  rw [Function.iterate_mul] at this
  exact this i hi

private theorem r94G_refl (g : ℕ) (A B : ℤ) (s : FiniteConfiguration) : R94G g A B s s :=
  ⟨0, rfl, fun _ _ => rfl⟩

private theorem r94G_wait (g : ℕ) (A B : ℤ) (s : FiniteConfiguration) (m : ℕ) :
    R94G g A B s ((r94F^[g])^[m] s) :=
  ⟨m, reachesWithHits_iterate _ _ _, fun _ _ => rfl⟩

/-- One block followed by a flip, which sets the cell `c` to `v`. -/
private theorem r94G_flip (g : ℕ) {A B : ℤ} (s : FiniteConfiguration) {c : ℤ} {v : ZMod 2}
    (h : (A < c ∧ c < B - 2) ∨ r94F^[g] s c = v) :
    R94G g A B s ((r94F^[g] s).update c v) := by
  refine ⟨1, ⟨s, rfl, ?_⟩, fun i hi => ?_⟩
  · refine (Finset.card_le_card (t := {c}) fun i hi => ?_).trans (by simp)
    rw [Finset.mem_singleton]
    by_contra ne
    rw [Finsupp.mem_support_iff, sub_apply, Finsupp.coe_update, Function.update_of_ne ne,
      sub_self] at hi
    exact hi rfl
  · change _ = r94F^[g] s i
    rcases h with ⟨h1, h2⟩ | h
    · rw [Finsupp.coe_update, Function.update_of_ne (by omega)]
    · rw [← h, Finsupp.update_self]

/-! ## Pieces -/

/-- The length of a piece: `101` for `true`, `01` for `false`. -/
private def r94Len (b : Bool) : ℤ := if b then 3 else 2

private def r94Sum (L : List Bool) : ℤ := (L.map r94Len).sum

/-- The cells after `l` are the pieces of `L`, read at the end of each piece: the three cells
ending there are `101`. -/
private def R94T (s : FiniteConfiguration) : ℤ → List Bool → Prop
  | _, [] => True
  | l, b :: L => R94S s (l + r94Len b) ∧ R94T s (l + r94Len b) L

private theorem r94Sum_nil : r94Sum [] = 0 := rfl

private theorem r94Sum_cons (b : Bool) (L : List Bool) :
    r94Sum (b :: L) = r94Len b + r94Sum L := by
  simp [r94Sum]

private theorem r94Sum_append (L M : List Bool) : r94Sum (L ++ M) = r94Sum L + r94Sum M := by
  simp [r94Sum]

private theorem r94Sum_nonneg (L : List Bool) : 0 ≤ r94Sum L := by
  induction L with
  | nil => exact le_rfl
  | cons b L ih =>
    rw [r94Sum_cons]
    cases b <;> simp only [r94Len, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem r94T_append {s : FiniteConfiguration} {L M : List Bool} {l : ℤ} :
    R94T s l (L ++ M) ↔ R94T s l L ∧ R94T s (l + r94Sum L) M := by
  induction L generalizing l with
  | nil => simp [R94T, r94Sum_nil]
  | cons b L ih =>
    simp only [List.cons_append, R94T, ih, r94Sum_cons, add_assoc, and_assoc]

private theorem r94T_end {s : FiniteConfiguration} {L : List Bool} {l : ℤ} (h : R94S s l)
    (hL : R94T s l L) : R94S s (l + r94Sum L) := by
  induction L generalizing l with
  | nil => simpa [r94Sum_nil] using h
  | cons b L ih =>
    rw [r94Sum_cons, ← add_assoc]
    exact ih hL.1 hL.2

private theorem r94T_mono {s t : FiniteConfiguration} {L : List Bool} {l : ℤ}
    (h : ∀ q, l + 2 ≤ q → q ≤ l + r94Sum L → R94S s q → R94S t q) (hL : R94T s l L) :
    R94T t l L := by
  induction L generalizing l with
  | nil => trivial
  | cons b L ih =>
    have hb : 2 ≤ r94Len b := by cases b <;> simp [r94Len]
    have := r94Sum_nonneg L
    rw [r94Sum_cons] at h
    refine ⟨h _ (by omega) (by omega) hL.1, ih (fun q a c => h q (by omega) (by omega)) hL.2⟩

/-! ## Words between two cells that stay `1` -/

/-- One step of a word of `n` cells with a `1` at each side. -/
private def r94w {n : ℕ} (w : Fin n → ZMod 2) (i : Fin n) : ZMod 2 :=
  f94 (if h : i.val = 0 then 1 else w ⟨i.val - 1, by omega⟩) (w i)
    (if h : i.val + 1 < n then w ⟨i.val + 1, h⟩ else 1)

/-- The cells after `l` read the word `w`. -/
private def R94Win (s : FiniteConfiguration) (l : ℤ) {n : ℕ} (w : Fin n → ZMod 2) : Prop :=
  ∀ i : Fin n, s (l + 1 + i.val) = w i

private theorem r94Win_step {s : FiniteConfiguration} {l : ℤ} {n : ℕ} {w : Fin n → ZMod 2}
    (hl : s l = 1) (hr : s (l + n + 1) = 1) (h : R94Win s l w) : R94Win (r94F s) l (r94w w) := by
  intro i
  have hi := i.isLt
  rw [r94_apply, h i, r94w]
  congr 1
  · split_ifs with h0
    · rw [show l + 1 + (i.val : ℤ) - 1 = l by omega]
      exact hl
    · rw [show l + 1 + (i.val : ℤ) - 1 = l + 1 + ((i.val - 1 : ℕ) : ℤ) by omega]
      exact h ⟨i.val - 1, by omega⟩
  · split_ifs with h0
    · rw [show l + 1 + (i.val : ℤ) + 1 = l + 1 + ((i.val + 1 : ℕ) : ℤ) by omega]
      exact h ⟨i.val + 1, h0⟩
    · rw [show l + 1 + (i.val : ℤ) + 1 = l + n + 1 by omega]
      exact hr

/-- The word `101` starting at `e`. -/
private def R94R (s : FiniteConfiguration) (e : ℤ) : Prop :=
  s e = 1 ∧ s (e + 1) = 0 ∧ s (e + 2) = 1

private theorem r94R_step {s : FiniteConfiguration} {e : ℤ} (h : R94R s e) :
    R94R (r94F s) e := by
  have : R94S s (e + 2) := ⟨by rw [add_sub_cancel_right]; exact h.1,
    by rw [show e + 2 - 1 = e + 1 by ring]; exact h.2.1, h.2.2⟩
  obtain ⟨a, b, c⟩ := r94S_step this
  rw [add_sub_cancel_right] at a
  rw [show e + 2 - 1 = e + 1 by ring] at b
  exact ⟨a, b, c⟩

/-- A word between a barrier on the left and a cell that stays `1` on the right runs by itself. -/
private theorem r94Win_iterate {s : FiniteConfiguration} {l : ℤ} {n : ℕ} (hn : 0 < n)
    {w : Fin n → ZMod 2} (hl : R94S s l) (he : s (l + n + 1) = 1) (h : R94Win s l w)
    (hR : R94R s (l + n + 1) ∨ ∀ j (i : Fin n), i.val + 1 = n → r94w^[j] w i = 0) (m : ℕ) :
    R94Win (r94F^[m] s) l (r94w^[m] w) ∧ r94F^[m] s (l + n + 1) = 1 ∧
      (R94R s (l + n + 1) → R94R (r94F^[m] s) (l + n + 1)) := by
  induction m with
  | zero => exact ⟨h, he, id⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hS := r94S_iterate hl m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨r94Win_step hS.2.2 h2 h1, ?_, fun c => r94R_step (h3 c)⟩
    rcases hR with hR | hR
    · exact (r94R_step (h3 hR)).1
    · have z : r94F^[m] s (l + n + 1 - 1) = 0 := by
        have := h1 ⟨n - 1, by omega⟩
        rw [hR m _ (by change n - 1 + 1 = n; omega)] at this
        rwa [show l + n + 1 - 1 = l + 1 + ((n - 1 : ℕ) : ℤ) by omega]
      rw [r94_apply, z, h2]
      exact r94_one_left _

/-- One block and one flip at a word between two cells that stay `1`. -/
private theorem r94_move (g : ℕ) {A B : ℤ} {s : FiniteConfiguration} {l : ℤ} {n : ℕ} (hn : 0 < n)
    {w u : Fin n → ZMod 2} (hl : R94S s l) (he : s (l + n + 1) = 1) (h : R94Win s l w)
    (hR : R94R s (l + n + 1) ∨ ∀ j (i : Fin n), i.val + 1 = n → r94w^[j] w i = 0)
    (j : Fin n) (v : ZMod 2) (hu : u = Function.update (r94w^[g] w) j v)
    (hA : A ≤ l) (hB : l + 1 + j.val < B - 2) (hjn : j.val + 1 < n) :
    ∃ t, R94G g A B s t ∧ R94Win t l u ∧ R94S t l ∧ t (l + n + 1) = 1 ∧
      (∀ q, q ≤ l ∨ l + n + 3 ≤ q → R94S s q → R94S t q) ∧
      (R94R s (l + n + 1) → R94R t (l + n + 1)) := by
  obtain ⟨hw, h1, h3⟩ := r94Win_iterate hn hl he h hR g
  have ne : ∀ i : ℤ, i ≠ l + 1 + j.val →
      ((r94F^[g] s).update (l + 1 + j.val) v) i = r94F^[g] s i := fun i hi => by
    rw [Finsupp.coe_update, Function.update_of_ne hi]
  refine ⟨(r94F^[g] s).update (l + 1 + j.val) v, r94G_flip g s (.inl ⟨by omega, hB⟩), ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i
    rw [hu]
    by_cases c : i = j
    · subst c
      rw [Finsupp.coe_update, Function.update_self, Function.update_self]
    · have c' : i.val ≠ j.val := fun e => c (Fin.ext e)
      rw [ne _ (by omega), Function.update_of_ne c]
      exact hw i
  · obtain ⟨a, b, c⟩ := r94S_iterate hl g
    exact ⟨(ne _ (by omega)).trans a, (ne _ (by omega)).trans b, (ne _ (by omega)).trans c⟩
  · rw [ne _ (by omega)]
    exact h1
  · intro q hq hS
    obtain ⟨a, b, c⟩ := r94S_iterate hS g
    have := j.isLt
    exact ⟨(ne _ (by omega)).trans a, (ne _ (by omega)).trans b, (ne _ (by omega)).trans c⟩
  · intro hT
    obtain ⟨a, b, c⟩ := h3 hT
    exact ⟨(ne _ (by omega)).trans a, (ne _ (by omega)).trans b, (ne _ (by omega)).trans c⟩

private theorem r94_periodic {α : Type*} {φ : α → α} {u v : α} (h1 : φ u = v) (h2 : φ v = u)
    (j : ℕ) : φ^[j] u = if Even j then u else v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases c : Even j
    · rw [ite_eq_left c, h1, ite_eq_right (by simpa [Nat.even_add_one] using c)]
    · rw [ite_eq_right c, h2, ite_eq_left (by simpa [Nat.even_add_one] using c)]

private theorem r94_w_wall : r94w ![1, 0, 1, 0] = ![1, 0, 1, 0] := by decide
private theorem r94_w_plain : r94w ![0, 1, 1, 0] = ![0, 1, 1, 0] := by decide
private theorem r94_w_mid : r94w ![0, 0, 1, 0] = ![1, 1, 1, 0] := by decide
private theorem r94_w_mid' : r94w ![1, 1, 1, 0] = ![0, 0, 1, 0] := by decide
private theorem r94_w_two : r94w ![1, 0, 1, 0, 1] = ![1, 0, 1, 0, 1] := by decide
private theorem r94_w_odd : r94w ![0, 0, 1, 0, 1] = ![1, 1, 1, 0, 1] := by decide
private theorem r94_w_odd' : r94w ![1, 1, 1, 0, 1] = ![0, 0, 1, 0, 1] := by decide
private theorem r94_w_end : r94w^[5] ![0, 0, 1, 0, 0] = ![0, 1, 0, 1, 0] := by decide
private theorem r94_w_end' : r94w^[4] ![1, 1, 1, 1, 1] = ![0, 1, 0, 1, 0] := by decide
private theorem r94_w_still : r94w ![0, 1, 0, 1, 0] = ![0, 1, 0, 1, 0] := by decide

/-! ## Moving and removing the pieces `101` -/

/-- Two blocks turn a piece `101` followed by `01`, or `01` followed by `101`, into the other
order. -/
private theorem r94_swap (g : ℕ) {A B : ℤ} {s : FiniteConfiguration} (hW : R94W A B s)
    (P R : List Bool) (b : Bool) (hT : R94T s A (P ++ [b, !b] ++ R))
    (hsum : A + r94Sum (P ++ [b, !b] ++ R) = B) :
    ∃ t, R94G g A B s t ∧ R94T t A (P ++ [!b, b] ++ R) := by
  rw [r94T_append, r94T_append] at hT
  obtain ⟨⟨hP, hM⟩, hR⟩ := hT
  set l := A + r94Sum P with hl
  have h5 : r94Sum [b, !b] = 5 := by cases b <;> rfl
  have hA : A ≤ l := by have := r94Sum_nonneg P; omega
  have hB : l + 5 ≤ B := by
    rw [r94Sum_append, r94Sum_append, h5] at hsum
    have := r94Sum_nonneg R
    omega
  have hRl : A + r94Sum (P ++ [b, !b]) = l + 5 := by rw [r94Sum_append, h5, ← add_assoc]
  rw [hRl] at hR
  have hSl : R94S s l := r94T_end hW.1 hP
  have l1 : l + 1 = l + 3 - 2 := by ring
  have l2 : l + 2 = l + 3 - 1 := by ring
  have l3 : l + 3 = l + 5 - 2 := by ring
  have l4 : l + 4 = l + 5 - 1 := by ring
  set w : Fin 4 → ZMod 2 := if b then ![1, 0, 1, 0] else ![0, 1, 1, 0] with hw
  have fixw : r94w w = w := by
    cases b
    · exact r94_w_plain
    · exact r94_w_wall
  have cells : R94Win s l w ∧ s (l + 5) = 1 := by
    have c : s (l + 1) = w 0 ∧ s (l + 2) = w 1 ∧ s (l + 3) = w 2 ∧ s (l + 4) = w 3 ∧
        s (l + 5) = 1 := by
      cases b
      · have e1 : R94S s (l + 2) := hM.1
        have e2 : R94S s (l + 2 + 3) := hM.2.1
        rw [show l + 2 + 3 = l + 5 by ring] at e2
        refine ⟨?_, e1.2.2, ?_, ?_, e2.2.2⟩
        · rw [show l + 1 = l + 2 - 1 by ring]; exact e1.2.1
        · rw [l3]; exact e2.1
        · rw [l4]; exact e2.2.1
      · have e1 : R94S s (l + 3) := hM.1
        have e2 : R94S s (l + 3 + 2) := hM.2.1
        rw [show l + 3 + 2 = l + 5 by ring] at e2
        refine ⟨?_, ?_, ?_, ?_, e2.2.2⟩
        · rw [l1]; exact e1.1
        · rw [l2]; exact e1.2.1
        · exact e1.2.2
        · rw [l4]; exact e2.2.1
    obtain ⟨c1, c2, c3, c4, c5⟩ := c
    refine ⟨fun i => ?_, c5⟩
    fin_cases i
    · simpa using c1
    · change s (l + 1 + 1) = w 1
      rwa [add_assoc]
    · change s (l + 1 + 2) = w 2
      rwa [add_assoc]
    · change s (l + 1 + 3) = w 3
      rwa [add_assoc]
  obtain ⟨hwin, he⟩ := cells
  have e4 : l + ((4 : ℕ) : ℤ) + 1 = l + 5 := by push_cast; ring
  -- the first block
  obtain ⟨t, g1, t1, t2, t3, t4, _⟩ := r94_move g (A := A) (B := B) (s := s) (l := l) (n := 4)
    (by omega) (w := w) (u := ![0, 0, 1, 0]) hSl (by rw [e4]; exact he) hwin
    (.inr fun j i hi => by
      rw [Function.iterate_fixed fixw, show i = 3 from Fin.ext (by simpa using hi), hw]
      cases b <;> rfl)
    (if b then 0 else 1) 0
    (by
      rw [Function.iterate_fixed fixw, hw]
      cases b <;> decide)
    hA (by cases b <;> simp <;> omega) (by cases b <;> decide)
  have hWt := r94G_W hW g1
  -- the second block
  have per := r94_periodic (φ := r94w (n := 4)) r94_w_mid r94_w_mid'
  set u : Fin 4 → ZMod 2 := if b then ![0, 1, 1, 0] else ![1, 0, 1, 0] with hu
  obtain ⟨j, v, hjv, hj⟩ : ∃ (j : Fin 4) (v : ZMod 2),
      u = Function.update (r94w^[g] ![0, 0, 1, 0]) j v ∧ j.val ≤ 1 := by
    rw [per, hu]
    by_cases c : Even g
    · rw [ite_eq_left c]
      cases b
      · exact ⟨0, 1, by decide, by decide⟩
      · exact ⟨1, 1, by decide, by decide⟩
    · rw [ite_eq_right c]
      cases b
      · exact ⟨1, 0, by decide, by decide⟩
      · exact ⟨0, 0, by decide, by decide⟩
  obtain ⟨t', g2, s1, s2, s3, s4, _⟩ := r94_move g (A := A) (B := B) (s := t) (l := l) (n := 4)
    (by omega) (w := ![0, 0, 1, 0]) (u := u) t2 t3 t1
    (.inr fun k i hi => by
      rw [per, show i = 3 from Fin.ext (by simpa using hi)]
      split_ifs <;> rfl)
    j v hjv hA (by omega) (by omega)
  refine ⟨t', r94G_trans hW g1 g2, ?_⟩
  have keep : ∀ q, q ≤ l ∨ l + 7 ≤ q → R94S s q → R94S t' q := fun q hq h =>
    s4 q (by simpa [add_assoc] using hq) (t4 q (by simpa [add_assoc] using hq) h)
  have hW' := r94G_W hWt g2
  have c0 : t' (l + 1) = u 0 := by simpa using s1 0
  have c1 : t' (l + 2) = u 1 := by
    rw [show l + 2 = l + 1 + 1 by ring]; exact s1 1
  have c2 : t' (l + 3) = u 2 := by
    rw [show l + 3 = l + 1 + 2 by ring]; exact s1 2
  have c3 : t' (l + 4) = u 3 := by
    rw [show l + 4 = l + 1 + 3 by ring]; exact s1 3
  have c4 : t' (l + 5) = 1 := by rw [← e4]; exact s3
  have hMt : R94T t' l [!b, b] := by
    cases b
    · refine ⟨?_, ?_, trivial⟩
      · change R94S t' (l + 3)
        exact ⟨by rw [← l1]; exact c0, by rw [← l2]; exact c1, c2⟩
      · change R94S t' (l + 3 + 2)
        rw [show l + 3 + 2 = l + 5 by ring]
        exact ⟨by rw [← l3]; exact c2, by rw [← l4]; exact c3, c4⟩
    · refine ⟨?_, ?_, trivial⟩
      · change R94S t' (l + 2)
        exact ⟨by rw [add_sub_cancel_right]; exact s2.2.2,
          by rw [show l + 2 - 1 = l + 1 by ring]; exact c0, c1⟩
      · change R94S t' (l + 2 + 3)
        rw [show l + 2 + 3 = l + 5 by ring]
        exact ⟨by rw [← l3]; exact c2, by rw [← l4]; exact c3, c4⟩
  rw [r94T_append, r94T_append]
  have h5' : r94Sum [!b, b] = 5 := by cases b <;> rfl
  refine ⟨⟨?_, hMt⟩, ?_⟩
  · refine r94T_mono (fun q _ a c => keep q (.inl ?_) c) hP
    omega
  · rw [r94Sum_append, h5', ← add_assoc, ← hl]
    refine r94T_mono (fun q a _ c => keep q (.inr ?_) c) hR
    omega

/-- Two blocks and a wait turn two pieces `101` with one `01` between them into four pieces
`01`. -/
private theorem r94_remove (g : ℕ) (hg : 0 < g) {A B : ℤ} {s : FiniteConfiguration}
    (hW : R94W A B s) (P R : List Bool) (hT : R94T s A (P ++ [true, false, true] ++ R))
    (hsum : A + r94Sum (P ++ [true, false, true] ++ R) = B) :
    ∃ t, R94G g A B s t ∧ R94T t A (P ++ [false, false, false, false] ++ R) := by
  rw [r94T_append, r94T_append] at hT
  obtain ⟨⟨hP, hM⟩, hR⟩ := hT
  set l := A + r94Sum P with hl
  have h8 : r94Sum [true, false, true] = 8 := rfl
  have hA : A ≤ l := by have := r94Sum_nonneg P; omega
  have hB : l + 8 ≤ B := by
    rw [r94Sum_append, r94Sum_append, h8] at hsum
    have := r94Sum_nonneg R
    omega
  have hRl : A + r94Sum (P ++ [true, false, true]) = l + 8 := by
    rw [r94Sum_append, h8, ← add_assoc]
  rw [hRl] at hR
  have hSl : R94S s l := r94T_end hW.1 hP
  have e1 : R94S s (l + 3) := hM.1
  have e2 : R94S s (l + 3 + 2) := hM.2.1
  have e3 : R94S s (l + 3 + 2 + 3) := hM.2.2.1
  rw [show l + 3 + 2 = l + 5 by ring] at e2
  rw [show l + 3 + 2 + 3 = l + 8 by ring] at e3
  set w : Fin 5 → ZMod 2 := ![1, 0, 1, 0, 1] with hw
  have fixw : r94w w = w := r94_w_two
  have hwin : R94Win s l w := by
    have c0 : s (l + 1) = 1 := by rw [show l + 1 = l + 3 - 2 by ring]; exact e1.1
    have c1 : s (l + 2) = 0 := by rw [show l + 2 = l + 3 - 1 by ring]; exact e1.2.1
    have c3 : s (l + 4) = 0 := by rw [show l + 4 = l + 5 - 1 by ring]; exact e2.2.1
    intro i
    fin_cases i
    · change s (l + 1 + 0) = 1
      rwa [add_zero]
    · change s (l + 1 + 1) = 0
      rwa [add_assoc]
    · change s (l + 1 + 2) = 1
      rw [add_assoc]; exact e1.2.2
    · change s (l + 1 + 3) = 0
      rwa [add_assoc]
    · change s (l + 1 + 4) = 1
      rw [add_assoc]; exact e2.2.2
  have e6 : l + ((5 : ℕ) : ℤ) + 1 = l + 6 := by push_cast; ring
  have hRs : R94R s (l + 6) :=
    ⟨by rw [show l + 6 = l + 8 - 2 by ring]; exact e3.1,
      by rw [show l + 6 + 1 = l + 8 - 1 by ring]; exact e3.2.1,
      by rw [show l + 6 + 2 = l + 8 by ring]; exact e3.2.2⟩
  -- the first block
  obtain ⟨t, g1, t1, t2, t3, t4, t5⟩ := r94_move g (A := A) (B := B) (s := s) (l := l) (n := 5)
    (by omega) (w := w) (u := ![0, 0, 1, 0, 1]) hSl (by rw [e6]; exact hRs.1) hwin
    (.inl (by rw [e6]; exact hRs)) 0 0
    (by rw [Function.iterate_fixed fixw, hw]; decide) hA (by simp; omega) (by decide)
  have hWt := r94G_W hW g1
  have hRt := t5 (by rw [e6]; exact hRs)
  -- the second block
  have per := r94_periodic (φ := r94w (n := 5)) r94_w_odd r94_w_odd'
  obtain ⟨j, v, u, hjv, hend⟩ : ∃ (j : Fin 5) (v : ZMod 2) (u : Fin 5 → ZMod 2),
      u = Function.update (r94w^[g] ![0, 0, 1, 0, 1]) j v ∧ r94w^[g * 5] u = ![0, 1, 0, 1, 0] := by
    have h5 : ∀ (u : Fin 5 → ZMod 2) (m : ℕ), m ≤ 5 → r94w^[m] u = ![0, 1, 0, 1, 0] →
        r94w^[g * 5] u = ![0, 1, 0, 1, 0] := fun u m hm h => by
      rw [show g * 5 = (g * 5 - m) + m by omega, Function.iterate_add_apply, h,
        Function.iterate_fixed r94_w_still]
    rw [per]
    by_cases c : Even g
    · rw [ite_eq_left c]
      exact ⟨4, 0, ![0, 0, 1, 0, 0], by decide, h5 _ 5 le_rfl r94_w_end⟩
    · rw [ite_eq_right c]
      exact ⟨3, 1, ![1, 1, 1, 1, 1], by decide, h5 _ 4 (by omega) r94_w_end'⟩
  have hjB : l + 1 + (j.val : ℤ) < B - 2 := by
    have := j.isLt
    omega
  have hRt' : R94R t (l + ((5 : ℕ) : ℤ) + 1) := by rw [e6] at hRt ⊢; exact hRt
  obtain ⟨t', g2, s1, s2, s3, s4, s5⟩ : ∃ t', R94G g A B t t' ∧ R94Win t' l u ∧ R94S t' l ∧
      t' (l + ((5 : ℕ) : ℤ) + 1) = 1 ∧ (∀ q, q ≤ l ∨ l + 8 ≤ q → R94S t q → R94S t' q) ∧
      R94R t' (l + ((5 : ℕ) : ℤ) + 1) := by
    obtain ⟨hw', h1', h3'⟩ := r94Win_iterate (by omega) t2 t3 t1 (.inl hRt') g
    have ne : ∀ i : ℤ, i ≠ l + 1 + j.val →
        ((r94F^[g] t).update (l + 1 + j.val) v) i = r94F^[g] t i := fun i hi => by
      rw [Finsupp.coe_update, Function.update_of_ne hi]
    have := j.isLt
    refine ⟨(r94F^[g] t).update (l + 1 + j.val) v, r94G_flip g t (.inl ⟨by omega, hjB⟩),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hjv]
      by_cases c : i = j
      · subst c
        rw [Finsupp.coe_update, Function.update_self, Function.update_self]
      · have c' : i.val ≠ j.val := fun e => c (Fin.ext e)
        rw [ne _ (by omega), Function.update_of_ne c]
        exact hw' i
    · obtain ⟨a, b, c⟩ := r94S_iterate t2 g
      exact ⟨(ne _ (by omega)).trans a, (ne _ (by omega)).trans b, (ne _ (by omega)).trans c⟩
    · rw [ne _ (by omega)]
      exact h1'
    · intro q hq hS
      obtain ⟨a, b, c⟩ := r94S_iterate hS g
      exact ⟨(ne _ (by omega)).trans a, (ne _ (by omega)).trans b, (ne _ (by omega)).trans c⟩
    · obtain ⟨a, b, c⟩ := h3' hRt'
      exact ⟨(ne _ (by omega)).trans a, (ne _ (by omega)).trans b, (ne _ (by omega)).trans c⟩
  have hWt' := r94G_W hWt g2
  -- the wait
  obtain ⟨w5, h15, h35⟩ := r94Win_iterate (by omega) s2 s3 s1 (.inl s5) (g * 5)
  rw [hend] at w5
  set t'' := (r94F^[g])^[5] t' with ht''
  have et : r94F^[g * 5] t' = t'' := by rw [ht'', ← Function.iterate_mul]
  rw [et] at w5 h15 h35
  have g3 : R94G g A B t' t'' := r94G_wait g A B t' 5
  refine ⟨t'', r94G_trans hW g1 (r94G_trans hWt g2 g3), ?_⟩
  have keep : ∀ q, q ≤ l ∨ l + 8 ≤ q → R94S s q → R94S t'' q := fun q hq h => by
    rw [← et]
    exact r94S_iterate (s4 q hq (t4 q (by simpa [add_assoc] using hq) h)) _
  have hRt'' := h35 s5
  rw [e6] at hRt''
  have c0 : t'' (l + 1) = 0 := by simpa using w5 0
  have c1 : t'' (l + 2) = 1 := by
    rw [show l + 2 = l + 1 + 1 by ring]; exact w5 1
  have c2 : t'' (l + 3) = 0 := by
    rw [show l + 3 = l + 1 + 2 by ring]; exact w5 2
  have c3 : t'' (l + 4) = 1 := by
    rw [show l + 4 = l + 1 + 3 by ring]; exact w5 3
  have c4 : t'' (l + 5) = 0 := by
    rw [show l + 5 = l + 1 + 4 by ring]; exact w5 4
  have hl'' : t'' l = 1 := by
    rw [← et]
    exact (r94S_iterate s2 _).2.2
  have hMt : R94T t'' l [false, false, false, false] := by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · change R94S t'' (l + 2)
      exact ⟨by rw [add_sub_cancel_right]; exact hl'',
        by rw [show l + 2 - 1 = l + 1 by ring]; exact c0, c1⟩
    · change R94S t'' (l + 2 + 2)
      rw [show l + 2 + 2 = l + 4 by ring]
      exact ⟨by rw [show l + 4 - 2 = l + 2 by ring]; exact c1,
        by rw [show l + 4 - 1 = l + 3 by ring]; exact c2, c3⟩
    · change R94S t'' (l + 2 + 2 + 2)
      rw [show l + 2 + 2 + 2 = l + 6 by ring]
      exact ⟨by rw [show l + 6 - 2 = l + 4 by ring]; exact c3,
        by rw [show l + 6 - 1 = l + 5 by ring]; exact c4, hRt''.1⟩
    · change R94S t'' (l + 2 + 2 + 2 + 2)
      rw [show l + 2 + 2 + 2 + 2 = l + 8 by ring]
      exact ⟨by rw [show l + 8 - 2 = l + 6 by ring]; exact hRt''.1,
        by rw [show l + 8 - 1 = l + 6 + 1 by ring]; exact hRt''.2.1,
        by rw [show l + 8 = l + 6 + 2 by ring]; exact hRt''.2.2⟩
  rw [r94T_append, r94T_append]
  have h8' : r94Sum [false, false, false, false] = 8 := rfl
  refine ⟨⟨?_, hMt⟩, ?_⟩
  · refine r94T_mono (fun q _ a c => keep q (.inl ?_) c) hP
    omega
  · rw [r94Sum_append, h8', ← add_assoc, ← hl]
    refine r94T_mono (fun q a _ c => keep q (.inr ?_) c) hR
    omega

/-! ## All the pieces `101` removed -/

/-- A list of pieces with an even, positive number of `101` splits at its first two. -/
private theorem r94_split (L : List Bool) (h : Even (L.count true)) (hne : L.count true ≠ 0) :
    ∃ (a k : ℕ) (R : List Bool),
      L = List.replicate a false ++ true :: (List.replicate k false ++ true :: R) := by
  have first : ∀ M : List Bool, M.count true ≠ 0 →
      ∃ (a : ℕ) (N : List Bool), M = List.replicate a false ++ true :: N := by
    intro M
    induction M with
    | nil => simp
    | cons b M ih =>
      intro hM
      cases b
      · obtain ⟨a, N, e⟩ := ih (by simpa using hM)
        exact ⟨a + 1, N, by rw [e, List.replicate_succ, List.cons_append]⟩
      · exact ⟨0, M, rfl⟩
  obtain ⟨a, N, e⟩ := first L hne
  have hN : N.count true ≠ 0 := by
    intro c
    rw [e, List.count_append, List.count_cons_self, c, List.count_replicate] at h
    simp at h
  obtain ⟨k, R, e'⟩ := first N hN
  exact ⟨a, k, R, by rw [e, e']⟩

/-- Moving the first `101` to the right until one `01` is left before the second. -/
private theorem r94_approach (g : ℕ) {A B : ℤ} (j : ℕ) :
    ∀ (s : FiniteConfiguration) (c : ℕ) (R : List Bool), R94W A B s →
      R94T s A (List.replicate c false ++ true :: (List.replicate (j + 1) false ++ true :: R)) →
      A + r94Sum (List.replicate c false ++
        true :: (List.replicate (j + 1) false ++ true :: R)) = B →
      ∃ t, R94G g A B s t ∧
        R94T t A (List.replicate (c + j) false ++ [true, false, true] ++ R) ∧
        A + r94Sum (List.replicate (c + j) false ++ [true, false, true] ++ R) = B := by
  induction j with
  | zero =>
    intro s c R _ hT hsum
    refine ⟨s, r94G_refl .., ?_, ?_⟩
    · simpa using hT
    · simpa using hsum
  | succ j ih =>
    intro s c R hW hT hsum
    have e1 : List.replicate c false ++
        true :: (List.replicate (j + 1 + 1) false ++ true :: R)
        = List.replicate c false ++ [true, !true] ++
          (List.replicate (j + 1) false ++ true :: R) := by
      simp [List.replicate_succ]
    have e2 : List.replicate c false ++ [!true, true] ++
          (List.replicate (j + 1) false ++ true :: R)
        = List.replicate (c + 1) false ++
          true :: (List.replicate (j + 1) false ++ true :: R) := by
      rw [List.replicate_succ' (n := c)]
      simp [List.replicate_succ]
    have hs : r94Sum [true, !true] = r94Sum [!true, true] := rfl
    rw [e1] at hT hsum
    obtain ⟨t, g1, ht⟩ := r94_swap g hW (List.replicate c false) _ true hT hsum
    have hsum' : A + r94Sum (List.replicate (c + 1) false ++
        true :: (List.replicate (j + 1) false ++ true :: R)) = B := by
      rw [← e2, r94Sum_append, r94Sum_append, ← hs, ← r94Sum_append, ← r94Sum_append]
      exact hsum
    rw [e2] at ht
    obtain ⟨u, g2, hu, hu'⟩ := ih t (c + 1) R (r94G_W hW g1) ht hsum'
    rw [show c + 1 + j = c + (j + 1) by omega] at hu hu'
    exact ⟨u, r94G_trans hW g1 g2, hu, hu'⟩

/-- All the pieces `101` are removed. -/
private theorem r94_clear (g : ℕ) (hg : 0 < g) {A B : ℤ} (N : ℕ) :
    ∀ (s : FiniteConfiguration) (L : List Bool), L.count true = N → Even N →
      (∃ M, L = false :: M) → R94W A B s → R94T s A L → A + r94Sum L = B →
      ∃ t M, R94G g A B s t ∧ R94T t A M ∧ A + r94Sum M = B ∧ M.count true = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s L hL hN hhead hW hT hsum
    by_cases h0 : N = 0
    · exact ⟨s, L, r94G_refl .., hT, hsum, hL.trans h0⟩
    obtain ⟨a, k, R, e⟩ := r94_split L (hL ▸ hN) (hL ▸ h0)
    have ha : 0 < a := by
      obtain ⟨M, hM⟩ := hhead
      rcases Nat.eq_zero_or_pos a with rfl | h
      · rw [hM] at e
        simp at e
      · exact h
    have hcount : N = R.count true + 2 := by
      rw [← hL, e]
      simp [List.count_replicate]
    obtain ⟨t, c, g1, ht, htsum, hc⟩ : ∃ t c, R94G g A B s t ∧
        R94T t A (List.replicate c false ++ [true, false, true] ++ R) ∧
        A + r94Sum (List.replicate c false ++ [true, false, true] ++ R) = B ∧
        0 < c + 4 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        have e1 : L = List.replicate b false ++ [false, !false] ++ (true :: R) := by
          rw [e, List.replicate_succ']
          simp
        have e2 : List.replicate b false ++ [!false, false] ++ (true :: R)
            = List.replicate b false ++ [true, false, true] ++ R := by simp
        have hs : r94Sum [false, !false] = r94Sum [!false, false] := rfl
        rw [e1] at hT hsum
        obtain ⟨t, g1, ht⟩ := r94_swap g hW (List.replicate b false) _ false hT hsum
        rw [e2] at ht
        refine ⟨t, b, g1, ht, ?_, by omega⟩
        rw [← e2, r94Sum_append, r94Sum_append, ← hs, ← r94Sum_append, ← r94Sum_append]
        exact hsum
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [e] at hT hsum
        obtain ⟨t, g1, ht, htsum⟩ := r94_approach g j s a R hW hT hsum
        exact ⟨t, a + j, g1, ht, htsum, by omega⟩
    have hWt := r94G_W hW g1
    obtain ⟨u, g2, hu⟩ := r94_remove g hg hWt (List.replicate c false) R ht htsum
    have husum : A + r94Sum (List.replicate c false ++ [false, false, false, false] ++ R) = B := by
      have hs : r94Sum [false, false, false, false] = r94Sum [true, false, true] := rfl
      rw [r94Sum_append, r94Sum_append, hs, ← r94Sum_append, ← r94Sum_append]
      exact htsum
    have e3 : List.replicate c false ++ [false, false, false, false] ++ R
        = List.replicate (c + 4) false ++ R := by
      rw [List.replicate_add]
      rfl
    have hcnt : (List.replicate c false ++ [false, false, false, false] ++ R).count true
        = R.count true := by
      simp [List.count_replicate]
    obtain ⟨v, M, g3, hv, hM, hM0⟩ := ih (R.count true) (by omega) u _ hcnt
      (by rw [hcount] at hN; exact (Nat.even_add.1 hN).2 even_two)
      (by
        rw [e3]
        obtain ⟨m, hm⟩ : ∃ m, c + 4 = m + 1 := ⟨c + 3, by omega⟩
        exact ⟨_, by rw [hm, List.replicate_succ, List.cons_append]⟩)
      (r94G_W hWt g2) hu husum
    exact ⟨v, M, r94G_trans hW g1 (r94G_trans hWt g2 g3), hv, hM, hM0⟩

/-! ## The pieces of length two up to the right barrier -/

/-- One block and one flip lengthen the pieces that reach short of the right barrier. -/
private theorem r94_freeze (g : ℕ) {A B : ℤ} :
    ∀ (n : ℕ) (s : FiniteConfiguration) (L : List Bool), (B - (A + r94Sum L)).toNat = n →
      (∃ M, L = false :: M) → R94W A B s → R94T s A L → A + r94Sum L ≤ B →
      ∃ t M, R94G g A B s t ∧ R94T t A M ∧ A + r94Sum M = B ∧ ∃ N, M = false :: N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s L hn hhead hW hT hle
    rcases hle.lt_or_eq with hlt | heq
    swap
    · exact ⟨s, L, r94G_refl .., hT, heq, hhead⟩
    set p := A + r94Sum L with hp
    set t := r94F^[g] s with ht
    have hWt : R94W A B t := r94W_iterate hW g
    have hTt : R94T t A L := r94T_mono (fun q _ _ h => r94S_iterate h g) hT
    have hSp : R94S t p := r94T_end hWt.1 hTt
    have hpA : A ≤ p := by have := r94Sum_nonneg L; omega
    obtain ⟨b2, b1, b0⟩ := hWt.2
    have hp1 : p ≠ B - 1 := by
      intro c
      rw [c] at hSp
      exact zero_ne_one (b1.symm.trans hSp.2.2)
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    -- the flip that completes the next piece
    have step : ∀ (c : ℤ) (v : ZMod 2) (b : Bool),
        ((A < c ∧ c < B - 2) ∨ t c = v) → p < c → c ≤ p + r94Len b → p + r94Len b ≤ B →
        R94S (t.update c v) (p + r94Len b) →
        ∃ u M, R94G g A B s u ∧ R94T u A M ∧ A + r94Sum M = B ∧ ∃ N, M = false :: N := by
      intro c v b hflip hpc hcb hbB hS
      have g1 : R94G g A B s (t.update c v) := r94G_flip g s hflip
      have hsum' : A + r94Sum (L ++ [b]) = p + r94Len b := by
        rw [r94Sum_append, r94Sum_cons, r94Sum_nil, add_zero, ← add_assoc]
      have hlen : 2 ≤ r94Len b := by cases b <;> simp [r94Len]
      have hT' : R94T (t.update c v) A (L ++ [b]) := by
        rw [r94T_append, ← hp]
        refine ⟨r94T_mono (fun q _ hq h => ?_) hTt, hS, trivial⟩
        have ne : ∀ i ≤ q, (t.update c v) i = t i := fun i hi => by
          rw [Finsupp.coe_update, Function.update_of_ne (by omega)]
        exact ⟨(ne _ (by omega)).trans h.1, (ne _ (by omega)).trans h.2.1,
          (ne _ le_rfl).trans h.2.2⟩
      obtain ⟨u, M, g2, hu⟩ := ih (B - (p + r94Len b)).toNat (by omega) (t.update c v) (L ++ [b])
        (by rw [hsum']) (by
          obtain ⟨M, hM⟩ := hhead
          exact ⟨M ++ [b], by rw [hM, List.cons_append]⟩)
        (r94G_W hW g1) hT' (by rw [hsum']; exact hbB)
      exact ⟨u, M, r94G_trans hW g1 g2, hu⟩
    have upd : ∀ (c i : ℤ) (v : ZMod 2), i ≠ c → (t.update c v) i = t i := fun c i v h => by
      rw [Finsupp.coe_update, Function.update_of_ne h]
    have self : ∀ (c : ℤ) (v : ZMod 2), (t.update c v) c = v := fun c v => by
      rw [Finsupp.coe_update, Function.update_self]
    have q1 : p + 2 - 2 = p := by ring
    have q2 : p + 2 - 1 = p + 1 := by ring
    have q3 : p + 3 - 2 = p + 1 := by ring
    have q4 : p + 3 - 1 = p + 2 := by ring
    rcases two (t (p + 2)) with hb | hb
    swap
    · refine step (p + 1) 0 false ?_ (by omega) (by simp [r94Len]) (by simp [r94Len]; omega) ?_
      · by_cases c : p + 1 < B - 2
        · exact .inl ⟨by omega, c⟩
        refine .inr ?_
        have : p + 1 = B - 1 := by
          by_contra ne
          have e : p + 1 = B - 2 := by omega
          rw [show p + 2 = B - 1 by omega, b1] at hb
          exact zero_ne_one hb
        rw [this]
        exact b1
      · change R94S _ (p + 2)
        refine ⟨?_, ?_, ?_⟩
        · rw [q1, upd _ _ _ (by omega)]
          exact hSp.2.2
        · rw [q2, self]
        · rw [upd _ _ _ (by omega)]
          exact hb
    have hp2 : p + 2 ≠ B := by
      intro c
      rw [c, b0] at hb
      exact one_ne_zero hb
    rcases two (t (p + 1)) with ha | ha
    · refine step (p + 2) 1 false (.inl ⟨by omega, ?_⟩) (by omega) (by simp [r94Len])
        (by simp [r94Len]; omega) ?_
      · by_contra c
        have e : p + 2 = B - 2 ∨ p + 2 = B - 1 := by omega
        rcases e with e | e
        · rw [e, b2] at hb
          exact one_ne_zero hb
        · rw [show p + 1 = B - 2 by omega, b2] at ha
          exact one_ne_zero ha
      · change R94S _ (p + 2)
        refine ⟨?_, ?_, ?_⟩
        · rw [q1, upd _ _ _ (by omega)]
          exact hSp.2.2
        · rw [q2, upd _ _ _ (by omega)]
          exact ha
        · rw [self]
    · have hp2' : p ≠ B - 2 := by
        intro c
        rw [show p + 1 = B - 1 by omega, b1] at ha
        exact zero_ne_one ha
      have hp4 : p + 2 ≠ B - 2 := by
        intro c
        rw [c, b2] at hb
        exact one_ne_zero hb
      refine step (p + 3) 1 true ?_ (by omega) (by simp [r94Len]) (by simp [r94Len]; omega) ?_
      · by_cases c : p + 3 < B - 2
        · exact .inl ⟨by omega, c⟩
        refine .inr ?_
        have e : p + 3 = B - 2 ∨ p + 3 = B := by omega
        rcases e with e | e
        · rw [e]; exact b2
        · rw [e]; exact b0
      · change R94S _ (p + 3)
        refine ⟨?_, ?_, ?_⟩
        · rw [q3, upd _ _ _ (by omega)]
          exact ha
        · rw [q4, upd _ _ _ (by omega)]
          exact hb
        · rw [self]

/-! ## Two starts -/

/-- Six blocks with a flip at the cell `-N` after the first and at the cell `N` after the
second. -/
private noncomputable def r94Start (g N : ℕ) (x : FiniteConfiguration) : FiniteConfiguration :=
  (r94F^[g])^[4] ((r94F^[g] ((r94F^[g] x).update (-(N : ℤ)) 1)).update (N : ℤ) 1)

private theorem r94_update_apply (s : FiniteConfiguration) (c i : ℤ) (v : ZMod 2) :
    s.update c v i = if i = c then v else s i := by
  rw [Finsupp.coe_update, Function.update_apply]

private theorem r94_reaches_start (g N : ℕ) (x : FiniteConfiguration) :
    ReachesWithHits (r94F^[g]) x 6 (r94Start g N x) := by
  have flip : ∀ (s : FiniteConfiguration) (c : ℤ),
      ReachesWithHits (r94F^[g]) s 1 ((r94F^[g] s).update c 1) := fun s c => by
    refine ⟨s, rfl, (Finset.card_le_card (t := {c}) fun i hi => ?_).trans (by simp)⟩
    rw [Finset.mem_singleton]
    by_contra ne
    rw [Finsupp.mem_support_iff, sub_apply, r94_update_apply, ite_eq_right ne, sub_self] at hi
    exact hi rfl
  exact reachesWithHits_add_iff (j := 2) (k := 4).2
    ⟨_, reachesWithHits_add_iff (j := 1) (k := 1).2 ⟨_, flip x (-N), flip _ N⟩,
      reachesWithHits_iterate _ _ _⟩

private theorem r94_start_barriers {g M N : ℕ} (hg : 0 < g) (hN : N = M + 6 * g + 10)
    {x : FiniteConfiguration} (hx : ∀ i : ℤ, (M : ℤ) < i ∨ i < -(M : ℤ) → x i = 0) :
    R94W (-(N : ℤ) - 1) ((N : ℤ) - 1) (r94Start g N x) ∧
      R94T (r94Start g N x) (-(N : ℤ) - 1) [false, false] := by
  set x1 := (r94F^[g] x).update (-(N : ℤ)) 1 with hx1
  set x2 := (r94F^[g] x1).update (N : ℤ) 1 with hx2
  have zl : ∀ i : ℤ, i + g ≤ -(M : ℤ) - 1 → r94F^[g] x i = 0 := fun i hi => by
    rw [r94_cone_left (a := x) (b := 0) (h := -(M : ℤ) - 1)
      (fun j hj => hx j (.inr (by omega))) g i hi, r94_iterate_zero]
    rfl
  have zr : ∀ i : ℤ, (M : ℤ) + 1 + g ≤ i → r94F^[g] x i = 0 := fun i hi => by
    rw [r94_cone_right (a := x) (b := 0) (l := (M : ℤ) + 1)
      (fun j hj => hx j (.inl (by omega))) g i hi, r94_iterate_zero]
    rfl
  have x1zr : ∀ i : ℤ, (M : ℤ) + 1 + g ≤ i → x1 i = 0 := fun i hi => by
    rw [hx1, r94_update_apply, ite_eq_right (by omega), zr i hi]
  have z2 : ∀ i : ℤ, (M : ℤ) + 1 + g + g ≤ i → r94F^[g] x1 i = 0 := fun i hi => by
    rw [r94_cone_right (a := x1) (b := 0) (l := (M : ℤ) + 1 + g) x1zr g i hi,
      r94_iterate_zero]
    rfl
  have seed1 : ∀ j : ℤ, -7 ≤ j → j ≤ 7 → x1 (-(N : ℤ) + j) = if j = 0 then 1 else 0 := by
    intro j h1 h2
    rw [hx1, r94_update_apply]
    by_cases c : j = 0
    · rw [ite_eq_left (by omega), ite_eq_left c]
    · rw [ite_eq_right (by omega), ite_eq_right c, zl _ (by omega)]
  have seed2 : ∀ j : ℤ, -7 ≤ j → j ≤ 7 → x2 ((N : ℤ) + j) = if j = 0 then 1 else 0 := by
    intro j h1 h2
    rw [hx2, r94_update_apply]
    by_cases c : j = 0
    · rw [ite_eq_left (by omega), ite_eq_left c]
    · rw [ite_eq_right (by omega), ite_eq_right c, z2 _ (by omega)]
  have e : r94Start g N x = r94F^[g * 4] x2 := by
    rw [r94Start, ← Function.iterate_mul]
  obtain ⟨a1, a2, a3⟩ := r94_seed seed1 (n := g * 4 + g) (by omega)
  obtain ⟨b1, _, _⟩ := r94_seed seed2 (n := g * 4) (by omega)
  have near : ∀ i : ℤ, i ≤ -(N : ℤ) + 3 → r94F^[g * 4] x2 i = r94F^[g * 4 + g] x1 i := by
    intro i hi
    rw [Function.iterate_add_apply]
    refine r94_cone_left (h := (N : ℤ) - 1) (fun j hj => ?_) (g * 4) i (by push_cast; omega)
    rw [hx2, r94_update_apply, ite_eq_right (by omega)]
  have move : ∀ q : ℤ, q ≤ -(N : ℤ) + 3 → R94S (r94F^[g * 4 + g] x1) q →
      R94S (r94F^[g * 4] x2) q := fun q hq h =>
    ⟨(near _ (by omega)).trans h.1, (near _ (by omega)).trans h.2.1, (near _ hq).trans h.2.2⟩
  have s1 := move _ (by omega) a1
  have s2 := move _ (by omega) a2
  have s3 := move _ (by omega) a3
  rw [e]
  refine ⟨⟨s1, b1⟩, ?_, ?_, trivial⟩
  · change R94S _ (-(N : ℤ) - 1 + 2)
    rwa [show -(N : ℤ) - 1 + 2 = -(N : ℤ) + 1 by ring]
  · change R94S _ (-(N : ℤ) - 1 + 2 + 2)
    rwa [show -(N : ℤ) - 1 + 2 + 2 = -(N : ℤ) + 3 by ring]

private theorem r94_start_out {g M N : ℕ} (hN : N = M + 6 * g + 10)
    {x y : FiniteConfiguration}
    (h : ∀ i : ℤ, (M : ℤ) < i ∨ i < -(M : ℤ) → x i = y i) :
    R94Out (-(N : ℤ) - 1) ((N : ℤ) - 1) (r94Start g N x) (r94Start g N y) := by
  have cone : ∀ (a b : FiniteConfiguration) (m n : ℕ),
      (∀ i : ℤ, (m : ℤ) < i ∨ i < -(m : ℤ) → a i = b i) →
      ∀ i : ℤ, ((m + n : ℕ) : ℤ) < i ∨ i < -((m + n : ℕ) : ℤ) → r94F^[n] a i = r94F^[n] b i := by
    intro a b m n hab i hi
    push_cast at hi
    rcases hi with hi | hi
    · exact r94_cone_right (l := (m : ℤ) + 1) (fun j hj => hab j (.inl (by omega))) n i
        (by omega)
    · exact r94_cone_left (h := -(m : ℤ) - 1) (fun j hj => hab j (.inr (by omega))) n i
        (by omega)
  have upd : ∀ (a b : FiniteConfiguration) (m : ℕ) (c : ℤ),
      (∀ i : ℤ, (m : ℤ) < i ∨ i < -(m : ℤ) → a i = b i) →
      ∀ i : ℤ, (m : ℤ) < i ∨ i < -(m : ℤ) → a.update c 1 i = b.update c 1 i := by
    intro a b m c hab i hi
    rw [r94_update_apply, r94_update_apply, hab i hi]
  have h1 := upd _ _ _ (-(N : ℤ)) (cone x y M g h)
  have h2 := upd _ _ _ (N : ℤ) (cone _ _ _ g h1)
  have h3 := cone _ _ _ (g * 4) h2
  intro i hi
  rw [r94Start, r94Start, ← Function.iterate_mul]
  exact h3 i (by push_cast; omega)

private theorem r94Sum_count (L : List Bool) : r94Sum L = 2 * L.length + L.count true := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [r94Sum_cons, ih]
    cases b <;> simp [r94Len] <;> ring

private theorem r94_cells {a b : FiniteConfiguration} (m : ℕ) :
    ∀ A : ℤ, R94T a A (List.replicate m false) → R94T b A (List.replicate m false) →
      ∀ i, A < i → i ≤ A + 2 * m → a i = b i := by
  induction m with
  | zero => intro A _ _ i h1 h2; simp at h2; omega
  | succ m ih =>
    intro A ha hb i h1 h2
    rw [List.replicate_succ] at ha hb
    obtain ⟨⟨_, a1, a0⟩, ha⟩ := ha
    obtain ⟨⟨_, b1, b0⟩, hb⟩ := hb
    change a (A + 2 - 1) = 0 at a1
    change b (A + 2 - 1) = 0 at b1
    change a (A + 2) = 1 at a0
    change b (A + 2) = 1 at b0
    by_cases c : i ≤ A + 2
    · have : i = A + 2 - 1 ∨ i = A + 2 := by omega
      rcases this with rfl | rfl
      · rw [a1, b1]
      · rw [a0, b0]
    · push_cast at h2
      exact ih (A + 2) ha hb i (by omega) (by omega)

/-- From the two barriers a run with flips makes every piece between them `01`. -/
private theorem r94_tile {g N : ℕ} (hg : 0 < g) (hN : 2 ≤ N) {s : FiniteConfiguration}
    (hW : R94W (-(N : ℤ) - 1) ((N : ℤ) - 1) s)
    (hT : R94T s (-(N : ℤ) - 1) [false, false]) :
    ∃ t, R94G g (-(N : ℤ) - 1) ((N : ℤ) - 1) s t ∧
      R94T t (-(N : ℤ) - 1) (List.replicate N false) := by
  have h4 : r94Sum [false, false] = 4 := rfl
  obtain ⟨t, L, g1, h1, hsum, hhead⟩ := r94_freeze g _ s [false, false] rfl ⟨_, rfl⟩ hW hT
    (by rw [h4]; omega)
  have hsc := r94Sum_count L
  have heven : Even (L.count true) := by
    refine ⟨(N : ℕ) - L.length, ?_⟩
    omega
  have hWt := r94G_W hW g1
  obtain ⟨u, M, g2, hu, husum, hM⟩ := r94_clear g hg _ t L rfl heven hhead hWt h1 hsum
  have hrep : M = List.replicate M.length false := by
    refine List.eq_replicate_iff.2 ⟨rfl, fun b hb => ?_⟩
    cases b
    · rfl
    · exact absurd hb (List.count_eq_zero.1 hM)
  have hlen : M.length = N := by
    have := r94Sum_count M
    omega
  rw [hrep, hlen] at hu
  exact ⟨u, r94G_trans hW g1 g2, hu⟩

/-- At every `g > 0`, a flip of at most one cell after every `g`-th step brings any two finite
states of rule `94` to one state ([RuleSpace] §6). -/
theorem exists_reachesWithHits_common_f94 {g : ℕ} (hg : 0 < g) (x y : FiniteConfiguration) :
    ∃ k z, ReachesWithHits ((LocalRule.finRule f94 hq94)^[g]) x k z ∧
      ReachesWithHits ((LocalRule.finRule f94 hq94)^[g]) y k z := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i ∈ x.support ∪ y.support, i.natAbs ≤ M :=
    ⟨(x.support ∪ y.support).sup Int.natAbs, fun i hi => Finset.le_sup hi⟩
  have zero : ∀ w : FiniteConfiguration, w.support ⊆ x.support ∪ y.support →
      ∀ i : ℤ, (M : ℤ) < i ∨ i < -(M : ℤ) → w i = 0 := by
    intro w hw i hi
    by_contra ne
    have := hM i (hw (Finsupp.mem_support_iff.2 ne))
    omega
  have hx := zero x Finset.subset_union_left
  have hy := zero y Finset.subset_union_right
  obtain ⟨N, hN⟩ : ∃ N, N = M + 6 * g + 10 := ⟨_, rfl⟩
  obtain ⟨wx, tx⟩ := r94_start_barriers hg hN hx
  obtain ⟨wy, ty⟩ := r94_start_barriers hg hN hy
  have hxy : R94Out (-(N : ℤ) - 1) ((N : ℤ) - 1) (r94Start g N x) (r94Start g N y) :=
    r94_start_out hN fun i hi => by rw [hx i hi, hy i hi]
  obtain ⟨a, ⟨j, ra, oa⟩, ha⟩ := r94_tile hg (by omega) wx tx
  obtain ⟨b, ⟨k, rb, ob⟩, hb⟩ := r94_tile hg (by omega) wy ty
  have run : ∀ {w s : FiniteConfiguration} {m n : ℕ}, ReachesWithHits (r94F^[g]) w m s →
      ReachesWithHits (r94F^[g]) w (m + n) ((r94F^[g])^[n] s) := fun h =>
    reachesWithHits_add_iff.2 ⟨_, h, reachesWithHits_iterate _ _ _⟩
  have eq : (r94F^[g])^[k] a = (r94F^[g])^[j] b := by
    have hWa := r94W_of_out (r94W_block wx j) oa
    have hWb := r94W_of_out (r94W_block wy k) ob
    have stay : ∀ (c : FiniteConfiguration) (n : ℕ),
        R94T c (-(N : ℤ) - 1) (List.replicate N false) →
        R94T ((r94F^[g])^[n] c) (-(N : ℤ) - 1) (List.replicate N false) := by
      intro c n hc
      refine r94T_mono (fun q _ _ h => ?_) hc
      rw [← Function.iterate_mul]
      exact r94S_iterate h _
    ext i
    by_cases c : i ≤ -(N : ℤ) - 1 ∨ (N : ℤ) - 1 - 2 ≤ i
    · have out : ∀ (u v : FiniteConfiguration) (n : ℕ), R94W (-(N : ℤ) - 1) ((N : ℤ) - 1) u →
          R94W (-(N : ℤ) - 1) ((N : ℤ) - 1) v → R94Out (-(N : ℤ) - 1) ((N : ℤ) - 1) u v →
          R94Out (-(N : ℤ) - 1) ((N : ℤ) - 1) ((r94F^[g])^[n] u) ((r94F^[g])^[n] v) := by
        intro u v n hu hv huv
        rw [← Function.iterate_mul]
        exact r94Out_iterate hu hv huv _
      rw [out _ _ k hWa (r94W_block wx j) oa i c, out _ _ j hWb (r94W_block wy k) ob i c,
        ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j k]
      exact out _ _ _ wx wy hxy i c
    · exact r94_cells N _ (stay a k ha) (stay b j hb) i (by omega) (by omega)
  refine ⟨6 + (j + k), (r94F^[g])^[k] a, ?_, ?_⟩
  · have := run (n := k) ((reachesWithHits_add_iff (j := 6) (k := j)).2
      ⟨_, r94_reaches_start g N x, ra⟩)
    rwa [add_assoc] at this
  · have := run (n := j) ((reachesWithHits_add_iff (j := 6) (k := k)).2
      ⟨_, r94_reaches_start g N y, rb⟩)
    rw [add_assoc, add_comm k j] at this
    rw [eq]
    exact this

end ECA

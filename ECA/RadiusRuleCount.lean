module

public import ECA.RadiusRule
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination

/-!
# How many local rules of radius `r` move both ends out ([RuleSpace] §3 Proposition 3.9)

Among the quiescent local rules of radius `r` over `q` states, the fraction whose ends move out
(`RadiusRule.EndsMoveOut`) is exactly `(1 - p_r) ^ (2 (q - 1))`, where `p_r = stallProb q r`
is the probability that a given root has an open path of `r` words, in site percolation on the
`q`-ary tree at the parameter `1 / q`. Indeed the windows read by the stall conditions form
`2 (q - 1)` pairwise disjoint families, one for each side and each nonzero first letter, each
indexed by the words of length less than `r`.

Since `p_r ≤ 2 / ((r + 1) (q - 1) + 2)`, the fraction is at least `1 - 4 / (r + 1)`, so the
fraction of quiescent rules with a finite configuration of unbounded support diameter tends to
one as the radius grows.

## Main results

* `RadiusRule.card_quiescent`: there are `q ^ (q ^ (2 r + 1) - 1)` quiescent rules.
* `RadiusRule.card_endsMoveOut`: the exact count of the rules whose ends move out.
* `stallProb_le`: the bound on the survival probability.
* `RadiusRule.one_sub_le_fraction_endsMoveOut`, `RadiusRule.one_sub_le_growingFraction`: the
  lower bound `1 - 4 / (r + 1)`.
* `RadiusRule.tendsto_growingFraction`: the growing fraction tends to `1`.
-/

@[expose] public section

namespace ECA

/-- The probability that a given root has an open path of `n` words: the survival to `n`
generations in site percolation on the `q`-ary tree at the parameter `1 / q`. -/
def stallProb (q : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (1 - (1 - stallProb q n) ^ q) / q

universe u

variable {α : Type u} {r : ℕ}

/-! ## Words, open paths and their count -/

/-- The words over `α` of length less than `n`, as a tree: the empty word, or a first letter and a
word of length less than `n - 1`. -/
private def Word (α : Type u) : ℕ → Type u
  | 0 => PEmpty
  | n + 1 => Option (α × Word α n)

private instance Word.finite [Finite α] : ∀ n, Finite (Word α n)
  | 0 => inferInstanceAs (Finite PEmpty)
  | n + 1 =>
    haveI := Word.finite n
    inferInstanceAs (Finite (Option (α × Word α n)))

private def Word.toList : ∀ {n : ℕ}, Word α n → List α
  | 0, w => nomatch (w : PEmpty)
  | _ + 1, none => []
  | _ + 1, some (b, w) => b :: Word.toList w

private theorem Word.length_toList_lt : ∀ {n : ℕ} (w : Word α n), w.toList.length < n
  | 0, w => nomatch (w : PEmpty)
  | _ + 1, none => Nat.succ_pos _
  | _ + 1, some (_, w) => Nat.succ_lt_succ (Word.length_toList_lt w)

private theorem Word.toList_injective :
    ∀ {n : ℕ}, Function.Injective (Word.toList : Word α n → List α)
  | 0, w, _, _ => nomatch (w : PEmpty)
  | _ + 1, none, none, _ => rfl
  | _ + 1, none, some (_, _), h => by simp [Word.toList] at h
  | _ + 1, some (_, _), none, h => by simp [Word.toList] at h
  | _ + 1, some (b, w), some (c, v), h => by
    simp only [Word.toList, List.cons.injEq] at h
    rw [h.1, Word.toList_injective h.2]

/-- There is an open path of `n` words: a word of length `n - 1` all of whose prefixes are
labelled `0`. -/
private def OpenPath [Zero α] : ∀ n : ℕ, (Word α n → α) → Prop
  | 0, _ => True
  | n + 1, L => L none = 0 ∧ ∃ b : α, OpenPath n (fun w => L (some (b, w)))

private theorem openPath_iff [Zero α] (n : ℕ) (G : List α → α) :
    OpenPath n (fun w => G w.toList) ↔
      ∃ v : ℕ → α, ∀ i < n, G ((List.range i).map v) = 0 := by
  induction n generalizing G with
  | zero => simp [OpenPath]
  | succ n ih =>
    have hr : ∀ (v : ℕ → α) (i : ℕ),
        (List.range (i + 1)).map v = v 0 :: (List.range i).map (fun k => v (k + 1)) := by
      intro v i
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    change (G [] = 0 ∧ ∃ b, OpenPath n (fun w => G (b :: w.toList))) ↔ _
    constructor
    · rintro ⟨h0, b, hb⟩
      obtain ⟨v, hv⟩ := (ih (fun l => G (b :: l))).mp hb
      refine ⟨fun k => Nat.casesOn k b v, fun i hi => ?_⟩
      cases i with
      | zero => exact h0
      | succ i =>
        rw [hr]
        exact hv i (by omega)
    · rintro ⟨v, hv⟩
      refine ⟨hv 0 (Nat.succ_pos n), v 0, (ih (fun l => G (v 0 :: l))).mpr
        ⟨fun k => v (k + 1), fun i hi => ?_⟩⟩
      have := hv (i + 1) (by omega)
      rwa [hr] at this

/-- A labelling of the words of length less than `n + 1` is a label for the empty word and, for
each letter, a labelling of the words of length less than `n`. -/
private def splitLabels (α : Type*) (n : ℕ) :
    (Word α (n + 1) → α) ≃ α × (α → Word α n → α) where
  toFun L := (L none, fun b w => L (some (b, w)))
  invFun p w := Option.elim (α := α × Word α n) w p.1 fun x => p.2 x.1 x.2
  left_inv L := by
    funext w
    cases w <;> rfl
  right_inv _ := rfl

private theorem card_labels [Finite α] (n : ℕ) :
    Nat.card (Word α (n + 1) → α) = Nat.card α * Nat.card (Word α n → α) ^ Nat.card α := by
  rw [Nat.card_congr (splitLabels α n), Nat.card_prod, Nat.card_fun (α := α)]

private theorem card_not_openPath_succ [Finite α] [Zero α] (n : ℕ) :
    (Nat.card {L : Word α (n + 1) → α // ¬ OpenPath (n + 1) L} : ℚ)
      = Nat.card (Word α (n + 1) → α)
        - ((Nat.card (Word α n → α) : ℚ) ^ Nat.card α
          - (Nat.card {L : Word α n → α // ¬ OpenPath n L} : ℚ) ^ Nat.card α) := by
  classical
  have hcompl : ∀ {β : Type _} [Finite β] (p : β → Prop),
      (Nat.card {x // ¬ p x} : ℚ) = Nat.card β - Nat.card {x // p x} := by
    intro β _ p
    have h : Nat.card {x // p x} + Nat.card {x // ¬ p x} = Nat.card β := by
      rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl p)]
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast h
  have hopen : Nat.card {L : Word α (n + 1) → α // OpenPath (n + 1) L}
      = Nat.card {g : α → Word α n → α // ¬ ∀ b, ¬ OpenPath n (g b)} := by
    refine Nat.card_congr
      { toFun := fun L => ⟨fun b w => L.val (some (b, w)), by
          rw [not_forall_not]
          exact L.property.2⟩
        invFun := fun g => ⟨(splitLabels α n).symm (0, g.val), rfl, by
          have := g.property
          rw [not_forall_not] at this
          exact this⟩
        left_inv := fun L => by
          apply Subtype.ext
          funext w
          rcases (w : Option (α × Word α n)) with _ | ⟨b, w⟩
          · exact L.property.1.symm
          · rfl
        right_inv := fun g => rfl }
  have hall : Nat.card {g : α → Word α n → α // ∀ b, ¬ OpenPath n (g b)}
      = Nat.card {L : Word α n → α // ¬ OpenPath n L} ^ Nat.card α := by
    rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun _ L => ¬ OpenPath n L)), Nat.card_fun]
  rw [hcompl, hopen, hcompl (β := α → Word α n → α), hall, Nat.card_fun (α := α)]
  push_cast
  ring

/-- The labellings with no open path of `n` words are the fraction `1 - stallProb q n` of all. -/
private theorem card_not_openPath [Finite α] [Zero α] (n : ℕ) :
    (Nat.card {L : Word α n → α // ¬ OpenPath n L} : ℚ)
      = Nat.card (Word α n → α) * (1 - stallProb (Nat.card α) n) := by
  induction n with
  | zero =>
    have : IsEmpty {L : Word α 0 → α // ¬ OpenPath 0 L} := ⟨fun L => L.property trivial⟩
    simp [stallProb]
  | succ n ih =>
    have hq : (Nat.card α : ℚ) ≠ 0 := by
      have : Nonempty α := ⟨0⟩
      exact_mod_cast Nat.card_pos.ne'
    rw [card_not_openPath_succ, ih, card_labels, mul_pow, stallProb]
    push_cast
    field_simp

/-! ## The windows -/

/-- The word beginning with `a` and continuing with `l`, padded by `0`. -/
private def wordFun [Zero α] (a : α) (l : List α) : ℕ → α := fun k => (a :: l).getD k 0

/-- The window of one side (`false` the left, `true` the right) read for the word `a :: l`. -/
private def sideWindow [Zero α] (r : ℕ) (side : Bool) (a : α) (l : List α) :
    Fin (2 * r + 1) → α :=
  cond side (rightWindow r (wordFun a l) l.length) (leftWindow r (wordFun a l) l.length)

private theorem sideWindow_false_apply [Zero α] {a : α} {l : List α} (j : Fin (2 * r + 1))
    (hj : 2 * r - l.length ≤ (j : ℕ)) :
    sideWindow r false a l j = wordFun a l (j - (2 * r - l.length)) := ite_eq_left hj

private theorem sideWindow_false_apply_lt [Zero α] {a : α} {l : List α} (j : Fin (2 * r + 1))
    (hj : (j : ℕ) < 2 * r - l.length) : sideWindow r false a l j = 0 :=
  ite_eq_right (by omega)

private theorem sideWindow_true_apply [Zero α] {a : α} {l : List α} (j : Fin (2 * r + 1))
    (hj : (j : ℕ) ≤ l.length) : sideWindow r true a l j = wordFun a l (l.length - j) :=
  ite_eq_left hj

private theorem sideWindow_true_apply_gt [Zero α] {a : α} {l : List α} (j : Fin (2 * r + 1))
    (hj : l.length < (j : ℕ)) : sideWindow r true a l j = 0 :=
  ite_eq_right (by omega)

private theorem sideWindow_ne_zero [Zero α] (side : Bool) {a : α} (ha : a ≠ 0) {l : List α}
    (hl : l.length < r) : sideWindow r side a l ≠ fun _ => 0 := by
  intro h
  cases side with
  | false =>
    have := congrFun h ⟨2 * r - l.length, by omega⟩
    rw [sideWindow_false_apply _ le_rfl] at this
    exact ha (by simpa [wordFun] using this)
  | true =>
    have := congrFun h ⟨l.length, by omega⟩
    rw [sideWindow_true_apply _ le_rfl, Nat.sub_self] at this
    exact ha (by simpa [wordFun] using this)

private theorem eq_of_wordFun_eq [Zero α] {a b : α} {l m : List α} (hlen : l.length = m.length)
    (h : ∀ k ≤ l.length, wordFun a l k = wordFun b m k) : a = b ∧ l = m := by
  have : a :: l = b :: m := by
    refine List.ext_getElem (by simp [hlen]) fun k hk hk' => ?_
    have := h k (by simpa using Nat.le_of_lt_succ hk)
    simpa only [wordFun, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] using this
  simpa using this

private theorem sideWindow_injective [Zero α] {s t : Bool} {a b : α} {l m : List α}
    (ha : a ≠ 0) (hb : b ≠ 0) (hl : l.length < r) (hm : m.length < r)
    (h : sideWindow r s a l = sideWindow r t b m) : s = t ∧ a = b ∧ l = m := by
  have key : ∀ {a b : α} {l m : List α}, a ≠ 0 → l.length < r → m.length < r →
      sideWindow r false a l ≠ sideWindow r true b m := by
    intro a b l m ha hl hm h
    have := congrFun h ⟨2 * r - l.length, by omega⟩
    rw [sideWindow_false_apply _ le_rfl,
      sideWindow_true_apply_gt _ (show m.length < 2 * r - l.length by omega), Nat.sub_self] at this
    exact ha (by simpa [wordFun] using this)
  cases s <;> cases t
  · have hlen : l.length = m.length := by
      rcases lt_trichotomy l.length m.length with hc | hc | hc
      · have := congrFun h ⟨2 * r - m.length, by omega⟩
        rw [sideWindow_false_apply_lt _ (show 2 * r - m.length < 2 * r - l.length by omega),
          sideWindow_false_apply _ le_rfl, Nat.sub_self] at this
        exact absurd (by simpa [wordFun] using this.symm) hb
      · exact hc
      · have := congrFun h ⟨2 * r - l.length, by omega⟩
        rw [sideWindow_false_apply_lt (l := m) _
            (show 2 * r - l.length < 2 * r - m.length by omega),
          sideWindow_false_apply _ le_rfl, Nat.sub_self] at this
        exact absurd (by simpa [wordFun] using this) ha
    refine ⟨rfl, eq_of_wordFun_eq hlen fun k hk => ?_⟩
    have := congrFun h ⟨2 * r - l.length + k, by omega⟩
    rw [sideWindow_false_apply _ (show 2 * r - l.length ≤ 2 * r - l.length + k by omega),
      sideWindow_false_apply _ (show 2 * r - m.length ≤ 2 * r - l.length + k by omega)] at this
    simpa only [← hlen, Nat.add_sub_cancel_left] using this
  · exact absurd h (key ha hl hm)
  · exact absurd h.symm (key hb hm hl)
  · have hlen : l.length = m.length := by
      rcases lt_trichotomy l.length m.length with hc | hc | hc
      · have := congrFun h ⟨m.length, by omega⟩
        rw [sideWindow_true_apply_gt _ (show l.length < m.length from hc),
          sideWindow_true_apply _ le_rfl, Nat.sub_self] at this
        exact absurd (by simpa [wordFun] using this.symm) hb
      · exact hc
      · have := congrFun h ⟨l.length, by omega⟩
        rw [sideWindow_true_apply_gt (l := m) _ (show m.length < l.length from hc),
          sideWindow_true_apply _ le_rfl, Nat.sub_self] at this
        exact absurd (by simpa [wordFun] using this) ha
    refine ⟨rfl, eq_of_wordFun_eq hlen fun k hk => ?_⟩
    have := congrFun h ⟨l.length - k, by omega⟩
    rw [sideWindow_true_apply _ (show l.length - k ≤ l.length by omega),
      sideWindow_true_apply _ (show l.length - k ≤ m.length by omega)] at this
    simpa only [← hlen, Nat.sub_sub_self hk] using this

/-- A stall of one side is an open path for the labels `f` puts on the windows of some root. -/
private theorem stalls_iff_openPath [Zero α] (f : RadiusRule r α) (side : Bool) :
    (∃ u : ℕ → α, u 0 ≠ 0 ∧
        ∀ i < r, f (cond side (rightWindow r u i) (leftWindow r u i)) = 0) ↔
      ∃ a : {a : α // a ≠ 0},
        OpenPath r (fun w : Word α r => f (sideWindow r side a.val w.toList)) := by
  have hwin : ∀ (u : ℕ → α) (i : ℕ), i < r →
      sideWindow r side (u 0) ((List.range i).map (fun k => u (k + 1)))
        = cond side (rightWindow r u i) (leftWindow r u i) := by
    intro u i hi
    have hlen : ((List.range i).map (fun k => u (k + 1))).length = i := by simp
    have hw : ∀ k ≤ i, wordFun (u 0) ((List.range i).map (fun k => u (k + 1))) k = u k := by
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        have hk' : k < ((List.range i).map (fun k => u (k + 1))).length := by omega
        change ((List.range i).map (fun k => u (k + 1))).getD k 0 = u (k + 1)
        rw [List.getD_eq_getElem _ _ hk']
        simp
    unfold sideWindow
    rw [hlen]
    cases side with
    | false =>
      funext j
      have := j.isLt
      change (if 2 * r - i ≤ (j : ℕ) then _ else _) = (if 2 * r - i ≤ (j : ℕ) then _ else _)
      split_ifs
      · exact hw _ (by omega)
      · rfl
    | true =>
      funext j
      change (if (j : ℕ) ≤ i then _ else _) = (if (j : ℕ) ≤ i then _ else _)
      split_ifs
      · exact hw _ (by omega)
      · rfl
  constructor
  · rintro ⟨u, hu0, hu⟩
    refine ⟨⟨u 0, hu0⟩, (openPath_iff r (fun l => f (sideWindow r side (u 0) l))).mpr
      ⟨fun k => u (k + 1), fun i hi => ?_⟩⟩
    rw [hwin u i hi]
    exact hu i hi
  · rintro ⟨a, ha⟩
    obtain ⟨v, hv⟩ := (openPath_iff r (fun l => f (sideWindow r side a.val l))).mp ha
    refine ⟨fun k => Nat.casesOn k a.val v, a.property, fun i hi => ?_⟩
    rw [← hwin _ i hi]
    exact hv i hi

/-! ## The count -/

/-- The number of functions on `W` whose restriction along an injection `e` satisfies `P`. -/
private theorem card_restrict_mul {N W β : Type*} [Finite N] [Finite W] [Finite β] {e : N → W}
    (he : Function.Injective e) (P : (N → β) → Prop) :
    Nat.card {f : W → β // P (f ∘ e)} * Nat.card β ^ Nat.card N
      = Nat.card {g : N → β // P g} * Nat.card β ^ Nat.card W := by
  classical
  let E : W ≃ N ⊕ {w // w ∉ Set.range e} :=
    ((Equiv.sumCompl (· ∈ Set.range e)).symm).trans
      (Equiv.sumCongr (Equiv.ofInjective e he).symm (Equiv.refl _))
  have hE : ∀ n, E.symm (Sum.inl n) = e n := fun n => rfl
  let F : (W → β) ≃ (N → β) × ({w // w ∉ Set.range e} → β) :=
    (Equiv.arrowCongr E (Equiv.refl β)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hF : ∀ f : W → β, (F f).1 = f ∘ e := fun f => funext fun n => congrArg f (hE n)
  have h1 : Nat.card {f : W → β // P (f ∘ e)}
      = Nat.card {g : N → β // P g} * Nat.card ({w // w ∉ Set.range e} → β) := by
    rw [← Nat.card_prod]
    refine Nat.card_congr ((F.subtypeEquiv (q := fun x => P x.1) fun f => ?_).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := P)))
    rw [hF]
  have h2 : Nat.card W = Nat.card N + Nat.card {w // w ∉ Set.range e} := by
    rw [Nat.card_congr E, Nat.card_sum]
  rw [h1, Nat.card_fun, h2, pow_add]
  ring

/-- **The number of quiescent rules** of radius `r` over `q` states is `q ^ (q ^ (2 r + 1) - 1)`. -/
theorem RadiusRule.card_quiescent [Fintype α] [Zero α] :
    Nat.card {f : RadiusRule r α // f.Quiescent}
      = Fintype.card α ^ (Fintype.card α ^ (2 * r + 1) - 1) := by
  classical
  have h := card_restrict_mul (e := fun _ : Unit => (fun _ => 0 : Fin (2 * r + 1) → α))
    (fun _ _ _ => rfl) (fun g : Unit → α => g () = 0)
  have h1 : Nat.card {g : Unit → α // g () = 0} = 1 := by
    have : Unique {g : Unit → α // g () = 0} :=
      { default := ⟨fun _ => 0, rfl⟩
        uniq := fun g => Subtype.ext (funext fun _ => g.property) }
    exact Nat.card_unique
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨0⟩
  have hW : Nat.card (Fin (2 * r + 1) → α) = Fintype.card α ^ (2 * r + 1) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := α), Nat.card_fin]
  rw [h1, hW, show Nat.card Unit = 1 from Nat.card_unique, pow_one, one_mul,
    Nat.card_eq_fintype_card (α := α)] at h
  refine Nat.eq_of_mul_eq_mul_right hpos (h.trans ?_)
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hpos)]

/-- **The number of rules whose ends move out** is the number of quiescent rules times
`(1 - stallProb q r) ^ (2 (q - 1))`. -/
theorem RadiusRule.card_endsMoveOut [Fintype α] [Zero α] :
    (Nat.card {f : RadiusRule r α // ∃ hf : f.Quiescent, f.EndsMoveOut hf} : ℚ)
      = Nat.card {f : RadiusRule r α // f.Quiescent}
        * (1 - stallProb (Fintype.card α) r) ^ (2 * (Fintype.card α - 1)) := by
  classical
  -- the roots: a side and a nonzero first letter
  set K := Bool × {a : α // a ≠ 0} with hK
  -- the windows the event reads: the zero window, and one for each root and word
  let e : Option (K × Word α r) → (Fin (2 * r + 1) → α) := fun x =>
    x.elim (fun _ => 0) fun k => sideWindow r k.fst.fst k.fst.snd.val k.snd.toList
  have he : Function.Injective e := by
    rintro (_ | ⟨⟨s, a⟩, w⟩) (_ | ⟨⟨t, b⟩, v⟩) h
    · rfl
    · exact absurd h.symm (sideWindow_ne_zero t b.property v.length_toList_lt)
    · exact absurd h (sideWindow_ne_zero s a.property w.length_toList_lt)
    · obtain ⟨hs, hab, hl⟩ := sideWindow_injective a.property b.property w.length_toList_lt
        v.length_toList_lt h
      obtain rfl := hs
      obtain rfl := Subtype.ext hab
      obtain rfl := Word.toList_injective hl
      rfl
  let P : (Option (K × Word α r) → α) → Prop := fun g =>
    g none = 0 ∧ ∀ k : K, ¬ OpenPath r (fun w => g (some (k, w)))
  have hP : ∀ f : RadiusRule r α,
      (∃ hf : f.Quiescent, f.EndsMoveOut hf) ↔ P (f ∘ e) := by
    intro f
    have hstall : (¬ f.LeftStalls ∧ ¬ f.RightStalls) ↔
        ∀ k : K, ¬ OpenPath r (fun w => f (sideWindow r k.fst k.snd.val w.toList)) := by
      have hL : f.LeftStalls ↔ _ := stalls_iff_openPath f false
      have hR : f.RightStalls ↔ _ := stalls_iff_openPath f true
      rw [hL, hR, not_exists, not_exists]
      exact ⟨fun h k => Bool.casesOn (motive := fun s =>
          ¬ OpenPath r (fun w => f (sideWindow r s k.snd.val w.toList)))
          k.fst (h.1 k.snd) (h.2 k.snd),
        fun h => ⟨fun a => h (false, a), fun a => h (true, a)⟩⟩
    constructor
    · rintro ⟨hf, h⟩
      exact ⟨hf, hstall.mp ((RadiusRule.endsMoveOut_iff hf).mp h)⟩
    · rintro ⟨hf, h⟩
      exact ⟨hf, (RadiusRule.endsMoveOut_iff (f := f) hf).mpr (hstall.mpr h)⟩
  have hmain := card_restrict_mul he P
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hP)] at hmain
  -- the labellings of the windows read
  have hg : Nat.card {g : Option (K × Word α r) → α // P g}
      = Nat.card {L : Word α r → α // ¬ OpenPath r L} ^ Nat.card K := by
    rw [← Nat.card_fun]
    refine Nat.card_congr
      { toFun := fun g k => ⟨fun w => g.val (some (k, w)), g.property.2 k⟩
        invFun := fun h => ⟨fun x => x.elim 0 fun k => (h k.fst).val k.snd, rfl,
          fun k => (h k).property⟩
        left_inv := fun g => by
          apply Subtype.ext
          funext x
          cases x with
          | none => exact g.property.1.symm
          | some k => rfl
        right_inv := fun h => rfl }
  have hN : Nat.card (Option (K × Word α r)) = Nat.card K * Nat.card (Word α r) + 1 := by
    rw [Finite.card_option, Nat.card_prod]
  have hKc : Nat.card K = 2 * (Fintype.card α - 1) := by
    have h2 : Nat.card {a : α // a ≠ 0} = Fintype.card α - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [hK, Nat.card_prod, h2, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨0⟩
  have hW : Nat.card (Fin (2 * r + 1) → α)
      = (Fintype.card α ^ (2 * r + 1) - 1) + 1 := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := α), Nat.card_fin,
      Nat.sub_add_cancel (Nat.one_le_pow _ _ hpos)]
  rw [hg, hN, hW, Nat.card_eq_fintype_card (α := α)] at hmain
  have hq := congrArg (Nat.cast : ℕ → ℚ) hmain
  push_cast at hq
  rw [card_not_openPath, mul_pow, Nat.card_fun, Nat.card_eq_fintype_card (α := α)] at hq
  rw [RadiusRule.card_quiescent, ← hKc]
  have hq0 : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine mul_right_cancel₀ (pow_ne_zero (Nat.card K * Nat.card (Word α r) + 1) hq0) (hq.trans ?_)
  push_cast
  ring

/-! ## The bound and the limit -/

private theorem one_add_mul_pow_succ {x : ℚ} (hx : 0 ≤ x) (n : ℕ) :
    ((n : ℚ) + 1) * x ^ n ≤ 1 + n * x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ ((n : ℚ) + 1) * x ^ n * (x - 1) ^ 2 := by positivity
    push_cast
    linear_combination ih + h

private theorem two_mul_geom_sum_le {x : ℚ} (hx : 0 ≤ x) (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, x ^ j ≤ (n + 1) + (n - 1) * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := one_add_mul_pow_succ hx n
    push_cast
    linear_combination ih + this

private theorem stallProb_pos_le_one {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    0 < stallProb q n ∧ stallProb q n ≤ 1 := by
  induction n with
  | zero => simp [stallProb]
  | succ n ih =>
    have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
    have h0 : 0 ≤ 1 - stallProb q n := by linarith [ih.2]
    have h1 : (1 - stallProb q n) ^ q < 1 :=
      pow_lt_one₀ h0 (by linarith [ih.1]) (by omega)
    have h2 : 0 ≤ (1 - stallProb q n) ^ q := pow_nonneg h0 q
    rw [stallProb]
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith

/-- **The survival probability is at most** `2 / ((n + 1) (q - 1) + 2)`, with equality at
`n = 1`. -/
theorem stallProb_le {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    stallProb q n ≤ 2 / (((n : ℚ) + 1) * ((q : ℚ) - 1) + 2) := by
  have hq' : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℚ) ≤ (q : ℚ) - 1 := by linarith
  induction n, hn using Nat.le_induction with
  | base =>
    have : stallProb q 1 = 1 / q := by
      simp [stallProb, zero_pow (show q ≠ 0 by omega)]
    rw [this, show (((1 : ℕ) : ℚ) + 1) * ((q : ℚ) - 1) + 2 = 2 * q by push_cast; ring,
      div_mul_cancel_left₀ two_ne_zero, one_div]
  | succ n _ ih =>
    obtain ⟨hp, hp1⟩ := stallProb_pos_le_one hq n
    have hp' := (stallProb_pos_le_one hq (n + 1)).1
    set p := stallProb q n with hpdef
    set d : ℚ := ((n : ℚ) + 1) * ((q : ℚ) - 1) + 2 with hd
    have hd0 : 0 < d := by positivity
    have hpd : p * d ≤ 2 := (le_div_iff₀ hd0).mp ih
    have hd' : (((n + 1 : ℕ) : ℚ) + 1) * ((q : ℚ) - 1) + 2 = d + (q - 1) := by
      rw [hd]; push_cast; ring
    rw [hd', le_div_iff₀ (by linarith)]
    set p' := stallProb q (n + 1) with hp'def
    have hstep : p' * q = 1 - (1 - p) ^ q := by
      rw [hp'def, stallProb, div_mul_cancel₀ _ (by positivity)]
    have hsum := two_mul_geom_sum_le (x := 1 - p) (by linarith) q
    have hgeom := geom_sum_mul_neg (1 - p) q
    rw [sub_sub_cancel] at hgeom
    have hkey : p' * (2 + (q - 1) * p) ≤ 2 * p := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℚ) < q by positivity)
      have h1 : p' * (2 + (q - 1) * p) * q
          = p * (2 * ∑ j ∈ Finset.range q, (1 - p) ^ j + (q - 1) * (1 - (1 - p) ^ q)) := by
        rw [mul_right_comm, hstep, ← hgeom]
        ring
      rw [h1, show 2 * p * (q : ℚ) = p * (2 * q) by ring]
      exact mul_le_mul_of_nonneg_left (by linear_combination hsum) hp.le
    have h2 : p' * (d + (q - 1)) * (2 + (q - 1) * p) ≤ 2 * (2 + (q - 1) * p) := by
      have h3 : p * (d + (q - 1)) ≤ 2 + (q - 1) * p := by linear_combination hpd
      have h4 := mul_le_mul_of_nonneg_right hkey (show 0 ≤ d + ((q : ℚ) - 1) by linarith)
      linear_combination h4 + 2 * h3
    exact le_of_mul_le_mul_right h2 (by have := mul_nonneg hq1 hp.le; linarith)

/-- **At least the fraction `1 - 4 / (r + 1)`** of the quiescent rules of radius `r` move both
ends out. -/
theorem RadiusRule.one_sub_le_fraction_endsMoveOut [Finite α] [Zero α] :
    1 - 4 / ((r : ℚ) + 1)
      ≤ (Nat.card {f : RadiusRule r α // ∃ hf : f.Quiescent, f.EndsMoveOut hf} : ℚ)
        / Nat.card {f : RadiusRule r α // f.Quiescent} := by
  cases nonempty_fintype α
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨0⟩
  have hc : (Nat.card {f : RadiusRule r α // f.Quiescent} : ℚ) ≠ 0 := by
    rw [RadiusRule.card_quiescent]
    exact_mod_cast (pow_pos hpos _).ne'
  rw [RadiusRule.card_endsMoveOut, mul_div_cancel_left₀ _ hc]
  obtain ⟨hp, hp1⟩ := stallProb_pos_le_one (q := Fintype.card α) hpos r
  rcases Nat.eq_zero_or_pos r with h0 | hr
  · have : (0 : ℚ) ≤ (1 - stallProb (Fintype.card α) r) ^ (2 * (Fintype.card α - 1)) :=
      pow_nonneg (by linarith) _
    subst h0
    norm_num at this ⊢
    linarith
  have hle := stallProb_le (q := Fintype.card α) hpos hr
  set p := stallProb (Fintype.card α) r
  set m : ℚ := (Fintype.card α : ℚ) - 1 with hm
  have hm0 : 0 ≤ m := by
    have : (1 : ℚ) ≤ Fintype.card α := by exact_mod_cast hpos
    linarith
  have hcast : ((2 * (Fintype.card α - 1) : ℕ) : ℚ) = 2 * m := by
    rw [hm]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hpos.ne')]
    ring
  have hbern := one_add_mul_sub_le_pow (a := 1 - p) (by linarith) (2 * (Fintype.card α - 1))
  rw [hcast] at hbern
  refine le_trans ?_ hbern
  have hmp : 2 * m * p ≤ 4 / ((r : ℚ) + 1) := by
    have hd : 0 < ((r : ℚ) + 1) * m + 2 := by positivity
    have hpd : p * (((r : ℚ) + 1) * m + 2) ≤ 2 := (le_div_iff₀ hd).mp hle
    rw [le_div_iff₀ (by positivity)]
    linear_combination 2 * hpd + 4 * hp.le
  linear_combination hmp

/-- The fraction, among the quiescent rules of radius `r`, of those having a finite configuration
of unbounded support diameter. -/
noncomputable def RadiusRule.growingFraction (r : ℕ) (α : Type*) [Zero α] : ℚ :=
  (Nat.card {f : RadiusRule r α //
      ∃ hf : f.Quiescent, (Nonautonomous.GrowingPart (f.finMap hf) supportDiam).Nonempty} : ℚ)
    / Nat.card {f : RadiusRule r α // f.Quiescent}

/-- **At least the fraction `1 - 4 / (r + 1)`** of the quiescent rules of radius `r` have a finite
configuration of unbounded support diameter. -/
theorem RadiusRule.one_sub_le_growingFraction [Finite α] [Zero α] [Nontrivial α] :
    1 - 4 / ((r : ℚ) + 1) ≤ RadiusRule.growingFraction r α := by
  refine (RadiusRule.one_sub_le_fraction_endsMoveOut (r := r) (α := α)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  obtain ⟨a, ha⟩ := exists_ne (0 : α)
  have hsub : ∀ f : RadiusRule r α, (∃ hf : f.Quiescent, f.EndsMoveOut hf) →
      ∃ hf : f.Quiescent, (Nonautonomous.GrowingPart (f.finMap hf) supportDiam).Nonempty :=
    fun f ⟨hf, h⟩ => ⟨hf, Finsupp.single 0 a,
      RadiusRule.mem_growingPart_of_endsMoveOut h (Finsupp.single_ne_zero.mpr ha)⟩
  exact_mod_cast Nat.card_le_card_of_injective (Subtype.map id hsub)
    (Subtype.map_injective hsub Function.injective_id)

/-- The growing fraction is at most `1`. -/
theorem RadiusRule.growingFraction_le_one [Finite α] [Zero α] :
    RadiusRule.growingFraction r α ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have hsub : ∀ f : RadiusRule r α,
      (∃ hf : f.Quiescent, (Nonautonomous.GrowingPart (f.finMap hf) supportDiam).Nonempty) →
        f.Quiescent :=
    fun _ h => h.1
  exact_mod_cast Nat.card_le_card_of_injective (Subtype.map id hsub)
    (Subtype.map_injective hsub Function.injective_id)

/-- **The fraction of quiescent rules with a finite configuration of unbounded support diameter
tends to `1`** as the radius grows. -/
theorem RadiusRule.tendsto_growingFraction [Finite α] [Zero α] [Nontrivial α] :
    Filter.Tendsto (fun r => (RadiusRule.growingFraction r α : ℝ)) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun r : ℕ => 1 - 4 * (1 / ((r : ℝ) + 1))) Filter.atTop (nhds 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun r => ?_)
    fun r => ?_
  · have h := Rat.cast_le (K := ℝ) |>.mpr
      (RadiusRule.one_sub_le_growingFraction (r := r) (α := α))
    push_cast at h
    simpa only [mul_one_div] using h
  · exact_mod_cast RadiusRule.growingFraction_le_one (r := r) (α := α)

end ECA

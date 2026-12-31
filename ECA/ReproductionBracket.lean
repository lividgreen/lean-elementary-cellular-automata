module

public import ECA.ParityEmulation
public import ECA.Doubling
public import ECA.BlockCount
public import ErgodicTheory.Rule22Sparse

/-!
# The reproduction bracket over the quiescent radius-one rules
([RuleSpace] §3 and §5; rows RS-27 and RS-28 for the rules that simulate themselves)

A state of the line is a finitely supported map `ℤ →₀ ZMod 2`, and a radius-one rule with a
quiescent zero cell steps it through `LocalRule.finRule`. A pattern `p` is nonzero; a state is `k`
copies of `p` at gap `G` when it is the sum of `k` translates of `p` whose offsets are at least
`FiniteConfiguration.diam p + G` apart (so the translates have disjoint supports and `G` clear cells
sit between neighbouring copies). A map `U` reproduces `p` (reproduction of a pattern, as in Amoroso
and Cooper 1971) when for every bound `N` and gap `G` some iterate of `U` at `p` is at least `N`
copies at gap `G`: copies without bound in number and in gap.

The bracket sits on the diameter classes of [RuleSpace] §3: at the seventy-four quiescent rules
outside the fifty-four growing ones (`LocalRule.GrowsByEndpoints`, with rules `106` and `120`) every
orbit has bounded diameter, and a map of bounded diameter reproduces no pattern. The other half,
that each of fifteen rules reproduces some pattern, is the third hypothesis of the main
statement and is proved below by four mechanisms, so the bracket stands unconditionally.

## Main results

* `Copies` / `Reproduces` / `DiamBounded` — the three notions; `ReproducesExactly` is the
  exact-count form, kept as the guards' object.
* `fifteen` — the fifteen rules, among them the six defined here (`f26`, `f60`, `f82`, `f102`,
  `f146`, `f218`), with rule `22` appended last.
* `reproduction_bracket` — **the main statement**, from three hypotheses: bounded diameter forbids
  reproduction (`NotReproducesOfDiamBounded`), the seventy-four rules outside the growing
  fifty-four have bounded diameter (`DiamBoundedOfNotGrowing`), and each of the fifteen
  reproduces a pattern (`ReproducesOfMemFifteen`).
* `fifteen_subset_growing` — the lower half is not vacuous: all fifteen are growing.
* `copies_diam_le` / `not_reproduces_of_diamBounded` — **the first hypothesis, proved**: `k`
  copies of a nonzero pattern have diameter at least `k` times the pattern's.
* `classify_outside_growing` / `LocalRule.ZeroByEndpoints.diamBounded` /
  `diamBounded_of_not_growing` — **the second hypothesis, proved**: the seventy-four are the
  forty-eight of `LocalRule.ZeroByEndpoints` and twenty-six rules each decided by a proved diameter
  bound, thirteen and their mirrors.
* `not_copies_three_of_twoTap` / `not_copies_three_f90_single` / `not_copies_three_f60_single` /
  `not_reproduces_single_f90_f60` — **guards**: from a single cell no iterate of rule `60` or
  `90` is exactly three copies of it, so the exact count of `ReproducesExactly` fails at those
  two rules, the translate-sum identities reaching only powers of two.
* `LocalRule.LinearTaps.reproduces` / `LocalRule.AgreesOffAdjacent.reproduces` /
  `LocalRule.DoubledAgree.reproduces` — **the third hypothesis, proved**, by three mechanisms: the
  squaring identity of the linear rules `60`, `90`, `102`, `150`; the doubling identity of rule `90`
  over one-parity states at the seven rules agreeing with it off adjacent cells; and the doubling of
  rule `90`'s orbits at the rules agreeing with it at equal adjacent cells.
  A fourth mechanism, in its own section: rule `22` from configurations supported in one coset of
  `4ℤ` is rule `90` at even times (`Rule22Sparse.iterate_step_rule22_two_mul_eq_rule90`,
  Chan-López and Martín-Ruiz 2026, §3), whence `finRule_f22_iterate_two_mul_eq_f90`,
  `Reproduces.of_iterate_two` and `reproduces_f22_single` ([RuleSpace] §5 Proposition 5.9).
  `iterate_two_eq_f90_on_coset_iff` — the quiescent rules carrying that mechanism, whose two steps
  on every such configuration are rule `90`'s, are the eight agreeing with rule `90` off adjacent
  cells and rule `22`: nine (`card_iterate_two_eq_f90_on_coset`).
  `reproduces_of_mem_fifteen` collects the fifteen instances.
-/

@[expose] public section

namespace ECA

open FiniteConfiguration LocalRule

/-! ## The notions, the rules, and the bracket -/

/-- **`k` copies of a pattern at gap `G`**: `s` is the sum of `k` translates of `p` whose offsets
are at least `FiniteConfiguration.diam p + G` apart, so the supports are pairwise disjoint with `G`
clear cells between neighbours. -/
def Copies (p s : FiniteConfiguration) (k : ℕ) (G : ℕ) : Prop :=
  ∃ c : ℕ → ℤ, (∀ j, j + 1 < k → c j + diam p + G ≤ c (j + 1)) ∧
    s = (Finset.range k).sum fun j => translate (c j) p

/-- **`U` reproduces `p` with exact counts**: `p` is nonzero, and for every `k` and `G` some
iterate is exactly `k` copies at gap `G`; the form refuted at the linear rules, kept as the
guards' object. -/
def ReproducesExactly (U : FiniteConfiguration → FiniteConfiguration) (p : FiniteConfiguration) :
  Prop :=
  p ≠ 0 ∧ ∀ k G : ℕ, ∃ t, Copies p (U^[t] p) k G

/-- **`U` reproduces `p`**: `p` is nonzero, and for every bound `N` and gap `G` some iterate of
`U` at `p` is at least `N` copies of `p` at gap `G`. -/
def Reproduces (U : FiniteConfiguration → FiniteConfiguration) (p : FiniteConfiguration) : Prop :=
  p ≠ 0 ∧ ∀ N G : ℕ, ∃ t k, N ≤ k ∧ Copies p (U^[t] p) k G

/-- **Bounded diameter**: along every orbit the support diameter stays below a bound that may
depend on the start. -/
def DiamBounded (U : FiniteConfiguration → FiniteConfiguration) : Prop :=
  ∀ s, ∃ c, ∀ t, diam (U^[t] s) ≤ c

/-- Rule `26` (Wolfram's number): `c + a + a * b + a * b * c`, with `a` the left neighbour. -/
def f26 : LocalRule := fun a b c => c + a + a * b + a * b * c

/-- Rule `60`: the sum of the left neighbour and the cell itself. -/
def f60 : LocalRule := fun a b _c => a + b

/-- Rule `82`, the mirror of rule `26`: `c + b * c + a + a * b * c`. -/
def f82 : LocalRule := fun a b c => c + b * c + a + a * b * c

/-- Rule `102`, the mirror of rule `60`: the sum of the cell itself and the right neighbour. -/
def f102 : LocalRule := fun _a b c => b + c

/-- Rule `146`: `c + b * c + a + a * b + a * b * c`. -/
def f146 : LocalRule := fun a b c => c + b * c + a + a * b + a * b * c

/-- Rule `218`: `c + a + a * b * c`. -/
def f218 : LocalRule := fun a b c => c + a + a * b * c

/-- Rule `120`, the mirror of rule `106`: `b * c + a`. -/
def f120 : LocalRule := fun a b c => b * c + a

/-- Rule `26` is quiescent. -/
theorem hq26 : f26 0 0 0 = 0 := by decide
/-- Rule `60` is quiescent. -/
theorem hq60 : f60 0 0 0 = 0 := by decide
/-- Rule `82` is quiescent. -/
theorem hq82 : f82 0 0 0 = 0 := by decide
/-- Rule `102` is quiescent. -/
theorem hq102 : f102 0 0 0 = 0 := by decide
/-- Rule `146` is quiescent. -/
theorem hq146 : f146 0 0 0 = 0 := by decide
/-- Rule `218` is quiescent. -/
theorem hq218 : f218 0 0 0 = 0 := by decide
/-- Rule `120` is quiescent. -/
private theorem hq120 : f120 0 0 0 = 0 := by decide

/-- The six new rules and rule `120` are the rules of their Wolfram numbers. -/
private theorem new_rules_eq_wolframRule :
    (∀ a b c, f26 a b c = wolframRule 26 a b c) ∧
      (∀ a b c, f60 a b c = wolframRule 60 a b c) ∧
      (∀ a b c, f82 a b c = wolframRule 82 a b c) ∧
      (∀ a b c, f102 a b c = wolframRule 102 a b c) ∧
      (∀ a b c, f146 a b c = wolframRule 146 a b c) ∧
      (∀ a b c, f218 a b c = wolframRule 218 a b c) ∧
      (∀ a b c, f120 a b c = wolframRule 120 a b c) := by
  decide

/-- Rule `120` is the mirror of rule `106`. -/
private theorem f120_eq_mirrorRule_f106_apply :
    ∀ a b c, f120 a b c = mirrorRule f106 a b c := by
  decide

/-- **The fifteen rules**: Wolfram numbers `18`, `22`, `26`, `60`, `82`, `90`, `94`, `102`, `122`,
`126`, `146`, `150`, `154`, `210`, `218`; rule `22` is appended last. -/
def fifteen : List LocalRule :=
  [f18, f26, f60, f82, f90, f94, f102, f122,
    f126, f146, f150, f154, f210, f218, f22]

/-- **Leaf: bounded diameter forbids reproduction.** -/
def NotReproducesOfDiamBounded : Prop :=
  ∀ (U : FiniteConfiguration → FiniteConfiguration), DiamBounded U → ∀ p, ¬ Reproduces U p

/-- **Leaf: outside the fifty-four growing rules every orbit has bounded diameter.** -/
def DiamBoundedOfNotGrowing : Prop :=
  ∀ (f : LocalRule) (hq : f 0 0 0 = 0),
    ¬ (GrowsByEndpoints f ∨ f = f106 ∨ f = f120) → DiamBounded (finRule f hq)

/-- **Leaf: each of the fifteen rules reproduces a pattern.** -/
def ReproducesOfMemFifteen : Prop :=
  ∀ f (hq : f 0 0 0 = 0), f ∈ fifteen → ∃ p, Reproduces (finRule f hq) p

/-- **The reproduction bracket**: the fifteen rules reproduce a pattern, and no rule outside
the growing fifty-four does. -/
theorem reproduction_bracket (h1 : NotReproducesOfDiamBounded) (h2 : DiamBoundedOfNotGrowing)
    (h3 : ReproducesOfMemFifteen) (f : LocalRule) (hq : f 0 0 0 = 0) :
    (f ∈ fifteen → ∃ p, Reproduces (finRule f hq) p) ∧
    (¬ (GrowsByEndpoints f ∨ f = f106 ∨ f = f120) →
      ∀ p, ¬ Reproduces (finRule f hq) p) :=
  ⟨h3 f hq, fun h p => h1 _ (h2 f hq h) p⟩

/-- **The lower half is not vacuous**: every one of the fifteen rules grows. -/
theorem fifteen_subset_growing : ∀ f ∈ fifteen, GrowsByEndpoints f := by
  intro f hf
  simp only [fifteen, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    unfold GrowsByEndpoints <;> decide

/-! ## Bounded diameter forbids reproduction -/

private theorem FiniteConfiguration.translate_apply' (i : ℤ) (p : FiniteConfiguration) (x : ℤ) :
    translate i p x = p (x - i) := by
  have h := Finsupp.mapDomain_apply_of_injective (add_left_injective i) p (x - i)
  rw [sub_add_cancel] at h
  exact h

private theorem le_diam_of_cells {s : FiniteConfiguration} {a b : ℤ} (ha : s a ≠ 0)
    (hb : s b ≠ 0) : (b - a).toNat + 1 ≤ diam s := by
  have hne : s.support.Nonempty := ⟨a, Finsupp.mem_support_iff.mpr ha⟩
  have h1 := Finset.min'_le s.support a (Finsupp.mem_support_iff.mpr ha)
  have h2 := Finset.le_max' s.support b (Finsupp.mem_support_iff.mpr hb)
  unfold diam
  rw [dite_eq_left hne]
  omega

private theorem offsets_mono {c : ℕ → ℤ} {k G d : ℕ}
    (hc : ∀ j, j + 1 < k → c j + d + G ≤ c (j + 1)) :
    ∀ n j, j + n < k → c j + n * d ≤ c (j + n) := by
  intro n
  induction n with
  | zero => intro j _; simp
  | succ n ih =>
    intro j hj
    have h1 := ih j (by omega)
    have h2 := hc (j + n) (by omega)
    rw [← add_assoc]
    push_cast
    nlinarith

/-- **`k` copies of a nonzero pattern have diameter at least `k` times the pattern's**: the
leftmost cell of the first copy and the rightmost cell of the last copy are both set, and the
offsets are at least the pattern's diameter apart. -/
theorem copies_diam_le {p s : FiniteConfiguration} {k G : ℕ} (hp : p ≠ 0) (h : Copies p s k G)
    (hk : 1 ≤ k) : k * diam p ≤ diam s := by
  obtain ⟨c, hc, rfl⟩ := h
  have hpne : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
  have hmM := Finset.min'_le_max' p.support hpne
  have hdiam : (diam p : ℤ) = p.support.max' hpne - p.support.min' hpne + 1 := by
    unfold diam
    rw [dite_eq_left hpne]
    have : (0 : ℤ) ≤ p.support.max' hpne - p.support.min' hpne := by omega
    omega
  have hlow : ∀ y, y < p.support.min' hpne → p y = 0 := fun y hy => by
    by_contra hne
    have := Finset.min'_le p.support y (Finsupp.mem_support_iff.mpr hne)
    omega
  have hhigh : ∀ y, p.support.max' hpne < y → p y = 0 := fun y hy => by
    by_contra hne
    have := Finset.le_max' p.support y (Finsupp.mem_support_iff.mpr hne)
    omega
  have hmem0 : p (p.support.min' hpne) ≠ 0 :=
    Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)
  have hmem1 : p (p.support.max' hpne) ≠ 0 :=
    Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmono := offsets_mono hc
  have hd1 : (1 : ℤ) ≤ diam p := by omega
  have hev : ∀ x, ((Finset.range (k' + 1)).sum fun j => translate (c j) p) x =
      (Finset.range (k' + 1)).sum fun j => p (x - c j) := by
    intro x
    rw [sum_apply]
    exact Finset.sum_congr rfl fun j _ => translate_apply' _ _ _
  have hs0 : ((Finset.range (k' + 1)).sum fun j => translate (c j) p)
      (p.support.min' hpne + c 0) ≠ 0 := by
    rw [hev, Finset.sum_eq_single 0]
    · simpa using hmem0
    · intro j hj hj0
      apply hlow
      have := hmono j 0 (by simp at hj; omega)
      have hj1 : (1 : ℤ) ≤ j := by omega
      simp only [zero_add] at this
      nlinarith
    · intro h0; simp at h0
  have hs1 : ((Finset.range (k' + 1)).sum fun j => translate (c j) p)
      (p.support.max' hpne + c k') ≠ 0 := by
    rw [hev, Finset.sum_eq_single k']
    · simpa using hmem1
    · intro j hj hjk
      apply hhigh
      have hjlt : j < k' := by simp at hj; omega
      have := hmono (k' - j) j (by omega)
      rw [show j + (k' - j) = k' by omega] at this
      have hj1 : (1 : ℤ) ≤ ((k' - j : ℕ) : ℤ) := by omega
      nlinarith
    · intro h0; simp at h0
  have hfin := hmono k' 0 (by omega)
  simp only [zero_add] at hfin
  have := le_diam_of_cells hs0 hs1
  have h3 : (((p.support.max' hpne + c k') - (p.support.min' hpne + c 0)).toNat : ℤ) =
      (p.support.max' hpne + c k') - (p.support.min' hpne + c 0) := by
    apply Int.toNat_of_nonneg
    have : (0 : ℤ) ≤ k' * diam p := by positivity
    omega
  have key : (k' : ℤ) * diam p + diam p ≤
      diam ((Finset.range (k' + 1)).sum fun j => translate (c j) p) := by
    omega
  zify
  linarith

/-- **Leaf (a)**: bounded diameter forbids reproduction. Take `k` one more than the bound and
`G = 0`. -/
theorem not_reproduces_of_diamBounded : NotReproducesOfDiamBounded := by
  intro U hU p ⟨hp, hrep⟩
  obtain ⟨c, hc⟩ := hU p
  obtain ⟨t, k, hk, ht⟩ := hrep (c + 1) 0
  have h1 := copies_diam_le hp ht (by omega)
  have hd : 1 ≤ diam p := by
    have hpne : p.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp
    unfold diam
    rw [dite_eq_left hpne]
    omega
  have h2 := hc t
  nlinarith [Nat.mul_le_mul_right (diam p) hk]

/-! ## Outside the growing rules every orbit has bounded diameter -/

/-- An affine bound along every orbit is a bounded diameter. -/
private theorem diamBounded_of_affine {U : FiniteConfiguration → FiniteConfiguration} {a b : ℕ}
    (h : ∀ (s : FiniteConfiguration) (k : ℕ), diam (U^[k] s) ≤ a * diam s + b) : DiamBounded U :=
  fun s => ⟨a * diam s + b, fun t => h s t⟩

/-- A diameter that grows by at most a constant is a bounded diameter. -/
private theorem diamBounded_of_diamBoundedBy {U : FiniteConfiguration → FiniteConfiguration} {c : ℕ}
    (h : DiamBoundedBy U c) : DiamBounded U :=
  fun s => ⟨diam s + c, fun t => h s t⟩

/-- A non-increasing diameter is a bounded diameter. -/
private theorem diamBounded_of_step_le {U : FiniteConfiguration → FiniteConfiguration}
    (h : ∀ s, diam (U s) ≤ diam s) : DiamBounded U := fun s =>
  ⟨diam s, fun t => by
    induction t with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (h _).trans ih⟩

/-- **The forty-eight rules of `LocalRule.ZeroByEndpoints` have bounded diameter**: the diameter
never grows, by the three one-step lemmas of [RuleSpace] §3 Proposition 3.1(iv) iterated. -/
theorem LocalRule.ZeroByEndpoints.diamBounded {f : LocalRule}
    (hq : f 0 0 0 = 0) (hz : ZeroByEndpoints f) : DiamBounded (finRule f hq) := by
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact diamBounded_of_step_le fun s => diam_finRule_le_of_noTap (hq := hq) h1 h2 s
  · exact diamBounded_of_step_le fun s =>
      diam_finRule_le_of_leftTap_rightDies (hq := hq) h1 h2 h3 h4 s
  · exact diamBounded_of_step_le fun s =>
      diam_finRule_le_of_rightTap_leftDies (hq := hq) h1 h2 h3 h4 s

/-- The twenty-six rules decided one by one, thirteen and their mirrors. -/
private def decidedTwentySix : List LocalRule :=
  [f38, f46, f66, f166, f174, f6, f14, f142, f134, f74, f226, f194, f98, mirrorRule f38,
    mirrorRule f46, mirrorRule f66, mirrorRule f166, mirrorRule f174, mirrorRule f6, mirrorRule f14,
    mirrorRule f142, mirrorRule f134, mirrorRule f74, mirrorRule f226, mirrorRule f194,
    mirrorRule f98]

/-- Two rules agree at every window of three cells. -/
private instance (g h : LocalRule) : Decidable (∀ a b c, g a b c = h a b c) := by
  infer_instance

/-- The finite decision behind `classify_outside_growing`, the twenty-six rules held in a list. -/
private theorem classify_outside_growing_aux (g : LocalRule) :
    g 0 0 0 = 0 → ¬ (GrowsByEndpoints g ∨ (∀ a b c, g a b c = f106 a b c) ∨
        (∀ a b c, g a b c = f120 a b c)) →
      ZeroByEndpoints g ∨ ∃ h ∈ decidedTwentySix, ∀ a b c, g a b c = h a b c := by
  revert g
  decide +kernel

/-- **The seventy-four rules outside the growing fifty-four**: a quiescent rule that is
neither in `LocalRule.GrowsByEndpoints` nor rule `106` or `120` is in `LocalRule.ZeroByEndpoints` or
is one of the twenty-six rules [RuleSpace] §3 Propositions 3.2 to 3.7 decide one by one, thirteen
rules and their mirrors. -/
theorem classify_outside_growing (g : LocalRule) :
    g 0 0 0 = 0 → ¬ (GrowsByEndpoints g ∨ (∀ a b c, g a b c = f106 a b c) ∨
        (∀ a b c, g a b c = f120 a b c)) →
      ZeroByEndpoints g ∨
        (∀ a b c, g a b c = f38 a b c) ∨
        (∀ a b c, g a b c = f46 a b c) ∨
        (∀ a b c, g a b c = f66 a b c) ∨
        (∀ a b c, g a b c = f166 a b c) ∨
        (∀ a b c, g a b c = f174 a b c) ∨
        (∀ a b c, g a b c = f6 a b c) ∨
        (∀ a b c, g a b c = f14 a b c) ∨
        (∀ a b c, g a b c = f142 a b c) ∨
        (∀ a b c, g a b c = f134 a b c) ∨
        (∀ a b c, g a b c = f74 a b c) ∨
        (∀ a b c, g a b c = f226 a b c) ∨
        (∀ a b c, g a b c = f194 a b c) ∨
        (∀ a b c, g a b c = f98 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f38 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f46 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f66 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f166 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f174 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f6 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f14 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f142 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f134 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f74 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f226 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f194 a b c) ∨
        (∀ a b c, g a b c = mirrorRule f98 a b c) := by
  intro h0 h1
  rcases classify_outside_growing_aux g h0 h1 with h | ⟨k, hk, e⟩
  · exact Or.inl h
  · simp only [decidedTwentySix, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [e]


private theorem funext₃ {g h : LocalRule}
    (e : ∀ a b c, g a b c = h a b c) : g = h :=
  funext fun a => funext fun b => funext fun c => e a b c

/-- **Leaf (b)**: outside the growing fifty-four every orbit has bounded diameter. -/
theorem diamBounded_of_not_growing : DiamBoundedOfNotGrowing := by
  intro f hq hn
  have hn' : ¬ (GrowsByEndpoints f ∨ (∀ a b c, f a b c = f106 a b c) ∨
      (∀ a b c, f a b c = f120 a b c)) := by
    rintro (h | h | h)
    · exact hn (Or.inl h)
    · exact hn (Or.inr (Or.inl (funext₃ h)))
    · exact hn (Or.inr (Or.inr (funext₃ h)))
  rcases classify_outside_growing f hq hn' with hz | h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 |
      h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 |
      h23 | h24 | h25
  · exact LocalRule.ZeroByEndpoints.diamBounded hq hz
  · obtain rfl := funext₃ h0
    exact diamBounded_of_diamBoundedBy diamBoundedBy_f38
  · obtain rfl := funext₃ h1
    exact diamBounded_of_diamBoundedBy diamBoundedBy_f46
  · obtain rfl := funext₃ h2
    exact diamBounded_of_diamBoundedBy diamBoundedBy_f66
  · obtain rfl := funext₃ h3
    exact diamBounded_of_diamBoundedBy diamBoundedBy_f166
  · obtain rfl := funext₃ h4
    exact diamBounded_of_diamBoundedBy diamBoundedBy_f174
  · obtain rfl := funext₃ h5
    exact diamBounded_of_affine (a := 5) (b := 5) fun s k =>
      diam_iterate_le_of_leftClear (hq := hq) f6_leftClear
        f6_tap s k
  · obtain rfl := funext₃ h6
    exact diamBounded_of_affine (a := 5) (b := 5) fun s k =>
      diam_iterate_le_of_leftClear (hq := hq) f14_leftClear
        f14_tap s k
  · obtain rfl := funext₃ h7
    exact diamBounded_of_affine (a := 5) (b := 5) fun s k =>
      diam_iterate_le_f142 s k
  · obtain rfl := funext₃ h8
    exact diamBounded_of_affine (a := 10) (b := 5) fun s k =>
      diam_iterate_le_f134 s k
  · obtain rfl := funext₃ h9
    exact diamBounded_of_affine (a := 8) (b := 19) fun s k =>
      diam_iterate_le_f74 s k
  · obtain rfl := funext₃ h10
    exact diamBounded_of_affine (a := 2) (b := 0) fun s k => by
      have := diam_iterate_le_two_mul_of_traffic (hq := hq)
        f226_traffic s k
      omega
  · obtain rfl := funext₃ h11
    exact diamBounded_of_affine (a := 2) (b := 0) fun s k => by
      have := diam_iterate_le_two_mul_of_traffic (hq := hq)
        f194_traffic s k
      omega
  · obtain rfl := funext₃ h12
    exact diamBounded_of_affine (a := 2) (b := 0) fun s k => by
      have := diam_iterate_le_two_mul_of_traffic (hq := hq)
        f98_traffic s k
      omega
  · obtain rfl := funext₃ h13
    exact diamBounded_of_diamBoundedBy
      (diamBoundedBy_mirrorRule diamBoundedBy_f38)
  · obtain rfl := funext₃ h14
    exact diamBounded_of_diamBoundedBy
      (diamBoundedBy_mirrorRule diamBoundedBy_f46)
  · obtain rfl := funext₃ h15
    exact diamBounded_of_diamBoundedBy
      (diamBoundedBy_mirrorRule diamBoundedBy_f66)
  · obtain rfl := funext₃ h16
    exact diamBounded_of_diamBoundedBy
      (diamBoundedBy_mirrorRule diamBoundedBy_f166)
  · obtain rfl := funext₃ h17
    exact diamBounded_of_diamBoundedBy
      (diamBoundedBy_mirrorRule diamBoundedBy_f174)
  · obtain rfl := funext₃ h18
    exact diamBounded_of_affine (a := 5) (b := 5) fun s k =>
      diam_iterate_le_of_leftClear_mirror (hq := hq) (f := f6)
        f6_leftClear f6_tap s k
  · obtain rfl := funext₃ h19
    exact diamBounded_of_affine (a := 5) (b := 5) fun s k =>
      diam_iterate_le_of_leftClear_mirror (hq := hq) (f := f14)
        f14_leftClear f14_tap s k
  · obtain rfl := funext₃ h20
    exact diamBounded_of_affine (a := 5) (b := 5) fun s k =>
      diam_iterate_le_mirror_f142 s k
  · obtain rfl := funext₃ h21
    exact diamBounded_of_affine (a := 10) (b := 5) fun s k =>
      diam_iterate_le_mirror_f134 s k
  · obtain rfl := funext₃ h22
    exact diamBounded_of_affine (a := 8) (b := 19) fun s k =>
      diam_iterate_le_mirror_f74 s k
  · obtain rfl := funext₃ h23
    exact diamBounded_of_affine (a := 2) (b := 0) fun s k => by
      have := diam_iterate_le_two_mul_of_traffic_mirror (hq := hq)
        (f := f226) f226_traffic s k
      omega
  · obtain rfl := funext₃ h24
    exact diamBounded_of_affine (a := 2) (b := 0) fun s k => by
      have := diam_iterate_le_two_mul_of_traffic_mirror (hq := hq)
        (f := f194) f194_traffic s k
      omega
  · obtain rfl := funext₃ h25
    exact diamBounded_of_affine (a := 2) (b := 0) fun s k => by
      have := diam_iterate_le_two_mul_of_traffic_mirror (hq := hq)
        (f := f98) f98_traffic s k
      omega

/-! ## The exact count of copies is not the right currency -/

/-- The parity of the number of set cells, as an additive map. -/
private noncomputable def weight : FiniteConfiguration →+ ZMod 2 :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id (ZMod 2)

private theorem weight_translate (i : ℤ) (p : FiniteConfiguration) :
    weight (translate i p) = weight p := by
  unfold weight translate
  simp only [Finsupp.liftAddHom_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

private theorem two_self_eq_zero (x : ZMod 2) : x + x = 0 := by revert x; decide

private theorem FiniteConfiguration.diam_single_zero_one : diam (Finsupp.single (0 : ℤ) (1 : ZMod
  2)) = 1 := by
  simp [diam]

/-- **Guard: an exact count of three copies is never reached from a single cell by a rule whose
step adds two translates of the state.** One step changes the parity of the number of set cells
to even, so after a positive time the state has an even number of set cells, while three copies
of a single cell have three, and at time zero the state is one copy. Here
`LocalRule.finRule f hq s i` is `s (i + a) + s (i + b)`, as at rules `60` and `90`. -/
theorem not_copies_three_of_twoTap {f : LocalRule} {hq : f 0 0 0 = 0}
    {a b : ℤ} (hU : ∀ s i, finRule f hq s i = s (i + a) + s (i + b)) (t G : ℕ) :
    ¬ Copies (Finsupp.single (0 : ℤ) (1 : ZMod 2))
      ((finRule f hq)^[t] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) 3 G := by
  intro h
  have hp : (Finsupp.single (0 : ℤ) (1 : ZMod 2)) ≠ 0 := by
    rw [Ne, Finsupp.single_eq_zero]; decide
  rcases t with _ | n
  · have := copies_diam_le hp h (by omega)
    rw [Function.iterate_zero, id_eq, diam_single_zero_one] at this
    omega
  · have hstep : ∀ s, weight (finRule f hq s) = 0 := by
      intro s
      have e : finRule f hq s = translate (-a) s +
          translate (-b) s := by
        ext i
        rw [hU, add_apply, translate_apply', translate_apply']
        simp [sub_eq_add_neg]
      rw [e, map_add, weight_translate, weight_translate]
      exact two_self_eq_zero _
    obtain ⟨c, -, hc⟩ := h
    have h1 := hstep ((finRule f hq)^[n] (Finsupp.single (0 : ℤ) (1 : ZMod 2)))
    rw [← Function.iterate_succ_apply' (finRule f hq) n, hc, map_sum] at h1
    simp only [weight_translate, Finset.sum_const, Finset.card_range] at h1
    have hw : weight (Finsupp.single (0 : ℤ) (1 : ZMod 2)) = 1 := by
      simp [weight, Finsupp.liftAddHom_apply]
    rw [hw] at h1
    revert h1; decide

/-- **Guard: rule `90` does not reach three copies of a single cell.** -/
theorem not_copies_three_f90_single (t G : ℕ) :
    ¬ Copies (Finsupp.single (0 : ℤ) (1 : ZMod 2))
      ((finRule f90 hq90)^[t] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) 3 G :=
  not_copies_three_of_twoTap (a := -1) (b := 1) (fun s i => by
    rw [finRule_apply]; simp [f90, sub_eq_add_neg]) t G

/-- **Guard: rule `60` does not reach three copies of a single cell.** -/
theorem not_copies_three_f60_single (t G : ℕ) :
    ¬ Copies (Finsupp.single (0 : ℤ) (1 : ZMod 2))
      ((finRule f60 hq60)^[t] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) 3 G :=
  not_copies_three_of_twoTap (a := -1) (b := 0) (fun s i => by
    rw [finRule_apply]; simp [f60, sub_eq_add_neg]) t G

/-- **Guard: at rules `60` and `90` a single cell is not reproduced in the exact-count sense of
`ReproducesExactly`**, since no iterate is three copies of it at any gap. -/
theorem not_reproduces_single_f90_f60 :
    ¬ ReproducesExactly (finRule f90 hq90)
        (Finsupp.single (0 : ℤ) (1 : ZMod 2)) ∧
      ¬ ReproducesExactly (finRule f60 hq60) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) :=
  ⟨fun ⟨_, h⟩ => by obtain ⟨t, ht⟩ := h 3 0; exact not_copies_three_f90_single t 0 ht,
    fun ⟨_, h⟩ => by obtain ⟨t, ht⟩ := h 3 0; exact not_copies_three_f60_single t 0 ht⟩

/-! ## The three mechanisms by which a rule reproduces -/

private theorem FiniteConfiguration.translate_zero' (s : FiniteConfiguration) : translate 0 s = s :=
  by
  ext x
  rw [translate_apply']
  simp

private theorem FiniteConfiguration.translate_translate' (a b : ℤ) (s : FiniteConfiguration) :
    translate a (translate b s) =
      translate (b + a) s := by
  ext x
  rw [translate_apply', translate_apply', translate_apply']
  congr 1
  ring

private theorem FiniteConfiguration.translate_sum' (a : ℤ) (n : ℕ) (g : ℕ → FiniteConfiguration) :
    translate a ((Finset.range n).sum g) =
      (Finset.range n).sum fun j => translate a (g j) := by
  ext x
  rw [translate_apply', sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun j _ => (translate_apply' _ _ _).symm

/-- A block of copies with a bound on how far the offsets spread. -/
private def CopiesW (p s : FiniteConfiguration) (n G w : ℕ) : Prop :=
  ∃ c : ℕ → ℤ, (∀ j, j + 1 < n → c j + diam p + G ≤ c (j + 1)) ∧
    (∀ j, j < n → c j ≤ c 0 + w) ∧
    s = (Finset.range n).sum fun j => translate (c j) p

private theorem sum_range_mul_div_mod (g : ℕ → ℕ → FiniteConfiguration) (n : ℕ) (hn : 0 < n) :
    ∀ q, (Finset.range (q * n)).sum (fun j => g (j / n) (j % n)) =
      (Finset.range q).sum fun m => (Finset.range n).sum fun l => g m l := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    have h1 : (q * n + x) / n = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hx', zero_add]
    have h2 : (q * n + x) % n = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx']
    rw [h1, h2]

private theorem div_mod_succ (n j : ℕ) (hn : 0 < n) :
    (j % n + 1 < n ∧ (j + 1) / n = j / n ∧ (j + 1) % n = j % n + 1) ∨
      (j % n + 1 = n ∧ (j + 1) / n = j / n + 1 ∧ (j + 1) % n = 0) := by
  have hr : j % n < n := Nat.mod_lt _ hn
  have hj : j = j % n + n * (j / n) := (Nat.mod_add_div j n).symm
  rcases Nat.lt_or_ge (j % n + 1) n with h | h
  · left
    have e : j + 1 = (j % n + 1) + n * (j / n) := by omega
    refine ⟨h, ?_, ?_⟩
    · rw [e, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h, zero_add]
    · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · right
    have h' : j % n + 1 = n := by omega
    have e : j + 1 = n * (j / n + 1) := by rw [Nat.mul_succ]; omega
    refine ⟨h', ?_, ?_⟩
    · rw [e, Nat.mul_div_cancel_left _ hn]
    · rw [e, Nat.mul_mod_right]

/-- The step of the block construction: summing `q` translates of a block of `n` copies, the
translates `e 0, …, e (q - 1)` being far enough apart, gives a block of `q * n` copies. -/
private theorem copiesW_step {p s : FiniteConfiguration} {n G w : ℕ} (hn : 0 < n)
    (hs : CopiesW p s n G w) (q : ℕ) (e : ℕ → ℤ) (E : ℕ)
    (he : ∀ m, m + 1 < q → e m + w + diam p + G ≤ e (m + 1))
    (hE : ∀ m, m < q → e m ≤ e 0 + E) :
    CopiesW p ((Finset.range q).sum fun m => translate (e m) s)
      (q * n) G (w + E) := by
  obtain ⟨c, hc, hw, rfl⟩ := hs
  refine ⟨fun j => c (j % n) + e (j / n), ?_, ?_, ?_⟩
  · intro j hj
    have hlt : j / n < q := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hr : j % n < n := Nat.mod_lt _ hn
    rcases div_mod_succ n j hn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := hc (j % n) h1
      simp only [h2, h3]
      omega
    · have hlt' : j / n + 1 < q := by
        have := (Nat.div_lt_iff_lt_mul hn).mpr (show j + 1 < q * n by omega)
        omega
      have h4 := he (j / n) hlt'
      have h5 := hw (j % n) hr
      simp only [h2, h3]
      omega
  · intro j hj
    have hlt : j / n < q := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hr : j % n < n := Nat.mod_lt _ hn
    have h1 := hw (j % n) hr
    have h2 := hE (j / n) hlt
    simp only [Nat.zero_mod, Nat.zero_div]
    omega
  · change _ = (Finset.range (q * n)).sum fun j =>
      translate (c (j % n) + e (j / n)) p
    have := sum_range_mul_div_mod (fun m l => translate (c l + e m) p) n hn q
    rw [this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [translate_sum']
    exact Finset.sum_congr rfl fun l _ => by rw [translate_translate']

/-- **The doubling-identity mechanism, in the abstract**: if at a nonzero `p` the iterate at
`2 ^ M + t` is the sum of `q ≥ 2` translates of the iterate at `t`, the translates sitting at
`2 ^ M * (a0 + m * b)`, then `U` reproduces `p`. Taking the binary expansion of the time, the
iterate at the sum of well-spaced powers of two is `q ^ r` copies. -/
private theorem reproduces_of_doubling_identity
    {U : FiniteConfiguration → FiniteConfiguration} {p : FiniteConfiguration} (hp : p ≠ 0) {q b : ℕ}
      (a0 : ℤ)
    (hq2 : 2 ≤ q) (hb : 1 ≤ b)
    (hid : ∀ M t (i : ℤ), (U^[2 ^ M + t] p) i =
      (Finset.range q).sum fun m => (U^[t] p) (i - 2 ^ M * (a0 + m * b))) :
    Reproduces U p := by
  have hid' : ∀ M t, U^[2 ^ M + t] p = (Finset.range q).sum fun m =>
      translate ((2 : ℤ) ^ M * (a0 + m * b)) (U^[t] p) := by
    intro M t
    ext i
    rw [hid, sum_apply]
    exact Finset.sum_congr rfl fun m _ => (translate_apply' _ _ _).symm
  have key : ∀ (G r : ℕ), ∃ t w, CopiesW p (U^[t] p) (q ^ r) G w := by
    intro G r
    induction r with
    | zero =>
      refine ⟨0, 0, fun _ => 0, ?_, ?_, ?_⟩
      · intro j hj; simp at hj
      · intro j hj; simp
      · simp [translate_zero']
    | succ r ih =>
      obtain ⟨t, w, hc⟩ := ih
      set M := w + diam p + G with hM
      have hMlt : (M : ℤ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
      have hpos : (0 : ℤ) < 2 ^ M := by positivity
      have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
      have hn : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
      refine ⟨2 ^ M + t, w + 2 ^ M * b * q, ?_⟩
      have hstep := copiesW_step hn hc q (fun m => (2 : ℤ) ^ M * (a0 + m * b)) (2 ^ M * b * q)
        (fun m hm => by
          have e : (2 : ℤ) ^ M * (a0 + ((m + 1 : ℕ) : ℤ) * b) =
              2 ^ M * (a0 + m * b) + 2 ^ M * b := by push_cast; ring
          change _ ≤ (2 : ℤ) ^ M * (a0 + ((m + 1 : ℕ) : ℤ) * b)
          rw [e]
          have : (2 : ℤ) ^ M * 1 ≤ 2 ^ M * b := mul_le_mul_of_nonneg_left hb' hpos.le
          have hM' : ((w : ℤ) + diam p + G) = M := by rw [hM]; push_cast; ring
          nlinarith)
        (fun m hm => by
          have hm' : (m : ℤ) ≤ q := by exact_mod_cast hm.le
          have : (2 : ℤ) ^ M * ((m : ℤ) * b) ≤ 2 ^ M * ((q : ℤ) * b) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' (by omega)) hpos.le
          push_cast
          nlinarith)
      rw [hid', pow_succ']
      exact hstep
  refine ⟨hp, fun N G => ?_⟩
  obtain ⟨t, w, c, hc, -, hs⟩ := key G N
  have hle : N ≤ q ^ N := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hq2 N)
  exact ⟨t, q ^ N, hle, c, hc, hs⟩

/-- **The linear rules**: a rule whose rule is a sum of at least two of the three neighbouring
cells, `α * a + β * b + γ * c` over `ZMod 2`. These are rules `60`, `90`, `102` and `150`. -/
def LocalRule.LinearTaps (f : LocalRule) : Prop :=
  ∃ α β γ : ZMod 2, 2 ≤ α.val + β.val + γ.val ∧ ∀ a b c, f a b c = α * a + β * b + γ * c

namespace LocalRule
private instance (f : LocalRule) : Decidable (LinearTaps f) := by
  unfold LinearTaps; infer_instance
end LocalRule

/-- **The squaring identity of a linear rule**: `2 ^ M` steps of `α * a + β * b + γ * c` are the
same combination of cells at distance `2 ^ M`, the cross terms cancelling in characteristic two.
Rule `90` is the case `(1, 0, 1)`. -/
private theorem iterate_two_pow_linear {f : LocalRule}
    {hq : f 0 0 0 = 0} {α β γ : ZMod 2} (hf : ∀ a b c, f a b c = α * a + β * b + γ * c) :
    ∀ (M : ℕ) (s : FiniteConfiguration) (i : ℤ),
      ((finRule f hq)^[2 ^ M] s) i = α * s (i - 2 ^ M) + β * s i + γ * s (i + 2 ^ M) := by
  intro M s i
  have hfun : f = fun a b c => α * a + β * b + γ * c :=
    funext fun a => funext fun b => funext fun c => hf a b c
  refine (congrFun (coe_finRule_iterate f hq (2 ^ M) s) i).trans ?_
  rw [hfun]
  exact LocalRuleColumns.iterate_two_pow_step_linear α β γ M ⇑s i

/-- **Linear rules reproduce a single cell**: at `t = 2 ^ M₁ + … + 2 ^ Mᵣ` with the exponents
well spaced the iterate is `|T| ^ r` copies of the cell, `T` the set of taps
([RuleSpace] §3 and §5). -/
theorem LocalRule.LinearTaps.reproduces (f : LocalRule) (hq : f 0 0 0 = 0)
    (h : LinearTaps f) : Reproduces (finRule f hq) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) := by
  obtain ⟨α, β, γ, hT, hf⟩ := h
  have hp : (Finsupp.single (0 : ℤ) (1 : ZMod 2)) ≠ 0 := by
    rw [Ne, Finsupp.single_eq_zero]; decide
  have Φ := iterate_two_pow_linear (hq := hq) hf
  have hid : ∀ M t (i : ℤ), ((finRule f hq)^[2 ^ M + t] (Finsupp.single (0 : ℤ) (1 : ZMod 2))) i
      = α * ((finRule f hq)^[t] (Finsupp.single 0 1)) (i - 2 ^ M) +
        β * ((finRule f hq)^[t] (Finsupp.single 0 1)) i +
        γ * ((finRule f hq)^[t] (Finsupp.single 0 1)) (i + 2 ^ M) := by
    intro M t i
    rw [Function.iterate_add_apply, Φ]
  have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hcases α with rfl | rfl <;> rcases hcases β with rfl | rfl <;>
    rcases hcases γ with rfl | rfl
  · exact absurd hT (by decide)
  · exact absurd hT (by decide)
  · exact absurd hT (by decide)
  · refine reproduces_of_doubling_identity hp (q := 2) (b := 1) (-1) le_rfl le_rfl
      fun M t i => ?_
    rw [hid]
    simp [Finset.sum_range_succ]
    abel_nf
  · exact absurd hT (by decide)
  · refine reproduces_of_doubling_identity hp (q := 2) (b := 2) (-1) le_rfl (by omega)
      fun M t i => ?_
    rw [hid]
    simp [Finset.sum_range_succ]
    ring_nf
  · refine reproduces_of_doubling_identity hp (q := 2) (b := 1) 0 le_rfl le_rfl
      fun M t i => ?_
    rw [hid]
    simp [Finset.sum_range_succ]
    abel_nf
  · refine reproduces_of_doubling_identity hp (q := 3) (b := 1) (-1) (by omega) le_rfl
      fun M t i => ?_
    rw [hid]
    simp [Finset.sum_range_succ]
    ring_nf

/-- **The rules agreeing with rule `90` off adjacent cells reproduce two cells of one parity**:
`LocalRule.AgreesOffAdjacent` is the hypothesis of the doubling identity over one-parity states
([RuleSpace] §4 Proposition 4.2(iv)), and the pattern is the two cells at `0` and `2`. -/
theorem LocalRule.AgreesOffAdjacent.reproduces (f : LocalRule)
    (hq : f 0 0 0 = 0) (h : AgreesOffAdjacent f) :
    Reproduces (finRule f hq)
      (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single 2 (1 : ZMod 2)) := by
  have hs : OneParity
      (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single 2 (1 : ZMod 2)) := by
    intro i j hi hj
    simp only [add_apply, Finsupp.single_apply] at hi hj
    rw [even_iff_two_dvd]
    split_ifs at hi hj <;> first | omega | simp_all
  have hp : (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single 2 (1 : ZMod 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun x => x 0) h0
    simp at this
  refine reproduces_of_doubling_identity hp (q := 2) (b := 2) (-1) le_rfl (by omega)
    fun M t i => ?_
  have := FiniteConfiguration.OneParity.iterate_two_pow_add f h _ hs M t i
  refine this.trans ?_
  simp [Finset.sum_range_succ]
  ring_nf

private theorem FiniteConfiguration.dbl_translate' (c : ℤ) (x : FiniteConfiguration) :
    dbl (translate c x) =
      translate (2 * c) (dbl x) := by
  ext j
  rw [dbl_apply, translate_apply', translate_apply', dbl_apply]
  congr 1
  omega

private theorem FiniteConfiguration.dbl_sum' (n : ℕ) (g : ℕ → FiniteConfiguration) :
    dbl ((Finset.range n).sum g) = (Finset.range n).sum fun j => dbl (g j) := by
  ext j
  rw [dbl_apply, sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun k _ => (dbl_apply _ _).symm

private theorem FiniteConfiguration.diam_dbl_single_le :
    diam (dbl (Finsupp.single (0 : ℤ) (1 : ZMod 2))) ≤ 2 := by
  have hne : (dbl (Finsupp.single (0 : ℤ) (1 : ZMod 2))).support.Nonempty := by
    refine ⟨0, Finsupp.mem_support_iff.mpr ?_⟩
    simp [dbl_apply]
  unfold diam
  rw [dite_eq_left hne]
  have h1 : (dbl (Finsupp.single (0 : ℤ) (1 : ZMod 2))).support.max' hne ≤ 1 := by
    apply Finset.max'_le
    intro y hy
    by_contra hlt
    have := Finsupp.mem_support_iff.mp hy
    apply this
    rw [dbl_apply]
    exact Finsupp.single_eq_of_ne (by omega)
  have h2 : 0 ≤ (dbl (Finsupp.single (0 : ℤ) (1 : ZMod 2))).support.min' hne := by
    apply Finset.le_min'
    intro y hy
    by_contra hlt
    have := Finsupp.mem_support_iff.mp hy
    apply this
    rw [dbl_apply]
    exact Finsupp.single_eq_of_ne (by omega)
  omega

private theorem copies_dbl_single {s : FiniteConfiguration} {k G : ℕ}
    (h : Copies (Finsupp.single (0 : ℤ) (1 : ZMod 2)) s k G) :
    Copies (dbl (Finsupp.single (0 : ℤ) (1 : ZMod 2))) (dbl s) k G := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun j => 2 * c j, fun j hj => ?_, ?_⟩
  · have := hc j hj
    rw [diam_single_zero_one] at this
    have h2 := diam_dbl_single_le
    change 2 * c j + _ + G ≤ 2 * c (j + 1)
    omega
  · rw [dbl_sum']
    exact Finset.sum_congr rfl fun j _ => dbl_translate' _ _

private theorem iterate_two_mul_dbl (f : LocalRule) (hq : f 0 0 0 = 0)
    (hA : DoubledAgree f) (x : FiniteConfiguration) (k : ℕ) :
    (finRule f hq)^[2 * k] (dbl x) =
      dbl ((finRule f90 hq90)^[k] x) := by
  rw [Function.iterate_mul]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' ((finRule f hq)^[2]) k, ih,
      Function.iterate_succ_apply' (finRule f90 hq90) k,
      finRule_two_dbl f hq hA]

/-- **The rules agreeing with rule `90` at equal adjacent cells reproduce the adjacent pair**:
two steps on a doubled state are one step of rule `90` on the half-size state
([RuleSpace] §5), so the copies of a single cell that rule `90` reaches double to copies of the
pair. -/
theorem LocalRule.DoubledAgree.reproduces (f : LocalRule) (hq : f 0 0 0 = 0)
    (hA : DoubledAgree f) :
    Reproduces (finRule f hq) (dbl (Finsupp.single (0 : ℤ) (1 : ZMod 2))) := by
  have h90 := LocalRule.LinearTaps.reproduces f90 hq90 (by decide)
  refine ⟨?_, fun N G => ?_⟩
  · intro h0
    have := congrArg (fun x => x 0) h0
    simp [dbl_apply] at this
  · obtain ⟨t, k, hk, hcop⟩ := h90.2 N G
    refine ⟨2 * t, k, hk, ?_⟩
    rw [iterate_two_mul_dbl f hq hA]
    exact copies_dbl_single hcop

/-! ## Rule `22` on configurations supported in one coset of `4ℤ` -/

/-- Rule `22` of the block is the classical package's `rule22`. -/
theorem f22_eq_rule22 : f22 = Rule22Sparse.rule22 := by
  funext a b c
  revert a b c
  decide

/-- **The instance at finite configurations**: at every even time, rule `22` from a configuration
supported in one coset of `4ℤ` is rule `90` (`Rule22Sparse.iterate_step_rule22_two_mul_eq_rule90`,
Chan-López and Martín-Ruiz 2026, §3). -/
theorem finRule_f22_iterate_two_mul_eq_f90 (s : FiniteConfiguration)
    (hs : Rule22Sparse.SupportInCoset 4 ⇑s) (j : ℕ) :
    (finRule f22 hq22)^[2 * j] s = (finRule f90 hq90)^[2 * j] s := by
  apply DFunLike.coe_injective
  rw [coe_finRule_iterate, coe_finRule_iterate, f22_eq_rule22]
  exact Rule22Sparse.iterate_step_rule22_two_mul_eq_rule90 hs j

/-- A map reproduces a pattern when its second iterate does. -/
theorem Reproduces.of_iterate_two {U : FiniteConfiguration → FiniteConfiguration}
    {p : FiniteConfiguration} (h : Reproduces (U^[2]) p) : Reproduces U p := by
  refine ⟨h.1, fun N G => ?_⟩
  obtain ⟨t, k, hk, hc⟩ := h.2 N G
  exact ⟨2 * t, k, hk, by rwa [Function.iterate_mul]⟩

/-- **Rule `22` reproduces a single cell**: its second iterate satisfies the doubling identity at
offsets `∓ 2 ^ (M + 1)`, being rule `90`'s second iterate on this coset
(`[RuleSpace] §5 Proposition 5.9`). -/
theorem reproduces_f22_single :
    Reproduces (finRule f22 hq22) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) := by
  have hp : (Finsupp.single (0 : ℤ) (1 : ZMod 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun x => x 0) h0
    simp at this
  have hs : Rule22Sparse.SupportInCoset 4 ⇑(Finsupp.single (0 : ℤ) (1 : ZMod 2)) := by
    intro i j hi hj
    have hi' : i = 0 := by
      by_contra h; exact hi (by simp [Ne.symm h])
    have hj' : j = 0 := by
      by_contra h; exact hj (by simp [Ne.symm h])
    subst hi' hj'; simp
  apply Reproduces.of_iterate_two
  refine reproduces_of_doubling_identity hp (q := 2) (b := 4) (-2) le_rfl (by omega)
    fun M t i => ?_
  rw [← Function.iterate_mul, ← Function.iterate_mul,
    finRule_f22_iterate_two_mul_eq_f90 _ hs, finRule_f22_iterate_two_mul_eq_f90 _ hs,
    show 2 * (2 ^ M + t) = 2 ^ (M + 1) + 2 * t by ring, f90_iterate_two_pow_add]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_succ]
  push_cast
  rw [add_comm]
  congr 2
  ring

/-- **Leaf: each of the fifteen rules reproduces a pattern**, by the four mechanisms:
linear taps (rules `60`, `90`, `102`, `150`), agreement with rule `90` off adjacent cells
(rules `18`, `26`, `82`, `146`, `154`, `210`, `218`), doubled agreement (rules `94`, `122`,
`126`), and the coset mechanism of rule `22`. -/
theorem reproduces_of_mem_fifteen : ReproducesOfMemFifteen := by
  intro f hq hf
  simp only [fifteen, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    first
    | exact ⟨_, LocalRule.LinearTaps.reproduces _ hq (by decide)⟩
    | exact ⟨_, LocalRule.AgreesOffAdjacent.reproduces _ hq
        (by unfold AgreesOffAdjacent; decide)⟩
    | exact ⟨_, LocalRule.DoubledAgree.reproduces _ hq (by decide)⟩
    | exact ⟨_, reproduces_f22_single⟩

/-- **The three hypotheses hold together**: the conjunction of the three hypotheses of
`reproduction_bracket`, each proved above, so the main statement is not vacuous. -/
theorem reproduction_bracket_nonvacuous :
    NotReproducesOfDiamBounded ∧ DiamBoundedOfNotGrowing ∧ ReproducesOfMemFifteen :=
  ⟨not_reproduces_of_diamBounded, diamBounded_of_not_growing, reproduces_of_mem_fifteen⟩

/-- The linear mechanism has a fixed instance: rule `60` and its single-cell pattern. -/
theorem LocalRule.LinearTaps.reproduces_nonvacuous :
    ∃ (f : LocalRule) (hq : f 0 0 0 = 0), LinearTaps f ∧
      Reproduces (finRule f hq) (Finsupp.single (0 : ℤ) (1 : ZMod 2)) :=
  ⟨f60, hq60, by decide, LocalRule.LinearTaps.reproduces f60 hq60 (by decide)⟩

/-- The one-parity mechanism has a fixed instance: rule `18` and the two cells at `0` and `2`. -/
theorem LocalRule.AgreesOffAdjacent.reproduces_nonvacuous :
    ∃ (f : LocalRule) (hq : f 0 0 0 = 0),
      AgreesOffAdjacent f ∧
      Reproduces (finRule f hq)
        (Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single 2 (1 : ZMod 2)) :=
  ⟨f18, hq18, agreesOffAdjacent_f18,
    LocalRule.AgreesOffAdjacent.reproduces _ _ agreesOffAdjacent_f18⟩

/-- The doubled mechanism has a fixed instance: rule `94` and the adjacent pair. -/
theorem LocalRule.DoubledAgree.reproduces_nonvacuous :
    ∃ (f : LocalRule) (hq : f 0 0 0 = 0), DoubledAgree f ∧
      Reproduces (finRule f hq) (dbl (Finsupp.single (0 : ℤ) (1 : ZMod 2))) :=
  ⟨f94, by decide, by decide, LocalRule.DoubledAgree.reproduces _ _ (by decide)⟩

/-! ## The class of the coset mechanism -/

/-- The backward direction: the eight rules agreeing with rule `90` off adjacent cells, and rule
`22`, have two steps equal to rule `90`'s on every configuration supported in one coset of `4ℤ`. -/
theorem iterate_two_eq_f90_on_coset_of (f : LocalRule) (hq : f 0 0 0 = 0)
    (h : AgreesOffAdjacent f ∨ f = f22) :
    ∀ s : FiniteConfiguration, Rule22Sparse.SupportInCoset 4 ⇑s →
      (finRule f hq)^[2] s = (finRule f90 hq90)^[2] s := by
  intro s hs
  rcases h with h | rfl
  · have hone : OneParity s := by
      intro i j hi hj
      rw [even_iff_two_dvd]
      have := hs i j hi hj
      omega
    exact FiniteConfiguration.OneParity.iterate_eq_f90 f h s hone 2
  · simpa using finRule_f22_iterate_two_mul_eq_f90 s hs 1

private theorem supportInCoset_single_add_single_four :
    Rule22Sparse.SupportInCoset 4
      ⇑((Finsupp.single (0 : ℤ) (1 : ZMod 2) + Finsupp.single 4 (1 : ZMod 2) :
        FiniteConfiguration)) := by
  intro i j hi hj
  simp only [add_apply, Finsupp.single_apply] at hi hj
  split_ifs at hi hj <;> first | omega | simp_all

private theorem supportInCoset_single_zero :
    Rule22Sparse.SupportInCoset 4 ⇑(Finsupp.single (0 : ℤ) (1 : ZMod 2)) := by
  intro i j hi hj
  have hi' : i = 0 := by
    by_contra h; exact hi (by simp [Ne.symm h])
  have hj' : j = 0 := by
    by_contra h; exact hj (by simp [Ne.symm h])
  subst hi' hj'; simp

/-- The finite decision behind the forward direction: the two-step images of the single cell and
of the two cells `0` and `4`, read at the cells they can differ on, force a quiescent rule into
the nine. -/
private theorem coset_class_decision :
    ∀ f : LocalRule, f 0 0 0 = 0 →
      (∀ i ∈ [(-2 : ℤ), -1, 0, 1, 2],
        (LocalRuleColumns.step f)^[2] (Pi.single (0 : ℤ) (1 : ZMod 2)) i =
          (LocalRuleColumns.step LocalRuleColumns.rule90)^[2] (Pi.single (0 : ℤ) (1 : ZMod 2)) i) →
      (∀ i ∈ [(-2 : ℤ), -1, 0, 1, 2, 3, 4, 5, 6],
        (LocalRuleColumns.step f)^[2]
            (Pi.single (0 : ℤ) (1 : ZMod 2) + Pi.single 4 (1 : ZMod 2)) i =
          (LocalRuleColumns.step LocalRuleColumns.rule90)^[2]
            (Pi.single (0 : ℤ) (1 : ZMod 2) + Pi.single 4 (1 : ZMod 2)) i) →
      AgreesOffAdjacent f ∨ (∀ a b c, f a b c = f22 a b c) := by
  decide +kernel

/-- **The class of the coset mechanism**: the quiescent rules whose two steps on every
configuration supported in one coset of `4ℤ` are rule `90`'s two steps are exactly the eight
agreeing with rule `90` off adjacent cells and rule `22`. -/
theorem iterate_two_eq_f90_on_coset_iff (f : LocalRule) (hq : f 0 0 0 = 0) :
    (∀ s : FiniteConfiguration, Rule22Sparse.SupportInCoset 4 ⇑s →
        (finRule f hq)^[2] s = (finRule f90 hq90)^[2] s) ↔
      (AgreesOffAdjacent f ∨ f = f22) := by
  refine ⟨fun H => ?_, iterate_two_eq_f90_on_coset_of f hq⟩
  have key : ∀ s : FiniteConfiguration, Rule22Sparse.SupportInCoset 4 ⇑s → ∀ i,
      (LocalRuleColumns.step f)^[2] ⇑s i =
        (LocalRuleColumns.step LocalRuleColumns.rule90)^[2] ⇑s i := by
    intro s hs i
    have := congrArg (fun t : FiniteConfiguration => (⇑t : ℤ → ZMod 2) i) (H s hs)
    rw [coe_finRule_iterate, coe_finRule_iterate] at this
    exact this
  have h1 := key _ supportInCoset_single_zero
  have h2 := key _ supportInCoset_single_add_single_four
  rw [Finsupp.coe_single] at h1
  rw [FunLike.coe_add, Finsupp.coe_single, Finsupp.coe_single] at h2
  rcases coset_class_decision f hq (fun i _ => h1 i) (fun i _ => h2 i) with h | h
  · exact Or.inl h
  · exact Or.inr (funext₃ h)

/-- The class predicate of the coset mechanism is decidable, so its subtype is a finite type. -/
instance : DecidablePred fun f : LocalRule => f 0 0 0 = 0 ∧ (AgreesOffAdjacent f ∨ f = f22) :=
  fun f => by unfold AgreesOffAdjacent; infer_instance

/-- **Nine quiescent rules carry the coset mechanism.** -/
theorem card_iterate_two_eq_f90_on_coset :
    Fintype.card {f : LocalRule // f 0 0 0 = 0 ∧ (AgreesOffAdjacent f ∨ f = f22)} = 9 := by
  decide

end ECA

/-- info: 'ECA.reproduction_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reproduction_bracket

/-- info: 'ECA.fifteen_subset_growing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.fifteen_subset_growing

/-- info: 'ECA.copies_diam_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.copies_diam_le

/-- info: 'ECA.not_reproduces_of_diamBounded' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_reproduces_of_diamBounded

/-- info: 'ECA.classify_outside_growing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ECA.classify_outside_growing

/-- info: 'ECA.diamBounded_of_not_growing' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.diamBounded_of_not_growing

/-- info: 'ECA.not_copies_three_of_twoTap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_copies_three_of_twoTap

/-- info: 'ECA.not_reproduces_single_f90_f60' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.not_reproduces_single_f90_f60

/-- info: 'ECA.LocalRule.LinearTaps.reproduces' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.LinearTaps.reproduces

/-- info: 'ECA.LocalRule.AgreesOffAdjacent.reproduces' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.AgreesOffAdjacent.reproduces

/-- info: 'ECA.LocalRule.DoubledAgree.reproduces' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.DoubledAgree.reproduces

/-- info: 'ECA.reproduces_of_mem_fifteen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reproduces_of_mem_fifteen

/-- info: 'ECA.reproduction_bracket_nonvacuous' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reproduction_bracket_nonvacuous

/-- info: 'ECA.LocalRule.LinearTaps.reproduces_nonvacuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.LinearTaps.reproduces_nonvacuous

/-- info: 'ECA.LocalRule.AgreesOffAdjacent.reproduces_nonvacuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.AgreesOffAdjacent.reproduces_nonvacuous

/-- info: 'ECA.LocalRule.DoubledAgree.reproduces_nonvacuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.LocalRule.DoubledAgree.reproduces_nonvacuous

/-- info: 'ECA.f22_eq_rule22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.f22_eq_rule22

/-- info: 'ECA.finRule_f22_iterate_two_mul_eq_f90' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.finRule_f22_iterate_two_mul_eq_f90

/-- info: 'ECA.Reproduces.of_iterate_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ECA.Reproduces.of_iterate_two

/-- info: 'ECA.reproduces_f22_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.reproduces_f22_single

/-- info: 'ECA.iterate_two_eq_f90_on_coset_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_two_eq_f90_on_coset_of

/-- info: 'ECA.iterate_two_eq_f90_on_coset_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.iterate_two_eq_f90_on_coset_iff

/-- info: 'ECA.card_iterate_two_eq_f90_on_coset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ECA.card_iterate_two_eq_f90_on_coset

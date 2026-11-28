module

public import ECA.Dilation
public import ECA.Growth

/-!
# Rescalings of a cellular automaton: rule `222` is not simulated by rule `254`

A *rescaling* of a cellular automaton, in the sense of Boyer and Theyssier ("On factor
universality in symbolic spaces", 2010: a scaled action) and of Delorme, Mazoyer, Ollinger and
Theyssier ("Bulking I", 2011: grouping and powers), groups the cells into blocks of a fixed width
and the steps into powers of the global map. Two automata are compared through a *local map* of
the grouped configurations, that is, a map each of whose blocks reads a bounded number of blocks
of its argument, and the comparison asked for here is the sub-automaton one: the map is injective
and takes the first automaton's rescaling to the second's.

* `FiniteConfiguration.IsLocalMap p p' r Φ` — `Φ` is a local map from the `p`-grouped to the
  `p'`-grouped finite configurations with locality radius `r` blocks: it takes the zero
  configuration to itself, and a block of `Φ s` reads only the `2 r + 1` blocks of `s` around it.
  The block translations are not asked to commute with `Φ`; the relation below is the weaker for
  it, so what is shown of it holds the more.
* `SimulatedUpToRescaling F G` — `F` is simulated by `G` up to rescaling: a power of `F` is taken
  to a power of `G`, through some grouping and some local map, by an injective map that commutes
  with the two powers.
  The relation is stated at finite configurations, the space the global map of a quiescent rule
  acts on here.
* `SimulatedUpToRescaling.refl` — every map of finite configurations is simulated by itself, by
  the identity.
* `FiniteConfiguration.IsLocalMap.support_subset` — a local map takes a configuration supported
  in `[0, n)` to one supported in `[-p' r, p' (n + r))`.
* `not_rescaling_f222_f254` — rule `222` is not simulated by rule `254` up to rescaling: the
  `n`-cell window holds at least `2 ^ ((n - 3) / 2)` states no power of rule `222` identifies
  (`exists_finset_injOn_iterate_f222`), their images under a local injective map conjugating a
  power of rule `222` to a power of rule `254` are as many states no power of rule `254`
  identifies, in a window whose width is a constant multiple of `n` plus a constant, and a window
  of `N` cells holds at most `(N + 1) ^ 2` states after `N` steps of rule `254`
  (`encard_image_iterate_f254_lightCone_le`).
* `not_rescaling_f222_f254_nonvacuous` — the relation is inhabited at rule `222`.

The statement is about the sub-automaton order and not the factor order: rule `254`, the
dilation, is a factor of rule `222` (`finRule_f254_finRule_f222`), and no injective map takes the
first to the second.
-/

@[expose] public section

namespace ECA

namespace FiniteConfiguration

/-- **A local map from the `p`-grouped to the `p'`-grouped finite configurations**, of locality
radius `r` blocks: it takes the zero configuration to itself, and the block `z` of the image, the
cells `p' z` to `p' (z + 1) - 1`, is read from the cells `p (z - r)` to `p (z + r + 1) - 1` of the
argument alone, whatever the rest of the argument is. -/
def IsLocalMap (p p' r : ℕ) (Φ : FiniteConfiguration → FiniteConfiguration) : Prop :=
  Φ 0 = 0 ∧ ∀ (s s' : FiniteConfiguration) (z : ℤ),
    (∀ i : ℤ, (p : ℤ) * (z - r) ≤ i → i < (p : ℤ) * (z + r + 1) → s i = s' i) →
    ∀ j : ℤ, (p' : ℤ) * z ≤ j → j < (p' : ℤ) * (z + 1) → Φ s j = Φ s' j

end FiniteConfiguration

/-- **`F` is simulated by `G` up to rescaling**: for some grouping widths `p` and `p'` and some
powers `q` and `q'`, there is an injective local map from the `p`-grouped to the `p'`-grouped
finite configurations that takes the `q`-th power of `F` to the `q'`-th power of `G`, that is,
`Φ ∘ F^[q] = G^[q'] ∘ Φ`. The widths and powers are positive. -/
def SimulatedUpToRescaling (F G : FiniteConfiguration → FiniteConfiguration) : Prop :=
  ∃ p q p' q' r : ℕ, 0 < p ∧ 0 < q ∧ 0 < p' ∧ 0 < q' ∧
    ∃ Φ : FiniteConfiguration → FiniteConfiguration,
      FiniteConfiguration.IsLocalMap p p' r Φ ∧ Function.Injective Φ ∧
        Φ ∘ F^[q] = G^[q'] ∘ Φ

/-- **A local map moves the support by a bounded number of blocks**: a configuration supported in
the cells `[0, n)` goes to one supported in `[-p' r, p' (n + r))`, a window whose width is the
constant `p'` times `n` plus the constant `2 p' r`. -/
theorem FiniteConfiguration.IsLocalMap.support_subset {p p' r : ℕ}
    {Φ : FiniteConfiguration → FiniteConfiguration}
    (hΦ : FiniteConfiguration.IsLocalMap p p' r Φ) (hp : 0 < p) (hp' : 0 < p')
    {n : ℕ} {u : FiniteConfiguration} (hu : ∀ i ∈ u.support, 0 ≤ i ∧ i < (n : ℤ))
    {j : ℤ} (hj : j ∈ (Φ u).support) :
    -((p' : ℤ) * r) ≤ j ∧ j < (p' : ℤ) * (n + r) := by
  have hne : Φ u j ≠ 0 := Finsupp.mem_support_iff.mp hj
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  have hp0' : (0 : ℤ) < p' := by exact_mod_cast hp'
  set z : ℤ := j / p' with hz
  have h1 : (p' : ℤ) * z ≤ j := Int.mul_ediv_self_le (by omega)
  have h2 : j < (p' : ℤ) * (z + 1) := by
    have := Int.lt_mul_ediv_self_add hp0' (x := j)
    nlinarith
  have hzero : ∀ i : ℤ, u i ≠ 0 → 0 ≤ i ∧ i < (n : ℤ) := fun i hi =>
    hu i (Finsupp.mem_support_iff.mpr hi)
  have key : ∀ (s' : FiniteConfiguration),
      (∀ i : ℤ, (p : ℤ) * (z - r) ≤ i → i < (p : ℤ) * (z + r + 1) → u i = s' i) →
      Φ u j = Φ s' j := fun s' h => hΦ.2 u s' z h j h1 h2
  have hlow : 0 < z + r + 1 := by
    by_contra hc
    have hc' : z + r + 1 ≤ 0 := by omega
    apply hne
    rw [key 0 (fun i _ hi => ?_), hΦ.1]
    · simp
    · by_contra hi0
      have := hzero i (by simpa using hi0)
      have : (p : ℤ) * (z + r + 1) ≤ 0 := by nlinarith
      omega
  have hup : z - r < n := by
    by_contra hc
    have hc' : (n : ℤ) ≤ z - r := by omega
    apply hne
    rw [key 0 (fun i hi _ => ?_), hΦ.1]
    · simp
    · by_contra hi0
      have := hzero i (by simpa using hi0)
      have : z - r ≤ (p : ℤ) * (z - r) := by nlinarith
      omega
  constructor
  · nlinarith
  · nlinarith

/-- The image of the cone is no larger after more than `N` steps. -/
private theorem encard_image_iterate_f254_lightCone_le_of_le {N m : ℕ} (hm : N ≤ m) :
    ((LocalRule.finRule f254 hq254)^[m] '' lightCone N 0).encard ≤ (N + 1) ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_add, Set.image_comp]
  exact (Set.encard_image_le _ _).trans (encard_image_iterate_f254_lightCone_le N)

/-- An exponential outgrows a polynomial. -/
private theorem exists_sq_lt_two_pow (a b : ℕ) : ∃ j : ℕ, (a * j + b) ^ 2 < 2 ^ j := by
  have hsq : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      calc (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        _ ≤ 2 * m ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by ring
  set C := a + b with hC
  set m := 3 * C + 4 with hm
  refine ⟨2 * m, ?_⟩
  have h1 : a * (2 * m) + b ≤ C * (2 * m + 1) := by rw [hC]; nlinarith
  have h2 : C * (2 * m + 1) < 2 ^ m := by
    have := hsq m (by omega)
    nlinarith
  calc (a * (2 * m) + b) ^ 2 ≤ (C * (2 * m + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ < (2 ^ m) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
    _ = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]

/-- **Rule `222` is not simulated by rule `254` up to rescaling**: no grouping, no powers and no
injective local map take a power of rule `222` to a power of rule `254`. The two counts that carry
it are `exists_finset_injOn_iterate_f222` and `encard_image_iterate_f254_lightCone_le`: the first
gives exponentially many states of an `n`-cell window that no power of rule `222` identifies, the
map takes them to as many states of a window of `p' (n + 2 r)` cells that no power of rule `254`
identifies, and after that many steps of rule `254` such a window holds at most quadratically
many states. -/
theorem not_rescaling_f222_f254 :
    ¬ SimulatedUpToRescaling (LocalRule.finRule f222 hq222) (LocalRule.finRule f254 hq254) := by
  rintro ⟨p, q, p', q', r, hp, hq, hp', hq', Φ, hloc, hinj, hconj⟩
  set F := LocalRule.finRule f222 hq222 with hF
  set G := LocalRule.finRule f254 hq254 with hG
  have hsemi : Function.Semiconj Φ (F^[q]) (G^[q']) := fun x => congrFun hconj x
  have hit : ∀ (k : ℕ) (u : FiniteConfiguration), Φ (F^[q * k] u) = G^[q' * k] (Φ u) := by
    intro k u
    rw [Function.iterate_mul, Function.iterate_mul]
    exact (hsemi.iterate_right k).eq u
  have hcomm : ∀ (A : ℤ) (k : ℕ) (s : FiniteConfiguration),
      G^[k] (FiniteConfiguration.translate A s) = FiniteConfiguration.translate A (G^[k] s) := by
    intro A k
    have hc : Function.Commute G (FiniteConfiguration.translate A) :=
      fun s => LocalRule.finRule_translate f254 hq254 A s
    exact fun s => (hc.iterate_left k).eq s
  have key : ∀ n : ℕ, 2 ^ ((n - 3) / 2) ≤ (p' * (n + 2 * r) + 1) ^ 2 := by
    intro n
    obtain ⟨S, hSmem, hScard, hSinj⟩ := exists_finset_injOn_iterate_f222 n
    set N := p' * (n + 2 * r) with hN
    set A : ℤ := (p' : ℤ) * r with hA
    have htr : Function.Injective (FiniteConfiguration.translate A) :=
      Finsupp.mapDomain_injective (add_left_injective A)
    have hginj : Set.InjOn (fun u => FiniteConfiguration.translate A (G^[q' * N] (Φ u))) S := by
      intro u hu u' hu' h
      have h1 : G^[q' * N] (Φ u) = G^[q' * N] (Φ u') := htr h
      rw [← hit, ← hit] at h1
      exact hSinj (q * N) hu hu' (hinj h1)
    have hmaps : (fun u => FiniteConfiguration.translate A (G^[q' * N] (Φ u))) '' (S : Set _) ⊆
        G^[q' * N] '' lightCone N 0 := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨FiniteConfiguration.translate A (Φ u), ?_, hcomm A _ _⟩
      intro i hi
      have hi' : i ∈ (Finsupp.mapDomain (· + A) (Φ u)).support := hi
      rw [Finsupp.mapDomain_support_of_injective (add_left_injective A), Finset.mem_image] at hi'
      obtain ⟨j, hj, rfl⟩ := hi'
      have h0 := hloc.support_subset hp hp' (n := n) (fun i hi => by simpa using hSmem u hu i hi) hj
      push_cast
      rw [hN]
      push_cast
      constructor <;> nlinarith [h0.1, h0.2]
    have hle : (S : Set FiniteConfiguration).encard ≤ (N + 1) ^ 2 := by
      rw [← hginj.encard_image]
      exact (Set.encard_le_encard hmaps).trans
        (encard_image_iterate_f254_lightCone_le_of_le (by nlinarith))
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    have : S.card ≤ (N + 1) ^ 2 := by exact_mod_cast hle
    exact hScard.trans this
  obtain ⟨j, hj⟩ := exists_sq_lt_two_pow (2 * p') (3 * p' + 2 * r * p' + 1)
  have hk := key (2 * j + 3)
  have h3 : (2 * j + 3 - 3) / 2 = j := by omega
  have h4 : p' * (2 * j + 3 + 2 * r) + 1 = 2 * p' * j + (3 * p' + 2 * r * p' + 1) := by ring
  rw [h3, h4] at hk
  exact absurd hk (not_le.mpr hj)

/-- **A map is simulated by itself up to rescaling**: the identity, at widths and powers `1` and
radius `0`. -/
theorem SimulatedUpToRescaling.refl (F : FiniteConfiguration → FiniteConfiguration) :
    SimulatedUpToRescaling F F :=
  ⟨1, 1, 1, 1, 0, one_pos, one_pos, one_pos, one_pos, id,
    ⟨rfl, fun s s' z h j h1 h2 => h j (by simpa using h1) (by simpa using h2)⟩,
    Function.injective_id, rfl⟩

/-- **The notion is inhabited at rule `222`**: the rule is simulated by itself, so the statement
that rule `222` is not simulated by rule `254` excludes a relation that does hold elsewhere. -/
theorem not_rescaling_f222_f254_nonvacuous :
    SimulatedUpToRescaling (LocalRule.finRule f222 hq222) (LocalRule.finRule f222 hq222) :=
  SimulatedUpToRescaling.refl _

end ECA

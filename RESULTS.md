# lean-elementary-cellular-automata: results

The catalogue behind the [front page](README.md): a summary, what the search of
other libraries found, what is proved, and the related work.

## What it holds

- **Growth.** The growing width of a rule is zero at every time or unbounded at
  every one of the 128 quiescent rules, and unbounded at exactly 54 of them
  (`growth_census`), one theorem over the Wolfram number. As the radius grows a
  typical rule grows, over any finite set of at least two states
  (`RadiusRule.tendsto_growingFraction`); and at one fixed rule of radius two no
  algorithm decides which finite configurations grow
  (`exists_not_computablePred_growingPart`), nor, from the table of a rule of
  radius one over any finite number of states, whether some configuration grows
  (`RadiusRule.not_computablePred_growingPart_ofTable`).
- **Columns, windows and rays.** At every quiescent rule whose diameter never
  grows, every column and every ray of rational speed of an orbit is
  eventually periodic; at every quiescent rule the columns between two
  eventually periodic columns are eventually periodic, and the error count of
  the best Markov predictor of a window, at any order of at least one, is at
  most the sum of its two end columns'.
- **The rays of rule `90`.** From a single cell, no ray of rational speed
  strictly between `0` and `1` is eventually periodic; the lines along which
  the orbit is eventually zero are exactly a named family; the ones on a ray
  are counted exactly at two speeds and capped by Fibonacci numbers at every
  speed.
  The single-seed statements hold at the seven other rules agreeing with
  rule 90 off adjacent cells, whose rays from a single cell are rule 90's.
  The Fibonacci cap is attained in rate at every speed `(2^m - 1)/(2^m + 1)`.
  At every speed `1 - 2^-m` the ones are polynomially few.
  Rule 60 from a single cell is rule 90 sheared, so none of its rays strictly
  between `0` and `1` is eventually periodic, nor any of its mirror rule 102's.
- **Erasure of local perturbations.** At 164 of the 256 rules, two
  configurations each of which erases every perturbation of two cells have the
  same successor, at every scale — at some of those rules because no
  configuration erases at all.
- **Reproduction and self-simulation.** Rule `90` simulates itself by a
  blocking transformation, four rules are rule `90` on doubled configurations,
  exactly seventeen quiescent rules reproduce a pattern without bound, and
  rule `106` among them is its own next level under a cell map doubling
  positions, a level blind to the host's phase within one of its steps, and
  reproduces every state on the orbit of a pair.
- **Conserved sliding block codes.** Seven quiescent tables whose support
  grows conserve a sliding block code that is not zero, seventeen conserve
  none, at eight no nonzero code is read with an injective law on the
  growing part, and at 29 more none of a window of at most seven cells.
- **The rule space itself.** The Wolfram number with its two symmetries acting
  on the dynamics, the 88 classes they generate, the permutive rules counted,
  the six rules that are injective, and the 226 shown not surjective.
- **The kernel underneath.** Nonautonomous sets, semiconjugacies, the merge
  quotient of an update and the width of its reachability preorder, over any
  carrier.

## Why it is worth having

A search of the Lean libraries and of the other provers, dated in the scope
section, found none of the statements named below in any of them; a few of the
library's smaller facts, the 88 classes among them, are proved in Lean
repositories of rule `30` begun since, which that section lists. In the literature
the same search found the growth of two rules observed by experiment and three
block mechanisms listed as computed table rows; it found no statement of the
growth dichotomy or its census, of rule `90`'s rays at every rational speed, of
the erasure classes or of the reproduction bracket. So these are proved here
for the first time as far as that search reaches, and they are proved over the
rule space — the quiescent half for growth, all 256 rules for erasure — by
classes decided on a rule's eight bits, with the counts checked by the kernel.

The classical results the proofs use — a finite system driven by an eventually
periodic input is eventually periodic, Jen's lemma on the columns between two
eventually periodic columns, rule `90`'s `2^j` identity, Pascal's triangle
modulo two and Lucas's criterion at the prime two — are in
[lean-classical-upstream](https://github.com/lividgreen/lean-classical-upstream)
(concept DOI [10.5281/zenodo.23257423](https://doi.org/10.5281/zenodo.23257423)),
which this package requires. It also requires
[lhallee/rule30-open](https://github.com/lhallee/rule30-open), pinned at a
commit, whose two mirror-column statements at rules `90` and `150` the equivalences
of `MirrorColumns.lean` are proved from; and `GrowthUndecidable.lean` and
`TableUndecidable.lean` use the universal Turing machine of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier), which comes
with the first.

## What is proved here

The short form of each result. The package has two library roots: the four
modules on nonautonomous sets stand under `Nonautonomous`, in the namespace of
that name, and the radius-one modules under `ECA`, in the namespace of that
name, whose base module `Basic.lean` names the objects they are about: a local
rule (`LocalRule`), a configuration (`Configuration`) and a finite
configuration (`FiniteConfiguration`), each an abbreviation of its type. A
name about one of these objects stands in its namespace, so dot notation
reads it on a term of that type (`LocalRule.finRule` and `LocalRule.Quiescent`
on a local rule, `FiniteConfiguration.diam` on a finite configuration), and a
theorem whose principal hypothesis is a predicate stands in that predicate's
namespace, read on a proof of it (`ZeroByEndpoints.diamBounded`). Below,
names are given without their namespaces. A
statement's number in the library's paper is given where it has one.

### Nonautonomous sets and their widths (`Nonautonomous`)

- **Nonautonomous sets, semiconjugacies and the merge quotient**
  (`MergeQuotient.lean`): a nonautonomous set is a family of fibers, one for
  each time, positively invariant under an update when the update carries each
  fiber into the next (`PositivelyInvariant`); a factor map that is a semiconjugacy onto a
  law on its values, the map allowed to depend on time
  (`Semiconj`), has fibers of its own (`imageFiber`), positively
  invariant under that law (`positivelyInvariant_imageFiber`). Two states merge
  when some common iterate identifies them (`Merges`); the quotient's induced
  law is injective with no hypothesis (`mergeLaw_injective`), the quotient map
  is a semiconjugacy at every nonautonomous set (`semiconj_merge`),
  and every such factor map with an injective law factors through it
  (`Semiconj.merges_invariant`, `exists_mergeMk_injective`);
  the merge classes represented in a fiber (`mergeFiber`) are positively
  invariant and injected fiber to fiber (`positivelyInvariant_mergeFiber`,
  `mergeFiber_injOn`). On a finite set the merge quotient is the eventual
  image. *Rule Space* Definitions 2.1 and 2.2 and Propositions
  2.5 and 2.6.

- **The width of the reachability preorder** (`ReachabilityWidth.lean`): the
  size of the largest antichain among the merge classes represented in a
  fiber, under reachability by the induced law (`width`, `ℕ∞`-valued),
  monotone in time with no hypothesis beyond positive invariance
  (`width_mono`). Counting classes is not the same thing: on the successor
  map of the naturals the classes in a fiber are unbounded while the width
  stays at one (`width_nat_succ_eq_one`), and a fast counter has classes in
  bijection with `Bool^t` at every time, with the same width
  (`mergeFiber_nat_succ_fast_clock_encard`). The width is read off a **root
  set**: a subset of a fiber that is already an antichain and which every
  class of the fiber reaches names the width exactly, with no hypothesis on
  the update (`width_eq_encard_of_is_root_antichain`; at a state-level root
  set, `width_eq_encard_of_root_set`); a root antichain always exists at a
  finite fiber (`exists_is_root_antichain_of_finite_fiber`, by a classical
  choice), and under antisymmetry it is exactly the classes of the fiber no
  other class reaches (`width_eq_encard_canonical_of_antisymm_on`), each
  hypothesis shown needed by a counterexample — the canonical set is empty at
  a finite system whose width is positive
  (`exists_canonical_set_empty_pos_width`), and the successor map on `ℤ` has
  positive width and no root antichain at all
  (`pos_width_not_exists_is_root_antichain_int_succ`). Boundary: a separation,
  not a dichotomy — a factor map with an injective law whose image of a fiber
  is an antichain under its own law can exceed the width
  (`exists_conservation_factor_extent_gt_width`), by an unbounded amount at
  width one where the map depends on the time
  (`exists_conservation_factor_extent_unbounded_width_one`; the time elapsed
  since admission, halved, does the same through a map that is not injective
  from the first stage on: `halfElapsedRead`, `semiconj_halfElapsedRead`,
  `imageFiber_halfElapsedRead_slow_clock_encard`,
  `not_injOn_halfElapsedRead`), and cannot where
  it does not (`encard_imageFiber_le_width_of_fixed`, over
  `width_imageFiber_le_of_fixed`, which takes no hypothesis on the law), the
  law's injectivity being needed
  (`exists_fixed_factor_extent_gt_width_of_not_injective`). *Rule Space*
  Propositions 2.6 to 2.8 and 2.14.

- **Forward images, and the width computed exactly at elementary cellular
  automata** (`ForwardImages.lean`, `PermutiveWidth.lean`): the nonautonomous
  set of the iterated images of a start region (`forwardImages`) has its merge
  classes, hence its width, capped by the region's own cardinality at every
  time (`width_forwardImages_le`), so a finite start region caps the width. On the finitely supported configurations of the
  line, the extreme-tap linear rules — elementary rules `90` and `150`
  (`rule90`, `rule150`) — are additive and injective (`rule90_injective`),
  spread their support by exactly one cell per step at each end, and every
  nonzero orbit eventually leaves any fixed finite region
  (`rule90_region_exit`); on the forward images of an `n`-cell region, read
  at the region itself, their width is at least `2^(n−1)`
  (`width_rule90_derived_ge`) and exactly the size of the **root set**, the
  region-supported states with no nonzero region-supported predecessor
  (`rootSet`, `width_rule90_derived_eq`), a count that closes in addition
  form, `(rootSet rule90 n).encard + 2^(n−2) = 2^n + 1` at `2 ≤ n`
  (`rootSet_encard_add`). Both facts are generic in the update and in two
  endpoint-move constants (`width_derived_eq_encard_rootSet`,
  `rootSet_encard_add_of_hyps`), the identity update the counterexample that separates
  them (`guard_id_rootSet_load_bearing`); a quiescent local rule gives a map
  on the finitely supported configurations (`finRule`), one-sided permutivity in solved
  form gives injectivity on that carrier
  (`finRule_injective_of_leftPermutive`,
  `finRule_injective_of_rightPermutive`), and four non-additive rules —
  `30`, `86`, `154`, `210` — meet the hypotheses and share the exact width,
  rule `30`'s equal to rule `90`'s (`width_rule30_derived_eq_rule90`); the
  two shifts, rules `170` and `240`, carry their own width and count at their
  true endpoint moves (`width_rule170_derived_eq`,
  `rootSet_encard_add_rule170`, `width_rule240_derived_eq`), and a counterexample
  shows quiescence and permutivity alone do not pin the class-level spread
  (`guard_rule170_max'_spread_load_bearing`). *Rule Space*
  Propositions 2.9 to 2.11. Boundary: the counts are
  additive (`ℕ∞` subtraction is truncated), the closed forms being the paper's
  restatement; the permutivity-to-injectivity route is classical; the
  cap says nothing about attainment beyond the rules named. At rule `30` the
  objects have prior art: the finite predecessor, the earliest finite
  ancestor and its age are OEIS entries A269162, A269165 and A269166
  (A. Karttunen, 2016), and Wolfram Institute's Rule30PrizeKit proves a unique
  root and age for every nonzero finite row and counts the rows of a given
  width that have a finite predecessor; what is stated here is the count at
  two endpoint-move constants and its reading as a width.
- **Orbit segments** (`OrbitSegments.lean`): the points reached within `t`
  steps from a set (`orbitSegments`) form a positively invariant family
  (`positivelyInvariant_orbitSegments`) of at most `|S|·(t + 1)` points
  (`encard_orbitSegments_le`), bounded in size from a finite set exactly
  when every orbit from it is finite (`bounded_encard_orbitSegments_iff`).
- **The growing width: six rules grow, the identity does not**
  (`GrowingWidth.lean`, `LightConeWidth.lean`): the width restricted to
  the states whose orbit has unbounded size (`GrowingPart`, `growingWidth`) —
  the part invariant and merge-saturated (`growingPart_of_merge`), the
  restricted family positively invariant (`positivelyInvariant_growingPart`), the width monotone and
  below the plain one (`growingWidth_mono`, `growingWidth_le_width`), and a
  genuine restriction: `0` against `t + 1` at the identity
  (`growingWidth_id_slow_clock_eq_zero_width_eq_succ`). Under the support
  diameter (`diam`) and along the light cone of an `n`-cell window
  (`lightCone`, of `2^(n+2t)` configurations at time `t`: `encard_lightCone`),
  an update with exact endpoint moves `(1, 1)` has the nonzero
  states as its growing part (`growingPart_eq_ne_zero`), and with a trivial
  kernel and injectivity its growing width is at least `2^(n+t−1)`
  (`two_pow_le_growingWidth_lightCone`), hence unbounded
  (`growingWidth_lightCone_unbounded`) — instantiated at rules `30`, `86`,
  `90`, `150`, `154`, `210` (`growingWidth_lightCone_unbounded_rule30`, …),
  jointly satisfiable at rule `90`, and `0` at the identity and both shifts
  (`growingWidth_lightCone_id_eq_zero`,
  `growingWidth_lightCone_rule170_eq_zero`). The plain width along the same
  cone is unbounded even at the identity, so this is the quantity that sees
  the rule. *Rule Space* Definition 2.3 and Propositions 2.12
  and 2.13. Boundary: a lower bound, not the value; the rate depends on the
  choice of the cone; the diameter is one measure of size; the part is not
  decidable in general; a separation at a hypothesis class, not genericity.

### Growth over the rule space

- **The growing width over the whole radius-one rule space: an engine without
  injectivity, and a bracket at the rule bits** (`EndpointClasses.lean`): an
  antichain of merge classes is a set of states with pairwise disjoint
  forward orbits, so at exact endpoint moves `(a, b)` with `a + b ≥ 1` on any
  update-invariant set containing every translate of one state, the
  translates in the light cone are pairwise orbit-disjoint and each is
  growing — the growing width is at least `n + 2t + 1 − diam s₀`
  (`linear_le_growingWidth_lightCone_of_invariant`), hence unbounded
  (`growingWidth_lightCone_unbounded_of_invariant`), with the six hypotheses
  jointly met at rule `202` on the right end-word set
  (`growingWidth_lightCone_unbounded_of_invariant_nonvacuous`). The moves are
  read off a rule's bits (`finRule_min'_of_leftTap`,
  `finRule_max'_of_rightHold`, `EndsOneOne.finRule_max'`, …), the
  cone is positively invariant under every quiescent rule (`positivelyInvariant_lightCone_finRule`), and a
  non-increasing diameter empties the growing part
  (`growingPart_eq_empty_of_diam_le`). Two classes of rules, each a
  disjunction of bit equations: `GrowsByEndpoints` — unbounded growing
  width at every member (`GrowsByEndpoints.growingWidth_lightCone_unbounded`),
  `52` of the `128` quiescent rules (`card_growsByEndpoints`,
  `card_quiescent`) — and `ZeroByEndpoints` — width identically `0`
  (`ZeroByEndpoints.growingWidth_lightCone_eq_zero`), `48` rules
  (`card_zeroByEndpoints`) — disjoint
  (`growsByEndpoints_zeroByEndpoints_disjoint`). *Rule Space*
  Proposition 3.1. Boundary: the bound is linear where
  the six-rule one is exponential; the `28` rules in neither class are not
  decided by these two classes (`Growth.lean` decides eighteen of them and
  `BlockCount.lean` the other ten);
  the counts are kernel decisions over the
  256-element rule type; the instances at rules `90` and `150` are at rules
  written out here, with no stated identity to `rule90` and `rule150`.
- **Zero or unbounded, by one state** (`Growth.lean`): at every quiescent
  radius-one rule, one state whose orbit has unbounded diameter gives a
  linear lower bound on the growing width along the light cone
  (`linear_le_growingWidth_lightCone_of_mem_growingPart`), so the width is
  zero at every time or unbounded (`growingWidth_lightCone_zero_or_unbounded`).
  A diameter that grows by at most a constant gives zero (`DiamBoundedBy`,
  `growingWidth_lightCone_eq_zero_of_diamBoundedBy`), and both sides pass to
  the mirror rule by reflection (`reflect`, `mirrorRule`,
  `finRule_mirrorRule_reflect`, `diamBoundedBy_mirrorRule`,
  `reflect_mem_growingPart_mirrorRule`). *Rule Space* Proposition
  3.2. Rule 106 and its mirror, rule 120, are the first rules
  between the two endpoint classes decided: the update at `f106` is injective
  (`finRule_f106_injective`), the two-cell state `seedOneOne` is the image
  of no state (`seedOneOne_notMem_range_f106`), and at an injective update
  with a left tap such a state has an orbit of unbounded diameter
  (`mem_growingPart_of_injective_of_notMem_range`), so the width is unbounded
  at both (`growingWidth_lightCone_unbounded_f106`,
  `growingWidth_lightCone_unbounded_mirror_f106`). *Rule Space*
  Proposition 3.3. Rules 38, 46, 66 and 174 and their mirrors do
  not grow: a set of pairs of end values closed under the rule, on which
  the cell past the end dies, holds every orbit's diameter within two of its
  start's (`diamBoundedBy_two_of_endClosure`, `diamBoundedBy_f38`,
  `diamBoundedBy_f46`, `diamBoundedBy_f66`, `diamBoundedBy_f174`), so the
  width is zero (`growingWidth_lightCone_eq_zero_f38` and its seven
  siblings). *Rule Space* Proposition 3.4. Rule 166 and
  its mirror, rule 180, do not grow either: every orbit's diameter is
  within one of its start's (`diamBoundedBy_f166`), by an invariant of the
  last block's parity, and the twelve rules are one statement with no
  hypothesis (`growingWidth_lightCone_middle_twelve`). *Rule Space*
  Proposition 3.5. The traffic class does not grow: at every
  rule that is one only where the traffic rule 184, mirrored, is one, a set
  cell stays or is pushed by the two cells behind it, and no orbit's diameter
  exceeds twice its start's (`diam_iterate_le_two_mul_of_traffic`), so the
  width is zero there and at the mirror
  (`growingWidth_lightCone_eq_zero_of_traffic`,
  `growingWidth_lightCone_eq_zero_mirror_of_traffic`); rules 98, 194 and 226
  are members (`f98_traffic`, `f194_traffic`, `f226_traffic`), and with
  their mirrors, rule 184 among them, six rules are decided
  (`growingWidth_lightCone_traffic_six`). The class hypothesis is needed
  (`traffic_hypothesis_load_bearing`). *Rule Space* Proposition
  3.6. Boundary: no rate of the diameter is stated at rule 106.
- **Configurations up to translation** (`TranslationClasses.lean`): the
  finite configurations up to translation (`translationSetoid`,
  `TranslationClass`), to which every quiescent rule's update descends
  (`classRule`, by `finRule_translate`) with its support diameter
  (`TranslationClass.diam`, by `diam_translate`); finitely many classes have
  each diameter (`finite_diam_le`), so a class's orbit is finite exactly when
  its configuration's diameter stays bounded
  (`finite_range_classRule_iff`), and a rule injective on finite configurations is
  injective on the classes (`classRule_injective`); the identity, table 204 (`f204`), and
  both shifts fix every class (`classRule_f204_eq_id`,
  `classRule_f170_eq_id`, `classRule_f240_eq_id`). Boundary: classical
  counting.
- **The last ten rules, by a count of blocks** (`BlockCount.lean`): a
  count that grows by one a step only where two further counted cells stand
  within a fixed distance behind stays under a line
  (`count_invariant_of_step`). Counting block starts, a rule that sets a cell
  only where its left neighbour was clear and it or its right neighbour was
  set holds every orbit's diameter within five times its start's plus five
  (`diam_iterate_le_of_leftClear`); rules 6 and 14 are members. Counting block
  ends gives the same bound at rule 142 (`diam_iterate_le_f142`); at rule 134
  long runs shorten until the update is rule 6's (`diam_iterate_le_f134`);
  at rule 74 the starts of blocks of two or more are counted after three
  steps (`diam_iterate_le_f74`). An affine diameter bound gives zero width
  (`growingWidth_lightCone_eq_zero_of_diam_le_affine`), so the ten rules —
  these five and their mirrors — do not grow
  (`growingWidth_lightCone_middle_ten`). *Rule Space* Proposition
  3.7. Boundary: no constant is shown sharp. That 54 of
  the 128 quiescent rules grow is one theorem over the Wolfram numeral
  (`growth_census`), *Rule Space* Proposition 3.8.
- **The census over the Wolfram numeral** (`WolframNumber.lean`):
  `LocalRule.ofWolfram n` is the rule with Wolfram number `n < 256`, equal to
  every hand-written rule at its number (`ofWolfram_30`, `ofWolfram_90`, …),
  with reflection and complement as maps on the numbers (`ofWolfram_mirrorNum`,
  `ofWolfram_complementNum`) and the eight additive rules counted
  (`card_additive`). A number is growing when its rule lies in the endpoint
  engine's class or is rule `106` or `120` (`Growing`), a
  decided condition, and at every quiescent number the growing width along every
  light cone is unbounded when it is growing and zero at every time when it
  is not, with 128 quiescent numbers, 54 growing and 74 not
  (`growth_census`, both branches met at rules `90` and `170` by
  `growth_census_nonvacuous`). *Rule Space* Proposition 3.8.
- **Rules of radius `r` over any set of states, and typical growth**
  (`RadiusRule.lean`, `RadiusRuleCount.lean`): a local rule of radius `r` over
  a set of states with a quiescent one (`RadiusRule`), its global map on the
  finitely supported configurations (`RadiusRule.finMap`, the radius-one map at
  two states by `RadiusRule.finMap_ofLocalRule`) and the support diameter
  (`supportDiam`). Both ends of every nonzero finite configuration move out in
  one step exactly when the rule stalls at neither end
  (`RadiusRule.endsMoveOut_iff`), and then the diameter grows by at least two
  at every step (`RadiusRule.supportDiam_iterate_ge`), met at rule `90`
  (`RadiusRule.endsMoveOut_nonvacuous`) and not at the rule copying its center
  cell (`RadiusRule.not_endsMoveOut_center`). Over `q` states the quiescent
  rules with this property are counted exactly, the fraction
  `(1 - p_r) ^ (2 (q - 1))` with `p` the recursion `stallProb`
  (`RadiusRule.card_endsMoveOut`); it is at least `1 - 4 / (r + 1)` at every
  `q` (`RadiusRule.one_sub_le_fraction_endsMoveOut`), so with at least two
  states the fraction of quiescent rules with a configuration of unbounded
  diameter tends to one as the radius grows
  (`RadiusRule.one_sub_le_growingFraction`,
  `RadiusRule.tendsto_growingFraction`). *Rule Space* Proposition 3.9.
  Boundary: a lower bound with content from radius four on; the growing width
  is not stated at a radius above one, and nothing is said of typical starts.
- **No algorithm decides which finite configurations grow**
  (`MachineRule.lean`, `GrowthUndecidable.lean`): a Turing machine of Mathlib's
  `Turing.TM0` has a quiescent rule of radius two (`RadiusRule.ofTM0`) whose
  start configuration for an input word, the word between two ends that move
  out by one cell a step (`startWord`, `ofWord`), has unbounded diameter
  exactly when the machine does not halt on the word
  (`RadiusRule.mem_growingPart_ofTM0_iff`, both sides met by
  `RadiusRule.mem_growingPart_ofTM0_both`). At the universal machine of
  [cslib-frontier](https://github.com/cslib-community/cslib-frontier) the words
  whose configuration grows are not a computable set
  (`RadiusRule.not_computablePred_growingPart_universal`), so there is one such
  rule over a finite set of states (`exists_not_computablePred_growingPart`).
  *Rule Space* Proposition 3.10; the construction is after Culik and Yu,
  *Undecidability of CA classification schemes*, Complex Systems 2 (1988).
  Boundary: one rule, its number of states not stated; the form with a rule's
  table as the input is the next entry.
- **No algorithm decides from a rule's table whether some configuration grows**
  (`WalledMachine.lean`, `TableUndecidable.lean`): a machine of `Turing.TM0`
  and a word have a quiescent rule of radius one (`RadiusRule.ofWalled`) some
  finite configuration of which has unbounded diameter exactly when the machine
  halts on the word (`RadiusRule.growingPart_ofWalled_nonempty_iff`, both sides
  met by `RadiusRule.growingPart_ofWalled_both`). A segment between two walls
  (`walledStart`) runs the machine, and when it halts writes the word again and
  moves its right wall out by one cell
  (`RadiusRule.exists_walledStart_mem_growingPart`). With the rule of radius one
  over the states `0, …, q` given by a list (`RadiusRule.ofTable`, every rule
  being one, `RadiusRule.exists_ofTable_eq`), whether it is quiescent and has
  such a configuration is not computable from `q` and the list
  (`RadiusRule.not_computablePred_growingPart_ofTable`). *Rule Space*
  Proposition 3.12. Boundary: the number of states is part of the input, so
  nothing is said at a fixed one.
- **Factors that forget something and keep a growing configuration**
  (`GrowingFactor.lean`, `BlockFactor.lean`, `BlockFactorCount.lean`): a
  semiconjugacy from some number of steps of an update onto a law that cannot
  create size (`SizeControlled`), is not injective and reaches an orbit of
  unbounded size (`IsProperGrowingFactor`) forces such an orbit on the update
  (`IsProperGrowingFactor.mem_growingPart`), so the identity and the two shifts
  have none (`not_isProperGrowingFactor_id`, `not_isProperGrowingFactor_f170`,
  `not_isProperGrowingFactor_f240`); without the control of size the conclusion
  fails (`exists_growing_law_not_sizeControlled`). By a map on blocks
  (`blockMap`), a quiescent rule of radius `r` that is not injective on finite
  configurations has one exactly when some finite configuration of it grows
  (`RadiusRule.hasProperBlockFactor_iff`), over one coarse state fewer than the
  rows (`RadiusRule.exists_blockMap_card_add_one`). The rules injective on
  finite configurations are at most the fraction `4 / q ^ r` of the quiescent
  ones (`RadiusRule.fraction_injective_le`), so a typical rule has such a
  factor as the radius grows (`RadiusRule.tendsto_properFactorFraction`). Rule
  `90`'s decimation and the dilation from rule `222` onto rule `254` are two
  (`isProperGrowingFactor_decim_f90`, `isProperGrowingFactor_dilation_f222`).
  *Rule Space* Proposition 3.11. Boundary: the factor constructed forgets one
  row of a block and is a near-copy of the rule; nothing is stated at the rules
  injective on finite configurations.
- **The symmetries of the rule space, and the permutive and bijective rules**
  (`WolframSymmetries.lean`, on `ElementaryRuleClasses.lean` of
  lean-classical-upstream): reflection of the line conjugates the step of
  every local rule to its mirror rule's, and the exchange of `0` and `1`
  conjugates it to its complement conjugate's, at every configuration of the
  line and every iterate (`lineRule_mirrorRule_reflect`,
  `iterate_lineRule_mirrorRule_reflect`, `lineRule_complement`,
  `iterate_lineRule_complement`), and so on the Wolfram number
  (`lineRule_ofWolfram_mirrorNum`, `lineRule_ofWolfram_complementNum`, with
  `iterate_lineRule_ofWolfram_mirrorNum` and
  `iterate_lineRule_ofWolfram_complementNum`).
  The number and its two maps are the classical package's
  (`ofWolfram_eq_elementaryRule`, `mirrorNum_eq_reflectNum`,
  `complementNum_eq_complementNum`), so the rules fall into 88 classes,
  counted by their least members (`card_classes_ofWolfram`), the count of Li and
  Packard (1990). Of the rules that
  are not quiescent, 64 have a quiescent complement conjugate, exactly those
  sending the all-one neighbourhood to one (`quiescent_complementNum_iff`,
  `card_quiescent_complementNum`). Sixteen rules are left-permutive, sixteen
  right-permutive, rules 90, 105, 150 and 165 both, and 28 one or the other
  (`card_leftPermutive`, `card_rightPermutive`, `permutive_both`,
  `card_permutiveEnd_ofWolfram`); the mirror carries one kind to the other
  (`rightPermutive_mirrorNum`), and the count over the numbers is the count
  over all rules, the numeral being a bijection (`ofWolfram_bijective`,
  `card_permutiveEnd_eq_card_numbers`). Six rules are written out and are
  bijections of the configurations of the line, each with its inverse: the
  identity, rule 204, the two shifts, rules 170 and 240, and those three
  followed by the exchange of `0` and `1`, rules 51, 85 and 15
  (`lineRule_ofWolfram_204`, `lineRule_ofWolfram_170`, `lineRule_ofWolfram_240`,
  `lineRule_ofWolfram_51`, `lineRule_ofWolfram_85`, `lineRule_ofWolfram_15`,
  `bijective_lineRule_ofWolfram_204` and its five siblings); at the identity the
  growing width along the light cone is zero at every time
  (`growingWidth_lightCone_ofWolfram_204_eq_zero`). In no paper. Boundary: the
  conjugations are on all configurations of the line, where the growth
  statements are on finitely supported ones, so no growth statement is
  carried to a rule that is not quiescent. Among the quiescent rules, the map
  on finitely supported configurations keeps the number of set cells of every
  state exactly at rules 170, 184, 204, 226 and 240
  (`card_support_finRule_ofWolfram_iff`), an instance of the classical package's
  statement in `NumberConservation.lean`, the list of Boccara and Fukś (1998);
  and never increases it exactly at the rules below one of those five
  (`card_support_finRule_ofWolfram_le_iff`), an instance of the same module's.
- **Which rules are injective, and which are not surjective**
  (`Surjectivity.lean`, data in `SurjectivityCert.lean`): a word has no
  preimage word when the set of pairs of the last two cells of a preimage,
  advanced one letter at a time, ends empty (`hasNoPreimage`), and then no
  configuration of the line has it in its image at any place
  (`hasNoPreimage_sound`), so the rule is not surjective
  (`not_surjective_of_hasNoPreimage`). The kernel checks such a word, of
  length at most nine, at each of the 226 rules that are not permutive at an
  end and are not rule 51 or rule 204 (`orphans_pass`, `orphans_length_le`,
  `mem_orphans_iff`, `orphans_length`, `orphans_nodup`), so none of them is
  surjective
  (`not_surjective_lineRule_ofWolfram`). Two distinct words of one length whose
  cyclic neighbourhoods have equal values under the rule (`isCollision`) give
  two spatially periodic configurations with one image, so the rule is not
  injective (`not_injective_of_collision`); the kernel checks such a pair, of
  period at most four, at each of the 250 rules outside 15, 51, 85, 170, 204
  and 240 (`collisions_pass`, `collisions_length_le`, `mem_collisions_iff`,
  `not_injective_lineRule_ofWolfram`). With the six bijections, a rule is
  injective on the configurations of the line exactly when it is one of those
  six, and bijective exactly then (`injective_lineRule_ofWolfram_iff`,
  `bijective_lineRule_ofWolfram_iff`). In no paper. The lengths of the shortest
  words with no preimage were first tabulated by Wolfram (1986), Table 9.
  Boundary: the 28 permutive rules other than the two shifts and their
  complements are not shown surjective here; that nine is the least bound on
  a word's length is not stated; the lists are data the kernel checks.

### Columns, windows and rays

- **The observed column is eventually periodic wherever the diameter never grows**
  (`ObservedColumn.lean`): the column an observer reads at one cell along an
  orbit (`observedColumn`) is eventually periodic at every quiescent rule
  whose diameter never grows (`eventuallyPeriodic_observedColumn_of_diam_le`)
  — the pattern up to translation ranges over a finite set, so it recurs
  with a drift, and the column is periodic at zero drift and eventually `0`
  otherwise — hence at every zero-class rule
  (`ZeroByEndpoints.eventuallyPeriodic_observedColumn`); in the contrapositive,
  a column that is not eventually periodic forces the diameter to grow at
  some step of that seed's own orbit
  (`exists_diam_lt_iterate_of_not_eventuallyPeriodic`). The hypotheses are
  met at the shift `170` with its center column written out
  (`observedColumn_f170_single`), and the diameter hypothesis is needed
  at rule `30` (`diam_lt_finRule_f30_single`). The converse fails at a
  checked witness: rule `90` is in the growing class and its single-seed
  center column is `1` then `0` forever (`observedColumn_f90_single`).
  The rational ray at speed `p/q` reads the cell `e + ⌊pt/q⌋` at step `t`
  (`observedRationalRay`), the column at speed zero
  (`observedRationalRay_zero`); at every quiescent rule whose diameter never
  grows every rational ray is eventually periodic
  (`eventuallyPeriodic_observedRationalRay_of_diam_le`), reading one relative
  cell of the drifting pattern forever when its speed is the drift and zero
  forever otherwise, hence at every zero-class rule
  (`ZeroByEndpoints.eventuallyPeriodic_observedRationalRay`), the
  hypotheses met at the shift at speed one half
  (`eventuallyPeriodic_observedRationalRay_of_diam_le_nonvacuous`). The
  column's statements are *Rule Space* Remark 4.1, the rational ray as *Rule Space* Proposition 4.4. Boundary:
  existence of a
  period only, no bound on it or on the onset; one column or ray, not the
  configuration; beyond that one column of rule `90`, this module says nothing
  about the column or any ray at a rule whose diameter grows, rule `30`'s
  included.
- **Driven columns: what is eventually periodic at every rule, and a column
  that is not** (`ObservedRays.lean`, on `DrivenColumns.lean` and
  `LocalRuleColumns.lean` of lean-classical-upstream): a sequence in a finite type whose next
  value is, from some step on, a fixed function of its value and of an
  eventually periodic input is eventually periodic
  (`eventuallyPeriodic_of_driven`). For the rules' maps this gives, at
  every quiescent rule and every finitely supported state: a window of
  adjacent cells is eventually periodic exactly when the columns at its two
  end cells are (`eventuallyPeriodic_observedWindow_iff`), so the columns
  between two eventually periodic columns are eventually periodic
  (`eventuallyPeriodic_observedColumn_between`); and the rays that move one
  cell a step, in either direction and from every start cell, are
  eventually periodic (`eventuallyPeriodic_observedRay_one`,
  `eventuallyPeriodic_observedRay_neg_one`). At rule `90`, `2^j` steps of
  the rule send a state `s` to `i ↦ s(i − 2^j) + s(i + 2^j)`
  (`iterate_two_pow_f90`), and the single seed's column at cell `1` is not
  eventually periodic
  (`not_eventuallyPeriodic_observedColumn_f90_single_one`): it is live at
  every step `2^(j+1) − 1` and dead strictly between
  (`observedColumn_f90_single_one_live`,
  `observedColumn_f90_single_one_dead_between`). One eventually periodic end column does not
  make the column beside it so
  (`eventuallyPeriodic_observedColumn_between_guard`), and the rays'
  statement fails at velocity zero
  (`not_eventuallyPeriodic_observedRay_zero_f90`). The interior, the
  `2^j` identity and the column's non-periodicity are instances of the
  classical package's statements for any local rule on every configuration
  of the line (`coe_finRule_iterate`). *Rule Space*
  Proposition 4.2. Its column at cell `1` is also
  one equality, live exactly at the steps `t` with `t + 1 = 2^j` for some
  `j ≥ 1` (`observedColumn_f90_single_one`), and the driven interior's
  hypotheses are met together at the shift
  (`eventuallyPeriodic_observedColumn_between_nonvacuous`). Boundary:
  existence of a period only; velocities `1` and `−1` only; nothing about
  any other column of rule `90`, any other seed, or any column of another
  growing rule.
- **At most one eventually periodic column at a rule permutive at a moving
  end** (`PermutiveColumns.lean`, on `LocalRuleColumns.lean` of
  lean-classical-upstream; classical, Jen 1990, Proposition 3): at a quiescent
  rule that is left-permutive with `001 ↦ 1`, from every nonzero finitely
  supported state two cells whose columns are eventually periodic are the same
  cell (`LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive`),
  and likewise at a right-permutive rule with `100 ↦ 1`
  (`LocalRule.eventuallyPeriodic_observedColumn_unique_of_rightPermutive`); so
  no window of two or more adjacent cells is eventually periodic there
  (`LocalRule.not_eventuallyPeriodic_observedWindow_of_leftPermutive`,
  `LocalRule.not_eventuallyPeriodic_observedWindow_of_rightPermutive`), stated
  at rules `30` and `86` (`not_eventuallyPeriodic_observedWindow_f30`,
  `not_eventuallyPeriodic_observedWindow_f86`). The left form's hypotheses hold
  together at rule `90` from the single seed
  (`LocalRule.eventuallyPeriodic_observedColumn_unique_of_leftPermutive_nonvacuous`).
  Duplicated at rule `30`: Wolfram Institute's
  [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit), which
  this package already has through `lhallee/rule30-open`, proves that no two
  different columns of rule `30` are both eventually periodic from every
  configuration with a leftmost set cell; the statement here is over the class
  of rules and over this package's carrier, and does not use it.
- **Three classes of eventually periodic columns** (`ObservedColumnClasses.lean`):
  at a quiescent rule with `f(0, 0, 1) = 0` and `f(0, 1, 0) = f(0, 1, 1) = 1`
  the column at a finite seed's leftmost set cell reads `1` at every step
  (`observedColumn_min_eq_one_of_frozenLeftEdge`, its conclusion failing at
  rule 90, `observedColumn_min_frozenLeftEdge_guard`); at a rule that does not
  read one neighbour every column from every finite seed is eventually
  periodic (`eventuallyPeriodic_observedColumn_of_left_unread`,
  `eventuallyPeriodic_observedColumn_of_right_unread`, at rules 102 and 60
  `eventuallyPeriodic_observedColumn_f102` and
  `eventuallyPeriodic_observedColumn_f60`); and a rule equal to its mirror
  keeps a seed's mirror symmetry about a cell (`finRule_iterate_mirror`), so
  that cell's column reads `0` from step one on at rule 90 and the seed's
  value at rule 150 (`observedColumn_f90_eq_zero_of_mirror`,
  `observedColumn_f150_eq_of_mirror`). The converse of the last is the next
  item. *Rule Space* Proposition 4.5.
- **The mirror columns** (`MirrorColumns.lean`): a sequence that copies itself
  on blocks of powers of two and misses the copy at one corner of infinitely
  many blocks is not eventually periodic
  (`not_eventuallyPeriodic_of_two_pow_blocks`); at rules 90 and 150 a column
  from a finite seed is eventually periodic exactly when the seed is
  mirror-symmetric about its cell (`eventuallyPeriodic_observedColumn_f90_iff`,
  `eventuallyPeriodic_observedColumn_f150_iff`), at the rules agreeing with
  rule 90 off adjacent cells from a seed of one parity
  (`eventuallyPeriodic_observedColumn_iff_of_oneParity`), and, in one
  direction, at the doubled-agreeing rules from a doubled seed
  (`not_eventuallyPeriodic_observedColumn_dbl`), where from the doubled state
  of a nonzero finite state no column at any cell is eventually periodic
  (`not_eventuallyPeriodic_observedColumn_dbl_of_ne_zero`), the seed `11`
  among its instances; so a seed of two set cells or
  more has a column at its leftmost set cell that is not eventually periodic
  at each (`not_eventuallyPeriodic_observedColumn_min_f90` and its three
  siblings); a seed whose orbit reaches a state of one parity is decided by
  that state (`eventuallyPeriodic_observedColumn_iff_of_iterate_oneParity`),
  with seven seeds each at rules 18 and 146
  (`not_eventuallyPeriodic_observedColumn_f18_reaches_oneParity`,
  `not_eventuallyPeriodic_observedColumn_f146_reaches_oneParity`). Boundary:
  no period or onset; an odd cell of a doubled state and a seed with adjacent
  set cells whose orbit is not shown to reach one parity are not decided.
  *Rule Space* Proposition 4.8.
- **A stretch at two seams** (`StretchColumns.lean`): the stretch of a
  configuration shifts it left of one cell and right of another and keeps it
  between (`stretch`); if one period of a quiescent rule takes a finite seed's
  state to its stretch, and the state agrees with its shifts near the two
  seams, every column of the orbit is eventually periodic
  (`eventuallyPeriodic_observedColumn_of_stretch`), with its instance at
  rule 50 from the single seed
  (`eventuallyPeriodic_observedColumn_wolframRule50_single`).
  *Rule Space* Proposition 4.6.
- **The stretch census** (`StretchColumns.lean`, `StretchCensus.lean`,
  `StretchCensusData.lean`): the stretch's hypotheses decided from a seed
  list (`listSeed`, `stretchCheck`), an accepted check making every column
  eventually periodic (`eventuallyPeriodic_observedColumn_of_stretchCheck`),
  and every column eventually periodic at the thirty-two tables of
  `stretchTables` from the sixteen seeds of diameter at most five of
  `smallSeeds` (`eventuallyPeriodic_observedColumn_stretchCensus`), by
  certificates the kernel decides one table at a time. *Rule Space*
  Proposition 4.7. Boundary: a finite census; no seed outside the list.
- **A blocking window** (`BlockingWindow.lean`): a window whose words step alike under every
  pair of outside cells and return to an earlier word, a blocking word in the literature's sense,
  decided from a seed list (`blockingCheck`), has every column at its cells eventually periodic
  (`eventuallyPeriodic_observedColumn_of_blockingCheck`); the check rejects where the outside
  cells matter (`blockingCheck_f90_single_eq_false`). The column at cell `0` is eventually
  periodic at the twenty-five pairs of `blockingPairs`, tables 94 and 218
  (`eventuallyPeriodic_observedColumn_blockingCensus`). *Rule Space* Proposition 4.12. Boundary:
  sufficient and not necessary; one column at the listed pairs.
- **Rule 90's triangle with a frame at its edge** (`TriangleFrame.lean`): at a rule agreeing with
  rule 90 off adjacent cells and sending `011` to `0`, a seed whose one-sided edge frame
  (`triangleFrameStep`, `triangleFrameOrbit`) keeps the edge set agrees with rule 90 from its
  leftmost cell up to the edge (`triangleFrame_agrees`), so its column there is clear from step
  one (`observedColumn_eq_zero_of_triangleFrame`); mirrored, at a rule sending `110` to `0`, a
  column left of the seed's rightmost cell is not eventually periodic
  (`not_eventuallyPeriodic_observedColumn_of_triangleFrame_mirror`). Decided by a certificate on
  the frame's finite orbit (`TriangleFrameCert`), the leftmost column at fifteen seeds of tables
  82 and 210 is eventually periodic (`eventuallyPeriodic_observedColumn_min_f82_triangle`,
  `eventuallyPeriodic_observedColumn_min_f210_triangle`) and at fifteen of tables 26 and 154 is
  not (`not_eventuallyPeriodic_observedColumn_min_f26_triangle`,
  `not_eventuallyPeriodic_observedColumn_min_f154_triangle`). *Rule Space* Proposition 4.13.
  Boundary: sufficient and not necessary; one column at the listed pairs.
  With a one-parity anchor in place of the single cell — a state agreeing up to its edge with a
  state of one parity whose frame keeps the edge set (`triangleFrame_agrees_of_oneParity`) — a
  column is eventually periodic exactly where the anchor is mirror-symmetric about its cell
  (`eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity` and its mirror
  `eventuallyPeriodic_observedColumn_iff_of_triangleFrame_oneParity_mirror`), which decides the
  leftmost column, not eventually periodic, at the eighteen other seeds of diameter at most five
  not of one parity at the four tables
  (`not_eventuallyPeriodic_observedColumn_min_f82_parityAnchor`,
  `not_eventuallyPeriodic_observedColumn_min_f210_parityAnchor`,
  `not_eventuallyPeriodic_observedColumn_min_f26_parityAnchor`,
  `not_eventuallyPeriodic_observedColumn_min_f154_parityAnchor`). *Rule Space* Proposition 4.14.
- **Rule 22's two-cell law** (`Rule22TwoCells.lean`): at rule 22 a finite state
  whose set cells span an interval, set at the two cells at each end, with no two
  adjacent clear cells and no isolated set cell inside, is sent to the two cells
  just outside it (`finRule_f22_eq_ends`); the single cell is at step `2^m - 1`,
  `m ≥ 2`, the pattern set where the distance is at most `2^m - 1` and not a
  multiple of four (`pattern22`, `iterate_f22_single`), which splits into the two
  cells `2^m` to either side (`finRule_f22_pattern22`); at any quiescent rule,
  orbits more than twice the time apart add (`iterate_finRule_add_of_separated`);
  and two cells at distance `2^j - e`, `e ≤ 2`, `j ≥ 2`, are after `2^(j-1)` steps
  two cells `2^(j-1)` further out each (`iterate_f22_two_cells`,
  `iterate_f22_two_cells_pow`). From the seed `11` the column at cell 0 is set
  exactly at the steps `2^k - 2` (`observedColumn_f22_eleven_eq_one_iff`), and
  from seven seeds of diameter at most five the column at cell 0 is not
  eventually periodic (`not_eventuallyPeriodic_observedColumn_f22_twoCells`).
  *Rule Space* Proposition 4.16.
- **Rule 22's frames of two more seeds** (`Rule22SeedFrames.lean`): from the
  seed `10101` the state at every step `2^k + 2`, `k ≥ 3`, is the three cells
  `-2`, `2` and `6` moved `2^k` to either side, two steps of rule 22 being rule
  90's on one coset of `4ℤ` (`iterate_f22_seed10101_two_pow_add_two`); from the
  seed `11101` the state at every step `2^k`, `k ≥ 3`, is the seed moved `2^k` to
  the left beside the one cell `2^k + 4` (`iterate_f22_seed11101_two_pow`). The
  columns at cell 0 these frames fix are given exactly
  (`observedColumn_f22_seed10101_eq_one_iff`,
  `observedColumn_f22_seed11101_eq_one_iff`) and neither is eventually periodic
  (`not_eventuallyPeriodic_observedColumn_f22_seedFrames`). *Rule Space*
  Proposition 4.17.
- **Rule 22's frame of the seed `1101`** (`Rule22Seed1101.lean`): the seven
  cells `-11, -3, 1, 5, 9, 13, 17`, on one coset of `4ℤ`, are at every step `2^k`,
  `k ≥ 4`, themselves moved `2^k` to either side
  (`iterate_f22_seed1101_right_end_two_pow`), and the ten cells
  `-14, -13, -12, -10, -2, 2, 6, 10, 14, 18` are themselves moved `2^k` to the left
  beside their last seven moved `2^k` to the right
  (`iterate_f22_seed1101_left_end_two_pow`); from the seed `1101` the state at every
  step `2^k + 14`, `k ≥ 5`, is the ten cells moved `2^k` left beside the seven moved
  `2^k` right (`iterate_f22_seed1101_two_pow_add_fourteen`). The column at cell 0 is
  given exactly (`observedColumn_f22_seed1101_eq_one_iff`) and is not eventually
  periodic (`not_eventuallyPeriodic_observedColumn_f22_seed1101`). *Rule Space*
  Proposition 4.18.
- **Three more columns of rule 22** (`Rule22MoreSeeds.lean`): a step of rule 22
  commutes with the reflection (`finRule_f22_reflect`); the column at cell 0 is set
  exactly at the steps 0 and 1 from the single cell
  (`observedColumn_f22_single_eq_one_iff`) and at 0, 1 and 3 from `10111`
  (`observedColumn_f22_seed10111_eq_one_iff`), both eventually periodic
  (`eventuallyPeriodic_observedColumn_f22_single`,
  `eventuallyPeriodic_observedColumn_f22_seed10111`), and from `1011` it is given
  exactly (`observedColumn_f22_seed1011_eq_one_iff`) and is not eventually periodic
  (`not_eventuallyPeriodic_observedColumn_f22_seed1011`). *Rule Space*
  Proposition 4.28.
- **Rule 22's frame of the seed `1111`** (`Rule22Seed1111.lean`): the five
  cells `-16, -15, -14, -12, 16` are at every step `2^k`, `k ≥ 2`, themselves moved
  `2^k` to the left beside the cells `-12` and `16` moved `2^k` to the right
  (`iterate_f22_seed1111_left_end_two_pow`), and their mirror image about `3/2`, the
  cells `-13, 15, 17, 18, 19`, likewise to the right
  (`iterate_f22_seed1111_right_end_two_pow`); from the seed `1111` the state at every
  step `2^k + 16`, `k ≥ 5`, is the first five cells moved `2^k` left beside the
  second five moved `2^k` right (`iterate_f22_seed1111_two_pow_add_sixteen`). The
  column at cell 0 is given exactly (`observedColumn_f22_seed1111_eq_one_iff`) and is
  not eventually periodic (`not_eventuallyPeriodic_observedColumn_f22_seed1111`).
  *Rule Space* Proposition 4.29.
- **The census of leftmost columns** (`LeftmostColumnCensus.lean`): the quiescent
  tables below 256 growing by their endpoints are exactly fifty-two
  (`mem_leftmostCensusTables_iff`), and at each of them and each of the sixteen seeds of
  diameter at most five, tables 30 and 86 and the seeds `11001` and `10011` of table 22
  aside (`leftmostCensusExcepted`), the column at cell 0 is eventually periodic exactly
  where the listed answer says so (`leftmostPeriodic`,
  `eventuallyPeriodic_observedColumn_leftmost_census`), at 632 of the 798 pairs
  (`leftmost_census_counts`). The statement gathers the column results above, one
  table at a time. *Rule Space* Proposition 4.30.
- **Rule 182 on states set at every cell of one parity** (`Rule182Domain.lean`):
  a finite state supported in `[a, b]`, `b - a` even, set at every cell of
  `[a, b]` of the parity of `a`, runs under rule 182 as `1` plus rule 90 from its
  source, the cells `a - 1` and `b + 1` with the clear cells of `[a, b]`
  (`FiniteConfiguration.oneParitySource`, `iterate_f182_eq_of_parity`), so a
  column is eventually periodic exactly where the source is mirror-symmetric
  (`eventuallyPeriodic_observedColumn_f182_iff`). Deleting a column commutes with
  a step under four local conditions (`FiniteConfiguration.deleteColumn`,
  `finRule_f182_deleteColumn`), and with every step at the center of a
  symmetric such state, whose deletion has no eventually periodic column
  (`iterate_f182_deleteColumn`,
  `not_eventuallyPeriodic_observedColumn_f182_deleteColumn`); a block of
  `2^m - e` ones, `e` in `{1, 2}`, is `2^(m-1)` cells wider on each side after
  `2^(m-1)` steps (`iterate_f182_block`). From fourteen seeds of diameter at
  most four the column at cell 0 is eventually periodic exactly from the single
  cell (`eventuallyPeriodic_observedColumn_f182_census`). The mechanism, rule 90
  on one parity, is Grassberger's (1982) and Letourneau's (2010). *Rule Space*
  Proposition 4.20.
- **Closed forms and leftmost columns of the census** (`CensusClosedForms.lean`):
  at rules 18 and 146 a state of one parity on each side of a wall pinned at the
  cells 1 and 2 by its mirror symmetry runs as rule 90 on each side
  (`FiniteConfiguration.kinkFold`, `iterate_kinkFold`), which decides the seed
  `1111` at rule 146 (`not_eventuallyPeriodic_observedColumn_f146_one_one_one_one`);
  four seeds at rules 94 and 126 are a doubled state moved one cell after one step
  (`not_eventuallyPeriodic_observedColumn_doubled_census`); at a rule sending
  `(a, 0, c)` to `a` or `c` and `010` to `0` a state of one parity grows as a
  dilation (`iterate_apply_of_oneParity_dilation`), which makes four columns of
  rule 122 eventually periodic (`eventuallyPeriodic_observedColumn_f122_census`);
  and at rules 126 and 122 a state doubled toward its center from a symmetric row
  runs as rule 90 at half speed (`FiniteConfiguration.dblCenter`,
  `iterate_f126_two_mul_dblCenter`, `iterate_f122_two_mul_dblCenter`), which
  decides nine more seeds (`not_eventuallyPeriodic_observedColumn_dblCenter_census`),
  and two seeds at rule 126 that are not mirror-symmetric reach the state a
  symmetric one does (`not_eventuallyPeriodic_observedColumn_f126_merged_census`,
  *Rule Space* Proposition 4.22).
  Rule 18 on one parity as rule 90 is Grassberger's (1982). *Rule Space*
  Proposition 4.21.
  At a rule sending `010` to `0` and `001` and `101` to `1`, a lone cell two
  cells left of a finite body moves one cell left a step while the body runs as
  if it were absent (`iterate_finRule_add_single_left`), and mirrored on the right
  (`iterate_finRule_add_single_right`), which decides the seven seeds of diameter
  at most five left at rule 122, none eventually periodic at its leftmost cell
  (`not_eventuallyPeriodic_observedColumn_f122_lone_census`). *Rule Space*
  Proposition 4.23.
- **Rule 126 from `10111` at every power of two** (`Rule126Powers.lean`): from the
  seed `10111` the state at every step `2^k`, `k ≥ 3`, is a pair, a long run and a
  run of four (`iterate_f126_seed10111_two_pow`), proved through the conjugacy of
  rule 126 to rule 18 by one step of rule 102, where two triples of opposite parity
  run as rule 90 until they meet; a run of set cells turns clear inward at speed
  one (`iterate_f126_eq_zero_of_run`); so the leftmost columns of `10111` and of
  its mirror `11101` are not eventually periodic
  (`not_eventuallyPeriodic_observedColumn_f126_powers_census`). *Rule Space*
  Proposition 4.24.
- **Rule 182 from `1011` at every power of two** (`Rule182Powers.lean`): from the
  seed `1011` the state at every step `2^k`, `k ≥ 3`, is a short end, a long run and
  a short end (`iterate_f182_seed1011_two_pow`), proved by cutting it into two states
  with one parity set, each carried by rule 90 through the closed form of
  `Rule182Domain.lean`, until they meet; a run of set cells between two clear cells
  shrinks inward at speed one (`iterate_f182_of_run`); so the leftmost columns of
  `1011` and of its mirror `1101` are not eventually periodic
  (`not_eventuallyPeriodic_observedColumn_f182_powers_census`). *Rule Space*
  Proposition 4.25.
- **The stretch decided on numbers, and rule 110 from three seeds** (`StretchNat.lean`):
  the hypotheses of the stretch theorem decided on two natural numbers, the states at
  two steps with one bit a cell (`natStretchCheck`); an accepted check makes every
  column eventually periodic (`eventuallyPeriodic_observedColumn_of_natStretchCheck`),
  and it agrees with the check on lists at rule 50 from the single seed
  (`natStretchCheck_wolframRule50_eq_stretchCheck`). At rule 110 from the seeds `101`,
  `1111` and `11001` it accepts at step 600 with period 160, so every column of those
  orbits is eventually periodic
  (`eventuallyPeriodic_observedColumn_wolframRule110_seed101`,
  `eventuallyPeriodic_observedColumn_wolframRule110_seed1111`,
  `eventuallyPeriodic_observedColumn_wolframRule110_seed11001`), and from `11` it
  rejects there (`natStretchCheck_wolframRule110_seed11`). *Rule Space*
  Proposition 4.26.
- **A certificate by pieces, and rule 110 from the sixteen small seeds** (`Pieces.lean`,
  `PiecesNat.lean`, `Rule110Pieces.lean`, `Rule110PiecesData.lean`): a configuration
  that is pieces between spatially periodic backgrounds, each piece moved a fixed
  number of cells left by a fixed number of steps, the backgrounds wide enough, the
  speeds falling from left to right and the last piece at rest, has every column
  eventually periodic (`eventuallyPeriodic_column_of_pieces`); the hypotheses are
  decided on natural numbers for the state a seed reaches at a step
  (`natPiecesCheck`, `eventuallyPeriodic_observedColumn_of_natPiecesCheck`). At rule
  110 the check accepts a certificate at each of the thirteen seeds of diameter at
  most five that the stretch leaves, so every column from each of the sixteen is
  eventually periodic (`eventuallyPeriodic_observedColumn_wolframRule110_smallSeeds`),
  and it rejects the single seed's certificate with one shift raised
  (`natPiecesCheck_wolframRule110_seed1_raised_shift`). *Rule Space* Proposition 4.27.
- **The supercell rule over any alphabet** (`CoarseGrainingAlphabet.lean`): the
  supercell rule and its congruences read over any alphabet, the rows shortened by
  their end cells at each step (`superRuleOn`, `IsSuperCongruenceOn`), agree with
  the binary ones (`superRuleOn_eq_superRule`, `isSuperCongruenceOn_iff`); over
  three states the rule `(1 + c^2) a + c` is permutive at its left end, its local
  maps generate the whole symmetric group, it ignores its middle cell, and at size
  2 its supercell rule has a congruence neither the equality nor total
  (`rule3`, `rule3_counterexample`). *Rule Space* Proposition 5.50.
  Two more rules over three states, `middleRule2` and `middleRule3`, are
  permutive at their left end with the whole symmetric group as local group,
  read their middle cell, are not affine, and have a congruence neither the
  equality nor total at size 2 (`middleRule2_counterexample`,
  `middleRule3_counterexample`). A rule's `N`-th power is read as a rule of
  radius `N` on a window of `2N + 1` cells (`powerRuleOn`), cell `j` of the
  supercell rule is that power on a window of the three rows
  (`superRuleOn_eq_powerRuleOn`), and the square of `middleRule2` and the cube
  of `middleRule3` do not depend on the window's second cell
  (`ReadsSecondCell`, `not_readsSecondCell_middleRule2`,
  `not_readsSecondCell_middleRule3`). *Rule Space* Proposition 5.51.
  A third rule, `middleRuleEvery`, meets the same conditions and has a
  congruence at size 2 with two classes, while its `N`-th power reads the
  window's second cell at every `N ≥ 1`
  (`powerRuleOn_middleRuleEvery_window`, `readsSecondCell_middleRuleEvery`,
  `middleRuleEvery_counterexample`). *Rule Space* Proposition 5.52.
- **A common fixed state gives a congruence at every size**
  (`CoarseGrainingFixedState.lean`): at a
  rule over any alphabet whose maps of the first input are injective and all fix
  one state `p`, cell `j` of the supercell rule's image holds `p` exactly when cell
  `j` of the left row does (`superRuleOn_eq_iff_of_fixed`), so holding `p` at the
  same cells is a congruence at every size (`isSuperCongruenceOn_fixedPattern`),
  and with two other states it gives one neither the equality nor total at every
  size from one (`exists_nontrivial_superCongruenceOn_of_fixed`); over three
  states the rule `(1 + b^2)(1 + c^2) a` is an instance (`fixedStateRule3`,
  `fixedStateRule3_counterexample`). *Rule Space* Proposition 5.53.
  At every size and over any alphabet the equivalence generated by joining a row
  to its images under the first-slot maps is a congruence
  (`isSuperCongruenceOn_firstSlotEqvGen`), so where some such map moves a row and
  the maps do not connect all rows a congruence neither the equality nor total
  exists (`exists_nontrivial_superCongruenceOn_of_firstSlot`). *Rule Space*
  Proposition 5.54.
- **Affine rules over three states coarse-grain** (`CoarseGrainingAffine.lean`):
  over any alphabet the supercell rule is the `N`-th iterate of the rule on the
  line, read at the cell of the middle row (`superRuleOn_eq_iterate_step`,
  `iterate_rowStepOn_getD`, `rowToLine`); at an affine rule over `ZMod 3`
  (`affineRule3`) and `3^M` cells, cell `j` of the image is the rule's linear
  combination of cell `j` of the three rows plus a constant, by the Frobenius
  identity in characteristic three (`superRuleOn_affineRule3_three_pow`), so the
  agreement at one cell is a congruence (`isSuperCongruenceOn_cellAgree_affineRule3`),
  neither the equality nor total from three cells
  (`exists_nontrivial_superCongruenceOn_affineRule3`). The rule `a + b`
  (`addRule3`, `addRule3_eq`) has only trivial congruences at one and two cells
  and a nontrivial one at three (`isSuperCongruenceOn_trivial_addRule3`,
  `addRule3_counterexample`). *Rule Space* Proposition 5.55.
- **The Markov error count: a predictor on the last symbols, and what bounds
  its errors** (`MarkovErrorCount.lean`): a sequence is eventually exact at
  order `k` when one fixed function of its last `k` symbols gives the next
  symbol from some step on (`EventuallyExact`). An eventually periodic
  sequence is eventually exact at some order
  (`eventuallyExact_of_eventuallyPeriodic`), and over a finite alphabet the
  converse holds (`eventuallyPeriodic_of_eventuallyExact`), the two together
  one equivalence (`exists_eventuallyExact_iff_eventuallyPeriodic`); the
  finite alphabet is needed, the identity on the naturals being eventually
  exact at order one and not eventually periodic
  (`eventuallyExact_nat_id_not_eventuallyPeriodic`). The error count at a
  horizon is the fewest errors any such function makes before it, the minimum
  taken at each horizon separately (`predictorErrors`, `markovErrorCount`):
  the error count of the best Markov predictor of order `k` in hindsight,
  which divided by the horizon is the Markov predictability of Feder, Merhav
  and Gutman (1992), up to the convention for the first `k` symbols. Over a
  finite alphabet it is bounded in the horizon exactly when the sequence is
  eventually exact at that order
  (`markovErrorCount_bounded_iff_eventuallyExact`), and bounded at some order
  exactly when the sequence is eventually periodic
  (`exists_markovErrorCount_bounded_iff_eventuallyPeriodic`). At every
  quiescent rule and every finitely supported state, a window of adjacent
  cells meets either condition at some order exactly when the columns at
  its two end cells do, each at an order of its own
  (`exists_eventuallyExact_observedWindow_iff`,
  `exists_markovErrorCount_bounded_observedWindow_iff`). At rule `90` from the
  single seed the center column is eventually exact at order zero
  (`eventuallyExact_observedColumn_f90_single`) and the column at cell `1` at
  no order (`not_exists_eventuallyExact_observedColumn_f90_single_one`), its
  error count unbounded at every order
  (`markovErrorCount_observedColumn_f90_single_one_unbounded`). The two are the
  two sides of one class statement: at every rule of the zero class, from
  every finitely supported state and at every cell, some order gives the
  column's error count a bound in the horizon
  (`ZeroByEndpoints.exists_markovErrorCount_bounded_observedColumn`), and so
  for every window of adjacent cells
  (`ZeroByEndpoints.exists_markovErrorCount_bounded_observedWindow`), both
  hypotheses met at the shift `170`
  (`ZeroByEndpoints.exists_markovErrorCount_bounded_observedColumn_nonvacuous`);
  and the class hypothesis is needed, rule `90` lying in the growing
  class with its cell-one count unbounded
  (`exists_markovErrorCount_bounded_observedColumn_zero_class_guard`): the
  count is bounded wherever the rule does not grow. The two window
  statements are *Rule Space* Proposition 4.3(i); the rest is in no paper and
  extends *Rule Space* Propositions 3.1 and 4.2. Boundary: the orders and the
  bounds on the two sides of an equivalence are separate existential statements, none
  given in terms of another; no rate of the count is stated; the class
  statement says nothing at the twenty-eight rules in neither class.

- **An observer with finitely many states** (`FiniteObserver.lean`): it predicts the next letter
  of a word from its state, then reads the letter and moves (`observerState`, `observerErrors`).
  At a word linearly recurrent with constant `L` and with no period (`LinearlyRecurrent`, of the
  classical package), every observer with `S` states errs at least `t / ((L + 1) S + L)` times
  before step `t`, rounded down (`div_le_observerErrors`), and for every `N ≥ 1` some observer
  with at most `2 (L + 1) N` states has errors times `N` at most `4 L² t + 2 L N`
  (`exists_observerErrors_mul_le`). From the single seed, rule 150's column at the cell beside it
  reads `0` at even steps and at step `2t + 1` the other letter than at step `t`
  (`observedColumn_f150_single_one`; the word is in Wolfram 2002, p. 885), is linearly recurrent
  with constant `8` (`linearlyRecurrent_observedColumn_f150_single_one`) and has no period
  (`not_periodic_observedColumn_f150_single_one`), so both bounds hold there
  (`observerErrors_observedColumn_f150_single_one`). *Rule Space* Proposition 4.31. Boundary: the
  constants are not claimed to be the best, and the second bound says something only for `N`
  above `4 L²`.
- **An observer at a word with few factors, and the additive rules** (`FactorCountObserver.lean`): a
  word with at most `P` factors of length `n` has an observer with at most `n P` states that errs
  at most `(t / n + 1) log₂ P` times before step `t` (`exists_observerErrors_le_of_factors`). A
  column of an additive elementary rule from a finite configuration has at most `C n` factors of
  length `n` (`exists_ncard_factors_observedColumn_additive_le`; classical, Castronuovo, Dennunzio
  and Margara 2026, Corollary 4.2 and Proposition 5.12, by automatic sequences, here by an
  elementary proof), so for every `n` some observer of it with at most `C n²` states errs at most
  `(t / n + 1) log₂ (C n)` times (`exists_observerErrors_observedColumn_additive_le`). *Rule Space*
  Proposition 4.32. Boundary: no value of `C` and no lower bound.
- **An observer at rules 18, 146 and 126** (`KinkObserver.lean`): a column of one of these rules
  from any finite configuration has at most `C n²` factors of length `n`
  (`exists_ncard_factors_observedColumn_kink_le`), so for every `n` some observer of it with at most
  `C n³` states errs at most `(t / n + 1) log₂ (C n²)` times before step `t`
  (`exists_observerErrors_observedColumn_kink_le`). It rests on Jen's insertion of a clear cell into
  a kink (`Rule18Kinks.lift` in the classical package). *Rule Space* Proposition 4.33. Boundary: no
  value of `C` and no lower bound.
- **An observer at the rules agreeing with rule 90 off adjacent cells**
  (`ParitySuffixObserver.lean`): at a rule sending `000`, `010` and `101` to `0` and `001` and `100`
  to `1`, a finite configuration whose part from some cell on is, after some steps, of one parity
  and whose orbit then agrees with that part's own on every cell the part's left end reaches moving
  left at one cell a step has columns with at most `C n` factors of length `n`
  (`LocalRule.exists_ncard_factors_observedColumn_of_oneParitySuffix`). Rule 154 comes to such a
  suffix from every finite configuration (`eventuallyOneParitySuffix_f154`; it follows from Ohi
  2003, Proposition 3.1 and Theorem 3.3, and is proved here by another argument), as rule 26 does.
  The orbit of rule 218 from a finite configuration is that of rule 90 at every step, or every
  column is eventually periodic (`iterate_f218_eq_f90_or_eventuallyPeriodic`; an observation of
  Wolfram 2002, p. 952, with no proof there, and the wall of two set cells behind it is Goles,
  Little and Rapaport's, 2008, on finite words), and each case fails at an instance
  (`iterate_f218_ne_f90_pair`, `not_eventuallyPeriodic_observedColumn_f218_single_one`). So a
  column of rule 154, 210, 26, 82 or 218 from any finite configuration has at most `C n` factors
  of length `n` (`exists_ncard_factors_observedColumn_offAdjacent_le`), and for every `n` some
  observer of it with at most `C n²` states errs at most `(t / n + 1) log₂ (C n)` times before step
  `t` (`exists_observerErrors_observedColumn_offAdjacent_le`); and a column of any of the eight
  rules of the class has at most `C n²` factors
  (`LocalRule.AgreesOffAdjacent.exists_ncard_factors_observedColumn_le`), some observer with at
  most `C n³` states erring at most `(t / n + 1) log₂ (C n²)` times
  (`LocalRule.AgreesOffAdjacent.exists_observerErrors_observedColumn_le`). *Rule Space* Lemma 4.34
  and Propositions 4.35 to 4.37. Boundary: no value of `C` and no lower bound, and the linear count
  is not proved at rules 18 and 146.
- **Columns set rarely at eight rules, and the observer with one state** (`SparseColumns.lean`): a
  column of rule 90 from a finite configuration differs from zero at no more than the sum, over
  the set cells `j`, of `|i - j| k + 1` of the steps before `2^k`
  (`card_observedColumn_f90_ne_zero_le`); the zero stretches behind the count are Jen's (1990,
  proof of Proposition 2), a column of rule 90 from a finite configuration being zero for about
  `2^k` steps from each step `2^k`, and the count follows from them in a line with a constant in
  place of the sum. At a rule agreeing with rule 90 off adjacent cells at which every finite
  configuration comes to hold a suffix of one parity, a column differs from zero at no more than
  `C (k + 1)` of the steps before `2^k`
  (`LocalRule.EventuallyOneParitySuffix.exists_card_observedColumn_ne_zero_le`, the hypotheses met
  together at rule 26), and so it does at rules 18, 26, 82, 90, 126, 146, 154 and 210
  (`exists_card_observedColumn_ne_zero_le`; at rule 18 the zero stretches are in Jen 1990, proof
  of Proposition 5). So there the observer with one state that always predicts `0` errs at most
  `C (log₂ t + 2)` times before step `t` (`exists_observerErrors_observedColumn_zero_le`). At rule
  218 a finite configuration has every column so, or every column eventually periodic
  (`exists_card_observedColumn_f218_le_or_eventuallyPeriodic`). The order is exact at rule 90:
  from one cell the column beside it differs from zero exactly at the steps one below a power of
  two (`observedColumn_f90_single_one_ne_zero_iff`; the characteristic sequence of the powers of
  two as a column of rule 90 is in Rowland and Yassawi 2015, §1), and every observer with `S`
  states errs there at least `k - ⌈log₂ (S + 1)⌉` times before step `2^k`
  (`le_observerErrors_observedColumn_f90_single_one`). At the eight rules a window holds a nonzero
  cell at no more than `C (k + 1)` of the steps before `2^k` (`exists_card_window_ne_zero_le`), is
  all zeros at some step past any given one (`exists_ge_iterate_window_eq_zero`), and so each of
  the eight clears windows (`clearsWindows_of_sparse_columns`, which is weaker and whose only
  hypotheses are the rule's quiescence and the list). The list is not the class of rules agreeing
  with rule 90 off adjacent cells: rule 126 is on it and not of the class, rule 218 of the class
  and not on it, and the guards are rule 150 from one cell and rule 218 from two adjacent cells,
  where a cell reads `1` at every step (`observedColumn_f150_single_zero_eq_one`,
  `observedColumn_f218_pair_zero_eq_one`). Rule 154 holds a suffix of one parity from every spaced
  configuration (`spacedHeld_f154`), and it is not the case that every finite configuration
  reaches a spaced one under it (`not_reachesSpaced_f154`, whose statement names no configuration;
  the proof runs three adjacent cells), so rule 26's route to a held suffix does not carry to rule
  154, which holds one by another argument (`eventuallyOneParitySuffix_f154`). *Rule Space* Lemmas
  4.38 and 4.39, Propositions 4.40 to 4.43 and Corollary 4.44. Boundary: `C` is explicit only at
  rule 90 and is not uniform in the configuration or the cell; the lower bound is at one column
  of rule 90 from one cell (`DyadicStretches.lean` takes more) and says nothing for `k` up to
  `⌈log₂ (S + 1)⌉`; nothing is stated at a rule outside the list, and at rule 218 no test says
  which side a configuration falls on.
- **Every finite observer errs about `k` times before step `2^k`** (`DyadicStretches.lean`): a
  word that, for every `n` with `S + W ≤ 2^n`, is zero at the steps `2^n + r` with `r + W < 2^n`
  and nonzero at some step of the block from `2^n` costs every observer with `S` states at least
  `k - ⌈log₂ (S + W)⌉` errors before step `2^k` (`le_observerErrors_of_dyadic_zero_stretches`, the
  two conditions met together by the column of rule 90 beside one cell; at `W = 0` they exclude
  one another). The step from a stretch of zeros to an error is the pumping one, as in the proof
  of Theorem 1 of Smith, *Prediction of infinite words with automata* (arXiv:1603.02597). At rule
  90, from a finite configuration whose nonzero cells are within `W` of the cell `i`, the cell is
  zero at the steps `2^n + r` with `r + W < 2^n` (`observedColumn_f90_two_pow_add_eq_zero`; the
  zero stretches are Jen's, 1990, proof of Proposition 2) and, for `W < 2^n` and `r < 2^n`, reads
  at step `3 * 2^n + r` what it reads at step `2^n + r`
  (`observedColumn_f90_three_mul_two_pow_add`). So a column of rule 90 that is nonzero past every
  step costs every observer with `S` states at least `k - ⌈log₂ (S + W)⌉` errors before step `2^k`
  (`le_observerErrors_observedColumn_f90`), and so does the column at a cell about which the
  configuration is not mirror symmetric (`le_observerErrors_observedColumn_f90_of_not_mirror`). At
  a rule agreeing with rule 90 off adjacent cells at which every finite configuration comes to
  hold a suffix of one parity, a column is zero from some step on or has a constant `c` with
  every observer erring at least `k - ⌈log₂ (S + c)⌉ - c` times before step `2^k`
  (`LocalRule.EventuallyOneParitySuffix.eventually_zero_or_le_observerErrors`, the hypotheses met
  together at rule 26), and at rules 26, 82, 90, 154, 210 and 218 a column from a finite
  configuration is eventually periodic or has such a constant
  (`eventuallyPeriodic_or_le_observerErrors_observedColumn`). The first alternative is needed:
  at rule 90 from one cell, at that cell, no constant gives the bound
  (`not_exists_le_observerErrors_observedColumn_f90_single_zero`). *Rule Space* Lemmas 4.45 and
  4.46 and Propositions 4.47 to 4.49. Boundary: no bound at a step that is not a power of two;
  `c` is not computed and is not uniform in the configuration or the cell; nothing says which
  alternative holds at a column of rules 26, 82, 154, 210 and 218; rules 18, 126 and 146 are not
  taken.
- **A window's count against its ends'** (`WindowCount.lean`): the error
  count of a factor is the fewest errors, over the functions of the last `k`
  states, in predicting a fixed function of the next state
  (`factorPredictorErrors`, `factorErrorCount`); at the identity it is the
  Markov error count (`factorErrorCount_id`). A factor's count is at most the
  state's (`factorErrorCount_le_markovErrorCount`), and at most the count of
  the factor's own sequence (`factorErrorCount_le_markovErrorCount_comp`). At
  every quiescent rule, every finitely supported state, every window, every
  order of at least one and every horizon, the window's error count is at
  most the sum of the counts of its two end cells predicted from the window
  (`markovErrorCount_observedWindow_le_add_factorErrorCount`), hence at most
  the sum of its two end columns' error counts
  (`markovErrorCount_observedWindow_le_add_columns`); by the first comparison
  it is at least each end cell's count. The order is needed: at order zero
  the bound fails at the rule that sends everything to zero
  (`markovErrorCount_observedWindow_zero_memory_guard`). The end columns' own
  counts give no lower bound: at the shift, a window of two cells has no
  error in three steps at order one while the column at its first cell has
  one (`markovErrorCount_observedWindow_lt_column_f170`). The translating
  window at a rational speed `p/q` of at most one, with the phase `t mod q` of
  its own schedule (`movingWindow`), has at every quiescent rule, every
  finitely supported state, every start, every width of at least three, every
  order of at least one and every horizon an error count at most the sum of
  its two ends' counts, the trailing end's the cell it sits on and the
  leading end's the two cells it sits on and moves to
  (`markovErrorCount_movingWindow_le_add_factorErrorCount`), the hypotheses
  met at rule `90` at speed one half
  (`markovErrorCount_movingWindow_le_add_factorErrorCount_nonvacuous`) and the
  order needed at the zero rule, where a predictor of order zero cannot
  follow the phase (`markovErrorCount_movingWindow_zero_memory_guard`). The
  window at rest is *Rule Space* Proposition 4.3(ii)–(iii); the translating
  window is in no paper. Boundary: both sides of each bound are at the same
  order and horizon; no bound is stated at order zero, none for a window
  whose ends move at different speeds or at a speed above one, and each
  counterexample is a single instance.

- **Rule 90's rational rays: the three conditions** (`RationalRayRule90.lean`): a
  sequence with a one past every step and zero runs of every length past
  every step is not eventually periodic
  (`not_eventuallyPeriodic_of_late_one_of_late_zero_runs`, both hypotheses met
  at `not_eventuallyPeriodic_of_late_one_of_late_zero_runs_nonvacuous`). For
  rule `90` from the single seed and the ray of speed `p/q` from cell `e`,
  three named conditions — a one at every pair of naturals with no shared
  binary digit (`OneOfDisjoint`), such pairs on the ray past every step
  (`OnRay`, `LateDisjointOnRay`), and zero runs of every length past every
  step (`LateZeroRuns`) — give a one on the ray past every step
  (`exists_late_one_observedRationalRay_f90_single_of`) and a ray that is not
  eventually periodic
  (`not_eventuallyPeriodic_observedRationalRay_f90_single_of`). The first
  condition is proved (`oneOfDisjoint`): outside the light cone the single
  seed's orbit is zero (`f90_single_apply_eq_zero_of_lt`), a further `2^M`
  steps split an orbit into two translated copies
  (`f90_iterate_two_pow_add`), and the disjointness is needed, the
  rule reading zero at step two at the seeded cell (`oneOfDisjoint_guard`).
  The third condition is proved at every speed below one, from every cell
  (`lateZeroRuns`), and fails at speed one, where the ray rides the edge and
  never reads a zero (`lateZeroRuns_guard`). The second condition and the
  unconditional theorems are in `RationalRayPairs.lean`. *Rule Space* Proposition 5.1. Boundary: one rule and one seed;
  the second condition is a hypothesis within this module.
- **The arithmetic of rule 90's rays** (`RationalRayPairs.lean`): a pair of
  naturals lies on the ray of speed `p/q` from `e` exactly when
  `(q + p) b - (q - p) a + q e` lies in `[0, q)` (`onRay_iff`). Where both
  terms of the speed are odd: a pair with no shared binary digit and strip
  value zero exists (`exists_zero_pair`), and added above the digits of any
  disjoint pair it gives another disjoint pair (`and_add_shift_eq_zero`); a
  disjoint pair with one member a single bit lands in any prescribed window
  (`exists_single_bit_hit`); so a disjoint pair lies on the ray at every
  offset (`exists_disjoint_onRay_of_odd`) and past every step
  (`lateDisjointOnRay_of_odd`, its hypotheses met at
  `lateDisjointOnRay_of_odd_nonvacuous`). No zero pair exists at speed one
  half (`exists_zero_pair_guard`). Where the sum of the terms is odd and the
  speed is below one third: a pair whose first member is a multiple of a
  power of two lies on the ray whenever a divisibility and two bounds hold
  (`onRay_of_dvd`), some power of two puts the needed residue in the window
  (`exists_pow_residue_lt`), and so disjoint pairs lie on the ray past every
  step (`lateDisjointOnRay_of_three_mul_lt`, its hypotheses met at
  `lateDisjointOnRay_of_three_mul_lt_nonvacuous`). Where the sum is odd
  and the speed is above one third: a disjoint pair on the ray with its top
  digit in the first member exists (`exists_single_bit_hit_top`,
  `exists_top_disjoint_onRay`), and moving that digit up keeps it disjoint
  and on the ray (`and_pump_top`, `lateDisjointOnRay_of_lt_three_mul`, its
  hypotheses met at `lateDisjointOnRay_of_lt_three_mul_nonvacuous`). So at
  every speed strictly between 0 and 1 disjoint pairs lie on the ray past
  every step (`lateDisjointOnRay`), the ray of rule `90` from the single
  seed reads a one past every step
  (`exists_late_one_observedRationalRay_f90_single`) and is not eventually
  periodic (`not_eventuallyPeriodic_observedRationalRay_f90_single`, its
  hypotheses met at
  `not_eventuallyPeriodic_observedRationalRay_f90_single_nonvacuous`); at
  speeds 0 and 1 from cell 0 the ray is eventually periodic
  (`not_eventuallyPeriodic_observedRationalRay_f90_single_guard_zero`,
  `not_eventuallyPeriodic_observedRationalRay_f90_single_guard_one`).
  *Rule Space* Proposition 5.1. Boundary: rule `90`
  and the single seed only; existence of the ones and the zero runs, with
  no density or rate; rays toward decreasing cells are not stated.
- **A second seed of rule 90** (`RationalRaySeeds.lean`): from the single
  seed, rule 90 reads `0` at cell `a - b` at step `a + b` whenever `a` and
  `b` share a binary digit (`zeroOfShared`, the converse of
  `oneOfDisjoint`), and at every cell whose sum with the step is odd
  (`f90_single_apply_eq_zero_of_odd`). One step sends the single cell `1`
  to the two-cell seed `{0, 2}` (`finRule_f90_single_one`), whose orbit
  is the single seed's one step later, moved one cell
  (`f90_pair_iterate_apply`); so from that seed the rational ray of speed
  `1/3` from cell `1` reads `0` at every step and is eventually periodic
  (`observedRationalRay_f90_pair_eq_zero`,
  `eventuallyPeriodic_observedRationalRay_f90_pair`), the single seed of
  the rays above being needed. *Rule Space* Proposition
  5.2. At every speed `1/(2^m - 1)`, `m >= 2`, the single seed
  reads `0` at cell `(s - 1) / (2^m - 1)` at every step `s >= 1`
  (`f90_single_apply_zeroLine`, through the digit lemma
  `and_sub_div_two_pow_ne_zero`), so the ray of that speed reads `0` at
  every step from the two-cell seed and from one step of the single seed
  advanced by any multiple of `2^m - 1` steps
  (`observedRationalRay_f90_pair_eq_zero_pow`,
  `observedRationalRay_f90_zeroLine`). *Rule Space* Proposition
  5.3. Boundary: these speeds and seeds; that no other ray
  is eventually periodic is not stated.
- **The rate of rule 90's rays** (`RationalRayRate.lean`): from the single
  seed, the ray of speed `1/2` from cell `1` reads `1` exactly at the steps
  `(4^(i+1) - 1)/3` and twice them
  (`observedRationalRay_f90_single_half_one_iff`, through the digit lemmas
  `and_three_mul_add_one_eq_zero_iff` and
  `and_three_mul_add_two_eq_zero_iff`), and the ray of speed `1/3` from cell
  `0` exactly at the steps `3b` with `b &&& 2b = 0`
  (`observedRationalRay_f90_single_third_one_iff`; the parity of `C(3n, n)`,
  `choose_three_mul_mod_two_eq_one_iff` in lean-classical-upstream). The Markov error count of any binary sequence is at most the number of its
  ones (`markovErrorCount_le_card_ones`), so the speed-`1/2` ray's count is at
  most `2 * Nat.log 4 (T + k) + 2` (`markovErrorCount_f90_single_half_le`).
  *Rule Space* Proposition 5.4. Boundary: two rays of
  one seed; no lower bound and no other speed is stated.
- **A Fibonacci ceiling on rule 90's rays** (`RationalRayBound.lean`): the
  pairs below `2^K` with no shared binary digit on a line `D a - P b = c`
  (`lineCount`) number at most `Nat.fib (K + 1)` at every pair of positive
  integers (`lineCount_le_fib_of_pos`): the count is a two-branch recursion
  (`repCount`, by the bridges `lineCount_eq_repCount_of_even_odd`,
  `lineCount_eq_repCount_of_odd_even`, `lineCount_eq_repCount_of_odd_odd`)
  bounded through a product of Fibonacci numbers (`repCountBound`). So from
  the single seed every ray of speed `p / q` with `0 < p < q` reads at most
  `q * Nat.fib (K + 1)` ones below step `2^K`
  (`card_ones_observedRationalRay_f90_single_le_fib`). The pairs that are
  `Closing` have their own one-step proof (`lineCount_le_fib`,
  `card_ones_observedRationalRay_f90_single_le`). *Rule Space*
  Proposition 5.5. Boundary: positive coefficients
  (`lineCount_not_le_fib_of_neg`); an upper bound only.
- **The eventually periodic lines of rule 90** (`RationalRayLines.lean`): the line of
  slope `p / q` and offset `c` reads cell `(p s + c) / q` at step `s`
  (`OnLine`, `onLine_iff`). From the single seed, at coprime `0 < p < q`, a
  line reads `1` past every step exactly when it is not a `ZeroLine` — slope
  `1 / (2 ^ m - 1)`, offset `-1` (`exists_late_one_f90_single_onLine_iff`).
  Odd sums go through a residue engine (`lateDisjointOnLine_of_residue`,
  `exists_mul_residue_lt`, `exists_pow_residue_lt_of_two_mul_lt`); two odd
  terms through a gap lemma on the values `P b - D a` of pairs with no shared
  binary digit (`exists_disjoint_value_in_window`, its exception real by
  `not_exists_disjoint_value_at_exception`). A ray from the single seed
  advanced `k` steps is a line
  (`observedRationalRay_f90_iterate_single_eq_line`). *Rule Space*
  Proposition 5.6. Boundary: the single seed and its orbit.
- **Rule 90's rays at the rules agreeing with it off adjacent cells**
  (`ParityRays.lean`): from a state of one parity, every rule of
  `AgreesOffAdjacent` reads rule 90's rays (`OneParity.observedRationalRay_eq_f90`),
  and the single cell is of one parity (`oneParity_single`), so at the eight
  rules no single-seed ray strictly between rest and speed one is eventually
  periodic
  (`AgreesOffAdjacent.not_eventuallyPeriodic_observedRationalRay_single`, with
  its witness at rule 18), the zero lines read `0`
  (`AgreesOffAdjacent.single_apply_zeroLine`), the Fibonacci ceiling holds
  (`AgreesOffAdjacent.card_ones_observedRationalRay_single_le_fib`) and the
  zero lines are the only lines reading `0` from some step on
  (`AgreesOffAdjacent.exists_late_one_single_onLine_iff`). The class and its agreement with
  rule 90 on one parity are Ohi's (2003, Proposition 1.1). Rule 254, outside
  the class, fills its light cone and reads `1` along the ray of speed `1/2`
  (`eventuallyPeriodic_observedRationalRay_wolfram254_single`). *Rule Space*
  Proposition 5.15. Boundary: the single seed.
- **The Fibonacci ceiling attained at a class of speeds** (`RationalRayMax.lean`):
  at speed `(2^m - 1)/(2^m + 1)` rule 90's ray from the single cell, read from cell
  `0`, reads `1` at step `(2^m + 1) b` whenever `b` and `2^m b` share no binary digit
  (`observedRationalRay_f90_single_maxSpeed`, with its witness and its guard at a
  shared digit), so it reads at least `F(L + 2)` ones below step `(2^m + 1) 2^L`
  (`fib_le_card_ones_observedRationalRay_f90_single_maxSpeed`), the count of
  numbers with no two adjacent set bits being a private helper. *Rule Space*
  Proposition 5.16. Boundary: cell `0`, the single seed, a lower bound.
- **The zero rate at a class of speeds** (`RationalRayZero.lean`): at speed
  `1 - 2^-m` rule 90's ray from the single cell, read from cell `0`, reads at most
  `2^m (K + 1)^(m + 1)` ones below step `2^K`
  (`card_ones_observedRationalRay_f90_single_zeroSpeed_le`), the set bits of each
  one's pair forming chains whose count is polynomial; at speed `1/3` the ones
  exceed that bound (`card_ones_observedRationalRay_f90_single_zeroSpeed_le_guard`).
  *Rule Space* Proposition 5.17. Boundary: cell `0`, the single seed, an upper
  bound.
- **Rays of rules 60 and 102** (`ShearRays.lean`): from the single seed rule
  60 is rule 90 sheared, `60(t, i) = 90(t, 2i - t)` (`f60_single_apply_eq_f90`),
  and rule 102 is its mirror (`f102MirrorSingle`); so every ray of rule 60 at a
  speed strictly between rest and one reads a one past every step
  (`f60LateOnes`) and zero runs of every length past every step
  (`f60LateZeroRuns`), and is not eventually periodic
  (`not_eventuallyPeriodic_observedRationalRay_f60_single`, with its witness at
  speed `1/2`), and so is rule 102's ray toward decreasing cells
  (`not_eventuallyPeriodic_mirrorRay_f102_single`); the forms taking the ones
  and the zero runs as hypotheses stay beside them
  (`not_eventuallyPeriodic_observedRationalRay_f60_single_of`,
  `not_eventuallyPeriodic_mirrorRay_f102_single_of`). At speed one and
  at speed zero from cell `0` the ray reads `1` at every step
  (`eventuallyPeriodic_observedRationalRay_f60_single_one`,
  `eventuallyPeriodic_observedRationalRay_f60_single_zero`), and the zero-runs
  condition fails once speed zero is admitted
  (`not_F60LateZeroRuns_of_zero_speed`). *Rule Space* Proposition 5.18.
  Boundary: the single seed; Proposition 5.1 alone.
- **Rays of rule 22** (`Rule22Rays.lean`): from the single seed rule 22 is rule 90 plus, at odd
  steps, rule 90's previous row (`f22_single_apply_eq_f90`, the odd row of Chan-López and
  Martín-Ruiz's closed form read on the line, the classical package holding that row), and its
  orbit is symmetric about the seed (`f22SymmSingle`); a one of rule 90 sits where step and cell
  share a parity and the added row sits on the other, so every ray of rule 22 at a speed strictly
  between rest and one reads a one past every step (`f22LateOnes`) and, by the light cone of both
  rows, zero runs of every length past every step (`f22LateZeroRuns`), and is not eventually
  periodic toward either side (`not_eventuallyPeriodic_observedRationalRay_f22_single`,
  `not_eventuallyPeriodic_mirrorRay_f22_single`, with the witness at speed `1/2`); the forms
  taking the three facts as hypotheses stay beside them
  (`not_eventuallyPeriodic_observedRationalRay_f22_single_of`,
  `not_eventuallyPeriodic_mirrorRay_f22_single_of`); at speed one from cell 0 the ray reads 1 at
  every step (`eventuallyPeriodic_observedRationalRay_f22_single_one`) and at speed zero the
  column reads 0 from step two (`eventuallyPeriodic_observedRationalRay_f22_single_zero`), where
  the ones condition fails (`not_F22LateOnes_of_zero_speed`), so both speed bounds are needed.
- **Rays of rule 126** (`Rule126Rays.lean`): from the single seed rule 126 at every even step
  `2t` is rule 90's row `t` doubled toward the center, a cell `y >= 0` reading rule 90 at
  `(y + 1) / 2` and `y < 0` at `y / 2` (`f126_single_two_mul`), so the even steps of a ray of
  speed `p/q` read a line of rule 90 that is never a zero line and every ray strictly between rest
  and one reads a one past every step (`exists_late_one_observedRationalRay_f126_single`), every
  ray from rest to below one reads zero runs of every length past every step (`lateZeroRuns_f126`),
  and none strictly between is eventually periodic
  (`not_eventuallyPeriodic_observedRationalRay_f126_single`, with the witness at speed `1/2`); the
  center column reads 1 at every step `2^j - 1` (`f126_single_apply_zero_two_pow_sub_one`) and is
  not eventually periodic either (`not_eventuallyPeriodic_observedRationalRay_f126_single_zero`),
  where rule 90's is; at speed one from cell 0 the ray is eventually periodic
  (`observedRationalRay_f126_single_guard_one`). *Rule Space* Proposition 5.34. Boundary: the
  single seed.
- **Rule 126 carried onto rule 18** (`Rule126Difference.lean`): one step of rule 102, the
  difference of neighbouring cells, carries rule 126 onto rule 18 (`semiconj_f102_f126_f18`) and
  is injective on finite configurations (`finRule_f102_injective`); from it the column of rule 18
  at cell 0 from the seed `11` reads 1 exactly at the steps `t` with `t + 2` a power of two
  (`observedColumn_f18_eleven_eq_one_iff`), from `1001` exactly where `t + 4` is a power of two
  of exponent at least 2 (`observedColumn_f18_one_zero_zero_one_eq_one_iff`), and neither is
  eventually periodic (`not_eventuallyPeriodic_observedColumn_f18_of_f126`). *Rule Space*
  Proposition 4.9. Boundary: the two seeds, at cell 0.
- **Rule 126 from `101` read through rule 90, and rule 18 from `1111`**
  (`Rule126Difference.lean`): at every odd step `2v + 1`, rule 126 from the seed `101` at cells
  1 and 3 reads rule 90 from the seed `111` at step `v`, doubled toward cell 2 as the single
  seed's even rows are doubled toward cell 0 (`f126_one_zero_one_two_mul_add_one`); from it the
  column of rule 18 at cell 0 from the seed `1111` reads 1 at the step `4u + 2` exactly when
  `4u + 4` is a power of two
  (`observedColumn_f18_one_one_one_one_four_mul_add_two_eq_one_iff`), and is not eventually
  periodic (`not_eventuallyPeriodic_observedColumn_f18_one_one_one_one`). *Rule Space*
  Proposition 4.10. Boundary: the steps `4u + 2` of the column, at cell 0.
- **Rule 146 run as rule 18** (`Rule146AsRule18.lean`): no image of rule 18 holds three adjacent
  set cells (`noThreeAdjacentOnes_finRule_f18`), and rules 146 and 18 take the same step from every
  finite configuration without them (`finRule_f146_eq_f18_of_noThreeAdjacentOnes`), so the same
  orbit (`iterate_f146_eq_f18_of_noThreeAdjacentOnes`); rule 18 sends the seeds `1101`, `1011`
  and `1111` to one state (`finRule_f18_listSeed_merge`). From these, the column at cell 0 is not
  eventually periodic at rule 18 from `1101` and `1011`
  (`not_eventuallyPeriodic_observedColumn_f18_odd_weight`) and at rule 146 from `11`, `1001`,
  `1101` and `1011` (`not_eventuallyPeriodic_observedColumn_f146`). *Rule Space* Proposition 4.11.
  Boundary: the six seeds, at cell 0; the seed `1111` at rule 146 is not reached.
- **Rays of rule 150 above speed one half** (`Rule150Rays.lean`): `2^j` steps of rule 150 read
  each cell and the two cells `2^j` away (`iterate_two_pow_f150`, at the quiescence `hq150`), so
  from the single seed the center column reads 1 at every step (`f150_single_apply_zero`) and the
  column at cell `2^k` reads 1 from step `2^k` to `2^(k+1) - 1` (`f150_single_apply_two_pow`);
  every ray of speed `p/q` with `p < q < 2p` crosses that column inside the block, so it reads a
  one past every step (`exists_late_one_observedRationalRay_f150_single`), every ray strictly
  between rest and one reads zero runs of every length past every step (`lateZeroRuns_f150`), and
  no ray above speed one half is eventually periodic
  (`not_eventuallyPeriodic_observedRationalRay_f150_single`, with the witness at speed `2/3`); at
  speeds zero and one from cell 0 the ray is eventually periodic
  (`observedRationalRay_f150_single_guard_zero`, `observedRationalRay_f150_single_guard_one`), and
  the ray of speed `1/2` from cell 1 reads eleven ones below step 16, above rule 90's Fibonacci
  ceiling of ten (`card_ones_observedRationalRay_f150_single_half_guard`). *Rule Space*
  Proposition 5.33. Below speed one third every ray meets the right edge of the middle copy of a
  smaller row at every large dyadic block, reading 1 there
  (`exists_late_one_observedRationalRay_f150_single_of_three_mul_lt`), so none is eventually periodic
  (`not_eventuallyPeriodic_observedRationalRay_f150_single_of_three_mul_lt`, with the witness at
  speed `1/4`), and both ranges are one statement
  (`not_eventuallyPeriodic_observedRationalRay_f150_single_of_three_mul_lt_or_lt_two_mul`). *Rule
  Space* Proposition 5.35. At every coprime speed whose denominator is not a power of two, the row at
  step `2^m - 1` reads 1 exactly where `2^m - abs(x)` is not divisible by 3
  (`f150_single_two_pow_sub_one`), and the ray's cell at that step misses those ones at every large
  `m` only when `q` divides a power of two (`exists_two_pow_sub_ray_mod_three_ne`, with the guard
  `exists_two_pow_sub_ray_mod_three_ne_guard` at speed `7/16`), so the ray reads a one past every step
  (`exists_late_one_observedRationalRay_f150_single_of_not_pow_two`) and is not eventually periodic
  (`not_eventuallyPeriodic_observedRationalRay_f150_single_of_not_pow_two`, with the witness at
  speed `2/5`); the three ranges are one statement
  (`not_eventuallyPeriodic_observedRationalRay_f150_single_of_coprime`). *Rule Space* Proposition
  5.36. At the dyadic speeds from one third to one half the row at step `3 * 2^m - 1` is three
  copies of the row at `2^m - 1` (`f150_single_three_mul_two_pow_sub_one`), which catches the cells
  the rows `2^k - 1` miss (`exists_late_one_observedRationalRay_f150_single_of_dyadic`), so no ray at
  any speed strictly between rest and one is eventually periodic
  (`not_eventuallyPeriodic_observedRationalRay_f150_single_of_lt`, with the witness at speed `7/16`
  from cell 1). *Rule Space* Proposition 5.37. Boundary: the single seed; Proposition 5.1 alone.

### Erasure of local perturbations

- **The margin one cell's value allows** (`LocalMargin.lean`): a function of
  a state reads only a finite set of cells when its value is fixed by them
  (`ReadsOnly`), and holds within `e` at a state when every state differing
  from it at no more than `e` cells gives the same value (`HoldsWithin`). If
  a function reads only `N` and takes different values at two states, the
  two margins at which those values hold sum to less than the number of
  cells of `N` at which the states differ
  (`margins_add_lt_card_of_readsOnly`), a packing inequality at what one
  cell reads; the bound is met with equality on three
  Boolean cells at margins one and one
  (`margins_add_lt_card_of_readsOnly_nonvacuous`), and the inequality fails
  at an instance meeting every hypothesis but that one, at margins one and
  one against a set of one cell (`margins_add_lt_card_guard`). A radius-one
  rule's value at a cell after `τ` steps is fixed by the cells within `τ`
  of it (`finRule_iterate_apply_congr`), so on finitely supported states
  the margins at which its `τ`-step iterate erases (`ErasesAt`) sum to at
  most `2τ` at two states with different successors
  (`finRule_margins_add_le_two_mul`, its hypotheses met together at
  `finRule_margins_add_le_two_mul_nonvacuous`). On all functions of the line
  (`lineRule`, `ErasesWithin`), at a rule fixing both constant states: at no
  scale do both erase within two (`not_erasesWithin_two_const`), and at every
  positive scale both erase within one exactly when the rule is the majority
  of its three cells (`erasesWithin_one_const_iff`, `majRule`,
  `erasesWithin_one_const_majRule`); the zero state alone can erase within
  two (`erasesWithin_two_const_zero_guard`). At scale one, at every rule and
  on all functions of the line, two states each erasing within two have the
  same successor (`lineRule_eq_of_erasesWithin_two`), the two hypotheses met
  at two different states of the constant-zero rule
  (`lineRule_eq_of_erasesWithin_two_nonvacuous`); at the majority rule a
  margin of one at both constant states leaves the successors different
  (`lineRule_ne_of_erasesWithin_one_guard`). In no paper; it is
  the one-step form behind *Rule Space* §6. Boundary: the witnesses
  and counterexamples are existential statements, naming their margins and counts and
  not the function, rule or state that meets them; the scaled bound's witness
  has one margin zero, so the bound `2τ` is not shown attained; beyond scale
  one nothing is stated about two states that are not constant, and nothing at
  any scale about a rule of wider radius or more states, or about whether two
  finitely supported states can both hold a positive margin; `PersistentWord.lean`
  states every scale at a class of rules.
- **Erasing two cells at every scale** (`PersistentWord.lean`): a partial
  state on a finite set of cells forces a cell when every state extending it
  has one value there (`Forces`). At any update of the line commuting with
  translation, if a partial state on at most two cells forces some cell, every
  state erasing within two has a constant successor, the forced value
  (`eq_const_of_erasesWithin_two_of_forces`,
  `eq_of_erasesWithin_two_of_forces`), its hypotheses met at the product
  rule at scale two (`eq_of_erasesWithin_two_of_forces_nonvacuous`), and the
  two cells are needed: at the majority of five cells (`maj5Rule`) a
  partial state on three cells forces and the two constant states' successors
  differ (`eq_of_erasesWithin_two_of_forces_guard`). A rule has a persistent
  word when a chain of non-empty partial states, the first on at most two
  cells, is carried each into the next by one step (`StepsInto`,
  `HasPersistentWord`); then a two-cell partial state forces a cell at every
  scale (`HasPersistentWord.forces_iterate`, translation through
  `lineRule_iterate_shift`), at the majority rule
  (`hasPersistentWord_majRule`) and at the rule sending only `(0, 0, 1)` to
  one (`hasPersistentWord_lonelyOne`). At a rule permutive at an end
  (`LeftPermutive`, `RightPermutive`) no state erases within one at any scale
  (`LeftPermutive.not_erasesWithin_one`,
  `RightPermutive.not_erasesWithin_one`), rule `30` among them
  (`leftPermutive_rule30`). So at every rule with a persistent word or
  permutive at an end, at every scale, two states each erasing within two
  have the same successor
  (`lineRule_iterate_eq_of_erasesWithin_two_of_forcing`, its hypotheses met at
  the product rule at scale two,
  `lineRule_iterate_eq_of_erasesWithin_two_of_forcing_nonvacuous`). *Rule Space* Proposition 6.1. Boundary: the permutive half is
  vacuous; a persistent word bounds only its first member; the class is
  enumerated from below in `PersistentWordCount.lean`, and at a rule outside it
  nothing is stated past scale one.
- **The forcing class counted** (`PersistentWordCount.lean`): the three-valued step
  of a partial state (`stepWord`) keeps the cells at which one step of the
  rule has one value at every completion of the unknown neighbours; it is
  sound (`stepsInto_stepWord`), monotone in the known set (`stepWord_mono`)
  and commutes with translation (`stepWord_translate`). A word on at most two
  cells whose iterates are non-empty up to a step that contains a translate
  of an earlier iterate gives a persistent word
  (`hasPersistentWord_of_return`, its hypotheses met at the majority rule,
  `hasPersistentWord_of_return_nonvacuous`). The bounded form over six words,
  two steps and shifts of at most two cells is decidable (`ReturnsWithinTwo`)
  and sufficient (`ReturnsWithinTwo.hasPersistentWord`); over the 256
  radius-one rules it holds at 128, permutivity at an end at 28, both at 4
  and either at 152 (`card_returnsWithinTwo`, `card_permutiveEnd`,
  `card_returnsWithinTwo_and_permutiveEnd`, `card_forcingClass`), so the
  statement holds over that counted class
  (`lineRule_iterate_eq_of_erasesWithin_two_of_forcingClass`, its hypotheses
  met at the product rule at scale two,
  `lineRule_iterate_eq_of_erasesWithin_two_of_forcingClass_nonvacuous`); the
  majority rule returns within two (`returnsWithinTwo_majRule`) and rule
  `90` does not (`not_returnsWithinTwo_add_ends`). *Rule Space*
  Proposition 6.2. Boundary: the certificate is sufficient and
  not shown necessary; the step is sound, not complete; nothing is stated
  about the 104 rules outside the class here, twelve of which
  `EndRegionClosure.lean` decides.
- **Twelve rules outside the forcing class** (`EndRegionClosure.lean`,
  data in `EndRegionCert.lean`): a region map packs the five-cell region a
  flip of a window's last five cells can reach, one word per flip pattern,
  into a natural number (`word`, `mkMap`); the step under a context pair
  (`stepMap`), the apex (`apex`), goodness at every pattern within two flips
  (`goodMap`), relabeling of the patterns (`relabel`) and membership up to it
  (`inCert`) make a Boolean check on a rule and a list (`certOK`), whose
  passing gives that no state of the line erases within two at any scale
  (`not_erasesWithin_two_of_certOK`, its hypotheses met at rule `38`,
  `not_erasesWithin_two_of_certOK_nonvacuous`; the check refuses rule `128`,
  `certOK_refuses_128`). The kernel decides the check at rules `38`, `46`,
  `66`, `139`, `155` and `189` (`certOK_38` to `certOK_189`), reflection
  carries erasure to the mirror rule (`erasesWithin_iterate_mirrorRule`),
  and the twelve rules (`endClosureRules`) each have no erasing state
  (`not_erasesWithin_two_of_mem_endClosureRules`), so the
  statement holds there vacuously and over the forcing class with them at
  164 rules (`card_forcingClass_or_endClosure`,
  `lineRule_iterate_eq_of_erasesWithin_two_of_forcingClass_or_endClosure`).
  *Rule Space* Proposition 6.3. Boundary: the lists
  are data the kernel checks; the twelve are listed, not characterized;
  nothing is stated at the 92 rules outside both.

### Reproduction and self-simulation

- **Rule 90's copies at rules that are not additive** (`ParityEmulation.lean`):
  a rule that agrees with rule 90 on the five neighbourhoods with no two
  adjacent set cells (`AgreesOffAdjacent`; eight rules,
  `card_agreesOffAdjacent`, rule 18 among them) steps as rule 90 does on every
  finitely supported state whose set cells lie on one parity
  (`OneParity.finRule_eq_f90`, `OneParity.iterate_eq_f90`; the class and this agreement are
  Ohi's, 2003, Proposition 1.1, and again Rupe and Crutchfield's, 2018), so a
  further power of two of steps gives two translated copies of the orbit
  (`OneParity.iterate_two_pow_add`), which do not overlap once the power
  exceeds the support's width (`two_pow_copies_disjoint`). At rule 18, from
  every state, setting cells that each sit between two set cells leaves the
  next state unchanged (`finRule_f18_add_gapFill`); off one parity the
  agreement fails (`f18_ne_f90_off_parity`), the gap is needed
  (`gapFill_erasure_needs_gap`), and rule 90 erases no such hit
  (`f90_does_not_erase_gapFill`). In no paper.
- **Rule 90 simulates itself** (`Decimation.lean`): keeping one cell in every
  `2 ^ M` (`decim`) takes `2 ^ M` steps of rule 90 to one step of rule 90 on
  the decimated state, at every state (`decim_iterate_f90`), and the map is
  onto (`decim_surjective`): a blocking transformation in Wolfram's (1986)
  sense. On the light cone it is a semiconjugacy
  (`positivelyInvariant_lightCone_iterate_f90`,
  `nonautonomousSemiconj_decim_f90`), its fibers the light cone of a window
  `2 ^ M` times narrower (`imageFiber_decim_f90`); two decimations compose
  into one (`decim_decim`), so they stack into a tower whose law never
  changes. Rule 30 admits no map on the even cells carrying its second
  iterate (`not_exists_decim_law_f30`). *Rule Space* Proposition
  5.7. The map is not injective at any positive `M`
  (`not_injective_decim`), and its fibers on the light cone have an unbounded
  growing width, finite at every time (`decim_f90_factor`,
  `growingWidth_lightCone_unbounded_f90`, `growingWidth_lightCone_ne_top` over
  `finite_lightCone`; `DecimationFactor.lean`), whereas the merge quotient of
  an injective update is the system itself read by a bijection
  (`merges_iff_eq_of_injective`, `mergeMk_bijective_of_injective`; at rules 90
  and 106, `merges_finRule_f90_iff_eq` and `merges_finRule_f106_iff_eq`).
  These last statements are in no paper.
- **Rule 90's tower at the other reproducing rules** (`EmulationTower.lean`):
  the one-parity states of a rule agreeing with rule 90 off adjacent cells,
  the doubled states of a rule agreeing with it at equal adjacent cells, and
  the configurations supported in one coset of `4ℤ` at rule 22 are each
  positively invariant under the rule's `2 ^ M`-th or `2 ^ (M + 1)`-th iterate
  (`AgreesOffAdjacent.positivelyInvariant_oneParity`,
  `DoubledAgree.positivelyInvariant_range_dbl`,
  `positivelyInvariant_supportInCoset_f22`), and decimation at that scale is
  a semiconjugacy of the iterate onto rule 90 (`AgreesOffAdjacent.semiconj_decim`,
  `DoubledAgree.semiconj_decim` with its witness at rule 94,
  `semiconj_decim_f22`), so the tower above each of those eleven rules is
  rule 90's own; at rule 22 the one-parity class is too big
  (`not_semiconj_decim_f22_oneParity`). *Rule Space* Proposition 5.10.
- **What the first level of the tower sees** (`LevelHits.lean`): at rule 90,
  flipping one cell of any finitely supported configuration leaves the
  decimated reading of every `k * 2 ^ M`-th iterate unchanged exactly when the
  cell is off the sampled residue (`decim_iterate_f90_add_single_eq_iff`), and
  the same holds for a flip keeping the one-parity class of a rule agreeing
  with rule 90 off adjacent cells and the coset class at rule 22
  (`AgreesOffAdjacent.decim_iterate_add_single_eq_iff`,
  `decim_iterate_f22_add_single_eq_iff`, each with its witness); at each of
  the eleven rules of the tower above, one flip off the class
  and off the residue is seen at the first level
  (`decim_iterate_add_single_ne_oneParityHosts`,
  `decim_iterate_add_single_ne_doubledHosts`,
  `decim_iterate_f22_add_single_ne`), while a gap-filling flip at rule 18
  leaves every iterate from one step on unchanged
  (`finRule_f18_iterate_add_gapFill`). *Rule Space* Proposition 5.11.
- **Bounded internal gaps exclude reproduction** (`BoundedGaps.lean`):
  an internal gap is a run of clear cells between two set cells, bounded by `m` in
  `FiniteConfiguration.GapLe` and runs of set cells in `FiniteConfiguration.OnesLe`, both
  holding at the support diameter (`FiniteConfiguration.gapLe_diam`,
  `FiniteConfiguration.onesLe_diam`). At any update of finitely supported configurations, a
  pattern along whose orbit every internal gap stays at most a bound is not reproduced
  (`not_reproduces_of_gapLe`, proving `NotReproducesOfGapLe`). One step of a rule keeps every
  internal gap at most the larger of its bound and 2 whenever three consecutive triples sent to
  `0` force their middle cells clear (`LocalRule.ThreeZerosClear.gapLe_finRule`, with its
  witness), and at rules 234 and 248 outside that condition (`gapLe_finRule_wolfram234`,
  `gapLe_finRule_wolfram248`), which together give it at the 21 rules of `gapClassA`
  (`gapStepClassA`). No four consecutive triples sent to `1` bounds every run of set cells of an
  image by 3 (`LocalRule.FourOnesFree.onesLe_finRule`), and four consecutive triples sent to `0`
  forcing their middle cells equal keeps the gaps at most the larger of their bound and 3
  (`LocalRule.FourZerosConst.gapLe_finRule`, with its witness), as do rules 28 and 70 outside it
  (`gapLe_finRule_wolfram28`, `gapLe_finRule_wolfram70`), which give the bound on gaps and runs
  of set cells at the seven rules of `gapClassB` (`gapStepClassB`). So no rule of `gapClassA` and
  `gapClassB`, twenty-eight growing rules, reproduces a pattern (`not_reproduces_gapClasses`,
  through `not_reproduces_of_gapStep`). Two steps on, the first image bounds the second whenever
  seven constant cells of a second image force the cells beneath them constant
  (`LocalRule.SevenConstLift.twoStep`, with its witness), which holds at rules 62 and 118
  (`gapClassC`), so neither reproduces a pattern either (`not_reproduces_gapClassC`). At rules
  202 and 216 (`gapClassD`) the bound is on the stretches between set cells holding no two
  adjacent set cells (`FiniteConfiguration.PairFreeLe`, which bounds the gaps by
  `FiniteConfiguration.PairFreeLe.gapLe` and holds at the diameter by
  `FiniteConfiguration.pairFreeLe_diam`): no image reads the rule's four-cell word
  (`FiniteConfiguration.Avoids`; `avoids_finRule_wolfram202`, `avoids_finRule_wolfram216`), and
  from a state avoiding it one step keeps the bound (`pairFreeLe_finRule_wolfram202`, with its
  witness, `pairFreeLe_finRule_wolfram216`), so neither rule reproduces a pattern
  (`not_reproduces_gapClassD`); the quiescent rules reproducing a pattern lie among 22. *Rule
  Space* Propositions 5.12 to 5.14.

- **The window at a moving end** (`EdgeWindow.lean`): the window of a given width read
  rightwards from the leftmost set cell (`FiniteConfiguration.leftEnd`,
  `FiniteConfiguration.leftWindow`). At a quiescent rule sending `001` to `1` the leftmost set
  cell moves left one cell a step (`FiniteConfiguration.leftEnd_finRule`) and cell `j` of the
  image's window reads cells `j - 2` to `j` of the state's (`FiniteConfiguration.leftWindow_finRule`,
  with its witness), so equal windows stay equal (`leftWindowClosed`, proving
  `LeftWindowClosed`; the hypothesis load-bearing at rule 4 by `not_leftWindowClosed_wolfram4`).
  At rule 54 every window of width `W` is, from `5 * ((W + 3) / 4)` steps on, a string of the
  blocks `1000` and `1110`, the two rows of its ether (`EtherBlocks`; `etherBlocksLate54`,
  proving `EtherBlocksLate54`, by induction over blocks; not yet at step 7 by
  `not_etherBlocks_early_wolfram54`; `etherBlocks_single_wolfram54` and
  `not_etherBlocks_single_wolfram30` at the single cell), and copies of a pattern at gap `G`
  read the pattern's window of width `diam p + G` (`leftWindowCopies`, proving
  `LeftWindowCopies`, with its witness). So rule 54 reproduces no pattern
  (`not_reproduces_wolfram54`; `not_reproduces_wolfram54_of_window` takes the three statements
  as hypotheses), and the quiescent rules reproducing a pattern lie among 21. *Rule Space*
  Proposition 5.19.

- **The columns at a moving end** (`EdgeColumns.lean`): reading the window at a moving left end
  column by column, three statements are stated as propositions: the window of a reproduced
  pattern is purely periodic at every gap (`LeftWindowPeriodic`, proved by `leftWindowPeriodic`,
  with its witness at rule 90), a family of purely periodic
  columns obeying the window recurrence at a rule sending `001`, `011` and `100` to `1` with
  `f a 1 0 = f a 1 1` is narrow (`PeriodicColumnsNarrow`), and reflection carries reproduction to
  the mirror rule (`ReproducesReflect`). From them such a rule reproduces no pattern
  (`not_reproduces_of_columns`, its hypotheses meeting at rule 30 by
  `not_reproduces_of_columns_nonvacuous`), and so do rules 30 and 86
  (`not_reproduces_wolfram30_of_columns`, `not_reproduces_wolfram86_of_columns`). Each of the four
  rule conditions is needed by an argument from them alone: rules 60, 18, 26 and 126 each fail one
  and reproduce a pattern (`exists_reproduces_wolfram60`, `exists_reproduces_wolfram18`,
  `exists_reproduces_wolfram26`, `exists_reproduces_wolfram126`). The narrowness is proved
  (`periodicColumnsNarrow`, with its witness at rule 30's window `1100`), so such a rule
  reproduces no pattern (`not_reproduces_of_bits`) and neither does rule 30
  (`not_reproduces_wolfram30`); reflection carries reproduction to the mirror rule
  (`reproducesReflect`, with its witness at rule 60), so rule 86 reproduces no pattern either
  (`not_reproduces_wolfram86`), and the quiescent rules reproducing a pattern lie among 19.
  *Rule Space* Proposition 5.20.

- **Bounded column periods at a moving end** (`EdgeFamilies.lean`): every purely periodic family
  of window cells at a rule having every column of a bounded period (`PeriodicColumnsBounded`), a
  quiescent rule sending `001` to `1` with `f a b 0 = b` reproduces no pattern
  (`not_reproduces_of_periodicColumnsBounded`, its rule hypotheses meeting at rule 110 by
  `not_reproduces_of_periodicColumnsBounded_nonvacuous`), and so do rules 110 and 124 when the bound
  64 holds at rule 110 (`not_reproduces_wolfram110_of_bounded`,
  `not_reproduces_wolfram124_of_bounded`). The bound is needed: rule 102 meets the rule hypotheses
  and reproduces a pattern (`exists_reproduces_wolfram102`).

- **Rule 110's window column families** (`Rule110Families.lean`, `Rule110Bound.lean`): six tables of
  64-bit column words (`rule110Tables`), each ending in a shift symmetry (`rule110Tails`), with the
  complement of each column that never merges leading to a listed table (`rule110Siblings`),
  decided by the kernel, carry every purely periodic window family at rule 110, so every column has
  a period dividing 64 (`periodicColumnsBounded_wolfram110`, with its witness at every width), and
  rules 110 and 124 reproduce no pattern (`not_reproduces_wolfram110`, `not_reproduces_wolfram124`):
  the quiescent rules reproducing a pattern lie among 17. *Rule Space* Proposition 5.21.

- **Rule 106 reproduces a pattern** (`Rule106.lean`): rule 106's window map (`window106`), a cell map
  doubling positions (`renormCell`, `renorm`, with `renorm_renormCell` and `renorm_pairLattice`), pairs
  `11` on a lattice of spacing 6 (`pairLattice`) and copies of the pattern `1101` on it
  (`copiesLattice`), and the full window of a state (`FiniteConfiguration.fullWindow`). From three
  statements taken as hypotheses — the orbit of the pair renormalizing four steps to one
  (`Rule106Renorm`), 24 steps doubling a lattice of pairs (`Rule106Step24`), and two steps turning
  pairs into copies (`Rule106TwoSteps`) — rule 106 reproduces the pattern of cells 0, 1 and 3
  (`reproduces_wolfram106_of_window`) and rule 120 its reflection
  (`reproduces_wolfram120_of_window`); the 24th iterate is two copies (`copies_window106_nonvacuous`).
  Pieces on disjoint blocks whose last two cells stay clear evolve alone (`blockLattice`, `blockStep`,
  `window106_blockLattice`, `window106_iterate_blockLattice`), which proves the 24 steps
  (`rule106Step24`, with its witness) and the two steps (`rule106TwoSteps`). On the windows whose
  runs of two or more set cells start at multiples of 3 (`Rule106Class`), four steps commute with the
  cell map (`renorm_window106_four`, with its witness; the class needed, by
  `not_renorm_window106_four_of_offphase`) and the map with up to three steps keeps the class
  (`rule106Class_renorm_iterate`), so the orbit renormalizes (`rule106Renorm`), and rules 106 and 120
  reproduce a pattern with no hypothesis left (`reproduces_wolfram106`, `reproduces_wolfram120`).

- **Exactly seventeen rules reproduce a pattern** (`ReproductionClassification.lean`): a quiescent
  radius-one rule reproduces some pattern without bound exactly when its Wolfram number is one of
  seventeen (`reproducingNumbers`, `reproduces_iff_mem`, `reproducing_card`), each of them quiescent
  and growing (`reproducingNumbers_quiescent_growing`), the split of the 54 growing rules decided by
  the kernel. *Rule Space* Proposition 5.22.

- **Rule 106 is its own next level** (`Rule106Level.lean`): the windows whose runs of two or more
  set cells start at multiples of 3, cells 0 and 1 free (`Rule106Runs`; `Rule106Class` is this with
  cells 0 and 1 set, `rule106Class_iff`), and those whose orbit keeps that condition
  (`Rule106Stays`). One step renormalizes exactly on the condition (`Rule106RenormIff`, proved as
  `rule106RenormIff`, with `renorm_window106_four_of_runs` and the witness
  `rule106RenormIff_nonvacuous`), and the cell map with up to three steps keeps it
  (`Rule106RunsRenorm`, proved as `rule106RunsRenorm`). So four steps commute with the cell map
  along an orbit exactly when the orbit keeps the condition (`renorm_window106_iterate_iff`), the
  cell map keeps such orbits (`rule106Stays_renorm`), and `4 ^ m` steps on the `m`-th image are one
  step below (`renorm_pow_window106_iterate`, with its witness at the pair,
  `renorm_pow_window106_iterate_nonvacuous`; the pair's orbit keeps the condition,
  `rule106Stays_pair`), each also stated from the two statements as hypotheses
  (`renorm_window106_iterate_iff_of`, `rule106Stays_renorm_of`, `renorm_pow_window106_iterate_of`);
  a window keeping the condition at the start only is not enough (`not_renorm_window106_eight`).
  *Rule Space* Proposition 5.23.

- **Rule 106 reproduces every state on the orbit of the pair** (`Rule106Patterns.lean`): a window
  clear from cell `m` is clear from cell `m + 2k` after `k` steps (`window106_iterate_eq_zero`); a
  state whose full window is a block lattice of another state's piece, at a spacing past its
  diameter plus `G`, is that many copies of it at gap `G` (`copies_of_fullWindow_blockLattice`); so
  rule 106 reproduces the state `n` steps from the pair at every `n`
  (`reproduces_wolfram106_orbit`) and rule 120 the mirror state (`reproduces_wolfram120_orbit`),
  with its witness at the 27th iterate as two copies of the third
  (`copies_window106_orbit_nonvacuous`). *Rule Space* Proposition 5.24.

- **Rule 106's level against a hit** (`Rule106Hits.lean`): up to three steps after the cell map,
  read at the cells it lands on, return the window at every window
  (`window106_iterate_renorm_renormCell`, four steps too many by
  `not_window106_four_renorm_renormCell`), so on a staying window the level reads its own state at
  every host time and every height (`window106_iterate_renorm_pow_renormCell`, the staying
  hypothesis needed by `not_window106_iterate_renorm_renormCell_eight`); a hit at a cell changes no
  cell below it and changes the cell at every time (`window106_iterate_add_single`), so a hit on a
  sampled cell is seen at every step (`window106_iterate_add_single_renormCell_ne`); off the sampled
  cells (`renormCell_ne_two_five`) the hit at cell 2 on the renormalized successor of the pair, the
  host one step later, is unseen at every level step (`window106_unseen_hit`), and the hit at cell 5
  on the renormalized third iterate is seen at level step one (`window106_seen_hit`). *Rule Space*
  Proposition 5.29.

- **Rule 106's level off its sampled cells is not local** (`Rule106Sight.lean`): the orbit of the
  pair is clear from cell `12 * 2 ^ a - 3` on through step `32 * 4 ^ a - 7`
  (`window106_iterate_pair_eq_zero_of_le`, both bounds met at once by
  `window106_iterate_pair_eq_zero_of_le_nonvacuous`), sharp one step later at `a = 1`
  (`window106_iterate_pair_sharp`); a window plus a window shifted right by `c` cells (`windowShift`)
  evolves as the two apart while the first stays clear from cell `c - 2`
  (`window106_iterate_add_windowShift`); so the hit at cell 2 of the renormalized pair lattice on
  `{0, 2 ^ a}` is seen at level step `8 * 4 ^ a + 1` (`window106_seen_hit_far`), while at the lone
  pair, which that window matches on every cell below `12 * 2 ^ a`, the same hit is unseen at every
  level step (`window106_unseen_hit_pair`, `window106_sight_not_local`). *Rule Space*
  Proposition 5.38.

- **Rule 106's reproduction reduced to its roots** (`Rule106Roots.lean`, with three statements in
  `ReproducedPatterns.lean`): at a quiescent rule one-to-one on finitely supported states, a state
  whose image is reproduced is reproduced (`Reproduces.of_finRule`, witnessed by
  `Reproduces.of_finRule_nonvacuous`), so a state is reproduced exactly when any of its iterates is
  (`Reproduces.iterate_iff`), and at every quiescent rule a state periodic up to translation is never
  reproduced (`Reproduces.not_of_iterate_eq_translate`, with
  `Reproduces.not_of_iterate_eq_translate_nonvacuous`). At rule 106, one-to-one
  (`finRule_wolfram106_injective`), the image's leftmost set cell is one left of the state's
  (`finRule_wolfram106_leftEndpoint`) and its rightmost at most one left of the state's
  (`finRule_wolfram106_rightEndpoint`), so no state is wider than its image
  (`FiniteConfiguration.diam_le_diam_finRule_wolfram106`); every nonzero state is an iterate of a
  state with no predecessor or is periodic up to translation
  (`exists_notMem_range_or_iterate_eq_translate_wolfram106`), and a nonzero state is reproduced
  exactly when a state with no predecessor it is an iterate of is (`reproduces_wolfram106_iff_root`,
  witnessed at the pair by `reproduces_wolfram106_iff_root_nonvacuous`). *Rule Space* Proposition
  5.39.

- **Rule 106 at the leftmost cell** (`Rule106Leftmost.lean`): with `FiniteConfiguration.dropLeftmost`
  the state with its leftmost set cell cleared, a predecessor of two states, the second at least
  three cells right of the first, gives one of the first or of the second cleared
  (`mem_range_or_dropLeftmost_mem_range_wolfram106`, witnessed by
  `mem_range_or_dropLeftmost_mem_range_wolfram106_nonvacuous`); so a reproduced state with no
  predecessor has a predecessor once cleared (`Reproduces.dropLeftmost_mem_range_wolfram106`,
  witnessed at the pair by `Reproduces.dropLeftmost_mem_range_wolfram106_nonvacuous`, the
  hypothesis of no predecessor load-bearing at the pair's image,
  `Reproduces.dropLeftmost_mem_range_wolfram106_root_load_bearing`). A state whose only adjacent
  set cells are its two rightmost (`FiniteConfiguration.RightPairOnly`) has no predecessor
  (`FiniteConfiguration.RightPairOnly.notMem_range_wolfram106`) and is reproduced exactly when its
  diameter is 2 (`FiniteConfiguration.RightPairOnly.reproduces_wolfram106_iff`), the state `1011`
  not reproduced (`not_reproduces_wolfram106_single_zero_add_single_two_add_single_three`).
  *Rule Space* Proposition 5.41.

- **Rule 106 at the states its pair's orbit shadows** (`Rule106Shadow.lean`): every set cell of
  the `k`-fold renormalization of a window lies at a residue `0`, `1` or `3 * 2 ^ (k - 1) + 1`
  modulo `3 * 2 ^ k` (`renorm_iterate_eq_zero`), so a cell `δ` right of a set cell is clear for
  `2 ≤ δ` and `δ + 2 ≤ 3 * 2 ^ (k - 1)` (`renorm_iterate_eq_zero_add`, sharp by
  `renorm_iterate_eq_zero_add_sharp`), and the pair's orbit at the step `4 ^ k * u` is the `k`-fold
  renormalization of its orbit at the step `u` (`window106_iterate_four_pow_mul_pair`). A state
  whose window agrees, at every step and every cell past a bound, with the pair's orbit moved some
  cells right (`FiniteConfiguration.PairShadowed`) is reproduced exactly when its diameter is 2
  (`FiniteConfiguration.PairShadowed.reproduces_wolfram106_iff`, both sides met by
  `FiniteConfiguration.PairShadowed.reproduces_wolfram106_iff_nonvacuous`, the shadow load-bearing
  at the pair's image by `FiniteConfiguration.PairShadowed.reproduces_wolfram106_iff_load_bearing`),
  the second of several copies read off the full window by `Copies.fullWindow_second_copy`; the
  states with cells `0, 1, 3, 4, 6, 7`, `0, 1, 3, 4, 9, 10`, `0, 1, 6, 7, 12, 13` and
  `0, 1, 3, 4, 6, 7, 9, 10, 12, 13` set are shadowed, by a finite certificate
  (`pairShadowed_wolfram106_cells`), and so are not reproduced (`not_reproduces_wolfram106_cells`).
  *Rule Space* Proposition 5.42.

- **Rule 106's splice at a lone cell** (`Rule106Splice.lean`): the window of width 11 at an integer
  position (`pairWindow`); the windows of the pair's orbit lie in six finite lists by the class of
  the position modulo 6 (`pairWindowLanguage`, `pairWindow_mem_language`), since the window of up to
  three steps after the cell map is a fixed function of the window before
  (`renormBits`, `imageWindow`, `pairWindow_window106_iterate_renorm`) and the lists are closed under
  it (`imageWindow_mem_language`, a kernel-decided computation). So the pair with one more set cell
  `c` cells right of it, `c % 6 = 3`, has at every step the cells below `c` of the pair's orbit and
  the cells past `c` of the orbit two steps ahead (`window106_iterate_pair_add_single`, with content
  by `window106_iterate_pair_add_single_nonvacuous`, the residue not weakened to `c % 3 = 0` by
  `window106_iterate_pair_add_single_six`); two steps take the chain of `m` pairs three cells apart
  (`pairChain`) to the pair with one more set cell at `3 * m` (`window106_iterate_two_pairChain`), so
  the chain's state (`pairChainCells`) is shadowed for odd `m` (`pairShadowed_pairChain`) and not
  reproduced for odd `m ≥ 3` (`not_reproduces_wolfram106_pairChain`, both sides met by
  `not_reproduces_wolfram106_pairChain_nonvacuous`). *Rule Space* Proposition 5.43.

- **The lattices of pairs at rule 106** (`Rule106Lattices.lean`): the chain of an odd number of
  pairs keeps the run condition at every step (`rule106Stays_pairChain`); the cell map carries a
  shadow, a staying window agreeing with the pair's orbit from a cell `B` on giving its
  renormalization agreeing from `2 * B + 6` on (`window106_iterate_renorm_eq_of_shadow`, witnessed
  by `window106_iterate_renorm_eq_of_shadow_nonvacuous`); the renormalization of a chain is the pair
  lattice of `{0, ..., m - 1}` (`renorm_pairChain`) and six steps from it give the chain of twice its
  pairs (`window106_iterate_six_pairLattice_range`), so the chain of `2 ^ j * m` pairs is
  `2 * (4 ^ j - 1)` steps from the `j`-fold renormalization of the chain of `m`
  (`window106_iterate_renorm_pow_pairChain`). With `pairChainAt k m` the window with a pair at each
  cell `3 * 2 ^ k * y`, `y < m` (`renorm_iterate_pairChain`, its cells `pairChainAtCells`), the
  lattice of `m ≥ 1` pairs at the spacing `3 * 2 ^ k` is reproduced exactly when `m` is a power of
  two (`reproduces_wolfram106_pairChainAt_iff`, both sides met by
  `reproduces_wolfram106_pairChainAt_iff_nonvacuous`). *Rule Space* Proposition 5.44.

- **Rule 106's left end as an odometer** (`Rule106Odometer.lean`): the window map is the
  triangular step of the product of cells `j - 2` and `j - 1` (`readBelow106`,
  `readsBelow_readBelow106`, `window106_eq_triangularStep`), so the classical package's
  `EdgePeriods` applies: with `prefixPeriod106 w m` the least positive time at which the cells
  below `m` return, the cells below `m` repeat with it (`window106_iterate_eq_of_add_prefixPeriod106`),
  the period at width `m + 1` is the period at `m` or twice it
  (`prefixPeriod106_succ_eq_or_eq_two_mul`), every period is a power of two
  (`prefixPeriod106_eq_two_pow`), and at a doubling the cell `m` gains one over a period
  (`window106_iterate_apply_add_prefixPeriod106_of_eq_two_mul`). The copies test: a window
  agreeing with the start below `m`, differing from it at `m` and reached on the cells below
  `m + 1` at time `t` forces the doubling at `m + 1` and
  `t % (2 * prefixPeriod106 w m) = prefixPeriod106 w m` (`prefixPeriod106_succ_eq_two_mul_of_agree`,
  `mod_two_mul_prefixPeriod106_eq_of_agree`, the three hypotheses met by
  `mod_two_mul_prefixPeriod106_eq_of_agree_nonvacuous`). *Rule Space* Proposition 5.45; the
  instance is Rowland's sentence at rule 106 by name (2006, §4), the copies test is stated here.

- **Rule 22 on the patterns of one parity** (`Rule22Parity.lean`): the reduction of a finite
  configuration, its state read at the even cells (`FiniteConfiguration.reduction`,
  `FiniteConfiguration.reduction_apply`); from a configuration clear at the odd cells, rule 22 at
  time `2t` is again clear there and its reduction is rule 146's state `t` steps from the reduction
  (`finRule_f22_iterate_two_mul_reduction`, the classical package's
  `Rule22Sparse.iterate_step_rule22_two_mul_reduction`); so such a configuration reproduced by rule
  22 has a reduction reproduced by rule 146 (`Reproduces.reduction_f146`, witnessed by
  `Reproduces.reduction_f146_nonvacuous`), a pattern of one parity is reproduced by rule 22 exactly
  when it is nonzero and lies in one coset of `4ℤ`
  (`reproduces_f22_iff_supportInCoset_of_oneParity`, the parity load-bearing at the pattern `111`,
  `reproduces_f22_iff_supportInCoset_of_oneParity_load_bearing`), and a reproduced pattern with an
  iterate of one parity lies, or its image lies, in one coset of `4ℤ`
  (`supportInCoset_of_reproduces_f22_of_iterate_oneParity`, witnessed by
  `supportInCoset_of_reproduces_f22_of_iterate_oneParity_nonvacuous`). *Rule Space* Proposition
  5.40.

- **A word never created in place, and the patterns it keeps a rule from reproducing**
  (`NeverCreated.lean`): a state reads a word at a cell, the cells where it does and their number
  (`FiniteConfiguration.Reads`, `FiniteConfiguration.occurrences`, `FiniteConfiguration.occCount`,
  `FiniteConfiguration.mem_occurrences`); a rule never creates a word in place when every
  occurrence in an image sits over one in the state at the same cell
  (`LocalRule.NeverCreatedInPlace`), and then the number of occurrences never increases
  (`NeverCreatedInPlace.occurrences_subset`, `NeverCreatedInPlace.occCount_finRule_le`), copies
  carry it at every gap for a word with set end letters (`occCount_copies`), and the rule
  reproduces no pattern reading the word (`NeverCreatedInPlace.not_reproduces`, witnessed by
  `NeverCreatedInPlace.not_reproduces_nonvacuous`); rule 22 never creates `10101` in place,
  exactly one window of seven cells, `0101010`, having an image reading it at the middle
  (`neverCreatedInPlace_f22_10101`), so it reproduces no pattern reading `10101`
  (`not_reproduces_f22_of_reads_10101`), the pattern `110101` among them (`p110101`,
  `diam_p110101`, `not_reproduces_f22_110101`), whose orbit never meets one parity
  (`not_oneParity_iterate_f22_110101`); the property fails at rule 90, where `10001` steps to a
  state reading `10101` twice (`p10001`, `neverCreatedInPlace_f22_10101_load_bearing`); and at a
  rule with both taps the diameter of a nonzero state grows by two a step
  (`FiniteConfiguration.diam_finRule_eq_add_two`, `FiniteConfiguration.diam_iterate_finRule`), a
  nonzero state of one parity has odd diameter (`FiniteConfiguration.OneParity.odd_diam`), so no
  iterate of a nonzero state of even diameter is of one parity
  (`not_oneParity_iterate_of_even_diam`, at rule 22 `not_oneParity_iterate_f22_of_even_diam`),
  both taps load-bearing at rules 4, 16 and 2 (`diam_finRule_eq_add_two_load_bearing`). *Rule
  Space* Proposition 5.46.

- **A count with a potential certificate never increases, and excludes reproduction**
  (`PotentialCount.lean`): the window of `W` cells from a cell, the cells whose window meets the
  support, and the additive local count of a weight on the windows (`FiniteConfiguration.window`,
  `FiniteConfiguration.windowSites`, `FiniteConfiguration.localCount`,
  `FiniteConfiguration.localCount_eq_sum`); the middle, first and last cells of a window of `W +
  2` cells and the rule at its middle (`windowMiddle`, `windowTail`, `windowHead`,
  `LocalRule.imageMiddle`); a potential certificate, an integer weight on the windows of `W + 1`
  cells with the certificate inequality at every window of `W + 2` cells
  (`LocalRule.PotentialCert`), which makes the count never increase in one step
  (`PotentialCert.localCount_finRule_le`); copies at a gap of at least `W - 1` carry the count
  (`localCount_copies`, the gap load-bearing at `localCount_copies_gap_load_bearing`); the
  exclusion with the copies bound asked from a gap on (`not_reproduces_of_count_mono_gap`), so a
  rule with a certificate reproduces no pattern of positive count (`PotentialCert.not_reproduces`,
  witnessed by `PotentialCert.not_reproduces_nonvacuous`); at rule 22 two weights of width 9 with
  certificates decided over the 2048 windows (`phiA`, `piA`, `potentialCert_f22_phiA`; `phiB`,
  `piB`, `potentialCert_f22_phiB`) exclude the patterns `101101` and `1011001` (`p101101`,
  `localCount_phiA_p101101`, `not_reproduces_f22_101101`, `p101101_not_reads_10101`,
  `diam_p101101`; `p1011001`, `localCount_phiB_p1011001`, `not_reproduces_f22_1011001`,
  `p1011001_not_reads_10101`), neither reading `10101`; the certificate fails at rule 90, where
  `1001` steps to `101101` and the first count rises (`p1001`,
  `potentialCert_f22_phiA_load_bearing`). *Rule Space* Proposition 5.47.

- **Rule 90 at half speed on doubled states** (`Doubling.lean`): writing each
  cell twice (`dbl`), every quiescent rule agreeing with rule 90 on the six
  neighbourhoods with two equal adjacent cells (`DoubledAgree`) takes the
  doubling of a state in two steps to the doubling of one step of rule 90
  (`finRule_two_dbl`), and in `2 ^ (M + 1)` steps to that of `2 ^ M`
  (`finRule_iterate_dbl`). Exactly four rules agree so
  (`card_doubledAgree`, `doubledAgree_cases`): 90, 94, 122 and 126, the four Rupe and
  Crutchfield (2018) find acting as rule 90 where every run of equal cells is even. Rule 22
  does not, and two of its steps break a doubled state (`not_doubled_f22`).
  *Rule Space* Proposition 5.8.
- **Every pattern of a mechanism's class is reproduced** (`ReproducedPatterns.lean`): the identities
  behind the fifteen reproducing rules other than 106 and 120 hold at every state of their class, so
  a linear rule reproduces every nonzero pattern (`LinearTaps.reproduces_of_ne_zero`, by the
  classical package's Frobenius identity), a rule agreeing with rule 90 off adjacent cells every
  nonzero one-parity pattern (`AgreesOffAdjacent.reproduces_of_oneParity`), a rule agreeing with it
  at equal adjacent cells every doubled nonzero pattern (`DoubledAgree.reproduces_dbl`), and rule 22
  every nonzero pattern supported in one coset of `4ℤ` (`reproduces_f22_of_supportInCoset`), each
  with a witness at a fixed rule and pattern (*Rule Space* Proposition 5.25); and the reproduced set
  is closed under the rule and under translation: a quiescent rule on copies at gap at least two is
  the same copies of the image at gap two less (`finRule_copies`, the gap load-bearing at rule 18,
  `finRule_copies_gap_load_bearing`), so a reproduced pattern's image is nonzero and reproduced
  (`Reproduces.finRule_ne_zero`, `Reproduces.step`), as is every state on its orbit
  (`Reproduces.iterate`) and every translate (`Reproduces.translate`), and rule 22 reproduces every
  state on the orbit of a coset pattern (`reproduces_f22_iterate_of_supportInCoset`). *Rule Space*
  Proposition 5.26.

- **Two defect counts, and the patterns a rule cannot reproduce** (`DefectCounts.lean`): the kink
  count of a state is the number of its set cells whose next set cell lies at odd distance
  (`kinkCount`, the kinks of Sabrié and Törmä after Kůrka), zero exactly on the one-parity states
  (`kinkCount_eq_zero_iff`), and the odd-run count is the kink count of the boundary state
  (`boundary`, `oddRunCount`), zero exactly on the translates of a doubled state
  (`oddRunCount_eq_zero_iff`); a count that one step never increases and that `k` copies at a
  positive gap carry at least `k` times excludes the reproduction of every pattern of positive
  count (`not_reproduces_of_count_mono`, with a fixed instance meeting its hypotheses and the
  support cardinality as such a count, `card_support_copies_le`); so under the monotonicity of the
  kink count and its copies bound, stated as the hypotheses `KinkCountMono` and `KinkCountCopies`,
  a rule agreeing with rule 90 off adjacent cells reproduces exactly the nonzero one-parity
  patterns (`AgreesOffAdjacent.reproduces_iff_oneParity`), and under the odd-run count's
  (`OddRunCountMono`, `OddRunCountCopies`) a rule agreeing with it at equal adjacent cells exactly
  the nonzero translates of doubled patterns (`DoubledAgree.reproduces_iff_dbl`); the positive gap
  is load-bearing in the odd-run bound (`oddRunCountCopies_gap_load_bearing`). The two copies
  bounds are proved (`kinkCountCopies`, `oddRunCountCopies`); the two monotonicities are stated
  here and proved in `KinkMonotone.lean` at six rules of the class, among forty-eight rules in
  all, and in `OddRunMonotone.lean` at rule 126.
- **Rule 222 and its dilation onto rule 254** (`Dilation.lean`): rule 254, the
  dilation, after rule 222 is rule 254 after rule 254 at every finite
  configuration (`finRule_f254_finRule_f222`, with `f222` and `f254`), the
  dilation is not injective (`not_injective_finRule_f254`), and the growing
  part of rule 222 under the support diameter is the nonzero states
  (`growingPart_f222_eq_ne_zero`); from the configurations of an `n`-cell
  window, `n` steps of rule 254 reach at most `(n + 1)²` configurations
  (`encard_image_iterate_f254_lightCone_le`), while at least `2^⌊(n − 3)/2⌋`
  blocks with single holes stay apart under every number of steps of rule 222
  (`exists_finset_injOn_iterate_f222`). *Guests* Proposition 7.29.
- **Rule 222 is not simulated by rule 254 up to rescaling** (`Rescaling.lean`):
  in the sub-automaton order up to rescaling (Boyer and Theyssier 2010) on
  finite configurations — block widths and time factors, and an injective map
  fixing the zero configuration whose image blocks are read from a bounded
  neighbourhood of blocks (`FiniteConfiguration.IsLocalMap`,
  `SimulatedUpToRescaling`, `SimulatedUpToRescaling.refl`) — no such map
  carries rule 222 into rule 254 (`not_rescaling_f222_f254`), by the two counts
  above; rule 254 is a factor of rule 222 all the same, the dilation.
  *Guests* Proposition 7.29.
- **From which starts three rules come to a reproduced pattern** (`ReproductionArrival.lean`): at
  rules 18 and 146 some iterate of a finite configuration is a reproduced pattern exactly when its
  support diameter is odd (`exists_reproduces_iterate_f18_iff`, `exists_reproduces_iterate_f146_iff`,
  by Jen's kink annihilation in the classical package), at rule 126 exactly when it is nonzero of
  even diameter (`exists_reproduces_iterate_f126_iff`, through one step of rule 102); of the `2 ^ n`
  configurations on `n` cells (`ncard_support_subset_Ico`) the number of odd diameter and of nonzero
  ones of one parity have closed forms (`ncard_odd_diam`, `ncard_oneParity`); and at rule 154, which
  reproduces the same patterns and is injective on finite configurations, a start of odd diameter
  never comes to one (`exists_odd_diam_not_reproduces_iterate_f154`). *Rule Space* Proposition 5.56.
  Boundary: no bound on the step at which the pattern comes.
- **Three more rules where no start comes to a reproduced pattern** (`ReproductionArrivalParity.lean`):
  at rules 26, 82 and 218 one step takes a nonzero finite configuration whose set cells are not all
  of one parity to one that is not of one parity (`not_oneParity_step_f26`,
  `not_oneParity_step_f82`, `not_oneParity_step_f218`, each with its `_nonvacuous` witness), so some
  iterate is a reproduced pattern exactly when the configuration is one already
  (`exists_reproduces_iterate_f26_iff`, `exists_reproduces_iterate_f82_iff`,
  `exists_reproduces_iterate_f218_iff`). *Rule Space* Proposition 5.58.
  Boundary: nothing at rule 22; rules 94 and 122 are the next entry's.
- **The starts that come to a reproduced pattern at rules 122 and 94**
  (`ReproductionArrivalDoubled.lean`): at rule 122 some iterate of a nonzero finite configuration
  is a reproduced pattern exactly when its diameter is even and it has two set cells at each end
  (`exists_reproduces_iterate_f122_iff`), since from such ends the orbit is rule 126's from some
  step no later than half the diameter (`exists_iterate_f122_eq_f126`); on `n ≥ 1` cells their
  number `N` satisfies `36 N + 32 = (5 - n % 2) 2 ^ n + 24 n` (`ncard_reproduces_iterate_f122`).
  At rule 94 some iterate is one exactly when the configuration or its image is
  (`exists_reproduces_iterate_f94_iff`), which is when it is a row of the blocks `00`, `11` and
  `1001`, read from its first set cell, with no `11` next to a `1001`
  (`exists_reproduces_iterate_f94_iff_blocks`); no image under rule 94 reads `00100`
  (`finRule_f94_not_lone`). *Rule Space* Propositions 5.59 and 5.60.
  Boundary: nothing at rule 22, the next entry's; Gravner and Griffeath (2012) have the agreement
  of rules 122 and 126 where no set cell is isolated.
- **Which starts of one parity come to a reproduced pattern at rule 22**
  (`ReproductionArrivalRule22.lean`): some iterate of a finite configuration of one parity is a
  reproduced pattern exactly when its diameter is 1 modulo 4
  (`exists_reproduces_iterate_f22_iff_of_oneParity`); a configuration with an iterate of one parity
  that is a reproduced pattern has diameter 1 modulo 4 and clear neighbours of both end cells, or 3
  modulo 4 and set ones (`ends_of_reproduces_iterate_f22`); and eleven of the words of six cells at
  the left end exclude an iterate of one parity (`not_oneParity_iterate_f22_of_reads`). *Rule Space*
  Proposition 5.61. Boundary: which starts of mixed parity arrive is not decided.
- **The left end at rules 18, 146 and 22** (`LeftEnd.lean`): read after `t` steps from the cell `t`
  places left of the first set cell of a finite configuration, at rules 18 and 146 the cells at
  the odd offsets below any bound are clear from some step on
  (`exists_forall_odd_offset_eq_zero_f18`, `exists_forall_odd_offset_eq_zero_f146`); at rule 22,
  cells clear at the odd offsets below a bound at one step are clear off the multiples of 4 at the
  later steps of that parity, from some step on (`exists_forall_off_four_eq_zero_f22`). *Rule
  Space* Proposition 5.62. Boundary: no bound on the step, and which left ends of rule 22 come to
  one parity is not decided.
- **Which second-order rules send every finite start apart** (`SecondOrder.lean`): the second-order
  rule of a quiescent rule, `(x, y) ↦ (y, F y + x)` on pairs of finite configurations with `F` its
  step (`LocalRule.secondOrder`), is a bijection (`LocalRule.secondOrder_bijective`), and a pair flies
  apart when from some step on every row is the row before moved right by one cell right of some cell
  and moved left by one left of it (`FliesApart`). Every pair does at exactly the tables 90, 94, 122,
  218 and 250 (`forall_fliesApart_iff`), from step `3 * ((w + 4) / 2)` for a pair on `w` cells
  (`LocalRule.OuterColumnClear.fliesApart`), by a condition on six cells that holds at these five
  (`outerColumnClear_ofWolfram_iff`); the pairs on two cells decide it
  (`forall_fliesApart_two_cells_iff`); and a pair flies apart exactly when its orbit comes to be rule
  90's (`exists_fliesApart_iff_eventually_f90`). Between the two rows stands a column of period two
  (`FliesApart.background`, `background_values`). At rule 250 every pair becomes two rows moving apart
  with nothing between (`splitsInTwo_secondOrder_250`), at rule 90 the pairs with two even parities,
  one in four (`splitsInTwo_secondOrder_90_iff`, `four_mul_ncard_splitsInTwo_90`). *Rule Space*
  Proposition 5.57. The construction is classical, apparently first suggested by Fredkin. Boundary:
  which pairs split in two at 94, 122 and 218 is not decided.
- **One state for every start under a flip a step** (`HitErasure.lean`): `z` is reached from `x` in
  `k` steps when some run of the rule leads from `x` to `z` with at most one cell flipped after each
  step (`ReachesWithHits`). At every quiescent rule one configuration is reached in exactly `4 * r + 6`
  steps from all the configurations on `r` cells in a row (`exists_forall_reachesWithHits`), so any
  finite set of configurations is brought to one (`exists_forall_mem_reachesWithHits`) and from some
  step on no function of the configuration tells two starts apart (`not_exists_reading_of_hits`). At
  93 rules the runs are steered through a table of words in a moving frame, which the kernel checks.
  *Rule Space* Proposition 6.4. Boundary: flips rarer than one a step, and wider rules.
- **Rare flips at the additive rules with at most two neighbours** (`AdditiveHits.lean`): with at
  most one cell flipped after every `g`-th step (`ReachesWithHits` at `U^[g]`), any two finite
  configurations are brought to one, in one number of blocks, at the additive rule whose new cell
  `i` is the sum of the old cells `i - a` and `i - b`, for any integers `a` and `b` and every `g ≥
  1` (`twoNeighbourRule`, `exists_reachesWithHits_common_twoNeighbourRule`), at every translation
  (`exists_reachesWithHits_common_translate`), and so at rules 60, 90, 102, 170, 204 and 240
  (`exists_reachesWithHits_common_of_additive`). The difference of the two runs plays alone, and
  after `2 ^ s` steps one of its cells has two images that two flips remove. *Rule Space*
  Proposition 6.5. Boundary: no bound on the number of blocks, two starts only, and nothing at rule
  150, which `Rule150Hits.lean` takes at four odd parts of the rate, or at a rule that is not
  additive.
- **The rules that reach the zero configuration at every rate of flips** (`ClearingHits.lean`): with
  at most one cell flipped after every `g`-th step, every finite configuration is brought to the
  zero configuration from some number of blocks on, for every `g`, at a quiescent rule with value
  zero at `001` and `100`, whose configurations never leave the interval of their cells
  (`exists_forall_reachesWithHits_zero_of_still`; 32 of the 256 rules, `card_still_rules`), and at a
  quiescent rule whose step never increases the number of set cells
  (`exists_forall_reachesWithHits_zero_of_card_le`). By number the two kinds are 56 rules
  (`exists_forall_reachesWithHits_zero_ofWolfram`, `card_clearing_rules`), and at those and at
  rules 60, 90 and 102, 59 rules in all, any two finite configurations are brought to one
  (`exists_reachesWithHits_common_ofWolfram`, `card_common_rules`). *Rule Space* Proposition 6.6.
  Boundary: nothing at the other 69 quiescent rules; 26 of them are `PatchHits.lean`'s, ten
  `BoundedHits.lean`'s, two `SeededHits.lean`'s and fourteen `FixedColumnHits.lean`'s.
- **Rare flips at 26 more rules, by patterns that persist** (`PatchHits.lean`): with at most one
  cell flipped after every `g`-th step, any two finite configurations are brought to one, for every
  `g`, at a quiescent rule at which two adjacent set cells stay set and an end grows
  (`exists_reachesWithHits_common_of_solid`), at one carrying the checkerboard
  (`exists_reachesWithHits_common_of_checkerboard`), at one whose columns in the frame that moves
  left are decided from the left (`exists_reachesWithHits_common_of_columns`), at one with
  standing stretches of alternate cells (`exists_reachesWithHits_common_of_standing`), and at the
  mirror image of any rule with the property (`exists_reachesWithHits_common_mirrorRule`). At the
  eight rules agreeing with rule 90 off adjacent cells two configurations of one common parity
  are, for `g ≥ 1` (`exists_reachesWithHits_common_of_oneParity`), and so any two at rules 18 and
  146 (`exists_reachesWithHits_common_f18`, `exists_reachesWithHits_common_f146`). By number, with
  the 59 of `ClearingHits.lean`, 85 of the 128 quiescent rules
  (`exists_reachesWithHits_common_ofWolfram_of_mem`, `card_common_rules_of_mem`). *Rule Space*
  Proposition 6.7. Boundary: no bound on the number of blocks, and nothing at the other 43
  quiescent rules, ten of them `BoundedHits.lean`'s, two `SeededHits.lean`'s and fourteen
  `FixedColumnHits.lean`'s.
- **Rare flips at ten bounded rules** (`BoundedHits.lean`): with at most one cell flipped after
  every `g`-th step, `g ≥ 1`, every finite configuration is brought to the zero configuration from
  some number of blocks on at a quiescent rule with the values of rules 6 and 134 off `111`
  (`exists_forall_reachesWithHits_zero_of_removal`) and at rule 166
  (`exists_forall_reachesWithHits_zero_f166`), the flips removing the leftmost cells, and any two
  finite configurations are brought to one at a quiescent rule with the values of rules 14 and 142
  off `111` (`exists_reachesWithHits_common_of_matching`), the flips matching blocks of two cells.
  By number, with the 85 of `PatchHits.lean` and the mirror images, 95 of the 128 quiescent rules
  (`exists_reachesWithHits_common_ofWolfram_of_mem_or_bounded`,
  `card_common_rules_of_mem_or_bounded`). *Rule Space* Proposition 6.8. Boundary: no bound on the
  number of blocks, and nothing at the other 33 quiescent rules at `g ≥ 2` beyond the pairs of
  one parity of `PatchHits.lean`, two of them `SeededHits.lean`'s and fourteen
  `FixedColumnHits.lean`'s.
- **Rare flips at rules 78 and 92** (`SeededHits.lean`): rule 78 is `b + c + b c + a c` (`f78`,
  `LocalRule.ofWolfram_78`), and with at most one cell flipped after every `g`-th step, `g ≥ 1`,
  any two finite configurations are brought to one there (`exists_reachesWithHits_common_f78`):
  a set cell followed by a clear cell stays, so one flip far to the left of both makes the two
  runs agree left of it, and flips at the rightmost `110` sweep each run to the blocks `10`.
  By number, with the 95 of `BoundedHits.lean` and the mirror image 92, 97 of the 128 quiescent
  rules (`exists_reachesWithHits_common_ofWolfram_of_mem_or_seeded`,
  `card_common_rules_of_mem_or_seeded`). *Rule Space* Proposition 6.9. Boundary: no bound on the
  number of blocks, and nothing at the other 31 quiescent rules at `g ≥ 2` beyond the pairs of
  one parity of `PatchHits.lean` at rules 26, 82, 154 and 210, fourteen of them
  `FixedColumnHits.lean`'s.
- **Rare flips at fourteen more rules, by columns that stay** (`FixedColumnHits.lean`): with at
  most one cell flipped after every `g`-th step, every finite configuration is brought to a nonzero
  one all of whose set cells `i` have `i + k g` of a chosen parity after `k` blocks, at a
  quiescent rule with `f 0 b c = c` and `f 1 1 0 = 0`
  (`exists_reachesWithHits_parity_of_fixedColumns`); with `f 1 0 0 = 1` also, and
  `g ≥ 1`, any two are brought to one, rules 26, 58, 154 and 186
  (`exists_reachesWithHits_common_of_fixedColumns`). Rule 74 is brought to the zero configuration
  (`exists_forall_reachesWithHits_zero_f74`), and any two are brought to one at rules 246 and 230
  (`exists_reachesWithHits_common_f246`, `exists_reachesWithHits_common_f230`). By number, with
  the 97 of `SeededHits.lean` and the mirror images, 111 of the 128 quiescent rules
  (`exists_reachesWithHits_common_ofWolfram_of_mem_or_fixedColumn`,
  `card_common_rules_of_mem_or_fixedColumn`). *Rule Space* Proposition 6.10. Boundary: no bound on
  the number of blocks, and nothing at the other 17 quiescent rules at `g ≥ 2` beyond
  `ScheduleCount.lean`'s two schedules, `Rule150Hits.lean`'s rates at rule 150,
  `Rule94Hits.lean`'s rule 94 and `Rule126Hits.lean`'s rule 126.
- **Rare flips at rule 94, between two words that stay** (`Rule94Hits.lean`): with at most one
  cell flipped after every `g`-th step, `g ≥ 1`, any two finite configurations are brought to one
  in one number of blocks (`exists_reachesWithHits_common_f94`). The word `101` stays whatever
  surrounds it, so one such word on each side confines the two runs to an interval, where the
  flips bring both to one word. *Rule Space* Proposition 6.14. Boundary: no bound on the number of
  blocks, and no statement counts this rule with the 111 of `FixedColumnHits.lean`.
- **Settings beside a set cell, and a normal form at the rule with two adjacent neighbours**
  (`GuardedHits.lean`): a run with guarded settings applies a map and then sets at most one clear
  cell that has a set neighbour (`ReachesWithSets`); it is a run with flips
  (`ReachesWithSets.reachesWithHits`), it composes (`reachesWithSets_add_iff`), the run that sets
  nothing is one (`reachesWithSets_iterate`), and from the zero configuration it reaches nothing
  else (`reachesWithSets_zero_iff`). At the additive rule `twoNeighbourRule 0 1`, run `g ≥ 1`
  steps a block, one number of blocks and one configuration serve every configuration whose lowest
  set cell is `lo` and that has no set cell beyond `hi`
  (`exists_forall_reachesWithSets_twoNeighbourRule`), so any two nonzero configurations are brought
  to one in one number of blocks (`exists_reachesWithSets_common_twoNeighbourRule`); the zero
  configuration and a single cell are not, at any `g`
  (`not_exists_reachesWithSets_common_zero_single`). *Rule Space* Lemma 6.20. Boundary: no bound on
  the number of blocks, no closed form of the configuration reached, and nothing at another rule.
- **Rare flips at rule 126, through doubled configurations** (`Rule126Hits.lean`): a rule agreeing
  with rule 90 where two adjacent cells are equal takes the doubling of a configuration in one step
  to the doubling of its image under `twoNeighbourRule 0 1`, moved one cell left
  (`LocalRule.finRule_dbl`). At rule 126 a flip beside four equal cells with a different cell
  beyond flips two cells of the image (`finRule_f126_add_single_of_ne_left`,
  `finRule_f126_add_single_of_ne_right`), and not without the different cell
  (`finRule_f126_add_single_load_bearing`); so one flip of a doubling makes a guarded setting of
  the image (`exists_finRule_f126_dbl_add_single`), and a run with guarded settings lifts to a run
  of rule 126 with flips (`ReachesWithSets.exists_reachesWithHits_f126`). With at most one cell
  flipped after every `g`-th step, `g ≥ 1`, any two finite configurations of rule 126 are brought
  to one in one number of blocks (`exists_reachesWithHits_common_f126`). *Rule Space* Lemmas 6.20
  and 6.21 and Proposition 6.22. Boundary: no bound on the number of blocks, nothing on a flip
  elsewhere, and no statement counts this rule with the 111 of `FixedColumnHits.lean`.
- **Some two states meet at every local rule and every rate** (`ScheduleCount.lean`): a run under
  a schedule of cells changes, after each block of `g` steps, the cell the schedule names by a
  fixed map of the states (`changedRun`). At a quiescent local rule of radius `r` over `q` states,
  when a finite state and a set `P` of cells lie in `w` consecutive cells and
  `q ^ (w + 2 r g K) < |P| ^ K`, two schedules over `P` of `K` blocks, alike before some block
  and naming two different cells there, end in one state
  (`RadiusRule.exists_changedRun_eq_of_lt`), so from every finite state at every `g` once `P` has
  more than `q ^ (2 r g)` cells (`RadiusRule.exists_changedRun_eq`). With a change of at most one
  cell after each block (`ReachesWithChange`, the flips of `HitErasure.lean` over two states,
  `reachesWithChange_iff_reachesWithHits`), at a rule one-to-one on finite states two states
  reached from any start that never meet with no change are brought to one
  (`RadiusRule.exists_ne_reachesWithChange`); the witnesses stand at rule 150. *Rule Space*
  Proposition 6.11. Boundary: no bound on the number of blocks in the last two, and two
  schedules from one start, or two states reached from it, not two given starts and not any two.
- **Two starts kept apart, and one start with two runs kept apart** (`ScheduleCount.lean`): at a
  map of the finite configurations onto themselves, over any values with a zero, with a change of
  at most one cell after each block of `g` steps, two configurations that reach no common one in
  equal numbers of blocks exist if and only if one start reaches, in one number of blocks, two
  such configurations (`exists_apart_iff_exists_apart_runs`); a local rule other than the identity
  meets the hypothesis (`exists_apart_iff_exists_apart_runs_nonvacuous`). *Rule Space* Proposition
  6.15. Boundary: neither side is shown to hold at any map, and nothing is said where the map is
  not onto.
- **Rare changes read backwards, and a count that never rises** (`MirrorHits.lean`): for a map `G`
  and an involution `R` with `R ∘ G` an involution, and changes that `R` reverses, `z` is reached
  from `x` in `k` blocks exactly when `R (G x)` is reached from `R (G z)` in `k` blocks
  (`ReachesBy`, `reachesBy_iff_mirror`). The second-order rule of every quiescent elementary rule
  is such a map, `R` the exchange of its two rows (`secondOrder_reachesBy_iff_mirror`), so every
  finite state is reached from the zero state exactly when the zero state is reached from every
  one (`secondOrder_forall_made_iff_forall_cleared`). And where a count, zero at the zero state
  alone, never rises and some change of one cell lowers it from every other state, every finite
  state is brought to zero at every rate (`reachesWithChange_zero_of_count`), as at a quiescent
  rule of any radius that never gains a nonzero cell
  (`RadiusRule.reachesWithChange_zero_of_card_support_le`); rule 170 meets the hypotheses
  (`reachesWithChange_zero_of_count_nonvacuous`). *Rule Space* Proposition 6.16. Boundary: neither
  side of the second equivalence is shown at any rule.
- **Rare changes that make a blocking word** (`BlockingHits.lean`): a word on at least `r` cells is
  blocking when it fixes its own cells at every later step, whatever stands beside it
  (`RadiusRule.IsBlocking`; Kari's lecture notes, with the whole word as the blocked segment). At a
  quiescent rule of any radius `r` over finitely many states, one-to-one on the finite
  configurations, where some run from the zero configuration with at most one cell changed after
  every `g`-th step holds such a word, any two finite configurations are brought to one
  (`exists_reachesWithChange_common_of_isBlocking`); rule 18's second-order rule meets the
  hypotheses (`exists_reachesWithChange_common_of_isBlocking_nonvacuous`). At the second-order rules
  of 46 elementary rules the conclusion holds at every `g` (`exists_reachesBy_common_secondOrder`).
  *Rule Space* Proposition 6.17. Boundary: no bound on the number of blocks, and nothing at the
  other quiescent rules.
- **Blocking words that take several changes, and every word at a permutive rule**
  (`BlockingHitsLater.lean`): at the second-order rules of 6, 20, 22, 38, 52, 54 and 146 too, any
  two finite configurations are brought to one at every `g`
  (`exists_reachesBy_common_secondOrder_later`). At a quiescent rule of any radius over finitely
  many states that is permutive in its leftmost cell, runs from the zero configuration with at most
  one cell changed after every `g`-th step make every finite word somewhere on the line
  (`exists_reachesWithChange_word_of_leftPermutive`); rule 30, which is not additive, meets the
  hypotheses (`exists_reachesWithChange_word_of_leftPermutive_nonvacuous`). *Rule Space*
  Propositions 6.18 and 6.19. Boundary: no bound on the number of blocks, and the statement
  gives no place for the word.
- **One pair of starts decides an additive map, and a rate reduces to its odd part**
  (`AdditiveHits.lean`): for a map of the finite configurations that is additive, commutes with
  translations and meets the squaring identity (two steps on a configuration spread to the even
  cells are one step, spread), with at most one cell flipped after every `g`-th step, any two
  finite configurations are brought to one, in one number of blocks, once the single cell left
  alone for one block and the zero configuration are (`exists_reachesWithHits_common_of_single`);
  and under the squaring identity alone that pair's meeting at rate `m` gives it at rate
  `m * 2 ^ r` (`exists_reachesWithHits_single_two_pow_mul`); where the map fixes the zero
  configuration too, the wait may be left out of the hypothesis
  (`exists_reachesWithHits_image_single_of_single`). *Rule Space* Proposition 6.12.
  Boundary: the squaring identity is a hypothesis, no bound on the number of blocks, and no
  hypothesis is shown to be needed.
- **A finite set of cells that serves every wait is enough at an additive map**
  (`AdditiveHits.lean`): for a map of the finite configurations that is additive and commutes
  with translations, with at most one cell flipped after every `g`-th step and no squaring
  identity asked, any two finite configurations are brought to one, in one number of blocks, once
  two different cells are such that for every `w` the configuration of those two set cells, left
  alone for `w` blocks, and the zero configuration are
  (`exists_reachesWithHits_common_of_pair`), or once a finite set of cells holds such a pair for
  every `w`, the pair free to change with `w` (`exists_reachesWithHits_common_of_finset`); the
  witness of the second statement's hypotheses is
  `exists_reachesWithHits_common_of_finset_nonvacuous` of `Rule150Hits.lean`, existential in the
  map, the rate and the set. *Rule Space* Proposition 6.13.
  Boundary: no map or rate is shown to have such a pair or set beyond the witness's proof, at
  rule 150 and rate 1; the first statement has no witness of its own; no bound on the number of
  blocks.
- **Rule 150 at the rates of odd part 1, 3, 5 and 7** (`Rule150Hits.lean`): the single cell left
  alone for one block and the zero configuration are brought to one at the rates 1, 3, 5 and 7,
  by four schedules of flips replayed in the kernel on states held as natural numbers
  (`exists_reachesWithHits_single_f150`), so any two finite configurations are brought to one at
  every rate `m * 2 ^ r` with `m` equal to 1, 3, 5 or 7 (`exists_reachesWithHits_common_f150`); the
  witnesses of the three general statements stand here, at rates 5, 3 and 7
  (`exists_reachesWithHits_common_of_single_nonvacuous`,
  `exists_reachesWithHits_single_two_pow_mul_nonvacuous`,
  `exists_reachesWithHits_image_single_of_single_nonvacuous`). *Rule Space* Proposition 6.12.
  Boundary: nothing at a rate whose odd part is 9 or more, and no bound on the number of blocks.
- **The kink count never increases at forty-eight rules** (`KinkMonotone.lean`): the kink
  count of a state is the number of kinks of its configuration in the classical package's sense
  (`kinkCount_eq_kinks`), so a rule sending `000` and `010` to zero and at most one of `011` and
  `110` to one never increases it (`kinkCountMono_of_atMostOne`, by the classical package's
  `Rule18Kinks.kinks_step_le`; rule 18's instance is Sabrié and Törmä's proposition), forty-eight
  rules in all (`card_kinkCountMono_class`), one of them outside the eight agreeing with rule 90
  off adjacent cells (`kinkCountMono_of_atMostOne_nonvacuous`), while rule 6, which sends `010`
  to one, creates a kink (`not_kinkCountMono_f6`). Six of the forty-eight agree with rule 90 off
  adjacent cells (`AgreesOffAdjacent.kinkCountMono`, `card_agreesOffAdjacent_atMostOne`): 18, 26,
  82, 146, 154 and 210 (`kinkCountMono_f18` to `kinkCountMono_f210`), while rules 218 and 90
  create kinks (`not_kinkCountMono_f218`, `not_kinkCountMono_f90`); so at those six rules the patterns
  reproduced are exactly the nonzero one-parity patterns
  (`AgreesOffAdjacent.reproduces_iff_oneParity_of_atMostOne`, `reproduces_iff_oneParity_f18` to
  `reproduces_iff_oneParity_f210`), the iff theorem's hypotheses met at once at rule 18
  (`AgreesOffAdjacent.reproduces_iff_oneParity_nonvacuous`).
- **The odd-run count never increases at rule 126** (`OddRunMonotone.lean`): rule 126 sets a cell
  exactly when its three cells are not all equal, so its image is the state's boundary set
  dilated by one cell (`dilate`, `finRule_f126_apply_boundary`), and dilating a state does not
  increase the kink count of its boundary (`kinkCount_boundary_dilate_le`): a kink of the dilated
  boundary is sent to the pair of set cells enclosing a clear stretch or to the first adjacent
  pair inside a run; so rule 126 never increases the odd-run count (`oddRunCountMono_f126`),
  while rules 94 and 122 do (`not_oddRunCountMono_f94`, `not_oddRunCountMono_f122`), and at
  rule 126 the patterns reproduced are exactly the nonzero translates of doubled patterns
  (`reproduces_iff_dbl_f126`), the iff theorem's hypotheses met at once there
  (`DoubledAgree.reproduces_iff_dbl_nonvacuous`).

- **Rule 218 reproduces exactly the one-parity patterns** (`Rule218Columns.lean`): a family of
  window cells obeying rule 218's recurrence below a width, purely periodic, its first cell set
  and a clear cell at step 0, has every odd cell clear at step 0
  (`PeriodicColumnsOddClear218`, proved as `periodicColumnsOddClear218`, the hypotheses met at
  once by `periodicColumnsOddClear218_nonvacuous` and the clear cell needed by
  `not_periodicColumnsOddClear218_without_clear`); with the periodicity of windows under
  reproduction, rule 218 reproduces a pattern exactly when it is nonzero and of one parity
  (`reproduces_iff_oneParity_f218`, from the column statement as hypothesis
  `reproduces_iff_oneParity_f218_of`). *Rule Space* Proposition 5.30.
- **Rule 94 reproduces exactly the doubled patterns** (`Rule94Columns.lean`): a family of window
  cells obeying rule 94's recurrence below a width, purely periodic, its first cell set and its
  last two cells clear at step 0, has the cells `2k` and `2k + 1` equal at step 0
  (`PeriodicColumnsPaired94`, proved as `periodicColumnsPaired94` by an induction over the pairs,
  the hypotheses met at once by `periodicColumnsPaired94_nonvacuous` and the second clear cell
  needed by `not_periodicColumnsPaired94_one_clear`); with the periodicity of windows under
  reproduction, rule 94 reproduces a pattern exactly when it is a nonzero translate of a doubled
  pattern (`reproduces_iff_dbl_f94`, from the column statement as hypothesis
  `reproduces_iff_dbl_f94_of`). *Rule Space* Proposition 5.31.
- **Rule 122 reproduces exactly the doubled patterns** (`Rule122Columns.lean`): a family of
  window cells obeying rule 122's recurrence below a width, purely periodic, its first cell set at
  step 0, is at step 0 a run of pairs `10`, a set even cell and then equal pairs
  (`PeriodicColumnsPaired122`, proved as `periodicColumnsPaired122` by an induction over the
  pairs, the hypotheses met at once by `periodicColumnsPaired122_nonvacuous` and pure periodicity
  needed by `not_periodicColumnsPaired122_without_period`); reading the windows at both ends
  through reflection, rule 122 reproduces a pattern exactly when it is a nonzero translate of a
  doubled pattern (`reproduces_iff_dbl_f122`, from the column statement as hypothesis
  `reproduces_iff_dbl_f122_of`). *Rule Space* Proposition 5.32.

- **The reproduction bracket** (`ReproductionBracket.lean`): a state is `k`
  copies of a pattern at gap `G` when it is the sum of `k` translates whose
  offsets step by at least the pattern's diameter plus `G` (`Copies`), and a
  map reproduces the pattern when every count and every gap are reached at
  some iterate (`Reproduces`; the exact-count form `ReproducesExactly` is
  refuted at rules 60 and 90, `not_reproduces_single_f90_f60`). The bracket
  (`reproduction_bracket`, its three hypotheses all proved,
  `reproduction_bracket_nonvacuous`): bounded diameter forbids reproduction
  (`copies_diam_le`, `not_reproduces_of_diamBounded`); every quiescent rule
  outside the 54 growing ones has bounded diameter from the
  per-rule bounds (`classify_outside_growing`,
  `diamBounded_of_not_growing`); and fifteen rules reproduce a pattern
  (`fifteen`, `reproduces_of_mem_fifteen`) — the linear rules a single
  cell by a squaring identity (`LinearTaps`, `LinearTaps.reproduces`), the
  seven agreeing with rule 90 off adjacent cells the two cells at distance
  two (`AgreesOffAdjacent.reproduces`), the three doubled-agreement
  rules the adjacent pair (`DoubledAgree.reproduces`), each with a fixed
  instance, and rule 22 a single cell (`reproduces_f22_single`): on a
  configuration supported in one coset of `4ℤ` its even iterates are rule
  90's (`finRule_f22_iterate_two_mul_eq_f90`, the instance of the classical
  package's `Rule22Sparse`, after Chan-López and Martín-Ruiz 2026), and a
  map reproduces a pattern when its second iterate does
  (`Reproduces.of_iterate_two`). The rules carrying that mechanism are
  exactly the eight agreeing with rule 90 off adjacent cells and rule 22
  (`iterate_two_eq_f90_on_coset_iff`, `card_iterate_two_eq_f90_on_coset`).
  *Rule Space* Proposition 5.9. Boundary:
  neither end of the bracket is shown exact; three patterns only.

### Sliding block codes a step conserves

A sliding block code of window `L` reads each cell of its image from the `L`
cells starting there through a local rule sending the zero window to zero; a
step conserves it when the code of a state and of its image agree at every
finite configuration. These modules settle, table by table, which quiescent
rules conserve a code that is not zero and at which no code is read with an
injective law.

- **Rule 222 conserves its hole pairs** (`HolePairs.lean`): the code of
  window five marking the pattern `10101` (`holePairs`, with
  `holePairs_apply`, `holePairs_zero` and `holePairs_translate`) is
  unchanged by every step of rule 222 (`holePairs_finRule_f222`). *Guests*
  Proposition 7.32.
- **A local criterion and six further tables** (`BlockCode.lean`): the code
  of a local rule (`blockCode`, `blockCode_apply`) is conserved by a step
  where the local rule agrees on the image of every window of `L + 2` cells
  and on its middle `L` cells (`blockCode_finRule`), and a step carries one
  code to another under the two-rule form of the same identity
  (`blockCode_finRule_carry`), the hypotheses of each met at once
  (`blockCode_finRule_nonvacuous`, `blockCode_finRule_carry_nonvacuous`);
  tables 206, 220, 202, 216, 50 and 178 conserve a code that is not zero
  (`blockCode_finRule_f206` to `blockCode_finRule_f178`). At tables 50 and
  178 a step swaps the codes of `100110` and `011001` (`slipPhases`,
  `slipPhases_finRule_f50`, `slipPhases_finRule_f178`), a nonzero pair is
  not its own swap (`swap_slipPhases_ne`), and the growing part is the
  nonzero states there and at tables 206 and 220
  (`growingPart_f50_eq_ne_zero` and its three twins), while at tables 202
  and 216 it is exactly the states holding two adjacent set cells
  (`growingPart_f202_eq`, `growingPart_f216_eq`, over
  `LocalRule.not_mem_growingPart_of_noPair`), so a single set cell does not
  grow (`single_not_mem_growingPart_f202`, `single_not_mem_growingPart_f216`).
  *Guests* Propositions 7.33, 7.34 and 7.37.
- **A table forcing a one from one end conserves no code but zero**
  (`ForcingTables.lean`): at a quiescent table where every neighbourhood with
  a set left cell gives `1`, or every one with a set right cell, a run of set
  cells overwrites any window at speed one, so a conserved code of any
  window is zero (`blockCode_eq_zero_of_leftForcing`,
  `blockCode_eq_zero_of_rightForcing`, the hypotheses met at once by
  `blockCode_eq_zero_of_leftForcing_nonvacuous`); table 50, forcing on
  neither side, conserves a nonzero code (`blockCode_forcing_load_bearing`),
  and the ten forcing tables 242, 246, 248, 250, 252, 254, 186, 190, 234 and
  238 conserve none (`blockCode_eq_zero_f242` to
  `blockCode_eq_zero_f238`). *Guests* Proposition 7.35.
- **A checkerboard that invades any window** (`CheckerboardFront.lean`):
  where six checkerboard cells followed by any four give, after three steps,
  four checkerboard cells of the same phase (`CheckerboardFrontLeft`, a
  finite identity over `windowStep`, and its mirror
  `CheckerboardFrontRight`), a conserved code of any window is zero
  (`blockCode_eq_zero_of_checkerboardFrontLeft`,
  `blockCode_eq_zero_of_checkerboardFrontRight`, the hypotheses met at once
  by `blockCode_eq_zero_of_checkerboardFrontLeft_nonvacuous`, table 50 the
  load-bearing case by `blockCode_checkerboard_load_bearing`); tables 114
  and 58 conserve none (`blockCode_eq_zero_f114`, `blockCode_eq_zero_f58`).
  *Guests* Proposition 7.36.
- **Clearing windows excludes codes, from rule 18 to tables 146 and 126**
  (`ConservedCodeTransfer.lean`, `Rule18Clearing.lean`): a table clears
  windows when the cells of any finite configuration on an interval extend
  to one whose orbit reads zeros there at some time (`ClearsWindows`), and
  such a table conserves no code but zero
  (`ClearsWindows.conservesNoCode`, into `ConservesNoCode`); table 146 is
  rule 18 once no three adjacent set cells remain, and table 126 is carried
  onto rule 18 by differences of neighbouring cells, so both inherit rule
  18's verdict (`conservesNoCode_f146`, `conservesNoCode_f126`), the
  hypothesis neither empty nor universal (`clearsWindows_wolframRule_zero`,
  `not_clearsWindows_f206`). Jen's kink annihilation gives that rule 18
  clears windows (`clearsWindows_f18_of_jenAnnihilation`), and with its
  classical proof (the classical package's `Rule18Kinks.jenAnnihilation`)
  rules 18, 146 and 126 conserve no code but zero with no hypothesis
  (`clearsWindows_f18`, `conservesNoCode_f18_f146_f126'`). *Guests*
  Proposition 7.38.
- **Rules 26 and 82 clear windows** (`Rule26Clearing.lean`,
  `Rule26Fronts.lean`): at a rule agreeing with rule 90 off adjacent cells,
  a held suffix of one parity clears any window
  (`exists_iterate_zero_of_oneParitySuffix`, with
  `exists_iterate_zero_of_oneParitySuffix_nonvacuous`), and clearing passes
  to the mirror rule (`ClearsWindows.mirror`, `f82_eq_mirror_f26`). At rule
  26 a spaced state, holding no word `1 0^(2r) 1 1` (`Spaced`), keeps its
  suffix past the last kink (`spacedHeld_f26`), and every finite
  configuration reaches a spaced state (`reachesSpaced_f26`), the kink count
  never increasing; together they give the held suffix
  (`ReachesSpaced.eventuallyOneParitySuffix`), so rules 26 and 82 clear
  windows and conserve no code but zero with no hypothesis
  (`clearsWindows_f26`, `clearsWindows_f82`, `conservesNoCode_f26_f82`).
  *Guests* Proposition 7.39.
- **A block of two set cells is a wall** (`WalledTables.lean`): at a table
  where a set left cell gives `1` and `011` gives `1`, `L` steps take the
  state with walls `11` around any window and the state with the zero window
  there to one state (`iterate_walled_eq_of_leftForcing`, over `walled`, and
  its mirror `iterate_walled_eq_of_rightForcing`); a code read through a
  semiconjugacy with an injective law, on fibers holding every walled state,
  is then zero (`blockCode_eq_zero_of_walled_merges`, with
  `blockCode_eq_zero_of_walled_merges_nonvacuous`), so at tables 234, 238,
  248, 250, 252 and 254 no nonzero code is read with an injective law on the
  light cone restricted to the growing part
  (`blockCode_eq_zero_of_injective_law_f234` to
  `blockCode_eq_zero_of_injective_law_f254`); the injectivity is needed
  (`blockCode_walled_injective_load_bearing`). *Guests* Proposition 7.40.
- **An injective law fixes every reading at rules 206, 220 and 222** (`ConservedReadings.lean`, with
  `MergeQuotient.lean`): under a factor with an injective law, readings along an orbit that agree
  after `k + p` and after `k` steps agree after `p` steps and at the start
  (`Semiconj.eq_of_iterate_eq`, *Rule Space* Proposition 2.6(iv)); at table 206 every sliding
  block code fixing zero read with an injective law on the light cone restricted to the growing
  part is conserved by a step, at every window
  (`blockCode_finRule_eq_of_injective_law_f206`), so the law fixes the code's values at the stage states
  (`law_apply_blockCode_eq_of_injective_law_f206`), the hypotheses met by the code of the
  pattern `10` (`blockCode_finRule_eq_of_injective_law_f206_nonvacuous`). The same at its mirror,
  table 220 (`ConservedReadings220.lean`: `blockCode_finRule_eq_of_injective_law_f220`,
  `law_apply_blockCode_eq_of_injective_law_f220`, the witness at the pattern `01`), and at table
  222 (`ConservedReadings222.lean`: `blockCode_finRule_eq_of_injective_law_f222`,
  `law_apply_blockCode_eq_of_injective_law_f222`, the witness at the pattern `10101`, whose
  conservation is `blockCode_finRule_f222`). *Guests* Propositions 7.42 and 7.43. Boundary: tables
  206, 220 and 222 alone, the four below being the next item's.
- **An injective law has order at most two at rules 50 and 178, and fixes every reading at 202 and
  216** (`ConservedReadings50.lean`, `ConservedReadings202.lean`): at tables 50 and 178 every
  sliding block code fixing zero read with an injective law on the light cone restricted to the
  growing part is conserved by two steps, at every window
  (`blockCode_finRule_two_eq_of_injective_law_f50`,
  `blockCode_finRule_two_eq_of_injective_law_f178`), so the law applied twice fixes the code's
  values at the stage states (`law_apply_law_apply_blockCode_eq_of_injective_law_f50` and its
  sibling at 178); at tables 202 and 216 the same holds with one step
  (`blockCode_finRule_eq_of_injective_law_f202`, `blockCode_finRule_eq_of_injective_law_f216`,
  with `law_apply_blockCode_eq_of_injective_law_f202` and its sibling at 216); each with its
  `_nonvacuous` witness at the table's conserved code. *Guests* Proposition 7.44. Boundary: one
  code with values in `{0, 1}`.
- **The same for a tuple of codes** (`ConservedReadingTuples.lean`): a tuple of sliding block
  codes read together (`FiniteConfiguration.blockCodes`) with an injective law is conserved by a
  step at tables 206, 220, 222, 202 and 216 (`blockCodes_finRule_eq_of_injective_law_f206` and its
  four siblings) and by two at tables 50 and 178
  (`blockCodes_finRule_two_eq_of_injective_law_f50`, `blockCodes_finRule_two_eq_of_injective_law_f178`);
  the slip pair (`FiniteConfiguration.slipCodes`, `FiniteConfiguration.blockCodes_slipCodes`) with
  the exchange law is the witness at tables 50 and 178, one step changing its reading
  (`blockCodes_finRule_two_eq_of_injective_law_f50_nonvacuous`). *Guests* Proposition 7.45.
  Boundary: codes of one window length.
- **A state of rule 188 is decided by its ends** (`EndsDetermine.lean`): two
  finite configurations with the same ends and the same cell before the
  right end merge at rule 188 (`EndsDetermine`, proved as
  `endsDetermine_f188`), every nonzero state is in its growing part
  (`mem_growingPart_f188`), and a code read with an injective law on fibers
  holding a family of states that read every window and merge with the
  state of the zero window is zero (`blockCode_eq_zero_of_window_merges`,
  over `markedWindow` and `markedWindowLeft`, with
  `blockCode_eq_zero_of_window_merges_nonvacuous`); so at tables 188 and 230
  no nonzero code is read with an injective law on the light cone restricted
  to the growing part (`blockCode_eq_zero_of_injective_law_f188'`,
  `blockCode_eq_zero_of_injective_law_f230'`, the conditional forms'
  hypotheses met at once by `blockCode_eq_zero_of_injective_law_f188_nonvacuous`
  and `blockCode_eq_zero_of_injective_law_f230_nonvacuous`). *Guests*
  Proposition 7.41.
- **Merge paths: 29 tables with no code read with an injective law, to
  window seven** (`MergePaths.lean`, `MergePathsTables.lean`,
  `MergePathsData.lean`): a list of pairs of states that merge, each read at
  a place, is accepted when the window of each pair's second state is the
  zero window or the window of an earlier pair's first state and the first
  states' windows are all the windows (`MergeStepsAccepted`, over
  `FiniteConfiguration.windowAt`); a code read with an injective law on
  positively invariant fibers one of which holds the list's states is then
  zero (`blockCode_eq_zero_of_mergeSteps`, with
  `blockCode_eq_zero_of_mergeSteps_nonvacuous`). The check on states held as
  numbers (`natMergeStepsCheck`, over `FiniteConfiguration.ofBits` and
  `natWindow`) decides it
  (`blockCode_eq_zero_of_natMergeStepsCheck`, with
  `blockCode_eq_zero_of_natMergeStepsCheck_nonvacuous`), and at a table
  where an end taps and the other taps or holds every nonzero state is in
  the growing part (`mem_growingPart_of_ne_zero_of_endTaps`, in
  `EndpointClasses.lean`). So at each of the 29 tables of
  `openMergingTables` no nonzero code of a window of at most seven cells is
  read with an injective law on the light cone restricted to the growing
  part (`blockCode_eq_zero_of_injective_law_of_mem_openMergingTables`, with
  its `_nonvacuous` witness), one kernel decision a table and a window over
  the generated lists of `mergeCertificates`. *Guests* Proposition 7.47.
  Boundary: windows of at most seven cells; a wider window is not excluded.

- **The supercell rule and its congruences** (`CoarseGraining.lean`): Israeli
  and Goldenfeld's coarse-graining groups the cells in supercells of `N` cells
  and reads `N` steps as one step of a rule on three supercells
  (`LocalRule.superRule`, over `superConfiguration`, independent of what lies
  outside the three rows by `LocalRule.superRule_eq_iterate`); a projection
  that a coarse rule commutes with has a congruence of that rule as its kernel
  (`LocalRule.IsSuperCongruence`, `LocalRule.isSuperCongruence_of_projection`),
  the equality and the total relation being congruences at every rule
  (`LocalRule.isSuperCongruence_eq`, `LocalRule.isSuperCongruence_top`). One
  conditional theorem: if every relation the first-slot maps respect is an
  agreement of the last cells (`LocalRule.LeftSlotRelationsAreLevel`) and the
  last cell of the image can change with the first cell of the second row
  (`LocalRule.SecondSlotSeesFirstCell`), every congruence is the equality or
  total, and every such projection is injective or constant
  (`LocalRule.isSuperCongruence_trivial_of`,
  `LocalRule.projection_injective_or_const_of`). The second hypothesis holds
  at every rule permutive at its left end whose dependence on the right cell
  varies with the middle cell
  (`LocalRule.secondSlotSeesFirstCell_of_leftPermutive`, in
  `CoarseGrainingPermutive.lean`, with rule `30` meeting its hypotheses,
  `LocalRule.secondSlotSeesFirstCell_of_leftPermutive_nonvacuous`) and fails
  at the affine rule `90` (`LocalRule.not_secondSlotSeesFirstCell_rule90`);
  the proof runs on finite rows (`LocalRule.rowStep`, `LocalRule.rowTop`,
  tied to the supercell rule by `LocalRule.superRule_eq_rowTop`), where a
  left-permutive rule has a row with a given image and given last two cells
  (`LocalRule.LeftPermutive.exists_preimage`) and a row that keeps the right
  edge of a cone alive (`LocalRule.LeftPermutive.exists_edge`). The first
  hypothesis holds at the same rules
  (`LocalRule.leftSlotRelationsAreLevel_of_leftPermutive`, in
  `CoarseGrainingLevel.lean`, over the first-slot maps `LocalRule.slotMap`,
  which split along a row, `LocalRule.slotMap_append`, and are one-to-one,
  `LocalRule.slotMap_injective`). So at every rule permutive at its left end
  whose dependence on the right cell varies with the middle cell, every
  congruence of the supercell rule is the equality or total, at every
  supercell size, and every projection a coarse rule commutes with is
  injective or constant
  (`LocalRule.isSuperCongruence_trivial_of_leftPermutive`,
  `LocalRule.projection_injective_or_const_of_leftPermutive`, rule `30`
  meeting the hypotheses,
  `LocalRule.isSuperCongruence_trivial_of_leftPermutive_nonvacuous`); the
  affine rule `90` has a congruence at two cells that is neither, the parity
  of a row (`LocalRule.exists_nontrivial_superCongruence_rule90`). Prior
  art: Israeli and Goldenfeld (2006) found no coarse-graining at sixteen
  elementary rules, Song and Grochow (2020) list as open whether those rules
  can be coarse-grained at all, and Wolfram Institute's Rule30PrizeKit proves
  the statement at rule `30`; the statement over the class is proved here.
  The same holds at a rule permutive at its right end, by the reflection of
  the supercell rule (`LocalRule.superRule_mirrorRule`,
  `LocalRule.isSuperCongruence_mirrorRule`,
  `LocalRule.isSuperCongruence_trivial_of_rightPermutive`,
  `LocalRule.projection_injective_or_const_of_rightPermutive`, in
  `CoarseGrainingRight.lean`, rule `86` meeting the hypotheses,
  `LocalRule.isSuperCongruence_trivial_of_rightPermutive_nonvacuous`), and
  the rules meeting either pair of hypotheses are exactly the sixteen by
  number, `30`, `45`, `106`, `154` with their mirrors and complements
  (`permutive_quadratic_wolframRule_iff`), each with only trivial congruences
  and coarse-grainings (`isSuperCongruence_trivial_wolframRule`,
  `projection_injective_or_const_wolframRule`). *Rule Space* Proposition
  5.48. Boundary: the definitions are Israeli and Goldenfeld's, with `N`
  steps to a coarse step and a nearest-neighbour coarse rule.
- **A coarse-graining at every other elementary rule**
  (`CoarseGrainingWitnesses.lean`): at each of the 240 rules outside the
  sixteen, some supercell size has a congruence of the supercell rule that is
  neither the equality nor total
  (`exists_nontrivial_superCongruence_wolframRule`, its hypotheses met at
  `110` by `exists_nontrivial_superCongruence_wolframRule_nonvacuous`), so
  among the 256 rules such a congruence exists exactly outside the sixteen
  (`exists_nontrivial_superCongruence_wolframRule_iff`), and so does a
  projection onto finitely many coarse states that a coarse rule commutes
  with, neither injective nor constant
  (`exists_coarseGraining_wolframRule_iff`). Each rule's table of classes was
  found by a search and is checked in the kernel by a bitwise run of the
  supercell rule over all triples of rows at once. Israeli and Goldenfeld
  computed a coarse-graining at each of these rules; with the sixteen this
  makes their division of the rules a theorem. *Rule Space* Proposition
  5.49. Boundary: no supercell size is bounded in the statement, and the
  projection need not be onto.

## Scope, and related formalizations

The carrier is the one most libraries of cellular automata on the line start
from, a function from the integers to a finite alphabet, and the statements
here are about what the orbits of the radius-one rules do — growth, eventual
periodicity along columns, windows and rays, reproduction, erasure. Read at the
sources on 2026-10-09:
[hediet/lean-cellular-automata](https://github.com/hediet/lean-cellular-automata)
defines a radius-one automaton over an alphabet with an input embedding and an
output projection, its step the same neighbourhood update as here, and studies
cellular automata as language recognizers and real-time transducers; no
statement there is about an orbit's growth or a column.
[jkingsbery/ca-surjectivity](https://github.com/jkingsbery/ca-surjectivity)
defines a local rule of any width and its global map on the line and proves
that the map commutes with the shift, towards the Garden-of-Eden theorem.
Mathlib's symbolic-dynamics file (`Mathlib.Dynamics.SymbolicDynamics.Basic`) defines shifts, cylinders,
patterns and subshifts, and no cellular-automaton map.

A second read on 2026-10-11 found three neighbours in the literature and one in
another prover. Wolfram's 1986 tables of cellular automaton properties list, as
computed rows without proof, the three block mechanisms proved here: rules 18,
26, 146 and 154 simulating rule 90 on the blocks `00` and `10`, rules 94, 122
and 126 simulating it on the blocks `00` and `11`, and rule 90 simulating
itself, each in two steps (`ParityEmulation.lean`, `Doubling.lean`,
`Decimation.lean`). Brummitt and Rowland (2012) observed, from one seed and by
experiment, the unbounded growth of rules 106 and 120 that `Growth.lean`
proves, and the Markov error count is, before normalization, the Markov
predictability of Feder, Merhav and Gutman (1992). In cubical Agda, the
repository `avikj/math`, public at that read and not reachable on 2026-11-29,
proved at rule 30 from a single seed that no two adjacent columns are both
eventually periodic and that every right diagonal is periodic; no statement of
this library was found in any prover.

A third read on 2026-11-17 found Lean repositories, each begun after this
library, that work at rule `30` and its neighbours. Wolfram Institute's
[Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit) and
`DigitalEuan/GLM` number the rules as here, prove that reflection and
complementation conjugate the dynamics, and count the 88 classes, without their
sizes; `DigitalEuan/GLM` and `afflom/rule30` count the left-permutive rules; the
kit proves that rule `30` is surjective.
[lhallee/rule30-open](https://github.com/lhallee/rule30-open) proves, nine days
before `MirrorColumns.lean` here did, that under rules `90` and `150` a column of
a finitely supported row is eventually periodic exactly when the row is
mirror-symmetric about it, and that from the single cell the center is the only
such column; this package requires it and proves its own two equivalences from those
statements. `wjsuijlenh/cellauto` and Wolfram Institute's CellularAutomaton repository
take finite rows with a boundary rather than the line. No statement of growth,
rays, windows, reproduction, erasure or the Markov error count was found in any
of them.

A preprint read on 2026-10-13, Chan-López and Martín-Ruiz (2026), gives rule
22's rows from a single cell in closed form; the classical package carries
that form on every configuration supported in one coset of `4ℤ`, and the
reproduction bracket's fifteen include rule 22 by it. Two works read on
2027-01-01 hold the classes behind three of its mechanisms: Ohi (2003,
Proposition 1.1) the eight rules agreeing with rule 90 off adjacent cells, acting
as rule 90 on one parity, and Rupe and Crutchfield (2018) those eight again, the
four rules agreeing with it on doubled configurations, and rule 22's even steps
on one coset of `4ℤ`. Corrections are welcome as issues.

What is not here: Wolfram's four classes, which are not a formal notion; rules
of wider radius or more states; and the surjectivity of the permutive rules, a
theorem of the literature the library does not state.

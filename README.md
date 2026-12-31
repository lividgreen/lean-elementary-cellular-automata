# lean-elementary-cellular-automata

[![CI](https://github.com/lividgreen/lean-elementary-cellular-automata/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/lividgreen/lean-elementary-cellular-automata/actions/workflows/lean_action_ci.yml)
[![API docs](https://img.shields.io/badge/docs-API%20reference-4c1)](https://lividgreen.github.io/lean-elementary-cellular-automata/)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.23275249-blue)](https://doi.org/10.5281/zenodo.23275249)
[![Lean](https://img.shields.io/badge/Lean%204-Mathlib-black)](https://leanprover-community.github.io/)
[![License](https://img.shields.io/badge/license-Apache--2.0-lightgrey)](LICENSE)

The elementary cellular automata in Lean 4: the 256 rules on a line of binary
cells in which a cell's next value depends on itself and its two neighbours.
The library proves what the orbits of these rules do, over the whole rule space
where it can and in more detail at rule `90`.

Developed by Mykola Palamarchuk (independent researcher), with substantial AI
assistance (Claude Code, Anthropic) under the author's direction and review.

[API reference](https://lividgreen.github.io/lean-elementary-cellular-automata/) ·
[All results](RESULTS.md) ·
[Related work](RESULTS.md#scope-and-related-formalizations)

## Main results

A rule is quiescent when it keeps a blank line blank.

- **Growth.** The growing width of a quiescent rule is either zero at every
  time or unbounded, and it is unbounded at exactly 54 of the 128 quiescent
  rules (`growth_census`).
- **Reproduction.** A rule reproduces a pattern `p` when some iterate of `p`
  consists of arbitrarily many copies of `p`, arbitrarily far apart, and
  nothing else. Exactly seventeen quiescent rules reproduce some pattern
  ([`ReproductionClassification.lean`](https://lividgreen.github.io/lean-elementary-cellular-automata/docs/ECA/ReproductionClassification.html)).
- **Rays of rule 90.** Start rule `90` from a single cell and read the cell
  `e + ⌊pt/q⌋` at time `t`. At every speed `p/q` strictly between 0 and 1 the
  sequence read is not eventually periodic
  ([`RationalRayPairs.lean`](https://lividgreen.github.io/lean-elementary-cellular-automata/docs/ECA/RationalRayPairs.html)).
- **Erasure of local perturbations.** At 164 of the 256 rules, two
  configurations that each erase every perturbation of two cells have the same
  successor.
- **Growth is undecidable from the table.** No algorithm decides, from the table
  of a quiescent rule of radius one over finitely many states, whether some
  finite configuration grows without bound
  ([`TableUndecidable.lean`](https://lividgreen.github.io/lean-elementary-cellular-automata/docs/ECA/TableUndecidable.html)).
- **Which rules coarse-grain.** Group the cells in blocks of `N` and read `N`
  steps as one step. Some block size has a projection, neither injective nor
  constant, that a rule on the coarse states follows, at exactly 240 of the 256
  rules
  ([`CoarseGrainingWitnesses.lean`](https://lividgreen.github.io/lean-elementary-cellular-automata/docs/ECA/CoarseGrainingWitnesses.html)).

The reproduction theorem as stated (namespace `ECA`):

```lean
-- ECA/ReproductionBracket.lean
def Reproduces (U : FiniteConfiguration → FiniteConfiguration) (p : FiniteConfiguration) : Prop :=
  p ≠ 0 ∧ ∀ N G : ℕ, ∃ t k, N ≤ k ∧ Copies p (U^[t] p) k G
```

```lean
-- ECA/ReproductionClassification.lean
def reproducingNumbers : List ℕ :=
  [18, 22, 26, 60, 82, 90, 94, 102, 106, 120, 122, 126, 146, 150, 154, 210, 218]

theorem reproduces_iff_mem (n : Fin 256) (hq : LocalRule.ofWolfram n 0 0 0 = 0) :
    (∃ p, Reproduces (finRule (LocalRule.ofWolfram n) hq) p) ↔ (n : ℕ) ∈ reproducingNumbers
```

A dated search of the literature and of the Lean libraries and other provers
found none of the first four statements;
[RESULTS.md](RESULTS.md#why-it-is-worth-having) describes the search, and
corrections are welcome as issues.

The library also holds the Wolfram numbering with its two symmetries and the
88 classes they generate, results on which columns and windows of an orbit are
eventually periodic, conserved sliding block codes, and a small general kernel
(`Nonautonomous`) of nonautonomous sets and semiconjugacies over any carrier.
[RESULTS.md](RESULTS.md) lists everything, module by module.

## Related packages

The classical results the proofs use are in
[lean-classical-upstream](https://github.com/lividgreen/lean-classical-upstream),
which this package requires. It also requires
[lhallee/rule30-open](https://github.com/lhallee/rule30-open), pinned at a
commit, for two mirror-column statements.
[lean-reflective-subsystems](https://github.com/lividgreen/lean-reflective-subsystems)
builds on this package.

## Verification standard

- No `sorry`, `admit`, or `native_decide`; standard axioms only
  (`propext`, `Classical.choice`, `Quot.sound`).
- 1656 `#guard_msgs in #print axioms` guards assert each capstone's exact axiom
  set, so `lake build` fails on any drift.
- CI checks every declaration under `Nonautonomous` and `ECA` against the
  checked-in `forgive.yml` with
  [`forgive`](https://github.com/FormalizedFormalLogic/forgive).
- Every file is a Lean `module` and imports exactly the Mathlib files it uses.

## Using it

The toolchain is pinned (`lean-toolchain`, `lake-manifest.json`):

```bash
lake exe cache get
lake build Nonautonomous ECA
```

As a dependency:

```toml
[[require]]
name = "elementary_cellular_automata"
git = "https://github.com/lividgreen/lean-elementary-cellular-automata"
rev = "<tag>"  # the Releases page lists the tags
```

## Paper

A paper on these results is in preparation; docstrings cite it by the key
`[RuleSpace]`.

## Citation and license

Issues and questions are welcome. Cite by `CITATION.cff` or the concept DOI
[10.5281/zenodo.23275249](https://doi.org/10.5281/zenodo.23275249), which
resolves to the latest archived version; each tagged version has its own on the
[Releases page](https://github.com/lividgreen/lean-elementary-cellular-automata/releases).
Code is Apache-2.0 (`LICENSE`). The research programme behind the three
packages is described at
[www.livid.work/projects/reflective-subsystems](https://www.livid.work/projects/reflective-subsystems/).

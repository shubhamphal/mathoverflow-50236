# mathoverflow-50236

Lean 4 formalization resolving MathOverflow question 50236, *For which dg-algebras is a dg-module
with bounded cohomology quasi-isomorphic to a bounded dg-module?*, posed by Hanno
(<https://mathoverflow.net/questions/50236>, with cohomological grading and commutativity
conventions clarified in comments by Tom Goodwillie and Hanno), on bounded and bounded degreewise
`S`-free derived models for left differential graded modules with bounded cohomology over a
commutative regular local Noetherian base ring `S`.

Authors: Shubham Milind Phal and Gemini (Google DeepMind).

## Main Results

Let `S` be a commutative ring and let `A : DGAlgebra S` be a cohomological differential graded
`S`-algebra (`d_A : A^n -> A^{n+1}`), with derived-category isomorphism `DerivedIso M N` defined as
the existence of a finite zigzag of quasi-isomorphisms between left differential graded `A`-modules
(`Mathoverflow50236.lean`):

- `DGHomotopic.cohomologyMap_eq`, `derivedIso_iff_verdierIso`, and
  `derivedIso_cohomology_linearEquiv`: homotopy invariance of cohomology, equivalence of
  `DerivedIso M N` with isomorphism in the right Verdier roof localization `K(A)[Qis^(-1)]`, and
  induced `S`-linear cohomology isomorphisms `H^n(M) ~= H^n(N)`.
- `biGenDGAlg_properties`, `masseyRel_unique`, `masseyRel_quasiIso_iff`,
  `masseyRel_eq_zero_of_isBoundedBelow`, `ladderDGMod_properties`,
  `no_boundedBelow_derivedModel_of_neg_and_ge_two`, `regularLocal_disproof_every_ring`,
  `not_bounded_derived_model`, and `not_bounded_free_derived_model`: for every nontrivial
  commutative ring `S` and all integers `p >= 1`, `q >= 2`, the total-rank-`3` connected strictly
  graded-commutative and strictly commutative zero-differential algebra `A_{p,q}` on `[-p, q]` and
  the bounded-above degreewise finite-free shared-ladder module `M_{p,q}` (rank at most `3` for
  `q = 2` and at most `2` for `q >= 3`, with `H^0 ~= H^(-1) ~= S` and `H^n = 0` otherwise) admit no
  bounded-below model in `D(A_{p,q})`, refuting both the bare bounded-model and the bounded
  degreewise `S`-free statements over every commutative regular local Noetherian ring `S`.
- `bounded_derivedModel_of_nonpos`, `bounded_derivedModel_of_le_one_boundedAbove`, and
  `bounded_derivedModel_of_le_one`: without commutativity, connectivity, or `d_A = 0`, sharp
  canonical truncation in `[a, b]` when `A^(>0) = 0`, one-step surjective quasi-isomorphism onto a
  model in `[a - 1, D]` for bounded-above modules when `A^(>=2) = 0`, and two-step truncation in
  `[a - 1, b + 2]` for arbitrary two-sided-unbounded modules with cohomology in `[a, b]` when
  `A^(>=2) = 0`.
- `kaplansky_free_of_projective_of_isLocalRing`, `auslander_buchsbaum_serre_globalDimLE`,
  `bounded_free_derivedModel_of_nonneg_connected`, `regularLocal_bounded_free_of_nonneg_connected`,
  `bounded_free_derivedModel_of_nonpos_globalDim`, and `regularLocal_bounded_free_of_nonpos`: full
  arbitrary-rank Kaplansky freeness theorem over local rings, full Auslander-Buchsbaum-Serre
  integrality and global dimension bound `gldim(S) <= spanFinrank(m)`, and bounded degreewise
  `S`-free derived models in `[a - g, D]` for connected nonnegatively graded and arbitrary
  nonpositively graded differential graded `S`-algebras.
- `nonconnected_nonneg_no_boundedBelow_derivedModel` and
  `nonregular_local_base_no_bounded_free_model`: sharpness of degree-zero connectivity on `[0, q]`
  for every `q >= 2` (rank-`<= 2` module `L_q` over total-rank-`3` `B_q`) and sharpness of
  base-ring regularity over the dual numbers `R = K[X]/(X^2)` for `A = R` in `[0, 0]`.
- `support_interval_bounded_derivedModel_iff`, `field_support_interval_bounded_derivedModel_iff`,
  `unconnected_support_interval_bounded_derivedModel_iff`, and `exists_regularLocalRing_of_krullDim`:
  exact support-interval threshold `p = 0 or q <= 1` for connected algebras on `[-p, q]` over every
  commutative regular local Noetherian ring (and for bounded `K`-free models over every field `K`),
  exact threshold `q <= 1` without connectivity over every nontrivial commutative ring, and
  construction of regular local rings of every finite Krull dimension `d >= 0`.

## Repository Layout

- `Mathoverflow50236.lean`: complete self-contained formalization and exported theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/mathoverflow_50236.tex` and `paper/mathoverflow_50236.pdf`: 29-page mathematical
  exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).

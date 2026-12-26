# The Costa surface with a free-boundary hole: Lean formalization

Lean 4 (v4.35.0) / Mathlib (v4.35.0) formalization of Theorem A of

> Igor Kozyrev, *The Costa surface with a free-boundary hole: an embedded
> exterior free-boundary minimal surface with three ends*, arXiv:2610.36741.

Author and maintainer: Igor Kozyrev (ORCID 0009-0001-9099-7320).
Licence: Apache-2.0 (see `LICENSE`).

## What is proved

The statement file is `SteklovLean/Palomar/Costa/Challenge.lean`; it imports
only Mathlib. The proof is in `SteklovLean/Palomar/Costa/Solution.lean` and the
library `SteklovLean`. `comparator.json` lists one theorem.

**`CostaChallenge.theorem_A`** (Theorem A of the paper). Let M be the Costa
surface, given by its Weierstrass data on the square torus and placed with its
saddle point at the origin and vertical normal there. There is ε₀ > 0 such that
for every 0 < ε < ε₀ there is a surface Σ_ε with the following properties.

* Σ_ε is a connected, orientable, properly embedded minimal surface in the
  closed exterior |x| ≥ 1 of the unit ball. It meets the unit sphere exactly
  along its boundary, orthogonally.
* It has genus one, one boundary circle and exactly three ends. Each end is a
  graph, covered once, over the exterior of a disk. Two ends are catenoidal,
  the third is planar, and their limiting tangent planes are parallel.
* It is invariant under the reflections σ₁, σ₂ and the rotation τ, which
  generate the symmetry group of order 8 of the Costa surface.
* εΣ_ε is the image of the part |x| ≥ ε of M under an explicit deformation:
  each point moves for the time u_ε/θ along the flow of a fixed vector field,
  and |u_ε| ≤ C ε min(|x|, 1) with C independent of ε.
* εΣ_ε converges to M smoothly on compact subsets of ℝ³ \ {0} as ε → 0.
* Σ_ε is unstable: the area has a negative second derivative along a
  compactly supported deformation which preserves the unit sphere.

There are no further hypotheses. In particular the embeddedness of the Costa
surface and the facts about its Jacobi operator that the proof needs are proved
in the library and are not assumed.

## How the definitions are written

* `CostaBackground` contains the Costa surface and the auxiliary data of
  Section 3 of the paper (two radii, two cut-off functions, an extension of the
  normal, the vector field and its flow). The parametrization is fixed by its
  derivative and its value at the saddle point, and the normal by an explicit
  formula. The radii, the cut-offs and the extension are choices, as in the
  paper, and the theorem asserts that suitable ones exist.
* The convergence is stated in two parts: all derivatives of the
  parametrizations converge on compact sets of parameters, and the points of
  M and of εΣ_ε in a compact subset of ℝ³ \ {0} have parameters in one such set.
* Embeddedness is injectivity together with properness.
* The genus is read on the closed surface obtained by adding the three
  punctures and gluing a disk to the boundary circle: its first rational
  homology has dimension 2. Orientability is a separate part of the statement.
* Derivatives at boundary points are one-sided, taken within the model
  half-plane.
* The isometry that brings an end to graph form may reverse orientation. This
  does not change the class of ends.
* The area is the two-dimensional Hausdorff measure with the Euclidean
  normalization.

## Limitations

* Only Theorem A is part of this entry. Theorem B, on the
  Costa-Hoffman-Meeks surfaces of every genus, and the lower bounds for the
  Morse index are not stated here.
* The value of ε₀ is not given.
* Nothing is claimed about uniqueness, the exact Morse index, the total
  curvature or the logarithmic growth of the ends of Σ_ε.
* The numerical experiments of the paper are not part of the formalization.
* Axioms: only `propext`, `Classical.choice`, `Quot.sound`.

## The proof

The formal proof follows the paper. The part of the Costa surface outside a
small ball is minimal and fails to be orthogonal to the sphere only by a small
angle. The error is corrected by a contraction argument on the compact torus
with a small hole, in the class of functions with the symmetries of the Costa
surface.

It differs from the text of the paper where the paper cites the literature.

* The embeddedness of the Costa surface (Hoffman and Meeks) is proved directly:
  on the level circles of the height in a fundamental triangle one coordinate
  is strictly monotone.
* The paper uses Nayatani's theorem that the space of bounded Jacobi fields has
  dimension four. Only the absence of nonzero bounded Jacobi fields with the
  symmetries is needed. It is proved directly, with the Gauss map on the
  fundamental triangle and one-dimensional inequalities.
* The instability is obtained from one explicit negative direction of the
  second variation. The paper uses a theorem of Mazet and Mendes.
* The Schauder estimate for the oblique boundary condition is proved in the
  library.

Many intermediate lemmas still take one of these facts as a hypothesis, with a
name such as `HoffmanMeeks1985CostaEmbeddedness` or
`GilbargTrudinger1983FlatObliqueSchauderHolder`. These are ordinary
propositions, and the final theorem supplies their proofs, which are in
`SteklovLean/Costa/InputFree` and `SteklovLean/Costa/InteriorSchauder.lean`.

## How it was produced

AI systems were used substantially in the preparation of the paper, including
the construction itself; the paper contains a detailed statement about this.
The Lean code was written by AI coding agents (OpenAI Codex and Anthropic
Claude Code) from goal documents. A separate Claude session coordinated the
work, compared the statement with the paper and repeated checks. The author
chose the scope and approved the statement. Details are in
`formalization.yaml`.

This repository is a self-contained slice of a larger private development. It
contains only the declarations that the theorem needs. `SLICE_PROVENANCE.json`
records the source commit and hashes.

## Checking

```
lake exe cache get
lake build
lake comparator
```

A clean build of the 1475 modules took about 1 h 5 min on a 12-core server, and
with the comparator and three further kernels about 1 h 40 min.

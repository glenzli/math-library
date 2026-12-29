# Lagrange interpolation stability: exact source map

Frozen revision: `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Source: `books/approximation-theory/09_lagrange_barycentric_interpolation_and_stability.md`.
All 5 exercises paired to the same revision's `SOLUTIONS.md`.
JSONL contains exact raw file and source-span SHA-256, strict declaration evidence, and allowed axioms.

- Definition 9.1: exact Mathlib reuse of actual Lagrange definitions, node property, degree, uniqueness, reproduction, partition of unity, and the singleton case, without duplicate implementation.
- Theorem 9.2: actual Lebesgue function and maximum; exact operator norms of the actual data-to-continuous-function CLM and sample-and-interpolate CLM. True unit sign data and a continuous unit-norm extension obtained by clipping the interpolant.
- Proposition 9.3: actual best polynomial error plus actual bounded sample perturbations, optimal separate noise coefficient.
- Proposition 9.4: reuse actual Mathlib barycentric formula and nodal polynomial/weight derivative identities; verify arbitrary common nonzero scale and denominator.
- Example 9.5: exact common symmetric weights and two actual data interpolants; no claim of floating-point stability.
- Exercises 9.1–9.3: exact three-node Lebesgue maximum and attaining data; exact non-equispaced three-node weights and polynomial; exact Euclidean gain with real normalized attaining data and node gain.
- Exercise 9.4: actual affine map of intervals, including reversed orientation, preserves the exact Lebesgue constant and best polynomial error by degree-preserving affine transport both ways.
- Exercise 9.5: actual general next-degree remainder, actual Chebyshev nodal polynomial and both exact cubic error norms, with strict comparison. The answer's additional reference to global monic optimality is already covered in the earlier Chapter 3 module.

This chapter concerns exact arithmetic, not floating point rounding or the forward stability of a numerical implementation.

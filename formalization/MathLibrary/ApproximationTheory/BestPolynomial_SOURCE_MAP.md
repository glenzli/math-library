# Best approximation by degree-constrained polynomial restrictions

The five objects of this batch are frozen to the second chapter of
`books/approximation-theory` at
`37c3c1b29ead8fc126872ee508b73188422f7a03`.
The exact chapter and answer source spans, file hashes, and span
hashes are in the local index.

- **2.2.** Prove actual global extreme points exist for every continuous
  function on a nondegenerate closed interval, the norm against a
  constant is the larger of the two endpoint-in-value differences,
  and the exact degree-zero infimum is the half-range, attained by
  precisely its midpoint. The degree-zero restriction really is
  constant (not a substituted abstract candidate).
- **2.3.** Verify the concrete quadratic on [0,3], its exact extremes
  attained at 1 and 3, unique optimum 1 and norm 2, the two signed
  extremal errors, and the 5/2 error of choosing the average 3/2 of the
  endpoint values instead.
- **2.4.** Use actual distinct nodes, the Mathlib Vandermonde
  determinant, and its genuine two-sided inverse. The exact product
  relating actual polynomial coefficients to actual evaluated values
  is verified. The constant is the finite maximum of actual absolute
  row sums of the inverse (including degree zero). Both stated maximum
  bounds hold without introducing a free estimate or inverse certificate.
- **2.5.** The candidate space is the image of the genuine
  degree-constrained polynomial submodule under the restriction map,
  and the optimal error is its metric infimum, with the exact IsGLB
  proved. Finite generation gives finite dimension. Minimize the
  continuous error on a compact closed ball of the actual subspace;
  candidates outside the ball cannot improve the zero candidate by
  the triangle inequality. This replaces the source's sequence-based
  proof by an equivalent compactness argument without reimplementing
  finite-dimensional normed-space compactness. Recover an actual real
  polynomial of degree at most n. Also prove the zero-competitor
  bound, closedness, the exact singleton case for *all* allowed
  polynomials, decreasing errors, and convergence to zero via the
  standard closed-interval Weierstrass theorem. The particular affine
  reparametrization of the first chapter is not claimed as a separate
  new proof.
- **Exercise 2.4.** The exact optimal-error Lipschitz inequality and
  invariance under all candidate-space translations, through both
  subspace addition and subtraction. The paired solution is reviewed;
  the general metric infimum-distance inequality avoids redoing the
  triangle-inequality minimizer argument.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Independent focused strict compile, isolated Lake build, local source
hash and axiom replay, full new-module kernel axioms, isolated Math
Workspace prepare/verify/capture/coverage/build/dependencies passed.
No source changes to the first Bernstein batch, no shared aggregate
entrypoint/index change, stage, commit or push. The closed-space
nonattainment/integral example and remaining exercises of the second
chapter are outside this batch.

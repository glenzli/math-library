# Uncorrected integer-zero product (Example 16.3)

Exact original source `books/complex-analysis/16_infinite_products_and_weierstrass_factorization.md`, lines 44–48, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current excerpt matches the pinned bytes. This is the example 16.3, not the separate exercise 16.3 about fixed elementary factors and square-root zeros.

- `uncorrectedIntegerPartial`: actual original finite products indexed from 0 with shifted positive denominator n+1.
- `uncorrectedInteger_real_log_sum_le`, `uncorrectedInteger_real_log_sum_tendsto`: on fixed real 0<x<1 every factor is positive. The exact sum of real logarithms satisfies the displayed inequality by Mathlib's standard log bound, and tends to −∞ using the actual harmonic partial sum divergence.
- `uncorrectedInteger_real_partial_formula`, `uncorrectedInteger_real_partial_tendsto_zero`: actual product norm equals the exponential of the log sum, since all terms positive. Exponential tending to zero at −∞ gives actual complex pointwise limit zero.
- `uncorrectedInteger_partial_origin`, `uncorrectedInteger_no_locally_uniform`: each actual partial product is exactly 1 at zero. A hypothetical locally uniform limit is holomorphic and therefore continuous, with value 1 at zero and 0 on (0,1). A real sequence 1/(n+2) tending to zero gives a direct contradiction, alternatively to the original identity-theorem conclusion. No convergence assumption about the uncorrected product is made.

Strict selected target 2667/2667 (3.6s), independent 12-declaration audit, standard three axioms. Pinned source replay.

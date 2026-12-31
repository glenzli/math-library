# Logarithmic derivative of a normal infinite product (Exercise 16.5)

Exact original `books/complex-analysis/16_infinite_products_and_weierstrass_factorization.md` 134–142; paired proof `books/complex-analysis/SOLUTIONS.md` 1235–1249; pinned revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, current excerpt bytes identical.

- `normalProductNonzeroDomain`, `normalProductLogTerm` are the actual open nonzero domain and actual logarithmic derivative ratios. The verified normal-product holomorphy shows the domain open; verified zero equivalence gives all factors nonzero there.
- `normalProductLogTerm_compact_summable`: for arbitrary nonempty compact K within V, choose a genuine positive closed metric thickening K' within V, compact by properness. The original summable deviation hypothesis on K' controls all derivative norms by the sphere Cauchy estimate; eventually on all of K each factor modulus is at least 1/2 by the original deviation on K tending to zero. Hence the sup on K of each derivative ratio norm is at most (2/δ) times the deviation sup on K'. Every finite exceptional term is continuous on K (on V the factor never vanishes), thus its norm image is bounded and the sup is finite. Real summable eventual domination yields the claimed sequence summable.
- `normalProductLogTerm_summable`: singleton compact specialization yields the actual pointwise complex series summable.
- `normalProductLogDerivative`: genuine finite product log derivative equals finite sum by `logDeriv_prod`; `Complex.logDeriv_tendsto` on U at z with P(z)≠0 is the standard local-uniform derivative and pointwise quotient limit. Uniqueness of the limit and the summability just proved give exactly P′/P=∑ f_n′/f_n. This uses verified 16.2 and standard Mathlib, not an assumed compact summability or terminal equality.

Strict selected target 2713/2713 (3.8s); independent 15-declaration audit, only the standard three axioms.

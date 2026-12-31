# Two logarithm germs and their single-valued difference (Exercise 14.5)

Original exercise 94–98 and paired solution 1118–1128 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, both exact current spans.

- `exteriorLogDomain`, `shiftedPrincipalLog`, `shifted_normalized_log_germ`: the genuine exterior |z|>2 and actual principal logarithm log(z−a) (real |a|≤1) at 3, with the actual real normalized value and neighborhood exponential relation.
- `shifted_log_no_global_extension`: in particular applies to a=1 and a=−1 separately. Actual equality of neighborhood germs gives equality of derivatives on a neighborhood of 3. The analytic identity principle on the connected circle |z|=3 gives the reciprocal derivative on that circle. The actual closed path integral must be zero for the proposed holomorphic primitive; the checked line-integral bridge and Mathlib circle integral for a pole inside the circle give the nonzero 2πi. This variant only needs identity propagation along the circle, rather than the entire exterior as in the solution.
- `exteriorLogFactor`, `exterior_log_factor_holomorphic`, `exteriorLogDifference`, `exterior_log_difference_extension`: actual log(1−a/z) is holomorphic throughout the exterior since 1−a/z has strictly positive real part there. Near 3, continuity places log z + log(1−a/z) in the fundamental imaginary strip; equality of the exponentials and standard injectivity on the strip give the genuine local equality to log(z−a). Subtract the a=±1 equalities to match the original difference germ. The global exponential equals (z−1)/(z+1) exactly.

Strict selected target 2741/2741; 18 independent standard-axiom declaration replays. Complete original and paired answer, no appeal to general Monodromy.

# Telescoping entire product (Exercise 16.1)

Source and paired solution: `books/complex-analysis/16_infinite_products_and_weierstrass_factorization.md` 106–114 and `books/complex-analysis/SOLUTIONS.md` 1194–1202 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current excerpts byte-identical.

- `telescopingProductDeviation`, `telescopingEntireProduct`: exact deviation and tprod, using index k=n+1 to match the printed positive-n formula.
- `telescopingEntireProduct_converges`: original true finite partial products converge locally uniformly on all of ℂ, and limit is entire. The bound on any compact uses the supremum radius and positive telescoping summable coefficient 1/((n+1)(n+2)), with exact finite sum 1−1/(N+1). The verified normal-product theorem supplies convergence.
- `telescopingEntireProduct_order`, `telescopingEntireProduct_zero_iff`: factor roots −(n+1)(n+2) are actual, mutually distinct and have nonzero derivative, hence exactly simple roots of P and no other roots. Zero order is precise even off the roots.
- `telescopingPartial_derivative`: actual finite product has value 1 at origin and derivative from product rule by induction equal to 1−1/(N+1), including N=0.
- `telescopingEntireProduct_origin`: actual tprod value 1 and derivative limit via locally-uniform holomorphic derivatives; both requested values and entire paired solution close.

Strict selected target 2714/2714 successfully built (4.1s), independent axioms and pinned source replay for 14 declarations.

# Real poles and the Gauss–Legendre rule

[Chapter 12](../../../../../../books/numerical-analysis/12_bernstein_ellipses_and_gaussian_quadrature.md), Exercises 12.4–12.5 and their paired solutions. The local source index pins these excerpts.

The first exercise uses the exact squared-nodal formula to establish strict decrease. Dividing each nodal factor by the pole parameter gives the coefficient at infinity. For the squared reciprocal, the explicit positive derivatives give a strictly positive signed error through the Gaussian remainder theorem.

The second exercise accounts for the Jacobian in both affine pullbacks, gives the exact admissible ellipse cutoffs, and bounds the actual split error by a sum with separate radius and distance factors. The exactness and ellipse bound for the equal-budget single rule use degree `4*n - 1` and exponent `4*n`.

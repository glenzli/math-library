# Infinite trapezoidal quadrature and exact truncation bound

[Chapter 14](../../../../../../books/numerical-analysis/14_tanh_sinh_and_infinite_trapezoidal_rule.md), Theorem 14.2 in (14.3).

**FourierBound.lean** integrates along finite rectangles, takes the limits of both horizontal integrals, and bounds the vanishing vertical sides. The angular Fourier transform has exponential decay with the exact maximum of the two boundary integrals.

**Truncation.lean** applies the one-sided change of variables u = B exp(s) and a monotone comparison of the grid sum to the tail integral. A bijection with two copies of the positive tail recovers exactly the integer samples omitted by symmetric truncation.

**Error.lean** uses Mathlib’s Poisson summation with a compact-set majorant, the scaled Fourier identity, and the two-sided geometric series of nonzero frequencies. It combines that bound and the truncation bound with the original change of variables, including the existence of common A, B for all grid sizes. The final inequality is valid also at N = 0.

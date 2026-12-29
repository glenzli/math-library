# Exact single-panel Filon weights

[Chapter 15](../../../../../../books/numerical-analysis/15_filon_quadrature_for_linear_oscillations.md), Proposition 15.1 and Exercise 15.1 with its paired answer.

The factor uses the verified chapter 14 Fourier phase with the sign reversed. The exact normalized zeroth moment uses Mathlib’s sinc integral, and the first moment follows by differentiating under the compact-interval integral. The affine secant and the midpoint substitution give (15.1) for every real frequency. The zero-frequency rule is the ordinary trapezoidal rule. The affine exercise is evaluated with the same panel formula and checked at π and zero.

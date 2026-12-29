# The actual Fresnel limit

[Chapter 16](../../../../../../books/numerical-analysis/16_stationary_phase_and_fresnel_fitted_quadrature.md), Proposition 16.1 and the paired answer to Exercise 16.1.

The finite integration by parts gives the decaying and undamped tail bound with the same coefficient. A limit of the endpoint term and an absolutely integrable correction establishes the ordinary improper tail. The proof uses Mathlib's complex Gaussian integral for positive damping, its principal complex power at the nonzero imaginary boundary, and convergence on each fixed finite interval. The uniform tails exchange the cutoff and damping limits. Both half-lines converge separately and the undamped kernel has constant norm one. The result gives the finite asymmetric truncation bound and the conjugated exercise value.

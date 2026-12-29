# The exact low- and high-frequency Filon bounds

[Chapter 15](../../../../../../books/numerical-analysis/15_filon_quadrature_for_linear_oscillations.md), Theorem 15.3 and the paired quadratic Exercises 15.3 and 15.4.

The panel interpolation error uses the existing two-point Lagrange remainder of Chapter 3. Its integral gives the factor 1/12. At nonzero frequency the two integrations by parts are done separately on each panel, and the two endpoint residual derivatives are bounded by half the panel width times the maximum of the second derivative. Summing gives the full high-frequency bound. The composite theorem takes the exact maximum width and curvature supremum.

For the uniform quadratic grid the first bound reaches 10⁻⁴ exactly from 41 panels onward. With absolute frequency at least 200, the high-frequency bound suffices even on a single panel. The separate one-panel example at frequency 2π has exactly half the general high-frequency bound, with the signed complex value proved explicitly.

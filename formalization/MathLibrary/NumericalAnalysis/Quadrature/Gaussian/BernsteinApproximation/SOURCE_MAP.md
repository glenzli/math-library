# Bernstein ellipse approximation

[Chapter 12](../../../../../../books/numerical-analysis/12_bernstein_ellipses_and_gaussian_quadrature.md), Proposition 12.1, lines 14–23. The local index pins the textbook revision and the exact excerpt.

The coefficient integral uses the unit-circle angular coordinates of the Joukowsky map. Reflection identifies the positive and negative coefficients. The accepted contour-shift estimate gives their decay at the boundary of the original ellipse. Mathlib supplies Fourier synthesis and the Chebyshev cosine identity. Summing the geometric tail gives the source constant with complex coefficients. Taking real parts coefficient by coefficient gives a real polynomial of the same degree bound.

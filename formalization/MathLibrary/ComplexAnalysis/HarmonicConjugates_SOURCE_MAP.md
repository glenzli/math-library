# Harmonic conjugates on disks (Proposition 11.2)

Exact source revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, `books/complex-analysis/11_harmonic_functions_and_poisson_integral.md`, lines 15–32.

- Direct Mathlib reuse: `DifferentiableOn.analyticOnNhd`, `AnalyticAt.harmonicAt_re`, `AnalyticAt.harmonicAt_im` prove the harmonicity of both components of any holomorphic function on an open set.
- Direct Mathlib reuse: `InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` gives an analytic function on the same open disk with the specified real part. Its imaginary part is the conjugate, via `Complex.re_add_im` and `AnalyticOnNhd.differentiableOn`.
- New proof `harmonicConjugate_unique_on_ball`: arbitrary two real conjugates with actual holomorphic u+i v functions differ by a real constant. The holomorphic difference has real part zero; the standard constant-real-part theorem implies it is a pure imaginary constant. Nonpositive radius yields the empty-domain case.

Validation: one source proposition, not three separate objects; pinned strict single module build and source/axiom replay of 9 declarations, all standard axioms.

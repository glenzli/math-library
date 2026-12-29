# Differential geometry — Hyperbolic Jacobi field

Exercise 11.5 and entire paired answer, fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`; exact original, answer and context hashes in JSONL.

- The actual full-plane warped metric is the already verified `hyperLogMetric`, dx²+e^{-2x}dy², with actual K=-1. Evaluate genuine Levi-Civita coefficients and genuine curvature on the actual geodesic γ(t)=(t,0); it has actual unit speed. N=e^t∂y is an actual parallel and orthogonal unit tangent vector field.
- `hyperMix_decomposition` and `hyperMix_cov` identify arbitrary genuine smooth along-sections with their coefficients in the actual parallel orthonormal frame, and true covariant differentiation with ordinary differentiation of the coefficients. `hyperMix_jacobi_iff` gives exactly a″=0 and b″=b.
- Actual hyperbolic sine gives the solution family αtT+βsinh(t)N. The genuine first-order Jacobi state local uniqueness, continued globally by connectedness, proves the complete zero-position initial family, not solely the explicit example.
- The actual requested initial data are attained by sinh(t)N. Both scalar factors are nonzero at each strictly positive time, so the existence of another zero at a positive time forces the field identically zero. No positive conjugate time.
- No reliance on the unresolved general initial-data smooth flow from theorem 11.3.

Pinned Lean 4.29.1 / Mathlib 5e932f97; strict independent build, exact source/answer check, local anchor and standard axiom replay.

# Differential geometry — Jacobi fields

Original: fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`, `books/differential-geometry/11_geodesic_variations_and_jacobi_fields.md`, definition 11.2; the exact source/semantic context fingerprints and declaration axioms are in the adjacent JSONL. 

- Actual `C2Curve` geodesic smoothness follows from the previously verified smooth state ODE and ordinary differentiability induction.
- Smooth sections take values in the already verified actual curve-quotient tangent spaces; `covSmooth_actual` identifies the iterated derivative with the genuine chapter-9 along-curve covariant derivative.
- `IsJacobi` is precisely the original equation with the same connection and curvature signs. `jacobi_coordinate_iff` establishes equivalence with actual chart components.
- Scope is the complete equation on any real local coordinate domain, not a new global manifold-connection gluing theorem or the still-unverified smooth initial-value flow assertion from 11.3.

Verification: pinned Lean v4.29.1 / Mathlib 5e932f97, strict isolated build and local anchor match, exact original span verification, per-public-declaration kernel axiom replay. No new axioms.

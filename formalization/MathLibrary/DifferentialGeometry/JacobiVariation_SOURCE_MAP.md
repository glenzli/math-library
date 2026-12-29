# Differential geometry — Jacobi variation and local initial values (partial)

Original: fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`, theorem 11.3; original exact span, context and declaration fingerprints in JSONL.

Verified:
- The true smooth two-parameter map on the product domain has actual C² time-slices on the whole original time interval. The along-variation covariance is precisely along-curve covariance, and all slices are geodesics iff actual acceleration vanishes everywhere. The genuine variation field is the actual map differential in the s direction; it satisfies the original Jacobi equation from the true exchange identities.
- On any actual geodesic the true field equation is equivalent to the true (time, Y, Z=DY/dt) first-order autonomous system, smooth coefficients. Picard–Lindelöf local existence, ODE smoothness, true time-component identity, and local uniqueness are proved with Mathlib.
- Reconstruct the true tangent sections from those solutions, with genuine first covariant derivative Z and the actual Jacobi equation, over an actual open restriction of the original geodesic. Arbitrary A and B in the actual tangent space are attained, and initial values determine the genuine field locally even across distinct restrictions.
- **Partial, not counted complete:** The source explicitly uses the externally supplied smooth dependence on initial values for a common-domain smooth flow. `SmoothInitialFlowInput` states it precisely as a proposition only, without asserting it or adding any axiom. Joint C∞ initial-data dependence and the resulting realization of every Jacobi field by a genuine geodesic variation remain unverified.

Pinned Lean v4.29.1 / Mathlib 5e932f97. Strict independent build, actual source hashes, anchor and public declaration axiom replay.

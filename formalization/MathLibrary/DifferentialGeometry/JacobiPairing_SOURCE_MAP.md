# Differential geometry — Jacobi field tangent metric projection

Exercise 11.3 and complete answer, fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`; exact source and answer hashes plus contexts in the adjacent JSONL.

- The true scalar pairing uses actual along-curve smooth sections in the genuine curve-quotient tangent spaces. The frozen representatives are used only for spatial connection terms, with genuine time derivatives retained separately.
- `alongPairing_derivative` is the actual covariant product law for all smooth sections, derived from the genuine Levi-Civita compatibility. No extension of the along-section to the surrounding manifold is assumed.
- The actual velocity is parallel, so the tangent metric projection derivative is g(DY/dt,γ̇). True Jacobi equation and curvature last-slot skewness imply the actual second derivative is zero.
- On any connected open time interval, the metric projection is precisely the affine function specified by its two actual initial metric pairings, and vanishes identically iff both are zero. This covers the required unit-speed case and more generally any affine geodesic.
- No general smooth initial-value flow from theorem 11.3 is assumed.

Pinned Lean 4.29.1 / Mathlib 5e932f97; exact original/answer check, independent build, local anchor, standard axiom replay.

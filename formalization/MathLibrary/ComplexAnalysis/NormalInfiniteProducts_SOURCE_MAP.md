# Normally summable deviations and infinite products (Theorem 16.2)

Exact original lines 23–40 at fixed revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current source bytes identical.

- `compactDeviationSup`, `NormallySummableDeviation`, `normalProductPartial`, `normalProductLimit`: actual supremum of ‖u_n(z)‖ on each nonempty compact K in U and its summability; actual partial finite products and infinite product, indexed from zero instead of one.
- `normalProduct_locally_uniform`, `normalProduct_holomorphic`: compact norm bounds from continuity and Mathlib's exact uniform product convergence, then the already standard locally uniform holomorphic limit.
- `normalProduct_zero_orders`: chooses an actual compact closed-disk neighborhood of a. Uniform smallness of u_n for n≥N makes each tail factor nonzero; actual tail product is holomorphic by the same theorem and nonzero at a via standard summable nonzero products. Actual multiplicative splitting is equality of germs; analytic order adds. The sum over range N contains all zeros, with nonzero factors contributing 0 by the referenced exact standard theorem. Identity theorem plus non-identically-zero assumptions yields finite order for every factor, hence for the actual product at a. If all factors are nonzero, actual finite product and tail product are nonzero.
- `normalProduct_zero_iff`, `normalProduct_not_identically_zero`: exact vanishing iff any factor vanishes, and global non-triviality on the connected nonempty open set.

All original conclusions, with Mathlib's existing uniform product theorem instead of duplicating the log-tail convergence proof. No subsequent Weierstrass zero construction/factorization claimed. Strict selected target 2711/2711; independent 16 standard-axiom declaration replays (nine local, seven precise standard references).

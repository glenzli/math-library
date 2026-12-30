# Conformal radius monotonicity and concentric disk bounds (Exercise 13.2)

Exact source lines 112–116 and paired solution 1021–1027 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current spans match.

- `conformal_radius_monotone_strict`: for actual normalized biholomorphic maps of nested open domains, the existing extremal derivative bound gives the radius inequality. Equality forces a unit rotation on the smaller domain, surjectivity of its map and injectivity of the larger map then imply equality of domains. Converse uses already verified radius independence.
- `centeredDiskNormMap`, `centeredDiskNormInverse`, `centered_disk_normalization`: genuine affine biholomorphism of the disk, inverse and exact positive derivative, radius d.
- `conformal_radius_inner_ball`: actual metric infimum distance to the nonempty closed complement is positive and its open ball lies in the domain; the radius is at least that distance, with equality precisely for the actual corresponding disk.
- `conformal_radius_outer_ball`: if the domain is contained in a concentric disk, its complex conformal radius is at most the disk radius, with equality precisely for equality of the domains.

The source's normalized maps are supplied explicitly as in its paired answer; no reliance on not-yet-verified Riemann mapping existence. Strict pinned single-target build, 14 standard-axiom declarations and exact paired solution.

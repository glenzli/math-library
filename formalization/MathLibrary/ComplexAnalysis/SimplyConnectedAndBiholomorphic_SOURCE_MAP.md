# Simply connected domains and biholomorphic maps (Definitions 13.1, 13.4)

Exact source lines 9–13 and 39, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current source spans exactly match.

- Definition 13.1 (`mathlib`): `IsSimplyConnected`, `simply_connected_iff_loops_nullhomotopic` are exact standard reuse. `simply_connected_complex_domain_iff_loops` and `convex_complex_domain_simply_connected` are direct standard-library adaptations to open connected domains and convex domains.
- Definition 13.4 (`proved`): `BiholomorphicBetween` is genuine bijectivity, inverse identities and complex differentiability of both maps. `ConformallyEquivalentDomains` is existence of such maps. `injective_holomorphic_biholomorphic_image` gives genuine open image and analytic inverse at every image point by prior open mapping and local inverse. No assumption of the Riemann mapping theorem.

Strict pinned single-target build and 15 independent standard-axiom declaration replays.

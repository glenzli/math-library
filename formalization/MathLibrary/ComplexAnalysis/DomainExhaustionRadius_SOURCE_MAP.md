# Increasing domains and conformal radius (Exercise 13.5)

Exact original source 134–138 and paired solution 1056–1074 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current spans exactly match.

- `increasing_domains_capture_compact`: each compact subset of an increasing open union is eventually included in every member.
- `increasing_simply_connected_domains_union`: actual loop image is compact, so its loop is lifted into a member, contracted there, and mapped back to the union.
- `increasing_domain_radius_tendsto`: given genuine normalized biholomorphisms, radius monotonicity and compact inverse images of closed subdisks combine with the Schwarz derivative bound to give monotone convergence to the union radius.

- `disk_selfmaps_normalized_deriv_tendsto_id`: fixed disk selfmaps fixing zero with derivatives tending to one converge locally uniformly to the identity. Each subsequence has a Montel subsequence; Schwarz estimates put its limit strictly in the disk, its derivative is one by local holomorphic derivative convergence, and Schwarz rigidity forces identity.
- `increasing_domain_normalizations_locally_uniform`: actual Hₙ=P∘Gₙ, Hₙ′(0)=tρₙ→1. The actual maximum of ‖P(z)‖ on nonempty compact K is r₀<1. Choosing r₀<R<1 and capturing Q(closedBall 0 R) in the increasing domains yields |Fₙ(z)|≤r₀/R via Schwarz on w↦Fₙ(Q(Rw)). On this fixed smaller compact subdisk Hₙ tends uniformly to identity, and actual Hₙ(Fₙ(z))=P(z) gives uniform convergence on K.

All three source conclusions fully proven, also matching the paired solution (an alternative fixed-disc Montel argument avoids a variable-domain diagonal extraction). Supplied genuine normalized maps are explicit hypotheses; no unproven general Riemann mapping existence is asserted. Strict pinned target and 18 standard-axiom replays. Supersedes the earlier partial registration without introducing a duplicate source record.

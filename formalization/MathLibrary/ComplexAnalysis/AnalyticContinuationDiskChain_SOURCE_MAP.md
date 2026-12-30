# Finite disk chain (Lemma 14.4)

Exact original source lines 19–25, fixed revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current span byte-identical.

- `IsAnalyticDiskChain`: actual positive finite strict interval partition from 0 to 1, one genuine holomorphic representative on a specified disk contained in U for every closed segment of the path, with actual germ matching at the initial and adjacent junction points.
- `disk_chain_partition_covers`: explicit covering proof via the least index with upper endpoint at least the parameter.
- `analytic_continuation_to_disk_chain`: actual continuation's parameter-open local representatives cover the compact unit interval; the metric Lebesgue number gives a positive number and a true uniform partition with mesh smaller than it. Every closed segment lies in one representative neighborhood, so actual images, local holomorphicity, and matching germs are established.
- `disk_chain_to_analytic_continuation`: the finite partition covers, only the same or adjacent segments can overlap by strict monotonicity, and their germs agree at the overlap. Select a genuine dependent germ family using a containing segment. Finite closed segment exclusion gives a parameter neighborhood where every appearing segment contains the original parameter. Continuity puts its image inside the selected disk. Identity propagation on genuine intersecting disks proves the chosen single representative works on the neighborhood. This proves the actual continuation condition and the initial germ.
- `analytic_continuation_iff_finite_disk_chain`: both source directions for actual continuous paths into U.

Strict pinned target 2671/2671, 11 standard-axiom declaration replays. No assumed Monodromy or abstract missing link.

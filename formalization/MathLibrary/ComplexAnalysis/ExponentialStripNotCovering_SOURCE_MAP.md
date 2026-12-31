# Exponential strip with local inverses but not a covering (Example 15.3)

Original example line 27 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes; no separate exercise answer applies.

- `expCounterexampleStrip`, `expCounterexampleMap`, `exp_strip_surjective`: the actual open strip −π/2<Im w<5π/2 as source subtype, with actual nonzero complex target; the standard principal logarithm, shifted by 2πi if needed, gives an actual preimage in the strip for every nonzero target.
- `exp_strip_holomorphic_local_inverse`: actual derivative of exponential is nonzero; the verified holomorphic local inverse theorem gives actual open neighborhoods, bijective restriction and holomorphic inverse, with target contained in the punctured plane.
- `exp_strip_fiber_one`, `exp_strip_fiber_I`: exact descriptions of the two actual fibers, using the integer parameter in the standard exponential fiber equality plus precise strip inequalities. Membership of all listed points is proved: only 0 and 2πi lie above 1, and only πi/2 lies above i.
- `exp_strip_not_covering`: if it were a covering, the genuine continuous quarter-circle path from 1 to i would admit actual lifts starting from each of 0 and 2πi. The exact singleton fiber above i forces both terminal points to agree. Standard uniqueness of covering lifts from any chosen parameter, applied at the terminal parameter, forces equal lifts, contradicting distinct initial points. This is a direct path-lifting proof of the textbook different-fiber-count obstruction.

Complete source. Strict pinned selected target 2926/2926; independent 17 standard-axiom declaration replays.

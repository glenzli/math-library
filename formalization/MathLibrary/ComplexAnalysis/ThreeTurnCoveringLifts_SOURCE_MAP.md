# Three turns: actual exponential and power covering lifts (Exercise 15.1)

Original exercise 83–87 and paired solution 1132–1138 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes.

- `threeTurnAngle`, `threeTurnPath`, `three_turn_path_continuous`, `three_turn_path_endpoints`: actual continuous three-turn path in the nonzero complex subtype, based at 2.
- `three_turn_exp_fiber`, `threeTurnExpLift`, `three_turn_exp_lift_unique`: the genuine exponential fiber is log 2 + 2πik, and any such actual initial point x has the actual lift x+6πit. Its initial value, continuity, projected path and terminal value are proved; standard exponential covering and its uniqueness theorem prove uniqueness among all continuous candidates.
- `threeTurnPowerLift`, `threeTurnPowerFactor`, `three_turn_power_lift_unique`: an arbitrary actual nonzero mth-root x of 2 gives the genuine lift x exp(6πit/m), with actual continuity, start, projection, end, and uniqueness via standard mth power covering.
- `three_turn_factor_order`: the increment factor is the cube of the standard primitive mth root, hence has actual order m/gcd(m,3) and its jth power equals 1 iff m divides 3j. Precisely reuses the standard primitive-root and element-order theorems.
- `threeTurnRepeatedEndpoint`, `three_turn_repeated_actual_lift`, `three_turn_minimal_return`: define the actual jth repeated endpoint; it stays in the genuine fiber, and the next actual unique lift terminates at the next repeated endpoint. The identified order is positive, returns to x, and bounds below every positive return count (cancellation uses x≠0).

Original source and paired answer complete. Strict pinned selected target 3062/3062; independently replayed 27 declarations with standard axioms only.

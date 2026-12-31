# Integer winding and square-root germ continuation (Exercise 14.3)

Original exercise 77–81 and paired answer 1094–1104 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current spans.

- `windingHalfValue`, `windingRootLoop`, `windingRootRepresentative`: actual continuous exp(πikt), exp(2πikt) and local representative exp(πikt) times the already verified principal square root of z/γ_k(t). The circle has norm one; the actual radius-1/2 local disk maps into the slit plane under division by the center.
- `winding_root_initial_germ`: actual local square roots with the same nonzero center value agree as actual germs by local nonvanishing of their sum and factorization of the difference of squares. In particular any normalized root germ at 1 equals the principal root.
- `winding_root_actual_continuation`: the actual dependent germ family satisfies the local representation condition. Near a fixed parameter, path points stay in its disk; continuity of the sum of the representative's center value and the next parameter's half-value gives nonvanishing. Both are square roots of the path point, hence agree in value, hence as actual neighborhood germs by the preceding local argument. No appeal to any unverified general logarithm or Monodromy theorem.
- `winding_root_loop_endpoints`, `winding_root_terminal_germ`, `winding_root_terminal_parity`: both actual endpoints are 1; actual germ transportation along the endpoint equality gives exactly (-1)^k times the starting principal root. Integer powers and parity apply equally to positive and negative winding.
- `winding_root_global_slit_extension` and previously checked `slit_square_root_polar`: genuine holomorphic principal root on the slit plane, squared value z, positive real part and value 1 at basepoint; exact polar formula from the earlier source.

Strict selected pinned target 3039/3039, all 22 declarations independently replayed with only standard axioms. All source and paired-answer conclusions match.

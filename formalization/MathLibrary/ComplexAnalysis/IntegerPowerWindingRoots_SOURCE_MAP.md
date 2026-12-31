# Winding and global roots of integer powers (Example 15.8)

Original example line 75 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes; no separate exercise answer applies.

- `powerWindingCircle`, `punctured_integer_power_holomorphic`: genuine positive unit circle and holomorphic nonzero integer power on the punctured plane (including negative exponents); its logarithmic derivative equals k/z.
- `punctured_integer_power_winding`: the power of the actual unit circle admits continuous real argument 2πkt. The verified Chapter 9 winding definition gives precisely k.
- `punctured_integer_power_log_iff`: a hypothetical global holomorphic logarithm composed with the circle is an actual lift under the exponential covering. Its uniquely determined lift equals L(1)+2πikt. Equality at the ends requires k=0. For k=0 use constant 0.
- `punctured_integer_power_root_iff`: a hypothetical global m-th root restricted to the circle is an actual lift under the punctured power covering. Compare with h(1) exp(2πikt/m), by covering lift uniqueness. Endpoint equality and the exact exponential fiber formula force k=mn for some integer n. Conversely use z^n.
- `punctured_square_root_not_log`: the identity gives the square root of z²; k=2 excludes a logarithm. If the punctured plane were simply connected, the verified simply-connected logarithm theorem for z would contradict k=1.

Complete source. Strict pinned selected target 3048/3048; independent 16 standard-axiom declaration replays.

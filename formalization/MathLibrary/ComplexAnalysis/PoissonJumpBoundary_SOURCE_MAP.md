# Poisson integral at a boundary jump (Exercise 11.3)

Exact chapter source lines 166–170 and paired solution lines 871–887, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `poissonJumpData`, `poissonJumpIntegral`: actual periodic sign(sin t) and normalized Poisson integral; exact half-arc values, periodicity.
- `poissonJump_real_radius`: actual radial value vanishes by even-kernel and odd-data symmetry.
- `poissonJumpPathPlus/Minus`, `poissonJump_plus_limit/minus_limit`: actual paths with ±sqrt(1−r) angular shifts; explicit integral estimate with error ≤8πsqrt(1−r). This slightly wider intermediate bound proves the exact requested limits.
- `poissonJump_paths_limit/inside`, `poissonJump_no_boundary_limit`: both paths remain interior and converge to 1, as does the real radius, and the distinct limits refute an arbitrary interior limit.

Validation: pinned strict single-module build, exact source and paired solution, 25 audited declarations with standard axioms only.

# Deleted-point square map: a local inverse without full path lifting (Exercise 15.2)

Original exercise 89–93 and paired answer 1140–1146 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exactly match current bytes.

- `deletedSquareDomain`, `deletedSquareMap`, `deleted_square_surjective`: actual complex domain minus 0 and 1 and genuine square map into the punctured complex plane. Algebraic closure gives a square root of any nonzero value, which is nonzero; if this root equals 1, use its negative. The subtype function is actually surjective.
- `deleted_square_holomorphic_local_inverse`: actual square derivative 2z is nonzero at every domain point, and the already verified holomorphic inverse theorem gives genuine open neighborhoods, bijection and holomorphic inverse. The target neighborhood lies in the punctured plane by its inverse into the deleted-square domain.
- `deletedSquarePath`, `deleted_square_path_continuous`, `deleted_square_no_complete_lift`: the actual continuous map from the unit interval to the nonzero target is (2−t)². A putative continuous lift in the actual source subtype starting at 2 has quotient u/(2−t) continuous and squared equal to 1. Its image is in the discrete finite set {1,−1}; connectedness of the interval makes it identically 1. The actual endpoint then equals 1, impossible in the source.
- `deleted_square_not_covering`: standard covering path-lifting theorem would give this impossible actual lift, contradicting the preceding conclusion.

Entire source and paired-answer matched. Strict pinned selected target 3040/3040, independent 14 standard-axiom declaration replays.

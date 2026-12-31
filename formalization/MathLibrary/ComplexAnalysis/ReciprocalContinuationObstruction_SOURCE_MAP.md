# Reciprocal germ in a simply connected domain: obstruction (Example 14.8)

Original example line 57 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a` matches current bytes. No separate exercise answer applies.

- `reciprocalLinePath`, `reciprocal_line_continuous`: actual continuous complex parametrization (1-\tau t).
- `reciprocal_initial_holomorphic_germ`: the reciprocal has an actual holomorphic representative at 1.
- `reciprocal_truncated_line_continuation`: for every parameter (0\leq\tau<1), all points (1-\tau t) are nonzero. Reciprocal on the punctured plane gives local disk representatives and continuous path preimages; hence the actual germ family satisfies the continuation predicate on the complex plane.
- `reciprocal_full_line_obstruction`: assuming an actual continuation along the complete path to zero, propagate the actual initial polynomial relation (ZW-1=0) via verified Exercise 14.2; the actual endpoint representative evaluated at zero yields (-1=0).
- `reciprocal_simply_connected_example`: the ambient complex plane is genuinely open, connected and simply connected, by the verified convex-domain conclusion.

Strict selected pinned target 3030/3030; all 12 axioms independently replayed and standard only. This verifies the entire example; no claim of the general monodromy theorem.

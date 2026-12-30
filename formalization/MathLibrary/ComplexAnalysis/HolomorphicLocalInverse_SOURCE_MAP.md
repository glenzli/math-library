# Genuine local holomorphic inverse (Corollary 10.3)

Exact source lines 33–44, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current source span exactly matches.

- `holomorphic_local_inverse_of_deriv_ne_zero`: reuses the standard Mathlib analytic local inverse and eventual left/right inverse results. Constructs true open neighborhoods, actual bijection and both inverse identities, holomorphic inverse on its open target, and obtains reciprocal derivatives by the chain rule at every target point.
- `holomorphic_locally_injective_iff_deriv_ne_zero`: the reverse implication uses the already verified actual local multiplicity theorem. Zero derivative implies actual analytic order at least two, so arbitrarily small disks supply distinct points in a given injective neighborhood with the same nearby image, contradiction.

Strict pinned single-target build and 11 independent standard-axiom declaration replays.

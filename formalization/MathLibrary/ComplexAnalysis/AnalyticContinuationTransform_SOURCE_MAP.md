# Polynomial relations and derivative germs along analytic continuation (Exercise 14.2)

Original exercise 71–75 and paired solution 1086–1092 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current exact spans match.

- `transformComplexGerm`, `transformComplexGerm_coe`, `transform_analytic_continuation`: actual valid operations on neighborhood germs descend through the standard Mathlib germ quotient. Preservation of holomorphic local unified representatives gives actual transformed continuation with actual transformed initial germ.
- `bivariatePolynomialComposition`, `bivariatePolynomialComposition_holomorphic`, `bivariatePolynomialComposition_eventuallyEq`: a genuine `MvPolynomial (Fin 2) ℂ` evaluated with z at variable 0 and f(z) at variable 1. Polynomial induction proves the actual composition holomorphic and local equality of representative functions gives local equality of the compositions.
- `zero_analytic_continuation`, `polynomial_relation_along_continuation`: the given initial actual local polynomial relation gives zero initial composition germ. Actual transformed continuation and constant zero continuation agree by checked fixed-path uniqueness. For every actual representative of every germ, the composition is zero in a neighborhood of its basepoint.
- `derivative_germ_analytic_continuation`: the differential operation preserves local equivalence and holomorphicity; applying the generic actual germ transform gives precisely the derivative germ continuation, starting at the actual initial derivative germ; uniqueness is the verified Proposition 14.3.

All two source and paired-answer conclusions matched. No dependence on unverified Monodromy or path homotopy proof. Strict pinned selected target 2671/2671, 16 independent standard-axiom declaration replays.

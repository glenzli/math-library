# Sharp radial error for Lipschitz Poisson data (Exercise 11.4)

Exact chapter source lines 172–181, paired solution 889–916, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `poisson_lipschitz_radial_error/sup`: actual normalized Poisson integral of arbitrary periodic angle data satisfying the stated local Lipschitz inequality, with the exact pointwise and supremum estimates of the original exercise. Continuity follows from the inequality; it is not an extra assumption.
- `poissonTriangleData`, `poissonTriangleData_lipschitz/principal/periodic`: actual distance to the integer lattice scaled by 2π, global Lipschitz constant 1, exact principal-period absolute value, and true 2π periodicity.
- `poisson_triangle_radial_lower`: actual real radial lower bound with exact logarithmic constant.
- `poisson_triangle_not_linear`: no eventual linear bound for this fixed example, with a genuine one-sided filter argument.

Validation: pinned strict single-module build, exact source and paired answer, 20 declaration axiom replays, standard axioms only.

# Log modulus and the obstruction to a global harmonic conjugate (Exercise 11.1)

Exact original source: `books/complex-analysis/11_harmonic_functions_and_poisson_integral.md`, 154–158; paired `SOLUTIONS.md`, 842–858, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- Actual punctured disk and logarithm of norm.
- Actual harmonicity via the standard Mathlib theorem on log norms of nonzero analytic functions; local analytic real-part representation on every contained disk.
- `logModulus_conjugate_deriv`: any hypothetically global holomorphic function having the stated real part has derivative 1/z, deduced via the actual quotient exp(F)/z, constant modulus and local maximum-modulus principle.
- `logModulus_conjugate_circle_deriv`, `logModulus_conjugate_circular_increment`: true real-parameter derivative of the imaginary part on every fixed 0<r<1 circle and direct integral of 1 over [0,2π].
- `logModulus_no_global_analytic_real_part`, `logModulus_no_global_conjugate`: contradiction from the identified circle endpoints, no global single-valued conjugate. The alternative proof of harmonicity substitutes a standard theorem for the source answer's intermediate Cartesian derivative calculations.

Validation: one proved source exercise and paired solution, strict pinned module build, 16 declarations and exact source/axiom replay.

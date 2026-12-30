# Sharp Harnack coefficients and almost-everywhere radial boundary nonuniqueness (Exercise 11.5)

Original source lines 183–187 and paired solution lines 918–930, exact revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `pointPoissonKernel_*`: actual rotated Poisson kernel for every unit ξ, actual holomorphic real-part representation, harmonicity, strict positivity, center value 1, equality with the angular kernel.
- `pointPoissonKernel_radial_extremes`, `harnack_coefficients_optimal`: true extremal values at ±rξ for every 0≤r<1, true universal lower/upper coefficient constraints. The existing `harmonic_harnack_unit_disk` supplies feasible sharp bounds.
- `harnack_rotated_kernel_boundary_zero`, `harnack_kernel_boundary_infinite`: actual radial left-neighborhood limits for every boundary point, divergence at 1.
- `harnack_kernel_radial_zero_ae`: true Lebesgue a.e. zero radial limit on angle parameter, via the countable exceptional set.
- `harnack_radial_ae_nonunique`: actual point kernel and zero harmonic function with different center values but identical a.e. radial zero boundary data.

Validation: strict single pinned module, exact original exercise/answer and permitted-axiom replay of 20 declarations, one proved exercise and paired answer.

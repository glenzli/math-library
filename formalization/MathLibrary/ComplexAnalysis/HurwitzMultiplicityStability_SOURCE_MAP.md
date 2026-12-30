# Hurwitz theorem: genuine multiplicity stability on a disk (Theorem 12.6)

Exact source chapter lines 69–71, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `diskAnalyticZeroCount`, `disk_divisor_actual_analytic_order`, `disk_zero_set_finite_of_boundary`: actual Mathlib divisor count, its term-by-term identity with the genuine analytic orders at actual open-disk zeros (finite analytic order), and finite zero set.
- `jensen_same_zero_divisor_two_radii`: when a real annulus contains no zeros, two actual Jensen formulas share the same finite divisor; subtraction yields the actual logarithmic means difference equal to the integer multiplicity count times the logarithmic radius difference.
- `hurwitz_disk_multiplicity_stability`: select a zero-free compact collar of the limiting closed disk by compactness, obtain a uniform positive modulus bound, transfer it to approximants, compare the actual logarithmic means via real-log derivative and circle-average inequalities, and use integer discreteness.
- `hurwitz_disk_actual_order_count`: combine the preceding results to obtain both finite actual zero sets, eventual boundary nonvanishing and equality of actual sums of analytic orders, not merely an abstract divisor identity.
- `hurwitz_zero_free_or_identically_zero`: independent minimum-modulus zero-existence argument at an isolated zero of the nonzero limit.

Standard Mathlib Jensen formula is reused directly; the result does not assume unverified general Rouché or Hurwitz. Strict pinned single-target build; exact original source and 22 standard-axiom declaration replays.

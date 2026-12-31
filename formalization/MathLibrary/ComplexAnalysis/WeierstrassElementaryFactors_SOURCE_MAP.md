# Logarithm power series and elementary factors (Lemma 16.1 and Definition 16.4)

Exact fixed revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; original spans lines 11–21 and 50–54 match current source bytes.

- `logarithmUnitSeries`, `logarithmUnitSeries_eq_log`, `logarithmUnitSeries_positive_index`: actual complex tsum, Mathlib's exact Taylor-series convergence and an explicit positive-index shift (the n=0 summand is zero), giving the actual 1-based series of Lemma16.1.
- `logarithmUnitSeries_exp`, `logarithmUnitSeries_half_bound`: actual exp equals 1+w on the open unit disk; Mathlib's stronger 3/2 bound implies the stated 2 bound on the closed half-disk.

- `weierstrassElementaryExponent`, `weierstrassElementaryFactor`: actual sum of powers with exponents 1,...,p and the exponential correction, precisely Definition16.4.
- `weierstrassElementaryFactor_zero_parameter`, `weierstrassElementaryFactor_entire`, `weierstrassElementaryFactor_zero_iff`: p=0 gives 1-w; entire and zero exactly at 1.
- `weierstrassElementaryFactor_derivative_at_one`, `weierstrassElementaryFactor_simple_zero`: derivative is the negative of the actual nonzero exponential, so actual analytic multiplicity equals one.

No claims about the later infinite products or their general uniform convergence; no claims about Lemma16.5's remainder bound. Strict selected target 2700/2700; 17 independent standard-axiom declarations, 12 local and 5 exact Mathlib dependencies.

# Rational roots on the twice-punctured plane (Exercise 15.3)

Original question lines 95–103 (body 97–101), original paired answer lines 1148–1163 (body 1150–1161) at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes.

- `deletedRationalPower`, `deleted_rational_power_holomorphic`, `deleted_rational_log_derivative`: actual twice-punctured domain, connected by the standard finite-set complement theorem in real dimension two; the actual rational function is holomorphic and nonzero, its logarithmic derivative is 12/z−8/(z−1).
- `deleted_rational_windings`: actual positively oriented circles centered at 0 and 1 of radius 1/3, contained in the actual domain, closed and piecewise C¹. The established bridge from line integral to Mathlib's circle integral, exact reciprocal integrals for the interior puncture and zero integrals for the exterior puncture yield winding numbers 12 and −8 by Definition 15.6.
- `deleted_rational_no_log`, `deleted_rational_root_iff`: Theorem 15.7 excludes a logarithm and forces the root degree m to divide 12 and 8, hence m=2 or 4 for m≥2. Conversely the explicit formulas yield holomorphic roots.
- `deletedRationalRoot`, `deleted_rational_all_roots`: real positive 3^(1/m) (its real m-th power is exactly 3), standard primitive m-th root of unity ω, and actual integer power quotient z^(12/m)/(z−1)^(8/m). Prove each Fin m indexed formula is holomorphic and its power equals the rational function. For any root, the ratio of its value at 2 to the base root value is an m-th root of unity. The standard primitive-root classification gives an index, Theorem 15.7 gives equality on the whole domain, and standard primitive-root injectivity gives uniqueness of the index. Thus these are exactly the m distinct roots.

Complete original exercise and paired answer. Strict pinned selected target 3065/3065; independent 27 standard-axiom declaration replays.

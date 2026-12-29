# Exact analytic power-log coefficient models and single-point domain failure

Three new complete original source objects from chapter 52, frozen source
revision 37c3c1b29ead8fc126872ee508b73188422f7a03.

- **命题 52.1:** The true real-exponent complex analytic germ from the
  preceding batch is multiplied by the actual principal complex logarithm
  in the unit disk. The product is analytic throughout that disk;
  the actual Taylor expansion at its origin, identified through iterated
  complex derivatives, has the coefficient equal to the derivative of the
  exact parameter polynomial. This avoids an unformalized interchange of
  limits in the Cauchy integral. The real finite product and its derivative
  recurrence are both proved; for every parameter excluding only the
  nonnegative integers, the genuine derivative is minus the true power
  coefficient times the shifted harmonic sum. Unlike the earlier
  noninteger theorem, this includes all negative integers. The true Gamma
  identity is extended to that entire allowed parameter range and the
  previous general quantitative Gamma ratio produces the first model.
  The absolute difference between the shifted reciprocal and the ordinary
  harmonic reciprocal is eventually bounded by an explicit constant times
  j^-2; convergence of this series and the standard harmonic bounds yield
  the uniform-in-n bound on the shifted harmonic sum minus log n, for
  each fixed exponent. This establishes the actual additive IsBigO in the
  logarithmic model, not only the nominal log factor. For every natural
  m and n>m, the power becomes a polynomial and the coefficients vanish;
  the derivative recurrence on its exact zero-factor product gives the
  factorial formula, then the true falling-product identity gives the
  original denominator. The pure logarithm is included exactly.
- **练习 52.2:** The actual integer and half-integer logarithmic germs have
  the exact rational coefficient and the stated log main term with actual
  additive O(n^-3/2) error. The two expressions for the integer model
  are exactly equal. Half-integer Gamma constant follows from Mathlib's
  half value and true recurrence. The zero-factor derivative versus
  shifted harmonic derivative distinction is formalized in the parent
  general theorem.
- **练习 52.3:** Actual Taylor expansion of the partial fraction identity,
  with the linear polynomial and alternating geometric series also attached
  to analytic coefficient expansions, gives the exact coefficient for all
  n≥2. The local difference at z=1 is genuinely O(|1-z|²), and the
  half-power model alone yields the misleading local prediction. For
  any continuous candidate at -1 agreeing on a punctured neighborhood,
  multiplication by 1+z gives incompatible limits 0 and 4.
  The point -1 lies inside every specified single-point Delta domain
  (radius >1, angle between 0 and π/2), so the actual analyticity
  premise fails. The complete additive O(n^-5/2) bound is proved from
  the real power transfer, with exact leading alternating term; there
  is no application of a transfer theorem outside its domain.

The multi-point and single-point general Cauchy contour deformation
theorems (52.2, 52.4, 52.5) are not claimed proved here. The actual
counterexample is a check on those domain assumptions, not a proof of
these general contour theorems.

Pinned Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6.
Previous BinomialGamma and GammaRate modules are immutable dependencies.
Strict scoped compilation, isolated dependency build, stable anchor
checking, exact pinned source and paired answers, and named declaration
axiom replay are recorded. No shared entry/index edit or commit/push.

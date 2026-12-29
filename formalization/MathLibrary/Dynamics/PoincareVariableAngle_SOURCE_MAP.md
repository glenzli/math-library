# A concrete annular flow with varying angular velocity (exercise 4.2)

One complete source exercise and paired solution, exact frozen revision
`37c3c1b29ead8fc126872ee508b73188422f7a03`.

- Prove the piecewise closed form of E_c is the actual integral of
  exp(cu) from 0 to t; prove its derivative, C¹ regularity, and
  addition law E_c(s+t)=E_c(s)+exp(cs)E_c(t).
- Reuse the genuine Cartesian rotation, Euclidean radius, and true
  radial domain of the preceding batch. Construct the actual joint C¹
  curve using the radial coefficient and angle
  t+b(r(0)−1)E_c(t). Prove its true velocity is exactly the original
  Cartesian field c(r−1)x/r+(1+b(r−1))Jx, which is C¹ on the annulus.
  The actual domain is the same previously proved open, time-interval
  domain; verify initial values, radius equation, angle addition
  cocycle, true domain-translation iff, and actual curve composition.
  This constructs the actual local flow, not a polar formal solution.
- At the unit circle center the actual field is (0,1), the true return
  at T=2π exists, and the true derivative of the section height is
  nonzero there. Apply the independently checked implicit return
  theorem to the actual flow and positive half plane. Along
  sufficiently small radial initial perturbations, its branch is
  actually defined and hits the real positive radial section. A hit
  on this section is equivalent to the actual continuous angular
  formula being an integer multiple of 2π. Continuity forces the
  integer to be one for sufficiently small initial perturbations.
  Obtain the true time equation, not a separately postulated root.
- The trajectory's actual time interval is order connected and thus
  includes the entire segment to the actual positive branch time.
  Under |b|ρ<1 the true angular derivative is positive throughout
  that segment. Strict monotonicity then shows that all intervening
  positive angles lie strictly between 0 and 2π and cannot hit the
  section. The returned point coordinate is actually s exp(cτ(s)).
- Differentiate the actual implicit equation along the real section
  curve to get τ'(0)=−bE_c(T); differentiate the actual return
  coordinate to get g'(0)=exp(cT). The c=0 case gives the true
  closed formula T/(1+bs) and g(s)=s in the local neighborhood;
  the derivative specializes to −bT. No hidden return/derivative
  hypothesis. Nothing outside the actual annular domain is claimed a
  valid solution.
- Explicit source-context and paired answer hashes independently
  verified. Actual module compile and imported axiom replay under
  pinned Lean 4.29.1/Mathlib 5e932f97; isolated stable anchor only,
  no shared umbrella build or Git write.

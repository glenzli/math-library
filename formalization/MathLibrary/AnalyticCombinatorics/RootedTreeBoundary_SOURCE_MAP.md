# Chapter 10 Proposition 10.1: actual rooted-tree boundary function

One complete original proposition (chapter 10 lines 9–11) and
its immediate analytic setup (line 7), at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

* The actual coefficients of the labelled rooted-tree EGF,
  including the zero term, equal those of the existing verified
  Cayley series over ℚ after mapping to ℂ.
* The effective Stirling factorial lower bound and exact
  elementary positive-base power identities give
  a_n ρ^n ≤ n^(-3/2) for positive n and separately at zero.
  This gives absolute summability on the full closed disc,
  uniform convergence of the actual sums by the M-test,
  continuity there, and a genuine HasFPowerSeriesOnBall
  whose real coefficients are the existing Cayley coefficients.
* Exact Taylor multiplication/differentiation and analytic
  uniqueness transfer the prior formal derivative identity
  to the actual analytic ODE z(1-T)T'=T. Therefore
  g=T exp(-T) satisfies zg'=g on the open disc.
  Its actual Taylor coefficients vanish except degree one,
  with coefficient 1 from T(0)=0 and T'(0)=1.
  The identity theorem gives g=z. Closed-disc continuity
  extends the inverse identity, hence T=z exp(T), to its
  boundary.
* On the nonnegative real radius the function has a
  nonnegative real sum, is continuous and never exceeds 1:
  the intermediate value theorem and inverse equation put
  any first crossing at ρ. Strict monotonicity of
  u exp(-u) on [0,1] then gives T(ρ)=1; also T(r)<1 for r<ρ.
* At every other boundary point, equality in the triangle
  inequality for the actual first two terms z and z² would
  imply z=ρ by collinearity. Bound the remainder by its
  absolute series, using the complete boundary sum 1.
  Thus ‖T(z)‖<1.
* The genuine analytic inverse theorem applies to
  u exp(-u) at u=T(z), since exp(-u)(1-u) is nonzero.
  Closed-disc continuity places old values in the inverse
  neighborhood, proving the local analytic extension agrees
  with the old function on its overlap with the full disc.
* If the actual analytic series radius exceeded ρ, the
  analytic identity g=z would extend to that larger disc;
  at ρ its derivative is both 0 (T(ρ)=1) and 1, impossible.
  Consequently its radius is exactly ρ.

The original proposition is proved with actual analytic
functions, not merely formal coefficients or a real-axis
asymptotic. The later square-root expansion and general
Δ-contour theorem are not attributed to this result.
Pinned Lean 4.29.1 / Mathlib 5e932f97; independent anchor build,
pinned source hashes, standard axiom replay and strict
canonical compilation.

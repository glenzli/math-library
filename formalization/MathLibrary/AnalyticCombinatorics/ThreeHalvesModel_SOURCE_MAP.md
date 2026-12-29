# Chapter 10 Exercise 10.4: actual three-halves coefficient model

One complete paired exercise at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 10 lines
81–85, paired answer lines 734–742. The earlier actual power
germ and quantitative Gamma coefficient model are reused,
not counted again.

* The actual principal complex power (1-z)^(3/2) on the unit
  disk has the genuine Taylor series of realPowerCoeff (3/2)
  by specializing the already verified actual analytic germ.
  The nonzero base and the complex power/log definition are
  checked; this is not merely a formal algebraic sequence.
* Exact generalized binomial ratio follows from the genuine
  signed binomial coefficient identity, parameter shift, and
  the adjacent coefficient recurrence. The integer denominator
  cannot vanish. For all n, c_(3/2,n) = -3/(2n-3) c_(1/2,n).
* Real half-power coefficients are strictly negative for n≥1.
  The ratio is strictly negative for n≥2, hence the target
  coefficients strictly positive there. The exact exceptional
  coefficients are 1 and -3/2 at n=0 and n=1.
* Half-power parameter 1/2 is noninteger. Using the previous
  quantitative Gamma transfer and the actual standard Gamma
  recursion gives Gamma(-1/2)=-2√π and thus
  c_(1/2,n)=-(2√π)^(-1) n^(-3/2)(1+e_n), where |e_n|≤C/n.
* Rather than applying a separate transfer theorem at 3/2,
  transfer this actual error through the exact ratio. Define
  e'_n=(1+e_n)/(1-3/(2n))-1. For n≥2 its denominator is positive
  and ≥1/4. Exact algebra and triangle inequality give
  |e'_n|≤4(C+3/2)/n, so e'_n=O(1/n). The real positive-base
  exponent identity n^(-3/2)=n^(-5/2)n gives exactly the
  requested c_(3/2,n)=(3/(4√π)) n^(-5/2)(1+e'_n).

All source and paired-answer claims are checked with actual
Taylor coefficients, exact signs and quantitative error,
without assuming a pointwise limit gives a rate. Pinned Lean
4.29.1 / Mathlib 5e932f97, independent anchor build, standard
axiom replay and strict canonical compilation.

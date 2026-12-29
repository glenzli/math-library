# Chapter 10 Exercise 10.3: actual two-point square-root model

One complete paired exercise at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 10
lines 75–79, paired answer 728–732, contour context line 42.

* The genuine principal complex power H=sqrt(1-z²)
  has H(0)=1 and H²=1-z². The existing genuine half-power
  Taylor series is matched exactly to principal sqrt.
* For any r<1, the original half-power series' modulus
  series is summable at r²; inserting zeros at odd indices
  gives summability of the new series using the actual
  Summable.even_add_odd, proving radius at least one.
  For |z|<1, its square is in the open unit disc, so
  the actual even subsequence sums to H(z) and the odd
  subsequence to zero. True HasSum.even_add_odd gives
  the complete genuine HasFPowerSeriesOnBall. Uniqueness
  identifies the actual normalized Taylor derivatives.
  Consequently odd coefficients vanish exactly, every
  even coefficient c_(2m) equals the actual half-power
  coefficient, including m=0.
* The verified actual half-power asymptotic gives
  c_(2m)=−1/(2√π) m^(-3/2)(1+e_m) for m≥1,
  e_m=O(1/m). At even n=2m≥2, exact positive-base
  power and square-root algebra yield
  −√(2/π)n^(-3/2)(1+e_(n/2)); the error is O(1/n)
  by n≤4 floor(n/2), not merely pointwise convergence.
* Both p=1 and p=−1 are true singularities. If g
  analytically extended H there, a nontrivial inward
  limit filter and the actual isolated-zero identity
  theorem imply g²=1-z² on a neighborhood. Then g(p)=0,
  and differentiating gives 0=−2p, impossible.
  At all other unit-circle points Re(1-p²)>0, so
  principal square root is analytic. If the series
  radius exceeded one, its genuine sum would extend H
  through p=1, again impossible; its exact radius is one.

All original paired-answer claims and the existence of two
genuine singularities are verified; no single-point contour
lemma is assumed. Pinned Lean 4.29.1 / Mathlib 5e932f97,
independent anchor build, exact source/answer hashes,
standard axiom replay and strict canonical compilation.

# Chapter 10: actual critical square-root inverse

Three complete original numbered objects: Example 10.2
(line 30), Exercises 10.1 (lines 63–67) and 10.2
(lines 69–73), with paired solutions 712–720 and 722–726
and actual analytic context 15–28, at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

* The entire function F(t)=1−(1−t)e^t has actual Taylor
  coefficients 0,0,1/2,1/3,1/8. Taylor's analytic remainder
  gives F=t²/2+t³/3+t⁴/8+t⁵R with R analytic at zero.
  The actual H=1/2+t/3+t²/8+t³R obeys F=t²H.
* Principal complex square root is actual complex power,
  analytic on the slit plane, with square identity, real
  nonnegative branch, and norm sqrt‖z‖. The actual analytic
  map ψ=t sqrt(H) has nonzero derivative sqrt(1/2).
  Mathlib's analytic inverse theorem supplies a true local
  inverse V with V(0)=0, V′(0)=sqrt2 and local left/right
  inverse identities. Thus actual F(V(w))=w².
* Genuine Taylor algebra (using actual analytic derivatives)
  gives coefficients of V²,V³,V⁴ in degrees needed. Actual
  V(0)=0 makes all degree ≤4 coefficients of V⁵R(V)
  vanish. The w³ identity forces b=−2/3; the w⁴
  identity a c+b²/2+a²b+a⁴/8=0 forces c=11 sqrt2/36.
  Analytic Taylor remainder J proves the actual identity
  V(w)=sqrt2 w−2w²/3+11 sqrt2 w³/36+w⁴J(w), J analytic.
* The existing genuine rooted-tree function yields
  X=1−z/ρ=F(t) with t=1−T. The disc norm bound ‖T‖≤1
  gives Re t≥0 and strictly interior Re X>0. Near ρ,
  q=sqrt H(t) satisfies Re q>|Im q|. If p=tq had
  nonpositive real part, Re p²>0 would imply
  |Im p|<−Re p; then Re(p conj q)<0 contradicts
  p conj q=t normSq q. Hence Re p>0, exactly the principal
  square root of X. The actual left inverse and continuity
  identify t=V(sqrt X) on the original disc near ρ.
* This yields an actual analytic extension
  1−V(sqrt X) on a sufficiently small disc about ρ slit
  to the right, agreeing with the original function on the
  disc overlap. The actual analytic J is locally bounded;
  the square root norm gives the requested complex
  O(‖X‖^(3/2)) remainder. The cubic T term has negative
  sign. No analytic extension through ρ itself is possible:
  continuity forces g(ρ)=1, the actual identity principle
  forces g exp(−g)=id near ρ, whose derivative would be
  both 0 and 1.
* Example 10.2: the positive real t tends to zero; the
  actual equality X=t² Re H(t) gives
  sqrt(2X)/t=sqrt(2 Re H(t))→1. Thus the reciprocal's
  precise asymptotic equivalence and divergence hold;
  T itself tends to one.
* Exercise 10.1: actual complex chain rule for
  T exp(−T)=id, with positive real denominator, gives
  exp(T)/(1−T). The Mathlib real restriction derivative
  theorem proves the genuine real derivative as well.
  Combining the prior real ratio with exp(T)→e yields
  T′ sqrt(2X)/e→1, actual asymptotic equivalence,
  and T′→+∞. No formal-only derivative is substituted.

The later general Δ-contour remainder and coefficient theorem
remain outside this batch. Pinned Lean 4.29.1 / Mathlib
5e932f97, independent anchor build, exact source and paired
solution hashes, standard axiom replay and strict canonical
compilation.

# Exact trigonometric coefficient examples and six-cycle exercise

Three new complete source objects, two worked examples and one paired
exercise from chapter 5, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

- **例题 5.4:** The actual reduced numerator and denominator polynomials
  yield the exact root multiset. The actual poles are 1, ±i/2, all
  simple; the latter two are exactly the principal circle, while 1
  is farther away. The first addend is genuinely analytic at 1.
  Explicitly verify the true decomposition of the quadratic inverse
  into two simple conjugate fractions. Reuse Mathlib's true analytic
  inverse-power Taylor theorem, with the actual coefficient
  normalization, to get the actual Taylor series of that function;
  use the precise complex exponential identities to express its
  coefficients as 2^n cos(nπ/2). The actual sum with the remaining
  geometric term has the stated full Taylor series. On odd indices
  the conjugate pair's coefficient is exactly zero and the farther
  root supplies the entire coefficient 1; on even indices the pair's
  contribution alternates sign.
- **反例 5.5:** Different actual denominator multiplicities, no
  common numerator root, all three poles of norm 1/2. The sole
  highest-order pole is 1/2 with multiplicity two; ±i/2 are simple.
  Actual domain equality connects the polynomial quotient to the
  two given functions. The genuine inverse-power Taylor series
  of the double term and already checked simple pair series give
  the exact Taylor coefficient 2^n(n+1+cos(nπ/2)). The bounded
  cosine divided by n tends to zero via a genuine O(1/n) bound,
  and the actual normalized coefficient tends to 1 using the
  eventual nonzero denominator. Thus a same-modulus simple pole
  does not enter the highest-order normalized layer.
- **练习 5.1:** The given original rational function has the exact
  factorization using λ=1+i√3 and its conjugate, with actual
  first-quadrant exponential representation. The exact required
  partial fraction identity is verified everywhere the original
  denominator is nonzero. True Taylor series of its two terms,
  actual normalization, subtraction and eventual equality to the
  original function prove the genuine complex-power coefficient
  for every n. Explicit complex sine algebra gives exactly the
  real sine-ratio formula with nonzero sin(π/3). Both actual
  characteristic roots satisfy the stated quadratic, giving the
  exact normalized recurrence s_(n+2)=s_(n+1)−s_n. From initial
  values 1,1 derive the six values and the next two, then prove
  six-periodicity at every index using two-step induction.
  Check each smaller positive candidate period against true
  coefficient equalities, including p=1 via indices 1,2.
  Every natural index reduces to its actual remainder modulo
  six, proving the original coefficient vanishes precisely for
  n≡2 (mod 3), including the n=0 boundary.

The original inline solutions and the exact separate paired answer
are pinned, with the specified partial fraction method included.
No other objects are counted. The two previous actual rational
partial fraction modules remain immutable dependencies. The three
objects have 22 new anchored declarations; isolated build,
dependency report, strict scoped compile, exact source/answer hashes,
and named axiom replay are recorded. No shared entry, global index,
staging, commit or push.

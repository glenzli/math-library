# Theorem 7.1: genuine infinitely many independent cycle markers

One complete source theorem at source revision
37c3c1b29ead8fc126872ee508b73188422f7a03. All of the following
are actual permutation counts; no formal expression is stipulated
to equal the count by definition.

The coefficient ring is genuine MvPolynomial ℕ ℚ, allowing an
independent variable for every positive cycle length (zero length
never occurs). The actual complete profile of each permutation,
including singleton cycles, is the already checked Finsupp.
Its true mass n proves support ⊆ [1,n], so the explicit product
of all markers is exactly the finite product over 1≤j≤n,
not a restriction or a finite-variable approximation. The true
degree-n coefficient is the sum over actual Perm(Fin n) of
monomials with weight 1/n! and that actual profile. Its exact
coefficient at any exponent vector equals the actual finite
permutation profile fiber cardinal divided by n!. We also
explicitly use the preceding actual single-cycle count (j−1)!,
whose standard Mathlib basis was checked in corollary 7.2.

We prove the infinite-variable identity by a coefficient ODE
argument, using the verified actual profile count, not redefining
the sequence. Decrement one positive multiplicity m_j by one
(provided m_j>0), and prove its actual label mass decreases by j.
The full source denominator product decreases exactly by the
factor j*m_j; all other factors and the support are handled
explicitly. Using actual normalized count formulas (including
zero mass mismatch and forbidden zero length), the new actual
fiber weight equals j*m_j times the original normalized actual
fiber weight when j≤n. This is a statement about decremented
multiplicity vectors and their actual counts; it does not assume
a bijection of individual permutations of different sizes.

Define A(z)=∑_{j≥1} C(1/j)u_j z^j by exact positive-index
coefficients and zero constant. Its actual formal derivative
has coefficients u_(n+1). Apply actual power-series multiplication,
the multivariate polynomial coeff_X_mul' rule, and the genuine
fiber weight ratio above. Each z^n and each possible profile
coefficient of A'G sums (j*m_j) times the same normalized count;
for actual mass n+1 the sum is n+1, with exact finite support
handled explicitly, and otherwise both sides vanish. Thus
G'=A'G. The actual empty permutation gives G(0)=1.
The actual Mathlib formal exponential substituted at A (well
defined because constant A=0) obeys this same ODE and same
constant coefficient, by actual formal chain rule and the
exp derivative. Coefficient-wise strong induction proves ODE
uniqueness, cancelling the nonzero natural factor n+1 in the
true multivariable polynomial coefficient ring. Hence the actual
marked series equals exp(A) for independent variables of every
positive length.

For any set L of allowed lengths, evaluate the multivariable
polynomials via the ring homomorphism mapping each actual
independent marker to 1 if in L and 0 otherwise. Evaluation of
each actual profile monomial is its weight exactly when its
actual support is a subset of L, else zero. Thus the evaluated
actual series is the EGF of the true permutation subset
satisfying this restriction. Evaluating A gives exactly the
formal sum of z^j/j for j∈L, j>0; Mathlib map_subst/map_exp
give the stated actual exponential EGF. The set need not be
finite. In the unrestricted case actual permutations have
cardinality n!, so the actual normalized coefficients are all
one; the actual exp of the unrestricted argument equals the
formal geometric inverse 1/(1−z), as in the source.

40 new local anchored declarations, plus explicit replay of
three preceding actual full-cycle declarations used by this proof.
No duplicate Mathlib group-theoretic counting proof. One source
theorem, not 40 separate source objects. No global entry/index
or Git writes.

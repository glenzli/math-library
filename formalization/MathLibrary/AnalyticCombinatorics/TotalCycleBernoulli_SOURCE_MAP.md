# Proposition 7.3: total cycles and an actual independent Bernoulli law

One complete source proposition, revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

Actual totalCycleCount is the cardinality of the actual complete
cycle multiset (fixed points included), equivalently the sum of
the actual profile over 1≤j≤n. Its exact bound is n; every
permutation on zero labels has total zero. The actual PGF is
the sum of genuine total-count monomials over Perm(Fin n),
each normalized by n!. Setting every independent marker in
the already verified actual multivariate cycle series to the
single polynomial variable X gives exactly this actual PGF.
Apply that same evaluation to the verified coefficient ODE.
The true coefficient polynomials b_n obey
(n+1)b_(n+1)=X*sum_(i=0)^n b_i; subtraction of consecutive
identities gives (n+1)b_(n+1)=(n+X)b_n, including n=0. The
actual base polynomial is one. The nonzero scalar factors can
be cancelled, and induction yields both the actual rising
factorial/n! and the product of the exact Bernoulli polynomials.
Evaluation at an arbitrary rational u gives the two explicit
source expectation identities.

The independent Bernoulli comparison is not an abstract assumed
probability law. The true finite sample is the type Fin n→Bool.
At the actual coordinate i (zero-based), the exact masses are
p_i=1/(i+1) on true and 1−p_i on false, nonnegative and summing
to one. Assign every actual configuration its genuine product
of those masses, and prove the total mass is one by the
standard finite product-of-sums theorem. For every subset
S of distinct coordinates and every specified Boolean value at
each coordinate, prove that the actual probability of the event
is the product of the corresponding coordinate masses over S.
The proof factors the actual Boolean event restriction into the
finite products, sums each constrained coordinate at its actual
specified value and each unconstrained coordinate over both
outcomes, and uses exact cancellation of the latter to one.
This includes the individual marginals and full finite
independence, also for zero-probability configurations or the
deterministic first Bernoulli coordinate.

Define the actual Boolean sum and the actual weighted PGF as
sums over true configurations. Each monomial factors into the
actual coordinate weight times the true coordinate exponent.
Finite product expansion proves this genuine PGF equals the same
product as the actual permutation PGF. Coefficient extraction
then proves the exact equality of masses at every nonnegative
integer k, not merely equality of means or moments. Both actual
integer-valued variables have upper bound n.

A generic finite PGF coefficient grouping identity, with the
actual support bound, transfers every true finite expectation
of a function of the variable, from the actual normalized
permutations to the actual weighted Boolean configurations.
From the proven marginal and two-coordinate law, calculate
the actual expectations of each Boolean indicator, and products
of pairs: p_i on the diagonal, p_i p_j off it. Finite summation
gives true mean Σp_i and true second moment
(Σp_i)^2+Σ(p_i−p_i²). Transfer both exact expectations to the
actual total-cycle count, subtract the squared mean and reindex
the coordinates i→i+1 to obtain the precise source harmonic
numbers H_n and H_n−H_n^(2). The expression for variance is also
strictly verified equal to the actual centered squared average.
No independence of the individual counts C_j in a permutation
was claimed.

55 local anchored declarations and three actual prior declarations
replayed. One complete source proposition, no duplicated Mathlib
group-theoretic proof. No global entry/index, stage, commit or push.

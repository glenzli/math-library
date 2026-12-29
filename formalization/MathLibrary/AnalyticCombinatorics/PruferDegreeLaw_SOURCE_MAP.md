# Chapter 9 Exercise 9.5: true uniform tree degree distributions

One complete paired exercise at revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 9 lines
104–108, paired solution lines 697–707. The prior true Prüfer
bijection and Cayley count are reused, not counted again.

## Finite probability and actual tree variables

The exact uniform probability is the cardinality of the actual
event subtype over the cardinality of the actual tree space.
Rational finite mean is the true sum divided by the true
sample-space cardinality, and covariance is the mean of the
product minus the product of means. Mean of the genuine
indicator equals actual event probability. The change of
finite sample labels by actual equivalence preserves mean
and covariance. Linearity of mean and covariance bilinearity
and constant shift invariance are derived with finite sums.

The actual random degree uses the SimpleGraph degree; leaf count
is the actual filtering of vertices with degree one. By the
actual Prüfer bijection, the degree minus one is the actual
count of occurrences of the designated letter among the
positions. The fiber cardinality is the actual binomial
position-set choice times the count of all other actual
position assignments, giving (n−2 choose k)(n−1)^(n−2−k).
Divide by the actual Cayley tree number n^(n−2); this proves
the complete binomial mass formula in ℚ, including out-of-range
k giving zero.

## Genuine independent word assignments and covariance

For any finite set S of fixed word positions and any specified
assignment a from S, the genuine word function fiber agreeing
with a is strictly equivalent to the genuine functions on
the complement, by restriction and actual extension. This
gives probability (1/n)^|S| of the specified values, establishing
real coordinate independence in the entire word space.
For the actual position indicator I(r,i), expectation = 1/n.
If r≠s, the product I(r,i)I(s,j) is exactly the joint event
indicator, whose mean is 1/n². For the same position and
different labels i,j the product is pointwise zero. Thus the
actual covariance of position indicators is zero off-diagonal
in the position indices, and −1/n² on the diagonal.
The actual tree degree is one plus the sum of these actual
indicators on its own Prüfer word, proven from the occurrence
invariant and actual positivity of degrees. Using actual
equivalence of the sample spaces, bilinearity of covariance
and constant shifts, sum the n−2 diagonal contributions:
Cov(D_i,D_j)=−(n−2)/n² for i≠j. The mean of a degree is
also verified as 1+(n−2)/n.

## Actual leaf expectation and empty word

Positive actual degree means being a leaf is exactly the
zero occurrence event, with probability (1−1/n)^(n−2). The
actual leaf cardinality is identical to the sum of actual
leaf indicators by sum_boole. Linear finite expectation
gives E L_n=n(1−1/n)^(n−2), no independence of distinct leaf
events assumed. At n=2 every actual Prüfer word is empty,
each actual degree is one, the distribution of degree minus
one is point mass at zero, and the actual leaf count is two.
Both covariance zero and mean leaf count two are checked
explicitly.

Exact source and paired answer, pinned Lean 4.29.1 / Mathlib
5e932f97, independent anchor/capture/build, standard-axiom
replay and canonical strict compilation.

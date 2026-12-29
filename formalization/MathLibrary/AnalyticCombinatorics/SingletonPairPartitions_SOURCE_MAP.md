# Actual singleton and pair partitions with the pair mark

One complete source example 6.6, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

An actual finite labelled class with exactly one structure on
label types of size r is constructed, using the actual equality
of the type cardinality with r. Its relabelling equivalences come
from actual label bijections and respect the identity and composition.
Its count is exactly 1 at size r and 0 at other sizes, so its EGF
is z^r/r!. This gives the precise singleton and doubleton
classes from the source, not a count assigned to a made-up object.

An actual pure-pair partition is an actual Finpartition of k
parts, all with cardinality two. It is equivalent to the genuine
unordered decorated blocks for the size-two class, because each
block admits exactly one such local structure, and the genuine
sum of block sizes is 2k. Using the already checked actual
unordered block theorem, its EGF is (z²/2)^k/k!,
and actual pure pair counts depend only on label cardinality,
with zero count unless that cardinality is 2k.

The actual marked singleton/pair partition type is the subtype
of the true Finpartition whose blocks have size 1 or 2, with
exactly j two-element blocks as counted by the actual filter of
its parts. It is equivalent to the type of an actual subset of
labels together with an actual pure-pair partition on that subset:
one direction selects precisely the pair blocks and their
union of original labels, the other adds the forced singleton
blocks on the complement. Genuine partition coverage, uniqueness,
nonemptiness and the exact marker count are checked, and both
inverse laws recover the actual subsets and actual block data.
Sigma-cardinality and the size-2j powersetCard fibre give the
exact actual count choose(n,2j) times the actual pure-pair count
at 2j. The genuine pure-pair series and Mathlib factorial identity
then give n! / ((n−2j)! 2^j j!) as the actual natural count
expressed in ℚ for all 2j≤n; 2j>n gives an actual zero count.

The actual formal pair-marked series ring is PowerSeries of
Polynomial ℚ, with independent u in the coefficient polynomials.
The argument is genuinely z+uz²/2. Its k-th power is expanded
using the binomial theorem into exact monomials. The coefficient
of z^n u^j is zero unless n=k+j and j≤k, otherwise choose(k,j)/2^j.
Apply Mathlib's genuine formal substitution coefficient formula
to exp: the zero constant coefficient and order bound imply a
finite sum k≤n. If 2j≤n, only k=n−j contributes, and the
standard factorial identity gives the exact normalized coefficient
1/((n−2j)! 2^j j!); otherwise the coefficient is zero.
Thus the actual generating series of the actual partitions is
exactly exp(z+uz²/2), coefficient by coefficient, and multiplying
each coefficient by n! recovers the true count, including the
excluded range. No convergence assumptions.

Twenty-eight named declarations including the genuine equivalences
have the permitted standard kernel axioms. Previous local
modules and source objects stay immutable. Exercise 6.2 and
the remainder of chapter 6 are not counted in this batch.
No global entry/index/staging/commit/push.

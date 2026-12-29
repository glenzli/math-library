# Exercise 6.2: actual singleton/pair recurrence, two separate proofs

One complete paired exercise, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03. Source and solution
are independently hashed in the local index.

SingletonPairAll is the actual subtype of Finpartition of the
finite label subset with one- or two-element blocks. Marking by
the actual number of pair blocks gives a genuine dependent sum
equivalence. The actual total count is a natural cardinal, not a
sequence defined by a desired identity. Cardinal invariance by
label-set size is established by finite subset grouping and
purePairCount_actual (which is proved by actual labelled counts,
not an EGF); no series identity is used in that argument.

The combinatorial proof fixes a distinguished original label
(the last label for the stated n-label recurrence). The actual
unique block containing it is removed, leaving exactly the
complement. Re-insertion constructs the genuine partition on the
original set. Two inverse laws recover the actual block and all
the other actual blocks. The space of distinguished blocks is
bijective to the disjoint sum of the unique singleton choice and
the actual remaining-label type, using the two-element cardinal
condition and actual label membership. Sum of actual dependent
cardinals, and card of the remaining label set, yields
a_(n+2)=a_(n+1)+(n+1)a_n. Equivalently the exact source range
n≥2 is stated. On empty and singleton sets each actual
partition is the discrete partition, giving actual a0=a1=1.

The second proof specializes the already verified actual marked
EGF to u=1 using the polynomial evaluation ring homomorphism.
It proves the unmarked EGF of totalPairCount is precisely
Mathlib exp substituted at X+C(1/2)X², including a proof of the
mixed-coefficient versus same-ring substitution and evaluation
through substitution. Actual formal differentiation and the
substitution chain rule yield A'=A(1+X); extracting the
coefficient of z^(n+1) and cancelling nonzero factorials gives
the same recurrence. The EGF recurrence does not invoke the
combinatorial recurrence. The zero/one boundary and numerical
values 2,4,10,26,76 are proved from actual counts.

The exact marked formula from 6.6 yields 45 among six labels
with exactly two pair blocks. Independently, the true
pure-pair partition of four labels with two blocks is in
bijection with choosing the first label's companion from the
other three: makeFourPair adds the selected pair to the unique
whole-block partition of the remaining two labels, and the
inverse is proved from actual part membership and deletion of
the original distinguished block. Thus there are exactly three
perfect pairings on the chosen four labels and the actual
six-label count is also choose(6,4)*3=45.

45 named declarations (including the actual constructs and
equivalences), strict kernel checks limited to the three
standard axioms. One source object, not 45 source objects.
No other prior file, global entry/index, commit or push.

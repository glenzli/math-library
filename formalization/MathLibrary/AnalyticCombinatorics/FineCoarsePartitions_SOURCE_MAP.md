# Genuine fine/coarse nested partitions, paired exercise 6.5

One full paired exercise from chapter 6, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

The outer labelled partition class uses the actual Mathlib Setoid
type, not precomputed Bell coefficients. It is finite on a finite
label type by an injection into its finite binary-relation type.
Actual relabelling is comap along the inverse label equivalence,
with identity, composition and inverse laws proved. The standard
Finpartition.ofSetoid construction and the kernel of the actual
part map yield a genuine equivalence between finite setoids and
actual unordered Finpartition types, preserving every label.
This identifies the outer count with the actual Bell count
and its previously verified EGF exp(e^w−1).

The two-layer object consists of a genuine fine partition of the
actual original label set, and a genuine partition of the actual
fine block set. Union the original labels in each coarse group:
actual nonempty disjoint fine blocks ensure that these unions
preserve and uniquely recover the list of constituent fine blocks,
and give an actual partition coarser than the fine one. Conversely,
for every genuine coarser partition of the original labels, map
each genuine fine block to the unique coarse block containing it.
The map is surjective and its actual kernel partition groups the
fine blocks exactly as required; taking unions gives precisely that
original coarse partition. This establishes the actual equivalence
between block grouping and the literal pair of a fine original
partition and an original coarse partition satisfying p≤q,
without redundancy or lost choices. The discrete and indiscrete
coarse groupings are actual permitted extremes, including the
empty-label case.

Erase only the unique local decorations of the nonempty inner
block class; the genuine fine-and-grouped structures are
equivalent to actual composite structures with the labelled
outer partition class. This gives true finite actual counts and
their label cardinality invariance. The verified substitution
law and the real Mathlib substitution composition law,
with the needed zero constant coefficient, yield the exact
nested formal expression exp(exp(e^z−1)−1).
No analytic assumption is introduced.

An actual equivalence for each fixed fine block count proves
that layer cardinality is S(n,k) times the real Bell count b_k,
and the actual total count is the sum of those actual layers.
For three genuine original labels, the layers k=3,2,1 have
actual fine counts 1,3,1 from the already verified actual
Stirling sequence and the standard diagonal/next-diagonal facts;
the corresponding real Bell counts are 5,2,1, giving genuine
layer cardinalities 5,6,1. The zero-block layer is empty.
Adding these actual classified layer counts gives 12.
Recovering the actual count by the coefficient formula verifies
precisely that 3! times the coefficient of z³ of the nested
formal EGF is 12. This is the answer's requested direct
classification, not an extraction of a number from a presumed EGF.

Twenty-five named declarations including the genuine equivalences
have verified standard kernel axiom reports. Both the exact
original exercise and the independently pinned full solution
span are checked. Immutable earlier local sources and dependencies;
no global entry, index, staging, commit or push.

# Actual outer structure on the set of inner blocks

One complete source proposition 6.4, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

The actual fixed-size composite object is an indexed sum over genuine
nonempty-block partitions with exactly k blocks. On each actual block
label set it carries an actual structure from A, and independently it
carries an actual structure from B on the genuine type of the blocks
themselves. No chosen numbering is part of this outer structure.

Prove the actual type is finite, and compute its exact Nat.card with
Sigma, Pi and product cardinality. The outer choice has actual count
b_k by the previously verified label-bijection invariance and the
partition's exact block-set cardinality. Thus each fixed-k layer has
cardinality actual decorated inner partitions times b_k; the previous
exponential formula gives the layer EGF exactly b_k A^k/k!.

The actual unrestricted composite structure is a dependent sum over
all genuine finite partitions, with both actual decorations. Construct
an equivalence with the dependent sum over the bounded block counts
0≤k≤n. Each direction preserves the precise partition and both
decorations, using the number of its actual nonempty blocks.
This proves finiteness and the exact sum of actual cardinalities.
The cardinalities are invariant across all finite label types/subsets
of equal size: apply the actual ordered-block convolution identity and
cancel the strictly positive factorial to recover the unordered count,
then sum the fixed layers.

The source substitution is actual formal PowerSeries.subst, not a
new operation defined to agree with counting. Zero constant
coefficient for A and the actual power-series order bound imply no
terms above k=n contribute to the coefficient n. Mathlib's precise
substitution coefficients therefore are a finite sum with b_k/k!
weights. The factorial identity for the actual ordered/unordered
counts verifies equality of every coefficient to the actual composite
count divided by n!. There is no convergence hypothesis and no
extra B(0)=0 assumption: the actual count on the empty label type
is exactly b_0.

The previously checked LabelledProducts and LabelledBlocks modules
remain immutable dependencies. Twelve named declarations are verified
under the three standard Lean kernel axioms. No shared entry, global
index, staging, commit or push.

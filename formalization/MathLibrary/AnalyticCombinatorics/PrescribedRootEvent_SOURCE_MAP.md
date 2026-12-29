# Chapter 9 Exercise 9.4: actual fixed-root component event

One complete exact paired exercise at revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 9 lines
98–102; paired solution lines 691–695. The earlier theorem on
fixed root count and Cayley count are reused, not counted again.

* fiveRoots = {0,3} on Fin 5, corresponding to {1,4} in the book.
  The full honest FixedRootForest count is 50 by the previous theorem.
* FiveRootEvent is the actual fixed root set forest with its root-0
  component's part having cardinality two. The membership equivalence
  of forestPartition.part with the actual ConnectedComponent.supp
  proves the exact support cardinality and yields an actual
  equivalence to the event defined directly by support.
* The genuine forest/tree-partition equivalence transports the event.
  Every block's root must belong to the fixed two roots. Thus every
  vertex's block is the block containing 0 or the block containing 3;
  the two are distinct by the true graph's unique-root property.
  The block containing 3 is the exact complement. Erasing 0 from
  its two-label block has cardinality one, so uniquely determines
  the other label v (only 1,2,4, the original 2,3,5). There are three.
* The explicit pair partition is a genuine Finpartition: independent
  disjoint nonempty pair and complement covering all five labels.
  For the two actual labelled trees on these blocks, roots are
  fixed at 0 and 3 respectively, no further root factor.
* The two decorated blocks assemble with genuine graph equivalence.
  The actual root placement, part sizes, and inverse decomposition
  by unique v and the actual trees are proved. Thus the actual
  event is equivalent to the sigma of v and both actual trees.
* The two-vertex tree has a genuine edge: connectedness implies
  a neighbor and its other vertex is forced by the two-label set.
  Its cardinality is 1, the three-vertex complement tree count
  is 3, using actual relabeling and the previous Cayley theorem.
  Actual cardinal arithmetic yields 3 × 1 × 3 = 9. No size-uniformity
  assumption and no second choice of root.

Verified exact source and matching paired answer, pinned Lean
4.29.1 / Mathlib 5e932f97; scoped independent anchors and kernel
build, axiom replay and strict canonical compilation. No new axiom,
placeholder or native decision shortcut.

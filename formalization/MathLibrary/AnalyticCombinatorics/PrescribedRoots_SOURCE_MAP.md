# Chapter 9 proposition 9.7: actual labelled forests with prescribed roots

One complete original proposition at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 9 lines
63–72. The earlier Prüfer definitions/invariants/equivalence are
reused, not counted again; the prior Lagrange count independently
agrees with the result as described in line 74.

## Real objects and proof

* FixedRootForest is the fiber of the actual RootedForest type by
  its actual chosen root set. fixedRootAddedTreeEquiv specializes
  the genuine added-root/delete-root equivalence to the specified
  neighbor set.
* rootedForestRelabel is a graph isomorphism from actual comap and
  root set image, preserving each component's unique root. The
  same-cardinality root sets yield a permutation by separate
  bijections on each subset and complement, extended to the sum.
* rootSetFiberEquiv decomposes actual k-component rooted forests
  into the sigma of actual k-element root sets and their fibers.
  Every fiber has the same cardinality; the total is choose(n,k)
  multiplied by the prescribed-root-set cardinality.
* rootDegreeOccurrenceEquiv uses actual Prüfer encoding and its
  occurrence/degree theorem. occurrenceFunctionsEquiv is a genuine
  bijection from functions of specified occurrence count to the
  actual chosen marked positions and a function assigning non-root
  labels to their complement. Its cardinality is the binomial
  factor times the remaining label choices. rootSetFiber_prufer_total
  thus proves the total by Prüfer, independently of the prior
  Lagrange count. The root degree equals the actual neighbor set
  size, not an asserted abstract degree.
* fixedRootForest_exact_division and fixedRootForest_formula
  establish the exact natural number division and the textbook's
  rational closed form without an integrality assumption. The
  nonempty root hypothesis ensures n>0 and the binomial divisor
  nonzero; no hidden cycle/forest assumption is added.
* fixedRootForest_all_roots_empty proves the graph is genuinely
  edge-free when every vertex is a root, and the cardinality is
  one. For n=k=1, the actual added tree has its single edge and
  empty Prüfer word.

All source spans are verified from the committed revision; no
additional numbered object is claimed. Lean pinned 4.29.1 and Mathlib
5e932f97; narrowly scoped independent anchor capture/build,
standard-axiom replay, and canonical warning-as-error compilation.

# Chapter 9 Exercise 9.3: true edge events on uniform labelled trees

One complete paired exercise at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 9 lines
92–96; paired answer in SOLUTIONS.md lines 685–689. The true
forest completion theorem and Cayley count are reused, not
counted again.

The finite uniform probability of a genuine graph event is its
actual subtype cardinality divided by the actual cardinality
of the complete labelled-tree space. treeEdgeEvent is actual
Adj; for one edge or two distinct edges the event subtype is
strictly equivalent to the corresponding true ForestCompletion
via edge_le_iff and sup_le_iff.

A reusable representative lemma establishes actual reachable
equivalence by a genuine Walk induction and the actual paths
to the representatives. The fibers are exactly the true
ConnectedComponent supports (real subtype cardinalities). For a
specified finite set of nontrivial representative labels, they
are fixed by the representative map, inject into actual component
labels, and outside these representatives each fiber is a
singleton. This yields the actual product of component sizes
via finite product over the image and singleton factors.

* One genuine edge ab: r(b)=a, otherwise identity. Actual single
  nontrivial component {a,b} has size 2; all other supports
  singleton. Acyclic, genuine edge set cardinality 1, hence
  n−1 actual components; real completion count 2 n^(n−3).
* Disjoint edges ab and cd: all four labels distinct, representatives
  b→a, d→c. Exactly the actual supports {a,b},{c,d} each size 2,
  others singleton. Addition of the cross-component edge preserves
  genuine acyclicity. Actual two distinct Sym2 edges, c=n−2,
  gives real completion count 4 n^(n−4).
* Adjacent edges ab and bc: three distinct labels, b,c→a by actual
  edge paths. Only actual nontrivial support {a,b,c}, size 3, rest
  singleton. Genuine forest and actual two edge count give c=n−2,
  and completion count 3 n^(n−4). Any orientation of two edges
  sharing a single vertex can be written in this form since actual
  adjacency is symmetric.

The proved completion theorem and Cayley denominator n^(n−2)
give the exact probabilities in ℚ (positive n, n≥4): 2/n,
4/n², 3/n². The disjoint joint probability equals the product of
its two marginals. The shared-endpoint joint probability is
strictly lower than the marginal product, proving nonindependence.
No independence or uniform component-size assumption is introduced.

Exact source and matching paired problem solution; version-pinned
Lean 4.29.1 / Mathlib 5e932f97, scoped independent build and axiom
replay, canonical strict compilation and source hash verification.

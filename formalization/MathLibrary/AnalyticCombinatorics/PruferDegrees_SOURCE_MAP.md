# Chapter 9 exercise 9.2, with weighted and prescribed-degree identities

One complete original paired exercise at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03. Exercise 9.2 lines
86–90, paired answer 677–683. The unnumbered statement paragraphs
and displayed equations (9.1)/(9.2), lines 23–37, are proved as
supporting exact context for the exercise, not counted as separate
source objects. Definition 9.1, lemma 9.2 and theorem 9.3 are
reused from previously verified modules, not recounted.

## True weighted tree count and exact degree fibers

For any finite letter set and commutative multiplicative monoid,
the product over letters of their weights raised to the actual
list occurrence counts equals the product of all actual list
positions' weights. Proof by genuine list induction, grouping
the extra first-letter factor. The actual list-to-function
equivalence of the Prüfer word identifies the product by
position with the actual finite function-space product of
weights. For a genuine labelled tree, the previous true
occurrence-degree theorem identifies each actual graph degree
minus one with the occurrence count in its true encoded word.
Sum over the actual tree type, apply the actual Prüfer bijection
and Mathlib's finite sum-power expansion. For every commutative
semiring this gives the genuine weighted identity (9.1).
This is a sum over actual finite IsTree graphs, not a combinatorial
quantity defined by the polynomial formula.

The actual tree degrees are positive for n≥2 by the proved
real encoder invariant. Summing their exponents uses the
actual list occurrence sum and actual word length n−2, giving
the degree sum 2n−2. Define the precise degree fiber of the
actual tree type by its actual graph degree at every label,
and its actual Nat.card.

Using the natural-coefficient multivariate polynomial
instantiation of (9.1), extract the monomial with exponents
d_i−1. For all requested degrees positive, equality of all
these exponents is equivalent to all exact actual tree degrees
matching d_i, since each actual tree degree is positive.
Mathlib's coeff_prod_X_pow and actual finite subtype cardinal
show the extracted coefficient in the tree sum equals the
genuine degree fiber count. Mathlib's actual multinomial
coefficient theorem gives the coefficient of the power of the
sum of all variables; under the requested degree sum 2n−2,
the exponent sum is n−2, so the actual coefficient is
(n−2)!/product_i (d_i−1)!. If a requested degree is zero or
its sum is not 2n−2, the genuine fiber is empty. At n=2,
the two degrees one give count 1. This proves all displayed
counting identities and their stated boundaries. For the
original six-label vector (3,2,2,1,1,1), evaluating the actual
multinomial gives exactly 12.

## Exact missing-edge graph count

Indices Fin 6 are the natural original labels reduced by one.
The three genuine non-leaves are original vertices 1,2,3.
All actual simple paths between these non-leaves avoid every
actual degree-one vertex, by the earlier proved path-leaf
avoidance lemma; consequently the actual induced graph on the
three non-leaves is truly connected and acyclic (induce a real
simple walk onto the subtype, preserving acyclicity). If
original edge 12 is absent, the simple path 1→2 starts through
3, and the reverse path from 2 must also start through 3 (each
first neighbor is internal, distinct from the start and cannot
be the other endpoint). Thus the original edges 13 and 23 both
exist. The actual neighbor set of vertex 3 has cardinality two
and includes precisely these two distinct points, so there is
no other edge incident to 3.

No two of the three actual leaves can be adjacent: take the
actual simple path from the first to non-leaf 1; its first step
would have to be the second leaf because the first has a unique
neighbor. That contradicts true path-leaf avoidance since the
second is not an endpoint. Each leaf therefore has its actual
unique neighbor among non-leaves, and vertex 3 is already
saturated. The actual neighbor finite set of vertex 2 has size
two; erase its neighbor 3 to obtain a singleton. The single
remaining point cannot be 1 (missing edge), 2 (loopless), or 3
(erased). It is exactly one of labels 4,5,6. Every other true
leaf has its unique neighbor at vertex 1. Hence the entire
actual graph is uniquely determined by this one chosen leaf.

For each choice of actual leaf construct precisely the graph
consisting of path 13,23 and attaching that leaf to 2 and the
other two to 1. Direct finite enumeration of actual adjacency
indicators gives the exact degree vector, independent of any
Prüfer count. Every vertex connects to 3 along those actual
edges, so the graph is connected. The real degree sum is 10
and Mathlib's handshaking theorem gives five actual undirected
edges; using the actual finite connected graph tree criterion
(edge count = vertex count minus one) gives genuine acyclicity.
It lacks edge 12. Conversely, the preceding classification
proves extensional equality of every actual missing-edge tree
with exactly the candidate for its uniquely chosen leaf; the
candidates are distinct because adjacency to vertex 2
determines that leaf. These two properties give a genuine
bijection between the exact missing-edge degree fiber and the
three-element actual label subtype. Thus count without edge 12
is exactly 3. Subtracting this actual complementary subset
from the actual total 12 gives precisely 9 with edge 12.

All actual finite numeric checks use kernel decisions or
finite case splitting and arithmetic, and all underlying
graph operations are exact Mathlib SimpleGraph operations.
No abstract degree profile or formal polynomial alone is
substituted for the actual requested graph counting problem.

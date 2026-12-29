# Chapter 9 lemma 9.2: genuine Prüfer encoder and occurrence-degree theorem

One complete original lemma 9.2, lines 11–13 of chapter 9 at fixed
revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Uses definition
9.1 lines 7–9 as the actual algorithm specification. The decoder
and theorem 9.3 are not claimed in this batch.

## Exact active graph model

The original fixed finite label type has a linear order. The actual
active labels are a Finset s; the ambient SimpleGraph is acyclic,
every edge has both endpoints active, and every two active labels
are genuinely reachable. Inactive labels are isolated, never counted
as active. For nonempty s the actual induced graph on the active
subtype is a true tree: any actual walk from an active point
contains only active points, so reachability transfers to the
induced subtype, and acyclicity is inherited. For univ the
representation is definitionally equivalent to actual LabelledTree.
The degree is the cardinality of actual neighbors, proven equal
to Mathlib SimpleGraph.degree. For any active label the actual
neighbors in the induced graph are in bijection with the ambient
neighbors, since all original edges have active endpoints.

For at least two active labels, Mathlib's actual nontrivial-tree
leaf theorem on the induced graph gives a degree-one vertex.
The real leaf set consists of actual active degree-one labels.
Finset.min' gives exactly the least such label (membership, degree
one and minimality proved). Degree one is equivalent to existence
of a unique actual adjacent vertex, so the encoder's recorded
neighbor is this actual unique vertex.

## True edge deletion and recursive algorithm

When deleting a leaf r, remove exactly its incidence edges
(SimpleGraph.deleteIncidenceSet) and erase r from the true active
label set. Acyclicity is inherited, and all retained edges have
active endpoints. If two other labels had a simple path containing
r, the unique degree-one neighbor of r would need to be visited
both before and after r, repeating a vertex in the true simple
path. This is impossible, proven inductively on actual walks.
Hence the true simple paths between remaining labels avoid r
and become true walks after deletion. Therefore the residual
active graph again satisfies the actual tree specification.

For a remaining vertex v≠r, its real neighbor finset in the
residual graph is exactly its original neighbor set with r
erased. Membership of r in that neighbor set holds iff v is
the unique neighbor of r. Actual card_erase_add_one or unchanged
erase proves degree_original(v) = degree_residual(v) +
the indicator of v being the recorded vertex; no other degree
is reduced. In an actual active tree on exactly two labels,
connectedness and no loops imply each label's unique neighbor
is the other; both degrees are exactly one.

The actual recursive encoder returns [] when there are exactly
two active labels. Otherwise it records the unique neighbor of
the real minimum leaf, deletes that leaf and recurses on
the remaining true tree. The active set card decreases exactly
one and remains at least two, giving well-founded termination.

## Exact invariant including the residual tree

Prove by the same well-founded recursion that the actual output
length is card(s)−2, every recorded label belongs to s, and
for each active v, its actual degree equals 1 plus the List.count
of v in the actual code. In the two-label base case the code
is empty and both real degrees are one. In the inductive step
the removed leaf cannot appear in the remaining code, which
uses only remaining labels, and it differs from the recorded
neighbor, hence has zero occurrences, exactly matching degree 1.
Every other active label has the inherited degree/occurrence
identity on the real residual tree, and exactly the recorded
neighbor contributes one additional occurrence and an extra
original edge. Thus all active vertices satisfy the precise
original statement. Consequently actual degree one iff the
vertex is absent from its current remaining code, as required
for every remaining tree in the textbook lemma.

On the whole natural label set Fin n (order-preserving
reindexing of [n] by one), apply the real univ-tree equivalence.
The actual encoder has length n−2, and its occurrence count
at every label equals the exact Mathlib graph degree minus one;
degree one iff absent. There is no extra theorem about decoding,
and no use of the Cayley count to replace the encoding.

# Chapter 8 exercise 8.5: actual path-cut bijection and the pointed-tree EGF

One complete original paired exercise at fixed revision
37c3c1b29ead8fc126872ee508b73188422f7a03. Exercise 8.5 lines
113–117, answer lines 652–658. The previous actual tree and
forest constructions and the differentiated equation are reused.

## Actual path cutting

Objects are actual simple connected acyclic graphs (Mathlib IsTree)
on the exact labels, with a chosen root and an independently chosen
vertex; the two may coincide. The actual unique simple walk between
them is selected using Mathlib's tree theorem, with its true IsPath
proof. Define the forest by deleting exactly the actual path edge list
(SimpleGraph.deleteEdges), retaining all labels. It is acyclic by
graph inclusion.

For two support vertices of a simple path there is a true simple path
whose edges belong to the original path. The proof is by walk
induction, using actual takeUntil, reversal and tail. If distinct
support vertices remained reachable after deleting those edges, a
simple path in the residual graph mapped back would compete with
this true subpath. The original graph's uniqueness theorem identifies
the two paths. A path between distinct vertices has a nonempty edge
list; any of its edges would then belong to the deleted set and
the residual graph simultaneously, a contradiction.

Every vertex has a walk toward the initial endpoint. Induct on that
walk: if the first edge is deleted, its starting vertex is itself on
the selected path; otherwise it is a residual edge and the induction
hypothesis gives a reachable path vertex. Hence each actual
connected component contains a path vertex, and the preceding
uniqueness gives exactly one. Mark the path support as the chosen
root set. The true forest has exactly those roots; the path's actual
support list is nonempty, has no repeated entries, and enumerates
all its chosen roots. The already verified equivalence between
rooted forests and partitioned rooted trees identifies these
components with actual rooted labeled trees. The list orders their
one-to-one chosen roots, hence is the actual nonempty ordered
rooted-tree sequence. When the endpoints coincide, the true unique
path is nil; its support is the singleton root.

## Rebuilding and inverse maps

Starting from any real rooted forest and nonempty duplicate-free
list enumerating exactly its chosen roots, join exactly the
consecutive root pairs (the symmetric-edge list is zipWith of the
list and its tail). All roots belong to different original
components. Induct over the list, inserting the edge from the first
root to the already joined tail. No tail root is originally in the
first root's component. Every current edge preserves membership of
that original component: an original forest edge does so by
reachability, and a tail joining edge has both endpoints outside
it. Consequently the inserted edge crosses unreachable components;
Mathlib's genuine edge-insertion theorem preserves acyclicity.
The actual added edges carry a walk whose support is exactly the
ordered root list, proven by explicit walk construction. All labels
connect to their chosen root using original components, and these
roots connect to one another along the added walk; connectedness
and acyclicity give an actual tree. Choose the list head as root and
last as the extra vertex. The constructed walk has no repeated
support vertices, so it must be their actual unique path.

Cutting a rebuilt graph deletes precisely the actual added edge
list, because a walk's edge list equals the zip of its support list
and tail. An original forest edge cannot also be a joining edge,
since its two endpoints would then be distinct roots in the same
component. Thus the real original graph and chosen roots are
restored, and the path support restores its exact original ordering.
Conversely, cutting a tree and joining these adjacent path vertices
restores every deleted actual edge and every uncut edge, and
the head and last of the path restore the initial two marked
vertices. Both inverse identities hold for the actual data.

## Counting and formal generating functions

A length-k duplicate-free root list is in actual bijection with
an equivalence from Fin k to the genuine chosen-root set:
List.ofFn and List.get are mutually inverse enumerations, with
actual injectivity/surjectivity from nodup and full membership.
The actual root count equals the true component count by the
preceding component equivalence. The length-k sequence (k>0)
is therefore in genuine bijection with a k-component rooted
forest together with a numbering of its roots, each having
exactly k! orders. The existing verified actual ordered/unordered
decorated-block counting result now gives the real ordered block
count; the genuine sequence EGF term for fixed k is T^k.

The actual length is positive and at most the number of labels
because the list is duplicate-free. The actual sequence type is
the dependent sum of those positive length fibers, hence its
cardinality is their finite sum. The true formal substitution of
the geometric outer series (coefficient one at every index) into
T, together with the vanishing coefficients for powers of T above
degree n, gives 1+the actual nonempty sequence EGF. This is
the formal inverse of 1−T by substitution of the genuine
geometric identity, using its nonzero constant coefficient.
Separately, the path-cut equivalence proves the actual count equals
n times the actual rooted-tree count; coefficientwise formal
differentiation yields X T'. Thus 1+X T' enumerates all sequences
including the empty sequence, with nonempty sequences represented
by the true path-based bijection.

The direct algebraic proof is independent of this combinatorial
count: multiply 1+X T' by 1−T, use the already proved
X(1−T)T'=T, and cancel the nonzero series using the actual
formal inverse. All assertions are over the pinned rational
formal power series, with no analytic convergence assumption.

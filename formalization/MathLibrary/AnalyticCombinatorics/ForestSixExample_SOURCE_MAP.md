# Chapter 9 Example 9.6: six actual labels, two independent counts

One complete worked example at revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 9 line 59.
Reuse theorem 9.5 as context, not counted again.

## Real prescribed forest and the first count

sixPrescribedForest is the exact SimpleGraph with prescribed
edges 01,12,34 on Fin 6 (historical labels reduced by one).
The actual edgeSet equals the three specified unordered edges,
and the actual graph is acyclic. The representative function
maps 1,2 to 0, 4 to 3, and leaves the rest fixed. Every genuine
edge preserves the representative, and each original vertex
has an actual path to its representative. Thus actual connected
component membership is exactly equality of representative
values. Consequently the three actual component supports have
sizes 3,2,1, the corresponding component labels are distinct
and exhaust the actual ConnectedComponent type, and their
product is 6. Applying the previously verified true forest
completion counting theorem gives the actual count 36.

## Independent center count

The second method does not use (9.1), either directly or by
a disguised weighted counting proof. For a three-element
label set and specified center i, the erased universe consists
of exactly two other labels. The actual star on i and these
two points is genuinely connected and acyclic, with actual
neighbor set the full complement of i, degree two. Any actual
tree with i degree two has this exact neighbor set (subset
and same cardinal), hence contains the two star edges. Both
graphs are actual trees, so tree minimality proves equality.
The specified-center actual tree fiber therefore has cardinal
one. In any actual three-point tree, the actual degree sum
is 4 (two real edges and handshake), every degree is positive
and ≤2, hence exactly one vertex has degree two and the other
two have degree one.

For a fixed actual center component i, the actual completion
event is the graph subtype whose real quotient tree has
degree two at i. The previously verified genuine quotient and
endpoint choice bijection specializes to the actual center
fiber with all actual endpoint functions. Its unique quotient
tree allows independent actual endpoint choices of size
∏ s_j^degree(j) = 6 s_i, as the center degree is two and all
other degrees one. Thus the three actual center event sizes
are respectively 18, 12, and 6. Every actual completion has
a unique quotient-tree center. A true sigma equivalence
partitions the entire actual completion fiber into these
three actual events, giving 18+12+6=36 independently.

All original statements and both explicit calculation routes
are aligned. Lean 4.29.1 / Mathlib 5e932f97 pinned, independent
source anchors and kernel build, strict axiom replay and
canonical warning-as-error compilation.

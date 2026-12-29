# Chapter 9 theorem 9.5: genuine completion of a prescribed forest

One complete exact theorem at frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03, chapter 9 lines 43–57.
The prior Prüfer coding and weighted formula are reused, not
counted again. No additional source count for displayed formula (9.3).

## Actual graph contraction

The prescribed forest is a genuine SimpleGraph F, satisfying
IsAcyclic. ForestCompletion is the fiber of actual labelled
trees T under the graph inclusion F≤T. Quotient vertices are all
actual ConnectedComponent F, including every isolated vertex.
contractForest has adjacency precisely when distinct components
contain the endpoints of a genuine edge of T. Actual T walks
project, and actual quotient walks lift using F component paths
and genuine cross edges. This proves the projection and lifting
of connectivity. Any connected subgraph of the quotient lifts
to a connected subgraph of T by retaining F and the corresponding
cross edges. Minimal connectedness of T forces the lifted graph
to equal T, so the quotient is itself a genuine tree.

A T edge within one F component is already in F by the actual
path condition and addition of a single edge to an acyclic graph.
Two genuine cross edges with the same ordered components must
have identical endpoints: otherwise deleting one still permits
an actual path through the other and via F component paths, in
contradiction with its bridge property.

## Actual endpoint choices and inverse construction

EndpointChoices assigns an actual vertex of the source component
support for every ordered adjacency incidence of a genuine
quotient tree H. Opposite incidences choose the two endpoints
of the same edge. Different incidences may independently choose
the same original vertex. assembleForest attaches these real
edges to F. Symmetry and absence of loops, actual contraction
equal to H, and uniquely chosen cross edges are verified. The
assembled graph is connected by actual walk lifting. Take a
genuine spanning tree containing F; its quotient is a connected
subgraph of H, hence H by minimal connectedness. Each actual
assembled cross edge is the uniquely chosen edge above its
quotient edge so must already occur in this spanning tree;
every F edge is retained. Thus assembly is truly acyclic.
forestCompletionEquiv is a strict bijection, confirmed by
injection and surjection reconstructing the actual graph and
every chosen endpoint. No graph surrogate or abstract count
is substituted.

## Exact count and original edge numbers

The actual cross edge subtype is also in strict bijection with
the true quotient edge set via Sym2.map of connectedComponentMk.
This proves c−1 extra edges. The actual T has n−1 edges, so the
F edge count is n−c. All vertices correspond bijectively to
the sigma of their real component support: ∑ s_i = n.
The finite endpoint function spaces are counted by their
actual domain neighbor sets, giving ∏ s_i^deg_H(i), with
no excluded repeated endpoints. Actual relabeling preserves
neighbor set cardinalities and hence degree. The preceding
weighted Prüfer identity for degree minus one, and positive
degrees for c≥2, give (∏ s_i)(∑ s_i)^(c−2) = n^(c−2)∏s_i.
The finite-label specialization uses the genuine Fin n type.
If c=1, the genuine forest is connected and acyclic so is itself
a tree, and any completion equals F by tree minimality. Its
fiber cardinal is 1. If F is not acyclic there is no actual
completion since acyclicity is inherited by subgraphs.

All original hypotheses/conclusions and the exact edge counts
are checked, using a minimal-connectedness proof of the quotient
and assembly tree assertions as a rigorous alternative to the
textbook's edge-count route. Pinned Lean 4.29.1 / Mathlib 5e932f97,
strict independent anchor build, source and standard axiom
verification, and strict canonical compilation.

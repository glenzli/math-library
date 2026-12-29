# Chapter 9 theorem 9.3: actual Prüfer decoding and inverse bijection

One complete original theorem, lines 15–19, frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03. Earlier definition 9.1
and lemma 9.2 are the algorithm and true occurrence-degree invariant,
already validated; they are not counted again.

## Actual inverse graph construction

The active representation is the earlier PruferTreeOn s: the graph
is a real acyclic SimpleGraph, all its edges have active endpoints,
and any two active labels are reachable. There are exactly two
active labels at the empty-word base case. pruferPairGraph connects
precisely the two distinct active vertices, and with card(s)=2 this
graph is exactly the singleton undirected edge. It is a true active
tree: adding its edge to the empty graph preserves acyclicity and
the two active labels are connected. The pair graph is the unique
active tree on these two labels: connectedness gives an adjacent
neighbor, which must be the other active label.

If r is active and w belongs to s.erase r, and t is a genuine
tree on s.erase r, add precisely the actual symmetric edge {r,w}.
Previously r was isolated, since all t edges have active endpoints.
The new edge therefore connects previously unreachable vertices,
so Mathlib's actual edge-insertion theorem gives acyclicity.
Every original active vertex is reachable from w, and r is now
reachable by the new edge; hence the genuine rebuilt tree is
connected on all active labels. The exact adjacency predicate
is the original adjacency or the new edge in either direction.
The new vertex is a genuine unique-neighbor leaf; its degree is
one, and its actual unique neighbor is w. Deleting that leaf's
actual incidence edges recovers the exact original graph. For
any other label v, use the established real leaf-deletion degree
formula to get degree increment one precisely when v=w.
Conversely, if a true tree has a degree-one leaf, deleting it
and readding the actual edge to its unique neighbor restores all
actual edges. Both graph equalities proved extensionally.

## Exact decoder

For an actual finite list p of active labels, with active-card
equal to p.length+2, the absent active-label set is exactly
s.filter (fun v => v not in p). This set is nonempty:
otherwise s would be included in p.toFinset, whose card is at
most p.length, contradicting the actual size difference 2.
The least absent label is precisely Finset.min', whose
membership, absence and minimality are proved. For a nonempty
word w::q, the first letter w differs from this selected r and
both it and each remaining letter lie in s.erase r. Erasing r
reduces the actual cardinal by one, so the new active cardinal
is q.length+2. Hence the actual recursive decoder has invariant
word labels active and precisely two extra active labels, on
a decreasing word. At the empty word it returns the true
two-label tree; otherwise it recursively decodes the exact
tail, then attaches the removed r to w by the actual new edge.
This produces exactly the set of edges prescribed by the
forward textbook decode procedure, with graph validity proved
in the inverse construction.

Induction on the current word shows at every stage that every
active label has degree 1 plus its occurrences in that word:
in the two-label case there is one actual edge and empty word.
The newly attached r is absent from the entire current word
and now degree one; the first letter w has previous degree
plus one, while all other remaining degrees are unchanged.
This establishes the actual reconstructed-tree condition
required for decode-then-encode.

## Strict inverse identities, no Cayley assumed

Induct on the word. The decoded tree has exactly those
degree-one leaves absent from the current word. The least leaf
is therefore the chosen least absent label r, and its true
unique neighbor is w. The earlier encoder's genuine recursive
step now records w and deletes r. The real delete/add identity
recovers the exact recursively decoded residual graph.
Induction reencodes it to q, yielding precisely w::q.

For the other direction, first prove the genuine encoder injective
by induction on active-card (not from the number of trees).
If two encoded words agree, the real degree-occurrence lemma
forces equal degrees on all active labels and hence identical
actual leaf sets. Their minimum leaf r is the same. Equality of
the actual first letters forces equal true unique neighbors and
equality of their actual residual codes. Recursion yields equal
actual residual graphs; true delete-and-readd reconstructs both
whole graphs, so they are equal. The two-label base is the
actual unique pair tree. Applying this injectivity to the
already proved encode-decode identity gives decode-encode
as equality of the original full graph.

On the ordered labels Fin n (order-isomorphic to [n]) and n≥2,
use the earlier actual univ-tree equivalence. The list of actual
labels with length n−2 is in true bijection with functions
Fin (n−2) → Fin n using List.get and List.ofFn, with exact
inverse cardinality. Thus actual textbook encoding forms an
Equiv with the exact original word space, and its inverse is
the actual decoder. For n=2 the word list is empty and the
base graph is the unique edge. As a corollary, the true finite
cardinality is n^(n−2) by the standard function-space cardinal,
without using the earlier Cayley proof as a counting shortcut.

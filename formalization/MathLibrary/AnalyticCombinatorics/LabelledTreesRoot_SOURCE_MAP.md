# Chapter 8 theorem 8.4: actual labelled trees and Cayley's formula

One complete original theorem, chapter 8 lines 70–77, at frozen
revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Also checks its
preceding genuine root deletion description (58–68) and following
unrooted-tree/forest generating-function identities (79–83).
No other exercise is counted here.

## Actual labelled graphs and root decomposition

A labelled tree is the subtype of actual Mathlib SimpleGraph on the
given label type with IsTree (connected and acyclic); a rooted one is
a tree plus an actual vertex. Their cardinality is finite, as the
underlying graph types and vertex types are finite.

For a fixed root r, delete it by inducing on the actual subtype
of vertices unequal to r. Each real connected component is an induced
connected acyclic graph. A unique simple path from r to a component
vertex starts at a neighbor of r and its tail avoids r; actual Walk.induce
shows this neighbor belongs to the component. If two distinct neighbors
were in the same component, the actual simple path inside that component
mapped back and prefixed with the edge from r would compete with the
singleton path from r to the second neighbor. Mathlib's true unique-path
theorem and taking the first-next vertex prove they are the same.

Conversely, an actual forest with one chosen root per actual connected
component gives the graph consisting of the embedded forest edges
and edges from the fixed root to the chosen vertices. Isolated-root
embedding preserves acyclicity by inducing any purported cycle back to
the forest. For each added root edge, the new component has no previous
chosen vertex; all edges in the current graph preserve membership of that
component. Every walk preserves it, so the root is not reachable to the
new chosen vertex. Mathlib's genuine cross-component edge insertion
preserves acyclicity. Induction over the finite root set proves the whole
graph acyclic; each vertex connects to r via its component's chosen
vertex, proving connected. The actual induced graph after deleting r
and actual neighbor set recover the input forest and root set. Conversely
for an actual tree, reattaching precisely the neighbors reconstructs
all its edges. These are actual inverse maps, not merely an equality of counts.

## True unordered block structure and EGF

A forest's actual connected-component relation is its reachable setoid;
Mathlib Finpartition.ofSetoid gives the finite partition on the actual
labels. For any such nonempty block partition equipped with a rooted
tree on each block, form the graph whose adjacencies are exactly
within-block tree edges, with chosen root set the images of the actual
block roots. Every walk stays in its block and each block is connected;
thus the actual connected components are precisely the blocks. Any
cycle would lie in one induced block tree, contradicting acyclicity.
Roots are one per component. The assembly map is bijective: from the
actual forest recover the actual partition, induced trees, and unique
selected roots; both graph and root set are exactly restored, and equality
of assembled forests determines each of the block decorations.

Actual rooted trees form a finite labelled class: the graph is relabelled
by comap along the inverse bijection, root by the original bijection,
and identity and composition laws are proved. The root-deletion and
forest/partition equivalences plus the singleton outer structure give
the count of trees with a prescribed root on n+1 labels as the already
proved actual composite count on n labels. The remaining label type has
cardinality n by the actual Fin.succAbove equivalence. By the genuine
product cardinality, choosing a root multiplies each unrooted tree's
count by n. The fixed-component-set exponential formula and exact
factorial algebra thus yield the actual T=X exp(T). No putative count
is stipulated, and empty label sets have no tree or rooted tree.

Applying the previously fully proved general rational formal Lagrange
inversion for k=1 to this actual equation, and Mathlib's formal
exponential power/rescale identity, gives coeff_n T=n^(n−1)/n!.
Cancel the nonzero factorial to prove the actual finite cardinal
n^(n−1), then divide out the actual n possible roots to prove real
unrooted count n^(n−2) for n≥2. Both counts are 1 at n=1.

The following actual unrooted EGF U and actual fixed-k forest EGF are
also checked. Choosing an actual root gives X U'=T. Differentiate
the true equation T=X exp(T) via the genuine formal derivative and
chain rule, giving X (1−T)T'=T. Cancel X and compare both derivatives
and zero constant terms to deduce U=T−T²/2. For a forest, the chosen
root set is in actual bijection with the connected components;
for decorated partitions their root count equals the actual number of
blocks. Consequently the true k-component forest fiber is equivalent
to the previously checked actual unordered k-block decorated partition,
with formal EGF T^k/k! for all k. Neither empty forests nor k=0 require
division by a positive label count.

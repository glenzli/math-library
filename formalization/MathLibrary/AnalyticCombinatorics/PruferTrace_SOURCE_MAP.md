# Chapter 9 example 9.4 and exercise 9.1: actual forward and inverse Prüfer traces

Two original objects at revision 37c3c1b29ead8fc126872ee508b73188422f7a03.
Example 9.4 line 21; exercise 9.1 lines 80–84 and paired answer
662–675. Earlier genuine encoder, decoder and inverse theorem reused.

## Genuine trace objects

A trace contains the actual ordered list of removed-label /
recorded-neighbor pairs plus the final active label set. The
actual forward trace recursively selects the true minimum leaf
and unique adjacent neighbor, deletes the leaf's true incidence
edges and removes its active label; at two labels the trace is
empty and retains the true final pair. Its second coordinates
recover the actual encoder's word, proven by well-founded
induction, not stipulated. The actual decoder trace recursively
selects the least active label absent from the current word
and pairs it with the first letter; the remaining active
state and remaining word are the previously checked true decoder
parameters. At the empty word it records the final two labels.

For every valid word, the entire actual forward trace of its
decoded graph equals the actual decoder trace: use the proven
degree invariant to identify its real least leaf with the true
least absent label, and the actual unique neighbor and real
leaf deletion recover the same recursively decoded residual
tree. This is an equality of ordered step pairs and final
active labels, stronger than equality of words alone.
The graph obtained from a decoder trace by joining the final
pair and all its recorded edges is exactly the genuine decoded
graph; this is proven by induction on the true word using
the exact graph addition of the new undirected edge.

The finite certificate pruferRemovalCert verifies every proposed
step: selected label is actually active, absent from the current
word and least among all such active labels. The next step uses
the true set erase and the true tail. With the general validated
word invariant this certificate proves the actual decoder trace
equals the zip of those removal labels and recorded letters,
with final set exactly the original active labels minus removed
ones. The actual forward trace then agrees. No trace is
assumed from the textbook: each proposed finite certificate
is checked in Lean, and separately the corresponding actual
graph is proven extensionally equal to exactly the textbook
edge set. The labels Fin n have offset -1 from [n], preserving
natural order.

## Example 9.4

For the four-label path, the explicit finite removal certificate
for the word (2,3) gives removed vertices 1,2. The actual forward
and decoder traces both give ordered pairs (1,2),(2,3), final
set {3,4}. Their trace graph is proven equal to exactly the
three actual undirected edges 12,23,34. The actual encoder word
is (2,3). For the word (2,2), the finite removal certificate
gives removed 1,3, recorded pairs (1,2),(3,2), final {2,4};
the actual graph has exactly edges 12,23,24. By the actual
decoder degree theorem and kernel evaluation of counts, label
2 has degree 3, other labels degree 1; an independent direct
count of actual adjacencies using the explicit edge set gives
the same degrees. The actual star code is (2,2), and the two
actual trees are distinct by their different actual codes.

## Exercise 9.1

For six labels, the word (2,2,4,4) and claimed removal order
1,3,2,5 have a verified actual finite certificate: each step
proves membership in the current active set, absence from the
current word, and minimality among every active label not
present in it. The actual forward and decoder traces both
have ordered pairs (1,2),(3,2),(2,4),(5,4), final {4,6}.
The four current suffixes and removal states follow from the
recursive certificate; each true edge is oriented only for
the trace, and the actual graph is undirected. Joining those
edges and the final edge 46 is proven to give exactly the
original specified graph 12,23,24,45,46. The genuine encoder
word is (2,2,4,4). The actual degree theorem makes vertices 2
and 4 degree 3, all others degree 1 by true List.count
calculation. Independently, the explicit original edge set
proven equal to the graph gives actual adjacency membership;
enumerating the true six neighbors and summing their membership
indicators gives the same degree value for every label.
All exact ordered steps, both directions, true edges and every
degree match the original exercise and complete answer.

All finite small certificate checks use standard kernel decisions
or explicit finite case splitting; no native_decide or additional
axioms.

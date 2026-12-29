# Genuine set partitions, Mathlib Stirling numbers, and Bell formal series

One complete source proposition 6.5, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

The single-block labelled class is the actual subsingleton type
PLift(Nonempty α), with structure equivalences transported along
actual label bijections and coherent identity and composition.
Its actual cardinality is zero for empty labels and one for all
nonempty labels, giving the genuine formal series exp−1.

The count S(n,k) is defined independently as the cardinality of the
actual Mathlib Finpartition with exactly k parts. The genuine
equivalence with previously verified unordered decorated blocks
forgets only the unique local shape on each actual nonempty block.
The inverse recovers that shape from nonemptiness while preserving
every actual block. The fixed-k exponential formula gives
the exact true EGF (exp−1)^k/k!. Label-name independence for
arbitrary finite label subsets is proved using the genuine
count-invariance theorem. Zero blocks give one partition only
for zero labels; more blocks than labels is impossible. The
negative-k convention is explicit as an integer-index extension
and agrees with the original count on natural indices.

For the recurrence, the proof here uses an independent rigorous
formal-power-series argument, rather than the manuscript's
combinatorial explanation by the position of the new label.
It differentiates the already proved genuine EGF, using Mathlib's
formal derivative of exp and powers and the exact positive-factorial
identity to get G'_(k+1) = (k+1) G_(k+1) + G_k. Comparing coefficients
gives the exact stated recurrence on the true partition counts.
Together with the actual boundaries, this proves equality of the
real counting sequence with the existing Mathlib Nat.stirlingSecond,
whose recurrence is defined in Mathlib.Combinatorics.Enumerative.Stirling.
No parallel special-function recurrence is introduced; the general
recurrence is finally replayed via Mathlib's theorem, and the
genuine EGF is transferred to the standard Stirling sequence.

For Bell numbers the unrestricted count is the actual Nat.card
of the entire Finpartition type, not a definition by a sum.
Use the actual composite-structure equivalence with the same
unique nonempty-block class as inner structure and the actual
one-element PUnit class as outer structure on the block set.
The equivalence forgets only those unique decorations, retaining
the actual partition, and proves actual Bell count equals the
sum of all fixed-block counts (and the Mathlib Stirling sum).
The verified actual formal substitution law yields
exp.subst(exp−1), precisely exp(exp(z)−1), and label-name
invariance also holds for the unrestricted real count.

Twenty-five named proof/definition/equivalence declarations
pass the standard three-axiom review. The previous three
labelled-combinatorics dependency modules remain byte-for-byte
unchanged. No unsupported research, no other source objects
counted, no global entry/index/staging/commit/push.

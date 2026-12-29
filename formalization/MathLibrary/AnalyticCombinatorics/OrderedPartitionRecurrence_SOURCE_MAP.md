# Exercise 6.4: two actual ordered-partition recurrences and relative error

One complete paired exercise, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03. The exact source, separate
answer and relevant prior definitions/propositions are independently
hashed in the local index.

The first proof is finite combinatorial counting: use the prior
actual IndexedBlocks.splitEquiv, whose two inverse maps remove
and reinsert the actual first block with its nonempty subset of
labels. Its actual fixed-length cardinal convolution is already
proved by finite subset grouping, not by equating coefficients of
a series. For d_n (the genuine OrderedPartitionsAll Nat.card),
sum this fixed-length recurrence over all allowed actual block
numbers; for n≥1 the zero-block layer is empty. Interchange the
finite sums over first-block label count and remaining block count.
Any layer above the number of remaining labels is strictly empty,
so extending the layer bound does not change the actual d_(n−j).
Each actual nonempty subset supports precisely one first block
and the empty subset supports none; thus the actual sum runs over
1≤j≤n with n.choose j choices for the first block label set.
This yields the exact source recurrence for every n≥1. The
actual empty set gives the unique zero-block partition, d0=1.

The second proof independently starts from the actual count EGF
inverse identity already verified in proposition 6.7, namely
(2−exp) D=1. Rearranging gives D=1+(exp−1)D, with exp−1 the
actual EGF for the unique nonempty-block decoration. Application
of the labelled product coefficient theorem and cancellation of
nonzero factorial reproduces the same recurrence for every n≥1,
without invoking the first proof. From d0=1, the discrete
recurrence computes actual d1=1,d2=3,d3=13,d4=75.

For the final question, rho=log 2<2 and 2<R=sqrt(rho²+4π²)
are proved from Mathlib log x<x−1 for x≠1, and pi>3. Thus the
actual proposition 6.7 shows the true normalized-count absolute
error is O(2^(−n)). The genuine main term m_n=1/(2 rho^(n+1))
is strictly positive. Dividing the all-n absolute C/2^n bound
by m_n and exactly simplifying powers yields the all-n relative
bound (2 rho C)*(rho/2)^n, hence the actual O((rho/2)^n).
Since 0<rho/2<1, this relative error tends to zero. For the
unnormalized d_n, the actual relative error using n!*m_n as
the main term is shown equal term by term to the normalized
relative error, by cancellation of the positive factorial and
nonzero main term; hence the identical asymptotic rate.

21 named declarations, no extra axioms or assumptions, one source
exercise (not the number of declarations); the chapter 6 objects
are now all individually proved. Previous local files remain
immutable. No global entry/index, stage, commit or push.

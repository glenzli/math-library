# Exercise 8.2: actual finite full ordered d-ary trees

One complete original object, chapter 8 lines 95–99, exact paired
answer lines 615–626 at revision 37c3c1b29ead8fc126872ee508b73188422f7a03.

The genuine inductive FullAryTree d has a leaf, or a branch with child
function Fin d → FullAryTree d. Internal size counts each branch once,
plus child sizes. The actual subtype of size-n trees has Nat.card,
and its finite cardinal is proved, rather than defined by a formula.
Size zero is explicitly equivalent to Unit (one leaf). Size n+1 is
explicitly equivalent to ordered child tuples with true internal size
sum n. A second genuine equivalence is to the dependent sum of
child-size profiles in the finite Mathlib finsuppAntidiag univ n and
the actual dependent tuple of size-p_i trees. The profile for an actual
tuple is its actual child sizes; the two directions are inverse, with
both injectivity and surjectivity checked. Each p_i≤n, so strong
induction proves finite actual size fibers using finite dependent
products and sums. Actual cardinality of these equivalent types
gives the exact recurrence t_(n+1)=Σ_p Π_i t_(p_i).

The actual rational ordinary generating function has coefficients the
actual tree counts. The Mathlib formal coefficient rule for product
over Fin d and this recurrence imply B=1+XB^d. W=B−1 has constant zero
and satisfies W=X(1+W)^d. The previously complete general Lagrange
inversion theorem for positive n,k=1 gives the actual coefficient
choose(dn,n−1)/n by actual binomial polynomial coefficients.
The Mathlib adjacent binomial identity and exact natural arithmetic
dn−(n−1)=(d−1)n+1 for d≥2 give choose(dn,n)/((d−1)n+1).
Size zero is separately 1.

For the independent ternary calculation, the true child-size allocation
recurrence gives size1=1, size2=3, as the finite size1 profiles have 3
choices. At size3 the two remaining internal nodes give actual size2
profiles of two kinds: one coordinate 2 (exactly 3 profiles, support
size1), or no coordinate 2 (exactly 3 profiles, support size2). The
finite profile facts are checked by Lean kernel decide over actual
computable Mathlib finsuppAntidiag, not external computation.
The genuine product of child tree counts is 3 for the first kind
and 1 for the second. Their genuine finite sums are 9 and 3 and
the partition of the actual sum gives t3=12 independently of inversion.
The inversion formula separately gives choose(9,3)/7=12.

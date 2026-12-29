# Corollary 7.2: full cycle multiplicity profile (including singleton cycles)

One source object, source revision
37c3c1b29ead8fc126872ee508b73188422f7a03. The standard Mathlib
centralizer/conjugacy count is directly reused and *not* reproved.

Mathlib's Equiv.Perm.cycleType excludes fixed points, while the
textbook C_j includes all j≥1. The actual full multiset used here is
σ.partition.parts, the standard integer partition of all original
labels that includes each fixed point as a length-one part. Check
the decomposition by real permutation cycleType and the actual
number of fixed points, the positive-length condition, total mass,
and every nontrivial length count. The finite-support profile is
the true Multiset.toFinsupp vector of the actual full cycle type.
Its weight ∑j*j's multiplicity is exactly the number of original
labels, and the length-zero count vanishes.

The true cardinal is the cardinality of the genuine finite
permutation fiber, filtered by this full multiset (or equivalently
the prescribed finitely supported profile), not a count stipulated
by the desired identity. For a positive-length multiset, the
actual decomposition into the nontrivial filter and repeated ones
is verified, along with its sum, product and the factorial
multiplicity product. If the full mass is n, matching the whole
profile is equivalent to matching the standard nontrivial
cycleType, since remaining labels are exactly the singleton
cycles. Thus the sole central group-theoretic counting step is
Mathlib's Equiv.Perm.card_of_cycleType_mul_eq. Its remaining-label
factorial and the nontrivial length products translate precisely
to the textbook's full denominator including the factor m_1!.
The denominator is positive; the actual natural count is exactly
n! divided by that denominator. If total mass differs from n,
the actual permutation fiber is empty; a requested zero-length
cycle also makes it empty.

For arbitrary finitely supported positive-length counts, the
standard multiset/Finsupp equivalence preserves all counts,
weight and denominator, giving the exact source formula for all
n (including the empty permutation) and the zero-count case.
The normalized rational count is the inverse denominator in the
possible case, zero otherwise, with the inverse denominator
explicitly a product of the individual inverse factors. Also a
genuine single full j-cycle has exactly (j−1)! actual permutations
for all j>0, providing the base count for the subsequent marked
cycle EGF, without counting that separate theorem as proved here.

38 anchored local declarations plus explicit replay of four
directly reused Mathlib declarations. The new source coverage is
the complete all-cycle profile and exact adapter, not the
already existing standard nontrivial cycleType proof. No global
entry/index, stage, commit or push.

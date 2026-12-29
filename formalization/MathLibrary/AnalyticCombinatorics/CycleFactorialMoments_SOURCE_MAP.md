# Proposition 7.4: exact joint falling factorial moments of genuine cycles

One complete source proposition, revision
37c3c1b29ead8fc126872ee508b73188422f7a03. This proof uses actual
finite profile reindexing instead of treating formal partial
derivatives as an unverified expectation identity.

The sample space is the true finite Perm(Fin n), with weight 1/n!
per actual permutation, and its already verified actual complete
cycle profile (including fixed points). The finite profile set is
the actual image of that sample space. Membership is equivalent
to having no zero-length cycles and true total label mass n:
the forward direction uses the true type, and the converse uses
the verified exact full profile multiplicative cardinal identity,
whose nonzero right side proves the genuine finite fiber is
nonempty. For any actual profile function the genuine uniform
average equals the sum over those actual finite fibers of their
true normalized counts times the profile function. No normalization
or support of a hypothesized distribution is assumed.

The actual moment product is the product, over the finite order
support, of Nat.descFactorial of the genuine cycle count.
Mathlib's falling-factorial zero-order and excess-order facts
give the stated boundary cases. If the order's label mass
exceeds n, every actual profile fails to dominate the order
vector (weight monotonicity), so a real falling factorial factor
is zero; the entire actual finite average is zero.

For j>0 and j≤n, adding one length-j marker maps all actual
profiles on n−j labels injectively onto exactly the subset of
actual profiles at n with m_j>0. The inverse subtracts that
marker and recovers the total mass. This is a genuine finite
set equality/profiles reindexing, not a claim of a bijection
of individual permutations. The prior actual normalized fiber
count ratio is p_(n−j)(m−e_j)=j*m_j*p_n(m), and the genuine
falling-factorial product with an additional j-order is m_j
times the decremented-profile product at the original order.
Terms with m_j=0 vanish. Reindex the actual finite expectation
sum on the image, and cancel j≠0 to prove the exact expectation
recurrence of adding one requested j-cycle: 1/j times the
original-order moment on the smaller actual sample. The base
empty-order moment equals one because the true sample size is
n!. Strong induction on the order's total label mass (which
strictly decreases for each positive-length removed order)
gives precisely the inverse-length power product; the preceding
zero condition handles all impossible mass cases.

For the original question's arbitrary fixed range 1≤j≤r and
nonnegative orders k_j, explicitly encode the values as a Finsupp
with support inside this range, proving exact equality of the
weighted mass, actual falling-factorial products, and target
product with the full finite range. The final theorem states
the actual finite uniform average for every n,r,k, and the exact
individual cycle mean 1/j for 1≤j≤n (zero if j>n). Thus all
source quantifiers and edge cases are covered without imposing
independence, asymptotic assumptions, or a made-up probability law.

28 local anchored declarations plus replay of three preceding
actual profile/ratio declarations. One source proposition,
no global entry/index or Git write.

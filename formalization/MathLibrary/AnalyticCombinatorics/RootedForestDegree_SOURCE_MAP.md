# Chapter 8 exercises 8.3 and 8.4: actual rooted forests and root degree

Two original paired exercises at revision 37c3c1b29ead8fc126872ee508b73188422f7a03.
Exercise 8.3 lines 101–105, answer 628–638. Exercise 8.4 lines
107–111, answer 640–650. The preceding actual labelled-tree theorem
is reused, not counted again.

## Exercise 8.4

The counted objects are exactly RootedForestWithK (Fin n) k:
an actual finite acyclic SimpleGraph on n labels with one actual
chosen root per actual connected component, restricted to k
components. The earlier verified equivalence to actual unordered
decorated nonempty blocks yields the actual EGF T^k/k!, not a
definition of the count by this series. Apply the verified general
Lagrange power inversion to the actual equation T=X exp(T).
Mathlib's actual formal exponential power and rescaling identities
give the coefficient of exp(X)^n at n−k. The nonzero factorial
and binomial identities give the exact rational expression
choose(n,k)*(k/n)*n^(n−k) for 1≤k≤n. The adjacent binomial identity
also gives the natural integer form choose(n−1,k−1)*n^(n−k).
Prove k=n>0 gives 1, k>n gives 0 using the actual impossible
partition, and k=0 gives 1 exactly at n=0, otherwise 0.

Independent count of n=4,k=2: use the already verified exact
bijection giving the two possible orders of each actual unordered
decorated pair. The real first-block splitting identity (each first
label block of size s has choose(n,s) choices, each block has the
actual rooted-tree count) gives 2 times the actual forest count
as the finite sum from s=0 to n of choose(n,s)*a_s*a_(n−s).
This step uses only actual combinatorial equivalences and the
Cayley single-tree count, independently of the forest Lagrange
coefficient formula. The empty-block terms vanish; at n=4 the
actual ordered contributions at s=1,2,3 are 36,24,36.
Thus the two orientations of 1+3 give (36+36)/2=36, and the
2+2 case gives 24/2=12. The actual unordered count is 48.
The general Lagrange-derived formula gives 48 independently.

## Exercise 8.3

The root degree fiber consists of an actual rooted labelled tree
and equality of cardinality of its true root-adjacent vertices
to j; by graph irreflexivity these are precisely its children.
The earlier true root-deletion/reconstruction equivalence
restricts to an equivalence to an actual forest with j components
on the type of labels unequal to the chosen root: the actual
component count equals the actual chosen-root set cardinality,
which by construction equals the original root's degree.
The root is not fixed: the actual fiber is a dependent sum over
every possible root r of these actual forests. Fin.succAbove
identifies the residual labels with Fin (n−1). The true
unordered-decorated partition count depends only on label
cardinality; the sigma cardinal gives n times the forest count
on n−1 labels. The actual EGF follows coefficientwise as
X*T^j/j!, including zero empty-tree count. Apply the forest
formula above to obtain n*choose(n−2,j−1)*(n−1)^(n−1−j)
for n≥2 and 1≤j≤n−1. Outside this range the actual count is
zero, and in the range the actual count is strictly positive
by binomial positivity and positive base. The formula gives
240 at n=5,j=2. Independently, after fixing each of the five roots
the actual remaining two-component forest has 48 choices by
the exact first-block counting route, giving 5*48=240.

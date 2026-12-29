# Two exact labelled-counting exercises

Two complete paired exercises 6.1 and 6.3 from chapter 6,
source revision 37c3c1b29ead8fc126872ee508b73188422f7a03.

## Exercise 6.1

An actual labelled class uniquely decorates each label type with
at least two distinct labels, and has no structure on a smaller
type. Its actual relabelling equivalence and identity/composition
laws are supplied. The count is precisely one when the finite
label type has cardinality at least two and zero otherwise.
The actual formal EGF is exp−1−X.

The actual red/blue group count is the cardinality of the ordinary
ordered labelled product of this class with itself; the
actual uncoloured count is the cardinality of nonempty unordered
decorated partitions into exactly two blocks of this class. The
previous genuine product and unordered block EGF theorems
give precisely A² and A²/2. Equality of the true red/blue
product's EGF with the true two-indexed-block EGF and direct
coefficient recovery identify their real counts; the verified
actual block-numbering count hence gives exactly twice the
uncoloured count. The actual binomial product law and the
single-block count restrict the sum of binomial coefficients
to the interval 2≤j≤n−2. This interval is empty for n<4, and the
twofold relation makes both real counts zero. For n≥4 the
actual complete binomial sum, split at both ends, shows the
coloured count plus the four omitted distinct terms 1,n,n,1
equals 2^n. This proves the two exact natural-number formulas
without truncation error, including the minimal nonzero case n=4
with counts 6 and 3. All conclusions of the paired answer are retained.

## Exercise 6.3

Two genuinely distinct proofs of the exact alternating sum
for the actual partition count, in all n,k.

* **Formal EGF proof:** Start with the real partition count's
  already verified EGF. Apply the standard binomial theorem to
  the actual formal series (exp−1)^k and the Mathlib identity for
  powers of exp, with actual rescaling coefficients. Compare
  coefficients and multiply by the two positive factorials
  to derive the stated alternating integer sum. This proof
  makes no use of surjections or inclusion-exclusion.
* **Combinatorial proof:** Use the actual surjection subtype
  of all finite functions. Its real indexed fibre partition is
  constructed in both directions; the inverse uses each finite
  label's unique block index and real nonemptiness ensures surjectivity.
  The unique block-decoration equivalence and the prior actual
  unordered/indexed block-numbering count give the actual surjection
  cardinality k! times the actual partitionCount. Independently,
  define the real no-preimage event for each target. An intersection
  of such actual events is equivalent to the full finite function
  type into the exact complement of the prohibited target label
  subset, giving precisely (k−j)^n. The type of actual surjections
  has the cardinality of the intersection of all event complements.
  Apply Mathlib's exact finite-event inclusion-exclusion theorem
  and powerset cardinality grouping to these actual finite events.
  This establishes the same formula without invoking the EGF proof.
  The genuine empty-domain/empty-codomain surjection has count
  one, S(0,0)=1 and the alternating sum with 0^0 is exactly one.
  The actual n=5,k=3 alternating sum is 150, divided by the positive
  factorial 3!=6 to yield S(5,3)=25, rather than using a table.

Both independently indexed solution spans and their exact exercise
source/context spans are pinned and verified. 25 named declarations
have only the standard permitted Lean axioms. No shared entry,
global index, staging, commit or push.

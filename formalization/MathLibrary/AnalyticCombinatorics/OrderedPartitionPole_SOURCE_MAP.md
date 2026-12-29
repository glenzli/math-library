# Proposition 6.7: actual ordered partitions and analytic pole subtraction

One fully proved source proposition from frozen revision
37c3c1b29ead8fc126872ee508b73188422f7a03. Main source 69–78 and
actual definition/context independently hashed in the index.

OrderedPartitionsAll is the genuine finite dependent sum of
IndexedBlocks on the supplied label subset. Any such actual
partition's number of blocks is at most the number of labels;
the dependent finite index loses no possible actual partitions.
The actual unique nonempty-block decoration gives an equivalence
with bare indexed nonempty partitions. Thus d_n is the actual
Nat.card of this type. Specializing the verified true marked
ordered-block EGF at u=1 by polynomial evaluation proves the
actual EGF satisfies (2−exp)D=1 as a rational formal power series.

The actual analytic Taylor series over complex numbers is defined
via Mathlib iteratedDeriv of the real analytic function's complex
germ at zero, normalized by actual n!. Its multiplicative rule is
proved from the actual iterated derivative Leibniz formula and the
factorial/binomial identity; additive subtraction, constants and
exp are also checked. The genuine reciprocal analytic function
D(z)=1/(2−exp(z)) and denominator have product one near zero.
Thus their actual Taylor series satisfy the same inverse identity
as the actual counted EGF mapped from ℚ to ℂ. Uniqueness using
field/ring arithmetic proves exact Taylor coefficient alignment.
Mathlib Taylor convergence on the ball |z|<log 2 proves the
genuine counted analytic series has sum D there.

The denominator's exact zero set is rho+2πik, k an arbitrary
integer; rho=log 2>0. All have actual derivative −2. The modulus
calculation proves any k≠0 has norm ≥sqrt(rho²+4π²), and k=±1
have exactly that norm, while rho lies strictly within that
circle. Thus there are no other zeros in the open disk. Apply
Mathlib's differentiability of dslope to the actual denominator
at rho. Its quotient Q is differentiable at rho as well as off
rho, equals −2 at rho and the actual divided denominator away
from rho. It is nowhere zero on the full open disk of radius
sqrt(rho²+4π²). Applying the same theorem again yields H, the
desingularized difference quotient of Q at rho. H/(2Q) is
analytic throughout that full open disk, including rho. Direct
algebra proves that away from rho it equals the genuine D minus
the genuine principal part 1/(2(rho−z)), algebraically the source
geometric expression. This establishes actual removable pole
subtraction (not a false claim about the total field division
value at the singularity).

Actual iterated derivatives of the principal part, using the
Mathlib open-set reciprocal derivative theorem and affine
reflection, give normalized coefficient 1/(2 rho^(n+1)).
The local equality near zero, actual derivative subtraction,
and exact Taylor alignment to actual finite counts identify the
normalized actual remainder coefficient as the stated real
error. For every fixed rho<r<sqrt(rho²+4π²), the circle lies
inside the analytic disk, and compactness and continuity give a
finite nonnegative norm bound. The true Mathlib Cauchy estimate
for derivatives, applied to the actual analytic remainder,
gives n! C/r^n; cancel the positive factorial to get the
actual absolute error bound C/r^n for every natural n. This
implies the exact atTop big-O for the true source sequence.
No convergence or analytic-coefficient assertion is assumed.

61 named declarations, standard kernel axioms only.
One source object, not the number of declarations. Exercise
6.4 remains outside this batch; previous local modules and
source objects remain immutable. No global entry/index/Git
write, stage, commit or push.

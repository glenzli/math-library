# Actual rational partial fractions and the unique simple dominant pole

Four new complete original objects from chapters 2 and 5, exact source
revision 37c3c1b29ead8fc126872ee508b73188422f7a03.

- **引理 2.3**: arbitrary reduced complex rational functions, including
  constant denominators. Root sets and multiplicities are the actual
  polynomial roots and their multiplicities, not externally supplied
  sequences. The no-common-root hypothesis is equivalent to polynomial
  coprimality. Mathlib's general algebraic partial fraction theorem and
  its actual uniqueness are reused, rather than duplicated. The
  cleared identity supplies constant remainders, normalized by reversing
  the finite index and dividing by the corresponding power of the
  nonzero pole. The pointwise rational identity holds outside the
  actual roots. True Taylor series at zero of polynomials and inverse
  powers, normalized and finitely added, give the exact binomial
  coefficients. Evaluation of the cleared numerator at an actual root
  establishes the nonzero top coefficient; cancellation using the true
  residual factor proves its genuine punctured-neighborhood limit.
- **命题 2.4**: arbitrary unique simple dominant pole of a reduced
  complex rational function. Its actual derivative of the denominator
  is nonzero, and its top constant is both the genuine punctured limit
  and the stated derivative formula. With no other pole, polynomial
  coefficients disappear eventually. Otherwise the next radius is
  actually attained as the minimum of the other root norms, and the
  maximum order is attained on exactly that circle. Bound the same-ring
  binomial coefficients by the polynomial power with that order;
  bound farther rings via geometric decay outrunning any fixed
  polynomial power. Their actual finite sum has the source's absolute
  IsBigO remainder, and the genuine relative coefficient ratio tends
  to one. No assumption that all farther poles are simple.
- **命题 5.2**: the actual nonconstant reduced denominator has nonempty
  root set. Existence, analytic series, exact coefficients and top
  coefficient nonvanishing and limit follow from lemma 2.3. Uniqueness
  applies to every normalized coefficient assignment on the actual
  pole set and polynomial, not merely to the constructed assignment.
  Undo the normalization, extend the cleared identity from the
  complement of the finite root set to a polynomial identity by the
  infinitude of the complex field, and apply Mathlib's unique
  decomposition theorem. No equality asserted for irrelevant values
  outside the pole set. The source statement and its proof occupy
  lines 18–36; the subsequent radius-of-convergence discussion at
  line 38 is not counted as proven.
- **练习 2.1**: the original quotient with its cancelling factor is
  explicitly represented. Its reduction holds everywhere it was
  originally defined, and the point 1/7 has an actual analytic extension
  agreeing on the punctured neighborhood. The reduced root set is
  exactly {1/2}, with multiplicity one and numerator value two.
  The actual punctured limit after multiplication by 1-2z is two.
  The partial fraction identity has polynomial term -1-2z; the true
  Taylor series of the original quotient is piecewise 1, 2, and
  2^(n+1) for n≥2, not merely an algebraic coefficient sequence.

Not claimed: general multiple-dominant-order layering (5.3),
the radius-of-convergence discussion (5.2 line 38), or general
single/multiple Delta-domain contour transfer. Earlier model and
counterexample modules do not supply that general contour theorem.

Pinned Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6.
The four exact source locators have 29 audited public declarations.
Strict scoped compile, isolated dependency build, stable anchor
verification, exact source/answer hashing and named axiom replay.
No shared entry or global index changes, staging, commit or push.

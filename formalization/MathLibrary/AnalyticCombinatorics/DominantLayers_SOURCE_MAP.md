# General dominant-pole leading layers and irrational rotations

Two new complete source objects, chapter 5, frozen source revision
37c3c1b29ead8fc126872ee508b73188422f7a03.

- **命题 5.3**. The preceding module's genuine actual complex rational
  partial fraction expansion and analytic Taylor series are reused.
  Construct the least root modulus R, then the largest multiplicity
  M=d+1 on exactly that circle, with actual membership witnesses.
  All highest-order coefficients are nonzero. Instead of relying on
  the merely asymptotic Mathlib equivalent for binomial coefficients,
  prove the quantitative normalized error O(1/n), including d=0,
  by the exact ascending-factorial induction and finite fixed degree.
  On the principal circle the terms with j<d have at least one
  inverse power of n after normalization. The exact phase has norm one
  there. Terms from every farther pole satisfy the same O(1/n) bound
  because geometric decay dominates fixed powers of n, and the
  polynomial part disappears eventually. The finite leading sum
  is precisely the source H_n, for **every** choice of real polar
  angles satisfying the actual pole equality. The normalized complex
  coefficient minus H_n has actual BigO(1/n), giving the explicit
  additive error witness and eventual equality (5.3) even if H_n
  vanishes. For a simple dominant layer, all principal contributions
  are exact, with only farther ones contributing O(r^-n).
  The actual minimum farther radius, or genuine WithTop ℝ infinity
  if no farther pole exists, is characterized by a minimum witness
  and the equivalent universal strict radius condition.
  The statement and its proof occupy lines 44–69; the subsequent
  real-coefficient conjugation, phase periodicity, and envelope
  discussion is not counted here.
- **引理 5.6**. Reuse Mathlib's AddCircle.denseRange_zsmul_coe_iff
  and mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples,
  without reproducing the library's general topological group proof.
  For the actual circle of period one, an irrational real α gives
  every circle point as a natural-multiple tail cluster point.
  Pull the source's nonempty open arc back by the genuine
  homeomorphism to the complex unit circle; the frequent visits
  intersect the eventual bound n≥L. Explicitly identify the mapped
  value as the complex exponential exp(2π i n α). This establishes
  the actual arbitrary-tail conclusion, not only integer-index
  density.

Neither general Δ-domain contour transfer nor the later arithmetic
progression criterion of exercise 5.5 is claimed. No new exercise
is counted in this batch.

Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6.
DominantPoles is an immutable earlier dependency.
The two original source records have 11 new anchored declarations;
strict scoped compilation, isolated anchor/build/dependency review,
and canonical source/axiom replay are recorded. No shared entry,
global index, staging, commit or push.

# Actual Poincaré return branches and derivatives: eleventh independent batch

Frozen chapter 4 at `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Three new complete source objects, one exact paired answer.
The original source explicitly takes the finite-dimensional C¹ maximum
local-flow theorem as prerequisite (lines 7–11), not a consequence of the
previous scalar chapter. The broader local-section context is lines 7–29,
SHA-256 `ae42ef2e3991b7b5d696fe9cced9dd6b00e1e2f6228512739b425c46caac2b42`.
The implementation represents this *input*, not an axiom or a claim to
have proved general vector-valued maximal-flow existence: C1LocalFlow has
the actual open domain, joint C¹ function, state range, time-zero,
order-connected time domains, time derivative X(Φ), time-translation
domain iff and flow composition as record fields. The proof applies on
EuclideanSpace ℝ (Fin n) and more generally on a complete real normed
vector space given these same genuine input conclusions. Values outside
the domain are not interpreted as flow values.

- Proposition 4.2: take the actual composite scalar F=h∘Φ and calculate
  its true time derivative as Dh(p)X(p) by the actual time derivative
  and Fréchet chain rule. Explicitly verify the one-dimensional partial
  derivative linear map invertible using its nonzero value at one and
  inverse scalar multiplication. Apply genuine Mathlib
  ContDiffAt.implicitFunction, with its local zero-set equivalence,
  base-point value, and C¹ conclusions. Shrink to a single strictly
  positive symmetric interval and an open states neighborhood so the
  original actual flow domain and original section neighborhood contain
  the entire rectangle and every chosen time lies in that same window.
  Establish true uniqueness of section intersection in the window and
  actual time regularity. The ambient return map x↦Φ(x,τ(x)) is C¹ on
  the open neighborhood, has values in the original section, and thus
  restricts with a C¹ ambient extension (the embedded sectional
  differentiability representation). Also construct the actual section
  subtype map, prove its continuity and the periodic point fixed.
  This does not assert the chosen time is the first positive return.
- Proposition 4.4: truly differentiate the fixed-time state curve and
  the fixed-state time curve to identify A v and u, then differentiate
  x↦Φ(x,τ(x)) to get DQ v=Av+Dτ(v)•u. The real section equation h∘Q=0
  holds in the previously established open neighborhood, so its actual
  derivative vanishes. Solve for actual Dτ and the time-corrected DQ,
  proving image in ker Dh. For the actual embedded tangent semantics,
  define tangent vectors as velocities of actual differentiable curves
  in the section. The forward inclusion in ker Dh uses chain rule. To
  realize every kernel vector, solve h(p+s v+(z-1)u)=0 locally by
  the actual scalar time IFT at (0,1), then differentiate the equation:
  the auxiliary time derivative is zero because Dh(v)=0 and Dh(u)≠0.
  The constructed actual section curve has exactly velocity v. Finally
  for every actual section curve, the return map composed with that
  curve has HasDerivAt equal to the claimed time-corrected derivative
  and the output curve remains in the section. No hypothetical DP
  certificate is assumed.
- Exercise 4.3: the actual local-flow domain translation and composition
  prove 2T is available at the original periodic point and returns to it.
  Construct both real return branches by the above IFT theorem. By
  continuity and p fixed, shrink to an open neighborhood on which both
  branches are defined, the first return is again in the first branch's
  domain, and the sum of times lies inside the actual 2T branch window.
  Genuine local-flow composition provides an actual section hit, so
  real window uniqueness forces the sum equal the 2T time and the 2T
  return equals the two successive T returns. Restrict to the actual
  section to get the exact paired exercise conclusions.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Actual unique module compilation plus independent import axiom replay;
exact source verifier three records, one paired answer, 20 declarations,
only propext, Classical.choice, Quot.sound. The original flow prerequisite
is a source-matched function/record argument and not a new axiom.
Scoped Math Workspace prepare/verify/capture/coverage: three current matched
anchors, three anchored declarations, zero unknown. Scoped capture's
build-unverified flags refer to the unperformed fresh isolated whole-project
build; actual module compilation/import are separate success evidence.
No placeholders, custom axioms, shared entry/global index edit,
stage/commit/push. Prior ten batches' candidates remain unchanged.
Exercises 4.4 (local inverse map), 4.5 (first return after shrinking),
the concrete radial examples and other Chapter 4 exercises remain unclaimed.

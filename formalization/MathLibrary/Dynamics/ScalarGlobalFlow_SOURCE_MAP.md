# Global Lipschitz flow and scalar order: seventh independent batch

Frozen chapter 3 at `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Two new source objects, with exact spans and one paired solution in the index.

- Proposition 3.9: for any globally Lipschitz scalar vector field, every
  actual maximal trajectory exists for all real times. Apply the genuine
  Mathlib norm Gronwall bound to an arbitrary trajectory in positive times
  and to its reflected time curve in negative times, using the Lipschitz
  velocity bound. Any finite endpoint produces a whole tail inside a
  compact ball, contradicted by the established two-sided continuation
  lemma (ScalarContinuation). Unboundedness in both directions and order
  connectedness give the whole real axis. For any pair of actual global
  solutions, Mathlib exact-trajectory Gronwall proves their distance bound
  with exp(L |t|). A uniform Lipschitz constant on each compact time interval
  and the actual time continuity yield joint continuity by Mathlib's
  product continuity theorem. The prior Picard existence and maximal
  union ensure existence of an actual maximal trajectory for each initial
  point; the chosen entire family gives a genuine Mathlib Flow, whose
  initial condition and composition follow from the actual initial-value
  condition and verified time translation. All maximal trajectories equal
  this flow by overlap uniqueness.
- Exercise 3.5: for two actual full-time solutions in the state interval
  with C¹ field, if curves meet, translate and rebase their initial
  data and use overlap uniqueness at the inverse time. Thus two distinct
  initial states cannot meet. Apply the intermediate value theorem to the
  continuous difference, excluding sign changes and giving strict order.
  For any positive time with return to initial state, Rolle gives a zero
  of the vector field along the curve; construct the actual constant
  solution there and use nonintersection to show original initial state
  equals that equilibrium. Conversely constant equilibrium solutions are
  unique by the same exact overlap uniqueness. This covers both requested
  conclusions under the exercise's assumption (global time domain).
  It does not claim general joint continuity for merely local Lipschitz
  fields or arbitrary restrictions of their maximum local flows.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Focused module compiled to actual unique olean and imported in independent
axiom replay. Source verifier passed two source objects, one paired answer,
eight named declaration axiom reports; only propext, Classical.choice,
Quot.sound. Scoped Math Workspace verification/capture/coverage 2 current
anchors, 2 matched declarations, 0 unknown; the isolated anchor capture
has build-unverified flags because a fresh isolated whole-project build was
not run. The actual module compilation is separate evidence. No proof
placeholder or new axiom. Previous six batches unchanged. No shared entry,
global index, stage, commit or push.
General 3.6 maximum-domain openness and joint continuity, 3.8 general
restriction still unclaimed.

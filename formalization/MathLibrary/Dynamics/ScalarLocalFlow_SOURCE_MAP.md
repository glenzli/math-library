# General maximal local flow and its restrictions: eighth independent batch

Frozen chapter 3 at `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Two new complete source propositions, exact spans in the local source index.

- 3.6: genuine maximal-domain openness and joint continuity for the original
  open-interval C¹ or whole-real globally Lipschitz hypotheses. At every
  arbitrary actually defined time t0, choose a compact time interval whose
  interior contains both zero and t0. The continuous reference trajectory has
  compact image; choose a compact state interval inside the original open
  state interval with strictly positive margin around this image. Prove the
  original vector field is Lipschitz on that compact state interval using
  the continuous derivative bound + mean value theorem in the C¹ case, and
  direct restriction in the globally Lipschitz case. Clamp the state using
  actual Mathlib projIcc, a 1-Lipschitz projection, to create an auxiliary
  globally Lipschitz vector field agreeing with the original on the compact
  interval. The previous global-flow module supplies actual global
  trajectories, uniform exponential distance bound, and joint continuity.
  The original reference trajectory restricted to the open time interval
  is a solution of this comparison field, hence equals the comparison
  trajectory there by actual overlap uniqueness. For every sufficiently
  close initial state, the comparison trajectory stays in the original
  compact state interval for every time of this open interval by the
  strict positive margin and uniform exponential estimate. Construct an
  actual solution of the original field on the common interval from this
  trajectory. The original maximal solution contains that interval and
  agrees there by verified maximality. This provides a joint product
  neighborhood contained in the true maximal-domain set and a continuous
  function agreeing there; therefore the maximal domain is open and the
  original trajectory family jointly continuous with its actual state
  subtype as codomain. The argument does not require the original field
  to be globally Lipschitz, or the original solution to be global.
- 3.8: given the original state-restriction hypotheses, apply the
  actual jointly continuous maximum-domain map to the continuous
  embedding of time × state into original time × state, and prove
  continuity of the restricted state-valued map. Initial value and
  genuine maximal solution time translation prove zero and addition laws,
  preserving actual maximality under rebasing. Specializing the unified
  genuine restriction to real time and nonnegative real time gives actual
  Mathlib Flow ℝ X and Flow NNReal X, with every time-state value exactly
  the original solution. Domain and invariant state constraints are
  explicit, not assumed consequences of the local flow.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Actual unique module olean compiled and independently imported with
axiom replay. Verified source exact hashes for two source records, seven
named declarations; only propext, Classical.choice and Quot.sound. Scoped
Math Workspace prepare/verify/capture/coverage: two current matched anchors,
two anchored declarations, zero unknown. The scoped anchor capture's
build-unverified flags refer to an unperformed fresh whole-project build;
the actual module was compiled separately and independently replayed.
No proof placeholder, custom axiom, global index or umbrella change,
stage/commit/push. Previous seven batches are unchanged.

# Bounded smooth fields and explicit linear flows: ninth independent batch

Frozen chapter 3 at `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Two complete source objects, one paired answer.

- Exercise 3.4: for any bounded C¹ scalar field on the entire real line,
  derive the actual source growth bound |x(t)| ≤ |a|+M|t| throughout the
  true solution interval by the mean value theorem on its order-connected
  domain and actual derivative bounds. Applying the earlier exact compact
  endpoint escape result rules out any finite endpoints; order
  connectedness then gives the full real-time domain. By the earlier
  genuinely proven maximum-solution existence and continuous restriction
  result, there is an actual continuous Flow on the univ subtype. Transfer
  to the reals themselves and prove that all actual maximal solutions
  coincide with it. Verify the source's explicit counterexample
  f(z)=sin(z²): C¹ and |f(z)|≤1; calculate the actual derivative at
  z=sqrt(2π n), cos(z²)=1, hence derivative 2z; the Archimedean property
  selects n with z greater than any proposed nonnegative Lipschitz
  constant. The Mathlib derivative bound for a Lipschitz function then
  yields a contradiction. All conditions and the conclusion are checked
  without assuming the original field is globally Lipschitz.
- Example 3.10: construct the concrete scalar solution a exp(ct) for
  every coefficient and initial value, with actual derivative and initial
  value. Prove the genuine Lipschitz constant |c| of the linear right-hand
  side and apply the established global flow theorem to obtain the entire
  real-time flow and its equality with every actual maximal trajectory.
  Prove the exact image of the unit interval, with an explicit inverse
  witness using division by exp(ct); classify every positive time as in
  the text (negative coefficient misses 1; positive coefficient sends 1
  outside; zero coefficient is identity). Apply the established general
  restriction theorem to construct actual continuous nonnegative-time
  semiflow iff c≤0, and real-time flow iff c=0. The converse directions
  use the true state-value constraint at time 1, or at both ±1.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Actual unique module olean compiled; independent import axiom replay and
source verifier passed two records, one paired answer, twelve declarations;
only propext, Classical.choice, Quot.sound. Scoped Math Workspace
prepare/verify/capture/coverage: two current matched anchors, two
anchored declarations, zero unknown. The anchor capture's build-unverified
flags are for an unperformed fresh isolated whole-project build; actual
module compilation and independent import are separate success evidence.
No custom axiom, proof placeholder, shared entry, global index, stage,
commit or push. Previous eight batches preserved. Example 3.11 logistic
equation and exercise 3.2 (nonnegative semiflow inverse range) remain
unclaimed.

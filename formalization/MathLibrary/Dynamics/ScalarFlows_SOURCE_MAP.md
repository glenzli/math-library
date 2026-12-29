# Autonomous scalar ODEs: fourth independent batch

Exact original chapter/answer spans and SHA-256 hashes are in
`ScalarFlows_SOURCE_INDEX.jsonl`, from revision
`37c3c1b29ead8fc126872ee508b73188422f7a03`. The three earlier
discrete-dynamics batches are unchanged.

- Chapter 3, time translation (3.3): actual open order-connected time
  domain, solution equation via real derivatives, maps-to-state condition,
  and initial value. A maximal solution has no proper open-interval extension.
  Local Lipschitz follows from the actual chapter's C¹ or global Lipschitz
  hypotheses. Overlap uniqueness uses Mathlib local ODE uniqueness and a
  relative clopen argument; the greatest-domain consequence of maximality
  is proved using a genuine gluing construction. Time shift and back shift
  give equality of domains and values, not merely existence of a pointwise
  match. This theorem starts with the two actual maximal solutions, as in the
  statement after the textbook's preceding maximum-solution construction.
  General existence of the solution family (3.2 and preceding construction)
  is not counted as another formalized object.
- Chapter 3, integral estimate (3.5): true interval integral of a continuous
  function on [0,T], preserving nonnegativity and the full family of input
  inequalities. The proof uses the fundamental theorem of calculus and
  derivative-sign monotonicity of the exponentially weighted upper bound,
  including all endpoints and L=0.
- Chapter 3, exercise 3.1: the actual vector field |x| has Lipschitz constant
  one (and is not differentiable at zero by Mathlib). The two explicit global
  solution formulas are combined continuously via max/min, satisfy the
  actual ODE and are assembled into a true Mathlib real-time Flow. All
  maximal solutions coincide, the time-one map has the sole fixed point
  zero, and positive/negative unit maps are bilateral inverses. This solves
  the concrete exercise without presupposing the general 3.9 existence
  theorem.

Pinned Lean 4.29.1, Mathlib
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. Focused module build
plus source verification: three original objects (one paired exercise and
answer), ten declaration axiom reports, only propext, Classical.choice, and
Quot.sound. Scoped Math Workspace prepare/verify/capture/coverage: three
matched original anchors with three declarations, zero unknown, three
current contracts. No proof placeholders, custom axioms, global/source-index
modification, general full-project rebuild, Git stage/commit/push. General
finite-time extension (3.4), dependence on initial values (3.6), and
global existence (3.9) are not claimed.

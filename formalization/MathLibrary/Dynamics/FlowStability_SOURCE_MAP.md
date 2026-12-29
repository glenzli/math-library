# Compact continuation, stability definitions, and the transient example

Frozen source revision `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Three complete original objects, 5.2, 5.3 (including its immediate
implication), and 5.6.

- 5.2: the explicitly external finite-dimensional local-flow theorem
  is the source prerequisite. Reuse only the genuine open domain,
  initial state, connected time interval and true domain translation
  from its prior C1LocalFlow record, not global availability.
  A compact subset K of the state domain has a uniform actual small
  time interval because K×{0} lies within the open actual domain
  (Mathlib's generalized tube lemma). Take half the radius of that
  interval. The assumption that the available orbit stays inside K
  makes this actual time step always available at each visited state;
  the verified domain translation equivalence allows induction on
  nδ. Actual order-connectedness and the Archimedean property provide
  every nonnegative time, and the real positive-time domain cannot
  be bounded above. This is an alternative to the textbook's limit
  gluing argument for the same precise conclusion.
- 5.3: genuine source definitions in a normed real space (including
  actual Euclidean spaces), with equilibrium, local ball in the state
  domain, universal real nonnegative time actually available, and
  stability/attraction/decay conditions. The proof uses the source's
  δ=min(ρ,ε/C) and actual real exponential ≤1 for nonnegative times,
  then the actual tending-to-zero exponential and norm-squeeze
  theorem to prove attraction. Thus exponential implies asymptotic
  stability, without asserting pointwise monotonicity.
- 5.6: actual real Fin2 matrices A and nilpotent N. Prove N²=0;
  the actual Mathlib matrix exponential of a square-zero real matrix
  truncates to 1+N. Its commuting decomposition and actual diagonal
  exponential yield the original exp(tA). Construct the true global
  flow with Cartesian velocity (-u+4v,-v), smooth joint curve, true
  initial conditions, time composition and entire real domain.
  Show actual matrix multiplication agrees coordinatewise with the
  flow. Both coordinates tend to zero by actual exp(-t) and
  t exp(-t) limits, and the derivative of the actual Euclidean
  distance square at 0 is 4h²>0. Prove strictly increasing actual
  Euclidean radius on a nonempty initial time interval using
  continuity of that derivative and strict monotonicity. This is
  valid for any h≠0, including arbitrarily small initial states.
- The external local existence theorem 5.1, spectral decay 5.5,
  Lyapunov integral 5.7, and nonlinear theorem 5.8 are not counted.
  Source context for 5.2/5.3 is exact. Independent actual Lean module
  compile and declaration axiom replay, exact index, isolated local
  Math Workspace anchors. No shared umbrella build or Git write.

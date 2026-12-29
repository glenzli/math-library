# Monotone orbits and slow attraction: third independent batch

Original objects from `books/dynamical-systems` at
`37c3c1b29ead8fc126872ee508b73188422f7a03`; see the local source index
for exact original chapter and paired exercise-answer spans and SHA-256s.
No changes to the LocalContraction or PeriodicInvariance batches.

- First chapter, exercise 1.2: arbitrary continuous real subtype self-map and
  a convergent orbit with limit in the domain. The standard fixed-point
  convergence theorem applies by the induced topology. Both actual self-maps
  x ↦ (1+x)/2 are constructed on the half-open/closed unit intervals, with
  continuity, the exact full iterate formula, ambient-real limit and the
  corresponding absence/uniqueness of a fixed point.
- First chapter, exercise 1.4: the actual rational continuous self-map
  x ↦ x/(1+x) on [0,1], zero fixed, exact iterates and all-orbit convergence
  in ℝ. The uniform absolute-value bound proves stability. For arbitrary
  relative closed neighborhood and q in [0,1), a positive explicit initial
  point disproves the single-step contraction estimate. No pairwise Lipschitz
  or contraction assumption is used to prove attraction.
- Second chapter, exercise 2.2: periodic-point conclusions for any linearly
  ordered type, with no continuity assumption. Continuous antitone interval
  self-maps have an actual monotone/bounded even subsequence whose limit stays
  inside the closed interval; the odd subsequence is its continuous image.
  Distinct limits are exchanged and have minimum period two.

Pinned Lean 4.29.1 and Mathlib
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Module compilation passed. The exact-source verifier checked all three
exercise/answer pairs and eight declaration axiom reports; only propext,
Classical.choice and Quot.sound. No custom axioms, sorry or admit.
Isolated Math Workspace prepare/verify/capture/coverage: three matched
anchors, six associated declarations, zero unknown, three current contracts.
The two unrelated, previous batches were preserved; no shared umbrella/index
modification, fresh global build, Git commit or push performed.

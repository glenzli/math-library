# Bernstein moments and quantitative approximation

This batch freezes the first chapter of `books/approximation-theory` at
`37c3c1b29ead8fc126872ee508b73188422f7a03`. The local JSONL index
records the exact chapter and answer spans and both source hashes.

- **1.5 — standard reuse.** Mathlib's actual Bernstein basis has the
  stated binomial formula, is nonnegative and has partition sum one;
  the actual weight-sample approximation interpolates both endpoints
  for positive degree. No new proof duplicates these results.
- **1.6 — exact central moments.** Evaluate the standard polynomial
  first-moment identity and divide by the nonzero grid size to derive
  the centered mean; use the actual interval variance in the opposite
  subtraction orientation. The finite sum ranges over all `Fin (n+1)`
  indices and all interval points, including the endpoints.
- **1.7 — exact square example.** Reproduce the identity, derive the
  square's formula from both moments, prove the exact uniform error
  and its attainment at the midpoint, and cover the one-panel,
  interior-sample and two-panel consequences.
- **1.8 — actual filtered tail.** The two stated bounds hold for the
  finite set of grid points at absolute distance at least the positive
  threshold. The same proof handles an empty filtered set.
- **1.9 — degree and restriction bridge.** Form an actual real polynomial
  from the basis, prove its degree is at most the grid size and its
  restriction is exactly the standard Bernstein operator. Reuse
  Mathlib's uniform convergence rather than proving it again, and
  take the norm of the difference. This establishes the conclusion,
  not a second line-by-line implementation of the source proof's
  particular near/far constants.
- **Exercises 1.2–1.3.** Use the actual finite sample maximum, actual
  constant-function sharpness witness, and sample-to-interval order
  preservation. The Lipschitz rate follows from weighted Cauchy–Schwarz
  in squared form and the exact variance, including zero Lipschitz
  constant. Both paired textbook solutions are audited with their
  source IDs and hashes.

The compact-domain continuous-map norm is the supremum of the pointwise
absolute values; on the compact interval it equals the textbook maximum.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
An isolated Lake target built the new module. Source-and-axiom replay
and isolated Math Workspace prepare, verify, capture, coverage,
build, and dependency comparison were checked. This batch has six
proved objects and one exact standard reuse; two paired answers do
not increase the object count. The actual polynomials and reviewer
evidence are local only. No shared entrypoint, global index, existing
textbook file, Git stage, commit, or push was changed. Other examples,
the cubic and endpoint-jump exercises, and rescaling to a general
closed interval are outside this batch.

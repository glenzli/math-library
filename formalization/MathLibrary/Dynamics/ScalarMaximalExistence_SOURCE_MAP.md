# Local existence and maximal interval: fifth independent batch

Frozen `books/dynamical-systems` at
`37c3c1b29ead8fc126872ee508b73188422f7a03`. Paired precise chapter
and exercise-answer spans and SHA-256 hashes are in the local source index.

- Chapter 3, 3.2: exact local Picard–Lindelöf existence under the stated
  locally Lipschitz domain assumptions. Rather than reproduce Mathlib's
  Picard iteration, the proof explicitly constructs an admissible smaller
  closed ball, finite velocity bound and strictly positive time interval.
  Mathlib gives the real initial-value solution, which is restricted to a
  nonempty open interval still inside the stated state domain. Actual
  overlap uniqueness from the earlier ScalarFlows module is reused. The
  next paragraph's maximal-solution construction is also implemented:
  choose a value of a local solution at every time in the union, prove
  independence from representatives by overlap uniqueness, construct the
  whole order-connected open domain, and verify the derivatives and
  state-space membership. This yields greatest-domain and true maximality,
  and equality of maximal domains and values, with no added existence
  assumption. Continuous first derivative follows from the locally
  Lipschitz right-hand side and the earlier actual derivative definition.
- Chapter 3, exercise 3.3: actual rational solution of the square vector
  field, its three maximum interval cases, actual unboundedness arbitrarily
  close to each nonzero-initial-state finite pole, impossibility of extension,
  uniqueness of the actual maximal solution, the precise source counterexample
  to unguarded composition of partial maps, and the genuine Mathlib Flow by
  nonnegative real times on the nonpositive reals. The largest-state-space
  conclusion follows from the actual missing finite time of every positive
  state.

Lean 4.29.1, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
The earlier ScalarFlows dependency was unchanged:
source SHA-256 `067f940e3319287d327fa4601099a116487e5b4bedc4a8dc8903ab9c7fc905b9`,
compiled olean SHA-256
`736d5b5380d12f6323fae22db837423d1e994d6e5d8acd70b0015d1d336cb19f`.
Focused module compilation, exact source verifier (two original objects,
one paired answer, nine named declaration axiom reports), and independent
Math Workspace prepare/verify/capture/coverage (two current anchors,
two declarations, zero unknown) passed. All axioms among propext,
Classical.choice, and Quot.sound; no custom axioms, proof placeholders.
The four previous batches' tracked candidate artifacts are unchanged.
No shared umbrella or index change, fresh whole-project build, stage,
commit or push. Finite-endpoint general extension (3.4), continuous
dependence (3.6), and globally Lipschitz general global existence (3.9)
remain outside this batch.

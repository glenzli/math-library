# Approximation theory: Stone–Weierstrass and observational equivalence

Pinned manuscript revision: `37c3c1b29ead8fc126872ee508b73188422f7a03`.
The source paths, line spans, SHA-256 file/span hashes, local anchors,
Mathlib reuse, and precise Lean declarations are recorded in
`StoneWeierstrass_SOURCE_INDEX.jsonl`.

Scope: six objects from Chapter 4 of `books/approximation-theory`.
All continuous functions are actual Mathlib continuous maps with their
uniform norm, all algebras actual subalgebras, and all polynomial candidates
actual Mathlib multivariate polynomials.

- Lemma 4.2: direct Mathlib reuse. Apply the closed-subalgebra inf/sup
  closure results to the topological closure of the original algebra.
  Finite nonempty iterations of pointwise extrema use standard Finset
  lattice fold closure. No new duplicate theorem is needed.
- Lemma 4.3: fixed-target two-point matching with actual compactness,
  nonempty finite subcovers and two finite lattice operations. The standard
  Mathlib theorem assumes strong separation for *every* target. The weaker
  fixed-target version is necessary for the manuscript's observational
  closure theorem, so the standard subcover construction is adapted to
  the exact weaker statement. Binary lattice closure and finite nonempty
  lattice closure are equivalent.
- Theorem 4.4: the full closure equality, including nonseparating
  subalgebras, with no hidden separation hypothesis. The forward
  implication follows by metric approximation and a two-point bound;
  the reverse implication explicitly constructs an algebra member
  with the two requested values and applies the fixed-target result.
  The special separating-points case directly reuses Mathlib.
- Corollary 4.5: arbitrary compact subsets of finite-dimensional real
  coordinate space, not restricted to boxes or connected sets.
  The genuine MvPolynomial evaluation range separates points by actual
  coordinate polynomials; the standard Stone–Weierstrass theorem produces
  a genuine multivariate polynomial with the required pointwise uniform
  error bound, including zero dimension and empty subsets.
- Example 4.6: a genuine unit-square space and actual two-variable
  polynomials in sum/product readouts; equivalence classes are precisely
  pairs related by coordinate swap. Every continuous symmetric target
  admits such polynomial approximants. The first coordinate's exact
  minimum error is 1/2, explicitly achieved by C(1/2)*X 0, half the sum.
- Theorem 4.7: direct Mathlib reuse of the complex Stone–Weierstrass
  theorem stated for a StarSubalgebra; this exactly bundles the
  manuscript's common-unit, algebra and conjugation assumptions, and
  specializes the general RCLike result to complex coefficients.

No claim here for the complex-circle non-density example or the five
exercises. Lean 4.29.1 and Mathlib
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`; focused strict compile,
isolated Lake build, source hash/anchor verification, indexed axiom replay,
full new-module kernel axiom inventory, and isolated Math Workspace
prepare/verify/capture/coverage/build/dependencies are checked.
This lane does not change prior batches, shared entrypoint/index,
or stage, commit or push any change.

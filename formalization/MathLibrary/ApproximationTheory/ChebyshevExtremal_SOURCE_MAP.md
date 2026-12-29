# Approximation theory: Chebyshev extrema and monic minimax polynomials

Pinned manuscript revision: `37c3c1b29ead8fc126872ee508b73188422f7a03`.
The source paths, line spans, SHA-256 file and span hashes, stable local
anchors, Mathlib reuse, and exact Lean declarations are recorded in
`ChebyshevExtremal_SOURCE_INDEX.jsonl`.

Scope: the third chapter of `books/approximation-theory`. All polynomials
are actual Mathlib real polynomials. The interval supremum norm is the
continuous-map norm of their restriction to the closed interval [-1,1],
rather than an abstract norm assumption or a bound in place of a norm.

- Proposition 3.4: exact Mathlib reuse of the cosine representation,
  recurrence, degree and leading coefficient, including the constant
  case. No duplicate local theorem is needed.
- Proposition 3.5: actual Chebyshev nodes, endpoints and strict order,
  alternating signs, exact supremum norm and all equality locations.
  The latter facts use standard Mathlib node and evaluation results;
  the passage to the genuine interval norm is checked locally.
- Theorem 3.6: concrete monic Chebyshev polynomial, coefficient scale,
  exact norm and minimum over every real monic polynomial of that degree,
  signed extrema, and the unique degree-zero monic constant.
- Proposition 3.9: genuine uniqueness at or below the extremal threshold,
  by normalizing the candidate and applying Mathlib's sharp coefficient
  equality theorem. This uses the established Lagrange extremal result
  rather than duplicating the manuscript's IVT and multiplicity proof.
- Example 3.10: every degree-at-most-two competitor for x^3, the specific
  unique candidate 3x/4, exact error 1/4, all four signed extrema and
  characterization of the equality locations.
- Exercise 3.1 and its paired answer: explicit T4 by the defining
  recurrence, all roots of Tn for n>0 (including their exact multiplicity
  one), using the standard root-list theorem with k=j-1.
- Exercise 3.2 and its paired answer: for the actual nonmonic quartic
  -2x^4+x^3-x+1, every degree-at-most-three candidate is normalized to a
  monic quartic; exact scaling, explicit optimal candidate
  x^3-2x^2-x+5/4, exact error 1/4 and uniqueness are checked.
  The answer's reverse change-of-variable argument is not an independent
  indexed conclusion; an explicit attaining candidate is verified instead.

The scoped manuscript records claim six proved objects and one direct
Mathlib reuse, including two paired answers. Additional Chapter 3
exercises and the general affine-interval extension are outside scope.
Chebyshev alternation for arbitrary continuous targets is not claimed here.

Validation: Lean 4.29.1 and Mathlib
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`; strict focused compile,
isolated Lake build, checked source/span/anchor hashes, replay of indexed
axioms, full new-module kernel axiom inventory, and isolated Math
Workspace prepare/verify/capture/coverage/build/dependencies.
No modifications to the previous two batches or the common aggregate
entrypoint/index. No staging, commit or push by the lane.

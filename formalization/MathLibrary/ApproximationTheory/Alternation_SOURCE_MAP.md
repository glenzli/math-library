# Approximation theory: Chebyshev alternation and unique best polynomial

Frozen manuscript revision: `37c3c1b29ead8fc126872ee508b73188422f7a03`.
Four Chapter 6 objects are covered; source spans, SHA-256 file/span hashes,
local anchors and precise Lean declarations are in
`Alternation_SOURCE_INDEX.jsonl`.

The statements use genuine real polynomials, their actual restrictions
to the closed interval, continuous-map supremum norms, and actual
strictly ordered nodes. They do not assume sampled extremal points
constitute the complete set of extrema.

- Proposition 6.2: the full sufficient alternation criterion, strengthened
  to uniqueness at equal error. The proof is by an arbitrary-node
  Lagrange leading-coefficient identity, exact sign of each Lagrange
  denominator (a product of signed differences), and the nonnegative
  weighted sum of the weakly alternating difference polynomial.
  Degree and number of genuine roots imply the difference is zero.
- Lemma 6.3: compactness of the two full extremal sets, including empty
  one-sign cases. Recursive sign separation starts at the leftmost
  extremum, selects the first opposite-sign extremum, and installs
  one root strictly between the previous same-sign segment's last
  point and the new segment. Reversal of tail signs reduces the degree
  bound by one. An alternating tail forbidden by the recursive condition
  would extend to an alternating sequence of original forbidden length.
- Theorem 6.4: full necessity, sufficiency and unique existence for
  every continuous real target and every degree bound on a
  nondegenerate compact interval. Uses the prior precisely verified
  `BestPolynomial` existence theorem, not a duplicate.
  Necessity has a genuine uniform descent estimate:
  the function max(E²−r²,r·h) attains a positive minimum, leading to
  a positive small step t with |r−th|<E everywhere and strict decrease
  of the actual norm. The equal-error uniqueness certificate and
  zero-error polynomial identity handle both cases.
- Example 6.5: every internal displaced corner −1<c<1, concrete
  target |x−c| and concrete best affine polynomial
  1−cx−(1−c²)/2. The pointwise bounds check both pieces over [-1,1],
  and the three actual extrema certify the exact and unique minimizer.

The five exercises and the separate endpoint discussion are outside
this batch. No direct Mathlib reuse is counted as a new local proof;
standard interpolation and polynomial identity lemmas are reused
within proofs. This module imports the earlier verified BestPolynomial
module without changing any earlier files.

Lean 4.29.1 / Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`;
strict focused compile, isolated Lake build including the exact
unchanged BestPolynomial dependency, exact source and anchor hashes,
indexed declaration axioms and full new-module kernel inventory,
Math Workspace prepare/verify/capture/coverage/build/dependencies.
The isolated MW view has Chapter 2 and Chapter 6 only; its chapter-gap
warning is expected from the scoped snapshot, not a manuscript edit.
Only the four new files are delivered. No common index/entrypoint,
stage, commit or push changes are made by this lane.

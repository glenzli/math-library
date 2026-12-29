# Approximation theory: Jackson modulus and quantitative polynomial approximation

Frozen manuscript revision: `37c3c1b29ead8fc126872ee508b73188422f7a03`.
The exact source spans, file/span SHA-256 hashes, local anchor hashes,
precise declarations and paired answer are in `JacksonModulus_SOURCE_INDEX.jsonl`.

Seven manuscript objects are covered, without introducing an idealized
kernel or assuming the desired quantitative normalization:

- Definition 5.1 and its stated facts: actual best-error and attainment
  already verified in Chapter 2; actual full-pair continuity modulus
  as a supremum on a compact pair set. Attainment, monotonicity,
  zero-radius value, right limit at zero, and Lipschitz control proved.
- Lemma 5.2: actual in-interval subdivision/triangle inequality giving
  exactly the ceiling and linear bounds, including zero-radius behavior.
- Lemma 5.3: genuine finite exponential sum S_m. Its equivalent geometric
  sum, two pointwise bounds, exact cosine expansion, exact normalization
  integral Z_m=(2m³+m)/3, positivity, evenness, periodicity and
  normalized integral one are proved. The explicit double finite cosine
  expansion verifies the frequency bound 2m−2. Actual integral split at
  π/m and integration of t and t^(-3) give the normalized first absolute
  moment ≤3π/(2m), including m=1.
- Theorem 5.4: the actual normalized convolution Q_m of the genuine
  even periodic lift f(cos θ); periodic change of variables and odd
  sine integral cancellation prove its exact and unique finite
  polynomial representation, constructed from actual Chebyshev
  polynomials and actual cosine coefficient integrals. The global
  uniform bound for this explicit P_m is (1+3π/2)ω_f(1/m).
  Separately the optimum for every n≥1 is bounded by
  (2+3π)ω_f(1/(n+1)), using the degree choice floor(n/2)+1 and the
  earlier best-polynomial existence theorem. No optimum claim is
  made for P_m itself.
- Example 5.5: the actual absolute-value cusp and arbitrary Hölder
  targets have the exact stated upper rates. A uniform sufficient
  upper rate is not confused with an individual lower bound.
- Proposition 5.6: explicit actual 1-Lipschitz sawtooth on [-1,1],
  constructed by clipped distance to even grid nodes, verified on all
  point pairs and all alternating nodes. Its exact best error is
  1/(n+1), uniquely attained by zero. The genuine supremum of best
  errors over the Lipschitz unit class has the stated lower and
  upper bounds.
- Exercise 5.3 and its paired solution: actual scaled sawtooth with
  complete all-pairs Hölder bound, exact best error (2/(n+1))^α/2,
  and bounds on the actual supremum over the Hölder unit class:
  2^(α−1)(n+1)^(−α) ≤ supremum ≤ (2+3π)(n+1)^(−α).
  The α=1 scaled target equals the original Lipschitz target.
  The earlier general alternation theorem supplies the stronger
  equal-error certificate rather than duplicating its proof.

No claim for Exercises 5.1, 5.2, 5.4 or 5.5, or the separate squared-kernel
logarithmic estimate following Lemma 5.3. The fixed-source and strict
Lean 4.29.1 / Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`
verification checks the true constructed expressions, not placeholders:
strict focused compile, isolated Lake build, per-index and all-module
kernel axiom inventory, source/hash and scoped Math Workspace checks.
The isolated snapshot includes the exact unchanged earlier BestPolynomial
and Alternation dependencies (Chapter 2 and 6) so a chapter-gap warning
for its partial manuscript view is expected. Prior outputs, common
aggregate entrypoint and index are not modified; no stage, commit or push.

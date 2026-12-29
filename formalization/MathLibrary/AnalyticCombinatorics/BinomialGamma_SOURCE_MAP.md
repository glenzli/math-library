# General analytic binomial coefficients, Gamma ratios, and parameter shift

Three complete source objects and one partial from 《解析组合学》第四章,
frozen at `37c3c1b29ead8fc126872ee508b73188422f7a03`.
The same actual analytic function and coefficient definition is used throughout.

- **命题 4.2:** Use Mathlib's analytic binomial expansion, composed with the
  bounded complex linear map (z\mapsto-z), and prove on the full open
  unit disk the function equals the actual exponential of the principal
  complex logarithm as defined in §4.1. The real coefficient formula, computed
  from descending Pochhammer via a finite product, is attached to an actual
  Taylor expansion, not just stipulated. Nonvanishing for every noninteger
  real parameter, strict positivity for negative real parameters, and the
  exact sign parity for every (m<\alpha<m+1) all follow from finite products;
  splitting at `min n (m+1)` proves the number of negative factors.
- **命题 4.4:** Use actual Mathlib real Gamma recursion and Gamma factorial
  identity, prove the iterated product by induction, and divide using
  nonvanishing from the full noninteger condition. Covers n=0.
- **练习 4.2 with paired answer:** The actual analytic identity, both exact
  difference identities for every positive n, and the required limit for
  the shifted parameter follow. The source specifically requests using
  Theorem 4.6 only at the original parameter; the parameter-shift limit lemma
  follows with exactly that premise and the Gamma recursion. Additionally,
  the next theorem below proves the needed limit independently, so the
  exercise has an unconditional theorem for all noninteger real α.
- **定理 4.6 — partial only:** Real Euler Gamma sequence already has its
  convergence theorem in Mathlib. Identifying its reciprocal divided by
  (1-\alpha/n) with the normalized sequence proves the genuine limit
  (n^{\alpha+1}a_n\to 1/\Gamma(-\alpha)), together with nonzero leading
  constant and its stated sign. However this does **not** certify the source's
  sharp relative (O(n^{-1})) rate. Neither the external real-variable
  Stirling estimate nor Lemma 4.5 is claimed proved here. This partial
  source object is explicitly excluded from the complete count.

Pinned Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6.
The local module is independent of prior rational-tail modules; both earlier
batches remain unchanged. Strict compile, isolated Lake build, source replay
including the source exercise's paired answer, and Math Workspace anchor
and dependency checks are recorded. No shared entrypoint/global index edits,
staging, commit or push.

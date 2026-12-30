# Upper-half-plane Schwarz–Pick (Exercise 10.5)

Exact original source: `books/complex-analysis/10_open_mapping_and_schwarz_pick.md`, 163–171; paired `SOLUTIONS.md`, 824–838, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- Actual Cayley maps, their two-way domain and differentiability properties, positivity and inverse identities: `cayleyDisk_*`, `inverseCayleyDisk_*`.
- Actual derivative of the Cayley map and its norm identity: `cayleyDisk_hasDerivAt`, `cayleyDisk_deriv_norm`.
- True holomorphic self-map automorphism with domain-preserving holomorphic two-sided inverse: `IsUpperHalfPlaneAutomorphism`.
- Actual conjugate `halfPlaneNormalize`; equivalence of the two automorphism notions, not an assumed rigidity predicate.
- `halfPlaneSchwarzPick_bound`, `halfPlaneSchwarzPick_rigidity`, `halfPlaneSchwarzPick_equality_some_iff`: source claims and paired answer, including the converse. Proof uses the actual chain rule and the common strictly positive factor |z+i|²/4 when transferring the ratio.

Validation: strict pinned single-module build, exact original source and answer hashes and axiom replay for 22 public/imported declarations, one source exercise counted.

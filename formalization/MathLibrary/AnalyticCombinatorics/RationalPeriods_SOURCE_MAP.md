# Rational-period denominators and sharp starting indices

Two exact new source objects from 《解析组合学》第三章, frozen at
`37c3c1b29ead8fc126872ee508b73188422f7a03`.

- **命题 3.6:** For the actual formal power series represented by
  the normalized, coprime reduced fractions, the complete equivalence
  of quasiperiod, reduced-denominator divisibility and root-of-unity
  conditions is proved. The forward construction replaces the
  denominator by the actual target polynomial; the reverse builds a
  genuine residue table of degree at most `r−1` using the previous
  batch's gcd merger. The backward polynomial difference decreases the
  degree because the leading coefficients agree, so r differences
  annihilate every table entry. The proof identifies the coefficients
  of the actual power-series product with these iterated differences,
  and constructs a genuine finite truncation. Polynomial injection
  and coprimality give the required divisibility. The complex-root
  equivalence is derived via separability of the base polynomials and
  actual multiset root multiplicity; no hidden root or degree
  assumptions. The lemma normalized_reduced_series_eq explicitly
  identifies the representation `A/D` with the underlying series.
- **练习 3.5 and exact paired answer:** Derive the deficit as an actual
  finite sum of omitted terms, prove the normalized ascending
  polynomial's negative integer evaluations, then prove the exact
  single surviving term at the last failure and equality from the
  stated cutoff. The main theorems quantify nonzero actual P with its
  own natDegree and coefficients, every positive m,r, and every
  candidate N. Nat subtraction `d+1−mr` implements the max formula.
  The proof also establishes the exact condition for validity from zero.
  It handles r=1 and d<mr, not just strictly positive thresholds.

The prior RationalTails module and three source/anchor evidence files
are unchanged and are genuine dependencies, not duplicated coverage.
Pinned Lean 4.29.1 and Mathlib
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Strict module compile, isolated Lake build of the two accepted modules,
and Math Workspace anchor/dependency checks passed: five matched
anchors, eleven attached declarations, zero unknown; two new current
anchors, five new anchored declarations. The local source verifier
replays eight new named declaration axiom reports and three exact
source/answer spans. Only the three standard axioms occur. Neither the
paired solution nor helper lemmas are counted as additional coverage.

No shared umbrella/global index change, staging, commit or push.
The surrounding examples/exercises and lcm-of-orders consequence
outside the exact proposition span are not counted.

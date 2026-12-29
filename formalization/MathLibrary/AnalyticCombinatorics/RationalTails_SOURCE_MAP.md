# Analytic combinatorics: rational coefficient tails

Three independent objects frozen from 《解析组合学》第三章 at
`37c3c1b29ead8fc126872ee508b73188422f7a03`. The local index records
the exact original and paired answer spans and SHA-256 hashes.

- **余数类公式 (3.2):** Expand Mathlib's standard binomial formal series
  at the actual monomial of degree `m`; its product with the stated
  denominator is one. Finite monomial convolution proves the precise
  coefficient rule (3.1) at every index. The binomial polynomial is
  a normalized ascending factorial, with the textbook's product formula
  proved separately. For every cutoff `d` and every finite numerator
  indexed by `0 … d` (top coefficient may vanish), the actual coefficient
  equals the polynomial evaluating at the total index in its residue
  class for all `n ≥ d`. Every class has the claimed degree bound, and
  `m` is a quasiperiod. Both original positivity assumptions are kept.
- **合并余数类 (3.4):** Polynomial equality on an infinite arithmetic
  progression produces an exact comparison between compatible residue
  tables; the shift on the entire polynomial table has both periods.
  The Mathlib gcd periodic-point law gives merger modulo gcd. The reverse
  direction constructs the smaller table, and the least positive period
  is proved to divide the original and be the least successful positive
  divisor. No bound on class degrees is assumed.
- **练习 3.4 and its answer:** Eventually equal coefficients are
  equivalent to the denominator dividing the numerator difference via
  a true finite power-series truncation and polynomial injection. The
  Lean numerator adds the exact correcting polynomial multiplied by the
  original denominator. All coefficients are verified, including the
  unmodified tail and the empty-prefix case.

Pinned Lean 4.29.1 and Mathlib revision
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. Single-module strict check,
single-batch isolated Lake build, Math Workspace anchor verification,
capture and dependency inspection all passed. There are three matched,
current anchors, six attached declarations, zero unknown anchors. The
index replays ten named declarations (including supporting coefficient
and zero-prefix facts); only the three standard axioms occur. The
paired answer adds no coverage count. Standard library lemmas are
reused internally but there are no standalone Mathlib-only objects in
this batch.

No changes to the shared project entry, global source index, staged
index, Git commit, or push. The general reduced-denominator criterion,
the sharp earliest-valid threshold, and other problems are not claimed.

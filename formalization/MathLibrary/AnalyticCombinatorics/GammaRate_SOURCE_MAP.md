# Fixed real shift Gamma ratio and quantitative binomial transfer

Two new complete original source objects and one upgrade of previously
recorded partial source object, from 《解析组合学》第四章, frozen at
37c3c1b29ead8fc126872ee508b73188422f7a03. The earlier BinomialGamma
module, its four source records, and its shared anchor document remain
unchanged. All new results refer to the true normalized Taylor coefficients
and actual real Gamma function.

- **定理 4.6, upgrade partial → proved.** The third-batch record
  BinomialGamma_SOURCE_INDEX.jsonl at original source lines 104–112
  (anchor h-68a513d06fc7ea5e) established the normalized limit and sign
  but lacked the quantitative rate. Here we compute the exact successive
  ratio of normalized coefficients, b_(n+1)=b_n q(1/n) with
  q(x)=(1+x)^α(1−αx). The actual derivative
  q'(x)=−α(α+1)x(1+x)^(α−1) and Lagrange's mean-value theorem
  prove the uniform quadratic bound on q(x)−1 for 0≤x≤1, with an
  explicit finite constant depending on α. The known actual normalized
  limit implies boundedness, hence successive differences are bounded
  by C/n². A finite induction telescopes these differences using
  1/y²≤2(1/y−1/(y+1)) for y≥1; passing to the true limit proves the
  actual C'/n error. Since the limit is nonzero, the relative error is
  verified as Lean asymptotic IsBigO O(n^-1), and the exact identity
  with that error and all original sign/nonzero conclusions holds for
  every positive natural n. This is not an inference of rate from
  convergence. The leftover quantitative obligation is fully discharged.
- **引理 4.5, new complete.** The noninteger-shift normalized Gamma
  rate follows from this true coefficient identity and its O bound.
  The integer-shift family is not omitted: a base result at shift zero
  and the true Gamma recurrence inductively cover both upward and downward
  integer shifts, explicitly bounding reciprocal factors away from zero
  for downward steps. For any fixed real u,v, the two normalized rates
  are combined only once the shifted arguments are positive and the
  denominator normalization is >1/2. This proves the full arbitrary
  real-shift relative remainder, including negative integer and mixed
  shifts. The proof is independent of the external positive-real Stirling
  input, which is not asserted to be formalized here.
- **练习 4.1, new complete, paired answer.** Exact four actual Taylor
  coefficients; strict negative signs at every n≥3; genuine Gamma
  half-value via Mathlib and three recurrence steps; actual asymptotic
  coefficient with the exact constant -15/(8√π) and O(n^-1)
  relative remainder.

**Index reconciliation:** The new source index contains one explicit
superseding record for the earlier immutable partial at the identical
source locator, with supersedes metadata identifying the exact previous
index/anchor/hash. It is a proof upgrade, not a second source object.
The new index is verified standalone because the generic multi-index
verifier rejects duplicate original locators. At integration, select
this complete record instead of the old partial record at this one
locator; the older record remains historical evidence. New coverage is
two fresh original objects plus one upgraded object, not three fresh
original objects. The previous partial proof and all preceding modules
remain unchanged.

Pinned Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6.
Strict scoped compilation, isolated dependency build, source and exact
paired-solution hashes, stable anchor/dependency checks and declaration
axiom replay performed. No shared entry, index, commit or push.

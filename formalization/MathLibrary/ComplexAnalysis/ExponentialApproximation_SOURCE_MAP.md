# Exponential approximation via derivatives and Montel (Exercise 12.2)

Exact original chapter lines 93–97 and paired solution lines 946–957, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `exponentialApprox`, `exponentialApprox_entire`, `exponentialApprox_bound/family_bounded`: actual positive-integer polynomial sequence, holomorphicity and exact e^R bound.
- `exponentialApprox_origin_derivative/choose/product`: actual iterated derivative at the origin, falling factorial, binomial coefficient and finite product formulas, the latter for k≤n+1.
- `exponentialApprox_origin_derivative_limit`: finite product convergence to one for every natural derivative order, including zero.
- `exponentialApprox_locally_uniform_to_exp`: use preceding verified Montel theorem for every subsequence, preceding derivative limits to identify every origin jet, Mathlib analytic-order identity theorem to identify the entire limit, then apply the subsequence convergence criterion to actual compact supremum errors to prove the whole sequence converges. This follows the paired answer's strategy, not a direct preexisting exponential approximation limit.

Strict pinned single-target build, exact source and paired solution, 24 declaration axiom replays with standard axioms only.

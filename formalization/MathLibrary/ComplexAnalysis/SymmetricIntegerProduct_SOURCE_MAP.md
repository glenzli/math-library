# Symmetric integer zeros (Example 16.7)

Exact original lines 81–89 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, current bytes unchanged.

- `elementaryFactor_symmetric_pair`: actual E1(w)E1(-w)=1-w² by cancellation of the exponents.
- `symmetricIntegerDeviation`, `symmetricIntegerProduct`, `symmetricIntegerEntire`, `symmetricIntegerDeviation_bound`, `symmetricIntegerProduct_formula`: actual paired factors and product z times their tprod; indices n+1 begin at 1; exact closed-disk R²/(n+1)² bound.
- `symmetricIntegerProduct_converges`: standard p-series plus verified Theorem16.2 give actual compact-local uniform convergence of finite paired products and entire W.
- `symmetricIntegerEntire_derivative_zero`: actual product at origin is one, so derivative of z times product is one.
- `symmetricIntegerEntire_order`, `symmetricIntegerEntire_zero_iff`: each quadratic factor vanishes exactly at ±(n+1), with nonzero derivative there; distinct indices cannot have a common zero. The verified finite-prefix order formula thus gives precise order 1 at nonzero integers and 0 elsewhere. Multiplication by z gives precisely the remaining simple zero at origin.
- `symmetricIntegerEntire_nonnormalization`: actual exp(z)W(z) is entire with identical orders and derivative 1 at origin, but differs at z=1/2 since W(1/2)≠0 and exp(1/2)≠1. This verifies the stated nonuniqueness, not a sine identity.

Strict target 2715/2715; 22 independently replayed standard-axiom declarations (11 local and 11 precise dependencies).

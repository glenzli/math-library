# Normalized entire functions and bounded quotient (Exercise 16.4)

Exact original question 128–132, paired answer 1227–1233 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, current bytes identical.

- `normalizedEntireCounterexample`, `normalizedEntireCounterexample_properties`, `normalized_entire_counterexample_exists`: actual f=id and g=z·exp(z(z−1)). Both entire; actual analytic orders agree everywhere, both simple at zero, both derivatives at zero and values at one equal one. The two values differ at 2 because exp(2)>1. Every normalized-counterexample conclusion is verified.
- `equalOrderEntireQuotient`: genuine entire nonzero quotient for any equal-order entire f,g with g not identically zero. Actual local Taylor finite order factors cancel; at each point there is an analytic nonzero local ratio with f=g·ratio on a neighborhood. The actual global choice of ratio values agrees locally by continuity and uniqueness of limits on genuine punctured neighborhoods where the denominator is nonzero. Thus the actual global Q is entire and nonzero, f=gQ everywhere and Q=f/g on its actual original domain.
- `normalized_entire_bounded_quotient`: original bound on f/g at points where g≠0 extends to Q at all points via the punctured neighborhoods and continuous limit inequality. Liouville gives Q constant; evaluation at the normalized point 1 forces Q=1, hence f=g. Does not rely on the later Weierstrass factorization.

Strict selected target passed 2666/2666 before resource pause; source files unchanged, resumed independent audit only. 11 standard-axiom declarations independently replayed (five local, six exact Mathlib references).

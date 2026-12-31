# Entire Weierstrass factorization (Theorem 16.8)

Original theorem, proof and concluding qualification: `books/complex-analysis/16_infinite_products_and_weierstrass_factorization.md` lines 93–100 at `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`. Current source bytes match. Source anchor `h-d7b0ac99da95220a`.

- `entireZeros_finite_on_compacts`: actual locally finite zero set for nonzero entire f, via existence of a nontrivial punctured accumulation point in any infinite compact subset of zeros and the analytic identity theorem.
- `entireZeroOccurrences`, `entireZeroListing`: nonzero point/ordinal pairs strictly below the actual natural analytic order; finite on every closed disk, countable by integer-radius exhaustion. Finite-type equivalence or countably infinite equivalence with ℕ supplies genuine lists including empty list; fibers are equinumerous to Fin(actual order), and the infinite sequence meets the exact escape predicate.
- `entireFactorization_from_exact_orders`: use the independently verified actual nonvanishing global quotient for equal-order entire functions. On the simply connected whole plane its actual holomorphic logarithm exists; hence the entire identity holds pointwise.
- `weierstrassFactorization`: constructs P and H from f with full equal analytic orders, including at zero; P is precisely the actual finite product with z^m or the previously verified infinite Weierstrass product with z^m. Both branches close and include the zero-free case. There is no growth assumption, no uniqueness assumption, and no unproven entire nonzero quotient, enumeration, or factorization invoked.

Validation: selected target 3060/3060; 14 declarations independently audited with only propext, Classical.choice, Quot.sound. Source replay uses the pinned revision and matching current span.

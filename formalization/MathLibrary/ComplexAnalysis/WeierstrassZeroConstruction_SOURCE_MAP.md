# Weierstrass zero construction (Theorem 16.6)

Exact source lines 68–77 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current bytes match.

- `EscapingZeroSequence`: actual finiteness of the index set in every bounded closed disk centered at zero, equivalently the source's finiteness condition; includes multiplicities because indices, not distinct values, are counted.
- `weierstrassZeroDeviation`, `weierstrassZeroProduct`, `weierstrassZeroProduct_formula`: actual E_{n+1}(z/a_n) and its infinite product; n begins at zero, corresponding to source index n beginning at one.
- `weierstrassZero_normal`: a compact norm maximum gives R; eventually ‖a_n‖>2R by finiteness of the corresponding index set. The verified 16.5 estimate gives a summable geometric majorant 2e·2^{-n}, slightly coarser than the displayed source estimate but sufficient for exactly its regular convergence conclusion.
- `weierstrassZeroProduct_convergence`, `weierstrassZeroProduct_at_zero`: actual locally uniform limit of finite elementary products and entire function, using verified Theorem16.2. The product equals one at zero.
- `weierstrassZeroProduct_order`: scaled elementary factors have order 1 exactly at the actual prescribed point and 0 elsewhere. The finite prefix from 16.2 contains all indices realizing the point; its exact order sum equals actual ncard of the finite index set, including repeated zeros.
- `weierstrassZeroConstruction`: multiply by z^m, yielding the actual entire infinite product with order m at origin and exactly the prescribed multiplicities away from origin.
- `weierstrassFiniteConstruction`: actual polynomial z^m times finite product (including empty product) gives the same conclusion for finite lists, with the finite index filter counting repeated zeros.

Strict pinned selected target 2715/2715; independent 27 standard-axiom declaration replays (10 local, 17 exact dependencies). No later Weierstrass factorization theorem claimed.

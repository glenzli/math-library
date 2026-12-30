# Horizontal strip normalization and conformal radius (Exercise 13.1)

Exact exercise lines 106–110 and paired solution 1007–1019, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current spans exactly match.

- `horizontalStripDomain`, `stripExp`, `stripExpInverse`: the actual strip and actual scaled exponential with principal-logarithm inverse. `strip_exp_inverse_polar` verifies the exact paired-answer inverse expression.
- `horizontal_strip_exp_biholomorphic`: exponent imaginary-part bounds, positive real part, principal argument bounds, actual left/right identities and both holomorphic maps.
- `stripNormalizedMap`, `stripNormalizedInverse`, `horizontal_strip_normalized_biholomorphic`: actual normalized map and inverse; the verified right-half-plane square and slit-to-disk biholomorphisms compose and simplify exactly to the source's formula.
- `horizontal_strip_normalized_radius`: u(0)=1, u'(0)=π/(2h), F(0)=0, F'(0)=π/(4h) (positive), and conformal radius 4h/π.

Strict pinned single-target build and 20 standard-axiom declaration replays; complete original problem and paired solution.

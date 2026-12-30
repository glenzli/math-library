# Holomorphic primitives on simply connected domains (Proposition 13.2)

Original source lines 15–25, fixed revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current span exactly matches.

- `holomorphic_primitive_pullback_disk`: Given a genuine biholomorphism F,G, the function f(G(w))G′(w) is holomorphic on the actual unit disk. Use standard Mathlib `DifferentiableOn.isExactOn_ball` for its primitive Q. The true inverse identity G∘F=id on the open U gives G′(F(z))F′(z)=1; the chain rule supplies the actual derivative of Q∘F.
- `simply_connected_holomorphic_primitive`: for a proper simply connected open U, the independently verified normalized Riemann mapping theorem supplies actual F,G; for the entire complex plane directly reuse standard `Differentiable.isExactOn_univ`. Obtain a genuinely holomorphic P with pointwise `HasDerivAt P (f z) z`.

The alternative proof is noncircular: the preceding logarithm/root proof uses covering-space lifting, and the Riemann mapping theorem used that proof; neither depended on this proposition. Fully matches source statement. Strict pinned build, seven independent standard-axiom declaration replays.

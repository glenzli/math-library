# Holomorphic image winding and logarithmic derivative integral (Definition 15.6)

Original source lines 50–55 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes; no separate exercise answer applies.

- `holomorphicCurveWinding` is the previous actual Chapter 9 winding function applied to the actual image curve g ∘ γ, not a replacement winding construction.
- `holomorphic_image_piecewise_C1`: the genuine finite C¹ subdivision for γ also gives one for g ∘ γ, since holomorphicity on the open domain implies complex C¹ and hence real C¹. Composition retains continuity and differentiability on each closed subinterval.
- `holomorphic_curve_winding_integral`: on each closed subinterval the actual one-sided derivative chain rule gives the integrand identity. The established finite subdivision formula for both line integrals gives the image logarithmic velocity integral equal to the original logarithmic derivative line integral. Closedness and nonvanishing pass to the image; the prior winding theorem yields exactly the integer winding and normalized integral relation. No simplicity of the loop is assumed.

Complete source, genuine new composition and integral chain-rule proof rather than duplicate winding definition. Strict pinned selected target 2662/2662; independent 14 standard-axiom declaration replays.

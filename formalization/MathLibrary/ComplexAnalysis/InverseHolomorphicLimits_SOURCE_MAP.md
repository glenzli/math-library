# Inverse holomorphic functions on compact subsets of the limit image (Exercise 12.4)

Exact source chapter lines 105–109, solution lines 975–995, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `inverse_nearby_image_disk`: for actual holomorphic injective G, uniform closeness to f on a contained small closed disk and a nearby image point force the actual G-preimage into that disk. This uses the previously verified minimum-modulus zero-existence criterion and Mathlib's actual inverse-on-image.
- `inverse_holomorphic_locally_uniform_limit`: the actual limit is holomorphic and injective; a finite cover by image neighborhoods and simultaneous eventual estimates yield eventual inclusion of the entire compact subset in each approximating image, plus genuine uniform convergence of the actual inverse-on-image functions. Both preimages lie within a small common disk. No presumed general Hurwitz or Rouché theorem.

Strict pinned single-target build, exact source and paired solution, 11 standard-axiom declaration replays.

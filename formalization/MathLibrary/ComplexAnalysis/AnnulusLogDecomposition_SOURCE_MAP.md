# Winding and logarithmic decomposition on an annulus (Exercise 15.4)

Original question lines 105–109 (body 107), original paired answer lines 1165–1177 (body 1167–1175) at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes.

- `annulusLogStrip`, `annulus_exp_strip_iff`, `annulus_lift_holomorphic_log`: the actual strip between log r and log R is open, convex and simply connected. Its exponential image is precisely the actual annulus, and the latter is connected. The verified primitive logarithm theorem supplies an actual holomorphic H on this strip with exp H(w)=g(exp w).
- `annulus_log_increment`: H translated by 2πi and H with an appropriate integer multiple of 2πi added agree at one actual point and are lifts of the same function under the exponential covering. Exact standard lift uniqueness on the connected strip gives equality at every point.
- `annulus_winding_from_increment`: for each admissible s, the actual positively oriented circle is exp(log s+it). The imaginary part of the lifted H is a genuine continuous real argument of the image circle, and its terminal change is 2πk. The verified winding definition gives k for every radius.
- `annulus_logarithmic_decomposition`: prove corrected H(w)−kw is invariant under every integer shift. The actual function L(z)=H(log z)−k log z admits on every disk in the annulus a holomorphic representative obtained by replacing principal log with a genuine local holomorphic logarithm. The integer-period invariance gives equality on that disk, also across the principal-log cut. Exponentiating the identity gives g(z)=z^k exp L(z).
- `annulus_log_and_root_criterion`: Theorem 15.7 yields the necessary zero or integer divisibility condition on any admissible circle; L itself for k=0 and z^j exp(L/m) for k=mj are actual holomorphic witnesses of sufficiency.

Complete original exercise and paired-answer conclusions, using the alternative covering method rather than claiming to verify the suggested Laurent-series termwise argument. Strict pinned selected target 3071/3071; independent 26 standard-axiom declaration replays.

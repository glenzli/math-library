# Holomorphic covering inverse germs (Corollary 15.5)

Original source lines 42–44 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes; no separate exercise answer applies.

- `IsCoveringInverseGerm` describes a genuine local holomorphic representative into the source domain with right inverse identity and chosen value.
- `covering_holomorphic_inverse_germ_exists` uses the local injectivity of the actual covering of subtypes to obtain a locally injective open neighborhood in the source complex plane; the verified local multiplicity and inverse theorems supply the holomorphic inverse.
- `covering_inverse_germ_unique`: continuous representatives agreeing at the selected inverse point remain in a common open injectivity neighborhood, hence agree as actual neighborhood germs.
- `covering_inverse_germ_continuation`: the genuine topological path lift gives actual points in the source subtype. Select inverse germs at each point. Close to a given parameter, both the lift and a fixed holomorphic inverse representative remain in a common injectivity neighborhood and have equal covering image, so their inverse values and then germs agree. This supplies the earlier exact definition of analytic continuation on disks. It starts with the given local inverse germ; every germ, including the last, has the actual lift value.
- `covering_inverse_germ_homotopy`: each path of a fixed-endpoint homotopy admits this genuine continuation with the prescribed initial germ. The verified general fixed-endpoint analytic-continuation theorem gives equality of final transported germs.

Complete source. Strict pinned selected target 2905/2905; independent 13 standard-axiom declaration replays.

# Differential geometry — finite Riemannian distance on the original manifold

Proposition 12.1, exact primary source and original tangent/length/manifold contexts fixed at revision `37c3c1b29ead8fc126872ee508b73188422f7a03` in the JSONL.

- Uses actual Mathlib manifold tangent bundle, with a linear equivalence to the earlier genuine curve quotient and an explicit proof that each smooth representative's actual manifold derivative agrees with its class.
- The native continuous Riemannian bundle is the metric data, not an assumed distance. Norm equals the true square root of its inner product. Derivative within each closed piece gives continuous real speed by differentiability of the tangent map and continuity of the bundle inner product.
- Real closed-piece length is the actual integral of speed. Integrability on compact closed intervals and equality to native extended path length handle legitimate one-sided endpoints. The finite-piece predicate allows arbitrary finite positive pieces and differing derivatives at each join. Length is the true sum, independent of partition.
- Directly reuse Mathlib's standard Riemannian extended metric and topology theorem (including the local coordinate estimates and boundary exit proof). Finite dimensional Hausdorff manifold supplies local compactness/regularity. Connectedness makes the infinite-radius ball clopen and hence all distances finite.
- Native triangle and piece length identities estimate every competitor; true native near-minimizers are themselves admissible single pieces. This proves equality of the actual real infimum over all piecewise C¹ curves and the real-valued native distance. The resulting metric has the exact original manifold topology. No geodesic-flow result assumed.

Pinned Lean 4.29.1/Mathlib 5e932f97; isolated build, exact source/context, local anchor, standard axiom replay.

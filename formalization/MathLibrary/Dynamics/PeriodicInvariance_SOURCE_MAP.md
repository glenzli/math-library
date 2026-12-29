# Periodic dynamics: second independent batch

Original objects from `books/dynamical-systems` at
`37c3c1b29ead8fc126872ee508b73188422f7a03`; see the paired
`PeriodicInvariance_SOURCE_INDEX.jsonl` for precise Git byte spans and SHA-256
hashes. The previous LocalContraction batch is unchanged.

- Ch2 closed-interval fixed point: actual continuous self-map of the interval
  subtype (including a singleton); the auxiliary ambient function is only
  continuous on the given interval, exactly as needed. A genuinely interior
  fixed point lies between any two exchanged points.
- Ch2 bijective invariant sets: actual image, preimage and integer iterate
  characterization of a self-bijection on any type; no finiteness.
- Ch1 exercise on return times: the standard period and injective orbit
  assertions are directly reused. The actual continuous zero map on [0,1],
  initial point 1, all positive steps equal to 0 and nonperiodicity are proved.
- Ch2 exercise on period 6 and stride 4: exact four return/nonreturn hypotheses
  on an arbitrary self-map, six distinct actual iterate points, the two
  explicit cyclic transitions and minimal periods 3, disjointness and complete
  coverage of the original orbit.

Pinned Lean 4.29.1 and Mathlib
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`. Focused module compilation
and independent exact-source verifier replay passed: four source objects,
two paired exercises, seven declaration axiom reports, only propext,
Classical.choice and Quot.sound. No custom axioms, sorry or admit.
Four scoped Math Workspace anchored objects and four corresponding declarations,
zero unknown anchors and four locally captured current contracts. The
previous batch's files and module cache remain untouched. No whole-project
fresh build, shared umbrella/index modification, commit, or push.

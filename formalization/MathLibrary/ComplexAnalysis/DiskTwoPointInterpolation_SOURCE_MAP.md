# Disk two-point interpolation (Exercise 10.4)

Source: `books/complex-analysis/10_open_mapping_and_schwarz_pick.md`, lines 157–161; paired `SOLUTIONS.md`, lines 812–822, both exact byte spans from revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `DiskInterpolation`: actual holomorphic disk self-maps and prescribed point values.
- `diskInterpolation_exists_iff`: both directions, via the actual Möbius normalizations and linear map.
- `diskInterpolation_unique_iff`: existence plus uniqueness on the domain, equivalent to equality in the distance condition. Strict inequality uses an explicit nonzero real perturbation of the normalized linear function, distinct at half the nonzero sample point.
- Imported dependencies: previously validated `diskMobius_*`, `diskSchwarzPick_bounds`, and `schwarz_unit_rigidity`.

Validation: pinned Lean 4.29.1 / Mathlib 5e932f97, single module strict build; exact source/solution/axiom record `source-anchors/book-complex-analysis/disk-two-point-interpolation.jsonl`. The proof count is one source exercise and its paired answer, not the count of Lean helpers.

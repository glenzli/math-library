# Holomorphic open mapping (Corollary 10.2)

Exact source lines 29–31, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `holomorphic_open_mapping_connected`: directly uses Mathlib `AnalyticOnNhd.is_constant_or_isOpen` on the connected open domain, not a duplicate standard proof.
- `holomorphic_open_mapping_componentwise_iff`: for a holomorphic function on any open complex domain, the open-mapping property is equivalent to nonconstancy on every connected component. A constant component has nonopen singleton image; conversely every relative open component contributes open images by the standard theorem.

The current unstaged source expands the statement at the same lines, SHA256 `3399f955fcc4c6ef3364c7549828cdff89dc193ec12ade6cc05950bbcb2def3d`. Both committed and current statements are fully covered; the source edits are preserved untouched.

Strict pinned single-target build, exact source and 10 standard-axiom declaration replays.

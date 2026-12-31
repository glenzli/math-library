# Exponential and power covering sheets (Example 15.2)

Original example lines 13–25 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes; no separate exercise answer applies.

- `exponential_and_power_coverings`, `punctured_coverings_surjective`: exact standard Mathlib covering results, holomorphic functions, independent actual surjectivity on the punctured codomain (standard logarithm and algebraically closed root existence).
- `punctured_disk_holomorphic_log`: on any positive-radius disk contained in the punctured plane, the verified simply-connected logarithm theorem applies with the identity.
- `exponentialDiskBranch`, `exponential_disk_branches`: the actual integer-indexed inverse formulas; each has nonempty open image, a biholomorphic restriction, and each preimage point belongs to exactly one sheet. Exponential equality reduces the index to the exact integer shift.
- `powerDiskRoot`, `powerDiskBranch`, `power_disk_branches`: the actual m-th root formula with the primitive root ω, indexed by Fin m. Taking m-th powers gives the inverse identity; division by the nonzero base root and the standard primitive-root classification gives membership in exactly one sheet. Each image is nonempty, open and biholomorphic to the disk.
- `power_not_covering_at_zero`: on any open neighborhood of zero, choose distinct small a and ωa with equal m-th powers. The primitive root has norm one and differs from one. This contradicts local injectivity at zero for a covering.

Complete source. Strict pinned selected target 3050/3050; independent 26 standard-axiom declaration replays.

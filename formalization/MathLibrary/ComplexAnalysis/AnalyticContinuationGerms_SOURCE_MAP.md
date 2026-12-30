# Holomorphic germs, continuation along paths, fixed-path uniqueness (Definitions 14.1, 14.2; Proposition 14.3)

Exact source lines 9, 11–13, 15–17 at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current spans byte-identical.

- `IsHolomorphicGermAt`, `complex_germ_eq_iff_open`, `complexGermValue`, `complexGermValue_coe`, `same_value_different_holomorphic_germs`: reuse the actual Mathlib `Filter.Germ` neighborhood quotient instead of duplicating it, restrict to a genuinely holomorphic local representative within U, prove exact common-open-neighborhood equality, define value via quotient elimination and verify the source example of same value but different germs.
- `IsAnalyticContinuationAlong`, `continuation_germs_holomorphic`: genuine continuous path on the unit interval, dependent germ family with fixed initial germ, relative-open parameter neighborhoods on which one genuine holomorphic disk representative gives every germ; every germ is genuinely locally holomorphic. No imposed equality when two parameters revisit the same point.
- `continuation_disk_intersection_germ_eq`, `analytic_continuation_fixed_path_unique`: convex disk intersection is preconnected, and equality of germs at one point yields equality on the intersection by the identity theorem. The parameter equality set is clopen and contains zero; connected interval implies total equality of the dependent functions.

All three complete source objects proved, using exact standard germ and analytic-identity infrastructure, without merely re-proving the standard quotient. Strict pinned target and 15 standard-axiom declaration replays.

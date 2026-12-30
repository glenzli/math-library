# Annulus cannot be biholomorphic to the disk (Exercise 13.3)

Exact exercise lines 118–122 and paired solution 1029–1039, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`; current spans exactly match.

- `complexRoundAnnulus`: actual open circular annulus.
- `round_annulus_no_inverse_primitive`: on every annulus with positive inner radius, the actual circle of radius (r+R)/2 is a closed piecewise C¹ curve; a primitive of 1/z forces zero integral, contradicting the previously verified genuine value 2πi.
- `round_annulus_no_biholomorphic_disk`: a genuine biholomorphic inverse G is nonzero on the disk, so its logarithmic derivative G'/G is holomorphic and has a genuine primitive Q by the existing convex-domain theorem. The chain rule and genuine inverse identities give (Q∘F)'=1/z on the annulus, impossibility.

Complete original problem and paired solution, without using simple connectedness invariance. Strict pinned single-target build and 10 independent standard-axiom declaration replays.

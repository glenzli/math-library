# Descending roots from the annulus exponential covering (Exercise 15.5)

Original question lines 111–119 (body 113–117), original paired answer lines 1179–1190 (body 1181–1188) at revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`, exact current bytes.

- `annulusStripExponential`, `annulus_strip_exp_covering`: actual equality between the strip and full annulus preimage under exp. The exact standard covering restriction and subtype homeomorphism give the actual covering map; standard log gives its surjectivity and exp its holomorphicity. Previously accepted `annulus_lift_holomorphic_log` supplies actual H.
- `annulus_lift_log_derivative`: genuine derivative of any such H equals (g'(exp w)/g(exp w)) exp w. The equality exp H(w)=g(exp w) holds on an open neighborhood so its chain-rule derivatives agree.
- `annulus_lift_increment_given_winding`, `annulus_lift_increment_circle_integral`: the already-verified strip increment and actual continuous-argument winding formula identify the integer with the given admissible-circle winding k. The actual circle at radius exp(Re w) gives the same integer; the actual logarithmic derivative line integral is consequently the exact increment.
- `annulusCoverRoot`, `annulus_cover_root_descends_iff`: a descended J=exp(H/m) must agree at actual points separated by 2πi, forcing m|k through the exact exponential fiber. Conversely the annulus root criterion provides a global root and Theorem 15.7 allows it to be chosen agreeing with J at one point. On the connected strip J and h∘exp are actual continuous lifts under the punctured power covering, agreeing at this point; standard lift uniqueness makes them identical. Thus an actual holomorphic h descends as required.
- `annulus_descended_values_are_roots`: every descending function, even without assuming its holomorphicity, obeys the root equation by actual surjectivity and the explicit power identity.

Complete original exercise and paired-answer conclusions. Equivalent lifting uniqueness proof of sufficiency rather than duplicating local inverse construction. Strict pinned selected target 3072/3072; independent 28 standard-axiom declaration replays.

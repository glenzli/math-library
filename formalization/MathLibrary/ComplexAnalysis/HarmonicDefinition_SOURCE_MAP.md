# Harmonicity and harmonic conjugates (Definition 11.1)

Exact chapter lines 9–13, revision `62d4a8d36c3a80ee4cd777b3bcf6d0e2c4514d3a`.

- `InnerProductSpace.HarmonicOnNhd` and `HarmonicAt`: reused Mathlib predicates.
- `harmonicOnNhd_iff_complex_coordinate_laplacian`: equivalence of the standard Mathlib predicate with C² on the open set and the actual coordinate-direction Hessian trace D²u[1,1]+D²u[i,i]=0; Mathlib's explicit complex-plane Laplacian formula identifies the two expressions.
- `IsHarmonicConjugateOn` and `harmonicConjugateOn_iff_analytic`: real-pair relation by actual complex differentiability of u+iv, equivalently complex analytic on the open set.

Validation: pinned strict single-target build, exact source, nine declaration axiom replays, standard axioms only.

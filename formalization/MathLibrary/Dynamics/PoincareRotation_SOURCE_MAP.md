# Concrete annular rigid rotation and the tangency counterexample

Frozen source revision `37c3c1b29ead8fc126872ee508b73188422f7a03`.
One complete source object, counterexample 4.6 (chapter 4 lines 111–113),
with the actual Cartesian field from example 4.5 at λ=0.

- The Cartesian coordinate product is used as a real Banach space for
  differentiation; `planarRadius` explicitly uses the Euclidean radius
  sqrt(x₁²+x₂²), not its ambient product sup norm. The rotation is the
  actual trigonometric Cartesian rotation, continuously differentiable
  jointly in state and time, whose actual time derivative is J times
  state. Explicit trigonometric identities prove radius preservation
  and the composition law. `rigidAnnulusFlow` is an actual local-flow
  record with the full real time domain on every annular point, built
  directly, with every field verified, not an assumption.
- The vertical short line segment is contained in the annulus under the
  explicit sufficient condition 0<η≤ρ, and the actual derivative of
  h(x)=x₁−1 applied to the actual vector field at p is zero.
- The genuine rotation has the entire constant-period branch at T=2π.
  Direct trigonometric identities using arctan derive the claimed
  actual reflected point at T−2 arctan(s), for all real s. The final
  theorem produces, for arbitrary open neighborhoods N of p and I of
  T, a positive s with both actual section hits in N and both positive
  distinct times in I. All points belong to the annulus and both times
  are available in the actual full flow. This is the claimed failure
  of unique return in any window, not failure of all return branches.
- Counterexample complete; general λ radial example 4.5 and exercises
  4.1–4.2 are not counted. The Euclidean radius/rotation lemmas and
  genuine rigid flow are reusable for a further batch.

Independent kernel compilation and imported declaration axiom replay
with pinned Lean 4.29.1 and Mathlib 5e932f97, exact source index and
isolated stable anchor. All nine replayed declarations use only the
three standard Lean axioms. No blanket project build was needed or
claimed. No Git write or umbrella integration.

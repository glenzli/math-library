import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Flat.CategoryTheory

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace MathLibrary.HomologicalAlgebra

universe u

/-- Over a commutative ring, tensoring a projective resolution with a flat first
factor preserves its positive-degree exactness. -/
theorem isZero_tor_succ_of_flat_left {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) [Module.Flat R M] (n : ℕ) :
    IsZero (((Tor (ModuleCat R) (n + 1)).obj M).obj N) := by
  let P := ProjectiveResolution.of N
  change IsZero (((tensorLeft M).leftDerived (n + 1)).obj N)
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj (tensorLeft M) (n + 1))
  change IsZero ((((tensorLeft M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    P.complex).homology (n + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  change ((P.complex.sc (n + 1)).map (tensorLeft M)).Exact
  exact Module.Flat.lTensor_shortComplex_exact M (P.complex.sc (n + 1))
    (P.complex_exactAt_succ n)

/-- The first-variable derived tensor vanishes in positive degrees when the second
factor is flat. -/
theorem isZero_tor'_succ_of_flat_right {R : Type u} [CommRing R]
    (M N : ModuleCat.{u} R) [Module.Flat R N] (n : ℕ) :
    IsZero (((Tor' (ModuleCat R) (n + 1)).obj M).obj N) := by
  let P := ProjectiveResolution.of M
  change IsZero (((tensorRight N).leftDerived (n + 1)).obj M)
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj (tensorRight N) (n + 1))
  change IsZero ((((tensorRight N).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    P.complex).homology (n + 1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  change ((P.complex.sc (n + 1)).map (tensorRight N)).Exact
  exact Module.Flat.rTensor_shortComplex_exact N (P.complex.sc (n + 1))
    (P.complex_exactAt_succ n)

end MathLibrary.HomologicalAlgebra

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConicNucleus

/-- Homogeneous representatives with coordinates `(X,Y,Z)`. -/
abbrev Coordinates (F : Type*) := F × F × F

variable {F : Type*} [Field F]

/-- The quadratic polynomial defining the conic. -/
def quadratic (p : Coordinates F) : F := p.1 * p.2.2 + p.2.1 ^ 2

/-- The bilinear form obtained by polarizing `XZ + Y²` in characteristic two. -/
def polar : Coordinates F →ₗ[F] Coordinates F →ₗ[F] F :=
  LinearMap.mk₂' F F (fun u v => u.1 * v.2.2 + v.1 * u.2.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_def, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_def, smul_eq_mul]; ring)

theorem polar_apply (u v : Coordinates F) :
    polar u v = u.1 * v.2.2 + v.1 * u.2.2 := rfl

private theorem two_eq_zero [CharP F 2] : (2 : F) = 0 := CharP.cast_eq_zero F 2

/-- This bilinear form is the actual polarization of the given polynomial. -/
theorem polarization [CharP F 2] (u v : Coordinates F) :
    polar u v = quadratic (u + v) - quadratic u - quadratic v := by
  simp only [polar_apply, quadratic, Prod.fst_add, Prod.snd_add]
  linear_combination -(u.2.1 * v.2.1) * two_eq_zero (F := F)

/-- The radical consists exactly of the vectors of the form `(0,Y,0)`. -/
theorem radical_iff (u : Coordinates F) :
    (∀ v : Coordinates F, polar u v = 0) ↔ u.1 = 0 ∧ u.2.2 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [polar_apply] using h (0, 0, 1),
      by simpa [polar_apply] using h (1, 0, 0)⟩
  · rintro ⟨hX, hZ⟩ v
    simp [polar_apply, hX, hZ]

/-- The representative `(0,1,0)` of the nucleus. -/
def nucleus (F : Type*) [Field F] : Coordinates F := (0, 1, 0)

/-- The nucleus lies on every polar line and lies off the conic. -/
theorem nucleus_properties :
    quadratic (nucleus F) = 1 ∧ ∀ p : Coordinates F, polar p (nucleus F) = 0 := by
  constructor
  · simp [nucleus, quadratic]
  · intro p
    simp [nucleus, polar_apply]

/-- At any nonzero conic representative the polar is a nonzero linear form. -/
theorem tangent_form_nonzero {p : Coordinates F} (hp : p ≠ 0) (hq : quadratic p = 0) :
    ∃ v : Coordinates F, polar p v ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨hx, hz⟩ := (radical_iff p).1 h
  have hy : p.2.1 ^ 2 = 0 := by simpa [quadratic, hx] using hq
  have hy' : p.2.1 = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using hy)
  exact hp (Prod.ext hx (Prod.ext hy' hz))

/-- In the affine cone a polar line at a nonzero conic point meets the conic
only in scalar multiples of that point. -/
theorem tangent_conic_unique [CharP F 2] {p q : Coordinates F} (hp : p ≠ 0)
    (hpq : quadratic p = 0) (hqq : quadratic q = 0) (hpolar : polar p q = 0) :
    ∃ t : F, q = t • p := by
  rcases p with ⟨x, y, z⟩
  rcases q with ⟨a, b, c⟩
  change x * z + y ^ 2 = 0 at hpq
  change a * c + b ^ 2 = 0 at hqq
  change x * c + a * z = 0 at hpolar
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using hpq)
    subst y
    have hz : z ≠ 0 := fun hz => hp (by subst z; rfl)
    have ha : a = 0 := (mul_eq_zero.mp (by simpa using hpolar)).resolve_right hz
    subst a
    have hb : b = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using hqq)
    subst b
    refine ⟨c / z, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp
    · simp
    · exact (div_mul_cancel₀ c hz).symm
  · have hc : x * c = a * z := by
      linear_combination hpolar - (a * z) * two_eq_zero (F := F)
    have hb_sq : (x * b - a * y) ^ 2 = 0 := by
      linear_combination x ^ 2 * hqq + a ^ 2 * hpq - (x * a) * hpolar -
        (x * b * a * y) * two_eq_zero (F := F)
    have hb : x * b = a * y :=
      sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa [pow_two] using hb_sq))
    refine ⟨a / x, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact (div_mul_cancel₀ a hx).symm
    · change b = a / x * y
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hx).mpr (by simpa [mul_comm] using hb)
    · change c = a / x * z
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hx).mpr (by simpa [mul_comm] using hc)

/-- A line through an isotropic point whose direction is outside the polar
kernel has a second conic point. The displayed representative has coefficient
one on the second generator of the line. -/
theorem nonpolar_line_has_second_point [CharP F 2] {p u : Coordinates F}
    (hp : quadratic p = 0) (hpu : polar p u ≠ 0)
    (hu : ¬ ∃ t : F, u = t • p) :
    ∃ t : F, quadratic (u + t • p) = 0 ∧ ¬ ∃ b : F, u + t • p = b • p := by
  let t := -(quadratic u / polar p u)
  refine ⟨t, ?_, ?_⟩
  · have expand : quadratic (u + t • p) = quadratic u + t * polar p u + t ^ 2 * quadratic p := by
      simp only [quadratic, polar_apply, Prod.fst_add, Prod.snd_add, Prod.smul_def, smul_eq_mul]
      linear_combination (t * u.2.1 * p.2.1) * two_eq_zero (F := F)
    rw [expand, hp, mul_zero, add_zero]
    simp [t, neg_mul, div_mul_cancel₀ _ hpu]
  · rintro ⟨b, hb⟩
    apply hu
    refine ⟨b - t, ?_⟩
    rw [sub_smul, ← hb, add_sub_cancel_right]

/-- The polar line at `(s²,st,t²)` is `t² X + s² Z = 0`. -/
theorem parametrized_tangent_equation (s t : F) (v : Coordinates F) :
    polar (s ^ 2, s * t, t ^ 2) v = t ^ 2 * v.1 + s ^ 2 * v.2.2 := by
  simp only [polar_apply]
  ring

/-- No symmetric bilinear form has the given quadratic polynomial as its diagonal. -/
theorem no_symmetric_diagonal [CharP F 2] :
    ¬ ∃ B : Coordinates F →ₗ[F] Coordinates F →ₗ[F] F,
      (∀ u v, B u v = B v u) ∧ ∀ u, B u u = quadratic u := by
  rintro ⟨B, hsym, hdiag⟩
  let u : Coordinates F := (1, 0, 0)
  let v : Coordinates F := (0, 0, 1)
  have h := polarization u v
  rw [← hdiag (u + v), ← hdiag u, ← hdiag v] at h
  simp only [map_add, LinearMap.add_apply] at h
  have hsum : polar u v = B u v + B v u := by linear_combination h
  rw [hsym u v] at hsum
  have hz : B v u + B v u = 0 := by linear_combination (B v u) * two_eq_zero (F := F)
  have ho : polar u v = 1 := by simp [u, v, polar_apply]
  exact one_ne_zero (ho.symm.trans (hsum.trans hz))

end MathLibrary.Geometry.ConicNucleus

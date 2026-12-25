import MathLibrary.LinearAlgebra.SchurForms
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Complex numerical ranges

The quadratic values of a bounded complex operator on its unit sphere encode
supporting directions and distinguish the spectrum from its intervening values.
-/

namespace MathLibrary.LinearAlgebra.NumericalRange

open Set Metric Module Matrix
open scoped InnerProductSpace ComplexConjugate Matrix BigOperators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The complex values of the quadratic form on all unit vectors. -/
def numerical_range (T : E →L[ℂ] E) : Set ℂ :=
  {z | ∃ x : E, ‖x‖ = 1 ∧ ⟪x,T x⟫_ℂ = z}

theorem numerical_range_eq_image (T : E →L[ℂ] E) :
    numerical_range T = (fun x => ⟪x,T x⟫_ℂ) '' sphere (0 : E) 1 := by
  ext z
  simp only [numerical_range,mem_setOf_eq,mem_image,mem_sphere_zero_iff_norm]

/-- In finite dimensions the numerical range is compact. -/
theorem numerical_range_isCompact [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    IsCompact (numerical_range T) := by
  letI := FiniteDimensional.proper_rclike ℂ E
  rw [numerical_range_eq_image]
  exact (isCompact_sphere _ _).image (continuous_id.inner T.continuous)

/-- Multiplying an operator by a complex scalar multiplies its numerical range by that scalar. -/
theorem numerical_range_smul (T : E →L[ℂ] E) (c : ℂ) :
    numerical_range (c • T) = (fun z => c*z) '' numerical_range T := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,by rw [ContinuousLinearMap.smul_apply,inner_smul_right]⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,by rw [ContinuousLinearMap.smul_apply,inner_smul_right]⟩

/-- Adding a multiple of the identity translates the numerical range. -/
theorem numerical_range_add_scalar (T : E →L[ℂ] E) (c : ℂ) :
    numerical_range (T + c • ContinuousLinearMap.id ℂ E) = (fun z => z+c) '' numerical_range T := by
  have h (x : E) (hx : ‖x‖ = 1) :
      ⟪x,(T + c • ContinuousLinearMap.id ℂ E) x⟫_ℂ = ⟪x,T x⟫_ℂ + c := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
    simp
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(h x hx).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,h x hx⟩

/-- Unitary change of coordinates preserves every value of the numerical range. -/
theorem numerical_range_unitary_conjugation (T : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] F) :
    numerical_range ((U : E →L[ℂ] F) ∘L T ∘L (U.symm : F →L[ℂ] E)) = numerical_range T := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨U.symm y,by simpa only [U.symm.norm_map] using hy,?_⟩
    change ⟪U.symm y,T (U.symm y)⟫_ℂ = ⟪y,U (T (U.symm y))⟫_ℂ
    calc
      _ = ⟪U (U.symm y), U (T (U.symm y))⟫_ℂ := (U.inner_map_map _ _).symm
      _ = _ := by rw [U.apply_symm_apply]
  · rintro ⟨x,hx,rfl⟩
    refine ⟨U x,by simpa only [U.norm_map] using hx,?_⟩
    change ⟪U x,U (T (U.symm (U x)))⟫_ℂ = _
    rw [U.symm_apply_apply,U.inner_map_map]

/-- A nonzero eigenvector yields its eigenvalue as an actual unit-vector quadratic value. -/
theorem mem_numerical_range_of_eigenvector (T : E →L[ℂ] E) {x : E} {z : ℂ}
    (hx : x ≠ 0) (he : T x = z • x) : z ∈ numerical_range T := by
  let a : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
  let u := a • x
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖u‖ = 1 := by
    change ‖a • x‖ = _
    rw [norm_smul,show ‖a‖ = ‖x‖⁻¹ by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))],
      inv_mul_cancel₀ hxn.ne']
  have he' : T u = z • u := by
    unfold u
    rw [map_smul,he,smul_smul,smul_smul,mul_comm]
  refine ⟨u,hu,?_⟩
  rw [he',inner_smul_right,inner_self_eq_norm_sq_to_K,hu]
  simp

/-- A pair of operators has numerical ranges at Hausdorff distance at most the
operator norm of their difference. -/
theorem numerical_range_hausdorffDist_le (S T : E →L[ℂ] E) :
    hausdorffDist (numerical_range S) (numerical_range T) ≤ ‖S-T‖ := by
  have h (A B : E →L[ℂ] E) (x : E) (hx : ‖x‖ = 1) :
      dist ⟪x,A x⟫_ℂ ⟪x,B x⟫_ℂ ≤ ‖A-B‖ := by
    rw [dist_eq_norm,← inner_sub_right]
    change ‖⟪x,(A-B) x⟫_ℂ‖ ≤ _
    calc
      _ ≤ ‖x‖ * ‖(A-B) x‖ := norm_inner_le_norm _ _
      _ ≤ ‖A-B‖ := by simpa [hx] using (A-B).le_opNorm x
  apply hausdorffDist_le_of_mem_dist (norm_nonneg _)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,h S T x hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,by simpa only [norm_sub_rev] using h T S x hx⟩

/-- Adjoint interchanges the numerical range with its pointwise conjugate. -/
theorem numerical_range_adjoint [CompleteSpace E] (T : E →L[ℂ] E) :
    numerical_range T.adjoint = star '' numerical_range T := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_conj_symm (T x) x
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (inner_conj_symm (T x) x).symm

/-- The real coordinates encoded by two complex vector components. -/
noncomputable def sphere_coordinates (u v : ℂ) : ℝ × ℝ × ℝ :=
  (2 * (star u * v).re, 2 * (star u * v).im, Complex.normSq u - Complex.normSq v)

/-- The unit-sphere equation for the real coordinates of a complex unit pair. -/
def unit_sphere_equation (p : ℝ × ℝ × ℝ) : Prop :=
  p.1^2 + p.2.1^2 + p.2.2^2 = 1

/-- The complex unit vectors give precisely the full real unit sphere of
quadratic coordinates. -/
theorem exists_unit_pair_with_coordinates (p : ℝ × ℝ × ℝ) :
    (∃ u v : ℂ, Complex.normSq u + Complex.normSq v = 1 ∧ sphere_coordinates u v = p) ↔
      unit_sphere_equation p := by
  constructor
  · rintro ⟨u,v,h,rfl⟩
    have hm : Complex.normSq (star u * v) = Complex.normSq u * Complex.normSq v := by
      rw [Complex.normSq_mul]
      simp
    rw [Complex.normSq_apply] at hm
    change (2 * (star u*v).re)^2 + (2 * (star u*v).im)^2 +
      (Complex.normSq u - Complex.normSq v)^2 = _
    nlinarith [congrArg (· ^ 2) h]
  · rintro h
    rcases p with ⟨x,y,z⟩
    change x^2 + y^2 + z^2 = 1 at h
    have hz0 : -1 ≤ z := by nlinarith [sq_nonneg x,sq_nonneg y]
    by_cases hz : z = -1
    · have hx : x = 0 := by
        apply sq_eq_zero_iff.mp
        nlinarith [sq_nonneg y, sq_nonneg x]
      have hy : y = 0 := by
        apply sq_eq_zero_iff.mp
        nlinarith [sq_nonneg x,sq_nonneg y]
      refine ⟨0,1,by norm_num,?_⟩
      simp [sphere_coordinates,hx,hy,hz]
    · have hz' : 0 < 1 + z := by linarith [lt_of_le_of_ne hz0 (Ne.symm hz)]
      let a := √((1+z)/2)
      let v : ℂ := ⟨x/(2*a),y/(2*a)⟩
      have ha : 0 < a := Real.sqrt_pos_of_pos (by positivity)
      have ha2 : a^2 = (1+z)/2 := Real.sq_sqrt (by positivity)
      have hNv : Complex.normSq v = (1-z)/2 := by
        rw [Complex.normSq_apply]
        change (x/(2*a)) * (x/(2*a)) + (y/(2*a)) * (y/(2*a)) = _
        calc
          _ = (x^2+y^2)/(4*a^2) := by field_simp; ring
          _ = _ := by
            rw [show x^2+y^2=(1-z)*(1+z) by nlinarith,ha2]
            field_simp [hz'.ne']
            ring
      have hNa : Complex.normSq (a : ℂ) = a^2 := by simp [Complex.normSq_apply,pow_two]
      refine ⟨a,v,?_ ,?_⟩
      · rw [hNa,hNv,ha2]
        ring
      · unfold sphere_coordinates
        rw [hNa,hNv,ha2]
        have hstar : star (a : ℂ) = a := Complex.conj_ofReal a
        have hRe : 2 * (star (a : ℂ) * v).re = x := by
          rw [hstar,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
          change 2 * (a * (x/(2*a)) - 0 * (y/(2*a))) = x
          field_simp
          ring
        have hIm : 2 * (star (a : ℂ) * v).im = y := by
          rw [hstar,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
          change 2 * (a * (y/(2*a)) + 0 * (x/(2*a))) = y
          field_simp
          ring
        rw [hRe,hIm]
        congr 2
        ring

private theorem image_closedBall_eq_image_sphere {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    (L : X →ₗ[ℝ] Y) {v : X} (hv : v ≠ 0) (hLv : L v = 0) :
    L '' closedBall (0 : X) 1 = L '' sphere (0 : X) 1 := by
  refine le_antisymm ?_ (Set.image_mono sphere_subset_closedBall)
  rintro y ⟨x,hx,rfl⟩
  let e := ‖v‖⁻¹ • v
  have hne : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : ‖e‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hne.le),inv_mul_cancel₀ hne.ne']
  have hLe : L e = 0 := by
    change L (‖v‖⁻¹ • v) = 0
    rw [map_smul,hLv,smul_zero]
  have hxn : ‖x‖ ≤ 1 := by
    change dist x (0 : X) ≤ 1 at hx
    simpa only [dist_zero_right] using hx
  let a := ⟪x,e⟫_ℝ
  let b := √(a^2 + 1 - ‖x‖^2)
  let t := b-a
  have hb : b^2 = a^2 + 1 - ‖x‖^2 := by
    have hq : ‖x‖^2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg x) zero_le_one).mpr hxn
    exact Real.sq_sqrt (by linarith [sq_nonneg a])
  have hz : ‖x+t • e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_add_sq_real,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,
      real_inner_smul_right,one_pow]
    change ‖x‖^2 + 2 * (t*a) + t^2 = 1
    calc
      _ = ‖x‖^2 - a^2 + b^2 := by unfold t; ring
      _ = 1 := by rw [hb]; ring
  refine ⟨x+t • e,?_,?_⟩
  · change dist (x+t • e) (0 : X) = 1
    rwa [dist_zero_right]
  · rw [map_add,map_smul,hLe,smul_zero,add_zero]

private theorem complex_image_closedBall_eq_sphere
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ) :
    L '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      L '' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h := L.finrank_range_add_finrank_ker
  have hr := L.range.finrank_le
  rw [Complex.finrank_real_complex] at hr
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hpos : 0 < finrank ℝ L.ker := by omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact image_closedBall_eq_image_sphere L
    (by intro h; exact hv (Subtype.val_injective h)) (LinearMap.mem_ker.mp v.prop)

private noncomputable def sphere_vector (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1,p.2.1,p.2.2]

private theorem sphere_vector_surjective : Function.Surjective sphere_vector := by
  intro x
  refine ⟨(x 0,x 1,x 2),?_⟩
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [sphere_vector,Matrix.cons_val_two]

private theorem sphere_vector_mem_iff (p : ℝ × ℝ × ℝ) :
    sphere_vector p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ unit_sphere_equation p := by
  change dist (sphere_vector p) 0 = 1 ↔ _
  rw [dist_zero_right]
  have h : ‖sphere_vector p‖^2 = p.1^2 + p.2.1^2 + p.2.2^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [sphere_vector,Fin.sum_univ_three,Matrix.cons_val_two,Real.norm_eq_abs,sq_abs]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,one_pow,h]
  rfl

private noncomputable def real_coord (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  (LinearMap.proj j).comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap

/-- The real-linear part of a two-dimensional complex matrix quadratic form in sphere coordinates. -/
noncomputable def sphere_linear_image (A : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ :=
  (real_coord 0).smulRight ((A 0 1 + A 1 0)/2) +
    (real_coord 1).smulRight (Complex.I * (A 0 1 - A 1 0)/2) +
    (real_coord 2).smulRight ((A 0 0 - A 1 1)/2)

private theorem quadratic_two (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ) :
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![u,v]
    ⟪x, (Matrix.toEuclideanCLM (𝕜 := ℂ) A) x⟫_ℂ =
      A 0 0 * (Complex.normSq u : ℂ) + A 1 1 * (Complex.normSq v : ℂ) +
        A 0 1 * (star u * v) + A 1 0 * (star v * u) := by
  intro x
  change (A *ᵥ ![u,v]) ⬝ᵥ (star ![u,v]) = _
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Pi.star_apply]
  have hu : u * star u = (Complex.normSq u : ℂ) := Complex.mul_conj u
  have hv : v * star v = (Complex.normSq v : ℂ) := Complex.mul_conj v
  rw [← hu,← hv]
  ring

private theorem matrix_two_quadratic_sphere_image (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : ℂ) (h : Complex.normSq u + Complex.normSq v = 1) :
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![u,v]
    ⟪x,(Matrix.toEuclideanCLM (𝕜 := ℂ) A) x⟫_ℂ =
      (A 0 0 + A 1 1)/2 + sphere_linear_image A (sphere_vector (sphere_coordinates u v)) := by
  intro x
  rw [quadratic_two A u v]
  let z := star u * v
  have hRe := Complex.re_add_im z
  have hStar : (z.re : ℂ) - (z.im : ℂ) * Complex.I = star z := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  have hz : star v * u = star z := by simp [z,StarMul.star_mul,mul_comm]
  have h1 : (Complex.normSq u : ℂ) + (Complex.normSq v : ℂ) = 1 := by exact_mod_cast h
  change _ = (A 0 0+A 1 1)/2 +
    ((2*z.re : ℝ) • ((A 0 1+A 1 0)/2) +
      (2*z.im : ℝ) • (Complex.I * (A 0 1-A 1 0)/2) +
      (Complex.normSq u-Complex.normSq v) • ((A 0 0-A 1 1)/2))
  change A 0 0 * (Complex.normSq u : ℂ) + A 1 1 * (Complex.normSq v : ℂ) +
    A 0 1 * z + A 1 0 * (star v * u) =
    (A 0 0+A 1 1)/2 + (((2*z.re : ℝ) : ℂ) * ((A 0 1+A 1 0)/2) +
      ((2*z.im : ℝ) : ℂ) * (Complex.I * (A 0 1-A 1 0)/2) +
      ((Complex.normSq u-Complex.normSq v : ℝ) : ℂ) * ((A 0 0-A 1 1)/2))
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat]
  rw [hz]
  calc
    _ = A 0 0 * (Complex.normSq u : ℂ) + A 1 1 * (Complex.normSq v : ℂ) +
        A 0 1 * ((z.re : ℂ) + (z.im : ℂ)*Complex.I) +
        A 1 0 * ((z.re : ℂ) - (z.im : ℂ)*Complex.I) :=
      congrArg₂ (fun q q' => A 0 0 * (Complex.normSq u : ℂ) + A 1 1 * (Complex.normSq v : ℂ) +
        A 0 1 * q + A 1 0 * q') hRe.symm hStar.symm
    _ = _ := by linear_combination ((A 0 0 + A 1 1)/2) * h1

private theorem unit_vector_two_iff (u v : ℂ) :
    ‖(WithLp.toLp 2 ![u,v] : EuclideanSpace ℂ (Fin 2))‖ = 1 ↔
      Complex.normSq u + Complex.normSq v = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.norm_sq_eq,one_pow,Fin.sum_univ_two]
  norm_num [Complex.sq_norm]

/-- In two complex dimensions the numerical range is the translate of the
linear image of a filled real ball. -/
theorem numerical_range_two_eq_ball_image (A : Matrix (Fin 2) (Fin 2) ℂ) :
    numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) A) =
      (fun p => (A 0 0+A 1 1)/2 + sphere_linear_image A p) ''
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  change _ = ((fun z => (A 0 0+A 1 1)/2 + z) ∘ sphere_linear_image A) '' closedBall 0 1
  rw [Set.image_comp]
  rw [complex_image_closedBall_eq_sphere, ← Set.image_comp]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    let u := x 0
    let v := x 1
    have he : (WithLp.toLp 2 ![u,v] : EuclideanSpace ℂ (Fin 2)) = x := by
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> simp [u,v]
    have h := (unit_vector_two_iff u v).mp (he.symm ▸ hx)
    refine ⟨sphere_vector (sphere_coordinates u v),?_ ,?_⟩
    · exact (sphere_vector_mem_iff _).mpr ((exists_unit_pair_with_coordinates _).mp ⟨u,v,h,rfl⟩)
    · exact (he ▸ matrix_two_quadratic_sphere_image A u v h).symm
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,rfl⟩ := sphere_vector_surjective p
    obtain ⟨u,v,h,hq⟩ := (exists_unit_pair_with_coordinates q).mpr ((sphere_vector_mem_iff _).mp hp)
    refine ⟨WithLp.toLp 2 ![u,v], (unit_vector_two_iff u v).mpr h,?_⟩
    rw [matrix_two_quadratic_sphere_image A u v h,hq]
    rfl

/-- The numerical range is convex in two dimensions, since it is a translated
linear image of a closed ball. -/
theorem convex_numerical_range_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Convex ℝ (numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) A)) := by
  rw [numerical_range_two_eq_ball_image A]
  exact (convex_closedBall _ _).affine_image
    (AffineMap.mk (fun p => (A 0 0+A 1 1)/2 + sphere_linear_image A p)
      (sphere_linear_image A) (fun _ _ => by simp [add_comm,add_left_comm]))

/-- A filled ellipse with axes on the real and imaginary lines. This definition
includes the corresponding segment, disk, and point when axes coincide or vanish. -/
def ellipse_disk (r b : ℝ) : Set ℂ :=
  {z | ∃ p q : ℝ, p^2 + q^2 ≤ 1 ∧ z = ⟨r*p,b*q⟩}

private theorem sphere_vector_mem_closedBall (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := by
  change dist x 0 ≤ 1 ↔ _
  rw [dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq,one_pow,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]

/-- A real-centered triangular complex matrix whose off-diagonal entry is twice the short axis. -/
noncomputable def centered_triangle (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (↑(2*b) : ℂ); 0, -(a : ℂ)]

private theorem centered_triangle_image (a b : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (centered_triangle a b 0 0 + centered_triangle a b 1 1)/2 +
      sphere_linear_image (centered_triangle a b) x = ⟨a*x 2 + b*x 0,b*x 1⟩ := by
  let A := centered_triangle a b
  have hcenter : (A 0 0 + A 1 1)/2 = 0 := by
    simp [A,centered_triangle]
  have h₀ : (A 0 1 + A 1 0)/2 = (b : ℂ) := by
    norm_num [A,centered_triangle,Matrix.cons_val_two]
  have h₁ : Complex.I * (A 0 1 - A 1 0)/2 = Complex.I * (b : ℂ) := by
    norm_num [A,centered_triangle,Matrix.cons_val_two]
    ring
  have h₂ : (A 0 0 - A 1 1)/2 = (a : ℂ) := by
    norm_num [A,centered_triangle,Matrix.cons_val_two]
  change (A 0 0 + A 1 1)/2 +
    (x 0 • ((A 0 1 + A 1 0)/2) + x 1 • (Complex.I*(A 0 1 - A 1 0)/2) +
      x 2 • ((A 0 0-A 1 1)/2)) = _
  rw [hcenter,zero_add,h₀,h₁,h₂]
  simp only [Complex.real_smul]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem numerical_range_centered_triangle (a b : ℝ) :
    numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) (centered_triangle a b)) =
      ellipse_disk (√(a^2+b^2)) b := by
  rw [numerical_range_two_eq_ball_image]
  simp_rw [centered_triangle_image]
  let r := √(a^2+b^2)
  have hr2 : r^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  change (fun x : EuclideanSpace ℝ (Fin 3) => (⟨a*x 2+b*x 0,b*x 1⟩ : ℂ)) ''
    closedBall 0 1 = ellipse_disk r b
  ext z
  by_cases hr : r = 0
  · have ha : a = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg a,sq_nonneg b]
    have hb : b = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg a,sq_nonneg b]
    subst a
    subst b
    have hr' : r = 0 := hr
    simp only [zero_mul,add_zero]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨0,0,by norm_num,by simp [hr']⟩
    · rintro ⟨p,q,_,rfl⟩
      exact ⟨0,mem_closedBall_self (by norm_num),by simp [hr']⟩
  · constructor
    · rintro ⟨x,hx,rfl⟩
      let t := a*x 2 + b*x 0
      refine ⟨t/r,x 1,?_,?_⟩
      · have hball := (sphere_vector_mem_closedBall x).mp hx
        have hdiff : (x 0)^2 + (x 2)^2 ≤ 1 - (x 1)^2 := by linarith
        have ht : t^2 ≤ r^2 * ((x 0)^2+(x 2)^2) := by
          dsimp [t]
          rw [hr2]
          nlinarith [sq_nonneg (a*x 0-b*x 2)]
        rw [← le_sub_iff_add_le, div_pow, div_le_iff₀ (sq_pos_of_ne_zero hr)]
        exact (ht.trans (mul_le_mul_of_nonneg_left hdiff (sq_nonneg r))).trans_eq (mul_comm _ _)
      · apply Complex.ext
        · change t = r * (t/r)
          field_simp
        · rfl
    · rintro ⟨p,q,h,rfl⟩
      let x := sphere_vector (b*p/r,q,a*p/r)
      refine ⟨x,?_,?_⟩
      · apply (sphere_vector_mem_closedBall x).mpr
        change (b*p/r)^2 + q^2 + (a*p/r)^2 ≤ 1
        have he : (b*p/r)^2+q^2+(a*p/r)^2 = p^2+q^2 := by
          calc
            _ = (a^2+b^2)*p^2/r^2+q^2 := by
              field_simp
              ring
            _ = _ := by
              rw [← hr2]
              field_simp
        rwa [he]
      · apply Complex.ext
        · change a*(a*p/r)+b*(b*p/r) = r*p
          calc
            _ = (a^2+b^2)*p/r := by ring
            _ = _ := by rw [← hr2]; field_simp
        · rfl

private theorem norm_one_smul_inner (T : E →L[ℂ] E) (x : E) (c : ℂ) (hc : ‖c‖ = 1) :
    ⟪c • x,T (c • x)⟫_ℂ = ⟪x,T x⟫_ℂ := by
  have hs : star c * c = 1 := by
    rw [mul_comm]
    change c * conj c = 1
    rw [Complex.mul_conj,← Complex.sq_norm,hc]
    norm_num
  rw [map_smul, inner_smul_left,inner_smul_right]
  change star c * (c * _) = _
  rw [← mul_assoc,hs,one_mul]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private noncomputable def isometry_from_pair {v : Fin 2 → E} (h : Orthonormal ℂ v) :
    EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] E :=
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let L := b.toBasis.constr ℂ v
  L.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    have he : L ∘ ⇑b.toBasis = v := by
      funext j
      change b.toBasis.constr ℂ v (b.toBasis j) = v j
      rw [Basis.constr_basis]
    rw [he]
    exact h)

private theorem isometry_from_pair_apply {v : Fin 2 → E} (h : Orthonormal ℂ v) (a b : ℂ) :
    isometry_from_pair h (WithLp.toLp 2 ![a,b]) = a • v 0 + b • v 1 := by
  change (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.constr ℂ v (WithLp.toLp 2 ![a,b]) = _
  rw [Basis.constr_apply_fintype,Fin.sum_univ_two]
  rfl

/-- Toeplitz–Hausdorff convexity. The two states are evaluated in the same
isometric compression to their two-dimensional span whenever they are independent. -/
theorem convex_numerical_range [CompleteSpace E] (T : E →L[ℂ] E) :
    Convex ℝ (numerical_range T) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨x,hx,rfl⟩
  rcases hq with ⟨y,hy,rfl⟩
  let c := ⟪x,y⟫_ℂ
  let w := y-c • x
  by_cases hw : w = 0
  · have hy' : y = c • x := sub_eq_zero.mp hw
    have hc : ‖c‖ = 1 := by simpa [hy',norm_smul,hx] using hy
    rw [hy',norm_one_smul_inner T x c hc]
    have hs : a • ⟪x,T x⟫_ℂ + b • ⟪x,T x⟫_ℂ = ⟪x,T x⟫_ℂ := by
      calc
        _ = (a+b) • ⟪x,T x⟫_ℂ := (add_smul _ _ _).symm
        _ = _ := by
          rw [hab]
          exact one_smul ℝ _
    rw [hs]
    exact ⟨x,hx,rfl⟩
  · let d : ℂ := (‖w‖ : ℝ)
    let e := d⁻¹ • w
    have hd0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
    have hxd : ⟪x,w⟫_ℂ = 0 := by
      change ⟪x,y-c • x⟫_ℂ = 0
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
      simp [c]
    have hxe : ⟪x,e⟫_ℂ = 0 := by simp [e,inner_smul_right,hxd]
    have hex : ⟪e,x⟫_ℂ = 0 := by
      rw [show ⟪e,x⟫_ℂ = star ⟪x,e⟫_ℂ from (inner_conj_symm e x).symm,hxe]
      simp
    have he : ‖e‖ = 1 := by
      rw [show ‖e‖ = ‖d⁻¹‖ * ‖w‖ by exact norm_smul _ _,norm_inv]
      rw [show ‖d‖ = ‖w‖ by exact Complex.norm_of_nonneg (norm_nonneg w),inv_mul_cancel₀ hd0.ne']
    let v : Fin 2 → E := ![x,e]
    have hv : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [v,hxe,hex,inner_self_eq_norm_sq_to_K,hx,he]
    let U := isometry_from_pair hv
    let C := U.toContinuousLinearMap.adjoint ∘L T ∘L U.toContinuousLinearMap
    have hC (z : EuclideanSpace ℂ (Fin 2)) : ⟪z,C z⟫_ℂ = ⟪U z,T (U z)⟫_ℂ := by
      exact ContinuousLinearMap.adjoint_inner_right U.toContinuousLinearMap z (T (U z))
    have hsub : numerical_range C ⊆ numerical_range T := by
      intro z hz
      obtain ⟨g,hgn,hgz⟩ := hz
      exact ⟨U g, (U.norm_map g).trans hgn, (hC g).symm.trans hgz⟩
    let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1,0]
    let u₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![c,d]
    have hu₀ : U u₀ = x := by simp [U,u₀,isometry_from_pair_apply,v]
    have hu₁ : U u₁ = y := by
      rw [show U u₁ = c • x + d • e by simpa [U,u₁,v] using isometry_from_pair_apply hv c d]
      rw [show d • e = w by
        change d • (d⁻¹ • w) = _
        rw [smul_smul,mul_inv_cancel₀ hd,one_smul]]
      change c • x + (y-c • x) = y
      abel
    have hp' : ⟪x,T x⟫_ℂ ∈ numerical_range C := by
      refine ⟨u₀,?_,by rw [hC,hu₀]⟩
      rw [← U.norm_map,hu₀,hx]
    have hq' : ⟪y,T y⟫_ℂ ∈ numerical_range C := by
      refine ⟨u₁,?_,by rw [hC,hu₁]⟩
      rw [← U.norm_map,hu₁,hy]
    let M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm C
    have hM : Matrix.toEuclideanCLM (𝕜 := ℂ) M = C := by
      exact (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply C
    have hconv := convex_numerical_range_two M
    rw [hM] at hconv
    exact hsub (hconv hp' hq' ha hb hab)

/-- The Hermitian operator obtained by taking the real part in direction `w`. -/
noncomputable def support_operator [CompleteSpace E] (T : E →L[ℂ] E) (w : ℂ) :
    E →L[ℂ] E :=
  (1/2 : ℂ) • (star w • T + w • T.adjoint)

/-- The support value in direction `w`. For an angle θ take `w = exp (θ * I)`. -/
noncomputable def support_value (T : E →L[ℂ] E) (w : ℂ) : ℝ :=
  sSup ((fun z : ℂ => (star w*z).re) '' numerical_range T)

theorem support_operator_isSelfAdjoint [CompleteSpace E] (T : E →L[ℂ] E) (w : ℂ) :
    IsSelfAdjoint (support_operator T w) := by
  change star (support_operator T w) = support_operator T w
  simp [support_operator,star_smul,star_add,ContinuousLinearMap.star_eq_adjoint,add_comm]

theorem inner_support_operator [CompleteSpace E] (T : E →L[ℂ] E) (w : ℂ) (x : E) :
    ⟪x,support_operator T w x⟫_ℂ = ((star w * ⟪x,T x⟫_ℂ).re : ℂ) := by
  simp only [support_operator,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    inner_smul_right,inner_add_right,ContinuousLinearMap.adjoint_inner_right]
  rw [show ⟪T x,x⟫_ℂ = star ⟪x,T x⟫_ℂ from (inner_conj_symm (T x) x).symm]
  set z := ⟪x,T x⟫_ℂ
  change (1/2 : ℂ) * (star w*z+w*star z) = ((star w*z).re : ℂ)
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem numerical_range_nonempty [Nontrivial E] (T : E →L[ℂ] E) :
    (numerical_range T).Nonempty := by
  letI := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨x,hx⟩ := exists_norm_eq E zero_le_one
  exact ⟨_,x,hx,rfl⟩

theorem isGreatest_support_value [FiniteDimensional ℂ E] [Nontrivial E]
    (T : E →L[ℂ] E) (w : ℂ) :
    IsGreatest ((fun z : ℂ => (star w*z).re) '' numerical_range T) (support_value T w) := by
  let f := fun z : ℂ => (star w*z).re
  have hf : Continuous f := Complex.continuous_re.comp (continuous_const.mul continuous_id)
  obtain ⟨z,hz,hmax⟩ := (numerical_range_isCompact T).exists_isMaxOn
    (numerical_range_nonempty T) hf.continuousOn
  have hg : IsGreatest (f '' numerical_range T) (f z) := by
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hmax hv
  have he := hg.isLUB.csSup_eq (Set.image_nonempty.mpr (numerical_range_nonempty T))
  change IsGreatest (f '' numerical_range T) (sSup (f '' numerical_range T))
  rwa [he]

private theorem reApplyInnerSelf_support [CompleteSpace E]
    (T : E →L[ℂ] E) (w : ℂ) (x : E) :
    (support_operator T w).reApplyInnerSelf x = (star w*⟪x,T x⟫_ℂ).re := by
  change (⟪support_operator T w x,x⟫_ℂ).re = _
  rw [show ⟪support_operator T w x,x⟫_ℂ = star ⟪x,support_operator T w x⟫_ℂ
    from (inner_conj_symm (support_operator T w x) x).symm,inner_support_operator]
  simp

private theorem support_eigenvector_iff [FiniteDimensional ℂ E] [CompleteSpace E] [Nontrivial E]
    (T : E →L[ℂ] E) (w : ℂ) {x : E} (hx : ‖x‖ = 1) :
    (star w*⟪x,T x⟫_ℂ).re = support_value T w ↔
      support_operator T w x = (support_value T w : ℂ) • x := by
  have hs := isGreatest_support_value T w
  constructor
  · intro h
    have hxS : x ∈ sphere (0 : E) ‖x‖ := by simp
    have hm : IsMaxOn (support_operator T w).reApplyInnerSelf (sphere 0 ‖x‖) x := by
      intro y hy
      have hy' : ‖y‖ = 1 := by simpa [hx] using hy
      simp only [reApplyInnerSelf_support,h]
      exact hs.2 ⟨_,⟨y,hy',rfl⟩,rfl⟩
    have he := (support_operator_isSelfAdjoint T w).eq_smul_self_of_isLocalExtrOn (Or.inr hm.localize)
    have hr : (support_operator T w).rayleighQuotient x = support_value T w := by
      rw [ContinuousLinearMap.rayleighQuotient,reApplyInnerSelf_support,hx,h]
      norm_num
    simpa [hr] using he
  · intro he
    have hq := inner_support_operator T w x
    rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hx] at hq
    have hr := congrArg Complex.re hq
    simpa using hr.symm

/-- The actual support value is the largest real eigenvalue of the Hermitian
support operator, and its entire exposed face comes from the top eigenspace. -/
theorem support_value_eq_greatest_eigenvalue_and_face
    [FiniteDimensional ℂ E] [CompleteSpace E] [Nontrivial E] (T : E →L[ℂ] E) (w : ℂ) :
    IsGreatest {r : ℝ | Module.End.HasEigenvalue (support_operator T w : E →ₗ[ℂ] E) (r : ℂ)} (support_value T w) ∧
    {z ∈ numerical_range T | (star w*z).re = support_value T w} =
      {z | ∃ x : E, ‖x‖ = 1 ∧ support_operator T w x = (support_value T w : ℂ) • x ∧
        ⟪x,T x⟫_ℂ = z} := by
  have hs := isGreatest_support_value T w
  constructor
  · constructor
    · obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := hs.1
      have he := (support_eigenvector_iff T w hx).mp hz
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨?_,?_⟩
      · exact Module.End.mem_eigenspace_iff.mpr he
      · intro h0
        simp [h0] at hx
    · intro r hr
      obtain ⟨x,hx⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hr
      let d : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
      let y := d • x
      have hn : ‖y‖ = 1 := by
        rw [show ‖y‖ = ‖d‖*‖x‖ by exact norm_smul _ _,
          show ‖d‖ = ‖x‖⁻¹ by exact Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2)]
      have he : support_operator T w y = (r : ℂ) • y := by
        change support_operator T w (d • x) = (r : ℂ) • (d • x)
        have hr' : support_operator T w x = (r : ℂ) • x := hx.apply_eq_smul
        rw [map_smul,hr',smul_smul,smul_smul,mul_comm]
      have hq := inner_support_operator T w y
      rw [he,inner_smul_right,inner_self_eq_norm_sq_to_K,hn] at hq
      have hr' : r = (star w*⟪y,T y⟫_ℂ).re := by simpa using congrArg Complex.re hq
      exact hs.2 ⟨_,⟨y,hn,rfl⟩,hr'.symm⟩
  · ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      exact ⟨x,hx,(support_eigenvector_iff T w hx).mp hz,rfl⟩
    · rintro ⟨x,hx,he,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(support_eigenvector_iff T w hx).mpr he⟩

/-- Unitary matrix conjugation preserves the numerical range. -/
theorem numerical_range_matrix_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) (U*A*Uᴴ)) =
      numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) A) := by
  let L := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  have h : L U ∈ unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    Unitary.map_mem L hU
  let Q : unitary (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := ⟨L U,h⟩
  let e := Unitary.linearIsometryEquiv Q
  have he : L (U*A*Uᴴ) =
      (e : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ∘L L A ∘L
        (e.symm : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
    change L (U*A*star U) = _
    rw [map_mul,map_mul,map_star]
    rfl
  change numerical_range (L (U*A*Uᴴ)) = _
  rw [he,numerical_range_unitary_conjugation]

/-- The unit scalar giving the phase of a complex number, with phase 1 at zero. -/
noncomputable def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem norm_phase (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [phase,hz]
  · rw [phase,if_neg hz,norm_div,Complex.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem phase_mul_norm (z : ℂ) : phase z * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [phase,if_neg hz,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private theorem norm_one_mul_star (z : ℂ) (h : ‖z‖ = 1) : z * star z = 1 := by
  change z * conj z = 1
  rw [Complex.mul_conj,← Complex.sq_norm,h]
  norm_num

/-- The filled ellipse of an upper triangular two by two matrix, in its
original orientation. The two axes are the square root and norm in the
ellipse parameters, and the foci are `l₁` and `l₂`. -/
theorem numerical_range_upper_triangle (l₁ l₂ b : ℂ) :
    let m := (l₁+l₂)/2
    let δ := (l₁-l₂)/2
    numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) !![l₁,b;0,l₂]) =
      (fun z => phase δ * z + m) '' ellipse_disk (√(‖δ‖^2+(‖b‖/2)^2)) (‖b‖/2) := by
  intro m δ
  let u := phase δ
  let v := phase b
  let d := u⁻¹*v
  have hu : ‖u‖ = 1 := norm_phase δ
  have hd : ‖d‖ = 1 := by simp [d,norm_inv,hu,v,norm_phase]
  have hdstar : d * star d = 1 := norm_one_mul_star d hd
  have hud : u*d = v := by
    change u*(u⁻¹*v) = v
    rw [← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)),one_mul]
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![d,1]
  let S := centered_triangle ‖δ‖ (‖b‖/2)
  have hD : D ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,Matrix.mul_apply,Fin.sum_univ_two]
    exact hdstar
  have h₁ : u * (‖δ‖ : ℂ) + m = l₁ := by
    rw [phase_mul_norm δ]
    dsimp [δ,m]
    ring
  have h₂ : u * -(‖δ‖ : ℂ) + m = l₂ := by
    rw [mul_neg]
    rw [phase_mul_norm δ]
    dsimp [δ,m]
    ring
  have hb : u * (d * (‖b‖ : ℂ)) = b := by rw [← mul_assoc,hud,phase_mul_norm b]
  have hTriangle : (!![l₁,b;0,l₂] : Matrix (Fin 2) (Fin 2) ℂ) =
      u • (D*S*Dᴴ) + m • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,S,centered_triangle,Matrix.mul_apply,Fin.sum_univ_two,← mul_assoc]
    · change l₁ = u*d*(‖δ‖ : ℂ)*star d + m
      symm
      linear_combination h₁ + (u*(‖δ‖ : ℂ))*hdstar
    · have hβ : (2 * ((‖b‖ : ℝ) / 2)) = ‖b‖ := by ring
      have hβ' : 2 * ((‖b‖ : ℂ) / 2) = (‖b‖ : ℂ) := by exact_mod_cast hβ
      symm
      linear_combination hb + (u*d)*hβ'
    · simpa only [mul_neg] using h₂.symm
  change numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) !![l₁,b;0,l₂]) =
    (fun z => u*z + m) '' ellipse_disk _ _
  rw [hTriangle,map_add,map_smul,map_smul,map_one]
  change numerical_range (u • Matrix.toEuclideanCLM (𝕜 := ℂ) (D*S*Dᴴ) +
    m • ContinuousLinearMap.id ℂ _) = _
  rw [numerical_range_add_scalar,numerical_range_smul,numerical_range_matrix_unitary S D hD,
    numerical_range_centered_triangle,← Set.image_comp]
  rfl

/-- The eigenvalue foci in the rotated, translated coordinate system along
with the semiaxis formulas using the eigenvalue separation. -/
theorem ellipse_axes_and_foci (l₁ l₂ b : ℂ) :
    let m := (l₁+l₂)/2
    let δ := (l₁-l₂)/2
    let r := √(‖δ‖^2+(‖b‖/2)^2)
    r = (1/2)*√(‖l₁-l₂‖^2+‖b‖^2) ∧
    √(r^2-(‖b‖/2)^2) = ‖δ‖ ∧
    m+phase δ * (‖δ‖ : ℂ) = l₁ ∧ m-phase δ * (‖δ‖ : ℂ) = l₂ := by
  intro m δ r
  have hr2 : r^2 = ‖δ‖^2+(‖b‖/2)^2 := Real.sq_sqrt (by positivity)
  have hδ : ‖δ‖ = ‖l₁-l₂‖/2 := by dsimp [δ]; rw [norm_div]; norm_num
  refine ⟨?_,?_,?_,?_⟩
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [hr2,hδ,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  · rw [hr2,add_sub_cancel_right,Real.sqrt_sq (norm_nonneg _)]
  · rw [phase_mul_norm]
    dsimp [m,δ]
    ring
  · rw [phase_mul_norm]
    dsimp [m,δ]
    ring

/-- In any basis, a two by two matrix has the ellipse associated with the
triangular matrix in a genuine unitary Schur decomposition. -/
theorem numerical_range_schur_ellipse (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, ∃ l₁ l₂ b : ℂ,
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ A = U * !![l₁,b;0,l₂] * Uᴴ ∧
      numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) A) =
        (fun z => phase ((l₁-l₂)/2) * z + (l₁+l₂)/2) ''
          ellipse_disk ((1/2)*√(‖l₁-l₂‖^2+‖b‖^2)) (‖b‖/2) := by
  obtain ⟨U,S,hU,hA,_,hS,_⟩ := MathLibrary.LinearAlgebra.complex_schur A
  have h₀ : S 1 0 = 0 := hS (by decide : (0 : Fin 2) < 1)
  have hRepr : S = !![S 0 0,S 0 1;0,S 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀]
  rw [hRepr] at hA
  refine ⟨U,S 0 0,S 1 1,S 0 1,hU,hA,?_⟩
  rw [hA,numerical_range_matrix_unitary _ _ hU,numerical_range_upper_triangle]
  exact congrArg (fun r => (fun z => phase ((S 0 0-S 1 1)/2)*z+(S 0 0+S 1 1)/2) ''
    ellipse_disk r (‖S 0 1‖/2)) (ellipse_axes_and_foci (S 0 0) (S 1 1) (S 0 1)).1

private theorem quadratic_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ)
    (x : EuclideanSpace ℂ ι) :
    ⟪x,Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal v) x⟫_ℂ =
      ∑ i, Complex.normSq (x i) • v i := by
  change ((Matrix.diagonal v) *ᵥ x.ofLp) ⬝ᵥ star x.ofLp = _
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  change (v i * x i) * star (x i) = Complex.normSq (x i) • v i
  rw [mul_assoc,show x i * star (x i) = (Complex.normSq (x i) : ℂ) from Complex.mul_conj _]
  exact mul_comm _ _

/-- Diagonal operators have the entire convex hull of their diagonal entries as
numerical range. The empty input gives the empty convex hull. -/
theorem numerical_range_diagonal_eq_convexHull {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal v)) =
      convexHull ℝ (Set.range v) := by
  refine le_antisymm ?_ ?_
  · rintro z ⟨x,hx,rfl⟩
    have hw : ∑ i, Complex.normSq (x i) = 1 := by
      simpa [hx,Complex.sq_norm] using (EuclideanSpace.norm_sq_eq x).symm
    exact mem_convexHull_of_exists_fintype (fun i => Complex.normSq (x i)) v
      (fun i => Complex.normSq_nonneg _) hw (fun i => ⟨i,rfl⟩) (quadratic_diagonal v x).symm
  · apply convexHull_min _ (convex_numerical_range _)
    rintro z ⟨i,rfl⟩
    let e : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
    have hnorm : ‖e‖ = 1 := by simp [e]
    refine ⟨e,hnorm,?_⟩
    rw [quadratic_diagonal,Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e,hji]
    · simp

/-- The numerical range of a normal matrix is the convex hull of its genuine
unitary diagonal spectrum. -/
theorem numerical_range_normal_eq_convexHull {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : Aᴴ * A = A * Aᴴ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, ∃ v : Fin n → ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ A = U * Matrix.diagonal v * Uᴴ ∧
      numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) A) = convexHull ℝ (Set.range v) := by
  obtain ⟨U,v,hU,hAu⟩ := (MathLibrary.LinearAlgebra.complex_normal_iff_unitarily_diagonalizable A).mp hA
  refine ⟨U,v,hU,hAu,?_⟩
  rw [hAu,numerical_range_matrix_unitary _ _ hU,numerical_range_diagonal_eq_convexHull]

/-- The diagonal entries 1 and 4 give the full connecting segment. -/
theorem numerical_range_diag_one_four :
    numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (![1,4] : Fin 2 → ℂ))) =
      segment ℝ (1 : ℂ) 4 := by
  rw [numerical_range_diagonal_eq_convexHull]
  have hr : Set.range (![1,4] : Fin 2 → ℂ) = {1,4} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro h
      rcases h with (h | h)
      · exact ⟨0,h.symm⟩
      · rcases h with ⟨⟩
        exact ⟨1,rfl⟩
  rw [hr,convexHull_pair]
  rfl

private theorem quadratic_nilpotent_two (u v : ℂ) :
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![u,v]
    ⟪x,Matrix.toEuclideanCLM (𝕜 := ℂ) (!![0,2;0,0] : Matrix (Fin 2) (Fin 2) ℂ) x⟫_ℂ =
      2 * (star u*v) := by
  intro x
  rw [quadratic_two]
  simp

/-- The nilpotent example is a filled disk. The witness is constructed from
the quadratic coordinates with third coordinate `√(1 - ‖z‖²)`. -/
theorem numerical_range_nilpotent_unit_disk :
    numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) (!![0,2;0,0] : Matrix (Fin 2) (Fin 2) ℂ)) =
      closedBall (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    let u := x 0
    let v := x 1
    have he : (WithLp.toLp 2 ![u,v] : EuclideanSpace ℂ (Fin 2)) = x := by
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> simp [u,v]
    have hs := (unit_vector_two_iff u v).mp (he.symm ▸ hx)
    have hs' : ‖u‖^2+‖v‖^2=1 := by simpa only [Complex.sq_norm] using hs
    have hz := he ▸ quadratic_nilpotent_two u v
    change dist _ (0 : ℂ) ≤ 1
    rw [hz,dist_zero_right,norm_mul,norm_mul,Complex.norm_two,norm_star]
    nlinarith [sq_nonneg (‖u‖-‖v‖)]
  · intro hz
    have hzn : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    have hs : ‖z‖^2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hzn
    let r := √(1-‖z‖^2)
    have hr2 : r^2 = 1-‖z‖^2 := Real.sq_sqrt (sub_nonneg.mpr hs)
    have hcoords : unit_sphere_equation (z.re,z.im,r) := by
      change z.re^2+z.im^2+r^2 = 1
      rw [hr2,Complex.sq_norm,Complex.normSq_apply]
      ring
    obtain ⟨u,v,hunit,hcoord⟩ := (exists_unit_pair_with_coordinates _).mpr hcoords
    refine ⟨WithLp.toLp 2 ![u,v],(unit_vector_two_iff u v).mpr hunit,?_⟩
    rw [quadratic_nilpotent_two]
    apply Complex.ext
    · have h := congrArg Prod.fst hcoord
      simpa [sphere_coordinates,Complex.mul_re] using h
    · have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hcoord
      simpa [sphere_coordinates,Complex.mul_im] using h

/-- The direct sum operator on the actual Hilbert norm on the product. -/
noncomputable def orthogonal_sum (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ E F
  (e.symm : E × F →L[ℂ] WithLp 2 (E × F)) ∘L A.prodMap B ∘L
    (e : WithLp 2 (E × F) →L[ℂ] E × F)

private theorem inner_orthogonal_sum (A : E →L[ℂ] E) (B : F →L[ℂ] F) (x : WithLp 2 (E × F)) :
    ⟪x,orthogonal_sum A B x⟫_ℂ = ⟪x.fst,A x.fst⟫_ℂ + ⟪x.snd,B x.snd⟫_ℂ := rfl

private theorem inner_real_rescale (A : E →L[ℂ] E) (r : ℝ) (x : E) :
    ⟪(r : ℂ) • x,A ((r : ℂ) • x)⟫_ℂ = r^2 • ⟪x,A x⟫_ℂ := by
  rw [map_smul,inner_smul_left,inner_smul_right]
  change star (r : ℂ) * ((r : ℂ) * _) = _
  rw [show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r,Complex.real_smul,Complex.ofReal_pow]
  ring

private theorem exists_unit_rescale {x : E} (hx : x ≠ 0) :
    ∃ u : E, ‖u‖ = 1 ∧ x = (‖x‖ : ℂ) • u := by
  let r : ℂ := (‖x‖ : ℝ)
  let u := r⁻¹ • x
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  refine ⟨u,?_,?_⟩
  · change ‖r⁻¹ • x‖ = 1
    rw [norm_smul,norm_inv,show ‖r‖ = ‖x‖ from Complex.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  · change x = r • (r⁻¹ • x)
    rw [smul_smul,mul_inv_cancel₀ hr,one_smul]

/-- The numerical range of a direct sum is the convex hull of the union, also
when either component of the selected unit vector vanishes. -/
theorem numerical_range_orthogonal_sum [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    numerical_range (orthogonal_sum A B) =
      convexHull ℝ (numerical_range A ∪ numerical_range B) := by
  refine le_antisymm ?_ ?_
  · rintro z ⟨x,hx,rfl⟩
    have hnorm : ‖x.fst‖^2 + ‖x.snd‖^2 = 1 := by
      simpa [hx] using (WithLp.prod_norm_sq_eq_of_L2 x).symm
    rw [inner_orthogonal_sum]
    by_cases h₁ : x.fst = 0
    · have hy : ‖x.snd‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        simpa [h₁] using hnorm
      simp [h₁]
      exact subset_convexHull ℝ _ (Or.inr ⟨_,hy,rfl⟩)
    · by_cases h₂ : x.snd = 0
      · have hy : ‖x.fst‖ = 1 := by
          apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
          simpa [h₂] using hnorm
        simp [h₂]
        exact subset_convexHull ℝ _ (Or.inl ⟨_,hy,rfl⟩)
      · obtain ⟨u,hu,he⟩ := exists_unit_rescale h₁
        obtain ⟨v,hv,hf⟩ := exists_unit_rescale h₂
        have hE : ⟪x.fst,A x.fst⟫_ℂ = ‖x.fst‖^2 • ⟪u,A u⟫_ℂ := by
          conv_lhs => rw [he]
          exact inner_real_rescale A _ _
        have hF : ⟪x.snd,B x.snd⟫_ℂ = ‖x.snd‖^2 • ⟪v,B v⟫_ℂ := by
          conv_lhs => rw [hf]
          exact inner_real_rescale B _ _
        rw [hE,hF]
        let S : Set ℂ := numerical_range A ∪ numerical_range B
        have hu' : ⟪u,A u⟫_ℂ ∈ S := Or.inl ⟨u,hu,rfl⟩
        have hv' : ⟪v,B v⟫_ℂ ∈ S := Or.inr ⟨v,hv,rfl⟩
        exact (convex_convexHull ℝ S) (subset_convexHull ℝ S hu') (subset_convexHull ℝ S hv')
          (sq_nonneg _) (sq_nonneg _) hnorm
  · apply convexHull_min _ (convex_numerical_range _)
    rintro z (⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩)
    · let u : WithLp 2 (E × F) := WithLp.toLp 2 (x,0)
      refine ⟨u,?_,?_⟩
      · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖x‖^2+‖(0 : F)‖^2 = 1^2
        simp [hx]
      · rw [inner_orthogonal_sum]
        change ⟪x,A x⟫_ℂ + ⟪(0 : F),B 0⟫_ℂ = _
        simp
    · let v : WithLp 2 (E × F) := WithLp.toLp 2 (0,y)
      refine ⟨v,?_,?_⟩
      · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(0 : E)‖^2+‖y‖^2 = 1^2
        simp [hy]
      · rw [inner_orthogonal_sum]
        change ⟪(0 : E),A 0⟫_ℂ + ⟪y,B y⟫_ℂ = _
        simp

/-- The unit angle direction used by the source support function. -/
noncomputable def angle_direction (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ)*Complex.I)

private noncomputable def three_diagonal : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![-1,1,Complex.I]

private theorem quadratic_three_diagonal (x : EuclideanSpace ℂ (Fin 3)) :
    ⟪x,Matrix.toEuclideanCLM (𝕜 := ℂ) three_diagonal x⟫_ℂ =
      ⟨-Complex.normSq (x 0) + Complex.normSq (x 1),Complex.normSq (x 2)⟩ := by
  rw [three_diagonal,quadratic_diagonal,Fin.sum_univ_three]
  apply Complex.ext <;> simp [Matrix.cons_val_two]

private theorem mem_three_diagonal_iff (z : ℂ) :
    z ∈ numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) three_diagonal) ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c=1 ∧ z = ⟨-a+b,c⟩ := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,_,_,Complex.normSq_nonneg _,Complex.normSq_nonneg _,Complex.normSq_nonneg _,?_,
      quadratic_three_diagonal x⟩
    simpa [hx, Fin.sum_univ_three,Complex.sq_norm] using (EuclideanSpace.norm_sq_eq x).symm
  · rintro ⟨a,b,c,ha,hb,hc,hs,rfl⟩
    let x : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 ![(↑(√a) : ℂ), (↑(√b) : ℂ), (↑(√c) : ℂ)]
    have hx₀ : Complex.normSq (x 0) = a := by
      change Complex.normSq (↑(√a) : ℂ) = a
      rw [← Complex.sq_norm,Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ha]
    have hx₁ : Complex.normSq (x 1) = b := by
      change Complex.normSq (↑(√b) : ℂ) = b
      rw [← Complex.sq_norm,Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hb]
    have hx₂ : Complex.normSq (x 2) = c := by
      change Complex.normSq (↑(√c) : ℂ) = c
      rw [← Complex.sq_norm,Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hc]
    have hx : ‖x‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,
        Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,hx₀,hx₁,hx₂,hs,one_pow]
    exact ⟨x,hx,by rw [quadratic_three_diagonal,hx₀,hx₁,hx₂]⟩

/-- The upper support face of the diagonal triple is the point I. The lower
face is the whole segment from -1 to 1. -/
theorem numerical_range_diag_three_support_faces :
    let A := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (![-1,1,Complex.I] : Fin 3 → ℂ))
    let above := angle_direction (Real.pi/2)
    let below := angle_direction (-(Real.pi/2))
    support_value A above = 1 ∧ support_value A below = 0 ∧
      {z ∈ numerical_range A | (star above*z).re = support_value A above} = {Complex.I} ∧
      {z ∈ numerical_range A | (star below*z).re = support_value A below} =
        segment ℝ (-1 : ℂ) 1 := by
  intro A above below
  have hAbove : above = Complex.I := by
    simp [above,angle_direction,Complex.exp_pi_div_two_mul_I]
  have hBelow : below = -Complex.I := by
    simp [below,angle_direction,Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  change support_value (Matrix.toEuclideanCLM (𝕜 := ℂ) three_diagonal) above = 1 ∧ _
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) three_diagonal
  have hPos (z : ℂ) : (star above*z).re = z.im := by simp [hAbove,Complex.mul_re]
  have hNeg (z : ℂ) : (star below*z).re = - z.im := by simp [hBelow,Complex.mul_re]
  have hI : Complex.I ∈ numerical_range T :=
    (mem_three_diagonal_iff _).mpr ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by apply Complex.ext <;> norm_num⟩
  have hOne : (1 : ℂ) ∈ numerical_range T :=
    (mem_three_diagonal_iff _).mpr ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by apply Complex.ext <;> norm_num⟩
  have hMOne : (-1 : ℂ) ∈ numerical_range T :=
    (mem_three_diagonal_iff _).mpr ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by apply Complex.ext <;> norm_num⟩
  have ha := isGreatest_support_value T above
  have hb := isGreatest_support_value T below
  have ha' : support_value T above = 1 := by
    apply le_antisymm
    · obtain ⟨z,hz,he⟩ := ha.1
      obtain ⟨p,q,r,hp,hq,_,hs,rfl⟩ := (mem_three_diagonal_iff _).mp hz
      change (star above * (⟨-p+q,r⟩ : ℂ)).re = support_value T above at he
      rw [hPos] at he
      change r = support_value T above at he
      linarith
    · apply ha.2
      exact ⟨Complex.I,hI,by change (star above*Complex.I).re = 1; rw [hPos,Complex.I_im]⟩
  have hb' : support_value T below = 0 := by
    apply le_antisymm
    · obtain ⟨z,hz,he⟩ := hb.1
      obtain ⟨p,q,r,_,_,hr,_,rfl⟩ := (mem_three_diagonal_iff _).mp hz
      change (star below * (⟨-p+q,r⟩ : ℂ)).re = support_value T below at he
      rw [hNeg] at he
      change -r = support_value T below at he
      linarith
    · apply hb.2
      exact ⟨1,hOne,by change (star below*(1 : ℂ)).re = 0; rw [hNeg]; norm_num⟩
  change support_value T above = 1 ∧ support_value T below = 0 ∧ _
  refine ⟨ha',hb',?_,?_⟩
  · change {z ∈ numerical_range T | (star above*z).re = support_value T above} = {Complex.I}
    ext z
    change (z ∈ numerical_range T ∧ (star above*z).re = support_value T above) ↔ z = Complex.I
    rw [ha',hPos]
    constructor
    · rintro ⟨hz,he⟩
      obtain ⟨p,q,r,hp,hq,_,hs,rfl⟩ := (mem_three_diagonal_iff _).mp hz
      change r = 1 at he
      have hp0 : p = 0 := by linarith
      have hq0 : q = 0 := by linarith
      simp [hp0,hq0,he,Complex.ext_iff]
    · rintro rfl
      exact ⟨hI,Complex.I_im⟩
  · change {z ∈ numerical_range T | (star below*z).re = support_value T below} =
      segment ℝ (-1 : ℂ) 1
    ext z
    change (z ∈ numerical_range T ∧ (star below*z).re = support_value T below) ↔ _
    rw [hb',hNeg]
    constructor
    · rintro ⟨hz,he⟩
      obtain ⟨p,q,r,hp,hq,hr,hs,rfl⟩ := (mem_three_diagonal_iff _).mp hz
      change -r = 0 at he
      have hr0 : r = 0 := by linarith
      refine ⟨p,q,hp,hq,by linarith,?_⟩
      apply Complex.ext <;> simp [hr0]
    · rintro ⟨p,q,hp,hq,hs,hz⟩
      refine ⟨?_,?_⟩
      · rw [← hz]
        exact (convex_numerical_range T) hMOne hOne hp hq hs
      · rw [← hz]
        simp

private noncomputable def ellipse_example : Matrix (Fin 2) (Fin 2) ℂ := !![1,2;0,-1]

private noncomputable def ellipse_example_support (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w.re : ℂ),star w;w,-(w.re : ℂ)]

private theorem support_operator_ellipse_example (w : ℂ) :
    support_operator (Matrix.toEuclideanCLM (𝕜 := ℂ) ellipse_example) w =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (ellipse_example_support w) := by
  let L := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  change (1/2 : ℂ) • (star w • L ellipse_example + w • star (L ellipse_example)) =
    L (ellipse_example_support w)
  rw [← map_star,← map_smul,← map_smul,← map_add,← map_smul]
  refine congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => L M) ?_
  change (1/2 : ℂ) • (star w • ellipse_example + w • ellipse_exampleᴴ) = _
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [ellipse_example,ellipse_example_support,Complex.mul_re,Complex.mul_im] <;> ring

private theorem ellipse_example_support_square (w : ℂ) (hw : ‖w‖ = 1) :
    ellipse_example_support w * ellipse_example_support w =
      ((1+w.re^2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hw' : w*star w = 1 := norm_one_mul_star w hw
  have hw'' : star w*w = 1 := (mul_comm _ _).trans hw'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipse_example_support,Matrix.mul_apply,Fin.sum_univ_two]
  · change (w.re : ℂ)*(w.re : ℂ) + star w*w = _
    rw [hw'']
    ring
  · ring
  · ring
  · change w*star w + (w.re : ℂ) * (w.re : ℂ) = _
    rw [hw']
    ring

private theorem ellipse_example_quadratic (u v : ℂ) :
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![u,v]
    ⟪x,Matrix.toEuclideanCLM (𝕜 := ℂ) ellipse_example x⟫_ℂ =
      (Complex.normSq u : ℂ) - (Complex.normSq v : ℂ) + 2*(star u*v) := by
  intro x
  rw [quadratic_two]
  simp [ellipse_example,sub_eq_add_neg]

private theorem ellipse_example_direction_mem (w : ℂ) (hw : ‖w‖ = 1) :
    w ∈ numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) ellipse_example) := by
  let r := √(1/2 : ℝ)
  let u : ℂ := (r : ℝ)
  let v := u*w
  have hr : r^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hu : Complex.normSq u = 1/2 := by
    rw [← Complex.sq_norm,show ‖u‖ = r from Complex.norm_of_nonneg (Real.sqrt_nonneg _),hr]
  have hw2 : Complex.normSq w = 1 := by rw [← Complex.sq_norm,hw,one_pow]
  have hv : Complex.normSq v = 1/2 := by
    change Complex.normSq (u*w) = 1/2
    rw [Complex.normSq_mul,hu,hw2,mul_one]
  refine ⟨WithLp.toLp 2 ![u,v],(unit_vector_two_iff u v).mpr (by rw [hu,hv]; norm_num),?_⟩
  rw [ellipse_example_quadratic,hu,hv]
  have hhu : star u*u = (1/2 : ℂ) := by
    change conj u * u = _
    rw [mul_comm,Complex.mul_conj,hu]
    norm_num
  change (↑(1/2 : ℝ) : ℂ) - (↑(1/2 : ℝ) : ℂ) + 2*(star u*(u*w)) = w
  rw [← mul_assoc (star u) u w,hhu]
  norm_num
  ring

set_option maxHeartbeats 800000 in
private theorem ellipse_example_support_value (w : ℂ) (hw : ‖w‖ = 1) :
    support_value (Matrix.toEuclideanCLM (𝕜 := ℂ) ellipse_example) w = √(1+w.re^2) := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℂ) ellipse_example
  let H := support_operator A w
  let a := support_value A w
  let k : ℝ := 1+w.re^2
  have hH : H * H = (k : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) := by
    dsimp [H,A]
    rw [support_operator_ellipse_example,← map_mul,ellipse_example_support_square w hw]
    let L := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    change L ((k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (k : ℂ) • 1
    calc
      _ = (k : ℂ) • L (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
        L.toAlgEquiv.toLinearEquiv.map_smul (k : ℂ) 1
      _ = _ := by rw [map_one]
  have ha := (support_value_eq_greatest_eigenvalue_and_face A w).1.1
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  have he : H x = (a : ℂ) • x := hx.apply_eq_smul
  have hvec : ((a : ℂ)^2) • x = ((1+w.re^2 : ℝ) : ℂ) • x := by
    calc
      _ = H (H x) := by
        conv_rhs => rw [he]
        rw [map_smul,he,smul_smul,pow_two]
      _ = (H*H) x := rfl
      _ = _ := by rw [hH]; rfl
  have hasq : a^2 = 1+w.re^2 := by
    exact_mod_cast smul_left_injective ℂ hx.2 hvec
  have hLower : 1 ≤ a := by
    apply (isGreatest_support_value A w).2
    have hw' : star w*w = 1 := (mul_comm _ _).trans (norm_one_mul_star w hw)
    exact ⟨w,ellipse_example_direction_mem w hw,by change (star w*w).re = 1; rw [hw']; rfl⟩
  exact (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp
    (hasq.trans (Real.sq_sqrt (by positivity)).symm)

/-- The second exercise gives semiaxes √2 and 1, foci ±1, and the support
function computed independently from the square of its Hermitian matrix. -/
theorem numerical_range_ellipse_exercise (θ : ℝ) :
    let A := Matrix.toEuclideanCLM (𝕜 := ℂ) (!![1,2;0,-1] : Matrix (Fin 2) (Fin 2) ℂ)
    numerical_range A = ellipse_disk (√2) 1 ∧
      √((√2 : ℝ)^2 - 1^2) = 1 ∧
      support_value A (angle_direction θ) = √(1+(Real.cos θ)^2) := by
  intro A
  refine ⟨?_,?_,?_⟩
  · change numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) ellipse_example) = _
    have h : ellipse_example = centered_triangle 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [ellipse_example,centered_triangle]
    rw [h,numerical_range_centered_triangle]
    norm_num
  · rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  · change support_value (Matrix.toEuclideanCLM (𝕜 := ℂ) ellipse_example) (angle_direction θ) = _
    have hw : ‖angle_direction θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    rw [ellipse_example_support_value _ hw]
    rw [angle_direction,Complex.exp_ofReal_mul_I_re]

open Filter
open scoped Topology

/-- The support value as a function of the real direction angle. -/
noncomputable def angular_support (T : E →L[ℂ] E) (θ : ℝ) : ℝ :=
  support_value T (angle_direction θ)

private theorem numerical_range_norm_le (T : E →L[ℂ] E) {z : ℂ} (hz : z ∈ numerical_range T) :
    ‖z‖ ≤ ‖T‖ := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact (norm_inner_le_norm _ _).trans (by simpa [hx] using T.le_opNorm x)

private theorem support_eval_difference_le (T : E →L[ℂ] E) (u v : ℂ) {z : ℂ}
    (hz : z ∈ numerical_range T) :
    |(star u*z).re-(star v*z).re| ≤ ‖u-v‖ * ‖T‖ := by
  rw [← Complex.sub_re,← sub_mul,← star_sub]
  calc
    _ ≤ ‖star (u-v)*z‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by
      rw [norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_left (numerical_range_norm_le T hz) (norm_nonneg _)

private theorem tendsto_support_maximizers [FiniteDimensional ℂ E] [Nontrivial E]
    (T : E →L[ℂ] E) {w : ℝ → ℂ} {θ : ℝ} (hw : ContinuousAt w θ) {z : ℝ → ℂ}
    (hz : ∀ t, z t ∈ numerical_range T ∧ (star (w t)*z t).re = support_value T (w t))
    (hu : ∀ q ∈ numerical_range T, (star (w θ)*q).re = support_value T (w θ) → q = z θ) :
    Tendsto z (𝓝 θ) (𝓝 (z θ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := numerical_range T ∩ {q | ε ≤ dist q (z θ)}
  by_cases hK : K.Nonempty
  · have hC : IsCompact K := (numerical_range_isCompact T).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
    let f := fun q : ℂ => (star (w θ)*q).re
    have hf : Continuous f := Complex.continuous_re.comp (continuous_const.mul continuous_id)
    obtain ⟨q,hq,hmax⟩ := hC.exists_isMaxOn hK hf.continuousOn
    have hle : f q ≤ f (z θ) := by
      change f q ≤ (star (w θ)*z θ).re
      rw [(hz θ).2]
      exact (isGreatest_support_value T (w θ)).2 ⟨q,hq.1,rfl⟩
    have hlt : f q < f (z θ) := lt_of_le_of_ne hle (by
      intro he
      have hqe : q = z θ := hu q hq.1 (he.trans (hz θ).2)
      have hk : ε ≤ dist q (z θ) := hq.2
      rw [hqe,dist_self] at hk
      exact hε.not_ge hk)
    have hbound : Tendsto (fun t => ‖w t-w θ‖ * ‖T‖) (𝓝 θ) (𝓝 0) := by
      have h : ContinuousAt (fun t => ‖w t - w θ‖ * ‖T‖) θ :=
        ((hw.sub continuousAt_const).norm).mul continuousAt_const
      change Tendsto (fun t => ‖w t - w θ‖ * ‖T‖) (𝓝 θ) (𝓝 (‖w θ - w θ‖ * ‖T‖)) at h
      simpa only [sub_self,norm_zero,zero_mul] using h
    filter_upwards [hbound.eventually_lt_const (show 0 < (f (z θ)-f q)/2 by linarith)] with t ht
    by_contra! hfar
    have htK : z t ∈ K := ⟨(hz t).1,hfar⟩
    have hstep : f (z t) ≤ f q := hmax htK
    have hd₁ := abs_le.mp (support_eval_difference_le T (w t) (w θ) (hz t).1)
    have hd₂ := abs_le.mp (support_eval_difference_le T (w t) (w θ) (hz θ).1)
    have hdir : (star (w t)*z θ).re ≤ (star (w t)*z t).re := by
      rw [(hz t).2]
      exact (isGreatest_support_value T (w t)).2 ⟨_,(hz θ).1,rfl⟩
    change (star (w θ)*z t).re ≤ (star (w θ)*q).re at hstep
    change ‖w t-w θ‖*‖T‖ < ((star (w θ)*z θ).re-(star (w θ)*q).re)/2 at ht
    linarith [hd₁.2,hd₂.1,hstep,hdir]
  · filter_upwards with t
    by_contra! hfar
    exact hK ⟨z t,(hz t).1,hfar⟩

private theorem hasDerivAt_star_angle_direction (θ : ℝ) :
    HasDerivAt (fun t : ℝ => star (angle_direction t))
      (-Complex.I * star (angle_direction θ)) θ := by
  have hangle (t : ℝ) : Complex.exp ((t : ℂ)*(-Complex.I)) = star (angle_direction t) := by
    change _ = conj (Complex.exp ((t : ℂ)*Complex.I))
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  have hd := (((hasDerivAt_id (θ : ℂ)).mul_const (-Complex.I)).cexp).comp_ofReal
  convert hd using 1
  · funext t
    exact (hangle t).symm
  · rw [one_mul]
    change -Complex.I * star (angle_direction θ) = Complex.exp ((θ : ℂ)*(-Complex.I))*(-Complex.I)
    rw [hangle,mul_comm]

/-- If the exposed face consists of one point, the derivative of the support
function is its coordinate in the perpendicular direction. -/
theorem hasDerivAt_angular_support_of_unique [FiniteDimensional ℂ E] [Nontrivial E]
    (T : E →L[ℂ] E) (θ : ℝ) {q : ℂ} (hq : q ∈ numerical_range T)
    (hm : (star (angle_direction θ)*q).re = angular_support T θ)
    (hu : ∀ z ∈ numerical_range T, (star (angle_direction θ)*z).re = angular_support T θ → z = q) :
    HasDerivAt (angular_support T) (star (angle_direction θ)*q).im θ := by
  let w := angle_direction
  let f := fun t : ℝ => star (w t)
  let h := angular_support T
  let d := -Complex.I * f θ
  let Q := fun t : ℝ => slope f θ t
  have hw : Continuous w := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hzEx (t : ℝ) : ∃ z, z ∈ numerical_range T ∧ (f t*z).re = h t :=
    (isGreatest_support_value T (w t)).1
  choose z hz using hzEx
  have hzθ : z θ = q := hu (z θ) (hz θ).1 (hz θ).2
  have hzlim : Tendsto z (𝓝 θ) (𝓝 q) := by
    have hzlim' := tendsto_support_maximizers T hw.continuousAt hz (by
      intro y hy hy'
      exact (hu y hy hy').trans hzθ.symm)
    rwa [hzθ] at hzlim'
  have hQ : Tendsto Q (𝓝[≠] θ) (𝓝 d) := (hasDerivAt_star_angle_direction θ).tendsto_slope
  have hDQ : Tendsto (fun t => ‖Q t‖*‖z t-q‖) (𝓝[≠] θ) (𝓝 0) := by
    have hz0 : Tendsto (fun t => z t-q) (𝓝[≠] θ) (𝓝 (q-q)) :=
      (hzlim.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    simpa only [sub_self,norm_zero,mul_zero] using hQ.norm.mul hz0.norm
  have hfQ : Tendsto (fun t => (Q t*q).re) (𝓝[≠] θ) (𝓝 ((f θ*q).im)) := by
    have hprod := Complex.continuous_re.continuousAt.tendsto.comp (hQ.mul_const q)
    have hdq : (d*q).re = (f θ*q).im := by
      change ((-Complex.I * f θ)*q).re = _
      rw [mul_assoc]
      simp [Complex.mul_re]
    simpa [Function.comp_def,hdq] using hprod
  have hfQ_eq (t : ℝ) :
      (Q t*q).re = (t-θ)⁻¹ * ((f t*q).re-(f θ*q).re) := by
    change (slope f θ t * q).re = _
    rw [slope_def_module]
    change ((((↑((t-θ)⁻¹ : ℝ) : ℂ) * (f t-f θ))*q).re) = _
    rw [mul_assoc,sub_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re]
  have hbound (t : ℝ) : ‖slope h θ t - (Q t*q).re‖ ≤ ‖Q t‖*‖z t-q‖ := by
    have hl : (f t*q).re ≤ h t := (isGreatest_support_value T (w t)).2 ⟨q,hq,rfl⟩
    have hle : (f θ*z t).re ≤ h θ := (isGreatest_support_value T (w θ)).2 ⟨z t,(hz t).1,rfl⟩
    have hu' : h t - (f t*q).re ≤ ((f t-f θ)*(z t-q)).re := by
      rw [sub_mul,mul_sub,mul_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re]
      change (f θ*q).re = h θ at hm
      linarith [(hz t).2,hle,hm]
    have hseq : slope h θ t - (Q t*q).re = (t-θ)⁻¹ * (h t-(f t*q).re) := by
      rw [hfQ_eq,slope_def_module]
      change (f θ*q).re = h θ at hm
      rw [hm]
      change (t-θ)⁻¹ * (h t-h θ) - (t-θ)⁻¹ * ((f t*q).re-h θ) = _
      ring
    rw [hseq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
    calc
      _ ≤ |(t-θ)⁻¹| * ‖(f t-f θ)*(z t-q)‖ :=
        mul_le_mul_of_nonneg_left (hu'.trans (Complex.re_le_norm _)) (abs_nonneg _)
      _ = ‖Q t‖ * ‖z t-q‖ := by
        change |(t-θ)⁻¹| * _ = ‖slope f θ t‖ * _
        rw [slope_def_module,norm_smul,Real.norm_eq_abs,norm_mul,mul_assoc]
  have herr : Tendsto (fun t => slope h θ t - (Q t*q).re) (𝓝[≠] θ) (𝓝 0) :=
    squeeze_zero_norm hbound hDQ
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  simpa only [zero_add,sub_add_cancel] using herr.add hfQ

/-- A one-dimensional top eigenspace gives a single exposed point and the
support-function parametrization of that boundary point. -/
theorem angular_support_boundary_point_of_simple
    [FiniteDimensional ℂ E] [CompleteSpace E] [Nontrivial E]
    (T : E →L[ℂ] E) (θ : ℝ)
    (hsimple : finrank ℂ (Module.End.eigenspace
      (support_operator T (angle_direction θ) : E →ₗ[ℂ] E) (angular_support T θ : ℂ)) = 1) :
    ∃ q : ℂ, {z ∈ numerical_range T | (star (angle_direction θ)*z).re = angular_support T θ} = {q} ∧
      HasDerivAt (angular_support T) (star (angle_direction θ)*q).im θ ∧
      q = angle_direction θ * ((angular_support T θ : ℂ) + Complex.I * ((deriv (angular_support T) θ : ℝ) : ℂ)) := by
  let w := angle_direction θ
  let h := angular_support T θ
  let H := support_operator T w
  let S := Module.End.eigenspace (H : E →ₗ[ℂ] E) (h : ℂ)
  have hf := (support_value_eq_greatest_eigenvalue_and_face T w).2
  obtain ⟨q,hq,hm⟩ := (isGreatest_support_value T w).1
  have hqface : q ∈ {z ∈ numerical_range T | (star w*z).re = support_value T w} := ⟨hq,hm⟩
  rw [hf] at hqface
  obtain ⟨x,hxn,hxe,hxq⟩ := hqface
  have hx0 : x ≠ 0 := by
    intro hx
    simp [hx] at hxn
  have hxS : x ∈ S := Module.End.mem_eigenspace_iff.mpr hxe
  have hspan : ℂ ∙ x = S := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem x S).mpr hxS)
    rw [finrank_span_singleton hx0]
    exact hsimple.le
  have hunique {p : ℂ} (hp : p ∈ numerical_range T) (hm' : (star w*p).re = support_value T w) : p = q := by
    have hpface : p ∈ {z ∈ numerical_range T | (star w*z).re = support_value T w} := ⟨hp,hm'⟩
    rw [hf] at hpface
    obtain ⟨y,hyn,hye,hyq⟩ := hpface
    have hyS : y ∈ S := Module.End.mem_eigenspace_iff.mpr hye
    rw [← hspan] at hyS
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hyS
    have hcn : ‖c‖ = 1 := by
      have he : y = c • x := hc.symm
      simpa [he,norm_smul,hxn] using hyn
    rw [← hyq,← hxq,← hc,norm_one_smul_inner T x c hcn]
  have hd := hasDerivAt_angular_support_of_unique T θ hq hm (fun _ hp he => hunique hp he)
  refine ⟨q,?_,hd,?_⟩
  · ext y
    change (y ∈ numerical_range T ∧ (star w*y).re = support_value T w) ↔ y = q
    exact ⟨fun hy => hunique hy.1 hy.2,fun hy => hy.symm ▸ ⟨hq,hm⟩⟩
  · rw [hd.deriv]
    change q = w * ((h : ℂ) + Complex.I * ((star w*q).im : ℂ))
    have hnorm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    change (star w*q).re = h at hm
    rw [← hm,mul_comm Complex.I,Complex.re_add_im]
    rw [← mul_assoc,norm_one_mul_star w hnorm,one_mul]

/-- When the short semiaxis vanishes the filled ellipse is the real segment. -/
theorem ellipse_disk_zero_short_axis (r : ℝ) :
    ellipse_disk r 0 = segment ℝ (-(r : ℂ)) (r : ℂ) := by
  ext z
  constructor
  · rintro ⟨p,q,h,rfl⟩
    have hpL : -1 ≤ p := by nlinarith [sq_nonneg q]
    have hpU : p ≤ 1 := by nlinarith [sq_nonneg q]
    refine ⟨(1-p)/2,(1+p)/2,by linarith,by linarith,by ring,?_⟩
    apply Complex.ext <;> simp
    ring
  · rintro ⟨u,v,hu,hv,hs,rfl⟩
    have hL : -1 ≤ v-u := by linarith
    have hU : v-u ≤ 1 := by linarith
    have h : (v-u)^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hU) (by linarith : 0 ≤ 1+v-u)]
    refine ⟨v-u,0,by simpa using h,?_⟩
    apply Complex.ext <;> simp
    ring

/-- If the two lengths agree, the filled ellipse is the corresponding disk. -/
theorem ellipse_disk_equal_axes (r : ℝ) (hr : 0 ≤ r) :
    ellipse_disk r r = closedBall (0 : ℂ) r := by
  ext z
  rw [mem_closedBall_zero_iff]
  by_cases hz : r = 0
  · subst r
    constructor
    · rintro ⟨p,q,_,rfl⟩
      norm_num [Complex.norm_def,Complex.normSq_apply]
    · intro h
      have hz : z = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      exact ⟨0,0,by norm_num,hz.trans (by apply Complex.ext <;> norm_num)⟩
  · constructor
    · rintro ⟨p,q,h,rfl⟩
      apply (sq_le_sq₀ (norm_nonneg _) hr).mp
      rw [Complex.sq_norm,Complex.normSq_apply]
      calc
        _ = r^2*(p^2+q^2) := by change (r*p)*(r*p)+(r*q)*(r*q) = _; ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h (sq_nonneg r)
    · intro h
      have hsq : ‖z‖^2 ≤ r^2 := (sq_le_sq₀ (norm_nonneg _) hr).mpr h
      rw [Complex.sq_norm,Complex.normSq_apply] at hsq
      refine ⟨z.re/r,z.im/r,?_,?_⟩
      · rw [div_pow,div_pow,← add_div,div_le_iff₀ (sq_pos_of_ne_zero hz)]
        nlinarith
      · apply Complex.ext <;> change _ = r * (_ / r) <;> field_simp

/-- Every spectral value of a finite-dimensional operator, and hence its
entire convex hull, lies in the numerical range. -/
theorem convexHull_spectrum_subset_numerical_range [FiniteDimensional ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) :
    convexHull ℝ (spectrum ℂ (T : E →ₗ[ℂ] E)) ⊆ numerical_range T := by
  apply convexHull_min _ (convex_numerical_range T)
  intro z hz
  obtain ⟨x,hx⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  exact mem_numerical_range_of_eigenvector T hx.2 hx.apply_eq_smul

/-- For a normal matrix this inclusion is an equality for its actual spectrum. -/
theorem numerical_range_normal_spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : Aᴴ * A = A * Aᴴ) :
    numerical_range (Matrix.toEuclideanCLM (𝕜 := ℂ) A) = convexHull ℝ (spectrum ℂ A) := by
  obtain ⟨U,v,hU,hAu,hW⟩ := numerical_range_normal_eq_convexHull A hA
  let Q : unitary (Matrix (Fin n) (Fin n) ℂ) := ⟨U,hU⟩
  have hspec : spectrum ℂ A = spectrum ℂ (Matrix.diagonal v) := by
    rw [hAu]
    exact AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) Q).toAlgEquiv (Matrix.diagonal v)
  rwa [hspec,spectrum_diagonal]

private theorem support_operator_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ)
    (w : ℂ) :
    support_operator (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal v)) w =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i => ((star w * v i).re : ℂ)) := by
  let L := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  change (1/2 : ℂ) • (star w • L (Matrix.diagonal v) + w • star (L (Matrix.diagonal v))) = _
  rw [← map_star,← map_smul,← map_smul,← map_add,← map_smul]
  refine congrArg (fun M : Matrix ι ι ℂ => L M) ?_
  change (1/2 : ℂ) • (star w • Matrix.diagonal v + w • (Matrix.diagonal v)ᴴ) = _
  ext i j
  by_cases hij : i = j
  · subst j
    change (1/2 : ℂ) * (star w * Matrix.diagonal v i i +
      w * star (Matrix.diagonal v i i)) = (Matrix.diagonal fun k => ((star w * v k).re : ℂ)) i i
    rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The two support directions of the three-entry exercise expose the third
axis and the first coordinate plane as their respective largest eigenspaces. -/
theorem numerical_range_diag_three_top_eigenspaces (x : EuclideanSpace ℂ (Fin 3)) :
    let A := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal (![-1,1,Complex.I] : Fin 3 → ℂ))
    ((support_operator A (angle_direction (Real.pi/2))) x = x ↔ x 0 = 0 ∧ x 1 = 0) ∧
    ((support_operator A (angle_direction (-(Real.pi/2)))) x = 0 ↔ x 2 = 0) := by
  intro A
  have hAbove : angle_direction (Real.pi/2) = Complex.I := by
    simp [angle_direction,Complex.exp_pi_div_two_mul_I]
  have hBelow : angle_direction (-(Real.pi/2)) = -Complex.I := by
    simp [angle_direction,Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  change ((support_operator (Matrix.toEuclideanCLM (𝕜 := ℂ) three_diagonal) _) x = x ↔ _) ∧
    ((support_operator (Matrix.toEuclideanCLM (𝕜 := ℂ) three_diagonal) _) x = 0 ↔ _)
  rw [hAbove,hBelow,three_diagonal,support_operator_diagonal,support_operator_diagonal]
  have hU : (fun i => ((star Complex.I * (![-1,1,Complex.I] : Fin 3 → ℂ) i).re : ℂ)) =
      (![0,0,1] : Fin 3 → ℂ) := by
    funext j
    fin_cases j <;> norm_num [Matrix.cons_val_two,Complex.mul_re]
  have hD : (fun i => ((star (-Complex.I) * (![-1,1,Complex.I] : Fin 3 → ℂ) i).re : ℂ)) =
      (![0,0,-1] : Fin 3 → ℂ) := by
    funext j
    fin_cases j <;> norm_num [Matrix.cons_val_two,Complex.mul_re]
  rw [hU,hD]
  constructor
  · constructor
    · intro h
      have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
      exact ⟨by simpa [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal] using h0.symm,
        by simpa [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal] using h1.symm⟩
    · rintro ⟨h0,h1⟩
      apply WithLp.ofLp_injective
      funext j
      fin_cases j <;> simp [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal,Matrix.cons_val_two,h0,h1]
  · constructor
    · intro h
      have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
      simpa [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal,Matrix.cons_val_two] using h2
    · intro h2
      apply WithLp.ofLp_injective
      funext j
      fin_cases j <;> simp [Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal,Matrix.cons_val_two,h2]

end MathLibrary.LinearAlgebra.NumericalRange

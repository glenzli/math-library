import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialSphereArea
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped BigOperators InnerProductSpace

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- An ambient orthogonal transformation acts by an isometric equivalence of the true unit sphere. -/
def radialSphereOrthogonalAction {m : ℕ} (Q : 𝔼[m] ≃ₗᵢ[ℝ] 𝔼[m]) : 𝕊[m] ≃ᵢ 𝕊[m] where
  toEquiv :=
    { toFun := fun θ => ⟨Q θ.val, mem_sphere_zero_iff_norm.mpr
        (by rw [Q.norm_map, mem_sphere_zero_iff_norm.mp θ.property])⟩
      invFun := fun θ => ⟨Q.symm θ.val, mem_sphere_zero_iff_norm.mpr
        (by rw [Q.symm.norm_map, mem_sphere_zero_iff_norm.mp θ.property])⟩
      left_inv := fun θ => Subtype.ext (Q.symm_apply_apply θ.val)
      right_inv := fun θ => Subtype.ext (Q.apply_symm_apply θ.val) }
  isometry_toFun := by
    intro θ η
    exact Q.isometry θ.val η.val

private theorem radialSphereArea_eq_intrinsic (m : ℕ) :
    radialSphereArea m = (normalizedHausdorffMeasure m : Measure 𝕊[m]) := by
  ext B hB
  rw [radialSphereArea_apply]
  simp only [normalizedHausdorffMeasure, Measure.smul_apply]
  rw [isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by positivity : 0 ≤ (m : ℝ)))]

/-- Orthogonal transformations preserve the given normalized Hausdorff measure of the sphere. -/
theorem measurePreserving_radialSphereOrthogonalAction {m : ℕ}
    (Q : 𝔼[m] ≃ₗᵢ[ℝ] 𝔼[m]) :
    MeasurePreserving (radialSphereOrthogonalAction Q) (radialSphereArea m) (radialSphereArea m) := by
  rw [radialSphereArea_eq_intrinsic m]
  refine ⟨(radialSphereOrthogonalAction Q).continuous.measurable, ?_⟩
  simp only [normalizedHausdorffMeasure, Measure.map_smul,
    IsometryEquiv.map_hausdorffMeasure]

private theorem continuous_radialSphere_coord {m : ℕ} (i : Fin (m + 1)) :
    Continuous (fun θ : 𝕊[m] => θ.val i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) i).comp continuous_subtype_val

private theorem integrable_radialSphere_of_continuous {m : ℕ} {f : 𝕊[m] → ℝ} (hf : Continuous f) :
    Integrable f (radialSphereArea m) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def coordinateReflection {m : ℕ} (i : Fin (m + 1)) : 𝔼[m] ≃ₗᵢ[ℝ] 𝔼[m] :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j =>
    if j = i then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) else LinearIsometryEquiv.refl ℝ ℝ)

private theorem coordinateReflection_apply {m : ℕ} (i j : Fin (m + 1)) (x : 𝔼[m]) :
    coordinateReflection i x j = if j = i then -x j else x j := by
  rw [coordinateReflection, LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : j = i <;> simp [h]

private theorem integral_radialSphereArea_offDiagonal {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) :
    (∫ θ : 𝕊[m], θ.val i * θ.val j ∂radialSphereArea m) = 0 := by
  let Q := coordinateReflection i
  let e := radialSphereOrthogonalAction Q
  let f := fun θ : 𝕊[m] => θ.val i * θ.val j
  have hIntegral := (measurePreserving_radialSphereOrthogonalAction Q).integral_comp
    e.toHomeomorph.measurableEmbedding f
  have hSign : (fun θ => f (e θ)) = fun θ => -f θ := by
    funext θ
    change Q θ.val i * Q θ.val j = -(θ.val i * θ.val j)
    simp [Q, coordinateReflection_apply, Ne.symm hij]
  change (∫ θ, f (e θ) ∂radialSphereArea m) = ∫ θ, f θ ∂radialSphereArea m at hIntegral
  rw [hSign, integral_neg] at hIntegral
  change (∫ θ, f θ ∂radialSphereArea m) = 0
  linarith

private theorem integral_radialSphereArea_sq_eq_sq {m : ℕ} (i j : Fin (m + 1)) :
    (∫ θ : 𝕊[m], θ.val i ^ 2 ∂radialSphereArea m) =
      ∫ θ : 𝕊[m], θ.val j ^ 2 ∂radialSphereArea m := by
  let Q := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  let e := radialSphereOrthogonalAction Q
  have hSwap (θ : 𝕊[m]) : (e θ).val j = θ.val i := by
    change θ.val ((Equiv.swap i j).symm j) = θ.val i
    simp
  have h := (measurePreserving_radialSphereOrthogonalAction Q).integral_comp
    e.toHomeomorph.measurableEmbedding (fun θ => θ.val j ^ 2)
  change (∫ θ, (e θ).val j ^ 2 ∂radialSphereArea m) =
    ∫ θ : 𝕊[m], θ.val j ^ 2 ∂radialSphereArea m at h
  simpa only [hSwap] using h

private theorem integral_radialSphereArea_sq {m : ℕ} (i : Fin (m + 1)) :
    (∫ θ : 𝕊[m], θ.val i ^ 2 ∂radialSphereArea m) =
      (radialSphereArea m).real univ / ((m + 1 : ℕ) : ℝ) := by
  have hSum : (∑ j : Fin (m + 1), ∫ θ : 𝕊[m], θ.val j ^ 2 ∂radialSphereArea m) =
      (radialSphereArea m).real univ := by
    rw [← integral_finset_sum _ (fun j _ =>
      integrable_radialSphere_of_continuous ((continuous_radialSphere_coord j).pow 2))]
    calc
      _ = ∫ _ : 𝕊[m], (1 : ℝ) ∂radialSphereArea m := by
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        change (∑ j : Fin (m + 1), θ.val j ^ 2) = 1
        rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp θ.property, one_pow]
      _ = _ := by simp [integral_const]
  simp_rw [integral_radialSphereArea_sq_eq_sq (j := i)] at hSum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  exact (eq_div_iff (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)).mpr (by simpa [mul_comm] using hSum)

/-- The mixed coordinate moments vanish and each diagonal coordinate moment is the same
fraction of the actual area of the unit sphere. -/
theorem integral_radialSphereArea_coord_mul_coord {m : ℕ} (i j : Fin (m + 1)) :
    (∫ θ : 𝕊[m], θ.val i * θ.val j ∂radialSphereArea m) =
      if i = j then (radialSphereArea m).real univ / ((m + 1 : ℕ) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    simpa only [if_pos rfl, ← pow_two] using integral_radialSphereArea_sq i
  · simpa only [if_neg hij] using integral_radialSphereArea_offDiagonal hij

private theorem euclidean_inner_eq_sum_coordinate_mul {m : ℕ} (a b : 𝔼[m]) :
    ⟪a, b⟫_ℝ = ∑ i, a i * b i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm (b i) (a i)

/-- Bilinear covariance on the sphere with its actual normalized Hausdorff measure. -/
theorem radial_sphere_inner_product_integral (m : ℕ) (a b : 𝔼[m]) :
    (∫ θ : 𝕊[m], ⟪a, θ.val⟫_ℝ * ⟪b, θ.val⟫_ℝ ∂radialSphereArea m) =
      ((radialSphereArea m).real univ / ((m + 1 : ℕ) : ℝ)) * ⟪a, b⟫_ℝ := by
  let c := (radialSphereArea m).real univ / ((m + 1 : ℕ) : ℝ)
  let F (i j : Fin (m + 1)) (θ : 𝕊[m]) := (a i * b j) * (θ.val i * θ.val j)
  have hInt (i j : Fin (m + 1)) : Integrable (F i j) (radialSphereArea m) :=
    integrable_radialSphere_of_continuous
      (continuous_const.mul ((continuous_radialSphere_coord i).mul (continuous_radialSphere_coord j)))
  have hRow (i : Fin (m + 1)) :
      (∑ j : Fin (m + 1), (a i * b j) * (∫ θ : 𝕊[m], θ.val i * θ.val j ∂radialSphereArea m)) =
        c * (a i * b i) := by
    rw [Finset.sum_eq_single i]
    · rw [integral_radialSphereArea_coord_mul_coord, if_pos rfl]
      exact mul_comm _ _
    · intro j _ hji
      simp [integral_radialSphereArea_coord_mul_coord, Ne.symm hji]
    · simp
  calc
    _ = ∫ θ : 𝕊[m], ∑ i, ∑ j, F i j θ ∂radialSphereArea m := by
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      simp only [euclidean_inner_eq_sum_coordinate_mul, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [F]
      ring
    _ = ∑ i, ∑ j, (a i * b j) * (∫ θ : 𝕊[m], θ.val i * θ.val j ∂radialSphereArea m) := by
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum _ (fun j _ => hInt i j)]
      simp only [F, integral_const_mul]
    _ = _ := by
      rw [euclidean_inner_eq_sum_coordinate_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hRow i

end MathLibrary.GeometricMeasureTheory

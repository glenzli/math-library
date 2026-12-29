import MathLibrary.GeometricMeasureTheory.RadialGraphVolume.RadialSphereArea

noncomputable section

open MeasureTheory Metric Set

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- The actual antipodal map on the Euclidean unit sphere. -/
def radialSphereAntipodal {m : ℕ} (θ : 𝕊[m]) : 𝕊[m] :=
  ⟨-θ.val, mem_sphere_zero_iff_norm.mpr (norm_neg θ.val ▸ (mem_sphere_zero_iff_norm.mp θ.prop))⟩

private theorem radialSphereAntipodal_isometry (m : ℕ) : Isometry (@radialSphereAntipodal m) :=
  fun x y => (isometry_neg : Isometry (fun z : 𝔼[m] => -z)) x.val y.val

private theorem radialSphereArea_eq_intrinsic (m : ℕ) :
    radialSphereArea m = (normalizedHausdorffMeasure m : Measure 𝕊[m]) := by
  ext B hB
  rw [radialSphereArea_apply]
  have h : Isometry (fun θ : 𝕊[m] => (θ : 𝔼[m])) := isometry_subtype_coe
  simp only [normalizedHausdorffMeasure, Measure.smul_apply,
    h.hausdorffMeasure_image (Or.inl (by positivity : 0 ≤ (m : ℝ))) B]

private theorem radialSphereAntipodal_measurePreserving (m : ℕ) :
    MeasurePreserving (@radialSphereAntipodal m) (radialSphereArea m) (radialSphereArea m) := by
  have hIso := radialSphereAntipodal_isometry m
  have hSurj : Function.Surjective (@radialSphereAntipodal m) := fun x =>
    ⟨radialSphereAntipodal x, Subtype.ext (neg_neg x.val)⟩
  have hRange : range (@radialSphereAntipodal m) = univ := Set.range_eq_univ.mpr hSurj
  refine ⟨hIso.continuous.measurable, ?_⟩
  simp only [radialSphereArea_eq_intrinsic, normalizedHausdorffMeasure, Measure.map_smul,
    hIso.map_hausdorffMeasure (Or.inr hSurj), hRange, Measure.restrict_univ]

private theorem radial_sphere_integral_odd (m : ℕ) (g : 𝕊[m] → 𝔼[m])
    (hOdd : ∀ θ, g (radialSphereAntipodal θ) = -g θ) : (∫ θ, g θ ∂radialSphereArea m) = 0 := by
  have h := (radialSphereAntipodal_measurePreserving m).integral_comp
    (radialSphereAntipodal_isometry m).isClosedEmbedding.measurableEmbedding g
  simp only [hOdd, integral_neg] at h
  let v : 𝔼[m] := ∫ θ, g θ ∂radialSphereArea m
  have hz : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h.symm
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

/-- The first vector moment of the actual sphere area measure vanishes. -/
theorem radial_sphere_position_integral_zero (m : ℕ) :
    (∫ θ : 𝕊[m], (θ : 𝔼[m]) ∂radialSphereArea m) = 0 :=
  radial_sphere_integral_odd m (fun θ => θ.val) (fun _ => rfl)

/-- Multiplying position by an antipodally even weight still gives zero vector integral. -/
theorem radial_sphere_position_integral_even_weight {m : ℕ} (w : 𝕊[m] → ℝ)
    (hEven : ∀ θ, w (radialSphereAntipodal θ) = w θ) :
    (∫ θ, w θ • (θ : 𝔼[m]) ∂radialSphereArea m) = 0 := by
  apply radial_sphere_integral_odd
  intro θ
  change w (radialSphereAntipodal θ) • (-θ.val) = -(w θ • θ.val)
  rw [hEven, smul_neg]

end MathLibrary.GeometricMeasureTheory

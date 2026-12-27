import MathLibrary.Topology.CompactIsometryGroup

/-!
# Bi-invariance of the uniform metric on the isometry group
-/

open Set Metric

namespace MathLibrary.Topology.IsometryBiinvariance

open MathLibrary.Topology.CompactIsometryGroup

variable {X : Type*} [MetricSpace X] [CompactSpace X]

noncomputable local instance uniformMetricInst : MetricSpace (X ≃ᵢ X) := uniformMetric X

/-- Math Workspace anchor: h-359c49db472c078b
Left multiplication preserves the uniform metric on the isometry group. -/
theorem uniform_dist_mul_left (h f g : X ≃ᵢ X) :
    dist (h * f) (h * g) = dist f g := by
  simp only [uniform_dist_eq_iSup, IsometryEquiv.mul_apply, h.dist_eq]

/-- Math Workspace anchor: h-359c49db472c078b
Right multiplication preserves the uniform metric, by surjectivity. -/
theorem uniform_dist_mul_right (h f g : X ≃ᵢ X) :
    dist (f * h) (g * h) = dist f g := by
  rw [uniform_dist_eq_iSup, uniform_dist_eq_iSup]
  simp only [IsometryEquiv.mul_apply]
  change sSup (range (fun x => dist (f (h x)) (g (h x)))) =
    sSup (range (fun x => dist (f x) (g x)))
  congr 1
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨h x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := h.surjective x
    exact ⟨y, rfl⟩

/-- Math Workspace anchor: h-359c49db472c078b
Inversion preserves the uniform metric as well. -/
theorem uniform_dist_inv (f g : X ≃ᵢ X) :
    dist f⁻¹ g⁻¹ = dist f g := by
  calc
    dist f⁻¹ g⁻¹ = dist (f * f⁻¹) (f * g⁻¹) :=
      (uniform_dist_mul_left f f⁻¹ g⁻¹).symm
    _ = dist ((f * f⁻¹) * g) ((f * g⁻¹) * g) :=
      (uniform_dist_mul_right g (f * f⁻¹) (f * g⁻¹)).symm
    _ = dist g f := by simp [mul_assoc]
    _ = dist f g := dist_comm _ _

end MathLibrary.Topology.IsometryBiinvariance

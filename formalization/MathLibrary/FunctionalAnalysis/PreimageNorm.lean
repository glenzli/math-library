import MathLibrary.FunctionalAnalysis.QuantitativeOpenMappingAndInverses
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# The infimum of preimage norms

For a surjective continuous linear map, the infimum over the fiber is the
quotient norm transported by the first isomorphism theorem. The open mapping
ball estimate gives the upper comparison with the original target norm.
-/

open Function Set

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The infimum of the norms of all preimages of `y`. -/
noncomputable def preimageNorm (T : X →L[𝕜] Y) (y : Y) : ℝ :=
  sInf ((fun x : X => ‖x‖) '' (T ⁻¹' {y}))

private theorem preimageNorm_values_bddBelow (T : X →L[𝕜] Y) (y : Y) :
    BddBelow ((fun x : X => ‖x‖) '' (T ⁻¹' {y})) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact norm_nonneg x

private theorem preimageNorm_values_nonempty (T : X →L[𝕜] Y) (hT : Surjective T) (y : Y) :
    ((fun x : X => ‖x‖) '' (T ⁻¹' {y})).Nonempty := by
  obtain ⟨x, hx⟩ := hT y
  exact ⟨‖x‖, x, hx, rfl⟩

/-- The actual infimum agrees with the norm of its class in the quotient by the kernel. -/
theorem preimageNorm_eq_quotientNorm (T : X →L[𝕜] Y) (hT : Surjective T) (y : Y) :
    preimageNorm T y = ‖(T.toLinearMap.quotKerEquivOfSurjective hT).symm y‖ := by
  let e := T.toLinearMap.quotKerEquivOfSurjective hT
  have hfiber : {x : X | (Submodule.Quotient.mk x : X ⧸ LinearMap.ker T.toLinearMap) = e.symm y} =
      T ⁻¹' {y} := by
    ext x
    change (Submodule.Quotient.mk x : X ⧸ LinearMap.ker T.toLinearMap) = e.symm y ↔ T x = y
    rw [e.eq_symm_apply]
    rfl
  have hnorm : ‖e.symm y‖ = Metric.infDist (0 : X) (T ⁻¹' {y}) := by
    exact (QuotientAddGroup.norm_eq_infDist
      (S := (LinearMap.ker T.toLinearMap).toAddSubgroup) (e.symm y)).trans
        (congrArg (Metric.infDist (0 : X)) hfiber)
  change preimageNorm T y = ‖e.symm y‖
  rw [hnorm]
  simp only [preimageNorm, Metric.infDist_eq_iInf, dist_zero_left, sInf_image']

theorem preimageNorm_nonneg (T : X →L[𝕜] Y) (hT : Surjective T) (y : Y) : 0 ≤ preimageNorm T y := by
  rw [preimageNorm_eq_quotientNorm T hT]
  exact norm_nonneg _

/-- With `p` as norm, the target satisfies the norm axioms for its original vector operations. -/
theorem preimageNorm_core (T : X →L[𝕜] Y) (hT : Surjective T) :
    letI : Norm Y := ⟨preimageNorm T⟩
    NormedSpace.Core 𝕜 Y := by
  letI : IsClosed (LinearMap.ker T.toLinearMap : Set X) := T.isClosed_ker
  let e := T.toLinearMap.quotKerEquivOfSurjective hT
  have h (y : Y) : preimageNorm T y = ‖e.symm y‖ := preimageNorm_eq_quotientNorm T hT y
  letI : Norm Y := ⟨preimageNorm T⟩
  refine ⟨⟨preimageNorm_nonneg T hT, ?_, ?_⟩, ?_⟩
  · intro a y
    change preimageNorm T (a • y) = ‖a‖ * preimageNorm T y
    simp only [h, map_smul, norm_smul]
  · intro y z
    change preimageNorm T (y + z) ≤ preimageNorm T y + preimageNorm T z
    simp only [h, map_add]
    exact norm_add_le _ _
  · intro y
    change preimageNorm T y = 0 ↔ y = 0
    rw [h, norm_eq_zero, ← e.symm.map_zero]
    exact e.symm.injective.eq_iff

theorem preimageNorm_le_preimage (T : X →L[𝕜] Y) (x : X) : preimageNorm T (T x) ≤ ‖x‖ :=
  csInf_le (preimageNorm_values_bddBelow T (T x)) ⟨x, rfl, rfl⟩

theorem norm_le_opNorm_mul_preimageNorm (T : X →L[𝕜] Y) (hT : Surjective T) (y : Y) :
    ‖y‖ ≤ ‖T‖ * preimageNorm T y := by
  by_cases hzero : ‖T‖ = 0
  · obtain ⟨x, rfl⟩ := hT y
    simpa only [hzero, zero_mul] using T.le_opNorm x
  · have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    rw [mul_comm, ← div_le_iff₀ hpos, preimageNorm]
    refine le_csInf (preimageNorm_values_nonempty T hT y) ?_
    rintro _ ⟨x, hx, rfl⟩
    change T x = y at hx
    rw [div_le_iff₀ hpos, ← hx, mul_comm]
    exact T.le_opNorm x

/-- A strict bound on the infimum yields a preimage with norm below that bound. -/
theorem preimageNorm_lt_iff (T : X →L[𝕜] Y) (hT : Surjective T) (y : Y) (r : ℝ) :
    preimageNorm T y < r ↔ ∃ x, T x = y ∧ ‖x‖ < r := by
  rw [preimageNorm, csInf_lt_iff (preimageNorm_values_bddBelow T y) (preimageNorm_values_nonempty T hT y)]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hr⟩
    exact ⟨x, hx, hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨‖x‖, ⟨x, hx, rfl⟩, hr⟩

/-- Exercise 8.2: the image of the open ball is the strict sublevel set of `p`.

Math Workspace anchor: h-94290bd4c15f49a1
-/
theorem preimageNorm_image_ball (T : X →L[𝕜] Y) (hT : Surjective T) (r : ℝ) :
    T '' Metric.ball (0 : X) r = {y : Y | preimageNorm T y < r} := by
  ext y
  rw [mem_setOf_eq, preimageNorm_lt_iff T hT, mem_image]
  simp only [Metric.mem_ball, dist_zero_right, and_comm]

theorem preimageNorm_bounds_of_ball (T : X →L[𝕜] Y) (hT : Surjective T) {c : ℝ} (hc : 0 < c)
    (hball : ∀ r > 0, Metric.ball (0 : Y) (c * r) ⊆ T '' Metric.ball (0 : X) r) (y : Y) :
    ‖y‖ / (1 + ‖T‖) ≤ preimageNorm T y ∧ preimageNorm T y ≤ ‖y‖ / c := by
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < 1 + ‖T‖)]
    calc
      ‖y‖ ≤ ‖T‖ * preimageNorm T y := norm_le_opNorm_mul_preimageNorm T hT y
      _ = preimageNorm T y * ‖T‖ := mul_comm _ _
      _ ≤ preimageNorm T y * (1 + ‖T‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (preimageNorm_nonneg T hT y)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    have hrpos : 0 < r := (div_nonneg (norm_nonneg y) hc.le).trans_lt hr
    have hy : y ∈ Metric.ball (0 : Y) (c * r) := by
      rw [Metric.mem_ball, dist_zero_right, mul_comm c r]
      exact (div_lt_iff₀ hc).1 hr
    have hymem := hball r hrpos hy
    rw [preimageNorm_image_ball T hT] at hymem
    exact (show preimageNorm T y < r from hymem).le

/-- The original norm and the preimage norm satisfy the paired answer's estimates.

Math Workspace anchor: h-3c419ef8fb760db5
-/
theorem preimageNorm_equivalent [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) (hT : Surjective T) :
    ∃ c > 0, ∀ y, ‖y‖ / (1 + ‖T‖) ≤ preimageNorm T y ∧ preimageNorm T y ≤ ‖y‖ / c := by
  obtain ⟨_, c, hc, hball⟩ := quantitativeOpenMapping T hT
  refine ⟨c, hc, preimageNorm_bounds_of_ball T hT hc ?_⟩
  intro r hr
  simpa only [map_zero] using hball 0 r hr

end MathLibrary.FunctionalAnalysis

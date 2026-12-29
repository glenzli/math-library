import MathLibrary.GeometricMeasureTheory.Crofton.CroftonGeometry
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.Banach

namespace MathLibrary.GeometricMeasureTheory

open Function Metric Set
open scoped NNReal RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The least signed offset of a line with normal `u` meeting the compact set. -/
noncomputable def crofton_min_projection (K : Set Plane) (u : Plane) : ℝ :=
  sInf (crofton_projection u '' K)

/-- The greatest signed offset of a line with normal `u` meeting the compact set. -/
noncomputable def crofton_max_projection (K : Set Plane) (u : Plane) : ℝ :=
  sSup (crofton_projection u '' K)

/-- The width of the true compact set along its normal at angle `θ`.

Math Workspace anchor: h-306e36609fb47b08
-/
noncomputable def crofton_width (K : Set Plane) (θ : ℝ) : ℝ :=
  crofton_max_projection K (crofton_normal θ) - crofton_min_projection K (crofton_normal θ)

variable {K : Set Plane}

theorem crofton_projection_bounds (hK : IsCompact K) (u : Plane) {x : Plane} (hx : x ∈ K) :
    crofton_min_projection K u ≤ crofton_projection u x ∧
      crofton_projection u x ≤ crofton_max_projection K u := by
  have hImage : IsCompact (crofton_projection u '' K) := hK.image (crofton_projCLM u).continuous
  exact ⟨csInf_le hImage.bddBelow (mem_image_of_mem _ hx),
    le_csSup hImage.bddAbove (mem_image_of_mem _ hx)⟩

theorem crofton_projection_extreme_points (hK : IsCompact K) (hN : K.Nonempty) (u : Plane) :
    (∃ x ∈ K, crofton_projection u x = crofton_min_projection K u) ∧
      ∃ x ∈ K, crofton_projection u x = crofton_max_projection K u := by
  have hImage : IsCompact (crofton_projection u '' K) := hK.image (crofton_projCLM u).continuous
  exact ⟨hImage.sInf_mem (hN.image _), hImage.sSup_mem (hN.image _)⟩

private theorem crofton_projCLM_apply_self_of_unit {u : Plane} (hu : ‖u‖ = 1) :
    crofton_projCLM u u = 1 := by
  rw [crofton_projCLM_apply, crofton_projection, real_inner_self_eq_norm_sq, hu, one_pow]

theorem crofton_projCLM_surjective {u : Plane} (hu : ‖u‖ = 1) : Surjective (crofton_projCLM u) := by
  intro t
  refine ⟨t • u, ?_⟩
  rw [map_smul, crofton_projCLM_apply_self_of_unit hu, smul_eq_mul, mul_one]

/-- The projected interior is exactly the interval strictly between the true extreme offsets.

Math Workspace anchor: h-306e36609fb47b08
-/
theorem crofton_interior_image_eq_Ioo (hK : IsCompact K) (hConv : Convex ℝ K)
    (hInt : (interior K).Nonempty) {u : Plane} (hu : ‖u‖ = 1) :
    crofton_projection u '' interior K = Ioo (crofton_min_projection K u) (crofton_max_projection K u) := by
  let p := crofton_projCLM u
  let J := p '' interior K
  have hOpen : IsOpen J := p.isOpenMap (crofton_projCLM_surjective hu) _ isOpen_interior
  have hJConv : Convex ℝ J := hConv.interior.linear_image p.toLinearMap
  have hBound : J ⊆ Icc (crofton_min_projection K u) (crofton_max_projection K u) := by
    rintro y ⟨x, hx, rfl⟩
    exact crofton_projection_bounds hK u (interior_subset hx)
  have hClosure : p '' K ⊆ closure J := by
    rw [← hK.isClosed.closure_eq, ← hConv.closure_interior_eq_closure_of_nonempty_interior hInt]
    exact image_closure_subset_closure_image p.continuous
  obtain ⟨⟨a, ha, haValue⟩, ⟨b, hb, hbValue⟩⟩ :=
    crofton_projection_extreme_points hK (hInt.mono interior_subset) u
  have hMin : crofton_min_projection K u ∈ closure J := hClosure ⟨a, ha, haValue⟩
  have hMax : crofton_max_projection K u ∈ closure J := hClosure ⟨b, hb, hbValue⟩
  have hUpper := interior_maximal hBound hOpen
  rw [interior_Icc] at hUpper
  exact subset_antisymm hUpper (hJConv.Ioo_subset_of_mem_closure hMin hMax)

theorem crofton_width_nonneg (hK : IsCompact K) (hN : K.Nonempty) (θ : ℝ) :
    0 ≤ crofton_width K θ := by
  obtain ⟨x, hx⟩ := hN
  have h := crofton_projection_bounds hK (crofton_normal θ) hx
  exact sub_nonneg.mpr (h.1.trans h.2)

private theorem crofton_projection_neg_normal (u x : Plane) :
    crofton_projection (-u) x = -crofton_projection u x := by
  simp [crofton_projection]

private theorem crofton_min_eq_neg_max (hK : IsCompact K) (hN : K.Nonempty) (u : Plane) :
    crofton_min_projection K u = -crofton_max_projection K (-u) := by
  obtain ⟨⟨a, ha, haValue⟩, _⟩ := crofton_projection_extreme_points hK hN u
  obtain ⟨_, ⟨b, hb, hbValue⟩⟩ := crofton_projection_extreme_points hK hN (-u)
  have ha' := (crofton_projection_bounds hK (-u) ha).2
  have hb' := (crofton_projection_bounds hK u hb).1
  rw [crofton_projection_neg_normal, haValue] at ha'
  rw [crofton_projection_neg_normal] at hbValue
  linarith

private theorem continuous_crofton_max_projection (hK : IsCompact K) (hN : K.Nonempty) :
    Continuous (crofton_max_projection K) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ≥0 := ⟨max R₀ 0, le_max_right _ _⟩
  have hR (x : Plane) (hx : x ∈ K) : ‖x‖ ≤ (R : ℝ) := (hR₀ x hx).trans (le_max_left _ _)
  have hDiff (u v : Plane) : crofton_max_projection K u - crofton_max_projection K v ≤
      (R : ℝ) * ‖u - v‖ := by
    obtain ⟨_, ⟨x, hx, hValue⟩⟩ := crofton_projection_extreme_points hK hN u
    have hv := (crofton_projection_bounds hK v hx).2
    calc
      _ ≤ crofton_projection u x - crofton_projection v x := by linarith
      _ = crofton_projection (u - v) x := by simp [crofton_projection, inner_sub_left]
      _ ≤ |crofton_projection (u - v) x| := le_abs_self _
      _ ≤ ‖u - v‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ (R : ℝ) * ‖u - v‖ :=
        (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hLip : LipschitzWith R (crofton_max_projection K) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.dist_eq, dist_eq_norm]
    have hReverse := hDiff v u
    rw [norm_sub_rev] at hReverse
    exact abs_le.mpr ⟨by linarith, hDiff u v⟩
  exact hLip.continuous

/-- The geometric width varies continuously with the normal angle. -/
theorem continuous_crofton_width (hK : IsCompact K) (hN : K.Nonempty) :
    Continuous (crofton_width K) := by
  have hMax := continuous_crofton_max_projection hK hN
  have hMin : Continuous (crofton_min_projection K) := by
    rw [show crofton_min_projection K = fun u => -crofton_max_projection K (-u) from
      funext (crofton_min_eq_neg_max hK hN)]
    exact (hMax.comp continuous_neg).neg
  exact (hMax.comp continuous_crofton_normal).sub (hMin.comp continuous_crofton_normal)

end MathLibrary.GeometricMeasureTheory

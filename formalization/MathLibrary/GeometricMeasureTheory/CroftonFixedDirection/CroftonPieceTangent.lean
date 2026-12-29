import MathLibrary.GeometricMeasureTheory.RectifiableCurveDensityTangent.RectifiableDensityAndTangent

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "H₁" => Measure.hausdorffMeasure 1

namespace BilipschitzCurvePiece

variable {n : ℕ} {γ : ℝ → 𝔼[n]} {a b : ℝ} {A : Set ℝ} (P : BilipschitzCurvePiece γ a b A)

private theorem crofton_restrict_measurableEmbedding (P : BilipschitzCurvePiece γ a b A) :
    MeasurableEmbedding (A.restrict γ) :=
  ContinuousOn.measurableEmbedding P.measurableSet (P.lipschitz.continuousOn.mono P.subset_interval) P.injOn

/-- Recover the actual parameter on the image of a bi-Lipschitz piece. -/
noncomputable def crofton_piece_time (_P : BilipschitzCurvePiece γ a b A) : 𝔼[n] → ℝ :=
  Function.extend (A.restrict γ) Subtype.val (fun _ => 0)

theorem measurable_crofton_piece_time : Measurable P.crofton_piece_time :=
  P.crofton_restrict_measurableEmbedding.measurable_extend measurable_subtype_coe measurable_const

theorem crofton_piece_time_apply {t : ℝ} (ht : t ∈ A) : P.crofton_piece_time (γ t) = t :=
  P.crofton_restrict_measurableEmbedding.injective.extend_apply _ _ (⟨t, ht⟩ : A)

/-- Normalize the derivative selected at the true inverse parameter. -/
noncomputable def crofton_piece_tangent (x : 𝔼[n]) : 𝔼[n] :=
  ‖deriv γ (P.crofton_piece_time x)‖⁻¹ • deriv γ (P.crofton_piece_time x)

theorem measurable_crofton_piece_tangent : Measurable P.crofton_piece_tangent := by
  have hV := (measurable_deriv γ).comp P.measurable_crofton_piece_time
  exact hV.norm.inv.smul hV

theorem crofton_piece_tangent_apply {t : ℝ} (ht : t ∈ A) :
    P.crofton_piece_tangent (γ t) = ‖deriv γ t‖⁻¹ • deriv γ t := by
  rw [crofton_piece_tangent, P.crofton_piece_time_apply ht]

end BilipschitzCurvePiece

namespace RectifiableCurvePartition

variable {n : ℕ} {E : Set 𝔼[n]} (P : RectifiableCurvePartition E)

/-- The disjoint Borel pieces give one measurable ambient representative of the unit tangent.

Math Workspace anchor: h-66f020f824cdbe36
-/
noncomputable def crofton_tangent (x : 𝔼[n]) : 𝔼[n] := by
  classical
  exact if h : ∃ i, x ∈ P.image i then (P.piece (Nat.find h)).crofton_piece_tangent x else 0

theorem crofton_tangent_on_piece {i : ℕ} {x : 𝔼[n]} (hx : x ∈ P.image i) :
    P.crofton_tangent x = (P.piece i).crofton_piece_tangent x := by
  classical
  have h : ∃ j, x ∈ P.image j := ⟨i, hx⟩
  have hIndex : Nat.find h = i := by
    by_contra hne
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne) (Nat.find_spec h) hx
  simp only [crofton_tangent, dif_pos h]
  exact congrArg (fun j => (P.piece j).crofton_piece_tangent x) hIndex

theorem measurable_crofton_tangent : Measurable P.crofton_tangent := by
  classical
  intro S hS
  let D := ⋃ i, P.image i
  have hD : MeasurableSet D := MeasurableSet.iUnion P.image_measurableSet
  have hEq : P.crofton_tangent ⁻¹' S =
      (⋃ i, P.image i ∩ (P.piece i).crofton_piece_tangent ⁻¹' S) ∪
        (Dᶜ ∩ (fun _ : 𝔼[n] => (0 : 𝔼[n])) ⁻¹' S) := by
    ext x
    by_cases hx : x ∈ D
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, hx, not_true_eq_false,
        false_and, or_false]
      exact ⟨fun h => ⟨i, hi, (P.crofton_tangent_on_piece hi) ▸ h⟩,
        fun ⟨j, hj, h⟩ => (P.crofton_tangent_on_piece hj).symm ▸ h⟩
    · have hNone : ¬ ∃ i, x ∈ P.image i := fun h => hx (mem_iUnion.mpr h)
      simp only [crofton_tangent, dif_neg hNone, mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff,
        hx, not_false_eq_true, true_and]
      exact ⟨Or.inr, fun h => h.elim (fun ⟨i, hi, _⟩ => (hNone ⟨i, hi⟩).elim) id⟩
  rw [hEq]
  exact (MeasurableSet.iUnion fun i => (P.image_measurableSet i).inter
    ((P.piece i).measurable_crofton_piece_tangent hS)).union (hD.compl.inter (measurable_const hS))

private theorem ae_crofton_tangent_on_piece
    (hPositive : ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict E),
      0 < liminf (rectifiableLengthDensity E x) (𝓝[>] 0))
    [IsFiniteMeasureOnCompacts ((H₁ : Measure 𝔼[n]).restrict E)] (i : ℕ) :
    ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict (P.image i)),
      ‖P.crofton_tangent x‖ = 1 ∧ IsApproximateTangentLine E x (curveTangentLine (P.crofton_tangent x)) := by
  let G := P.image i
  let μ := (H₁ : Measure 𝔼[n]).restrict E
  let η := (H₁ : Measure 𝔼[n]).restrict G
  let ν := (H₁ : Measure 𝔼[n]).restrict (E \ G)
  have hG : MeasurableSet G := P.image_measurableSet i
  have hGE : G ⊆ E := P.subset_rectifiable i
  have hη : μ.restrict G = η := by
    rw [show μ = (H₁ : Measure 𝔼[n]).restrict E from rfl,
      Measure.restrict_restrict hG, inter_eq_left.mpr hGE]
  have hν : μ.restrict Gᶜ = ν := by
    rw [show μ = (H₁ : Measure 𝔼[n]).restrict E from rfl, Measure.restrict_restrict hG.compl]
    exact congrArg (H₁ : Measure 𝔼[n]).restrict (inter_comm Gᶜ E)
  have hAdd : μ = η + ν := by
    rw [← hη, ← hν, Measure.restrict_add_restrict_compl hG]
  letI : IsFiniteMeasureOnCompacts η := by rw [← hη]; infer_instance
  letI : IsFiniteMeasureOnCompacts ν := by rw [← hν]; infer_instance
  have hPositiveOn : ∀ᵐ x ∂η, 0 < liminf (rectifiableLengthDensity E x) (𝓝[>] 0) := by
    rw [← hη]
    exact ae_restrict_of_ae hPositive
  filter_upwards [(P.piece i).ae_one_piece_blowup, P.ae_off_piece_ball_real_div i, hPositiveOn,
    ae_restrict_mem hG] with x hx hOff hPos hxG
  obtain ⟨t, ht, hPoint, _, hPieceCone, _⟩ := hx
  let v := deriv (P.curve i) t
  have hNonzero : v ≠ 0 := (P.piece i).speed_ne_zero ht (P.domain_subset_open i ht)
  have hNorm : 0 < ‖v‖ := norm_pos_iff.mpr hNonzero
  have hDirection : P.crofton_tangent x = ‖v‖⁻¹ • v := by
    rw [P.crofton_tangent_on_piece hxG, ← hPoint, (P.piece i).crofton_piece_tangent_apply ht]
  have hSpan : curveTangentLine (P.crofton_tangent x) = curveTangentLine v := by
    rw [hDirection, curveTangentLine, curveTangentLine]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hNorm.ne')) v
  constructor
  · rw [hDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNorm.le), inv_mul_cancel₀ hNorm.ne']
  · rw [hSpan]
    refine ⟨finrank_span_singleton hNonzero, hPos, fun α hα _ => ?_⟩
    let C := rectifiableTangentCone x (curveTangentLine v) α
    have hEventually : ∀ᶠ r in 𝓝[>] (0 : ℝ), G ∩ ball x r ⊆ C := hPieceCone α hα
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hOff
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
      exact div_nonneg measureReal_nonneg (show 0 ≤ r from hr.le)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hEventually] with r hr hC
      have hOffη : η (ball x r \ C) = 0 := by
        have hEmpty : (ball x r \ C) ∩ G = ∅ := eq_empty_iff_forall_notMem.mpr
          fun y hy => hy.1.2 (hC ⟨hy.2, hy.1.1⟩)
        change ((H₁ : Measure 𝔼[n]).restrict G) (ball x r \ C) = 0
        rw [Measure.restrict_apply' hG, hEmpty, measure_empty]
      have hMass : μ (ball x r \ C) = ν (ball x r \ C) := by
        rw [hAdd, Measure.add_apply, hOffη, zero_add]
      change μ.real (ball x r \ C) / r ≤ ν.real (ball x r) / r
      rw [measureReal_def, hMass, ← measureReal_def]
      exact div_le_div_of_nonneg_right (measureReal_mono diff_subset measure_ball_ne_top) (show 0 ≤ r from hr.le)

/-- This measurable direction actually generates the approximate tangent of the original set
at almost every point, and has unit norm there.

Math Workspace anchor: h-66f020f824cdbe36
-/
theorem ae_crofton_tangent (hE : MeasurableSet E) (hRect : countablyEuclideanRectifiable 1 E)
    (hFinite : ∀ K : Set 𝔼[n], IsCompact K → (H₁ : Measure 𝔼[n]) (E ∩ K) < ∞) :
    ∀ᵐ x ∂((H₁ : Measure 𝔼[n]).restrict E),
      ‖P.crofton_tangent x‖ = 1 ∧ IsApproximateTangentLine E x (curveTangentLine (P.crofton_tangent x)) := by
  letI : IsFiniteMeasureOnCompacts ((H₁ : Measure 𝔼[n]).restrict E) :=
    ⟨fun K hK => by rw [Measure.restrict_apply hK.measurableSet, inter_comm]; exact hFinite K hK⟩
  have hPositive := (rectifiable_ae_density_and_tangent hE hRect hFinite).mono
    fun _ ⟨_, hL, _⟩ => hL.2.1
  have hSubset : (⋃ i, P.image i) ⊆ E := iUnion_subset P.subset_rectifiable
  have hSame : E =ᵐ[(H₁ : Measure 𝔼[n])] (⋃ i, P.image i) :=
    ae_eq_set.mpr ⟨P.complement_null, by rw [diff_eq_empty.mpr hSubset, measure_empty]⟩
  rw [Measure.restrict_congr_set hSame, ae_restrict_iUnion_iff]
  exact P.ae_crofton_tangent_on_piece hPositive

end RectifiableCurvePartition

end MathLibrary.GeometricMeasureTheory

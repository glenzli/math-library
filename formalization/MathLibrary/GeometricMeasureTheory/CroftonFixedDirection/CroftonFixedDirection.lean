import MathLibrary.GeometricMeasureTheory.CroftonFixedDirection.CroftonPieceProjection

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "H₁" => Measure.hausdorffMeasure 1

/-- The absolute projection of a unit direction depends only on its unoriented line.

Math Workspace anchor: h-66f020f824cdbe36
-/
theorem crofton_abs_projection_eq_of_unit_line (u v w : Plane) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hLine : curveTangentLine v = curveTangentLine w) :
    |crofton_projection u v| = |crofton_projection u w| := by
  have hvIn : v ∈ curveTangentLine w := hLine ▸ Submodule.subset_span (mem_singleton v)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hvIn
  have hAbs : |r| = 1 := by
    rwa [← hr, norm_smul, hw, mul_one, Real.norm_eq_abs] at hv
  change |crofton_projCLM u v| = |crofton_projCLM u w|
  rw [← hr, map_smul, smul_eq_mul, abs_mul, hAbs, one_mul]

private theorem crofton_weighted_count_disjoint_iUnion {G : ℕ → Set Plane}
    (hG : Pairwise (Disjoint on G)) (g : Plane → ℝ≥0∞) (u : Plane) (t : ℝ) :
    crofton_weighted_count (⋃ i, G i) g u t = ∑' i, crofton_weighted_count (G i) g u t := by
  have hEq : crofton_line_fiber (⋃ i, G i) u t = ⋃ i, crofton_line_fiber (G i) u t := by
    ext x
    simp only [crofton_line_fiber, mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨⟨i, hi⟩, ht⟩ => ⟨i, hi, ht⟩, fun ⟨i, hi, ht⟩ => ⟨⟨i, hi⟩, ht⟩⟩
  have hDisjoint : (univ : Set ℕ).PairwiseDisjoint (fun i => crofton_line_fiber (G i) u t) := by
    intro i _ j _ hij
    exact (hG hij).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  unfold crofton_weighted_count
  rw [hEq]
  exact ENNReal.tsum_biUnion hDisjoint

private theorem crofton_weighted_count_ae_eq_partition {E : Set Plane}
    (P : RectifiableCurvePartition E) (g : Plane → ℝ≥0∞) (u : Plane) :
    crofton_weighted_count E g u =ᵐ[(volume : Measure ℝ)]
      (fun t => ∑' i, crofton_weighted_count (P.image i) g u t) := by
  let V := ⋃ i, P.image i
  let Z := E \ V
  have hV : V ⊆ E := iUnion_subset P.subset_rectifiable
  have hNull : (volume : Measure ℝ) (crofton_projection u '' Z) = 0 := by
    have hb := (crofton_projCLM u).lipschitz.hausdorffMeasure_image_le (d := 1) zero_le_one Z
    rw [hausdorffMeasure_real, show H₁ Z = 0 from P.complement_null, mul_zero] at hb
    exact le_antisymm hb (zero_le _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNull] with t hOutside
  have hFibers : crofton_line_fiber E u t = crofton_line_fiber V u t := by
    ext x
    constructor
    · intro hx
      refine ⟨?_, hx.2⟩
      by_contra hNot
      exact hOutside ⟨x, ⟨hx.1, hNot⟩, hx.2⟩
    · intro hx
      exact ⟨hV hx.1, hx.2⟩
  calc
    _ = crofton_weighted_count V g u t := by
      change (∑' x : crofton_line_fiber E u t, g x.val) =
        ∑' x : crofton_line_fiber V u t, g x.val
      rw [hFibers]
    _ = _ := crofton_weighted_count_disjoint_iUnion P.pairwise_disjoint g u t

private theorem crofton_weighted_count_partition_integral {E : Set Plane}
    (P : RectifiableCurvePartition E) (u : Plane) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (crofton_weighted_count E g u) (volume : Measure ℝ) ∧
      (∫⁻ t, crofton_weighted_count E g u t) =
        ∫⁻ x in E, g x * ENNReal.ofReal |crofton_projection u (P.crofton_tangent x)|
          ∂(normalizedHausdorffMeasure 1 : Measure Plane) := by
  let ν : Measure Plane := normalizedHausdorffMeasure 1
  let v (x : Plane) := g x * ENNReal.ofReal |crofton_projection u (P.crofton_tangent x)|
  let V := ⋃ i, P.image i
  have hV : V ⊆ E := iUnion_subset P.subset_rectifiable
  have hNull : ν (E \ V) = 0 := by
    dsimp only [ν]
    rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
    exact P.complement_null
  have hSame : E =ᵐ[ν] V :=
    ae_eq_set.mpr ⟨hNull, by rw [diff_eq_empty.mpr hV, measure_empty]⟩
  have hLocal (i : ℕ) : AEMeasurable (crofton_weighted_count (P.image i) g u) (volume : Measure ℝ) ∧
      (∫⁻ t, crofton_weighted_count (P.image i) g u t) = ∫⁻ x in P.image i, v x ∂ν := by
    obtain ⟨hMeas, hEq⟩ := (P.piece i).crofton_weighted_projection_piece (P.domain_subset_open i) u hg
    refine ⟨hMeas, hEq.trans ?_⟩
    apply setLIntegral_congr_fun (P.image_measurableSet i)
    intro x hx
    simp only [v, P.crofton_tangent_on_piece hx]
  have hMeas := AEMeasurable.ennreal_tsum fun i => (hLocal i).1
  have hSum := crofton_weighted_count_ae_eq_partition P g u
  refine ⟨hMeas.congr hSum.symm, ?_⟩
  calc
    _ = ∫⁻ t, (∑' i, crofton_weighted_count (P.image i) g u t) := lintegral_congr_ae hSum
    _ = ∑' i, ∫⁻ t, crofton_weighted_count (P.image i) g u t :=
      lintegral_tsum fun i => (hLocal i).1
    _ = ∑' i, ∫⁻ x in P.image i, v x ∂ν := tsum_congr fun i => (hLocal i).2
    _ = ∫⁻ x in V, v x ∂ν := (lintegral_iUnion P.image_measurableSet P.pairwise_disjoint v).symm
    _ = _ := by rw [Measure.restrict_congr_set hSame]

/-- A single Borel unit tangent representative works in the weighted Crofton
fixed-direction identity for every scalar projection and every nonnegative Borel weight.
The exceptional null length is discarded in each fixed target Lebesgue integral.

Math Workspace anchor: h-66f020f824cdbe36
-/
theorem crofton_fixed_direction_weighted {E : Set Plane} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E)
    (hFinite : ∀ K : Set Plane, IsCompact K → normalizedHausdorffMeasure 1 (E ∩ K) < ∞) :
    ∃ τ : Plane → Plane, Measurable τ ∧
      (∀ᵐ x ∂((normalizedHausdorffMeasure 1 : Measure Plane).restrict E),
        ‖τ x‖ = 1 ∧ IsApproximateTangentLine E x (curveTangentLine (τ x))) ∧
      ∀ (g : Plane → ℝ≥0∞), Measurable g → ∀ u : Plane,
        AEMeasurable (crofton_weighted_count E g u) (volume : Measure ℝ) ∧
        (∫⁻ t, crofton_weighted_count E g u t) =
          ∫⁻ x in E, g x * ENNReal.ofReal |crofton_projection u (τ x)|
            ∂(normalizedHausdorffMeasure 1 : Measure Plane) := by
  obtain ⟨P⟩ := rectifiable_has_disjoint_curve_partition hE hRect
  have hRaw (K : Set Plane) (hK : IsCompact K) : H₁ (E ∩ K) < ∞ := by
    simpa only [normalizedHausdorffMeasure_one_eq_hausdorffMeasure] using hFinite K hK
  refine ⟨P.crofton_tangent, P.measurable_crofton_tangent, ?_, fun g hg u => ?_⟩
  · rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
    exact P.ae_crofton_tangent hE hRect hRaw
  · exact crofton_weighted_count_partition_integral P u hg

/-- For each fixed normal angle, the true geometric count integrates to the length
weighted by the absolute scalar projection of the unit approximate tangent.

Math Workspace anchor: h-66f020f824cdbe36
-/
theorem crofton_fixed_direction {E : Set Plane} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E)
    (hFinite : ∀ K : Set Plane, IsCompact K → normalizedHausdorffMeasure 1 (E ∩ K) < ∞) :
    ∃ τ : Plane → Plane, Measurable τ ∧
      (∀ᵐ x ∂((normalizedHausdorffMeasure 1 : Measure Plane).restrict E),
        ‖τ x‖ = 1 ∧ IsApproximateTangentLine E x (curveTangentLine (τ x))) ∧
      ∀ θ : ℝ,
        AEMeasurable (crofton_count E (crofton_normal θ)) (volume : Measure ℝ) ∧
        (∫⁻ t, crofton_count E (crofton_normal θ) t) =
          ∫⁻ x in E, ENNReal.ofReal |crofton_projection (crofton_normal θ) (τ x)|
            ∂(normalizedHausdorffMeasure 1 : Measure Plane) := by
  obtain ⟨τ, hτ, hTang, hWeighted⟩ := crofton_fixed_direction_weighted hE hRect hFinite
  refine ⟨τ, hτ, hTang, fun θ => ?_⟩
  have hOne : crofton_weighted_count E (fun _ => 1) (crofton_normal θ) = crofton_count E (crofton_normal θ) :=
    funext (crofton_weighted_count_one E (crofton_normal θ))
  simpa only [hOne, one_mul] using hWeighted (fun _ => 1) measurable_const (crofton_normal θ)

end MathLibrary.GeometricMeasureTheory

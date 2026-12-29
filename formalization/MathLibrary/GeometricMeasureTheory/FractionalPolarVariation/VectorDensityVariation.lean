import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # The variation of a vector measure with a Bochner density -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

variable {X : Type*} [MeasurableSpace X]
variable {V : Type*} [NormedAddCommGroup V]

private theorem vector_variation_apply {m : VectorMeasure X V} {s : Set X} (hs : MeasurableSet s) :
    m.variation s = preVariationFun (‖m ·‖ₑ) s := by
  rw [VectorMeasure.variation, preVariation, VectorMeasure.ennrealToMeasure_apply hs]
  rfl

theorem enorm_vector_measure_le_variation (m : VectorMeasure X V) {s : Set X} (hs : MeasurableSet s) :
    ‖m s‖ₑ ≤ m.variation s := by
  classical
  by_cases hEmpty : s = ∅
  · simp [hEmpty]
  · rw [vector_variation_apply hs]
    let a : Subtype (@MeasurableSet X _) := ⟨s, hs⟩
    have hNonempty : a ≠ ⊥ := fun h => hEmpty (congrArg Subtype.val h)
    have h := preVariation.sum_le (‖m ·‖ₑ) hs (Finpartition.indiscrete hNonempty)
    simpa [Finpartition.indiscrete, a] using h

private theorem variation_le_of_dominates (m : VectorMeasure X V) (ν : Measure X)
    (hDominates : ∀ s, MeasurableSet s → ‖m s‖ₑ ≤ ν s) : m.variation ≤ ν := by
  classical
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [vector_variation_apply hs, preVariationFun, dif_pos hs]
  refine iSup_le fun P => ?_
  have hDisjoint : (↑P.parts : Set (Subtype (@MeasurableSet X _))).PairwiseDisjoint Subtype.val :=
    fun x hx y hy hne => by
      have h := P.disjoint hx hy hne
      simpa only [id_eq, disjoint_iff, Subtype.ext_iff] using h
  have hUnion : (⋃ p ∈ P.parts, p.val) = s := by
    calc
      _ = ((P.parts.sup id : Subtype (@MeasurableSet X _)) : Set X) := by
        simpa only [id_eq] using (preVariation.Finset.sup_measurableSetSubtype_eq_biUnion id P.parts).symm
      _ = s := congrArg Subtype.val P.sup_parts
  calc
    _ ≤ ∑ p ∈ P.parts, ν p.val := Finset.sum_le_sum fun p _ => hDominates p.val p.prop
    _ = _ := by rw [← measure_biUnion_finset hDisjoint (fun p _ => p.prop), hUnion]

variable [NormedSpace ℝ V]

/-- A true vector-density measure is dominated in variation by the measure
with the density given by the norm. -/
theorem vector_density_variation_le (μ : Measure X) {g : X → V} (hg : Integrable g μ) :
    (μ.withDensityᵥ g).variation ≤ μ.withDensity (fun x => ‖g x‖ₑ) := by
  apply variation_le_of_dominates
  intro s hs
  rw [withDensityᵥ_apply hg hs, withDensity_apply _ hs,
    ← ofReal_integral_norm_eq_lintegral_enorm hg.integrableOn, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

private theorem vector_density_variation_finite {μ : Measure X} {g : X → V} (hg : Integrable g μ) :
    IsFiniteMeasure (μ.withDensityᵥ g).variation := by
  haveI : IsFiniteMeasure (μ.withDensity (fun x => ‖g x‖ₑ)) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_norm_eq_lintegral_enorm hg]
    exact ENNReal.ofReal_ne_top
  exact ⟨(vector_density_variation_le μ hg _).trans_lt (measure_lt_top _ _)⟩

variable [CompleteSpace V]

private theorem vector_density_approx_const_bound {μ : Measure X} [IsFiniteMeasure μ] {g : X → V}
    (hg : Integrable g μ) {s : Set X} (hs : MeasurableSet s) (c : V) :
    (∫ x in s, ‖g x‖ ∂μ) ≤ (μ.withDensityᵥ g).variation.real s +
      2 * ∫ x in s, ‖c - g x‖ ∂μ := by
  letI : IsFiniteMeasure (μ.withDensityᵥ g).variation := vector_density_variation_finite hg
  have hNormToVariation : ‖∫ x in s, g x ∂μ‖ ≤ (μ.withDensityᵥ g).variation.real s := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    rw [ofReal_norm, ← withDensityᵥ_apply hg hs]
    exact enorm_vector_measure_le_variation (μ.withDensityᵥ g) hs
  have hIntegrable : Integrable (fun x => c - g x) (μ.restrict s) :=
    (integrable_const c).sub hg.integrableOn
  have hErr :=
    norm_integral_le_integral_norm (μ := μ.restrict s) (fun x => c - g x)
  have hTriangle : (∫ x in s, ‖g x‖ ∂μ) ≤
      (∫ x in s, ‖c‖ ∂μ) + ∫ x in s, ‖c - g x‖ ∂μ := by
    rw [← integral_add (integrable_const _) hIntegrable.norm]
    exact integral_mono hg.integrableOn.norm ((integrable_const _).add hIntegrable.norm) fun x => by
      simpa only [norm_sub_rev c (g x)] using norm_le_insert' (g x) c
  have hConst : ‖(∫ _ in s, c ∂μ)‖ = ∫ _ in s, ‖c‖ ∂μ := by
    simp only [integral_const, norm_smul, Real.norm_of_nonneg measureReal_nonneg, smul_eq_mul]
  have hCompare : ‖(∫ _ in s, c ∂μ)‖ ≤
      ‖∫ x in s, g x ∂μ‖ + ∫ x in s, ‖c - g x‖ ∂μ := by
    have hDiff := norm_le_insert' (∫ _ in s, c ∂μ) (∫ x in s, g x ∂μ)
    rw [← integral_sub (integrable_const c) hg.integrableOn] at hDiff
    linarith only [hDiff, hErr]
  linarith only [hTriangle, hConst, hCompare, hNormToVariation]

private theorem vector_density_approx_simple_bound {μ : Measure X} [IsFiniteMeasure μ] {g : X → V}
    (hg : Integrable g μ) (p : SimpleFunc X V) (hp : Integrable p μ) {s : Set X} (hs : MeasurableSet s) :
    (∫ x in s, ‖g x‖ ∂μ) ≤ (μ.withDensityᵥ g).variation.real s +
      2 * ∫ x in s, ‖p x - g x‖ ∂μ := by
  classical
  letI : IsFiniteMeasure (μ.withDensityᵥ g).variation := vector_density_variation_finite hg
  let piece (c : V) := s ∩ p ⁻¹' {c}
  have hMeasurable (c : V) : MeasurableSet (piece c) := hs.inter (p.measurableSet_fiber c)
  have hCover : (⋃ c ∈ p.range, piece c) = s := by
    ext x
    simp only [piece, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨c, _, hx, _⟩
      exact hx
    · intro hx
      exact ⟨p x, p.mem_range_self x, hx, rfl⟩
  have hDisjoint : (↑p.range : Set V).PairwiseDisjoint piece := by
    intro c _ d _ hcd
    exact disjoint_left.mpr fun x hxc hxd =>
      hcd ((mem_singleton_iff.mp hxc.2).symm.trans (mem_singleton_iff.mp hxd.2))
  have hOnPiece (c : V) :
      (∫ x in piece c, ‖g x‖ ∂μ) ≤ (μ.withDensityᵥ g).variation.real (piece c) +
        2 * ∫ x in piece c, ‖p x - g x‖ ∂μ := by
    have hEq : (∫ x in piece c, ‖p x - g x‖ ∂μ) = ∫ x in piece c, ‖c - g x‖ ∂μ := by
      refine integral_congr_ae ((ae_restrict_mem (hMeasurable c)).mono fun x hx => ?_)
      change ‖p x - g x‖ = ‖c - g x‖
      rw [mem_singleton_iff.mp hx.2]
    rw [hEq]
    exact vector_density_approx_const_bound hg (hMeasurable c) c
  rw [← hCover, integral_biUnion_finset p.range (fun c _ => hMeasurable c) hDisjoint
    (fun _ _ => hg.norm.integrableOn), measureReal_biUnion_finset hDisjoint (fun c _ => hMeasurable c),
    integral_biUnion_finset (f := fun x : X => ‖p x - g x‖) p.range (fun c _ => hMeasurable c) hDisjoint
      (fun _ _ => (hp.sub hg).norm.integrableOn), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun c _ => hOnPiece c)

/-- The total variation of a vector measure obtained from an integrable
Bochner density is exactly the measure with its norm as density. -/
theorem vector_density_variation_eq [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → V} (hg : Integrable g μ) (hMeas : Measurable g) :
    (μ.withDensityᵥ g).variation = μ.withDensity (fun x => ‖g x‖ₑ) := by
  refine le_antisymm (vector_density_variation_le μ hg) (Measure.le_iff.mpr fun s hs => ?_)
  let p := SimpleFunc.approxOn g hMeas (range g ∪ {0}) 0 (by simp)
  have hClose : Tendsto (fun n => ∫ x in s, ‖p n x - g x‖ ∂μ) atTop (𝓝 0) :=
    tendsto_integral_norm_approxOn_sub hMeas hg.integrableOn
  have hBound : (∫ x in s, ‖g x‖ ∂μ) ≤ (μ.withDensityᵥ g).variation.real s := by
    have hLimit : Tendsto (fun n => (μ.withDensityᵥ g).variation.real s + 2 * ∫ x in s, ‖p n x - g x‖ ∂μ)
        atTop (𝓝 ((μ.withDensityᵥ g).variation.real s)) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hClose) :
          Tendsto (fun n => (μ.withDensityᵥ g).variation.real s + 2 * ∫ x in s, ‖p n x - g x‖ ∂μ)
            atTop (𝓝 ((μ.withDensityᵥ g).variation.real s + 2 * 0)))
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit fun n =>
      vector_density_approx_simple_bound hg (p n) (SimpleFunc.integrable_approxOn_range hMeas hg n) hs
  rw [withDensity_apply _ hs, ← ofReal_integral_norm_eq_lintegral_enorm hg.integrableOn]
  exact ENNReal.ofReal_le_of_le_toReal hBound

end MathLibrary.GeometricMeasureTheory

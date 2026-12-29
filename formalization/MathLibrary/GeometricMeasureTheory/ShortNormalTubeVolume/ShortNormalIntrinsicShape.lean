import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalLocalAtlas
import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.NormalTubeDilationShape

/-! # The shape differential is intrinsic to the oriented hypersurface -/

open Filter Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "P[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]} {x : M}

/-- The genuine change from the parameter of the second chart to that of
the first chart, on their relative overlap. -/
def shortNormalChartTransition (c d : ShortNormalEmbeddedChart m M ν x) : P[m] → P[m] :=
  c.coordinates.symm ∘ d.coordinates

/-- Near the common center, the change of surface parameters is the first
coordinate of the ambient local normal inverse. The normal coordinate
there is genuinely zero. -/
theorem short_normal_chart_transition_germ (c d : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1) :
    let φ := shortNormalChartTransition c d
    φ d.center = c.center ∧ ContDiffAt ℝ 1 φ d.center ∧
      d.position =ᶠ[𝓝 d.center] (c.position ∘ φ) ∧
      d.normal =ᶠ[𝓝 d.center] (c.normal ∘ φ) := by
  let φ := shortNormalChartTransition c d
  obtain ⟨k⟩ := c.exists_local_normal_chart hν hunit
  have hxTarget : x ∈ c.coordinates.target :=
    (congrArg (fun y : M => y ∈ c.coordinates.target) c.center_eq).mp
      (c.coordinates.map_source c.center_mem)
  have hdCont := d.coordinates.continuousAt d.center_mem
  have hAtTarget : d.coordinates d.center ∈ c.coordinates.target :=
    (congrArg (fun y : M => y ∈ c.coordinates.target) d.center_eq).mpr hxTarget
  have hφCenter : φ d.center = c.center := by
    change c.coordinates.symm (d.coordinates d.center) = c.center
    calc
      _ = c.coordinates.symm x := congrArg c.coordinates.symm d.center_eq
      _ = c.coordinates.symm (c.coordinates c.center) :=
        congrArg c.coordinates.symm c.center_eq.symm
      _ = _ := c.coordinates.left_inv c.center_mem
  have hφCont : ContinuousAt φ d.center :=
    (c.coordinates.continuousAt_symm hAtTarget).comp hdCont
  have hNearOverlap : ∀ᶠ q in 𝓝 d.center, d.coordinates q ∈ c.coordinates.target :=
    hdCont.tendsto.eventually (c.coordinates.open_target.mem_nhds hAtTarget)
  have hMapSource (q : P[m]) (hq : d.coordinates q ∈ c.coordinates.target) :
      c.coordinates (φ q) = d.coordinates q :=
    c.coordinates.right_inv hq
  have hPosition : d.position =ᶠ[𝓝 d.center] (c.position ∘ φ) :=
    hNearOverlap.mono fun q hq => (congrArg Subtype.val (hMapSource q hq)).symm
  have hNormal : d.normal =ᶠ[𝓝 d.center] (c.normal ∘ φ) :=
    hNearOverlap.mono fun q hq => (congrArg ν (hMapSource q hq)).symm
  have hPairCont : ContinuousAt (fun q => (φ q, (0 : ℝ))) d.center :=
    hφCont.prodMk continuousAt_const
  have hNearSource : ∀ᶠ q in 𝓝 d.center, (φ q, (0 : ℝ)) ∈ k.coordinates.source :=
    hPairCont.tendsto.eventually (k.coordinates.open_source.mem_nhds
      (show (φ d.center, (0 : ℝ)) ∈ k.coordinates.source by rw [hφCenter]; exact k.center_mem))
  have hAtCenter : k.coordinates (c.center, (0 : ℝ)) = d.position d.center := by
    rw [congr_fun k.forward_eq]
    change c.position c.center + (0 : ℝ) • c.normal c.center = d.position d.center
    rw [zero_smul, add_zero]
    exact congrArg Subtype.val (c.center_eq.trans d.center_eq.symm)
  have hTarget : d.position d.center ∈ k.coordinates.target :=
    hAtCenter ▸ k.coordinates.map_source k.center_mem
  have hGerm : φ =ᶠ[𝓝 d.center] (Prod.fst ∘ k.coordinates.symm ∘ d.position) := by
    filter_upwards [hNearOverlap, hNearSource] with q hqOverlap hqSource
    have hImage : k.coordinates (φ q, (0 : ℝ)) = d.position q := by
      rw [congr_fun k.forward_eq]
      change c.position (φ q) + (0 : ℝ) • c.normal (φ q) = d.position q
      rw [zero_smul, add_zero]
      exact congrArg Subtype.val (hMapSource q hqOverlap)
    change φ q = (k.coordinates.symm (d.position q)).1
    rw [← hImage, k.coordinates.left_inv hqSource]
  have hSmoothAmbient := (k.inverse_smooth _ hTarget).comp d.center (d.smooth.of_le (by norm_num))
  have hSmooth : ContDiffAt ℝ 1 (Prod.fst ∘ k.coordinates.symm ∘ d.position) d.center :=
    contDiffAt_fst.comp d.center hSmoothAmbient
  exact ⟨hφCenter, hSmooth.congr_of_eventuallyEq hGerm, hPosition, hNormal⟩

/-- The position and the normal have the same chain-rule transition map. -/
theorem short_normal_chart_transition_derivatives (c d : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1) :
    let F := fderiv ℝ (shortNormalChartTransition c d) d.center
    fderiv ℝ d.position d.center = (fderiv ℝ c.position c.center).comp F ∧
      fderiv ℝ d.normal d.center = (fderiv ℝ c.normal c.center).comp F := by
  let φ := shortNormalChartTransition c d
  obtain ⟨hCenter, hSmooth, hPosition, hNormal⟩ := short_normal_chart_transition_germ c d hν hunit
  have hφ := (hSmooth.differentiableAt one_ne_zero).hasFDerivAt
  have hC : HasFDerivAt c.position (fderiv ℝ c.position c.center) (φ d.center) := by
    rw [show φ d.center = c.center from hCenter]
    exact (c.smooth.differentiableAt two_ne_zero).hasFDerivAt
  have hN : HasFDerivAt c.normal (fderiv ℝ c.normal c.center) (φ d.center) := by
    rw [show φ d.center = c.center from hCenter]
    exact ((c.normal_contDiffAt hν hunit).differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨((hC.comp d.center hφ).congr_of_eventuallyEq hPosition).fderiv,
    ((hN.comp d.center hφ).congr_of_eventuallyEq hNormal).fderiv⟩

/-- The genuine tangent range of a chart is the orthogonal complement of
the unit normal at the common point of the hypersurface. -/
theorem short_normal_embedded_chart_tangent_eq_orthogonal
    (c : ShortNormalEmbeddedChart m M ν x) (hunit : ∀ q, ‖ν q‖ = 1) :
    normalTubeChartTangent c.position c.center = (ℝ ∙ ν x)ᗮ := by
  have hNormal : c.normal c.center = ν x := by
    change ν (c.coordinates c.center) = ν x
    rw [c.center_eq]
  have hNonzero : c.normal c.center ≠ 0 := by
    rw [hNormal]
    exact norm_ne_zero_iff.mp ((hunit x).trans_ne one_ne_zero)
  rw [← hNormal]
  exact normal_tube_chart_tangent_eq_orthogonal c.regular hNonzero c.orthogonal.self_of_nhds

/-- Extend the chart normal derivative to the ambient space by first
discarding the normal coordinate in the inverse augmented derivative. -/
def shortNormalChartAmbientShape (c : ShortNormalEmbeddedChart m M ν x)
    (e : (P[m] × ℝ) ≃L[ℝ] E[m]) : E[m] →L[ℝ] E[m] :=
  (fderiv ℝ c.normal c.center).comp
    ((ContinuousLinearMap.fst ℝ P[m] ℝ).comp (e.symm : E[m] →L[ℝ] (P[m] × ℝ)))

/-- The two genuine chart computations of the ambient shape differential
agree, using the same oriented normal at the common surface point. -/
theorem short_normal_chart_ambient_shape_eq (c d : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ q, ‖ν q‖ = 1)
    {ec ed : (P[m] × ℝ) ≃L[ℝ] E[m]}
    (hc : (ec : (P[m] × ℝ) →L[ℝ] E[m]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center))
    (hd : (ed : (P[m] × ℝ) →L[ℝ] E[m]) =
      shortNormalChartDerivative (fderiv ℝ d.position d.center) (d.normal d.center)) :
    shortNormalChartAmbientShape c ec = shortNormalChartAmbientShape d ed := by
  let F := fderiv ℝ (shortNormalChartTransition c d) d.center
  obtain ⟨hPosition, hNormal⟩ := short_normal_chart_transition_derivatives c d hν hunit
  have hn : c.normal c.center = d.normal d.center := by
    change ν (c.coordinates c.center) = ν (d.coordinates d.center)
    rw [c.center_eq, d.center_eq]
  apply ContinuousLinearMap.ext
  intro y
  let z := ed.symm y
  have hCValue : ec (F z.1, z.2) = fderiv ℝ c.position c.center (F z.1) +
      z.2 • c.normal c.center :=
    congrArg (fun A : (P[m] × ℝ) →L[ℝ] E[m] => A (F z.1, z.2)) hc
  have hDValue : ed z = fderiv ℝ d.position d.center z.1 + z.2 • d.normal d.center :=
    congrArg (fun A : (P[m] × ℝ) →L[ℝ] E[m] => A z) hd
  have hCompare : ec (F z.1, z.2) = ed z := by
    rw [hCValue, hDValue, hn, hPosition, ContinuousLinearMap.comp_apply]
  have hBack : ec.symm y = (F z.1, z.2) :=
    ec.injective ((ec.apply_symm_apply y).trans ((ed.apply_symm_apply y).symm.trans hCompare.symm))
  change fderiv ℝ c.normal c.center (ec.symm y).1 = fderiv ℝ d.normal d.center z.1
  rw [hBack, hNormal, ContinuousLinearMap.comp_apply]

end MathLibrary.GeometricMeasureTheory

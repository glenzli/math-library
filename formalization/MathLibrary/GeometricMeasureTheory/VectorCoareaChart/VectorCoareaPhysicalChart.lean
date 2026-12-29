import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaInverseChart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

namespace MathLibrary.GeometricMeasureTheory

open Set Module

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The actual horizontal derivative in the selected Euclidean product coordinates. -/
noncomputable def vectorCoareaHorizontalBlock {d m k : ℕ} (e : 𝔼[d] ≃L[ℝ] (𝔼[m] × 𝔼[k])) (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    𝔼[m] →L[ℝ] 𝔼[k] :=
  (L.comp e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inl ℝ 𝔼[m] 𝔼[k])

/-- The actual transverse derivative in the selected Euclidean product coordinates. -/
noncomputable def vectorCoareaTransverseBlock {d m k : ℕ} (e : 𝔼[d] ≃L[ℝ] (𝔼[m] × 𝔼[k])) (L : 𝔼[d] →L[ℝ] 𝔼[k]) :
    𝔼[k] →L[ℝ] 𝔼[k] :=
  (L.comp e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ 𝔼[m] 𝔼[k])

private noncomputable def vectorCoareaTransverseEquiv {k : ℕ} (T : 𝔼[k] →L[ℝ] 𝔼[k]) (h : T.det ≠ 0) :
    𝔼[k] ≃L[ℝ] 𝔼[k] :=
  (LinearEquiv.ofIsUnitDet (f := T.toLinearMap)
    (v := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis)
    (v' := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis)
    (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr h)).toContinuousLinearEquiv

private theorem vectorCoarea_physical_chart_derivative {d m k : ℕ}
    (e : 𝔼[d] ≃L[ℝ] (𝔼[m] × 𝔼[k])) (L : 𝔼[d] →L[ℝ] 𝔼[k])
    (A : 𝔼[k] ≃L[ℝ] 𝔼[k]) (hA : A.toContinuousLinearMap = vectorCoareaTransverseBlock e L) :
    ((ContinuousLinearMap.fst ℝ 𝔼[m] 𝔼[k]).comp e.toContinuousLinearMap).prod L =
      (e.trans (vectorCoareaBlockEquiv A (vectorCoareaHorizontalBlock e L))).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  change ((e v).1, L v) = ((e v).1, vectorCoareaHorizontalBlock e L (e v).1 + A (e v).2)
  apply Prod.ext
  · rfl
  · change L v = (L.comp e.symm.toContinuousLinearMap) ((e v).1, 0) + A (e v).2
    have hAAt : A (e v).2 = (L.comp e.symm.toContinuousLinearMap) (0, (e v).2) :=
      congrArg (fun F : 𝔼[k] →L[ℝ] 𝔼[k] => F (e v).2) hA
    have hSum : ((e v).1, (0 : 𝔼[k])) + ((0 : 𝔼[m]), (e v).2) = e v := by simp
    rw [hAAt, ← map_add, hSum]
    simp

/-- At a point with an invertible actual transverse differential, the physical
coordinate map `(x', f x)` has a local inverse on an open neighborhood in
which the same transverse columns remain invertible. The inverse derivative
throughout that chart is the inverse of the actual block differential. -/
theorem vectorCoarea_physical_chart {d m k : ℕ} {U : Set 𝔼[d]} {f : 𝔼[d] → 𝔼[k]} {x : 𝔼[d]}
    (e : 𝔼[d] ≃L[ℝ] (𝔼[m] × 𝔼[k])) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : x ∈ U)
    (hxDet : (vectorCoareaTransverseBlock e (fderiv ℝ f x)).det ≠ 0) :
    ∃ C : OpenPartialHomeomorph 𝔼[d] (𝔼[m] × 𝔼[k]),
      x ∈ C.source ∧ C.source ⊆ U ∧ (C : 𝔼[d] → 𝔼[m] × 𝔼[k]) = (fun u => ((e u).1, f u)) ∧
      ContDiffOn ℝ 1 C.symm C.target ∧
      ∀ z ∈ C.target, ∃ A : 𝔼[k] ≃L[ℝ] 𝔼[k],
        A.toContinuousLinearMap = vectorCoareaTransverseBlock e (fderiv ℝ f (C.symm z)) ∧
        HasFDerivAt (C.symm : 𝔼[m] × 𝔼[k] → 𝔼[d])
          (e.trans (vectorCoareaBlockEquiv A (vectorCoareaHorizontalBlock e (fderiv ℝ f (C.symm z))))).symm.toContinuousLinearMap z := by
  let V := U ∩ {u | (vectorCoareaTransverseBlock e (fderiv ℝ f u)).det ≠ 0}
  have hTransCont : Continuous (vectorCoareaTransverseBlock e) := by
    unfold vectorCoareaTransverseBlock
    fun_prop
  have hDetCont : ContinuousOn (fun u => (vectorCoareaTransverseBlock e (fderiv ℝ f u)).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hTransCont.comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hU le_rfl))
  have hV : IsOpen V := hDetCont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  let g (u : 𝔼[d]) := ((e u).1, f u)
  have hSmooth : ContDiffOn ℝ 1 g U :=
    ((ContinuousLinearMap.fst ℝ 𝔼[m] 𝔼[k]).comp e.toContinuousLinearMap).contDiff.contDiffOn.prodMk hf
  have hLocal (u : 𝔼[d]) (hu : u ∈ V) : ∃ A : 𝔼[k] ≃L[ℝ] 𝔼[k],
      A.toContinuousLinearMap = vectorCoareaTransverseBlock e (fderiv ℝ f u) ∧
      HasStrictFDerivAt g (e.trans (vectorCoareaBlockEquiv A
        (vectorCoareaHorizontalBlock e (fderiv ℝ f u)))).toContinuousLinearMap u := by
    have hNonzero : (vectorCoareaTransverseBlock e (fderiv ℝ f u)).det ≠ 0 := hu.2
    let A := vectorCoareaTransverseEquiv (vectorCoareaTransverseBlock e (fderiv ℝ f u)) hNonzero
    have hA : A.toContinuousLinearMap = vectorCoareaTransverseBlock e (fderiv ℝ f u) := rfl
    have huU : u ∈ U := hu.1
    have hF := (hf.contDiffAt (hU.mem_nhds huU)).differentiableAt (by norm_num)
    have hG := ((ContinuousLinearMap.fst ℝ 𝔼[m] 𝔼[k]).comp e.toContinuousLinearMap).hasFDerivAt.prodMk hF.hasFDerivAt
    exact ⟨A, hA, (hSmooth.contDiffAt (hU.mem_nhds huU)).hasStrictFDerivAt'
      (hG.congr_fderiv (vectorCoarea_physical_chart_derivative e _ A hA)) (by norm_num)⟩
  obtain ⟨A, _, hDerivative⟩ := hLocal x ⟨hx,hxDet⟩
  let C := (hDerivative.toOpenPartialHomeomorph g).restrOpen V hV
  have hSource : C.source = (hDerivative.toOpenPartialHomeomorph g).source ∩ V :=
    OpenPartialHomeomorph.restrOpen_source _ _ _
  have hC : (C : 𝔼[d] → 𝔼[m] × 𝔼[k]) = g := rfl
  have hIn (z : 𝔼[m] × 𝔼[k]) (hz : z ∈ C.target) : C.symm z ∈ V :=
    (hSource ▸ C.map_target hz).2
  refine ⟨C, hSource.symm ▸ ⟨hDerivative.mem_toOpenPartialHomeomorph_source, hx,hxDet⟩,
    fun u hu => ((hSource ▸ hu).2).1, hC, ?_, ?_⟩
  · intro z hz
    obtain ⟨A, _, hJ⟩ := hLocal (C.symm z) (hIn z hz)
    exact (C.contDiffAt_symm hz (by simpa only [hC] using hJ.hasFDerivAt)
      (by rw [hC]; exact hSmooth.contDiffAt (hU.mem_nhds (hIn z hz).1))).contDiffWithinAt
  · intro z hz
    obtain ⟨A, hA, hJ⟩ := hLocal (C.symm z) (hIn z hz)
    exact ⟨A, hA, (C.hasStrictFDerivAt_symm hz (by simpa only [hC] using hJ)).hasFDerivAt⟩

end MathLibrary.GeometricMeasureTheory

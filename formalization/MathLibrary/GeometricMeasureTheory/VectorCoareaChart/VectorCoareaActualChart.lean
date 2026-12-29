import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaOrthogonalBridges
import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaPhysicalChart
import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaChartRatio

namespace MathLibrary.GeometricMeasureTheory

open Function Matrix Module Set MathLibrary.Analysis

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The actual horizontal derivative of the physical inverse chart has the
Gram area factor stated in the vector coarea theorem.
Math Workspace anchor: h-8195bb5758fc7fd0
-/
theorem vectorCoarea_actual_chart_derivative_ratio {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (L : 𝔼[d] →L[ℝ] 𝔼[k]) (A : 𝔼[k] ≃L[ℝ] 𝔼[k])
    (hA : A.toContinuousLinearMap = vectorCoareaTransverseBlock (vectorCoareaSplitCoordinates σ) L)
    {inv : (𝔼[m] × 𝔼[k]) → 𝔼[d]} {z : 𝔼[m] × 𝔼[k]}
    (hInv : HasFDerivAt inv ((vectorCoareaSplitCoordinates σ).trans
      (vectorCoareaBlockEquiv A (vectorCoareaHorizontalBlock (vectorCoareaSplitCoordinates σ) L))).symm.toContinuousLinearMap z) :
    rectangular_gram_jacobian (fderiv ℝ (fun y : 𝔼[m] => inv (y, z.2)) z.1) =
      coarea_gram_jacobian L * |(fderiv ℝ (vectorCoareaSplitCoordinates σ ∘ inv) z).det| := by
  let e := vectorCoareaSplitCoordinates σ
  let B := vectorCoareaHorizontalBlock e L
  let K := vectorCoareaBlockEquiv A B
  let S := -(A.symm.toContinuousLinearMap.comp B)
  have hComp : HasFDerivAt (e ∘ inv) K.symm.toContinuousLinearMap z := by
    refine (e.hasFDerivAt.comp z hInv).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change e (e.symm (K.symm p)) = K.symm p
    exact e.apply_symm_apply _
  have hIn : HasFDerivAt (fun y : 𝔼[m] => (y, z.2)) (ContinuousLinearMap.inl ℝ 𝔼[m] 𝔼[k]) z.1 := by
    refine ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro y
    rfl
  have hFiber : HasFDerivAt (fun y : 𝔼[m] => inv (y, z.2))
      (e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ 𝔼[m]).prod S)) z.1 := by
    refine (hInv.comp z.1 hIn).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro y
    change e.symm (y, A.symm (0 - B y)) = e.symm (y, -(A.symm (B y)))
    simp
  change rectangular_gram_jacobian (fderiv ℝ (fun y : 𝔼[m] => inv (y, z.2)) z.1) =
    coarea_gram_jacobian L * |(fderiv ℝ (e ∘ inv) z).det|
  rw [hFiber.fderiv, hComp.fderiv]
  have hGraph := vectorCoarea_physical_graph_gram_jacobian σ S
  change rectangular_gram_jacobian (e.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ 𝔼[m]).prod S)) =
    Real.sqrt ((1 + (coarea_row_matrix S)ᵀ * coarea_row_matrix S).det) at hGraph
  rw [hGraph]
  have hJ := vectorCoarea_split_row_gram_jacobian σ L
  change coarea_gram_jacobian L =
    Real.sqrt ((Matrix.fromCols (coarea_row_matrix B) (coarea_row_matrix (vectorCoareaTransverseBlock e L)) *
      (Matrix.fromCols (coarea_row_matrix B) (coarea_row_matrix (vectorCoareaTransverseBlock e L)))ᵀ).det) at hJ
  rw [hJ, ← hA]
  simpa only [vectorCoarea_derivative_basis_matrix] using
    vectorCoarea_inverse_block_ratio (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis A B

/-- Every actual regular point has a physical local inverse chart after a
permutation of standard Euclidean coordinates. Its genuine fibre graph and
inverse volume multipliers satisfy the claimed ratio throughout the chart.
Math Workspace anchor: h-8195bb5758fc7fd0
-/
theorem exists_vectorCoarea_actual_chart {d k : ℕ} {U : Set 𝔼[d]} {f : 𝔼[d] → 𝔼[k]} {x : 𝔼[d]}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : x ∈ U) (hFull : Surjective (fderiv ℝ f x)) :
    ∃ (σ : (Fin (d-k) ⊕ Fin k) ≃ Fin d) (C : OpenPartialHomeomorph 𝔼[d] (𝔼[d-k] × 𝔼[k])),
      x ∈ C.source ∧ C.source ⊆ U ∧
      (C : 𝔼[d] → 𝔼[d-k] × 𝔼[k]) = (fun u => (((vectorCoareaSplitCoordinates σ) u).1, f u)) ∧
      ContDiffOn ℝ 1 C.symm C.target ∧
      ∀ z ∈ C.target,
        rectangular_gram_jacobian (fderiv ℝ (fun y : 𝔼[d-k] => C.symm (y, z.2)) z.1) =
          coarea_gram_jacobian (fderiv ℝ f (C.symm z)) *
            |(fderiv ℝ (vectorCoareaSplitCoordinates σ ∘ C.symm) z).det| := by
  obtain ⟨σ, A, hSelected⟩ := exists_vectorCoarea_split_invertible_transverse (fderiv ℝ f x) hFull
  let e := vectorCoareaSplitCoordinates σ
  have hBlock : A.toContinuousLinearMap = vectorCoareaTransverseBlock e (fderiv ℝ f x) := hSelected
  have hNonzero : (vectorCoareaTransverseBlock e (fderiv ℝ f x)).det ≠ 0 := by
    rw [← hBlock]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨C, hSource, hSub, hForward, hSmooth, hDerivative⟩ := vectorCoarea_physical_chart e hU hf hx hNonzero
  refine ⟨σ, C, hSource, hSub, hForward, hSmooth, ?_⟩
  intro z hz
  obtain ⟨T, hT, hInverse⟩ := hDerivative z hz
  exact vectorCoarea_actual_chart_derivative_ratio σ (fderiv ℝ f (C.symm z)) T hT hInverse

end MathLibrary.GeometricMeasureTheory

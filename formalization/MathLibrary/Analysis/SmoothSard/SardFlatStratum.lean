import MathLibrary.Analysis.SmoothSard.SardHypersurfaceChart
import MathLibrary.Analysis.SmoothSard.SardLocalNullImage
import MathLibrary.Analysis.SmoothSard.SardJetScalar
import MathLibrary.Analysis.SmoothSard.SardEuclideanCoordinateTransport

namespace MathLibrary.Analysis.SmoothSard

open Set MeasureTheory
open scoped ContDiff Topology

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A strict flat stratum maps to a Lebesgue null set by the
lower-dimensional Sard conclusion applied to its local hypersurfaces.

Math Workspace anchor: h-958066b95a208456
-/
theorem volume_image_strict_flat_stratum_eq_zero {m n j : ℕ}
    {U : Set Space[m + 1]} {f : Space[m + 1] → Space[n + 1]}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hj : 0 < j)
    (hLower : ∀ (V : Set Space[m]) (g : Space[m] → Space[n + 1]),
      IsOpen V → ContDiffOn ℝ ∞ g V →
        volume (g '' {y ∈ V | ¬ Function.Surjective (fderiv ℝ g y)}) = 0) :
    volume (f '' (sardFlatSet f U j \ sardFlatSet f U (j + 1))) = 0 := by
  apply measure_image_eq_zero_of_open_local
  intro x hx
  obtain ⟨dirs, q, p, hJet, hZero, hPivot, -⟩ :=
    exists_sardJetScalar_of_mem_flat_diff hU hf hj hx
  let H := sardJetScalar f dirs q
  let A := euclidean_pivot_prod p
  let V : Set (ℝ × Space[m]) := A.symm ⁻¹' U
  let g : ℝ × Space[m] → Space[n + 1] := f ∘ A.symm
  let h : ℝ × Space[m] → ℝ := H ∘ A.symm
  have hV : IsOpen V := hU.preimage A.symm.continuous
  have hG : ContDiffOn ℝ ∞ g V :=
    hf.comp A.symm.contDiff.contDiffOn (fun _ hy => hy)
  have hH : ContDiffOn ℝ ∞ h V :=
    hJet.comp A.symm.contDiff.contDiffOn (fun _ hy => hy)
  have hxV : A x ∈ V := by
    change A.symm (A x) ∈ U
    rw [A.symm_apply_apply]
    exact hx.1.1
  have hAxis : A.symm (1, 0) = EuclideanSpace.single p 1 := by
    apply A.injective
    rw [A.apply_symm_apply]
    exact (euclidean_pivot_prod_single p).symm
  have hJDiff := (hJet.contDiffAt (hU.mem_nhds (show A.symm (A x) ∈ U from hxV))).differentiableAt
    (by simp)
  have hJChain := (hJDiff.hasFDerivAt.comp (A x) A.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hNewPivot : fderiv ℝ h (A x) (1, 0) ≠ 0 := by
    change fderiv ℝ (H ∘ A.symm) (A x) (1, 0) ≠ 0
    rw [hJChain, ContinuousLinearMap.comp_apply, A.symm_apply_apply]
    change fderiv ℝ H x (A.symm (1, 0)) ≠ 0
    rwa [hAxis]
  obtain ⟨W, hW, hxW, hWV, hNull⟩ :=
    exists_open_null_flat_image_of_scalar_pivot hV hG hH hxV hNewPivot (ν := volume) hLower
  refine ⟨A ⁻¹' W, hW.preimage A.continuous, hxW, ?_⟩
  apply measure_mono_null _ hNull
  rintro _ ⟨y, hy, rfl⟩
  have hyV : A y ∈ V := hWV hy.2
  have hyF := (hf.contDiffAt (hU.mem_nhds (show A.symm (A y) ∈ U from hyV))).differentiableAt
    (by simp)
  have hyChain := (hyF.hasFDerivAt.comp (A y) A.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hyDeriv : fderiv ℝ f y = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change fderiv ℝ f y z = 0
    rw [← iteratedFDeriv_one_apply (fun _ : Fin 1 => z)]
    rw [hy.1.1.2 1 (by decide) (by omega)]
    rfl
  refine ⟨A y, ⟨hy.2, ?_, ?_⟩, ?_⟩
  · change H (A.symm (A y)) = 0
    rw [A.symm_apply_apply]
    exact hZero hy.1.1
  · change fderiv ℝ (f ∘ A.symm) (A y) = 0
    rw [hyChain, A.symm_apply_apply, hyDeriv, ContinuousLinearMap.zero_comp]
  · change f (A.symm (A y)) = f y
    rw [A.symm_apply_apply]

end MathLibrary.Analysis.SmoothSard

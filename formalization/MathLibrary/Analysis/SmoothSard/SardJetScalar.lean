import MathLibrary.Analysis.SmoothSard.SardFlatEuclideanImage
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

open Set
open scoped ContDiff ENat

namespace MathLibrary.Analysis

/-- A scalar partial derivative of order `j`, obtained by evaluating the Fréchet derivative
on a fixed tuple of standard coordinate vectors and taking one output coordinate. -/
noncomputable def sardJetScalar {m n j : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (directions : Fin j → Fin m) (q : Fin n) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  iteratedFDeriv ℝ j F x (fun i ↦ EuclideanSpace.single (directions i) 1) q

/-- At a point of the strict flat stratum, a fixed scalar derivative component vanishes on the
whole flat set and has a nonzero derivative in an actual coordinate direction at the point.

Math Workspace anchor: h-958066b95a208456
-/
theorem exists_sardJetScalar_of_mem_flat_diff {m n j : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hj : 0 < j)
    (hx : x ∈ sardFlatSet F U j \ sardFlatSet F U (j + 1)) :
    ∃ (directions : Fin j → Fin m) (q : Fin n) (p : Fin m),
      ContDiffOn ℝ ∞ (sardJetScalar F directions q) U ∧
      EqOn (sardJetScalar F directions q) (fun _ ↦ 0) (sardFlatSet F U j) ∧
      fderiv ℝ (sardJetScalar F directions q) x (EuclideanSpace.single p 1) ≠ 0 ∧
      fderiv ℝ (sardJetScalar F directions q) x ≠ 0 := by
  have hNonzero : ∃ (v : Fin (j + 1) → Fin m) (q : Fin n),
      iteratedFDeriv ℝ (j + 1) F x (fun i ↦ EuclideanSpace.single (v i) 1) q ≠ 0 := by
    by_contra! hZero
    apply hx.2
    refine mem_sardFlatSet_iff_coordinate_jets.mpr ⟨hx.1.1, ?_⟩
    intro i hi hij v q
    rcases lt_or_eq_of_le hij with hlt | rfl
    · rw [hx.1.2 i hi (Nat.lt_succ_iff.mp hlt)]
      rfl
    · exact hZero v q
  obtain ⟨v, q, hv⟩ := hNonzero
  let directions : Fin j → Fin m := fun i ↦ v i.succ
  let L : (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) q).comp
      (ContinuousMultilinearMap.apply ℝ _ _ (fun i ↦ EuclideanSpace.single (directions i) 1))
  have hJetAt {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ U) :
      ContDiffAt ℝ ∞ (iteratedFDeriv ℝ j F) y :=
    (hF.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (by
      change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      rw [← WithTop.coe_add, top_add])
  have hSmooth : ContDiffOn ℝ ∞ (sardJetScalar F directions q) U := by
    intro y hy
    exact ((hJetAt hy).continuousLinearMap_comp L).contDiffWithinAt
  have hDerivative : HasFDerivAt (sardJetScalar F directions q)
      (L.comp (fderiv ℝ (iteratedFDeriv ℝ j F) x)) x := by
    exact L.hasFDerivAt.comp x
      (((hJetAt hx.1.1).differentiableAt (by simp)).hasFDerivAt)
  have hAxis : fderiv ℝ (sardJetScalar F directions q) x (EuclideanSpace.single (v 0) 1) ≠ 0 := by
    rw [hDerivative.fderiv]
    rw [iteratedFDeriv_succ_apply_left] at hv
    exact hv
  refine ⟨directions, q, v 0, hSmooth, ?_, hAxis, ?_⟩
  · intro y hy
    unfold sardJetScalar
    rw [hy.2 j hj le_rfl]
    rfl
  · intro hZero
    exact hAxis (by rw [hZero]; rfl)

end MathLibrary.Analysis

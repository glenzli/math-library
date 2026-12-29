import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace MathLibrary.GeometricMeasureTheory

open Filter
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivative of `(x',x'') ↦ (x',f(x',x''))` in a chart with an invertible
transverse derivative. Its inverse is given by genuine block elimination. -/
def vectorCoareaBlockEquiv (A : Y ≃L[ℝ] Y) (B : X →L[ℝ] Y) :
    (X × Y) ≃L[ℝ] (X × Y) where
  toLinearEquiv :=
    { toFun := fun p => (p.1, B p.1 + A p.2)
      invFun := fun q => (q.1, A.symm (q.2 - B q.1))
      left_inv := by
        intro p
        apply Prod.ext
        · rfl
        · change A.symm (B p.1 + A p.2 - B p.1) = p.2
          simp
      right_inv := by
        intro q
        apply Prod.ext
        · rfl
        · change B q.1 + A (A.symm (q.2 - B q.1)) = q.2
          simp
      map_add' := by
        intro p q
        apply Prod.ext
        · rfl
        · change B (p.1 + q.1) + A (p.2 + q.2) = (B p.1 + A p.2) + (B q.1 + A q.2)
          simp only [map_add]
          abel
      map_smul' := by
        intro r p
        apply Prod.ext
        · rfl
        · change B (r • p.1) + A (r • p.2) = r • (B p.1 + A p.2)
          simp only [map_smul, smul_add] }
  continuous_toFun := continuous_fst.prodMk ((B.continuous.comp continuous_fst).add
    (A.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk (A.symm.continuous.comp
    (continuous_snd.sub (B.continuous.comp continuous_fst)))

variable [CompleteSpace X] [CompleteSpace Y]

/-- At an actual C¹ map with a specified invertible transverse block,
the inverse chart fixes the horizontal coordinate, lies on the correct fibre,
and has horizontal fibre derivative `-A⁻¹ B`. -/
theorem vectorCoarea_inverse_chart {f : X × Y → Y} {p : X × Y}
    (A : Y ≃L[ℝ] Y) (B : X →L[ℝ] Y) (hSmooth : ContDiffAt ℝ 1 f p)
    (hDerivative : HasFDerivAt f
      (B.comp (ContinuousLinearMap.fst ℝ X Y) +
        A.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ X Y)) p) :
    ∃ e : OpenPartialHomeomorph (X × Y) (X × Y),
      (e : X × Y → X × Y) = (fun x => (x.1, f x)) ∧ p ∈ e.source ∧
      (∀ q ∈ e.target, (e.symm q).1 = q.1 ∧ f (e.symm q) = q.2) ∧
      HasFDerivAt (e.symm : X × Y → X × Y) (vectorCoareaBlockEquiv A B).symm.toContinuousLinearMap
        (p.1, f p) ∧
      HasFDerivAt (fun y : X => (e.symm (y, f p)).2) (-A.symm.toContinuousLinearMap.comp B) p.1 := by
  let g (x : X × Y) := (x.1, f x)
  have hSmoothG : ContDiffAt ℝ 1 g p := contDiffAt_fst.prodMk hSmooth
  have hDerivativeG : HasFDerivAt g (vectorCoareaBlockEquiv A B).toContinuousLinearMap p := by
    refine (hasFDerivAt_fst.prodMk hDerivative).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    rfl
  have hStrict := hSmoothG.hasStrictFDerivAt' hDerivativeG one_ne_zero
  let e := hStrict.toOpenPartialHomeomorph g
  have hInverse : HasFDerivAt (e.symm : X × Y → X × Y)
      (vectorCoareaBlockEquiv A B).symm.toContinuousLinearMap (p.1, f p) := hStrict.to_localInverse.hasFDerivAt
  refine ⟨e, rfl, hStrict.mem_toOpenPartialHomeomorph_source, ?_, hInverse, ?_⟩
  · intro q hq
    have h : ((e.symm q).1, f (e.symm q)) = q := e.right_inv hq
    have hHorizontal := congrArg (Prod.fst : X × Y → X) h
    have hFiber := congrArg (Prod.snd : X × Y → Y) h
    exact ⟨hHorizontal, hFiber⟩
  · have hIn : HasFDerivAt (fun y : X => (y, f p)) (ContinuousLinearMap.inl ℝ X Y) p.1 := by
      refine ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const (f p) p.1)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro x
      rfl
    refine (hasFDerivAt_snd.comp p.1 (hInverse.comp p.1 hIn)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro x
    change A.symm (0 - B x) = -(A.symm (B x))
    simp

end MathLibrary.GeometricMeasureTheory

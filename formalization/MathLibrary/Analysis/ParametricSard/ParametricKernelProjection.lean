import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace MathLibrary.Analysis

variable {X P Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For the surjective total map `(v, w) ↦ A v + B w`, the second-coordinate projection
restricted to its kernel is surjective exactly when the first map `A` is surjective.

Math Workspace anchor: h-5772cee359eb76df
-/
theorem surjective_snd_comp_ker_coprod_iff {A : X →L[ℝ] Y} {B : P →L[ℝ] Y}
    (hTotal : Function.Surjective (A.coprod B)) :
    Function.Surjective ((ContinuousLinearMap.snd ℝ X P).comp (A.coprod B).ker.subtypeL) ↔
      Function.Surjective A := by
  constructor
  · intro hProjection y
    obtain ⟨⟨v, w⟩, hValue⟩ := hTotal y
    obtain ⟨⟨⟨v₀, w₀⟩, hKernel⟩, hParam⟩ := hProjection w
    change w₀ = w at hParam
    subst w₀
    change A v₀ + B w = 0 at hKernel
    have hA₀ : A v₀ = -B w := eq_neg_of_add_eq_zero_left hKernel
    refine ⟨v - v₀, ?_⟩
    rw [map_sub, hA₀, sub_neg_eq_add]
    exact hValue
  · intro hA w
    obtain ⟨v, hv⟩ := hA (-B w)
    refine ⟨⟨(v, w), ?_⟩, rfl⟩
    change A v + B w = 0
    rw [hv, neg_add_cancel]

/-- The actual total Fréchet derivative is the copairing of the two slice derivatives.

Math Workspace anchor: h-5772cee359eb76df
-/
theorem fderiv_prod_eq_coprod_slices {F : X × P → Y} {q : X × P}
    (hF : DifferentiableAt ℝ F q) :
    fderiv ℝ F q =
      (fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1).coprod
        (fderiv ℝ (fun b : P ↦ F (q.1, b)) q.2) := by
  have hLeft := (hF.hasFDerivAt.comp q.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2)).fderiv
  have hRight := (hF.hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv
  apply ContinuousLinearMap.ext
  intro z
  rw [show fderiv ℝ (fun x : X ↦ F (x, q.2)) q.1 = _ from hLeft,
    show fderiv ℝ (fun b : P ↦ F (q.1, b)) q.2 = _ from hRight]
  change fderiv ℝ F q z = fderiv ℝ F q (z.1, 0) + fderiv ℝ F q (0, z.2)
  rw [← map_add]
  simp

end MathLibrary.Analysis

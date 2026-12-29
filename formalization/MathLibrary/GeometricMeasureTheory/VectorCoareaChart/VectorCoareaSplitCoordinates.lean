import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Reorder the physical Euclidean coordinates and separate the horizontal
and transverse factors without changing Lebesgue volume. -/
noncomputable def vectorCoareaSplitCoordinates {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d) :
    𝔼[d] ≃L[ℝ] (𝔼[m] × 𝔼[k]) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv.trans
    EuclideanSpace.sumEquivProd

theorem vectorCoareaSplitCoordinates_preserves_volume {d m k : ℕ}
    (σ : (Fin m ⊕ Fin k) ≃ Fin d) : MeasurePreserving (vectorCoareaSplitCoordinates σ) volume
      ((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])) := by
  let e₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  let e₂ : EuclideanSpace ℝ (Fin m ⊕ Fin k) ≃ₗᵢ[ℝ] WithLp 2 (𝔼[m] × 𝔼[k]) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin k => ℝ)
  have h₁ : MeasurePreserving e₁ := e₁.measurePreserving
  have h₂ : MeasurePreserving e₂ := e₂.measurePreserving
  let e₃ : WithLp 2 (𝔼[m] × 𝔼[k]) ≃L[ℝ] (𝔼[m] × 𝔼[k]) :=
    WithLp.prodContinuousLinearEquiv _ _ _ _
  have h₃ : MeasurePreserving e₃ volume ((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])) :=
    WithLp.volume_preserving_ofLp (𝔼[m]) (𝔼[k])
  exact h₃.comp (h₂.comp h₁)

/-- The two factors really are the selected coordinate subvectors. -/
@[simp]
theorem vectorCoareaSplitCoordinates_apply {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (x : 𝔼[d]) : vectorCoareaSplitCoordinates σ x =
      (WithLp.toLp 2 (fun i : Fin m => x (σ (Sum.inl i))),
        WithLp.toLp 2 (fun j : Fin k => x (σ (Sum.inr j)))) := by
  rfl

/-- The split sends the actual Euclidean basis to the product standard basis
with indices reindexed by the chosen permutation. -/
theorem vectorCoareaSplitCoordinates_basis {d m k : ℕ} (σ : (Fin m ⊕ Fin k) ≃ Fin d)
    (j : Fin m ⊕ Fin k) :
    vectorCoareaSplitCoordinates σ ((EuclideanSpace.basisFun (Fin d) ℝ) (σ j)) =
      ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin k) ℝ).toBasis) j := by
  apply Prod.ext
  · apply PiLp.ext
    intro i
    cases j <;> simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Function.comp_def]
  · apply PiLp.ext
    intro i
    cases j <;> simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Function.comp_def]

end MathLibrary.GeometricMeasureTheory

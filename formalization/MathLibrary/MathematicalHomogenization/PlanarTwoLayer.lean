import MathLibrary.MathematicalHomogenization.TwoLayerConduction
import Mathlib.Tactic.FinCases

/-! # Explicit planar laminate readouts with normal–tangential coupling -/

set_option autoImplicit false

namespace MathLibrary.MathematicalHomogenization

/-- Entries of a symmetric conductivity in normal–tangential coordinates. -/
structure PlanarLayer where
  normal : ℝ
  coupling : ℝ
  tangent : ℝ

noncomputable section

/-- The scalar tangential Schur complement in one layer. -/
def PlanarLayer.schur (A : PlanarLayer) : ℝ :=
  A.tangent - A.coupling ^ 2 / A.normal

/-- The three cell averages in the planar instance of (14.1). -/
def planarAverages (A B : PlanarLayer) (f : ℝ) : ℝ × ℝ × ℝ :=
  (layerArithmetic A.normal⁻¹ B.normal⁻¹ f,
    layerArithmetic (A.coupling / A.normal) (B.coupling / B.normal) f,
    layerArithmetic A.schur B.schur f)

/-- Effective planar conductivity written from its three cell averages. -/
def planarEffective (averages : ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let (α, β, Γ) := averages
  Matrix.of ![![α⁻¹, β / α], ![β / α, Γ + β ^ 2 / α]]

/-- The constant normal component of the cell flux with the convention of chapter 14. -/
def planarNormalFlux (averages : ℝ × ℝ × ℝ) (normal tangent : ℝ) : ℝ :=
  (normal + averages.2.1 * tangent) / averages.1

/-- Temperature gradient in a layer obtained by solving its local normal-flux equation. -/
def PlanarLayer.normalGradient (A : PlanarLayer) (flux tangent : ℝ) : ℝ :=
  (flux - A.coupling * tangent) / A.normal

/-- The local normal part of the flux `A∇u`. -/
def PlanarLayer.normalReadout (A : PlanarLayer) (normal tangent : ℝ) : ℝ :=
  A.normal * normal + A.coupling * tangent

/-- Exercise 14.1. The two readouts of an isotropic quarter-thickness layer.
Math Workspace anchor: h-0a43c67e8eb81deb -/
theorem quarter_thickness_isotropic_layers :
    let m := planarAverages ⟨1, 0, 1⟩ ⟨4, 0, 4⟩ (1 / 4)
    m.1 = 7 / 16 ∧ m.2.1 = 0 ∧
    m.1⁻¹ = 16 / 7 ∧ m.2.2 = 13 / 4 ∧
    planarEffective m = Matrix.diagonal ![(16 / 7 : ℝ), 13 / 4] := by
  have hmatrix : planarEffective (planarAverages ⟨1, 0, 1⟩ ⟨4, 0, 4⟩ (1 / 4)) =
      Matrix.diagonal ![(16 / 7 : ℝ), 13 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planarEffective, planarAverages, PlanarLayer.schur,
        layerArithmetic, Matrix.diagonal]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, hmatrix⟩ <;>
    norm_num [planarAverages, PlanarLayer.schur, layerArithmetic]

/-- Exercise 14.2. Equal proportions cancel the effective coupling while the
two layers retain opposite normal gradients under a tangential load.
Math Workspace anchor: h-bf16e0e9e4028c4e -/
theorem balanced_coupled_layers (p : ℝ) :
    let A : PlanarLayer := ⟨2, 1, 3⟩
    let B : PlanarLayer := ⟨2, -1, 3⟩
    let m := planarAverages A B (1 / 2)
    let q := planarNormalFlux m 0 p
    m = (1 / 2, 0, 5 / 2) ∧ A.schur = 5 / 2 ∧ B.schur = 5 / 2 ∧
    planarEffective m = Matrix.diagonal ![(2 : ℝ), 5 / 2] ∧
    q = 0 ∧ A.normalGradient q p = -p / 2 ∧ B.normalGradient q p = p / 2 ∧
    A.normalReadout (A.normalGradient q p) p = 0 ∧
    B.normalReadout (B.normalGradient q p) p = 0 := by
  have hmatrix : planarEffective (planarAverages ⟨2, 1, 3⟩ ⟨2, -1, 3⟩ (1 / 2)) =
      Matrix.diagonal ![(2 : ℝ), 5 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planarEffective, planarAverages, PlanarLayer.schur,
        layerArithmetic, Matrix.diagonal]
  dsimp only
  refine ⟨?_, ?_, ?_, hmatrix, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [planarAverages, PlanarLayer.schur, layerArithmetic,
      planarNormalFlux, PlanarLayer.normalGradient, PlanarLayer.normalReadout] <;> ring

/-- Exercise 14.4. Increasing the positive-coupling layer to three quarters
creates a nonzero normal response for every nonzero tangential load.
Math Workspace anchor: h-346e6d0fedb45d6e -/
theorem unbalanced_coupled_layers (p : ℝ) :
    let m := planarAverages ⟨2, 1, 3⟩ ⟨2, -1, 3⟩ (3 / 4)
    m = (1 / 2, 1 / 4, 5 / 2) ∧
    planarEffective m = Matrix.of ![![(2 : ℝ), 1 / 2], ![1 / 2, 21 / 8]] ∧
    planarNormalFlux m 0 p = p / 2 ∧ (planarNormalFlux m 0 p ≠ 0 ↔ p ≠ 0) := by
  have hmatrix : planarEffective (planarAverages ⟨2, 1, 3⟩ ⟨2, -1, 3⟩ (3 / 4)) =
      Matrix.of ![![(2 : ℝ), 1 / 2], ![1 / 2, 21 / 8]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planarEffective, planarAverages, PlanarLayer.schur, layerArithmetic]
  have hflux : planarNormalFlux (planarAverages ⟨2, 1, 3⟩ ⟨2, -1, 3⟩ (3 / 4)) 0 p = p / 2 := by
    norm_num [planarAverages, PlanarLayer.schur, layerArithmetic, planarNormalFlux]
    ring
  dsimp only
  refine ⟨?_, hmatrix, hflux, ?_⟩
  · norm_num [planarAverages, PlanarLayer.schur, layerArithmetic]
  · rw [hflux]
    simp

end

end MathLibrary.MathematicalHomogenization

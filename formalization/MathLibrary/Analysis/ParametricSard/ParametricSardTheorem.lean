import MathLibrary.Analysis.SmoothSard.SardLocalNullImage
import MathLibrary.Analysis.ParametricSard.ParametricSardChartImage
import MathLibrary.Analysis.ParametricSard.ParametricSardZeroFiber

namespace MathLibrary.Analysis.ParametricSard

open Set MeasureTheory
open scoped ContDiff Topology

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Regular total zeros imply that parameters with a nonregular slice zero
form a Lebesgue null set.

Math Workspace anchor: h-cb08f36b45a94744
-/
theorem volume_parametric_nonregular_parameters_eq_zero {p : ℕ} (hp : 0 < p)
    {U : Set X} {P : Set Space[p]} {F : X × Space[p] → Y}
    (hU : IsOpen U) (hP : IsOpen P) (hF : ContDiffOn ℝ ∞ F (U ×ˢ P))
    (hTotal : ∀ z ∈ U ×ˢ P, F z = 0 → Function.Surjective (fderiv ℝ F z)) :
    volume {b ∈ P | ∃ x ∈ U, F (x, b) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun v => F (v, b)) x)} = 0 := by
  letI := FiniteDimensional.complete ℝ X
  let B : Set (X × Space[p]) := {z ∈ U ×ˢ P | F z = 0 ∧
    ¬ Function.Surjective (fderiv ℝ (fun x => F (x, z.2)) z.1)}
  have hBad : {b ∈ P | ∃ x ∈ U, F (x, b) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun v => F (v, b)) x)} = Prod.snd '' B := by
    ext b
    constructor
    · rintro ⟨hb, x, hx, hZero, hRank⟩
      exact ⟨(x, b), ⟨⟨hx, hb⟩, hZero, hRank⟩, rfl⟩
    · rintro ⟨⟨x, b⟩, hz, rfl⟩
      exact ⟨hz.1.2, x, hz.1.1, hz.2.1, hz.2.2⟩
  rw [hBad]
  apply SmoothSard.measure_image_eq_zero_of_open_local
  intro z hz
  have hAmbient := hU.prod hP
  obtain ⟨W, V, ψ, hW, hzW, hWAmbient, hV, -, -, hψ, hImage, hRange⟩ :=
    exists_smooth_zeroFiber_parametrization hAmbient hF hz.1 hz.2.1
      (hTotal z hz.1 hz.2.1)
  have hChartTotal y (hy : y ∈ V) :
      DifferentiableAt ℝ F (ψ y) ∧ Function.Surjective (fderiv ℝ F (ψ y)) := by
    have hψV : ψ y ∈ {z ∈ W | F z = 0} := hImage ▸ ⟨y, hy, rfl⟩
    have hyAmbient := hWAmbient hψV.1
    exact ⟨(hF.contDiffAt (hAmbient.mem_nhds hyAmbient)).differentiableAt (by simp),
      hTotal (ψ y) hyAmbient hψV.2⟩
  refine ⟨W, hW, hzW, ?_⟩
  apply measure_mono_null _ (volume_bad_parameter_image_of_zeroFiber_chart hp hV hψ hRange hChartTotal)
  rintro _ ⟨w, hw, rfl⟩
  have hwChart : w ∈ ψ '' V := hImage.symm ▸ ⟨hw.2, hw.1.2.1⟩
  obtain ⟨y, hy, rfl⟩ := hwChart
  exact ⟨y, ⟨hy, hw.1.2.2⟩, rfl⟩

/-- Almost every parameter in the open parameter set has a regular zero slice.

Math Workspace anchor: h-cb08f36b45a94744
-/
theorem ae_parametric_zero_regular {p : ℕ} (hp : 0 < p)
    {U : Set X} {P : Set Space[p]} {F : X × Space[p] → Y}
    (hU : IsOpen U) (hP : IsOpen P) (hF : ContDiffOn ℝ ∞ F (U ×ˢ P))
    (hTotal : ∀ z ∈ U ×ˢ P, F z = 0 → Function.Surjective (fderiv ℝ F z)) :
    ∀ᵐ b ∂volume.restrict P, ∀ x ∈ U, F (x, b) = 0 →
      Function.Surjective (fderiv ℝ (fun v => F (v, b)) x) := by
  rw [ae_restrict_iff' hP.measurableSet, ae_iff]
  apply measure_mono_null _ (volume_parametric_nonregular_parameters_eq_zero hp hU hP hF hTotal)
  intro b hb
  change ¬ (b ∈ P → ∀ x ∈ U, F (x, b) = 0 →
    Function.Surjective (fderiv ℝ (fun v => F (v, b)) x)) at hb
  push Not at hb
  exact hb

/-- If the slice source has smaller dimension than the target, almost every
parameter yields a slice without a zero.

Math Workspace anchor: h-cb08f36b45a94744
-/
theorem ae_parametric_no_zero_of_finrank_lt {p : ℕ} (hp : 0 < p)
    (hDim : Module.finrank ℝ X < Module.finrank ℝ Y)
    {U : Set X} {P : Set Space[p]} {F : X × Space[p] → Y}
    (hU : IsOpen U) (hP : IsOpen P) (hF : ContDiffOn ℝ ∞ F (U ×ˢ P))
    (hTotal : ∀ z ∈ U ×ˢ P, F z = 0 → Function.Surjective (fderiv ℝ F z)) :
    ∀ᵐ b ∂volume.restrict P, ∀ x ∈ U, F (x, b) ≠ 0 := by
  filter_upwards [ae_parametric_zero_regular hp hU hP hF hTotal] with b hb
  intro x hx hz
  let A := (fderiv ℝ (fun v => F (v, b)) x).toLinearMap
  have hRange : A.range = ⊤ := LinearMap.range_eq_top.mpr (hb x hx hz)
  have hRank := A.finrank_range_le
  rw [hRange, finrank_top] at hRank
  exact (Nat.not_le_of_gt hDim) hRank

end MathLibrary.Analysis.ParametricSard

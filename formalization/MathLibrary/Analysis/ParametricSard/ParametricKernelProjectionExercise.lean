import MathLibrary.Analysis.ParametricSard.ParametricKernelProjection

namespace MathLibrary.Analysis

/-- For `A = 0` and `B = id` on the real line, the total map is onto, its kernel
is the first axis, and the parameter projection on that axis is zero.

Math Workspace anchor: h-1372e636a244bae9
-/
theorem parametric_kernel_projection_zero_identity :
    let A : ℝ →L[ℝ] ℝ := 0
    let B : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let L := A.coprod B
    let π := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.ker.subtypeL
    L = ContinuousLinearMap.snd ℝ ℝ ℝ ∧ Function.Surjective L ∧
      (L.ker : Set (ℝ × ℝ)) = {z | z.2 = 0} ∧ π = 0 ∧
      ¬ Function.Surjective π ∧ ¬ Function.Surjective A := by
  dsimp only
  let A : ℝ →L[ℝ] ℝ := 0
  let L := A.coprod (ContinuousLinearMap.id ℝ ℝ)
  let π := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.ker.subtypeL
  change L = ContinuousLinearMap.snd ℝ ℝ ℝ ∧ Function.Surjective L ∧
    (L.ker : Set (ℝ × ℝ)) = {z | z.2 = 0} ∧ π = 0 ∧
    ¬ Function.Surjective π ∧ ¬ Function.Surjective A
  have hTotal : L = ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro z
    simp [L, A]
  have hSurj : Function.Surjective L := by
    rw [hTotal]
    exact fun w ↦ ⟨(0, w), rfl⟩
  have hKer : (L.ker : Set (ℝ × ℝ)) = {z | z.2 = 0} := by rw [hTotal]; rfl
  have hZero : π = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change z.val.2 = 0
    have hz : z.val ∈ (L.ker : Set (ℝ × ℝ)) := z.property
    rwa [hKer] at hz
  have hNotA : ¬ Function.Surjective A := by
    intro h
    obtain ⟨v, hv⟩ := h 1
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [A] using hv.symm)
  exact ⟨hTotal, hSurj, hKer, hZero,
    fun h ↦ hNotA ((surjective_snd_comp_ker_coprod_iff hSurj).1 h), hNotA⟩

end MathLibrary.Analysis

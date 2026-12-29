import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Bounded test functions extend to the ambient metric space -/

open Set
open scoped NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- A bounded real Lipschitz test on a subset extends to the ambient
metric space with the same Lipschitz constant and the same unit bound. -/
theorem exists_bounded_lipschitz_extension {X : Type*} [MetricSpace X] {s : Set X}
    {L : ℝ≥0} {f : s → ℝ} (hf : LipschitzWith L f) (hBound : ∀ x, |f x| ≤ 1) :
    ∃ g : X → ℝ, LipschitzWith L g ∧ (∀ x, |g x| ≤ 1) ∧ ∀ x : s, g x = f x := by
  classical
  let initial (x : X) : ℝ := if hx : x ∈ s then f ⟨x, hx⟩ else 0
  have hInitial : LipschitzOnWith L initial s := by
    intro x hx y hy
    simpa only [initial, dif_pos hx, dif_pos hy] using hf ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg, hAgree⟩ := hInitial.extend_real
  have hLe : (-1 : ℝ) ≤ 1 := by norm_num
  let clip := projIcc (-1 : ℝ) 1 hLe
  have hClip : LipschitzWith 1 (fun t => (clip t : ℝ)) := by
    simpa only [Function.comp_apply, mul_one] using
      (LipschitzWith.subtype_val (Icc (-1 : ℝ) 1)).comp (LipschitzWith.projIcc hLe)
  refine ⟨fun x => (clip (g x) : ℝ), ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, one_mul] using hClip.comp hg
  · exact fun x => abs_le.mpr (clip (g x)).property
  · intro x
    have hValue : g x = f x := by
      simpa only [initial, dif_pos x.property] using (hAgree x.property).symm
    change (clip (g x) : ℝ) = f x
    rw [hValue]
    exact congrArg Subtype.val (projIcc_of_mem hLe (abs_le.mp (hBound x)))

end MathLibrary.GeometricMeasureTheory

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.Abel

namespace MathLibrary.Analysis.SmoothSard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a height coordinate, a product map has a surjective derivative exactly
when the derivative of the remaining slice is surjective.

Math Workspace anchor: h-238d51524ce744d5
-/
theorem surjective_fderiv_heightGraph_iff_surjective_slice {g : ℝ × E → F} {p : ℝ × E}
    (hg : DifferentiableAt ℝ g p) :
    Function.Surjective (fderiv ℝ (fun z : ℝ × E => (z.1, g z)) p) ↔
      Function.Surjective (fderiv ℝ (fun y : E => g (p.1, y)) p.2) := by
  let L := fderiv ℝ g p
  have hGraph (z : ℝ × E) :
      fderiv ℝ (fun v : ℝ × E => (v.1, g v)) p z = (z.1, L z) := by
    have hh := (hasFDerivAt_fst.prodMk hg.hasFDerivAt).fderiv
    rw [hh]
    rfl
  have hSlice (y : E) :
      fderiv ℝ (fun w : E => g (p.1, w)) p.2 y = L (0, y) := by
    have hh := (hg.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
    change fderiv ℝ (g ∘ fun w : E => (p.1, w)) p.2 y = L (0, y)
    rw [hh]
    rfl
  constructor
  · intro h z
    obtain ⟨⟨t, y⟩, hy⟩ := h (0, z)
    rw [hGraph] at hy
    have ht : t = 0 := congrArg Prod.fst hy
    subst t
    exact ⟨y, (hSlice y).trans (congrArg Prod.snd hy)⟩
  · intro h z
    obtain ⟨y, hy⟩ := h (z.2 - L (z.1, 0))
    rw [hSlice] at hy
    refine ⟨(z.1, y), ?_⟩
    rw [hGraph]
    apply Prod.ext
    · rfl
    · change L (z.1, y) = z.2
      have hSplit : ((z.1, y) : ℝ × E) = (z.1, 0) + (0, y) := by simp
      rw [hSplit, map_add, hy]
      abel

end MathLibrary.Analysis.SmoothSard

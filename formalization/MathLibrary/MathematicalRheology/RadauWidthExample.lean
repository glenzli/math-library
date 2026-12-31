import MathLibrary.MathematicalRheology.StieltjesMinimax

/-! # The two-node Radau width for the uniform probability spectrum on [1, 3] -/

namespace MathLibrary.MathematicalRheology

open Set

/-- The two-node left Radau quadrature for the uniform probability spectrum on [1, 3].

Math Workspace anchor: h-291a06780d664db7
-/
noncomputable def uniformLeftRadau (f : ℝ → ℝ) : ℝ :=
  (1 / 4) * f 1 + (3 / 4) * f (7 / 3)

/-- The two-node right Radau quadrature for the uniform probability spectrum on [1, 3].

Math Workspace anchor: h-291a06780d664db7
-/
noncomputable def uniformRightRadau (f : ℝ → ℝ) : ℝ :=
  (3 / 4) * f (5 / 3) + (1 / 4) * f 3

/-- The left and right quadratures match mass and the first two moments. Their
average is the four-node spectrum with the corresponding halved weights.

Math Workspace anchor: h-291a06780d664db7
-/
theorem uniform_radau_moments_and_average :
    uniformLeftRadau (fun _ => 1) = 1 ∧ uniformRightRadau (fun _ => 1) = 1 ∧
    uniformLeftRadau id = 2 ∧ uniformRightRadau id = 2 ∧
    uniformLeftRadau (fun x => x ^ 2) = 13 / 3 ∧ uniformRightRadau (fun x => x ^ 2) = 13 / 3 ∧
    ∀ f : ℝ → ℝ, (uniformLeftRadau f + uniformRightRadau f) / 2 =
      (1 / 8) * f 1 + (3 / 8) * f (7 / 3) + (3 / 8) * f (5 / 3) + (1 / 8) * f 3 := by
  norm_num [uniformLeftRadau, uniformRightRadau]
  intro f
  ring

/-- The difference of third moments is the numerator of the exact response width.

Math Workspace anchor: h-291a06780d664db7
-/
theorem uniform_radau_width {s : ℝ} (hs : 0 < s) :
    uniformRightRadau (fun x => x ^ 3) - uniformLeftRadau (fun x => x ^ 3) = 4 / 9 ∧
    uniformLeftRadau (fun x => 1 / (s + x)) - uniformRightRadau (fun x => 1 / (s + x)) =
      (4 / 9) / ((s + 1) * (s + 7 / 3) * (s + 5 / 3) * (s + 3)) := by
  constructor
  · norm_num [uniformLeftRadau, uniformRightRadau]
  · have h₁ : s + 1 ≠ 0 := ne_of_gt (by linarith)
    have h₂ : s + 7 / 3 ≠ 0 := ne_of_gt (by linarith)
    have h₃ : s + 5 / 3 ≠ 0 := ne_of_gt (by linarith)
    have h₄ : s + 3 ≠ 0 := ne_of_gt (by linarith)
    unfold uniformLeftRadau uniformRightRadau
    field_simp [h₁, h₂, h₃, h₄]
    ring

/-- The attained Radau endpoints give the exact minimax absolute error at
parameter one, by the pointwise minimax theorem.

Math Workspace anchor: h-291a06780d664db7
-/
theorem uniform_radau_minimax_at_one {ι : Type*} (H : ι → ℝ)
    (hL : IsLeast (range H) (uniformRightRadau (fun x => 1 / (1 + x))))
    (hU : IsGreatest (range H) (uniformLeftRadau (fun x => 1 / (1 + x)))) :
    let L := uniformRightRadau (fun x => 1 / (1 + x))
    let U := uniformLeftRadau (fun x => 1 / (1 + x))
    U - L = 1 / 160 ∧ IsGreatest (range fun ν => |H ν - (L + U) / 2|) (1 / 320) ∧
      IsLeast {r : ℝ | ∃ E : ℝ, ∀ ν, |H ν - E| ≤ r} (1 / 320) := by
  have hWidth : uniformLeftRadau (fun x => 1 / (1 + x)) - uniformRightRadau (fun x => 1 / (1 + x)) =
      1 / 160 := by norm_num [uniformLeftRadau, uniformRightRadau]
  have hHalf : ((1 : ℝ) / 160) / 2 = 1 / 320 := by norm_num
  exact ⟨hWidth, by simpa only [hWidth, hHalf] using (stieltjes_absolute_minimax H hL hU).2⟩

end MathLibrary.MathematicalRheology

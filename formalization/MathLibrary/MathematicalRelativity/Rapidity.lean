import MathLibrary.MathematicalRelativity.LorentzBoost
import MathLibrary.MathematicalRelativity.TimelikeVelocity
import Mathlib.Analysis.SpecialFunctions.Artanh

/-! # Velocity parameters and the sign of rapidity -/

namespace MathLibrary.MathematicalRelativity

open Matrix Set

noncomputable section

/-- The standard matrix in the moving-frame velocity convention.
Math Workspace anchor: h-7041714ab09a32b8 -/
def velocityMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![velocityFactor β, -(velocityFactor β * β);
    -(velocityFactor β * β), velocityFactor β]

/-- The matrix acts on time-space coordinate columns by the velocity map.
Math Workspace anchor: h-7041714ab09a32b8 -/
theorem velocityMatrix_mulVec (β : ℝ) (v : MinkowskiPlane) :
    velocityMatrix β *ᵥ ![v.1, v.2] = ![(velocityMap β v).1, (velocityMap β v).2] := by
  ext i
  fin_cases i <;> simp [velocityMatrix, velocityMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private theorem velocityFactor_hyperbolic {β : ℝ} (hβ : |β| < 1) :
    Real.cosh (Real.artanh β) = velocityFactor β ∧
    Real.sinh (Real.artanh β) = velocityFactor β * β := by
  have hb : β ∈ Ioo (-1) 1 := abs_lt.mp hβ
  refine ⟨?_, ?_⟩
  · simpa only [velocityFactor, one_div] using Real.cosh_artanh hb
  · calc
      _ = β / Real.sqrt (1 - β ^ 2) := Real.sinh_artanh hb
      _ = _ := by rw [velocityFactor, div_eq_mul_inv, mul_comm]

/-- The textbook's logarithm of the null-coordinate multiplier agrees with Mathlib's rapidity.
Math Workspace anchor: h-9774ee5806e18c37 -/
theorem artanh_eq_log_velocity_multiplier {β : ℝ} (hβ : |β| < 1) :
    Real.artanh β = Real.log (velocityFactor β * (1 + β)) := by
  obtain ⟨hc, hs⟩ := velocityFactor_hyperbolic hβ
  have h : velocityFactor β * (1 + β) = Real.exp (Real.artanh β) := by
    simpa only [mul_add, mul_one, hc, hs] using Real.cosh_add_sinh (Real.artanh β)
  simpa only [Real.log_exp] using congrArg Real.log h.symm

/-- The velocity matrix is the positive-off-diagonal boost evaluated at negative rapidity.
Math Workspace anchor: h-9774ee5806e18c37 -/
theorem velocityMatrix_eq_boost_neg_artanh {β : ℝ} (hβ : |β| < 1) :
    velocityMatrix β = boostMatrix (-Real.artanh β) := by
  obtain ⟨hc, hs⟩ := velocityFactor_hyperbolic hβ
  simp only [velocityMatrix, boostMatrix, Real.cosh_neg, Real.sinh_neg, hc, hs]

/-- The dimensional speed, both hyperbolic coefficients, and the matrix have the stated signs.
Math Workspace anchor: h-aea284871edda870 -/
theorem rapidity_velocity_formula {c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    let β := v / c
    let η := Real.artanh β
    |β| < 1 ∧ Real.tanh η = β ∧ v = c * Real.tanh η ∧
    velocityFactor β = Real.cosh η ∧ velocityFactor β * β = Real.sinh η ∧
    velocityMatrix β = !![Real.cosh η, -Real.sinh η; -Real.sinh η, Real.cosh η] := by
  intro β η
  have hβ : |β| < 1 := by
    change |v / c| < 1
    rwa [abs_div, abs_of_pos hc, div_lt_one hc]
  have hη : Real.tanh η = β := Real.tanh_artanh (abs_lt.mp hβ)
  obtain ⟨hcosh, hsinh⟩ := velocityFactor_hyperbolic hβ
  refine ⟨hβ, hη, ?_, hcosh.symm, hsinh.symm, ?_⟩
  · rw [hη]
    change v = c * (v / c)
    rw [mul_comm c, div_mul_cancel₀ _ hc.ne']
  · rw [velocityMatrix_eq_boost_neg_artanh hβ]
    simp only [boostMatrix, Real.cosh_neg, Real.sinh_neg, η]

/-- Reversing a subluminal velocity gives the actual matrix inverse.
Math Workspace anchor: h-6fb35c7b381dcc87 -/
theorem velocityMatrix_inv {β : ℝ} (hβ : |β| < 1) :
    (velocityMatrix β)⁻¹ = velocityMatrix (-β) := by
  have hnβ : |-β| < 1 := by simpa only [abs_neg] using hβ
  have hodd : Real.artanh (-β) = -Real.artanh β := by
    apply Real.tanh_injective
    rw [Real.tanh_artanh (abs_lt.mp hnβ), Real.tanh_neg, Real.tanh_artanh (abs_lt.mp hβ)]
  rw [velocityMatrix_eq_boost_neg_artanh hβ, boostMatrix_inv,
    velocityMatrix_eq_boost_neg_artanh hnβ, hodd]

/-- The exact example checks the frame direction by transforming and recovering the event.
Math Workspace anchor: h-6fb35c7b381dcc87 -/
theorem negative_velocity_coordinate_example {c : ℝ} (hc : 0 < c) (L : ℝ) :
    let β := (-(3 / 5 : ℝ) * c) / c
    β = -(3 / 5) ∧ velocityFactor β = 5 / 4 ∧ Real.artanh β = -Real.log 2 ∧
    velocityMap β (5 * L, L) = (7 * L, 5 * L) ∧
    velocityMap (-β) (7 * L, 5 * L) = (5 * L, L) := by
  intro β
  have hβ : β = -(3 / 5) := mul_div_cancel_right₀ _ hc.ne'
  rw [hβ]
  have hroot : Real.sqrt (1 - (-(3 / 5 : ℝ)) ^ 2) = 4 / 5 := by
    convert Real.sqrt_sq (show 0 ≤ (4 / 5 : ℝ) by norm_num) using 1
    norm_num
  have hfactor : velocityFactor (-(3 / 5)) = 5 / 4 := by
    rw [velocityFactor, hroot]
    norm_num
  have hfactor' : velocityFactor (3 / 5) = 5 / 4 := by
    simpa only [velocityFactor, neg_sq] using hfactor
  refine ⟨rfl, hfactor, ?_, ?_, ?_⟩
  · rw [Real.artanh_eq_half_log (by norm_num [mem_Icc])]
    have hratio : (1 + -(3 / 5 : ℝ)) / (1 - -(3 / 5 : ℝ)) = ((2 : ℝ)⁻¹) ^ 2 := by norm_num
    rw [hratio, Real.log_pow, Real.log_inv]
    push_cast
    ring
  · change (velocityFactor (-(3 / 5)) * (5 * L - -(3 / 5) * L),
      velocityFactor (-(3 / 5)) * (L - -(3 / 5) * (5 * L))) = _
    rw [hfactor]
    ext <;> dsimp <;> ring
  · rw [neg_neg]
    change (velocityFactor (3 / 5) * (7 * L - (3 / 5) * (5 * L)),
      velocityFactor (3 / 5) * (5 * L - (3 / 5) * (7 * L))) = _
    rw [hfactor']
    ext <;> dsimp <;> ring

end

end MathLibrary.MathematicalRelativity

import MathLibrary.NumericalAnalysis.Quadrature.Filon.Panel.Weights

/-! # Exact aliasing examples for the directly sampled trapezoidal rule -/

open Complex Finset MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal

namespace MathLibrary.NumericalAnalysis.Quadrature.Filon

noncomputable section

/-- Treat the real and imaginary parts with the usual endpoint-weighted trapezoidal rule. -/
def directTrapezoid (g : ℝ → ℂ) (n : ℕ) (a b : ℝ) : ℂ :=
  (trapezoidal_integral (fun x => (g x).re) n a b : ℂ) +
    (trapezoidal_integral (fun x => (g x).im) n a b : ℂ) * I

/-- The uniform unit grid and the positive integer resonances used in the source. -/
def unitNode (n j : ℕ) : ℝ := (j : ℝ) / (n : ℝ)

def gridResonance (n k : ℕ) : ℝ := 2 * Real.pi * (k : ℝ) * (n : ℝ)

private theorem unitNode_zero (n : ℕ) : unitNode n 0 = 0 := by simp [unitNode]

theorem unitNode_last {n : ℕ} (hn : 0 < n) : unitNode n n = 1 := by
  simp [unitNode, Nat.cast_ne_zero.mpr hn.ne']

/-- Math Workspace anchor: h-8b2b5eedd8ffef05
Every grid point in the textbook example samples exactly the same phase. -/
theorem resonant_wave_at_node {n : ℕ} (hn : 0 < n) (k j : ℕ) :
    wave (gridResonance n k) (unitNode n j) = 1 := by
  rw [wave_eq_exp]
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have phase :
      Complex.ofReal (gridResonance n k) * Complex.ofReal (unitNode n j) * I =
        ((k * j : ℕ) : ℂ) * (2 * Real.pi * I) := by
    unfold gridResonance unitNode
    push_cast
    field_simp
  rw [phase, Complex.exp_nat_mul_two_pi_mul_I]

/-- A single Filon panel reproduces the real constant amplitude exactly. -/
theorem constant_filon_panel (c ω a b : ℝ) :
    filonPanel (fun _ => c) ω a b = oscillatoryIntegral (fun _ => c) ω a b := by
  have line : secant (fun _ => c) a b = fun _ => c := by
    funext x
    simp [secant]
  rw [filonPanel, line]

/-- Math Workspace anchor: h-72599065f4b5c1e1
Reproduction on each panel gives reproduction on the whole grid. -/
theorem constant_filon_rule (c ω : ℝ) (nodes : ℕ → ℝ) (n : ℕ) :
    filonRule (fun _ => c) ω nodes n = oscillatoryIntegral (fun _ => c) ω (nodes 0) (nodes n) := by
  have cont : Continuous (fun t : ℝ => (c : ℂ) * wave ω t) :=
    continuous_const.mul (wave_continuous ω)
  simp_rw [filonRule, constant_filon_panel, oscillatoryIntegral]
  exact sum_integral_adjacent_intervals
    (fun j _ => cont.intervalIntegrable (nodes j) (nodes (j + 1)))

private theorem direct_trapezoid_resonance {n : ℕ} (hn : 0 < n) (k : ℕ) :
    directTrapezoid (wave (gridResonance n k)) n 0 1 = 1 := by
  let g := wave (gridResonance n k)
  have zero : g 0 = 1 := by
    rw [← unitNode_zero n]
    exact resonant_wave_at_node hn k 0
  have last : g 1 = 1 := by
    rw [← unitNode_last hn]
    exact resonant_wave_at_node hn k n
  have interior (j : ℕ) : g (((j : ℝ) + 1) / (n : ℝ)) = 1 := by
    simpa only [zero_add, sub_zero, mul_one, unitNode, Nat.cast_add, Nat.cast_one]
      using resonant_wave_at_node hn k (j + 1)
  change (trapezoidal_integral (fun x => (g x).re) n 0 1 : ℂ) +
    (trapezoidal_integral (fun x => (g x).im) n 0 1 : ℂ) * I = 1
  simp [trapezoidal_integral, zero, last, interior]
  have count : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [count]
  rw [show (1 : ℂ) + ((n : ℂ) - 1) = n by ring, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Math Workspace anchor: h-8b2b5eedd8ffef05
The exact integral and Filon rule vanish at the resonance while direct trapezoids give one. -/
theorem resonant_quadrature_comparison {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    oscillatoryIntegral (fun _ => 1) (gridResonance n k) 0 1 = 0 ∧
      directTrapezoid (wave (gridResonance n k)) n 0 1 = 1 ∧
      filonRule (fun _ => 1) (gridResonance n k) (unitNode n) n = 0 := by
  have nonzero : gridResonance n k ≠ 0 := by
    unfold gridResonance
    positivity
  have endpoint0 : wave (gridResonance n k) 0 = 1 := by rw [← unitNode_zero n]; exact resonant_wave_at_node hn k 0
  have endpoint1 : wave (gridResonance n k) 1 = 1 := by rw [← unitNode_last hn]; exact resonant_wave_at_node hn k n
  have actual : oscillatoryIntegral (fun _ => 1) (gridResonance n k) 0 1 = 0 := by
    simp only [oscillatoryIntegral, Complex.ofReal_one, one_mul]
    rw [integral_wave nonzero, endpoint0, endpoint1, sub_self, zero_div]
  refine ⟨actual, direct_trapezoid_resonance hn k, ?_⟩
  rw [constant_filon_rule, unitNode_zero, unitNode_last hn, actual]

/-- Math Workspace anchor: h-50383e2bc838f1df
Reproduce the two actual eight-panel cases in Exercise 15.2. -/
theorem aliasing_exercise :
    (oscillatoryIntegral (fun _ => 1) (16 * Real.pi) 0 1 = 0 ∧
     directTrapezoid (wave (16 * Real.pi)) 8 0 1 = 1 ∧
     filonRule (fun _ => 1) (16 * Real.pi) (unitNode 8) 8 = 0) ∧
    (oscillatoryIntegral (fun _ => 1) (32 * Real.pi) 0 1 = 0 ∧
     directTrapezoid (wave (32 * Real.pi)) 8 0 1 = 1 ∧
     filonRule (fun _ => 1) (32 * Real.pi) (unitNode 8) 8 = 0) := by
  have freq1 : gridResonance 8 1 = 16 * Real.pi := by norm_num [gridResonance]; ring
  have freq2 : gridResonance 8 2 = 32 * Real.pi := by norm_num [gridResonance]; ring
  constructor
  · rw [← freq1]
    exact resonant_quadrature_comparison (by decide) (by decide)
  · rw [← freq2]
    exact resonant_quadrature_comparison (by decide) (by decide)

end
end MathLibrary.NumericalAnalysis.Quadrature.Filon

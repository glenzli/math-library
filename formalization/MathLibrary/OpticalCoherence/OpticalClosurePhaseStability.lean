import MathLibrary.OpticalCoherence.TreePathMatrixGaugeAndSplit

open SimpleGraph

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {V : Type*} {G : SimpleGraph V}

/-- The normalized phase factor of a nonzero optical baseline. -/
def opticalUnitEdgePhase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private theorem opticalUnitEdgePhase_norm {z : ℂ} (hz : z ≠ 0) :
    ‖opticalUnitEdgePhase z‖ = 1 := by
  rw [opticalUnitEdgePhase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

/-- Math Workspace anchor: h-e02f1c6f4afbcb78.
A baseline's unit phase varies by at most twice the complex error divided by
the original baseline amplitude. -/
theorem opticalUnitEdgePhase_perturbation {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    ‖opticalUnitEdgePhase z' - opticalUnitEdgePhase z‖ ≤ 2 * ‖z' - z‖ / ‖z‖ := by
  have hZ : (↑‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hZ' : (↑‖z'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz')
  have he : opticalUnitEdgePhase z' - opticalUnitEdgePhase z =
      opticalUnitEdgePhase z' * (((‖z‖ - ‖z'‖) / ‖z‖ : ℝ) : ℂ) + (z' - z) / (‖z‖ : ℂ) := by
    unfold opticalUnitEdgePhase
    push_cast
    field_simp [hZ, hZ']
    ring
  have hNormDiff : |‖z‖ - ‖z'‖| ≤ ‖z' - z‖ := by
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le z z'
  rw [he]
  calc
    _ ≤ ‖opticalUnitEdgePhase z' * (((‖z‖ - ‖z'‖) / ‖z‖ : ℝ) : ℂ)‖ +
        ‖(z' - z) / (‖z‖ : ℂ)‖ := norm_add_le _ _
    _ = |‖z‖ - ‖z'‖| / ‖z‖ + ‖z' - z‖ / ‖z‖ := by
      rw [norm_mul, opticalUnitEdgePhase_norm hz', one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (norm_nonneg z), norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    _ ≤ ‖z' - z‖ / ‖z‖ + ‖z' - z‖ / ‖z‖ :=
      add_le_add (div_le_div_of_nonneg_right hNormDiff (norm_nonneg z)) le_rfl
    _ = _ := by ring

private theorem opticalWalkUnitProduct_norm (A : V → V → ℂ)
    (hA : ∀ u v, G.Adj u v → A u v ≠ 0) {u v : V} (p : G.Walk u v) :
    ‖treeEdgeProduct (fun x y => opticalUnitEdgePhase (A x y)) p‖ = 1 := by
  induction p with
  | nil => exact norm_one
  | @cons u v w huv p ih =>
    simp only [treeEdgeProduct, norm_mul, opticalUnitEdgePhase_norm (hA u v huv), ih, mul_one]

/-- Math Workspace anchor: h-e02f1c6f4afbcb78.
The total change in a unit phase product is bounded by the sum of the actual
individual baseline error bounds, for an arbitrary finite observed walk. -/
theorem opticalWalkUnitProduct_perturbation (A A' : V → V → ℂ)
    (hA : ∀ u v, G.Adj u v → A u v ≠ 0) (hA' : ∀ u v, G.Adj u v → A' u v ≠ 0)
    {u v : V} (p : G.Walk u v) :
    ‖treeEdgeProduct (fun x y => opticalUnitEdgePhase (A' x y)) p -
        treeEdgeProduct (fun x y => opticalUnitEdgePhase (A x y)) p‖ ≤
      (p.darts.map (fun e => 2 * ‖A' e.fst e.snd - A e.fst e.snd‖ / ‖A e.fst e.snd‖)).sum := by
  induction p with
  | nil => simp [treeEdgeProduct]
  | @cons u v w huv p ih =>
    let a := opticalUnitEdgePhase (A u v)
    let a' := opticalUnitEdgePhase (A' u v)
    let b := treeEdgeProduct (fun x y => opticalUnitEdgePhase (A x y)) p
    let b' := treeEdgeProduct (fun x y => opticalUnitEdgePhase (A' x y)) p
    change ‖a' * b' - a * b‖ ≤ 2 * ‖A' u v - A u v‖ / ‖A u v‖ +
      (p.darts.map (fun e => 2 * ‖A' e.fst e.snd - A e.fst e.snd‖ / ‖A e.fst e.snd‖)).sum
    have ha : ‖a'‖ = 1 := opticalUnitEdgePhase_norm (hA' u v huv)
    have hb : ‖b‖ = 1 := opticalWalkUnitProduct_norm A hA p
    calc
      _ = ‖(a' - a) * b + a' * (b' - b)‖ := by congr 1; ring
      _ ≤ ‖(a' - a) * b‖ + ‖a' * (b' - b)‖ := norm_add_le _ _
      _ = ‖a' - a‖ + ‖b' - b‖ := by rw [norm_mul, norm_mul, ha, hb, mul_one, one_mul]
      _ ≤ _ := add_le_add (opticalUnitEdgePhase_perturbation (hA u v huv) (hA' u v huv)) ih

/-- The phase, modulo a full turn, is defined only for a nonzero closure. -/
def opticalClosurePhase (A : V → V → ℂ) {u : V} (p : G.Walk u u) : Option Real.Angle := by
  classical
  let B := treeEdgeProduct A p
  exact if B = 0 then none else some (Complex.arg B : Real.Angle)

private theorem opticalWalkProduct_zero_iff (A : V → V → ℂ) {u v : V} (p : G.Walk u v) :
    treeEdgeProduct A p = 0 ↔ ∃ e ∈ p.darts, A e.fst e.snd = 0 := by
  induction p with
  | nil => simp [treeEdgeProduct]
  | @cons u v w huv p ih => simp [treeEdgeProduct, Walk.darts_cons, mul_eq_zero, ih]

/-- Math Workspace anchor: h-e02f1c6f4afbcb78.
A zero baseline on a closed walk makes the closure product zero and leaves
no closure phase to report. -/
theorem opticalClosurePhase_none_iff (A : V → V → ℂ) {u : V} (p : G.Walk u u) :
    opticalClosurePhase A p = none ↔ ∃ e ∈ p.darts, A e.fst e.snd = 0 := by
  classical
  rw [← opticalWalkProduct_zero_iff]
  by_cases h : treeEdgeProduct A p = 0 <;> simp [opticalClosurePhase, h]

end MathLibrary.OpticalCoherence

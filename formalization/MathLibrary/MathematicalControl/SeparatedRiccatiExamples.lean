import MathLibrary.MathematicalControl.DiscreteSchurStability
import MathLibrary.MathematicalControl.ScalarRiccatiFibonacci
import MathLibrary.MathematicalControl.StationaryRiccatiMonotonicity
import MathLibrary.MathematicalControl.StationaryRiccatiOptimality
import Mathlib.Tactic.FinCases

/-!
# Examples with an unactuated second mode

The first state has the scalar unit Riccati recurrence. The input cannot change the
second coordinate, whose finite cost is the geometric partial sum of its powers.
-/

namespace MathLibrary.MathematicalControl

open Filter Matrix
open scoped BigOperators ENNReal Matrix goldenRatio Topology

noncomputable section

private def separatedA (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, r]
private def separatedB : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private def separatedP (p c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![p, c]

private theorem separated_feedback (r p c : ℝ) (hp : 0 ≤ p) :
    riccatiFeedback (separatedA r) separatedB 1 (separatedP p c) = !![p / (1 + p), 0] := by
  let S := riccatiInputWeight separatedB 1 (separatedP p c)
  have hS : S = !![1 + p] := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [S, riccatiInputWeight, separatedB, separatedP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hdet : IsUnit S.det := by
    rw [hS, Matrix.det_fin_one, isUnit_iff_ne_zero]
    norm_num
    linarith
  have hk : S * !![p / (1 + p), 0] = separatedBᵀ * separatedP p c * separatedA r := by
    rw [hS]
    ext i j
    fin_cases i
    fin_cases j
    · norm_num [separatedA, separatedB, separatedP, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [show 1 + p ≠ 0 by linarith]
    · norm_num [separatedA, separatedB, separatedP, Matrix.mul_apply, Fin.sum_univ_two]
  change S⁻¹ * (separatedBᵀ * separatedP p c * separatedA r) = !![p / (1 + p), 0]
  rw [← hk, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private theorem separated_step (r p c : ℝ) (hp : 0 ≤ p) :
    riccatiStep (separatedA r) separatedB 1 1 (separatedP p c) =
      separatedP (unitScalarRiccati p) (1 + r ^ 2 * c) := by
  unfold riccatiStep
  rw [separated_feedback r p c hp]
  have hs : riccatiInputWeight separatedB 1 (separatedP p c) = !![1 + p] := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [riccatiInputWeight, separatedB, separatedP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [separatedA, separatedP, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, unitScalarRiccati]
  · field_simp [show 1 + p ≠ 0 by linarith]
    ring
  · ring

/-- The second coordinate is independent of every finite control sequence.
Math Workspace anchor: h-0ad2a974cd8d4944. -/
theorem separated_second_stateAt (r : ℝ) (x : Fin 2 → ℝ) (N : ℕ) (u : Fin N → Fin 1 → ℝ) :
    stateAt (separatedA r) separatedB x N u 1 = r ^ N * x 1 := by
  induction N with
  | zero => simp [stateAt]
  | succ N ih =>
    have hstep (y : Fin 2 → ℝ) (v : Fin 1 → ℝ) : discreteStep (separatedA r) separatedB y v 1 = r * y 1 := by
      norm_num [discreteStep, separatedA, separatedB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [stateAt, hstep, ih, pow_succ', mul_assoc]

/-- The second coordinate prevents full reachability for every finite horizon.
Math Workspace anchor: h-0ad2a974cd8d4944. -/
theorem separated_not_reachable (r : ℝ) (N : ℕ) :
    ¬ Function.Surjective (stateAt (separatedA r) separatedB (0 : Fin 2 → ℝ) N) := by
  intro h
  obtain ⟨u, hu⟩ := h ![0, 1]
  have hc := congrFun hu 1
  rw [separated_second_stateAt, Pi.zero_apply, mul_zero] at hc
  norm_num at hc

/-- The zero-terminal finite value splits into the scalar optimum and the geometric second weight.
Math Workspace anchor: h-d6536ff7708c7cda. -/
theorem separated_finite_value (r : ℝ) (N : ℕ) :
    stationaryRiccatiIterate (separatedA r) separatedB 1 1 N =
      separatedP (zeroTerminalScalarRiccati N) (∑ k ∈ Finset.range N, (r ^ 2) ^ k) := by
  induction N with
  | zero =>
    have hz : (![0, 0] : Fin 2 → ℝ) = 0 := by
      funext i
      fin_cases i <;> rfl
    simp [stationaryRiccatiIterate, separatedP, zeroTerminalScalarRiccati, hz]
  | succ N ih =>
    have hp := stationaryRiccatiIterate_posSemidef (separatedA r) separatedB 1 1 N
      Matrix.PosSemidef.one Matrix.PosDef.one
    rw [ih] at hp
    have h₀ := Matrix.posSemidef_diagonal_iff.mp hp (0 : Fin 2)
    change 0 ≤ zeroTerminalScalarRiccati N at h₀
    rw [stationaryRiccatiIterate, ih, separated_step _ _ _ h₀, zeroTerminalScalarRiccati]
    congr 1
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, pow_succ']
    rw [add_comm]

/-- With second multiplier one half, the simple row (1,0) stabilizes the system.
Math Workspace anchor: h-0ad2a974cd8d4944. -/
theorem separated_half_stabilizable : IsDiscreteStabilizable (separatedA (1 / 2)) separatedB := by
  let L : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  have hc : complexLift (separatedA (1 / 2) - separatedB * L) = Matrix.diagonal ![0, (1 / 2 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [complexLift, separatedA, separatedB, L, Matrix.mul_apply]
  refine ⟨L, fun eig he => ?_⟩
  rw [hc, spectrum_diagonal] at he
  obtain ⟨i, rfl⟩ := he
  fin_cases i
  · norm_num
  · have heq : (![0, (1 / 2 : ℂ)] : Fin 2 → ℂ) 1 = ((1 / 2 : ℝ) : ℂ) := by norm_num
    change ‖(![0, (1 / 2 : ℂ)] : Fin 2 → ℂ) 1‖ < 1
    rw [heq, Complex.norm_real]
    norm_num

private theorem separated_golden_step : unitScalarRiccati φ = φ := by
  let p : ℝ := φ
  have hs : p ^ 2 = p + 1 := Real.goldenRatio_sq
  have hpos : 0 < p := Real.goldenRatio_pos
  change 1 + p / (1 + p) = p
  field_simp [show 1 + p ≠ 0 by linarith]
  nlinarith

/-- The stable unactuated mode gives the exact algebraic solution and feedback in the answer.
Math Workspace anchor: h-0ad2a974cd8d4944. -/
theorem separated_half_riccati :
    IsStationaryRiccati (separatedA (1 / 2)) separatedB 1 (separatedP φ (4 / 3)) 1 ∧
      riccatiFeedback (separatedA (1 / 2)) separatedB 1 (separatedP φ (4 / 3)) = !![φ / (1 + φ), 0] := by
  refine ⟨?_, separated_feedback _ _ _ Real.goldenRatio_pos.le⟩
  change separatedP φ (4 / 3) = riccatiStep (separatedA (1 / 2)) separatedB 1 1 (separatedP φ (4 / 3))
  rw [separated_step _ _ _ Real.goldenRatio_pos.le, separated_golden_step]
  norm_num

/-- The stated diagonal matrix gives the attained optimum for every initial state.
Math Workspace anchor: h-0ad2a974cd8d4944. -/
theorem separated_half_optimal (x : Fin 2 → ℝ) :
    IsLeast (Set.range (infiniteQuadraticCost (separatedA (1 / 2)) separatedB 1 1 x))
      (ENNReal.ofReal (controlQuadratic (separatedP φ (4 / 3)) x)) ∧
      (∀ u, infiniteQuadraticCost (separatedA (1 / 2)) separatedB 1 1 x u =
        ENNReal.ofReal (controlQuadratic (separatedP φ (4 / 3)) x) ↔
          u = infiniteFeedbackInputs (separatedA (1 / 2)) separatedB !![φ / (1 + φ), 0] x) := by
  have hp : (separatedP φ (4 / 3)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact Real.goldenRatio_pos.le
    · norm_num
  refine ⟨stationaryRiccati_value_isLeast (separatedA (1 / 2)) separatedB 1 (separatedP φ (4 / 3)) 1
    Matrix.PosDef.one hp Matrix.PosDef.one separated_half_riccati.1 (by decide) x, ?_⟩
  intro u
  have h := stationaryRiccati_value_eq_iff_feedback (separatedA (1 / 2)) separatedB 1 (separatedP φ (4 / 3)) 1
    Matrix.PosDef.one hp Matrix.PosDef.one separated_half_riccati.1 (by decide) x u
  rwa [separated_half_riccati.2] at h

/-- Direct geometric summation of the unactuated stable coordinate gives its coefficient 4/3.
Math Workspace anchor: h-0ad2a974cd8d4944. -/
theorem separated_half_second_cost (x : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    (∑' k, (infiniteStateAt (separatedA (1 / 2)) separatedB x u k 1) ^ 2) = (4 / 3) * (x 1) ^ 2 := by
  have hf (k : ℕ) : (infiniteStateAt (separatedA (1 / 2)) separatedB x u k 1) ^ 2 =
      (1 / 4 : ℝ) ^ k * (x 1) ^ 2 := by
    rw [infiniteStateAt, separated_second_stateAt, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  simp only [hf]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
  ring

/-- The unstable second coordinate has precisely the finite cost coefficient in the answer.
Math Workspace anchor: h-d6536ff7708c7cda. -/
theorem separated_two_finite_coefficient (N : ℕ) :
    stationaryRiccatiIterate (separatedA 2) separatedB 1 1 N 1 1 = ((4 : ℝ) ^ N - 1) / 3 := by
  rw [separated_finite_value]
  change (∑ k ∈ Finset.range N, ((2 : ℝ) ^ 2) ^ k) = _
  norm_num
  induction N with
  | zero => norm_num
  | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The finite-horizon coefficient grows without a uniform upper bound.
Math Workspace anchor: h-d6536ff7708c7cda. -/
theorem separated_two_finite_unbounded :
    Tendsto (fun N => stationaryRiccatiIterate (separatedA 2) separatedB 1 1 N 1 1) atTop atTop := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 ht (3 * b + 1)] with N hN
  rw [separated_two_finite_coefficient]
  linarith

/-- A nonzero unactuated unstable coordinate forces infinite cost for every input sequence.
Math Workspace anchor: h-d6536ff7708c7cda. -/
theorem separated_two_infinite_cost (x : Fin 2 → ℝ) (hx : x 1 ≠ 0) (u : ℕ → Fin 1 → ℝ) :
    infiniteQuadraticCost (separatedA 2) separatedB 1 1 x u = ∞ := by
  by_contra hf
  let c := infiniteQuadraticCost (separatedA 2) separatedB 1 1 x u
  let g (k : ℕ) := (infiniteStateAt (separatedA 2) separatedB x u k 1) ^ 2
  have hco (k : ℕ) : g k ≤ c.toReal := by
    let y := infiniteStateAt (separatedA 2) separatedB x u k
    let f (j : ℕ) := controlQuadratic 1 (infiniteStateAt (separatedA 2) separatedB x u j) + controlQuadratic 1 (u j)
    have hstate : (y 1) ^ 2 ≤ controlQuadratic 1 y := by
      simp only [controlQuadratic, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, pow_two]
      nlinarith [sq_nonneg (y 0)]
    have hinput : 0 ≤ controlQuadratic 1 (u k) := by
      simp [controlQuadratic, dotProduct]
      exact mul_self_nonneg _
    have hterm : ENNReal.ofReal (f k) ≤ c := ENNReal.le_tsum k
    have hb : ENNReal.ofReal (g k) ≤ c :=
      (ENNReal.ofReal_le_ofReal (hstate.trans (le_add_of_nonneg_right hinput))).trans hterm
    have hgn : 0 ≤ g k := sq_nonneg _
    simpa only [ENNReal.toReal_ofReal hgn] using
      (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hf).2 hb
  have hg (k : ℕ) : g k = (4 : ℝ) ^ k * (x 1) ^ 2 := by
    unfold g infiniteStateAt
    rw [separated_second_stateAt, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have ht : Tendsto g atTop atTop := by
    rw [show g = fun k => (4 : ℝ) ^ k * (x 1) ^ 2 from funext hg]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).atTop_mul_const (sq_pos_of_ne_zero hx)
  obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop c.toReal).exists
  exact hk.not_ge (hco k)

/-- No feedback can remove the complex eigenvalue two of the unstable second mode.
Math Workspace anchor: h-d6536ff7708c7cda. -/
theorem separated_two_not_stabilizable : ¬ IsDiscreteStabilizable (separatedA 2) separatedB := by
  rintro ⟨L, hL⟩
  let F := separatedA 2 - separatedB * L
  have hrow (j : Fin 2) : (separatedB * L) 1 j = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    norm_num [separatedB]
  have h10 : F 1 0 = 0 := by
    change separatedA 2 1 0 - (separatedB * L) 1 0 = 0
    norm_num [separatedA, hrow]
  have h11 : F 1 1 = 2 := by
    change separatedA 2 1 1 - (separatedB * L) 1 1 = 2
    norm_num [separatedA, hrow]
  have he : (2 : ℂ) ∈ spectrum ℂ (complexLift F) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [Algebra.algebraMap_eq_smul_one, complexLift, h10, h11]
  have hn := hL 2 he
  norm_num at hn

end

end MathLibrary.MathematicalControl

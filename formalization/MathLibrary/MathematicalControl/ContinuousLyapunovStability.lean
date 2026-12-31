import MathLibrary.MathematicalControl.RobustLyapunov
import MathLibrary.MathematicalControl.SampledSpectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.ENNReal.Real


namespace MathLibrary.MathematicalControl

open Filter Matrix NormedSpace Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator Topology

noncomputable section

variable {n : ℕ}

private abbrev ComplexGenerator (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def complexificationCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ComplexGenerator n :=
  Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap

private def realPartCLM : ComplexGenerator n →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap

private theorem real_norm_le_complexification (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ≤ ‖(realPartCLM (n := n))‖ * ‖complexLift A‖ := by
  have he : realPartCLM (complexLift A) = A := by
    ext i j
    exact Complex.ofReal_re _
  simpa only [he] using (realPartCLM (n := n)).le_opNorm (complexLift A)

private theorem powers_geometric_bound (B : ComplexGenerator n) (hρ : spectralRadius ℂ B < 1) :
    ∃ (r K : ℝ), 0 < r ∧ r < 1 ∧ 1 ≤ K ∧ ∀ k : ℕ, ‖B ^ k‖ ≤ K * r ^ k := by
  have hρfinite : spectralRadius ℂ B ≠ ∞ := (hρ.trans (by simp)).ne
  have hρreal : (spectralRadius ℂ B).toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hρfinite ENNReal.one_ne_top).2 hρ
  obtain ⟨r, hrρ, hr1⟩ := exists_between hρreal
  have hr : 0 < r := ENNReal.toReal_nonneg.trans_lt hrρ
  have hR : spectralRadius ℂ B < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hρfinite, ENNReal.ofReal_lt_ofReal_iff hr]
    exact hrρ
  have hroot := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B).eventually (gt_mem_nhds hR)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hroot
  let K := 1 + ∑ j ∈ Finset.range (N + 1), ‖B ^ j‖ / r ^ j
  have hK : 1 ≤ K := by
    unfold K
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨r, K, hr, hr1, hK, fun k => ?_⟩
  by_cases hk : N + 1 ≤ k
  · have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hr).mp (hN k (by omega))
    have hp : (r ^ k) ^ (1 / (k : ℝ)) = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_one_div_cancel hkpos.ne', Real.rpow_one]
    have hrootlt : ‖B ^ k‖ ^ (1 / (k : ℝ)) < (r ^ k) ^ (1 / (k : ℝ)) := by
      rwa [hp]
    have hn : ‖B ^ k‖ < r ^ k :=
      (Real.rpow_lt_rpow_iff (norm_nonneg _) (by positivity) (one_div_pos.mpr hkpos)).1 hrootlt
    exact hn.le.trans (le_mul_of_one_le_left (by positivity) hK)
  · have hm : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (lt_of_not_ge hk)
    have hsum : ‖B ^ k‖ / r ^ k ≤ ∑ j ∈ Finset.range (N + 1), ‖B ^ j‖ / r ^ j :=
      Finset.single_le_sum (f := fun j : ℕ => ‖B ^ j‖ / r ^ j) (fun _ _ => by positivity) hm
    refine (div_le_iff₀ (pow_pos hr _)).mp (hsum.trans ?_)
    exact le_add_of_nonneg_left zero_le_one

private theorem complex_generator_decay (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 0 < n) (hA : IsHurwitz A) :
    ∃ α > 0, ∃ M ≥ 1, ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • complexLift A)‖ ≤ M * Real.exp (-α * t) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : NormedAlgebra ℚ (ComplexGenerator n) := .restrictScalars ℚ ℂ _
  let C := complexLift A
  let B := exp C
  have hρ : spectralRadius ℂ B < 1 := by
    apply spectrum.spectralRadius_lt_of_forall_lt
    intro z hz
    rw [show B = exp C from rfl, matrix_exp_spectrum] at hz
    obtain ⟨eig, heig, rfl⟩ := hz
    have he : ‖exp eig‖ < 1 := by
      rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
      exact Real.exp_lt_one_iff.mpr (hA eig heig)
    exact_mod_cast he
  obtain ⟨r, K, hr, hr1, hK, hk⟩ := powers_geometric_bound B hρ
  let α := -Real.log r
  have hα : 0 < α := neg_pos.mpr (Real.log_neg hr hr1)
  have he (k : ℕ) : r ^ k = Real.exp (-α * k) := by
    calc
      _ = (Real.exp (Real.log r)) ^ k := by rw [Real.exp_log hr]
      _ = Real.exp ((k : ℝ) * Real.log r) := (Real.exp_nat_mul _ _).symm
      _ = _ := by rw [show -α = Real.log r from neg_neg _]; congr 1; ring
  have hcont : Continuous (fun u : ℝ => exp ((u : ℂ) • C)) :=
    NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Icc 0 1))
  let L₁ := max L 1
  have hL₁ : 1 ≤ L₁ := le_max_right _ _
  let M := max 1 (K * L₁ * Real.exp α)
  refine ⟨α, hα, M, le_max_left _ _, fun t ht => ?_⟩
  let k := ⌊t⌋₊
  let u := t - (k : ℝ)
  have hfloor : (k : ℝ) ≤ t := Nat.floor_le ht
  have hnext : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hfloor, by linarith [show u = t - (k : ℝ) from rfl]⟩
  have hstep : Real.exp (-α * (k : ℝ)) ≤ Real.exp α * Real.exp (-α * t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left hnext hα])
  have hsmul : (t : ℂ) • C = (k : ℕ) • C + (u : ℂ) • C := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
    congr 1
    simp [u]
  have hcomm : Commute (k • C) ((u : ℂ) • C) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    exact ((Commute.refl C).smul_left (k : ℂ)).smul_right (u : ℂ)
  change ‖exp ((t : ℂ) • C)‖ ≤ M * Real.exp (-α * t)
  rw [hsmul, NormedSpace.exp_add_of_commute hcomm, Matrix.exp_nsmul]
  calc
    _ ≤ ‖B ^ k‖ * ‖exp ((u : ℂ) • C)‖ := norm_mul_le _ _
    _ ≤ (K * r ^ k) * L₁ := mul_le_mul (hk k) ((hL u hu).trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)
    _ = K * L₁ * Real.exp (-α * (k : ℝ)) := by rw [he]; ring
    _ ≤ K * L₁ * (Real.exp α * Real.exp (-α * t)) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (K * L₁ * Real.exp α) * Real.exp (-α * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- A real matrix is Hurwitz exactly when its homogeneous flow has a uniform exponential bound
in the Euclidean operator norm.
Math Workspace anchor: h-3dbf652154feab3e -/
theorem isHurwitz_iff_uniform_exponential_decay (A : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    IsHurwitz A ↔ ∃ M ≥ 1, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖exp (t • A)‖ ≤ M * Real.exp (-α * t) := by
  constructor
  · intro hA
    obtain ⟨α, hα, K, hK, h⟩ := complex_generator_decay A hn hA
    let C := ‖(realPartCLM (n := n))‖
    let M := max 1 (C * K)
    refine ⟨M, le_max_left _ _, α, hα, fun t ht => ?_⟩
    calc
      _ ≤ C * ‖exp ((t : ℂ) • complexLift A)‖ := by
        simpa only [complexLift_exp, complexLift_smul] using real_norm_le_complexification (exp (t • A))
      _ ≤ C * (K * Real.exp (-α * t)) :=
        mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg (realPartCLM (n := n)))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · rintro ⟨M, hM, α, hα, h⟩ z hz
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let K := ‖(complexificationCLM (n := n))‖ * M
    have hK : 0 ≤ K := mul_nonneg (norm_nonneg (complexificationCLM (n := n))) (zero_le_one.trans hM)
    by_contra! hznonneg
    let q := z.re + α
    have hq : 0 < q := add_pos_of_nonneg_of_pos hznonneg hα
    let t := (K + 1) / q
    have ht : 0 < t := div_pos (by linarith) hq
    have hs : Complex.exp ((t : ℂ) * z) ∈ spectrum ℂ (complexLift (exp (t • A))) := by
      rw [sampledSpectrum_image A t ht]
      exact ⟨z, hz, rfl⟩
    have he : Real.exp (t * z.re) ≤ K * Real.exp (-α * t) := by
      calc
        _ = ‖Complex.exp ((t : ℂ) * z)‖ := by
          rw [Complex.norm_exp, Complex.mul_re]
          simp
        _ ≤ ‖complexLift (exp (t • A))‖ := spectrum.norm_le_norm_of_mem hs
        _ ≤ ‖(complexificationCLM (n := n))‖ * ‖exp (t • A)‖ :=
          complexificationCLM.le_opNorm (exp (t • A))
        _ ≤ K * Real.exp (-α * t) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (h t ht.le) (norm_nonneg (complexificationCLM (n := n)))
    have hlim : Real.exp (t * q) ≤ K := by
      calc
        _ = Real.exp (t * z.re) * Real.exp (α * t) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [q]
          ring
        _ ≤ (K * Real.exp (-α * t)) * Real.exp (α * t) :=
          mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    rw [show t * q = K + 1 from div_mul_cancel₀ _ hq.ne'] at hlim
    linarith [Real.add_one_le_exp (K + 1)]

end

end MathLibrary.MathematicalControl


namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set WithLp
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

private abbrev LyapunovMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def infiniteLyapunovTransport (P : LyapunovMatrix n) (t : ℝ) : LyapunovMatrix n :=
  exp (t • Aᵀ) * P * exp (t • A)

private theorem infiniteLyapunovTransport_conjugation (P : LyapunovMatrix n) (t : ℝ) :
    infiniteLyapunovTransport A P t = (exp (t • A))ᴴ * P * exp (t • A) := by
  rw [infiniteLyapunovTransport, ← Matrix.transpose_smul, Matrix.exp_transpose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem infiniteLyapunovTransport_continuous (P : LyapunovMatrix n) :
    Continuous (infiniteLyapunovTransport A P) := by
  letI : NormedAlgebra ℚ (LyapunovMatrix n) := .restrictScalars ℚ ℝ _
  have hExp (M : LyapunovMatrix n) : Continuous (fun t : ℝ => exp (t • M)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact ((hExp Aᵀ).mul continuous_const).mul (hExp A)

private theorem infiniteLyapunovTransport_zero (P : LyapunovMatrix n) :
    infiniteLyapunovTransport A P 0 = P := by
  simp [infiniteLyapunovTransport]

private def lyapunovEquationMap : LyapunovMatrix n →L[ℝ] LyapunovMatrix n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => Aᵀ * P + P * A
      map_add' := fun P Q => by simp [Matrix.mul_add, Matrix.add_mul, add_assoc, add_left_comm, add_comm]
      map_smul' := fun c P => by simp [smul_add] }

private theorem infiniteLyapunovTransport_derivative_outer (P : LyapunovMatrix n) (t : ℝ) :
    HasDerivAt (infiniteLyapunovTransport A P) (lyapunovEquationMap A (infiniteLyapunovTransport A P t)) t := by
  have hd := ((hasDerivAt_exp_smul_const' Aᵀ t).mul_const P).mul (hasDerivAt_exp_smul_const A t)
  change HasDerivAt (infiniteLyapunovTransport A P)
    (Aᵀ * infiniteLyapunovTransport A P t + infiniteLyapunovTransport A P t * A) t
  simpa only [infiniteLyapunovTransport, mul_assoc] using hd

private theorem infiniteLyapunovTransport_derivative_inner (P : LyapunovMatrix n) (t : ℝ) :
    HasDerivAt (infiniteLyapunovTransport A P) (infiniteLyapunovTransport A (lyapunovEquationMap A P) t) t := by
  have hd := ((hasDerivAt_exp_smul_const Aᵀ t).mul_const P).mul (hasDerivAt_exp_smul_const' A t)
  change HasDerivAt (infiniteLyapunovTransport A P) (infiniteLyapunovTransport A (Aᵀ * P + P * A) t) t
  simpa only [infiniteLyapunovTransport, mul_add, add_mul, mul_assoc] using hd

private theorem infiniteLyapunovTransport_bound (P : LyapunovMatrix n) (M α : ℝ)
    (hM : 1 ≤ M) (hA : ∀ t : ℝ, 0 ≤ t → ‖exp (t • A)‖ ≤ M * Real.exp (-α * t))
    (t : ℝ) (ht : 0 ≤ t) :
    ‖infiniteLyapunovTransport A P t‖ ≤ M ^ 2 * ‖P‖ * Real.exp (-(2 * α) * t) := by
  rw [infiniteLyapunovTransport_conjugation]
  calc
    _ ≤ (‖(exp (t • A))ᴴ‖ * ‖P‖) * ‖exp (t • A)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (M * Real.exp (-α * t) * ‖P‖) * (M * Real.exp (-α * t)) := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _)) (hA t ht)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show -(2 * α) * t = (-α * t) + (-α * t) by ring, Real.exp_add]
      ring

private theorem infiniteLyapunovTransport_integrable (P : LyapunovMatrix n) (M α : ℝ)
    (hM : 1 ≤ M) (hα : 0 < α) (hA : ∀ t : ℝ, 0 ≤ t → ‖exp (t • A)‖ ≤ M * Real.exp (-α * t)) :
    IntegrableOn (infiniteLyapunovTransport A P) (Ioi 0) := by
  have hf := (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul (M ^ 2 * ‖P‖)
  refine hf.mono' (infiniteLyapunovTransport_continuous A P).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi 0) measurableSet_Ioi] with t ht
  exact infiniteLyapunovTransport_bound A P M α hM hA t ht.le

private theorem infiniteLyapunovTransport_tends_zero (P : LyapunovMatrix n) (M α : ℝ)
    (hM : 1 ≤ M) (hα : 0 < α) (hA : ∀ t : ℝ, 0 ≤ t → ‖exp (t • A)‖ ≤ M * Real.exp (-α * t)) :
    Tendsto (infiniteLyapunovTransport A P) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlin : Tendsto (fun t : ℝ => -(2 * α) * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (show -(2 * α) < 0 by linarith)).2 tendsto_id
  have hlim : Tendsto (fun t : ℝ => M ^ 2 * ‖P‖ * Real.exp (-(2 * α) * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul (M ^ 2 * ‖P‖)
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨0, fun t ht => infiniteLyapunovTransport_bound A P M α hM hA t ht⟩) hlim

/-- The infinite-horizon integral defining the solution of the continuous Lyapunov equation.
Math Workspace anchor: h-ecd2165de0bc1e76 -/
def continuousLyapunovSolution (Q : LyapunovMatrix n) : LyapunovMatrix n :=
  ∫ t in Ioi 0, infiniteLyapunovTransport A Q t

/-- Under the Hurwitz condition, the integral solves the continuous Lyapunov equation.
Math Workspace anchor: h-ecd2165de0bc1e76 -/
theorem continuousLyapunovSolution_solves (hn : 0 < n) (hA : IsHurwitz A) (Q : LyapunovMatrix n) :
    Aᵀ * continuousLyapunovSolution A Q + continuousLyapunovSolution A Q * A = -Q := by
  obtain ⟨M, hM, α, hα, hDecay⟩ := (isHurwitz_iff_uniform_exponential_decay A hn).1 hA
  have hi := infiniteLyapunovTransport_integrable A Q M α hM hα hDecay
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => infiniteLyapunovTransport_derivative_outer A Q t)
    ((lyapunovEquationMap A).integrable_comp hi)
    (infiniteLyapunovTransport_tends_zero A Q M α hM hα hDecay)
  rw [(lyapunovEquationMap A).integral_comp_comm hi, infiniteLyapunovTransport_zero, zero_sub] at hI
  exact hI

private def infiniteQuadraticEvaluation (z : Fin n → ℝ) : LyapunovMatrix n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun P := z ⬝ᵥ (P *ᵥ z)
      map_add' := fun M N => by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M => by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }

/-- A positive definite right-hand dissipation produces a positive definite integral solution.
Math Workspace anchor: h-ecd2165de0bc1e76 -/
theorem continuousLyapunovSolution_posDef (hn : 0 < n) (hA : IsHurwitz A) (Q : LyapunovMatrix n)
    (hQ : Q.PosDef) : (continuousLyapunovSolution A Q).PosDef := by
  obtain ⟨M, hM, α, hα, hDecay⟩ := (isHurwitz_iff_uniform_exponential_decay A hn).1 hA
  have hi := infiniteLyapunovTransport_integrable A Q M α hM hα hDecay
  have hpos (t : ℝ) : (infiniteLyapunovTransport A Q t).PosDef := by
    rw [infiniteLyapunovTransport_conjugation]
    exact hQ.conjTranspose_mul_mul_same (B := exp (t • A))
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp (t • A)))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · let T := (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
    have he := T.integral_comp_comm hi
    change (∫ t in Ioi 0, (infiniteLyapunovTransport A Q t)ᵀ) = (continuousLyapunovSolution A Q)ᵀ at he
    have hsym (t : ℝ) : (infiniteLyapunovTransport A Q t)ᵀ = infiniteLyapunovTransport A Q t := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hpos t).1
    simp_rw [hsym] at he
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact he.symm
  · intro z hz
    let f t := infiniteQuadraticEvaluation z (infiniteLyapunovTransport A Q t)
    have hfi : IntegrableOn f (Ioi 0) := (infiniteQuadraticEvaluation z).integrable_comp hi
    have hpositive (t : ℝ) : 0 < f t := by
      simpa only [f, infiniteQuadraticEvaluation, star_trivial] using (hpos t).dotProduct_mulVec_pos hz
    have hsup : Function.support f = univ := Set.eq_univ_of_forall (fun t => (hpositive t).ne')
    have he : (∫ t in Ioi 0, f t) = z ⬝ᵥ (continuousLyapunovSolution A Q *ᵥ z) :=
      (infiniteQuadraticEvaluation z).integral_comp_comm hi
    rw [star_trivial, ← he, integral_pos_iff_support_of_nonneg (fun t => (hpositive t).le) hfi,
      hsup, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact Measure.measure_Ioi_pos volume _

/-- The Lyapunov equation has just one solution among all real matrices when A is Hurwitz.
Math Workspace anchor: h-ecd2165de0bc1e76 -/
theorem continuousLyapunovSolution_unique (hn : 0 < n) (hA : IsHurwitz A) (P Q : LyapunovMatrix n)
    (hP : Aᵀ * P + P * A = -Q) : P = continuousLyapunovSolution A Q := by
  obtain ⟨M, hM, α, hα, hDecay⟩ := (isHurwitz_iff_uniform_exponential_decay A hn).1 hA
  let Z := P - continuousLyapunovSolution A Q
  have hZ : lyapunovEquationMap A Z = 0 := by
    rw [show lyapunovEquationMap A Z = lyapunovEquationMap A P -
      lyapunovEquationMap A (continuousLyapunovSolution A Q) from map_sub _ _ _]
    change (Aᵀ * P + P * A) - (Aᵀ * continuousLyapunovSolution A Q + continuousLyapunovSolution A Q * A) = 0
    rw [hP, continuousLyapunovSolution_solves A hn hA Q, sub_self]
  have hz (t : ℝ) : HasDerivAt (infiniteLyapunovTransport A Z) 0 t := by
    have hd := infiniteLyapunovTransport_derivative_inner A Z t
    rw [hZ, infiniteLyapunovTransport, Matrix.mul_zero, Matrix.zero_mul] at hd
    exact hd
  have hconst (t : ℝ) : infiniteLyapunovTransport A Z t = Z := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hz u)
      (continuous_const.intervalIntegrable (μ := volume) 0 t :
        IntervalIntegrable (fun _ : ℝ => (0 : LyapunovMatrix n)) volume 0 t)
    simpa [infiniteLyapunovTransport_zero] using (sub_eq_zero.mp (by simpa using he.symm) :
      infiniteLyapunovTransport A Z t = infiniteLyapunovTransport A Z 0)
  have hlim := infiniteLyapunovTransport_tends_zero A Z M α hM hα hDecay
  have hc : Tendsto (infiniteLyapunovTransport A Z) atTop (𝓝 Z) := by
    rw [funext hconst]
    exact tendsto_const_nhds
  exact sub_eq_zero.mp (tendsto_nhds_unique hc hlim)

/-- A real matrix is Hurwitz exactly when it has a positive definite Lyapunov certificate.
Math Workspace anchor: h-ecd2165de0bc1e76 -/
theorem isHurwitz_iff_positiveLyapunov_solution (hn : 0 < n) :
    IsHurwitz A ↔ ∃ P Q : LyapunovMatrix n, P.PosDef ∧ Q.PosDef ∧ Aᵀ * P + P * A = -Q := by
  constructor
  · intro hA
    have hQ : (1 : LyapunovMatrix n).PosDef := Matrix.PosDef.one
    exact ⟨continuousLyapunovSolution A 1, 1, continuousLyapunovSolution_posDef A hn hA _ hQ, hQ,
      continuousLyapunovSolution_solves A hn hA 1⟩
  · rintro ⟨P, Q, hP, hQ, hPQ⟩
    let a := leastLyapunovEigenvalue P hP hn
    let b := greatestLyapunovEigenvalue P hP hn
    let c := leastLyapunovEigenvalue Q hQ hn
    let α := c / (2 * b)
    let K := Real.sqrt (b / a)
    let M := max 1 K
    have hb : 0 < b := (hP.eigenvalues_pos ⟨0, hn⟩).trans_le (lyapunovEigenvalue_bounds P hP hn ⟨0, hn⟩).2
    have hα : 0 < α := div_pos (leastLyapunovEigenvalue_pos Q hQ hn) (by positivity)
    refine (isHurwitz_iff_uniform_exponential_decay A hn).2 ⟨M, le_max_left _ _, α, hα, fun t ht => ?_⟩
    have hK (x : EuclideanSpace ℝ (Fin n)) :
        ‖(exp (t • A)).toEuclideanLin x‖ ≤ K * Real.exp (-α * t) * ‖x‖ := by
      simpa only [K, a, b, α, c, div_mul_eq_mul_div, neg_mul, neg_div] using
        lyapunov_exponential_bound A P Q hPQ hP hQ hn t ht x
    rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)]
    refine (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) _).opNorm_le_bound (by positivity) fun x => ?_
    exact (hK x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _))

end

end MathLibrary.MathematicalControl

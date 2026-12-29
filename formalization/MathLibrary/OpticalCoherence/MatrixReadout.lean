import MathLibrary.OpticalCoherence.FiniteModes

open MeasureTheory Filter
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def pairReadout (μ : Measure Ω) {m : Type*} (A : m → Ω → ℂ) (i j : m) (φ : ℝ) : ℝ :=
  intensity μ (combined (A i) (A j) (phase φ))

theorem pair_readout_formula {m : Type*} {A : m → Ω → ℂ} (hA : ∀ i, MemLp (A i) 2 μ)
    (i j : m) (φ : ℝ) :
    pairReadout μ A i j φ = intensity μ (A i) + intensity μ (A j) +
      2 * (coherence μ A i j).re * Real.cos φ - 2 * (coherence μ A i j).im * Real.sin φ := by
  exact ((mean_fringe (hA i) (hA j) φ).2).trans
    (fringe_re_im (intensity μ (A i) + intensity μ (A j)) (coherence μ A i j) φ)

/-- Math Workspace anchor: h-39d91f7df9edae4e。实际相位读数反演真实复矩阵元。 -/
theorem complex_matrix_readout {m : Type*} {A : m → Ω → ℂ} (hA : ∀ i, MemLp (A i) 2 μ)
    (i j : m) :
    coherence μ A i j =
      ((pairReadout μ A i j 0 - intensity μ (A i) - intensity μ (A j)) / 2 : ℝ) +
      Complex.I * ((intensity μ (A i) + intensity μ (A j) -
        pairReadout μ A i j (Real.pi / 2)) / 2 : ℝ) := by
  have h0 := pair_readout_formula hA i j 0
  have h90 := pair_readout_formula hA i j (Real.pi / 2)
  rw [Real.cos_zero, Real.sin_zero] at h0
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h90
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, mul_zero, sub_self, add_zero, zero_add] <;> linarith

theorem readout_extrema_phase_ambiguity (S : ℝ) (g : ℂ) (hg : g ≠ 0) :
    g ≠ -g ∧
    IsGreatest (Set.range (fringe S g)) (S + 2 * ‖g‖) ∧
    IsLeast (Set.range (fringe S g)) (S - 2 * ‖g‖) ∧
    IsGreatest (Set.range (fringe S (-g))) (S + 2 * ‖g‖) ∧
    IsLeast (Set.range (fringe S (-g))) (S - 2 * ‖g‖) := by
  refine ⟨?_, (fringe_extrema S g).1, (fringe_extrema S g).2, ?_, ?_⟩
  · intro h
    apply hg
    linear_combination (1 / 2 : ℂ) * h
  · simpa only [norm_neg] using (fringe_extrema S (-g)).1
  · simpa only [norm_neg] using (fringe_extrema S (-g)).2

/-- Math Workspace anchor: h-39d91f7df9edae4e。相同真实曲线极值但不同非零交叉项。 -/
theorem actual_fringe_extrema_only_magnitude {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hne : cross μ f g ≠ 0) :
    let S := intensity μ f + intensity μ g
    let γ := cross μ f g
    let J (φ : ℝ) := intensity μ (combined f g (phase φ))
    let J' (φ : ℝ) := intensity μ (combined f (-g) (phase φ))
    cross μ f (-g) ≠ γ ∧
    IsGreatest (Set.range J) (S + 2 * ‖γ‖) ∧ IsLeast (Set.range J) (S - 2 * ‖γ‖) ∧
    IsGreatest (Set.range J') (S + 2 * ‖γ‖) ∧ IsLeast (Set.range J') (S - 2 * ‖γ‖) ∧
    ((S + 2 * ‖γ‖) - (S - 2 * ‖γ‖)) / 4 = ‖γ‖ := by
  have hc : cross μ f (-g) = -cross μ f g := by
    simp [cross, integral_neg]
  have hi : intensity μ (-g) = intensity μ g := by simp [intensity]
  have hb := mean_fringe_extrema hf hg
  have hb' := mean_fringe_extrema hf hg.neg
  dsimp only at hb hb' ⊢
  rw [hc, hi, norm_neg] at hb'
  refine ⟨?_, hb.1, hb.2.1, hb'.1, hb'.2.1, by ring⟩
  rw [hc]
  exact Ne.symm (readout_extrema_phase_ambiguity 0 _ hne).1

def readoutMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1 + 2 * Complex.I; 1 - 2 * Complex.I, 5]

/-- Math Workspace anchor: h-0271d614a0511cf7。具体正定矩阵、行列式与秩。 -/
theorem readoutMatrix_posDef_rank :
    readoutMatrix.PosDef ∧ readoutMatrix.det = 5 ∧ readoutMatrix.rank = 2 := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; (1 - 2 * Complex.I)/2, 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), 5 / 2]
  have he : readoutMatrix = L * D * Lᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [D]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [readoutMatrix, L, D, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply, Complex.star_def]
  have hd : D.PosDef := by
    apply Matrix.posDef_diagonal_iff.2
    intro i
    fin_cases i <;> norm_num [D, Complex.lt_def, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hdetL : L.det = 1 := by norm_num [L, Matrix.det_fin_two]
  have hu : IsUnit L := (Matrix.isUnit_iff_isUnit_det (A := L)).mpr (by rw [hdetL]; exact isUnit_one)
  have hp : readoutMatrix.PosDef := by
    rw [he]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).2 hd
  have hdet : readoutMatrix.det = 5 := by
    rw [Matrix.det_fin_two]
    apply Complex.ext <;>
      norm_num [readoutMatrix, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im]
  refine ⟨hp, hdet, ?_⟩
  have hunit : IsUnit readoutMatrix.det := by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hh := Matrix.rank_mul_eq_left_of_isUnit_det readoutMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) hunit
  simpa using hh

/-- Math Workspace anchor: h-0271d614a0511cf7。具体读数、复相干矩阵和可见度。 -/
theorem readout_exercise_answers {A : Fin 2 → Ω → ℂ} (hA : ∀ i, MemLp (A i) 2 μ)
    (ha : intensity μ (A 0) = 2) (hb : intensity μ (A 1) = 5)
    (h0 : pairReadout μ A 0 1 0 = 9)
    (h90 : pairReadout μ A 0 1 (Real.pi / 2) = 3) :
    coherence μ A = readoutMatrix ∧
    (∀ φ, pairReadout μ A 0 1 φ = 7 + 2 * Real.cos φ - 4 * Real.sin φ) ∧
    pairReadout μ A 0 1 Real.pi = 5 ∧
    pairReadout μ A 0 1 (3 * Real.pi / 2) = 11 ∧
    visibility (intensity μ (A 0)) (intensity μ (A 1)) (coherence μ A 0 1) =
      2 * Real.sqrt 5 / 7 ∧ (coherence μ A).rank = 2 := by
  have hc := complex_matrix_readout hA 0 1
  rw [ha, hb, h0, h90] at hc
  have hc' : coherence μ A 0 1 = 1 + 2 * Complex.I := by
    rw [hc]
    norm_num
    ring
  have hsym := (gram_hermitian (fun i => (hA i).toLp (A i)))
  rw [← coherence_eq_gram hA] at hsym
  have hrev : coherence μ A 1 0 = 1 - 2 * Complex.I := by
    have H := congrFun (congrFun hsym.eq 1) 0
    change conj (coherence μ A 0 1) = coherence μ A 1 0 at H
    rw [← H, hc']
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  have hK : coherence μ A = readoutMatrix := by
    ext i j
    fin_cases i <;> fin_cases j
    · change cross μ (A 0) (A 0) = 2
      rw [cross_self, ha]; norm_num
    · exact hc'
    · exact hrev
    · change cross μ (A 1) (A 1) = 5
      rw [cross_self, hb]; norm_num
  have hJ (φ : ℝ) : pairReadout μ A 0 1 φ = 7 + 2 * Real.cos φ - 4 * Real.sin φ := by
    rw [pair_readout_formula hA, ha, hb, hc']
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hn : ‖coherence μ A 0 1‖ = Real.sqrt 5 := by
    rw [hc', Complex.norm_def, Complex.normSq_apply]
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hV := visibility_bounds_and_equality (intensity_nonneg (A 0)) (intensity_nonneg (A 1))
    (by rw [ha, hb]; norm_num) (coherence_bound (hA 0) (hA 1))
  refine ⟨hK, hJ, ?_, ?_, ?_, by rw [hK]; exact readoutMatrix_posDef_rank.2.2⟩
  · rw [hJ, Real.cos_pi, Real.sin_pi]; norm_num
  · rw [hJ, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · rw [show coherence μ A 0 1 = cross μ (A 0) (A 1) from rfl, hV.1, ha, hb]
    change 2 * ‖coherence μ A 0 1‖ / (2 + 5) = _
    rw [hn]; norm_num

/-- Math Workspace anchor: h-0271d614a0511cf7。实际概率实现全部输入读数。 -/
theorem readout_exercise_realizable [MeasurableSpace (Option (Fin 2))]
    [DiscreteMeasurableSpace (Option (Fin 2))] :
    let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Option (Fin 2)))
    IsProbabilityMeasure ν ∧ ∃ A : Fin 2 → Option (Fin 2) → ℂ,
      (∀ i, MemLp (A i) 2 ν) ∧ coherence ν A = readoutMatrix ∧
      intensity ν (A 0) = 2 ∧ intensity ν (A 1) = 5 ∧
      pairReadout ν A 0 1 0 = 9 ∧ pairReadout ν A 0 1 (Real.pi / 2) = 3 := by
  let ν := ProbabilityTheory.uniformOn (Set.univ : Set (Option (Fin 2)))
  obtain ⟨hp, A, hA, hK⟩ := finite_probability_realization readoutMatrix readoutMatrix_posDef_rank.1.posSemidef
  have ha : intensity ν (A 0) = 2 := by
    have H := congrArg Complex.re (congrFun (congrFun hK 0) 0)
    change (cross ν (A 0) (A 0)).re = (2 : ℂ).re at H
    rw [cross_self, Complex.ofReal_re] at H
    simpa using H
  have hb : intensity ν (A 1) = 5 := by
    have H := congrArg Complex.re (congrFun (congrFun hK 1) 1)
    change (cross ν (A 1) (A 1)).re = (5 : ℂ).re at H
    rw [cross_self, Complex.ofReal_re] at H
    simpa using H
  refine ⟨hp, A, hA, hK, ha, hb, ?_, ?_⟩
  · rw [pair_readout_formula hA, ha, hb, hK, Real.cos_zero, Real.sin_zero]
    norm_num [readoutMatrix, Complex.add_re, Complex.mul_re]
  · rw [pair_readout_formula hA, ha, hb, hK, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num [readoutMatrix, Complex.add_im, Complex.mul_im]


/-- Math Workspace anchor: h-0271d614a0511cf7。恰两个形状的实际表示。 -/
theorem readout_shape_attainment {A : Fin 2 → Ω → ℂ} (hA : ∀ i, MemLp (A i) 2 μ)
    (hK : coherence μ A = readoutMatrix) :
    ∃ (d : Type) (_ : Fintype d) (Z : d → Lp ℂ 2 μ) (B : Matrix d (Fin 2) ℂ),
      Fintype.card d = 2 ∧ ∀ j, A j =ᵐ[μ] fun x => ∑ i, B i j * Z i x := by
  let F (i : Fin 2) := (hA i).toLp (A i)
  let h := (gram_posSemidef F).isHermitian
  let U := h.eigenvectorUnitary
  let Z := mix F (U : Matrix (Fin 2) (Fin 2) ℂ)
  have hf := field_modes A hA
  dsimp only at hf
  have hcard : Fintype.card (ModeIndex h) = 2 := by
    have H : Fintype.card (ModeIndex h) = (coherence μ A).rank := hf.1
    rw [hK, readoutMatrix_posDef_rank.2.2] at H
    exact H
  let B : Matrix (ModeIndex h) (Fin 2) ℂ :=
    Matrix.of fun i j => conj ((U : Matrix (Fin 2) (Fin 2) ℂ) j i.1)
  refine ⟨ModeIndex h, inferInstance, (fun i => Z i), B, hcard, fun j => ?_⟩
  exact hf.2.2.2.mono (fun x hx => hx j)

/-- Math Workspace anchor: h-0271d614a0511cf7。任意候选形状数下界。 -/
theorem readout_shape_lower {A : Fin 2 → Ω → ℂ} (hK : coherence μ A = readoutMatrix)
    {d : Type*} [Fintype d] (Z : d → Lp ℂ 2 μ) (B : Matrix d (Fin 2) ℂ)
    (h : ∀ j, A j =ᵐ[μ] fun x => ∑ i, B i j * Z i x) : 2 ≤ Fintype.card d := by
  have H := rank_le_shape_count_ae Z B A h
  rw [hK, readoutMatrix_posDef_rank.2.2] at H
  exact H

end MathLibrary.OpticalCoherence

import MathLibrary.OpticalCoherence.NormalizedTriangleClosure
import MathLibrary.OpticalCoherence.FiniteGaussianLaplaceDeterminant
import Mathlib.Analysis.Analytic.IsolatedZeros

open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix ProbabilityTheory Topology

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem cubic_mgf_moments [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (a b c : ℝ)
    (hL : ∀ s > 0, mgf X μ s * (1 + a * s + b * s ^ 2 + c * s ^ 3) = 1) :
    (∫ p, X p ∂μ) = -a ∧
      (∫ p, X p ^ 2 ∂μ) = 2 * (a ^ 2 - b) ∧
      (∫ p, X p ^ 3 ∂μ) = -6 * (a ^ 3 - 2 * a * b + c) := by
  let D (s : ℝ) := 1 + a * s ^ 1 + b * s ^ 2 + c * s ^ 3
  have hD : AnalyticAt ℝ D 0 := by unfold D; fun_prop
  have hMGF : AnalyticAt ℝ (mgf X μ) 0 := analyticAt_mgf hX
  have hPos : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), mgf X μ s * D s = 1 :=
    eventually_mem_nhdsWithin.mono (fun s hs => by simpa only [D, pow_one] using hL s hs)
  have hFreq : ∃ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), mgf X μ s * D s = 1 :=
    hPos.frequently.filter_mono (nhdsWithin_mono _ (fun _ hs => ne_of_gt hs))
  have heq : (fun s : ℝ => mgf X μ s * D s) =ᶠ[𝓝 0] fun _ => (1 : ℝ) :=
    ((hMGF.mul hD).frequently_eq_iff_eventually_eq analyticAt_const).mp hFreq
  have hD0 : iteratedDeriv 0 D 0 = 1 := by norm_num [D]
  have hD1 : iteratedDeriv 1 D 0 = a := by
    simp (disch := fun_prop) only [D, iteratedDeriv_fun_add, iteratedDeriv_const_mul_field,
      iteratedDeriv_const, iteratedDeriv_fun_pow_zero]
    norm_num
  have hD2 : iteratedDeriv 2 D 0 = 2 * b := by
    simp (disch := fun_prop) only [D, iteratedDeriv_fun_add, iteratedDeriv_const_mul_field,
      iteratedDeriv_const, iteratedDeriv_fun_pow_zero]
    norm_num
    ring
  have hD3 : iteratedDeriv 3 D 0 = 6 * c := by
    simp (disch := fun_prop) only [D, iteratedDeriv_fun_add, iteratedDeriv_const_mul_field,
      iteratedDeriv_const, iteratedDeriv_fun_pow_zero]
    norm_num
    ring
  have h₀ : iteratedDeriv 0 (mgf X μ) 0 = 1 := by simp
  have h₁ := heq.iteratedDeriv_eq 1
  have h₂ := heq.iteratedDeriv_eq 2
  have h₃ := heq.iteratedDeriv_eq 3
  rw [iteratedDeriv_fun_mul hMGF.contDiffAt hD.contDiffAt] at h₁ h₂ h₃
  norm_num [Finset.sum_range_succ, hD0, hD1, hD2, hD3, h₀, iteratedDeriv_mgf_zero hX,
    iteratedDeriv_const, Pi.pow_apply] at h₁ h₂ h₃
  have hM₁ : (∫ p, X p ∂μ) = -a := by linarith only [h₁]
  have hM₂ : (∫ p, X p ^ 2 ∂μ) = 2 * (a ^ 2 - b) := by
    rw [hM₁] at h₂
    nlinarith only [h₂]
  refine ⟨hM₁, hM₂, ?_⟩
  rw [hM₁, hM₂] at h₃
  nlinarith only [h₃]

private def tripleEnergy (A : Ω → EuclideanSpace ℂ (Fin 3)) (w : Fin 3 → ℝ) (p : Ω) : ℝ :=
  ∑ i, w i * ‖(A p).ofLp i‖ ^ 2

private theorem tripleEnergy_exp_interior (A : Ω → EuclideanSpace ℂ (Fin 3))
    (hA : HasGaussianLaw A μ) (w : Fin 3 → ℝ) (hw : ∀ i, w i ∈ Icc 0 1) :
    0 ∈ interior (integrableExpSet (fun p => -tripleEnergy A w p) μ) := by
  letI := hA.isGaussian_map
  obtain ⟨C, hC, hInt⟩ := IsGaussian.exists_integrable_exp_sq (μ.map A)
  have hIntA : Integrable (fun p => Real.exp (C * ‖A p‖ ^ 2)) μ :=
    (integrable_map_measure (by fun_prop) hA.aemeasurable).mp hInt
  have hQmeas : AEStronglyMeasurable (tripleEnergy A w) μ := by
    unfold tripleEnergy
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hi : AEStronglyMeasurable (fun p => (A p).ofLp i) μ :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i).comp_aestronglyMeasurable (hA.memLp_two.1)
    exact (hi.norm.pow 2).const_mul (w i)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hC) hC] with s hs
  change Integrable (fun p => Real.exp (s * -tripleEnergy A w p)) μ
  refine hIntA.mono' (Real.continuous_exp.comp_aestronglyMeasurable ((hQmeas.neg).const_mul s))
    (Eventually.of_forall ?_)
  intro p
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  have hQ : 0 ≤ tripleEnergy A w p := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).1 (sq_nonneg _)
  have hUp : tripleEnergy A w p ≤ ‖A p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hw i).2
  calc
    s * -tripleEnergy A w p = -s * tripleEnergy A w p := by ring
    _ ≤ C * tripleEnergy A w p := mul_le_mul_of_nonneg_right (by linarith [hs.1]) hQ
    _ ≤ C * ‖A p‖ ^ 2 := mul_le_mul_of_nonneg_left hUp hC.le

private def tripleDiagonal (K : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : ℝ :=
  (K i i).re

private def tripleFirstCoefficient (K : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℝ) : ℝ :=
  w 0 * tripleDiagonal K 0 + w 1 * tripleDiagonal K 1 + w 2 * tripleDiagonal K 2

private def tripleSecondCoefficient (K : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℝ) : ℝ :=
  w 0 * w 1 * (tripleDiagonal K 0 * tripleDiagonal K 1 - Complex.normSq (K 0 1)) +
  w 1 * w 2 * (tripleDiagonal K 1 * tripleDiagonal K 2 - Complex.normSq (K 1 2)) +
  w 2 * w 0 * (tripleDiagonal K 2 * tripleDiagonal K 0 - Complex.normSq (K 2 0))

private def tripleThirdCoefficient (K : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℝ) : ℝ :=
  (w 0 * w 1 * w 2) *
    (tripleDiagonal K 0 * tripleDiagonal K 1 * tripleDiagonal K 2 -
      tripleDiagonal K 2 * Complex.normSq (K 0 1) -
      tripleDiagonal K 0 * Complex.normSq (K 1 2) -
      tripleDiagonal K 1 * Complex.normSq (K 2 0) +
      2 * (K 0 1 * K 1 2 * K 2 0).re)

private theorem tripleWeightedDeterminant (K : Matrix (Fin 3) (Fin 3) ℂ) (hK : K.IsHermitian)
    (w : Fin 3 → ℝ) (s : ℝ) :
    (1 + K * Matrix.diagonal (fun i => ((s * w i : ℝ) : ℂ))).det =
      ((1 + tripleFirstCoefficient K w * s + tripleSecondCoefficient K w * s ^ 2 +
        tripleThirdCoefficient K w * s ^ 3 : ℝ) : ℂ) := by
  have hDiagIm (i : Fin 3) : (K i i).im = 0 := by
    have hi := congrArg Complex.im (hK.apply i i)
    change (conj (K i i)).im = (K i i).im at hi
    rw [Complex.conj_im] at hi
    linarith
  have h10 : K 1 0 = conj (K 0 1) := (hK.apply 1 0).symm
  have h21 : K 2 1 = conj (K 1 2) := (hK.apply 2 1).symm
  have h02 : K 0 2 = conj (K 2 0) := (hK.apply 0 2).symm
  let t (i : Fin 3) : ℂ := ↑(s * w i)
  have hMat : 1 + K * Matrix.diagonal t =
      !![1 + K 0 0 * t 0, K 0 1 * t 1, K 0 2 * t 2;
        K 1 0 * t 0, 1 + K 1 1 * t 1, K 1 2 * t 2;
        K 2 0 * t 0, K 2 1 * t 1, 1 + K 2 2 * t 2] := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  change (1 + K * Matrix.diagonal t).det = _
  rw [hMat, Matrix.det_fin_three]
  apply Complex.ext <;>
    simp [tripleFirstCoefficient, tripleSecondCoefficient, tripleThirdCoefficient, tripleDiagonal,
      t, h10, h21, h02, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.normSq_apply, hDiagIm] <;>
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero] <;>
    ring

private theorem tripleWeightedIntensity_rawMoments [IsProbabilityMeasure μ]
    (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : HasGaussianLaw A μ)
    (hm : ∀ i, (∫ p, (A p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A p).ofLp i * (A p).ofLp j ∂μ) = 0)
    (w : Fin 3 → ℝ) (hw : ∀ i, w i ∈ Icc 0 1) :
    let K := finiteRowCovariance μ A
    let a := tripleFirstCoefficient K w
    let b := tripleSecondCoefficient K w
    let c := tripleThirdCoefficient K w
    (∫ p, tripleEnergy A w p ∂μ) = a ∧
      (∫ p, tripleEnergy A w p ^ 2 ∂μ) = 2 * (a ^ 2 - b) ∧
      (∫ p, tripleEnergy A w p ^ 3 ∂μ) = 6 * (a ^ 3 - 2 * a * b + c) := by
  let Q := tripleEnergy A w
  let K := finiteRowCovariance μ A
  let a := tripleFirstCoefficient K w
  let b := tripleSecondCoefficient K w
  let c := tripleThirdCoefficient K w
  have hK : K.IsHermitian := (finite_row_cov_psd A hA.memLp_two).isHermitian
  have hLap (s : ℝ) (hs : 0 < s) : mgf (fun p => -Q p) μ s * (1 + a * s + b * s ^ 2 + c * s ^ 3) = 1 := by
    have hW (i : Fin 3) : 0 ≤ s * w i := mul_nonneg hs.le (hw i).1
    have hDet := tripleWeightedDeterminant K hK w s
    have h := finite_joint_gaussian_laplace_of_source A hA hm hp (fun i => s * w i) hW
    rw [hDet] at h
    have hPos := (finite_weighted_det_positive A hA.memLp_two (fun i => s * w i) hW).1
    rw [hDet, Complex.ofReal_re] at hPos
    have hMGF : mgf (fun p => -Q p) μ s = finiteJointLaplace μ A (fun i => s * w i) := by
      unfold mgf finiteJointLaplace
      apply integral_congr_ae (Eventually.of_forall ?_)
      intro p
      congr 1
      simp only [Q, tripleEnergy, mul_neg, Finset.mul_sum, mul_assoc]
    have hReal := congrArg Complex.re h
    simp only [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re] at hReal
    rw [hMGF, hReal, one_div, inv_mul_cancel₀ hPos.ne']
  obtain ⟨h₁, h₂, h₃⟩ := cubic_mgf_moments (tripleEnergy_exp_interior A hA w hw) a b c hLap
  have h₁' : (∫ p, Q p ∂μ) = a := by
    rw [integral_neg] at h₁
    linarith only [h₁]
  have h₃' : (∫ p, Q p ^ 3 ∂μ) = 6 * (a ^ 3 - 2 * a * b + c) := by
    have hNeg (p : Ω) : (-Q p) ^ 3 = -(Q p ^ 3) := by ring
    change (∫ p, (-Q p) ^ 3 ∂μ) = _ at h₃
    simp_rw [hNeg] at h₃
    rw [integral_neg] at h₃
    linarith only [h₃]
  exact ⟨h₁', by simpa only [neg_sq] using h₂, h₃'⟩

private def tripleSelection (a b c : Bool) (i : Fin 3) : ℝ :=
  if (if i = 0 then a else if i = 1 then b else c) then 1 else 0

private theorem tripleSelection_zero (a b c : Bool) :
    tripleSelection a b c 0 = (if a then 1 else 0) := by simp [tripleSelection]

private theorem tripleSelection_one (a b c : Bool) :
    tripleSelection a b c 1 = (if b then 1 else 0) := by simp [tripleSelection]

private theorem tripleSelection_two (a b c : Bool) :
    tripleSelection a b c 2 = (if c then 1 else 0) := by
  simp [tripleSelection, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem tripleSelection_bounds (a b c : Bool) (i : Fin 3) :
    tripleSelection a b c i ∈ Icc 0 1 := by
  unfold tripleSelection
  split_ifs <;> norm_num

omit [MeasurableSpace Ω] in
private theorem tripleSelection_energy (A : Ω → EuclideanSpace ℂ (Fin 3))
    (a b c : Bool) (p : Ω) :
    tripleEnergy A (tripleSelection a b c) p =
      (if a then ‖(A p).ofLp 0‖ ^ 2 else 0) +
      (if b then ‖(A p).ofLp 1‖ ^ 2 else 0) +
      (if c then ‖(A p).ofLp 2‖ ^ 2 else 0) := by
  simp [tripleEnergy, Fin.sum_univ_three, tripleSelection_zero, tripleSelection_one, tripleSelection_two]

private theorem tripleSelection_integrableCube (A : Ω → EuclideanSpace ℂ (Fin 3))
    (hA : HasGaussianLaw A μ) (a b c : Bool) :
    Integrable (fun p => tripleEnergy A (tripleSelection a b c) p ^ 3) μ := by
  have hm := integrable_pow_of_mem_interior_integrableExpSet
    (tripleEnergy_exp_interior A hA _ (tripleSelection_bounds a b c)) 3
  have hNeg (p : Ω) : (-tripleEnergy A (tripleSelection a b c) p) ^ 3 =
      -(tripleEnergy A (tripleSelection a b c) p ^ 3) := by ring
  simp_rw [hNeg] at hm
  refine hm.neg.congr (Eventually.of_forall ?_)
  intro p
  change -(-(tripleEnergy A (tripleSelection a b c) p ^ 3)) = _
  exact neg_neg _

/-- Math Workspace anchor: h-c91e8ddff0014254.
The actual sixth Gaussian amplitude moment, expressed as the unnormalized
third intensity moment. -/
theorem gaussianTripleIntensity_raw [IsProbabilityMeasure μ]
    (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : HasGaussianLaw A μ)
    (hm : ∀ i, (∫ p, (A p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A p).ofLp i * (A p).ofLp j ∂μ) = 0) :
    let I (i : Fin 3) (p : Ω) := ‖(A p).ofLp i‖ ^ 2
    let K := finiteRowCovariance μ A
    let d (i : Fin 3) := intensity μ (fun p => (A p).ofLp i)
    (∫ p, I 0 p * I 1 p * I 2 p ∂μ) =
      d 0 * d 1 * d 2 + d 2 * ‖K 0 1‖ ^ 2 + d 0 * ‖K 1 2‖ ^ 2 +
      d 1 * ‖K 2 0‖ ^ 2 + 2 * (K 0 1 * K 1 2 * K 2 0).re := by
  let I (i : Fin 3) (p : Ω) := ‖(A p).ofLp i‖ ^ 2
  let K := finiteRowCovariance μ A
  let d (i : Fin 3) := intensity μ (fun p => (A p).ofLp i)
  let E (a b c : Bool) (p : Ω) := tripleEnergy A (tripleSelection a b c) p
  let M (a b c : Bool) := ∫ p, E a b c p ^ 3 ∂μ
  have hM (x y z : Bool) :
      M x y z = 6 * ((tripleFirstCoefficient K (tripleSelection x y z)) ^ 3 -
        2 * tripleFirstCoefficient K (tripleSelection x y z) * tripleSecondCoefficient K (tripleSelection x y z) +
        tripleThirdCoefficient K (tripleSelection x y z)) :=
    (tripleWeightedIntensity_rawMoments A hA hm hp _ (tripleSelection_bounds x y z)).2.2
  let V (a b c : Bool) (p : Ω) := E a b c p ^ 3
  have hInt (a b c : Bool) : Integrable (V a b c) μ :=
    tripleSelection_integrableCube A hA a b c
  have hd (i : Fin 3) : tripleDiagonal K i = d i := by
    change (cross μ (fun p => (A p).ofLp i) (fun p => (A p).ofLp i)).re = _
    rw [cross_self, Complex.ofReal_re]
  have hPoint (p : Ω) :
      6 * (I 0 p * I 1 p * I 2 p) =
        E true true true p ^ 3 - E true true false p ^ 3 - E false true true p ^ 3 -
          E true false true p ^ 3 + E true false false p ^ 3 + E false true false p ^ 3 +
          E false false true p ^ 3 := by
    simp only [I, E, tripleSelection_energy, Bool.false_eq_true, if_false, if_true, add_zero, zero_add]
    ring
  have hPolar :
      6 * (∫ p, I 0 p * I 1 p * I 2 p ∂μ) =
        M true true true - M true true false - M false true true - M true false true +
          M true false false + M false true false + M false false true := by
    let h₁ := (hInt true true true).sub (hInt true true false)
    let h₂ := h₁.sub (hInt false true true)
    let h₃ := h₂.sub (hInt true false true)
    let h₄ := h₃.add (hInt true false false)
    let h₅ := h₄.add (hInt false true false)
    calc
      _ = ∫ p, 6 * (I 0 p * I 1 p * I 2 p) ∂μ := (integral_const_mul 6 _).symm
      _ = ∫ p, E true true true p ^ 3 - E true true false p ^ 3 - E false true true p ^ 3 -
          E true false true p ^ 3 + E true false false p ^ 3 + E false true false p ^ 3 +
          E false false true p ^ 3 ∂μ := integral_congr_ae (Eventually.of_forall hPoint)
      _ = _ := by
        change (∫ p, (V true true true - V true true false - V false true true -
          V true false true + V true false false + V false true false + V false false true) p ∂μ) = _
        rw [integral_add' h₅ (hInt false false true), integral_add' h₄ (hInt false true false),
          integral_add' h₃ (hInt true false false), integral_sub' h₂ (hInt true false true),
          integral_sub' h₁ (hInt false true true), integral_sub' (hInt true true true) (hInt true true false)]
  change (∫ p, I 0 p * I 1 p * I 2 p ∂μ) =
    d 0 * d 1 * d 2 + d 2 * ‖K 0 1‖ ^ 2 + d 0 * ‖K 1 2‖ ^ 2 +
      d 1 * ‖K 2 0‖ ^ 2 + 2 * (K 0 1 * K 1 2 * K 2 0).re
  simp only [hM, tripleFirstCoefficient, tripleSecondCoefficient, tripleThirdCoefficient,
    hd, Complex.normSq_eq_norm_sq] at hPolar
  norm_num [tripleSelection_zero, tripleSelection_one, tripleSelection_two] at hPolar
  simp only [Complex.mul_re, Complex.mul_im] at hPolar ⊢
  linear_combination hPolar / 6

private theorem gaussianTripleIntensity_pair [IsProbabilityMeasure μ]
    (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : HasGaussianLaw A μ)
    (hm : ∀ i, (∫ p, (A p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A p).ofLp i * (A p).ofLp j ∂μ) = 0) (i j : Fin 3) :
    let I (k : Fin 3) (p : Ω) := ‖(A p).ofLp k‖ ^ 2
    let d (k : Fin 3) := intensity μ (fun p => (A p).ofLp k)
    Integrable (fun p => I i p * I j p) μ ∧
      (∫ p, I i p * I j p ∂μ) = d i * d j + ‖finiteRowCovariance μ A i j‖ ^ 2 := by
  let L (k : Fin 3) : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ :=
    PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℂ) k
  have hI (k : Fin 3) : MemLp (fun p => ‖(A p).ofLp k‖ ^ 2) 2 μ :=
    gaussianInstantaneousIntensity_memLp (hA.map (L k))
  refine ⟨(hI i).integrable_mul (hI j), ?_⟩
  have h := finiteComplexGaussian_intensity_covariance hA hm i j
  rw [covariance_eq_sub (hI i) (hI j)] at h
  simp only [opticalPseudoCorrelation, hp, norm_zero, zero_pow two_ne_zero, add_zero] at h
  change (∫ p, ‖(A p).ofLp i‖ ^ 2 * ‖(A p).ofLp j‖ ^ 2 ∂μ) -
    intensity μ (fun p => (A p).ofLp i) * intensity μ (fun p => (A p).ofLp j) =
    ‖finiteRowCovariance μ A i j‖ ^ 2 at h
  linarith only [h]

/-- Math Workspace anchor: h-c91e8ddff0014254.
The third centered intensity moment is twice the real unnormalized closure product. -/
theorem gaussianTripleIntensity_centered [IsProbabilityMeasure μ]
    (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : HasGaussianLaw A μ)
    (hm : ∀ i, (∫ p, (A p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A p).ofLp i * (A p).ofLp j ∂μ) = 0) :
    let I (i : Fin 3) (p : Ω) := ‖(A p).ofLp i‖ ^ 2
    let K := finiteRowCovariance μ A
    let d (i : Fin 3) := intensity μ (fun p => (A p).ofLp i)
    (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) =
      2 * (K 0 1 * K 1 2 * K 2 0).re := by
  let I (i : Fin 3) (p : Ω) := ‖(A p).ofLp i‖ ^ 2
  let K := finiteRowCovariance μ A
  let d (i : Fin 3) := intensity μ (fun p => (A p).ofLp i)
  let L (k : Fin 3) : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ :=
    PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℂ) k
  have hI (k : Fin 3) : MemLp (I k) 2 μ :=
    gaussianInstantaneousIntensity_memLp (hA.map (L k))
  have hInt (i : Fin 3) : Integrable (I i) μ := (hI i).integrable (by norm_num)
  have hNonneg (i : Fin 3) (p : Ω) : 0 ≤ I i p := sq_nonneg _
  have hCub : Integrable (fun p => (I 0 p + I 1 p + I 2 p) ^ 3) μ := by
    simpa only [tripleSelection_energy, if_true, I] using tripleSelection_integrableCube A hA true true true
  have hIprod : Integrable (fun p => I 0 p * I 1 p * I 2 p) μ := by
    refine hCub.mono' (((hI 0).1.mul (hI 1).1).mul (hI 2).1) (Eventually.of_forall ?_)
    intro p
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hNonneg 0 p) (hNonneg 1 p)) (hNonneg 2 p)), pow_succ, pow_two]
    gcongr <;> linarith [hNonneg 0 p, hNonneg 1 p, hNonneg 2 p]
  obtain ⟨hi01, hp01⟩ := gaussianTripleIntensity_pair A hA hm hp 0 1
  obtain ⟨hi12, hp12⟩ := gaussianTripleIntensity_pair A hA hm hp 1 2
  obtain ⟨hi20, hp20⟩ := gaussianTripleIntensity_pair A hA hm hp 2 0
  let P (i j : Fin 3) (p : Ω) := I i p * I j p
  let S₀ (p : Ω) := I 0 p * I 1 p * I 2 p
  let S₁ (p : Ω) := d 0 * P 1 2 p
  let S₂ (p : Ω) := d 1 * P 2 0 p
  let S₃ (p : Ω) := d 2 * P 0 1 p
  let S₄ (p : Ω) := (d 0 * d 1) * I 2 p
  let S₅ (p : Ω) := (d 1 * d 2) * I 0 p
  let S₆ (p : Ω) := (d 2 * d 0) * I 1 p
  let S₇ (_ : Ω) := d 0 * d 1 * d 2
  have hs0 : Integrable S₀ μ := hIprod
  have hs1 : Integrable S₁ μ := hi12.const_mul _
  have hs2 : Integrable S₂ μ := hi20.const_mul _
  have hs3 : Integrable S₃ μ := hi01.const_mul _
  have hs4 : Integrable S₄ μ := (hInt 2).const_mul _
  have hs5 : Integrable S₅ μ := (hInt 0).const_mul _
  have hs6 : Integrable S₆ μ := (hInt 1).const_mul _
  have hs7 : Integrable S₇ μ := integrable_const _
  have hs₁ : Integrable (S₀ - S₁) μ := hs0.sub hs1
  have hs₂ : Integrable (S₀ - S₁ - S₂) μ := hs₁.sub hs2
  have hs₃ : Integrable (S₀ - S₁ - S₂ - S₃) μ := hs₂.sub hs3
  have hs₄ : Integrable (S₀ - S₁ - S₂ - S₃ + S₄) μ := hs₃.add hs4
  have hs₅ : Integrable (S₀ - S₁ - S₂ - S₃ + S₄ + S₅) μ := hs₄.add hs5
  have hs₆ : Integrable (S₀ - S₁ - S₂ - S₃ + S₄ + S₅ + S₆) μ := hs₅.add hs6
  have hRaw := gaussianTripleIntensity_raw A hA hm hp
  change (∫ p, S₀ p ∂μ) = d 0 * d 1 * d 2 + d 2 * ‖K 0 1‖ ^ 2 +
    d 0 * ‖K 1 2‖ ^ 2 + d 1 * ‖K 2 0‖ ^ 2 + 2 * (K 0 1 * K 1 2 * K 2 0).re at hRaw
  change (∫ p, P 0 1 p ∂μ) = d 0 * d 1 + ‖K 0 1‖ ^ 2 at hp01
  change (∫ p, P 1 2 p ∂μ) = d 1 * d 2 + ‖K 1 2‖ ^ 2 at hp12
  change (∫ p, P 2 0 p ∂μ) = d 2 * d 0 + ‖K 2 0‖ ^ 2 at hp20
  have hd (i : Fin 3) : (∫ p, I i p ∂μ) = d i := rfl
  have hS₁ : (∫ p, S₁ p ∂μ) = d 0 * (d 1 * d 2 + ‖K 1 2‖ ^ 2) :=
    (integral_const_mul (d 0) (P 1 2)).trans (congrArg (d 0 * ·) hp12)
  have hS₂ : (∫ p, S₂ p ∂μ) = d 1 * (d 2 * d 0 + ‖K 2 0‖ ^ 2) :=
    (integral_const_mul (d 1) (P 2 0)).trans (congrArg (d 1 * ·) hp20)
  have hS₃ : (∫ p, S₃ p ∂μ) = d 2 * (d 0 * d 1 + ‖K 0 1‖ ^ 2) :=
    (integral_const_mul (d 2) (P 0 1)).trans (congrArg (d 2 * ·) hp01)
  have hS₄ : (∫ p, S₄ p ∂μ) = (d 0 * d 1) * d 2 :=
    (integral_const_mul _ _).trans (congrArg (d 0 * d 1 * ·) (hd 2))
  have hS₅ : (∫ p, S₅ p ∂μ) = (d 1 * d 2) * d 0 :=
    (integral_const_mul _ _).trans (congrArg (d 1 * d 2 * ·) (hd 0))
  have hS₆ : (∫ p, S₆ p ∂μ) = (d 2 * d 0) * d 1 :=
    (integral_const_mul _ _).trans (congrArg (d 2 * d 0 * ·) (hd 1))
  have hS₇ : (∫ p, S₇ p ∂μ) = d 0 * d 1 * d 2 := by simp [S₇]
  calc
    _ = ∫ p, (S₀ - S₁ - S₂ - S₃ + S₄ + S₅ + S₆ - S₇) p ∂μ := by
      apply integral_congr_ae (Eventually.of_forall ?_)
      intro p
      change (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) = _
      simp only [Pi.add_apply, Pi.sub_apply, S₀, S₁, S₂, S₃, S₄, S₅, S₆, S₇, P]
      ring
    _ = _ := by
      rw [integral_sub' hs₆ hs7, integral_add' hs₅ hs6, integral_add' hs₄ hs5, integral_add' hs₃ hs4,
        integral_sub' hs₂ hs3, integral_sub' hs₁ hs2, integral_sub' hs0 hs1,
        hRaw, hS₁, hS₂, hS₃, hS₄, hS₅, hS₆, hS₇]
      ring

/-- Math Workspace anchor: h-c91e8ddff0014254.
The normalized third intensity and its centered form, including degenerate
centered proper Gaussian laws with strictly positive marginal intensities. -/
theorem gaussianTripleIntensity_closure [IsProbabilityMeasure μ]
    (A : Ω → EuclideanSpace ℂ (Fin 3)) (hA : HasGaussianLaw A μ)
    (hm : ∀ i, (∫ p, (A p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A p).ofLp i * (A p).ofLp j ∂μ) = 0)
    (hI : ∀ i, 0 < intensity μ (fun p => (A p).ofLp i)) :
    let I (i : Fin 3) (p : Ω) := ‖(A p).ofLp i‖ ^ 2
    let d (i : Fin 3) := intensity μ (fun p => (A p).ofLp i)
    let Γ := normalizedOpticalTriangle μ A
    let B := triangleLoopProduct Γ
    (∫ p, I 0 p * I 1 p * I 2 p ∂μ) / (d 0 * d 1 * d 2) =
      1 + ‖Γ 0 1‖ ^ 2 + ‖Γ 1 2‖ ^ 2 + ‖Γ 2 0‖ ^ 2 + 2 * B.re ∧
    (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) / (d 0 * d 1 * d 2) =
      2 * B.re := by
  let I (i : Fin 3) (p : Ω) := ‖(A p).ofLp i‖ ^ 2
  let K := finiteRowCovariance μ A
  let d (i : Fin 3) := intensity μ (fun p => (A p).ofLp i)
  let Γ := normalizedOpticalTriangle μ A
  let B := triangleLoopProduct Γ
  let D := d 0 * d 1 * d 2
  have hd (i : Fin 3) : 0 < d i := hI i
  have hΓ (i j : Fin 3) : Γ i j = K i j / (Real.sqrt (d i * d j) : ℂ) := rfl
  have hNorm (i j : Fin 3) : ‖Γ i j‖ ^ 2 = ‖K i j‖ ^ 2 / (d i * d j) := by
    rw [hΓ, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (mul_pos (hd i) (hd j)).le]
  have hRoot :
      Real.sqrt (d 0 * d 1) * Real.sqrt (d 1 * d 2) * Real.sqrt (d 2 * d 0) = D := by
    rw [Real.sqrt_mul (hd 0).le, Real.sqrt_mul (hd 1).le, Real.sqrt_mul (hd 2).le]
    calc
      _ = Real.sqrt (d 0) ^ 2 * Real.sqrt (d 1) ^ 2 * Real.sqrt (d 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hd 0).le, Real.sq_sqrt (hd 1).le, Real.sq_sqrt (hd 2).le]
  have hBE : B = triangleLoopProduct K / (D : ℂ) := by
    unfold B triangleLoopProduct
    rw [hΓ 0 1, hΓ 1 2, hΓ 2 0, div_mul_div_comm, div_mul_div_comm,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hRoot]
  have hB : B.re = (K 0 1 * K 1 2 * K 2 0).re / D := by
    rw [hBE, Complex.div_ofReal_re]
    rfl
  have hRaw := gaussianTripleIntensity_raw A hA hm hp
  have hCenter := gaussianTripleIntensity_centered A hA hm hp
  constructor
  · change (∫ p, I 0 p * I 1 p * I 2 p ∂μ) / D =
      1 + ‖Γ 0 1‖ ^ 2 + ‖Γ 1 2‖ ^ 2 + ‖Γ 2 0‖ ^ 2 + 2 * B.re
    rw [hRaw, hNorm, hNorm, hNorm, hB]
    change (d 0 * d 1 * d 2 + d 2 * ‖K 0 1‖ ^ 2 + d 0 * ‖K 1 2‖ ^ 2 +
      d 1 * ‖K 2 0‖ ^ 2 + 2 * (K 0 1 * K 1 2 * K 2 0).re) / D = _
    unfold D
    field_simp [(hd 0).ne', (hd 1).ne', (hd 2).ne']
  · change (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) / D = 2 * B.re
    rw [hCenter, hB]
    change (2 * (K 0 1 * K 1 2 * K 2 0).re) / D = _
    ring

end MathLibrary.OpticalCoherence

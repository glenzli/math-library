import MathLibrary.OpticalCoherence.CovarianceSpectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Probability.Independence.Integration

open MeasureTheory Filter InnerProductSpace ProbabilityTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem mixed_covariance_integrable {A B : Ω → H} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (u v : H) : Integrable (fun t => inner ℂ v (A t) * inner ℂ (B t) u) μ := by
  have h1 := (innerSL ℂ v).comp_memLp' hA
  have h2' := (innerSL ℂ u).comp_memLp' hB
  have h2 : MemLp (fun t => inner ℂ (B t) u) 2 μ := by
    apply h2'.of_le
    · exact (show Continuous (fun x : H => inner ℂ x u) from continuous_id.inner continuous_const).comp_aestronglyMeasurable hB.1
    · filter_upwards with t
      change ‖inner ℂ (B t) u‖ ≤ ‖inner ℂ u (B t)‖
      rw [norm_inner_symm]
  exact h1.integrable_mul h2

/-- Math Workspace anchor: h-988ed60d39f951e4。真实原始协方差的混合二阶项。 -/
theorem covariance_add_cross {A B : Ω → H} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (u v : H) :
    inner ℂ v (covariance μ (fun t => A t + B t) u) =
      inner ℂ v ((covariance μ A + covariance μ B) u) +
      (∫ t, inner ℂ v (A t) * inner ℂ (B t) u ∂μ) +
      (∫ t, inner ℂ v (B t) * inner ℂ (A t) u ∂μ) := by
  have hAB : MemLp (fun t => A t + B t) 2 μ := hA.add hB
  rw [covariance_weak_form hAB u v]
  simp only [ContinuousLinearMap.add_apply, inner_add_right,
    covariance_weak_form hA, covariance_weak_form hB, inner_add_left]
  have hexp : (fun t => (inner ℂ v (A t) + inner ℂ v (B t)) *
      (inner ℂ (A t) u + inner ℂ (B t) u)) =
      fun t => (inner ℂ v (A t) * inner ℂ (A t) u +
      inner ℂ v (B t) * inner ℂ (B t) u) +
      inner ℂ v (A t) * inner ℂ (B t) u +
      inner ℂ v (B t) * inner ℂ (A t) u := by
    funext t; ring
  rw [hexp]
  let a := fun t => inner ℂ v (A t) * inner ℂ (A t) u
  let b := fun t => inner ℂ v (B t) * inner ℂ (B t) u
  let c := fun t => inner ℂ v (A t) * inner ℂ (B t) u
  let d := fun t => inner ℂ v (B t) * inner ℂ (A t) u
  have ha : Integrable a μ := mixed_covariance_integrable hA hA u v
  have hb : Integrable b μ := mixed_covariance_integrable hB hB u v
  have hc : Integrable c μ := mixed_covariance_integrable hA hB u v
  have hd : Integrable d μ := mixed_covariance_integrable hB hA u v
  calc
    _ = (∫ t, (a+b+c) t ∂μ) + (∫ t, d t ∂μ) := integral_add ((ha.add hb).add hc) hd
    _ = ((∫ t, (a+b) t ∂μ) + (∫ t, c t ∂μ)) + ∫ t, d t ∂μ := by
      exact congrArg (· + ∫ t, d t ∂μ) (integral_add (ha.add hb) hc)
    _ = _ := by
      exact congrArg (fun x => x + (∫ t, c t ∂μ) + (∫ t, d t ∂μ)) (integral_add ha hb)


theorem mixed_covariance_zero [MeasurableSpace H] [BorelSpace H] [IsProbabilityMeasure μ]
    {A B : Ω → H} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hAB : IndepFun A B μ) (hAz : ∫ t, A t ∂μ = 0) (u v : H) :
    ∫ t, inner ℂ v (A t) * inner ℂ (B t) u ∂μ = 0 := by
  let f : H → ℂ := fun x => inner ℂ v x
  let g : H → ℂ := fun x => inner ℂ x u
  have hf : Continuous f := continuous_const.inner continuous_id
  have hg : Continuous g := continuous_id.inner continuous_const
  rw [show (∫ t, inner ℂ v (A t) * inner ℂ (B t) u ∂μ) =
    ∫ t, f (A t) * g (B t) ∂μ from rfl]
  have hi := hAB.integral_fun_comp_mul_comp (f:=f) (g:=g) hA.1.aemeasurable hB.1.aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  calc
    _ = (∫ t, f (A t) ∂μ) * ∫ t, g (B t) ∂μ := hi
    _ = 0 := by
      have hz := (innerSL ℂ v).integral_comp_comm (hA.integrable (by norm_num : (1:ENNReal) ≤ 2))
      change (∫ t, f (A t) ∂μ) = inner ℂ v (∫ t, A t ∂μ) at hz
      rw [hz, hAz, inner_zero_right, zero_mul]

/-- Math Workspace anchor: h-988ed60d39f951e4。实际独立零均值 Hilbert 随机场协方差相加。 -/
theorem independent_zero_mean_covariance_add [MeasurableSpace H] [BorelSpace H] [IsProbabilityMeasure μ]
    {A B : Ω → H} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hAB : IndepFun A B μ)
    (hAz : ∫ t, A t ∂μ = 0) (hBz : ∫ t, B t ∂μ = 0) :
    covariance μ (fun t => A t + B t) = covariance μ A + covariance μ B := by
  ext1 u
  apply ext_inner_left ℂ
  intro v
  rw [covariance_add_cross hA hB u v,
    mixed_covariance_zero hA hB hAB hAz u v,
    mixed_covariance_zero hB hA hAB.symm hBz u v, add_zero, add_zero]

theorem covariance_const [IsProbabilityMeasure μ] (x : H) :
    covariance μ (fun _ => x) = rankOne ℂ x x := by
  simp [covariance]

omit [CompleteSpace H] in
def covarianceCompressed (b : Fin 2 → H) (K : H →L[ℂ] H) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => inner ℂ (b i) (K (b j))

theorem deterministic_covariance_matrix [IsProbabilityMeasure μ] (b : Fin 2 → H)
    (h : Orthonormal ℂ b) :
    covarianceCompressed b (covariance μ (fun _ => b 0 + b 1)) = (fun _ _ => 1) ∧
    covarianceCompressed b (covariance μ (fun _ => b 0) + covariance μ (fun _ => b 1)) = 1 := by
  simp_rw [covariance_const]
  have hI := orthonormal_iff_ite.mp h
  constructor
  · ext i j
    simp only [covarianceCompressed, rankOne_apply, inner_add_left, inner_add_right,
      inner_smul_right, hI]
    fin_cases i <;> fin_cases j <;> norm_num
  · ext i j
    simp only [covarianceCompressed, ContinuousLinearMap.add_apply, rankOne_apply,
      inner_add_right, inner_smul_right, hI, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num

theorem deterministic_covariance_rank_spectrum :
    let M : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1
    M.rank = 1 ∧ M.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) ∧
      M ≠ 1 := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1
  change M.rank = 1 ∧ M.charpoly = _ ∧ M ≠ 1
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · have hm : M = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by ext i j; simp [M, Matrix.vecMulVec]
      rw [hm]
      exact Matrix.rank_vecMulVec_le _ _
    · apply Nat.one_le_iff_ne_zero.mpr
      intro hz
      change Module.finrank ℂ M.mulVecLin.range = 0 at hz
      have hb := (Submodule.finrank_eq_zero.mp hz)
      have hm : M.mulVecLin (fun _ => 1) ∈ M.mulVecLin.range := LinearMap.mem_range_self _ _
      rw [hb, Submodule.mem_bot] at hm
      have h := congrFun hm 0
      norm_num [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  · rw [Matrix.charpoly_fin_two, Matrix.trace, Matrix.det_fin_two]
    simp [M]
    ring
  · intro h
    have hh := congrFun (congrFun h 0) 1
    norm_num [M, Matrix.one_apply] at hh

/-- Math Workspace anchor: h-988ed60d39f951e4。真正确定性两形状的相干矩阵和秩。 -/
theorem deterministic_covariance_sum [IsProbabilityMeasure μ] (b : Fin 2 → H) (h : Orthonormal ℂ b) :
    let C := covarianceCompressed b (covariance μ (fun _ => b 0 + b 1))
    let S := covarianceCompressed b (covariance μ (fun _ => b 0) + covariance μ (fun _ => b 1))
    C = (fun _ _ => 1) ∧ S = 1 ∧ C.rank = 1 ∧
      C.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) ∧
      S.rank = 2 ∧ covariance μ (fun _ => b 0 + b 1) ≠
        covariance μ (fun _ => b 0) + covariance μ (fun _ => b 1) := by
  dsimp only
  obtain ⟨hc, hs⟩ := deterministic_covariance_matrix (μ:=μ) b h
  obtain ⟨hr,hp,hn⟩ := deterministic_covariance_rank_spectrum
  refine ⟨hc,hs,by rw [hc]; exact hr,by rw [hc]; exact hp,by rw [hs,Matrix.rank_one]; simp,?_⟩
  intro he
  have hm := congrArg (covarianceCompressed b) he
  rw [hc,hs] at hm
  exact hn hm

/-- Math Workspace anchor: h-988ed60d39f951e4。实际压缩矩阵特征值零与二。 -/
theorem deterministic_covariance_eigenvalues [IsProbabilityMeasure μ] (b : Fin 2 → H)
    (h : Orthonormal ℂ b) (z : ℂ) :
    z ∈ spectrum ℂ (covarianceCompressed b (covariance μ (fun _ => b 0 + b 1))) ↔
      z = 0 ∨ z = 2 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    (deterministic_covariance_matrix (μ:=μ) b h).1,
    deterministic_covariance_rank_spectrum.2.1]
  simp [Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]


section ContinuousSource
universe w
variable {X : Type w} [MeasurableSpace X] {ν : Measure X} [SFinite ν]

theorem kernel_memLp_rows {W : X × X → ℂ} (hW : MemLp W 2 (ν.prod ν)) :
    ∀ᵐ x ∂ν, MemLp (fun y => W (x,y)) 2 ν := by
  have hWi := (memLp_two_iff_integrable_sq_norm hW.1).1 hW
  filter_upwards [hW.1.prodMk_left,hWi.prod_right_ae] with x hx hy
  exact (memLp_two_iff_integrable_sq_norm hx).2 hy

omit [SFinite ν] in
theorem kernel_row_test {W : X × X → ℂ} {x : X} (hx : MemLp (fun y => W (x,y)) 2 ν)
    (u : Lp ℂ 2 ν) :
    integralKernelApply ν W (fun y => u y) x =
      inner ℂ (hx.star.toLp (star (fun y => W (x,y)))) u := by
  have H := cross_eq_inner hx.star (Lp.memLp u)
  rw [Lp.toLp_coeFn] at H
  calc
    _ = cross ν (star (fun y => W (x,y))) (fun y => u y) := by
      unfold integralKernelApply cross
      apply integral_congr_ae
      filter_upwards with y
      simp only [Pi.star_apply, starRingEnd_apply, star_star]
    _ = _ := H

theorem l2_kernel_eq_of_basis_tests {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    {W V : X × X → ℂ} (hWm : Measurable W) (hVm : Measurable V)
    (hW : MemLp W 2 (ν.prod ν)) (hV : MemLp V 2 (ν.prod ν))
    (he : ∀ i, (integralKernelApply ν W (fun y => b i y)) =ᵐ[ν]
      integralKernelApply ν V (fun y => b i y)) :
    W =ᵐ[ν.prod ν] V := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hWm hVm)).2
  have hb : ∀ᵐ x ∂ν, ∀ i, integralKernelApply ν W (fun y => b i y) x =
      integralKernelApply ν V (fun y => b i y) x := ae_all_iff.mpr he
  filter_upwards [kernel_memLp_rows hW,kernel_memLp_rows hV,hb] with x hw hv hx
  let L := hw.star.toLp (star (fun y => W (x,y)))
  let R := hv.star.toLp (star (fun y => V (x,y)))
  have hcoe (i : ι) : inner ℂ L (b i) = inner ℂ R (b i) :=
    (kernel_row_test hw (b i)).symm.trans ((hx i).trans (kernel_row_test hv (b i)))
  have hzero (i : ι) : inner ℂ (b i) (L - R) = 0 := by
    rw [inner_sub_right, ← inner_conj_symm (b i) L, ← inner_conj_symm (b i) R, hcoe, sub_self]
  have hh := hilbert_parseval_hasSum b (L - R)
  have hz : ‖L - R‖ ^ 2 = 0 := by simpa [hzero] using hh.tsum_eq.symm
  have hLR : L = R := sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz))
  have hstar : (star (fun y => W (x,y))) =ᵐ[ν] star (fun y => V (x,y)) :=
    hw.star.coeFn_toLp.symm.trans (by rw [show hw.star.toLp (star (fun y => W (x,y))) =
      hv.star.toLp (star (fun y => V (x,y))) from hLR]; exact hv.star.coeFn_toLp)
  filter_upwards [hstar] with y hy
  exact star_injective hy

theorem kernel_apply_add_ae {W V : X × X → ℂ} (hW : MemLp W 2 (ν.prod ν))
    (hV : MemLp V 2 (ν.prod ν)) (u : Lp ℂ 2 ν) :
    integralKernelApply ν (fun p => W p + V p) (fun y => u y) =ᵐ[ν]
      fun x => integralKernelApply ν W (fun y => u y) x +
        integralKernelApply ν V (fun y => u y) x := by
  filter_upwards [kernel_memLp_rows hW,kernel_memLp_rows hV] with x hw hv
  let a := fun y => W (x,y) * u y
  let b := fun y => V (x,y) * u y
  have ha : Integrable a ν := hw.integrable_mul (Lp.memLp u)
  have hb : Integrable b ν := hv.integrable_mul (Lp.memLp u)
  unfold integralKernelApply
  calc
    _ = ∫ y, a y + b y ∂ν := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [a,b,add_mul]
    _ = _ := integral_add ha hb

variable [IsProbabilityMeasure μ] [IsSeparable ν]

theorem sectionField_add_ae {F G : Ω × X → ℂ} (hFm : Measurable F) (hGm : Measurable G)
    (hF : MemLp F 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν)) :
    sectionField ν (fun p => F p + G p) =ᵐ[μ]
      fun t => sectionField ν F t + sectionField ν G t := by
  have hf := (sectionField_memLp_rep hFm hF).2
  have hg := (sectionField_memLp_rep hGm hG).2
  have hs := (sectionField_memLp_rep (hFm.add hGm) (hF.add hG)).2
  filter_upwards [hf,hg,hs] with t ht ht' hs
  apply Lp.ext
  exact hs.trans ((Lp.coeFn_add _ _).trans (ht.add ht')).symm

/-- Math Workspace anchor: h-988ed60d39f951e4。真实联合标量场的协方差与连续核相加。 -/
theorem independent_field_covariance_kernel_add [MeasurableSpace (Lp ℂ 2 ν)] [BorelSpace (Lp ℂ 2 ν)]
    {F G : Ω × X → ℂ} (hFm : Measurable F) (hGm : Measurable G)
    (hF : MemLp F 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν))
    (hInd : IndepFun (sectionField ν F) (sectionField ν G) μ)
    (hzF : ∫ t, sectionField ν F t ∂μ = 0) (hzG : ∫ t, sectionField ν G t ∂μ = 0) :
    covariance μ (sectionField ν (fun p => F p + G p)) =
      covariance μ (sectionField ν F) + covariance μ (sectionField ν G) ∧
    continuousKernel μ (fun p => F p + G p) =ᵐ[ν.prod ν]
      fun p => continuousKernel μ F p + continuousKernel μ G p := by
  let A := sectionField ν F
  let B := sectionField ν G
  let AB := sectionField ν (fun p => F p + G p)
  have hA := (sectionField_memLp_rep hFm hF).1
  have hB := (sectionField_memLp_rep hGm hG).1
  have hsum := covariance_congr_ae (sectionField_add_ae hFm hGm hF hG)
  have hK : covariance μ AB = covariance μ A + covariance μ B :=
    hsum.trans (independent_zero_mean_covariance_add hA hB hInd hzF hzG)
  refine ⟨hK,?_⟩
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Lp ℂ 2 ν) := inferInstance
  obtain ⟨ι, hcount, b, _, _, _⟩ := covariance_complete_eigenbasis hA
  letI := hcount
  let W := continuousKernel μ F
  let V := continuousKernel μ G
  let T := continuousKernel μ (fun p => F p + G p)
  have hW := continuousKernel_memLp hFm hF
  have hV := continuousKernel_memLp hGm hG
  have hT := continuousKernel_memLp (hFm.add hGm) (hF.add hG)
  apply l2_kernel_eq_of_basis_tests b
    (measurable_continuousKernel (hFm.add hGm)).measurable
    ((measurable_continuousKernel hFm).measurable.add (measurable_continuousKernel hGm).measurable)
    hT (hW.add hV)
  intro i
  have hTm := covariance_kernel_applyLp (hFm.add hGm) (hF.add hG) (b i)
  have hWm := covariance_kernel_applyLp hFm hF (b i)
  have hVm := covariance_kernel_applyLp hGm hG (b i)
  have hM := kernel_apply_add_ae hW hV (b i)
  have hL := Lp.coeFn_add (covariance μ A (b i)) (covariance μ B (b i))
  filter_upwards [hTm,hWm,hVm,hM,hL] with x hx hxW hxV hxM hxL
  change integralKernelApply ν T (fun y => b i y) x =
    integralKernelApply ν (fun p => W p + V p) (fun y => b i y) x
  rw [← hx,hK,ContinuousLinearMap.add_apply,hxL,hxM,← hxW,← hxV]
  rfl

end ContinuousSource
end MathLibrary.OpticalCoherence

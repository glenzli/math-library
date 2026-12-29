import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.OperationalAchievability.FiniteApproximation
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.SpectralOptimum.BackwardRealization
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.OperationalConverse.BlockConverse

/-!
# Achieving the rate-distortion curve with Gaussian vector block codes
-/

open scoped BigOperators ENNReal NNReal Topology
open Classical Filter MeasureTheory ProbabilityTheory Matrix Set WithLp

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

private theorem gaussian_interior_budget_slack {m : ℕ} [NeZero m]
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) (D : ℝ≥0)
    (hD : (D:ℝ) ∈ Ioo 0 K.trace) {ρ : ℝ}
    (hρ : (vectorRateDistortion (gaussianVectorLaw K) (D:ℝ≥0∞)).toReal < ρ) :
    ∃ D₀ : ℝ≥0, (D₀:ℝ) ∈ Ioo 0 K.trace ∧ D₀ < D ∧
      vectorRateDistortion (gaussianVectorLaw K) (D₀:ℝ≥0∞) ≠ ⊤ ∧
      (vectorRateDistortion (gaussianVectorLaw K) (D₀:ℝ≥0∞)).toReal < ρ := by
  let v := fun i => (eigenVariances hK i:ℝ)
  have he : K.trace = totalVariance v := hK.1.trace_eq_sum_eigenvalues
  have hT : 0 < K.trace := hD.1.trans hD.2
  have hdpos : 0 < D := NNReal.coe_pos.mp hD.1
  have hB (a : ℝ) : 0 ≤ budgetRate v a := by
    unfold budgetRate levelRate
    exact Finset.sum_nonneg fun _ _ => div_nonneg (le_max_left _ _) (by norm_num)
  rw [gaussianVector_reverseWaterFilling hK hT D,if_neg hdpos.ne',if_pos hD.2,
    ENNReal.toReal_ofReal (hB _)] at hρ
  have hc := (budgetRate_hasDerivAt v (fun i => NNReal.coe_nonneg (eigenVariances hK i))
    D (he ▸ hD)).continuousAt
  have hu : ∀ᶠ t : ℝ in 𝓝 (D:ℝ), budgetRate v t < ρ :=
    hc.eventually_lt continuousAt_const hρ
  have hi : ∀ᶠ t : ℝ in 𝓝 (D:ℝ), t ∈ Ioo 0 K.trace := isOpen_Ioo.mem_nhds hD
  have hleft : ∀ᶠ t : ℝ in 𝓝[<] (D:ℝ), t ∈ Iio (D:ℝ) := eventually_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[<] (D:ℝ), t ∈ Iio (D:ℝ) ∧ t ∈ Ioo 0 K.trace ∧ budgetRate v t < ρ :=
    hleft.and ((hi.and hu).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,hxSmall,hx,hxRate⟩ := hsmall.exists
  let D₀ := Real.toNNReal x
  have h0 : (D₀:ℝ) = x := Real.coe_toNNReal _ hx.1.le
  have h₀ : (D₀:ℝ) ∈ Ioo 0 K.trace := by rwa [h0]
  have hrw : vectorRateDistortion (gaussianVectorLaw K) (D₀:ℝ≥0∞) =
      ENNReal.ofReal (budgetRate v x) := by
    rw [gaussianVector_reverseWaterFilling hK hT D₀,if_neg (NNReal.coe_pos.mp h₀.1).ne',if_pos h₀.2]
    change ENNReal.ofReal (budgetRate v (D₀:ℝ)) = _
    rw [h0]
  refine ⟨D₀,h₀,NNReal.coe_lt_coe.mp (h0.symm ▸ hxSmall),?_⟩
  rw [hrw,ENNReal.toReal_ofReal (hB x)]
  exact ⟨ENNReal.ofReal_ne_top,hxRate⟩

private theorem squareLoss_toLp {m : ℕ} (x y : RealVector m) :
    ‖(toLp 2 x : GaussianSpace m)-toLp 2 y‖^2 = vectorSquareLoss (x,y) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem gaussianBlock_meanDistortion_toLp {n m M : ℕ} [NeZero n]
    (K : Matrix (Fin m) (Fin m) ℝ)
    (encode : (Fin n → GaussianSpace m) → Fin M) (decode : Fin M → Fin n → GaussianSpace m)
    (he : Measurable encode) (hd : Measurable decode) :
    let e := MeasurableEquiv.toLp 2 (RealVector m)
    let lift : VectorBlock n m → Fin n → GaussianSpace m := fun x i => e (x i)
    let unlift : (Fin n → GaussianSpace m) → VectorBlock n m := fun x i => e.symm (x i)
    blockMeanDistortion
        (reconstructionLaw (gaussianBlockSource n K) ((unlift ∘ decode) ∘ (encode ∘ lift))) =
      meanSquareEnergy (Measure.pi (fun _ : Fin n => multivariateGaussian 0 K))
        (fun i x => x i-decode (encode x) i) := by
  dsimp only
  let e := MeasurableEquiv.toLp 2 (RealVector m)
  let lift : VectorBlock n m → Fin n → GaussianSpace m := fun x i => e (x i)
  let unlift : (Fin n → GaussianSpace m) → VectorBlock n m := fun x i => e.symm (x i)
  let f := (unlift ∘ decode) ∘ (encode ∘ lift)
  let P := gaussianBlockSource n K
  have hl : Measurable lift := measurable_pi_lambda _ fun i => e.measurable.comp (measurable_pi_apply i)
  have hu : Measurable unlift := measurable_pi_lambda _ fun i => e.symm.measurable.comp (measurable_pi_apply i)
  have hm : Measurable f := (hu.comp hd).comp (he.comp hl)
  have hP : P.map lift = Measure.pi (fun _ : Fin n => multivariateGaussian 0 K) := by
    change (Measure.pi (fun _ : Fin n => gaussianVectorLaw K)).map lift = _
    rw [Measure.pi_map_pi (fun _ => e.measurable.aemeasurable)]
    have h : (gaussianVectorLaw K).map e = multivariateGaussian 0 K := e.map_map_symm
    rw [h]
  change blockMeanDistortion (reconstructionLaw P f) = _
  rw [blockMeanDistortion_eq_lintegral]
  let loss := fun w : VectorBlock n m × VectorBlock n m =>
    ENNReal.ofReal ((∑ i, vectorSquareLoss (w.1 i,w.2 i))/(n:ℝ))
  have hL : Measurable loss := by
    apply ENNReal.measurable_ofReal.comp
    exact (Finset.measurable_fun_sum _ fun i _ => measurable_vectorSquareLoss.comp (by fun_prop)).div_const _
  have hJ : Measurable (fun x => (x,f x)) := measurable_id.prodMk hm
  change (∫⁻ w, loss w ∂(reconstructionLaw P f)) = _
  have hmean (i : Fin n) : Measurable (fun x : Fin n → GaussianSpace m => x i-decode (encode x) i) :=
    (measurable_pi_apply i).sub ((measurable_pi_apply i).comp (hd.comp he))
  rw [reconstructionLaw,lintegral_map hL hJ,
    meanSquareEnergy_eq_integral (Nat.pos_of_ne_zero (NeZero.ne n)) _ hmean,← hP]
  have hB : Measurable (fun x : Fin n → GaussianSpace m =>
      ENNReal.ofReal ((∑ i, ‖x i-decode (encode x) i‖^2)/(n:ℝ))) :=
    ENNReal.measurable_ofReal.comp ((Finset.measurable_fun_sum _ fun i _ =>
      (((measurable_pi_apply i).sub ((measurable_pi_apply i).comp (hd.comp he))).norm.pow_const _)).div_const _)
  rw [lintegral_map hB hl]
  refine lintegral_congr fun x => ?_
  unfold loss
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← squareLoss_toLp]
  change ‖e (x i)-e (e.symm (decode (encode (lift x)) i))‖^2 = _
  rw [e.apply_symm_apply]

/-- Math Workspace anchor: #h-fbaa89d6d8df84a7

Every rate strictly above the Gaussian rate-distortion value at an interior
budget is attained, with the stated budget, by a measurable finite deterministic
block code for all sufficiently large block lengths. -/
theorem gaussianBlock_operational_achievability {m : ℕ} [NeZero m]
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef) (D : ℝ≥0)
    (hD : (D:ℝ) ∈ Ioo 0 K.trace) (ρ : ℝ)
    (hρ : (vectorRateDistortion (gaussianVectorLaw K) (D:ℝ≥0∞)).toReal < ρ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      ∃ (M : ℕ) (encode : VectorBlock n m → Fin M) (decode : Fin M → VectorBlock n m),
        0 < M ∧ Measurable encode ∧ Measurable decode ∧ Real.log M/n ≤ ρ ∧
        blockMeanDistortion (reconstructionLaw (gaussianBlockSource n K) (decode ∘ encode)) ≤ (D:ℝ≥0∞) := by
  obtain ⟨D₀,hD₀,hSmall,hRateFin,hRate⟩ := gaussian_interior_budget_slack hK D hD hρ
  obtain ⟨μ,hμ,hμX,hμDist,hμI,-,-⟩ := gaussianVector_attains_reverseWaterFilling hK D₀ hD₀
  letI : IsProbabilityMeasure μ := hμ
  let e := MeasurableEquiv.toLp 2 (RealVector m)
  let E := e.prodCongr e
  let ν := μ.map E
  letI : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map E.measurable.aemeasurable
  have hnX : ν.fst = multivariateGaussian 0 K := by
    change (μ.map E).map Prod.fst = _
    rw [Measure.map_map measurable_fst E.measurable]
    change μ.map (e ∘ Prod.fst) = _
    rw [← Measure.map_map e.measurable measurable_fst]
    change μ.fst.map e = _
    rw [hμX]
    exact e.map_map_symm
  have hnI : jointInformation ν = jointInformation μ := jointInformation_coordinate_map μ e e
  have hdist : squareEnergy ν (fun w => w.1-w.2) = (D₀:ℝ≥0∞) := by
    rw [squareEnergy_map μ E.measurable (measurable_fst.sub measurable_snd)]
    change (∫⁻ w, ENNReal.ofReal (‖(E w).1-(E w).2‖^2) ∂μ) = _
    simpa only [show ∀ w : RealVector m × RealVector m, ‖(E w).1-(E w).2‖^2 =
      vectorSquareLoss w from fun w => squareLoss_toLp w.1 w.2] using hμDist
  have hX : squareEnergy ν.fst (@id (GaussianSpace m)) ≠ ⊤ := by
    rw [hnX]
    exact (memLp_two_iff_energy_ne_top _ measurable_id).mp IsGaussian.memLp_two_id
  have hY : squareEnergy ν.snd (@id (GaussianSpace m)) ≠ ⊤ := by
    have hf : Measurable (fun w : GaussianSpace m × GaussianSpace m => w.2-w.1) :=
      measurable_snd.sub measurable_fst
    have he0 : (fun w : GaussianSpace m × GaussianSpace m => w.2-w.1) = -(fun w => w.1-w.2) :=
      funext fun _ => (neg_sub _ _).symm
    have he1 : (id ∘ (Prod.snd : GaussianSpace m × GaussianSpace m → GaussianSpace m)) =
        (id ∘ Prod.fst) + (fun w => w.2-w.1) := by
      funext w
      change w.2 = w.1+(w.2-w.1)
      abel
    change squareEnergy (ν.map Prod.snd) id ≠ ⊤
    rw [squareEnergy_map ν measurable_snd measurable_id,he1]
    refine ne_top_of_le_ne_top ?_ (squareEnergy_add_le ν measurable_fst hf (by norm_num : (0:ℝ) < 1))
    have heF : squareEnergy ν (Prod.fst : GaussianSpace m × GaussianSpace m → GaussianSpace m) =
        squareEnergy ν.fst id := (squareEnergy_map ν measurable_fst measurable_id).symm
    rw [heF,he0,squareEnergy_neg,hdist]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top⟩
  have hGap : squareEnergy ν (fun w => w.1-w.2) < ENNReal.ofReal (D:ℝ) := by
    rw [hdist,ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_coe]
    exact hSmall
  obtain ⟨N,hN⟩ := continuous_square_achievability_of_joint ν hX hY
    (by rw [hnI,hμI]; exact hRateFin) (D:ℝ) ρ hGap (by rwa [hnI,hμI])
  refine ⟨N,fun n hnN => ?_⟩
  obtain ⟨hn,M,enc,dec,hM,he,hd,hr,hDcode⟩ := hN n hnN
  letI : NeZero n := ⟨hn.ne'⟩
  let lift : VectorBlock n m → Fin n → GaussianSpace m := fun x i => e (x i)
  let unlift : (Fin n → GaussianSpace m) → VectorBlock n m := fun x i => e.symm (x i)
  have hl : Measurable lift := measurable_pi_lambda _ fun i => e.measurable.comp (measurable_pi_apply i)
  have hu : Measurable unlift := measurable_pi_lambda _ fun i => e.symm.measurable.comp (measurable_pi_apply i)
  refine ⟨hn,M,enc ∘ lift,unlift ∘ dec,hM,he.comp hl,hu.comp hd,hr,?_⟩
  rw [gaussianBlock_meanDistortion_toLp K enc dec he hd]
  rwa [hnX,ENNReal.ofReal_coe_nnreal] at hDcode

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian

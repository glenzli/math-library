import MathLibrary.OpticalCoherence.GeometricModeCumulants
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {H : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def fieldScalarCoord (A : Ω → H) (b : H) (s : Fin 2) (p : Ω) : ℝ :=
  if s = 0 then (inner ℂ b (A p)).re else (inner ℂ b (A p)).im

/-- The source's centered proper complex Gaussian condition on all finite collections of
Hilbert inner-product coordinates, expressed by the real scalar Gaussian process. -/
structure ProperHilbertGaussian (μ : Measure Ω) (A : Ω → H) : Prop where
  memLp : MemLp A 2 μ
  centered : ∫ p,A p ∂μ = 0
  jointlyGaussian : IsGaussianProcess
    (fun p:H×Fin 2 => fieldScalarCoord A p.1 p.2) μ
  proper : ∀ u v:H, (∫ p, inner ℂ u (A p)*inner ℂ v (A p) ∂μ) = 0

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem field_inner_memLp {A : Ω → H} (hA : MemLp A 2 μ) (u : H) :
    MemLp (fun p => inner ℂ u (A p)) 2 μ :=
  hA.continuousLinearMap_comp (innerSL ℂ u)

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem field_scalar_memLp {A : Ω → H} (hA : MemLp A 2 μ) (u : H) (s : Fin 2) :
    MemLp (fieldScalarCoord A u s) 2 μ := by
  unfold fieldScalarCoord
  split
  · exact (field_inner_memLp hA u).continuousLinearMap_comp Complex.reCLM
  · exact (field_inner_memLp hA u).continuousLinearMap_comp Complex.imCLM

theorem field_inner_centered {A : Ω → H} (hA : ProperHilbertGaussian μ A) (u : H) :
    (∫ p, inner ℂ u (A p) ∂μ)=0 := by
  change (∫ p, (innerSL ℂ u) (A p) ∂μ)=0
  rw [(innerSL ℂ u).integral_comp_comm (hA.memLp.integrable (by norm_num)),hA.centered,map_zero]

theorem field_scalar_centered {A : Ω → H} (hA : ProperHilbertGaussian μ A) (u : H) (s : Fin 2) :
    (∫ p,fieldScalarCoord A u s p ∂μ)=0 := by
  unfold fieldScalarCoord
  by_cases hs : s=0
  · simp only [hs,if_true]
    change (∫ p, Complex.reCLM (inner ℂ u (A p)) ∂μ)=0
    rw [Complex.reCLM.integral_comp_comm ((field_inner_memLp hA.memLp u).integrable (by norm_num)),
      field_inner_centered hA u,map_zero]
  · simp only [hs,if_false]
    change (∫ p, Complex.imCLM (inner ℂ u (A p)) ∂μ)=0
    rw [Complex.imCLM.integral_comp_comm ((field_inner_memLp hA.memLp u).integrable (by norm_num)),
      field_inner_centered hA u,map_zero]

omit [IsProbabilityMeasure μ] in
theorem proper_complex_pair_real_moments {X Y : Ω → ℂ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (d : ℝ) (hproper : (∫ p,X p*Y p ∂μ)=0)
    (hconj : (∫ p,X p*conj (Y p) ∂μ)=(d:ℂ)) :
    (∫ p,(X p).re*(Y p).re ∂μ)=d/2 ∧
    (∫ p,(X p).re*(Y p).im ∂μ)=0 ∧
    (∫ p,(X p).im*(Y p).re ∂μ)=0 ∧
    (∫ p,(X p).im*(Y p).im ∂μ)=d/2 := by
  have hXr := hX.continuousLinearMap_comp Complex.reCLM
  have hXi := hX.continuousLinearMap_comp Complex.imCLM
  have hYr := hY.continuousLinearMap_comp Complex.reCLM
  have hYi := hY.continuousLinearMap_comp Complex.imCLM
  have hrr : Integrable (fun p => (X p).re*(Y p).re) μ := hXr.integrable_mul hYr
  have hri : Integrable (fun p => (X p).re*(Y p).im) μ := hXr.integrable_mul hYi
  have hir : Integrable (fun p => (X p).im*(Y p).re) μ := hXi.integrable_mul hYr
  have hii : Integrable (fun p => (X p).im*(Y p).im) μ := hXi.integrable_mul hYi
  have hXY : Integrable (fun p => X p*Y p) μ := hX.integrable_mul hY
  have hYc : MemLp (fun p => conj (Y p)) 2 μ := by
    exact hY.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (Eventually.of_forall fun p => by simp)
  have hXYc : Integrable (fun p => X p*conj (Y p)) μ := hX.integrable_mul hYc
  have hpr := Complex.reCLM.integral_comp_comm hXY
  have hpi := Complex.imCLM.integral_comp_comm hXY
  have hcr := Complex.reCLM.integral_comp_comm hXYc
  have hci := Complex.imCLM.integral_comp_comm hXYc
  rw [hproper] at hpr hpi
  rw [hconj] at hcr hci
  change (∫ p,(X p*Y p).re ∂μ)=0 at hpr
  change (∫ p,(X p*Y p).im ∂μ)=0 at hpi
  change (∫ p,(X p*conj (Y p)).re ∂μ)=d at hcr
  change (∫ p,(X p*conj (Y p)).im ∂μ)=0 at hci
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add] at hpr hpi hcr hci
  rw [integral_sub hrr hii] at hpr
  rw [integral_add hri hir] at hpi
  rw [integral_add hrr hii] at hcr
  have hneg : Integrable (fun p => -((X p).re*(Y p).im)) μ := hri.neg
  rw [integral_add hneg hir,integral_neg] at hci
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_field_real_covariance {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (i j : ι) (s t : Fin 2) :
    cov[fieldScalarCoord A (b i) s,fieldScalarCoord A (b j) t;μ] =
      if i=j ∧ s=t then lam i/2 else 0 := by
  classical
  have hcc := covariance_eigen_coefficients b hA.memLp lam he i j
  have hp := hA.proper (b i) (b j)
  let d := if i=j then lam i else 0
  have hc : (∫ p, inner ℂ (b i) (A p) * conj (inner ℂ (b j) (A p)) ∂μ) = (d:ℂ) := by
    rw [hcc]
    by_cases hh : i=j <;> simp [d,hh]
  obtain ⟨hrr,hri,hir,hii⟩ := proper_complex_pair_real_moments
    (field_inner_memLp hA.memLp (b i)) (field_inner_memLp hA.memLp (b j)) d hp hc
  unfold ProbabilityTheory.covariance
  rw [field_scalar_centered hA,field_scalar_centered hA]
  simp only [sub_zero]
  fin_cases s <;> fin_cases t <;>
    simp [fieldScalarCoord, hrr, hri, hir, hii, d] <;>
    by_cases hh : i=j <;> simp [hh]

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_field_scalar_gaussian {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (i : ι) (s : Fin 2) :
    Measure.map (fieldScalarCoord A (b i) s) μ = gaussianReal 0 (modeNormalVariance (lam i)) := by
  let X := fieldScalarCoord A (b i) s
  have hG : HasGaussianLaw X μ := hA.jointlyGaussian.hasGaussianLaw_eval (b i,s)
  have hm := (field_scalar_memLp hA.memLp (b i) s).aemeasurable
  have hvar : Var[X;μ]=lam i/2 := by
    rw [← covariance_self hm]
    simpa [X] using eigen_field_real_covariance b hA lam he i i s s
  rw [hG.isGaussian_map.eq_gaussianReal]
  change gaussianReal (∫ x:ℝ,id x ∂Measure.map X μ)
      (Var[id;Measure.map X μ]).toNNReal = _
  rw [integral_map hm aestronglyMeasurable_id,variance_map measurable_id.aemeasurable hm]
  change gaussianReal (∫ p,X p ∂μ) (Var[X;μ]).toNNReal = _
  rw [show (∫ p,X p ∂μ)=0 from field_scalar_centered hA (b i) s,hvar]
  rfl

def fieldModePair (A : Ω → H) (u : H) (p : Ω) : ℝ×ℝ :=
    ((inner ℂ u (A p)).re,(inner ℂ u (A p)).im)

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_field_pair_law {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i) (i : ι) :
    Measure.map (fieldModePair A (b i)) μ = modeGaussianPair (lam i) := by
  let X := fieldScalarCoord A (b i) 0
  let Y := fieldScalarCoord A (b i) 1
  have hG : HasGaussianLaw (fun p => (X p,Y p)) μ :=
    hA.jointlyGaussian.hasGaussianLaw_prodMk (s:=(b i,0)) (t:=(b i,1))
  have hc : cov[X,Y;μ]=0 := by
    simpa [X,Y] using eigen_field_real_covariance b hA lam he i i 0 1
  have hI := hG.indepFun_of_covariance_eq_zero hc
  have hX := (field_scalar_memLp hA.memLp (b i) 0).aemeasurable
  have hY := (field_scalar_memLp hA.memLp (b i) 1).aemeasurable
  have heq : fieldModePair A (b i) = fun p => (X p,Y p) := by
    funext p
    simp [fieldModePair,X,Y,fieldScalarCoord]
  rw [heq,(indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hI,
    eigen_field_scalar_gaussian b hA lam he i 0,eigen_field_scalar_gaussian b hA lam he i 1]
  rfl

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_field_pairs_independent {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i) :
    iIndepFun (fun i => fieldModePair A (b i)) μ := by
  let X := fun i (s:Fin 2) => fieldScalarCoord A (b i) s
  have hG : IsGaussianProcess (fun p : (i:ι) × Fin 2 => X p.1 p.2) μ :=
    hA.jointlyGaussian.comp_right (fun p : (i:ι) × Fin 2 => (b p.1,p.2))
  have hI := hG.iIndepFun_of_covariance_eq_zero
    (fun i s => (field_scalar_memLp hA.memLp (b i) s).aemeasurable)
    (fun i j hij s t => by simpa [X,hij] using eigen_field_real_covariance b hA lam he i j s t)
  have h := hI.comp (fun _ (p:Fin 2→ℝ) => (p 0,p 1)) (fun _ => by fun_prop)
  exact h

def fieldModeEnergy (A : Ω → H) (u : H) (p : Ω) : ℝ :=
    ‖inner ℂ u (A p)‖^2

omit [MeasurableSpace Ω] [CompleteSpace H] in
theorem fieldModeEnergy_pair (A : Ω → H) (u : H) (p : Ω) :
    fieldModeEnergy A u p = modeSquaredRadius (fieldModePair A u p) := by
  unfold fieldModeEnergy modeSquaredRadius fieldModePair
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem eigen_field_energy_aeMeasurable {A : Ω → H} (hA : MemLp A 2 μ) (u : H) :
    AEMeasurable (fieldModeEnergy A u) μ :=
  (field_inner_memLp hA u).aemeasurable.norm.pow_const _

theorem eigen_field_energy_independent {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i) :
    iIndepFun (fun i => fieldModeEnergy A (b i)) μ := by
  have hi := (eigen_field_pairs_independent b hA lam he).comp
    (fun _ => modeSquaredRadius) (fun _ => mode_squared_radius_measurable)
  convert hi using 1
  funext i p
  exact fieldModeEnergy_pair A (b i) p

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_field_energy_law {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (i : ι) (hi : 0 < lam i) :
    Measure.map (fieldModeEnergy A (b i)) μ = expMeasure (1/lam i) := by
  have hm : AEMeasurable (fieldModePair A (b i)) μ :=
    ((field_inner_memLp hA.memLp (b i)).continuousLinearMap_comp Complex.reCLM).aemeasurable.prodMk
    ((field_inner_memLp hA.memLp (b i)).continuousLinearMap_comp Complex.imCLM).aemeasurable
  rw [show fieldModeEnergy A (b i) = modeSquaredRadius ∘ fieldModePair A (b i) by
      funext p;exact fieldModeEnergy_pair A (b i) p,
    ← AEMeasurable.map_map_of_aemeasurable mode_squared_radius_measurable.aemeasurable hm,
    eigen_field_pair_law b hA lam he i]
  exact mode_energy_exponential _ hi


abbrev PositiveMode {ι : Type*} (lam : ι → ℝ) := {i : ι // 0 < lam i}

def eigenNormalizedEnergy {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : Ω → H) (lam : ι → ℝ) (i : PositiveMode lam) (p : Ω) :=
  fieldModeEnergy A (b i) p / lam i

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_normalized_energy_independent {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i) :
    iIndepFun (eigenNormalizedEnergy b A lam) μ :=
  ((eigen_field_energy_independent b hA lam he).precomp
    (g:=fun i:PositiveMode lam => (i:ι)) Subtype.val_injective).comp
    (fun i (x:ℝ) => x/lam i) (fun _ => by fun_prop)

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_normalized_energy_law {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (i : PositiveMode lam) :
    Measure.map (eigenNormalizedEnergy b A lam i) μ = expMeasure 1 := by
  unfold eigenNormalizedEnergy
  have hm : Measurable (fun x:ℝ => x / lam i) := by fun_prop
  change Measure.map ((fun x:ℝ => x/lam i) ∘ fieldModeEnergy A (b i)) μ = _
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
    (eigen_field_energy_aeMeasurable hA.memLp (b i)),
    eigen_field_energy_law b hA lam he i i.property,← exponential_scaled_standard _ i.property,
    Measure.map_map hm (by fun_prop)]
  rw [show ((fun x:ℝ => x / lam i) ∘ fun x:ℝ => lam i*x) = id by
    funext x;dsimp;field_simp [i.property.ne']]
  exact Measure.map_id

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_positive_energy_sum {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i) :
    ∀ᵐ p ∂μ, HasSum (fun i:PositiveMode lam => fieldModeEnergy A (b i) p) (‖A p‖^2) := by
  have hn := (covariance_eigen_trace b hA.memLp lam he).1
  have hz : ∀ᵐ p ∂μ, ∀ i:ι, ¬0 < lam i → inner ℂ (b i) (A p)=0 := by
    rw [ae_all_iff]
    intro i
    by_cases hi : 0 < lam i
    · exact Eventually.of_forall fun p hp => (hp hi).elim
    · have hz' : covariance μ A (b i)=0 := by
        rw [he,show lam i=0 from le_antisymm (le_of_not_gt hi) (hn i)]
        simp
      filter_upwards [zero_eigen_coefficient hA.memLp (b i) hz'] with p hp
      exact fun _ => hp
  filter_upwards [hz] with p hp
  have hsum := hilbert_parseval_hasSum b (A p)
  change HasSum (fun i:ι => fieldModeEnergy A (b i) p) (‖A p‖^2) at hsum
  have hsub := hsum.summable.subtype {i | 0 < lam i}
  have htotal := hsum.summable.tsum_subtype_add_tsum_subtype_compl {i | 0 < lam i}
  have hzero : (∑' i : ↑({i:ι | 0 < lam i}ᶜ), fieldModeEnergy A (b i) p)=0 := by
    have h (i : ↑({i:ι | 0 < lam i}ᶜ)) : fieldModeEnergy A (b i) p = 0 := by
      unfold fieldModeEnergy
      rw [hp i i.property]
      simp
    simp_rw [h,tsum_zero]
  rw [hzero,add_zero,hsum.tsum_eq] at htotal
  exact htotal ▸ hsub.hasSum

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_weighted_energy_sum {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i) :
    ∀ᵐ p ∂μ, HasSum (fun i:PositiveMode lam => lam i * eigenNormalizedEnergy b A lam i p) (‖A p‖^2) := by
  have hh (i:PositiveMode lam) (p:Ω) :
      lam i * eigenNormalizedEnergy b A lam i p = fieldModeEnergy A (b i) p := by
    unfold eigenNormalizedEnergy
    field_simp [i.property.ne']
  simp_rw [hh]
  exact eigen_positive_energy_sum b hA lam he

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_positive_mode_trace {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i) :
    Summable (fun i:PositiveMode lam => lam i) ∧
    (∑' i:PositiveMode lam,lam i)=meanEnergy μ A := by
  obtain ⟨hn,hs,heq⟩ := covariance_eigen_trace b hA.memLp lam he
  refine ⟨hs.subtype {i|0 < lam i},?_⟩
  have h := hs.tsum_subtype_add_tsum_subtype_compl {i|0 < lam i}
  have hz : (∑' i : ↑({i:ι | 0 < lam i}ᶜ),lam i) = 0 := by
    have hh (i: ↑({i:ι | 0 < lam i}ᶜ)) : lam i=0 :=
      le_antisymm (le_of_not_gt i.property) (hn i)
    simp_rw [hh,tsum_zero]
  rw [hz,add_zero,heq] at h
  exact h

theorem eigen_field_mode_mgf {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (i : PositiveMode lam) (t : ℝ) (ht : t < 1/lam i) :
    (∫ p, Real.exp (t*fieldModeEnergy A (b i) p) ∂μ) = (1-lam i*t)⁻¹ := by
  calc
    _ = ∫ x:ℝ, Real.exp (t*x) ∂Measure.map (fieldModeEnergy A (b i)) μ :=
      (integral_map (eigen_field_energy_aeMeasurable hA.memLp (b i))
        (by fun_prop)).symm
    _ = _ := by
      rw [eigen_field_energy_law b hA lam he i i.property,
        exponential_actual_mgf _ t (div_pos zero_lt_one i.property) ht]
      have hp : 0 < 1/lam i-t := sub_pos.mpr ht
      have hp' : 0 < 1-lam i*t := by
        have hh := (lt_div_iff₀ i.property).mp ht
        linarith
      field_simp [i.property.ne',hp.ne',hp'.ne']

def eigenPositivePartial {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : Ω → H) (lam : ι → ℝ) (S : Finset (PositiveMode lam)) (p : Ω) : ℝ :=
  ∑ i ∈ S, fieldModeEnergy A (b i) p

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_positive_partial_mgf {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (S : Finset (PositiveMode lam)) (t : ℝ) (ht : ∀ i:PositiveMode lam, t < 1/lam i) :
    mgf (eigenPositivePartial b A lam S) μ t =
      ∏ i ∈ S, (1-lam i*t)⁻¹ := by
  let X := fun i:PositiveMode lam => fun p => Real.exp (t*fieldModeEnergy A (b i) p)
  have hI : iIndepFun X μ := ((eigen_field_energy_independent b hA lam he).precomp
    (g:=fun i:PositiveMode lam => (i:ι)) Subtype.val_injective).comp
    (fun _ x => Real.exp (t*x)) (fun _ => by fun_prop)
  have hm : ∀ i, AEStronglyMeasurable (X i) μ :=
    fun i => (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul (eigen_field_energy_aeMeasurable hA.memLp (b i)))).aestronglyMeasurable
  have hprod := (hI.restrict S).integral_fun_prod_eq_prod_integral (fun i => hm i)
  unfold mgf eigenPositivePartial
  simp_rw [Finset.mul_sum,Real.exp_sum]
  change (∫ p, ∏ i ∈ S, X i p ∂μ) = _
  have heq : (∫ p, ∏ i ∈ S, X i p ∂μ) = ∏ i ∈ S, ∫ p,X i p ∂μ := by
    simp only [Finset.restrict] at hprod
    rw [← Finset.prod_coe_sort]
    convert hprod using 1
    congr 1
    funext p
    exact (Finset.prod_coe_sort S (fun j => X j p)).symm
  rw [heq]
  unfold X
  simp_rw [eigen_field_mode_mgf b hA lam he _ t (ht _)]

omit [MeasurableSpace Ω] [CompleteSpace H] in
theorem eigen_positive_partial_nonneg {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : Ω → H) (lam : ι → ℝ) (S : Finset (PositiveMode lam)) (p : Ω) :
    0 ≤ eigenPositivePartial b A lam S p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem eigen_positive_partial_measurable {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : MemLp A 2 μ) (lam : ι → ℝ) (S : Finset (PositiveMode lam)) :
    AEMeasurable (eigenPositivePartial b A lam S) μ := by
  unfold eigenPositivePartial
  have heq : (fun p => ∑ i ∈ S, fieldModeEnergy A (b i) p) =
      ∑ i ∈ S, fieldModeEnergy A (b i) := by funext p; rw [Finset.sum_apply]
  rw [heq]
  exact Finset.aemeasurable_sum S (fun i _ => eigen_field_energy_aeMeasurable hA (b i))

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_positive_laplace_hasProd {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (s : ℝ) (hs : 0 ≤ s) :
    HasProd (fun i:PositiveMode lam => (1+s*lam i)⁻¹) (mgf (fun p => ‖A p‖^2) μ (-s)) := by
  change Tendsto (fun S : Finset (PositiveMode lam) => ∏ i ∈ S, (1+s*lam i)⁻¹) atTop _
  have heq (S : Finset (PositiveMode lam)) :
      (∏ i ∈ S,(1+s*lam i)⁻¹) = mgf (eigenPositivePartial b A lam S) μ (-s) := by
    rw [eigen_positive_partial_mgf b hA lam he S (-s)
      (fun i => by linarith [div_pos zero_lt_one i.property])]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  simp_rw [heq]
  unfold mgf
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun S => (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul (eigen_positive_partial_measurable b hA.memLp lam S))).aestronglyMeasurable
  · exact Eventually.of_forall fun S => Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (eigen_positive_partial_nonneg b A lam S p)
  · exact integrable_const _
  · filter_upwards [eigen_positive_energy_sum b hA lam he] with p hp
    have hlim : Tendsto (fun S:Finset (PositiveMode lam) => eigenPositivePartial b A lam S p)
        atTop (𝓝 (‖A p‖^2)) := hp
    exact (Real.continuous_exp.tendsto _).comp (hlim.const_mul (-s))

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_positive_laplace_eq {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (s : ℝ) (hs : 0 ≤ s) :
    mgf (fun p => ‖A p‖^2) μ (-s) = ∏' i:PositiveMode lam,(1+s*lam i)⁻¹ :=
  (eigen_positive_laplace_hasProd b hA lam he s hs).tprod_eq.symm


/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_positive_laplace_strict_pos {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    (s : ℝ) (hs : 0 ≤ s) :
    0 < ∏' i:PositiveMode lam,(1+s*lam i)⁻¹ := by
  rw [← eigen_positive_laplace_eq b hA lam he s hs]
  apply mgf_pos_iff.mpr
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · exact (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul (hA.memLp.aestronglyMeasurable.norm.aemeasurable.pow_const _))).aestronglyMeasurable
  · exact Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _)

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem eigen_no_positive_mode_zero {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i:ℂ) • b i)
    [IsEmpty (PositiveMode lam)] :
    ((fun p => ‖A p‖^2) =ᵐ[μ] 0) ∧
      (∀ s:ℝ,0 ≤ s → mgf (fun p => ‖A p‖^2) μ (-s)=1) := by
  constructor
  · filter_upwards [eigen_positive_energy_sum b hA lam he] with p hp
    simpa using hp.tsum_eq.symm
  · intro s hs
    rw [eigen_positive_laplace_eq b hA lam he s hs,tprod_empty]

/-- Math Workspace anchor: h-21b21d22653b3d49。源命题13.1的真实概率或 Hilbert 谱结论。 -/
theorem hilbert_gaussian_mode_energy [TopologicalSpace.SeparableSpace H]
    {A : Ω → H} (hA : ProperHilbertGaussian μ A) :
    ∃ (ι : Type v) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (lam : ι→ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, covariance μ A (b i) = (lam i:ℂ) • b i) ∧
      Summable (fun i:PositiveMode lam => lam i) ∧
      (∑' i:PositiveMode lam,lam i)=meanEnergy μ A ∧
      iIndepFun (eigenNormalizedEnergy b A lam) μ ∧
      (∀ i:PositiveMode lam,Measure.map (eigenNormalizedEnergy b A lam i) μ=expMeasure 1) ∧
      (∀ᵐ p ∂μ, HasSum (fun i:PositiveMode lam => lam i*eigenNormalizedEnergy b A lam i p) (‖A p‖^2)) ∧
      (∀ s:ℝ,0 ≤ s → HasProd (fun i:PositiveMode lam => (1+s*lam i)⁻¹)
        (mgf (fun p => ‖A p‖^2) μ (-s))) := by
  obtain ⟨ι,hcount,b,lam,hn,he⟩ := covariance_complete_eigenbasis hA.memLp
  letI : Countable ι := hcount
  obtain ⟨hs,hm⟩ := eigen_positive_mode_trace b hA lam he
  exact ⟨ι,hcount,b,lam,hn,he,hs,hm,eigen_normalized_energy_independent b hA lam he,
    eigen_normalized_energy_law b hA lam he,eigen_weighted_energy_sum b hA lam he,
    eigen_positive_laplace_hasProd b hA lam he⟩

end MathLibrary.OpticalCoherence

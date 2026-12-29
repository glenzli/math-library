import MathLibrary.OpticalCoherence.SpectralPowerRecovery

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {ι : Type*} [Fintype ι]

abbrev FiniteSpectrumSample (ι : Type*) := ι→ℝ×ℝ
abbrev FiniteSpectrumSpace (ι : Type*) [Fintype ι] := EuclideanSpace ℂ ι

def finiteSpectrumMeasure (w : ι→ℝ) : Measure (FiniteSpectrumSample ι) :=
  Measure.infinitePi (fun i => modeGaussianPair (w i))

instance finiteSpectrumProbability (w : ι→ℝ) : IsProbabilityMeasure (finiteSpectrumMeasure w) := by
  unfold finiteSpectrumMeasure
  infer_instance

omit [Fintype ι] in
theorem finite_sample_marginal (w : ι→ℝ) (i : ι) :
    Measure.map (fun p:FiniteSpectrumSample ι=>p i) (finiteSpectrumMeasure w) = modeGaussianPair (w i) :=
  Measure.infinitePi_map_eval _ _

omit [Fintype ι] in
theorem finite_sample_independent (w : ι→ℝ) :
    iIndepFun (fun i (p:FiniteSpectrumSample ι) => p i) (finiteSpectrumMeasure w) := by
  unfold finiteSpectrumMeasure
  exact iIndepFun_infinitePi (fun _ => measurable_id)

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem finite_sample_gaussian (w : ι→ℝ) :
    HasGaussianLaw (id : FiniteSpectrumSample ι → FiniteSpectrumSample ι) (finiteSpectrumMeasure w) := by
  have hG (i:ι) : HasGaussianLaw (fun p:FiniteSpectrumSample ι=>p i) (finiteSpectrumMeasure w) := by
    constructor
    rw [finite_sample_marginal]
    infer_instance
  exact (hG |> (finite_sample_independent w).hasGaussianLaw)

def finiteSpectrumBasis : HilbertBasis ι ℂ (FiniteSpectrumSpace ι) :=
  (EuclideanSpace.basisFun ι ℂ).toHilbertBasis

def finiteSpectrumField (p:FiniteSpectrumSample ι) : FiniteSpectrumSpace ι :=
  ∑ i,gaussianRadiusAmplitude (p i) • (finiteSpectrumBasis (ι:=ι)) i

theorem gaussian_radius_amplitude_add (p q : ℝ×ℝ) :
    gaussianRadiusAmplitude (p+q) = gaussianRadiusAmplitude p + gaussianRadiusAmplitude q := by
  unfold gaussianRadiusAmplitude
  simp
  ring

theorem gaussian_radius_amplitude_smul (r : ℝ) (p : ℝ×ℝ) :
    gaussianRadiusAmplitude (r • p) = (r:ℂ)*gaussianRadiusAmplitude p := by
  unfold gaussianRadiusAmplitude
  simp
  ring

def finiteSpectrumFieldLinear : FiniteSpectrumSample ι →L[ℝ] FiniteSpectrumSpace ι where
  toFun := finiteSpectrumField
  map_add' := by
    intro p q
    unfold finiteSpectrumField
    simp only [Pi.add_apply,gaussian_radius_amplitude_add,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro r p
    unfold finiteSpectrumField
    simp only [Pi.smul_apply,gaussian_radius_amplitude_smul,mul_smul,Finset.smul_sum]
    rfl
  cont := by
    unfold finiteSpectrumField gaussianRadiusAmplitude
    fun_prop

theorem finite_field_gaussian (w : ι→ℝ) :
    HasGaussianLaw (finiteSpectrumField (ι:=ι)) (finiteSpectrumMeasure w) :=
  (finite_sample_gaussian w).map finiteSpectrumFieldLinear

theorem finite_field_memLp (w : ι→ℝ) :
    MemLp (finiteSpectrumField (ι:=ι)) 2 (finiteSpectrumMeasure w) :=
  (finite_field_gaussian w).memLp_two

theorem finite_field_basis_coord (i:ι) (p:FiniteSpectrumSample ι) :
    inner ℂ (finiteSpectrumBasis i) (finiteSpectrumField p)=gaussianRadiusAmplitude (p i) := by
  unfold finiteSpectrumField
  rw [inner_sum]
  simp only [inner_smul_right,orthonormal_iff_ite.mp (finiteSpectrumBasis (ι:=ι)).orthonormal]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem finite_amplitude_memLp (w : ι→ℝ) (i : ι) :
    MemLp (fun p:FiniteSpectrumSample ι=>gaussianRadiusAmplitude (p i)) 2 (finiteSpectrumMeasure w) := by
  have h := field_inner_memLp (finite_field_memLp w) (finiteSpectrumBasis i)
  simpa only [finite_field_basis_coord] using h

theorem gaussian_radius_amplitude_measurable : Measurable gaussianRadiusAmplitude := by
  unfold gaussianRadiusAmplitude
  fun_prop

omit [Fintype ι] in
theorem finite_amplitude_mean (w : ι→ℝ) (hw : ∀ i,0<w i) (i:ι) :
    (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p i) ∂finiteSpectrumMeasure w)=0 := by
  calc
    _ = ∫ q:ℝ×ℝ,gaussianRadiusAmplitude q ∂Measure.map (fun p:FiniteSpectrumSample ι=>p i)
        (finiteSpectrumMeasure w) :=
      (integral_map (measurable_pi_apply i).aemeasurable gaussian_radius_amplitude_measurable.aestronglyMeasurable).symm
    _ = _ := by rw [finite_sample_marginal,(gaussian_radius_regular _ (hw i)).1]

omit [Fintype ι] in
theorem finite_amplitude_square_mean (w : ι→ℝ) (hw : ∀ i,0<w i) (i:ι) :
    (∫ p:FiniteSpectrumSample ι,(gaussianRadiusAmplitude (p i))^2 ∂finiteSpectrumMeasure w)=0 := by
  calc
    _ = ∫ q:ℝ×ℝ,(gaussianRadiusAmplitude q)^2 ∂Measure.map (fun p:FiniteSpectrumSample ι=>p i)
        (finiteSpectrumMeasure w) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        (gaussian_radius_amplitude_measurable.pow_const _).aestronglyMeasurable).symm
    _ = _ := by rw [finite_sample_marginal,(gaussian_radius_regular _ (hw i)).2]

theorem finite_amplitude_pair_proper (w : ι→ℝ) (hw : ∀ i,0<w i) (i j:ι) :
    (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p i)*gaussianRadiusAmplitude (p j)
      ∂finiteSpectrumMeasure w)=0 := by
  by_cases hij : i=j
  · subst j
    simpa only [pow_two] using finite_amplitude_square_mean w hw i
  · have hI := ((finite_sample_independent w).indepFun hij).comp
      gaussian_radius_amplitude_measurable gaussian_radius_amplitude_measurable
    have he := hI.integral_mul_eq_mul_integral
      (finite_amplitude_memLp w i).aestronglyMeasurable (finite_amplitude_memLp w j).aestronglyMeasurable
    change (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p i)*gaussianRadiusAmplitude (p j)
      ∂finiteSpectrumMeasure w) =
      (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p i) ∂finiteSpectrumMeasure w)*
      (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p j) ∂finiteSpectrumMeasure w) at he
    rw [he,finite_amplitude_mean w hw i,zero_mul]

theorem finite_amplitude_conj_covariance (w : ι→ℝ) (hw : ∀ i,0<w i) (i j:ι) :
    (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p i)*conj (gaussianRadiusAmplitude (p j))
      ∂finiteSpectrumMeasure w)=if i=j then (w i:ℂ) else 0 := by
  by_cases hij : i=j
  · subst j
    simp only [if_true]
    have h (p:FiniteSpectrumSample ι) : gaussianRadiusAmplitude (p i)*conj (gaussianRadiusAmplitude (p i)) =
        (modeSquaredRadius (p i):ℂ) := by
      rw [mul_comm,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
        gaussian_radius_amplitude_norm_sq]
    simp_rw [h]
    rw [integral_complex_ofReal,← integral_map (measurable_pi_apply i).aemeasurable
      mode_squared_radius_measurable.aestronglyMeasurable,finite_sample_marginal,mode_energy_mean _ (hw i)]
  · rw [if_neg hij]
    have hI := ((finite_sample_independent w).indepFun hij).comp
      gaussian_radius_amplitude_measurable (Complex.continuous_conj.measurable.comp gaussian_radius_amplitude_measurable)
    have he := hI.integral_mul_eq_mul_integral
      (finite_amplitude_memLp w i).aestronglyMeasurable
      (Complex.continuous_conj.comp_aestronglyMeasurable (finite_amplitude_memLp w j).aestronglyMeasurable)
    change (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p i)*conj (gaussianRadiusAmplitude (p j))
      ∂finiteSpectrumMeasure w) =
      (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p i) ∂finiteSpectrumMeasure w)*
      (∫ p:FiniteSpectrumSample ι,conj (gaussianRadiusAmplitude (p j)) ∂finiteSpectrumMeasure w) at he
    rw [he,finite_amplitude_mean w hw i,zero_mul]

theorem finite_field_centered (w : ι→ℝ) (hw : ∀ i,0<w i) :
    (∫ p,finiteSpectrumField p ∂finiteSpectrumMeasure w)=0 := by
  unfold finiteSpectrumField
  rw [integral_finset_sum _]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_smul_const]
    exact (congrArg (fun z:ℂ => z • finiteSpectrumBasis i) (finite_amplitude_mean w hw i)).trans (zero_smul _ _)
  · intro i _
    exact ((finite_amplitude_memLp w i).integrable (by norm_num)).smul_const _

theorem finite_field_proper (w : ι→ℝ) (hw : ∀ i,0<w i)
    (u v:FiniteSpectrumSpace ι) :
    (∫ p,inner ℂ u (finiteSpectrumField p)*inner ℂ v (finiteSpectrumField p)
      ∂finiteSpectrumMeasure w)=0 := by
  have hinner (u:FiniteSpectrumSpace ι) (p:FiniteSpectrumSample ι) :
      inner ℂ u (finiteSpectrumField p) =
      ∑ i,gaussianRadiusAmplitude (p i)*inner ℂ u (finiteSpectrumBasis i) := by
    unfold finiteSpectrumField
    rw [inner_sum]
    simp [inner_smul_right]
  simp_rw [hinner,Finset.sum_mul,Finset.mul_sum]
  have hterm (i j:ι) :
      Integrable (fun p:FiniteSpectrumSample ι =>
        (gaussianRadiusAmplitude (p i)*inner ℂ u (finiteSpectrumBasis i))*
        (gaussianRadiusAmplitude (p j)*inner ℂ v (finiteSpectrumBasis j))) (finiteSpectrumMeasure w) :=
    ((finite_amplitude_memLp w i).mul_const _).integrable_mul ((finite_amplitude_memLp w j).mul_const _)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hterm i j)]
  simp_rw [integral_finset_sum _ (fun j _ => hterm _ j)]
  have hh (i j:ι) :
      (∫ p:FiniteSpectrumSample ι,(gaussianRadiusAmplitude (p i)*inner ℂ u (finiteSpectrumBasis i))*
        (gaussianRadiusAmplitude (p j)*inner ℂ v (finiteSpectrumBasis j)) ∂finiteSpectrumMeasure w)=0 := by
    calc
      _ = (inner ℂ u (finiteSpectrumBasis i)*inner ℂ v (finiteSpectrumBasis j))*
          (∫ p:FiniteSpectrumSample ι,gaussianRadiusAmplitude (p i)*gaussianRadiusAmplitude (p j)
            ∂finiteSpectrumMeasure w) := by
        calc
          _ = ∫ p:FiniteSpectrumSample ι, (inner ℂ u (finiteSpectrumBasis i)*inner ℂ v (finiteSpectrumBasis j))*
              (gaussianRadiusAmplitude (p i)*gaussianRadiusAmplitude (p j)) ∂finiteSpectrumMeasure w := by
            congr 1;funext p;ring
          _ = _ := integral_const_mul _ _
      _ = _ := by rw [finite_amplitude_pair_proper w hw i j,mul_zero]
  simp_rw [hh,Finset.sum_const_zero]

def finiteInnerLinear (u:FiniteSpectrumSpace ι) : FiniteSpectrumSpace ι →L[ℝ] ℂ where
  toFun := fun x=>inner ℂ u x
  map_add' := by intro x y; exact inner_add_right _ _ _
  map_smul' := by intro r x; exact inner_smul_real_right u x r
  cont := by fun_prop

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem finite_field_proper_gaussian (w : ι→ℝ) (hw : ∀ i,0<w i) :
    ProperHilbertGaussian (finiteSpectrumMeasure w) (finiteSpectrumField (ι:=ι)) := by
  refine ⟨finite_field_memLp w,finite_field_centered w hw,?_,finite_field_proper w hw⟩
  constructor
  intro S
  let L : FiniteSpectrumSpace ι →L[ℝ] (S→ℝ) := ContinuousLinearMap.pi (fun i:S =>
    if i.1.2=0 then Complex.reCLM.comp (finiteInnerLinear i.1.1)
    else Complex.imCLM.comp (finiteInnerLinear i.1.1))
  have hG := (finite_field_gaussian w).map L
  convert hG using 1
  funext p i
  change fieldScalarCoord finiteSpectrumField i.1.1 i.1.2 p = _
  by_cases hs : i.1.2=0 <;> simp [fieldScalarCoord,L,hs,finiteInnerLinear]

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem finite_field_eigenvalues (w : ι→ℝ) (hw : ∀ i,0<w i) (i:ι) :
    covariance (finiteSpectrumMeasure w) (finiteSpectrumField (ι:=ι)) (finiteSpectrumBasis i)
      = (w i:ℂ) • finiteSpectrumBasis i := by
  let b := finiteSpectrumBasis (ι:=ι)
  apply b.repr.injective
  ext j
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    covariance_weak_form (finite_field_memLp w),inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]
  change (∫ p:FiniteSpectrumSample ι,inner ℂ (finiteSpectrumBasis j) (finiteSpectrumField p)*
      inner ℂ (finiteSpectrumField p) (finiteSpectrumBasis i) ∂finiteSpectrumMeasure w) = _
  simp_rw [← inner_conj_symm (finiteSpectrumField _) (finiteSpectrumBasis i),finite_field_basis_coord]
  rw [finite_amplitude_conj_covariance w hw j i]
  by_cases hj : j=i
  · subst j
    simp
  · simp [hj]

theorem finite_spectrum_power_eq {w : ι→ℝ} (hw : ∀ i,0<w i) (m : ℕ) :
    (∑' i:PositiveMode w,(w i)^m)=∑ i,w i^m := by
  have h : ({i:ι|0<w i}:Set ι).indicator (fun i=>w i^m) = fun i=>w i^m := by
    funext i
    exact Set.indicator_of_mem (hw i) _
  calc
    _ = ∑' i:ι,({i|0<w i}:Set ι).indicator (fun i=>w i^m) i := tsum_subtype {i|0<w i} (fun i=>w i^m)
    _ = _ := by rw [h,tsum_fintype]

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem finite_spectrum_actual_cumulant (w : ι→ℝ) (hw : ∀ i,0<w i) (m : ℕ) (hm : 0<m) :
    iteratedDeriv m (cgf (fun p:FiniteSpectrumSample ι=>‖finiteSpectrumField p‖^2)
      (finiteSpectrumMeasure w)) 0 =
      ((m-1).factorial:ℝ)*(∑ i,w i^m) := by
  rw [eigen_actual_cumulants finiteSpectrumBasis (finite_field_proper_gaussian w hw) w
    (finite_field_eigenvalues w hw) m hm,finite_spectrum_power_eq hw]

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem finite_spectrum_actual_mean_variance (w : ι→ℝ) (hw : ∀ i,0<w i) :
    meanEnergy (finiteSpectrumMeasure w) (finiteSpectrumField (ι:=ι)) = ∑ i,w i ∧
    Var[fun p:FiniteSpectrumSample ι=>‖finiteSpectrumField p‖^2;finiteSpectrumMeasure w] = ∑ i,w i^2 := by
  obtain ⟨_,hmean⟩ := eigen_positive_mode_trace finiteSpectrumBasis
    (finite_field_proper_gaussian w hw) w (finite_field_eigenvalues w hw)
  have h1 := finite_spectrum_power_eq hw 1
  simp only [pow_one] at h1
  refine ⟨hmean.symm.trans h1,?_⟩
  rw [(eigen_energy_mean_variance finiteSpectrumBasis (finite_field_proper_gaussian w hw) w
    (finite_field_eigenvalues w hw)).2.2,finite_spectrum_power_eq hw]


def equalSpectrum33 (_ : Fin 2) : ℝ := 3
def unequalSpectrum411 (i : Fin 3) : ℝ := if i=0 then 4 else 1

theorem spectrum33_positive (i : Fin 2) : 0<equalSpectrum33 i := by norm_num [equalSpectrum33]
theorem spectrum411_positive (i : Fin 3) : 0<unequalSpectrum411 i := by unfold unequalSpectrum411; split <;> norm_num

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem spectrum33_411_powers :
    (∑ i:Fin 2, equalSpectrum33 i)=6 ∧
    (∑ j:Fin 3, unequalSpectrum411 j)=6 ∧
    (∑ i:Fin 2, equalSpectrum33 i^2)=18 ∧
    (∑ j:Fin 3, unequalSpectrum411 j^2)=18 ∧
    (∑ i:Fin 2, equalSpectrum33 i^3)=54 ∧
    (∑ j:Fin 3, unequalSpectrum411 j^3)=66 := by
  norm_num [Fin.sum_univ_succ,equalSpectrum33,unequalSpectrum411]

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem spectrum33_411_effective_counts :
    (∑ i:Fin 2,equalSpectrum33 i)^2/(∑ i:Fin 2,equalSpectrum33 i^2)=2 ∧
    (∑ j:Fin 3,unequalSpectrum411 j)^2/(∑ j:Fin 3,unequalSpectrum411 j^2)=2 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := spectrum33_411_powers
  rw [h1,h2,h3,h4]
  norm_num

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem spectrum33_411_actual_mean_variance :
    meanEnergy (finiteSpectrumMeasure equalSpectrum33) (finiteSpectrumField (ι:=Fin 2))=6 ∧
    meanEnergy (finiteSpectrumMeasure unequalSpectrum411) (finiteSpectrumField (ι:=Fin 3))=6 ∧
    Var[fun p:FiniteSpectrumSample (Fin 2)=>‖finiteSpectrumField p‖^2;finiteSpectrumMeasure equalSpectrum33]=18 ∧
    Var[fun p:FiniteSpectrumSample (Fin 3)=>‖finiteSpectrumField p‖^2;finiteSpectrumMeasure unequalSpectrum411]=18 := by
  obtain ⟨h1,h2,h3,h4,_,_⟩ := spectrum33_411_powers
  obtain ⟨hA,hV⟩ := finite_spectrum_actual_mean_variance equalSpectrum33 spectrum33_positive
  obtain ⟨hB,hW⟩ := finite_spectrum_actual_mean_variance unequalSpectrum411 spectrum411_positive
  exact ⟨hA.trans h1,hB.trans h2,hV.trans h3,hW.trans h4⟩

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem spectrum33_411_actual_third_cumulants :
    iteratedDeriv 3 (cgf (fun p:FiniteSpectrumSample (Fin 2)=>‖finiteSpectrumField p‖^2)
      (finiteSpectrumMeasure equalSpectrum33)) 0=108 ∧
    iteratedDeriv 3 (cgf (fun p:FiniteSpectrumSample (Fin 3)=>‖finiteSpectrumField p‖^2)
      (finiteSpectrumMeasure unequalSpectrum411)) 0=132 := by
  obtain ⟨_,_,_,_,h5,h6⟩ := spectrum33_411_powers
  rw [finite_spectrum_actual_cumulant equalSpectrum33 spectrum33_positive 3 (by decide),
    finite_spectrum_actual_cumulant unequalSpectrum411 spectrum411_positive 3 (by decide),h5,h6]
  norm_num

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem spectrum33_411_actual_positive_counts :
    Nat.card (PositiveMode equalSpectrum33)=2 ∧ Nat.card (PositiveMode unequalSpectrum411)=3 := by
  let e : PositiveMode equalSpectrum33 ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun i=>⟨i,spectrum33_positive i⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  let f : PositiveMode unequalSpectrum411 ≃ Fin 3 :=
    { toFun := Subtype.val
      invFun := fun i=>⟨i,spectrum411_positive i⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  rw [Nat.card_congr e,Nat.card_congr f]
  simp

/-- Math Workspace anchor: h-5f88f56f8e2fbeae。真实有限 Gaussian 谱与能量例题13.3。 -/
theorem spectrum33_411_distinct_actual_distributions :
    Measure.map (fun p:FiniteSpectrumSample (Fin 2)=>‖finiteSpectrumField p‖^2)
      (finiteSpectrumMeasure equalSpectrum33) ≠
    Measure.map (fun p:FiniteSpectrumSample (Fin 3)=>‖finiteSpectrumField p‖^2)
      (finiteSpectrumMeasure unequalSpectrum411) := by
  intro h
  have he := equal_energy_distributions_cgf
    (finite_field_memLp equalSpectrum33) (finite_field_memLp unequalSpectrum411) h
  obtain ⟨hA,hB⟩ := spectrum33_411_actual_third_cumulants
  rw [he,hB] at hA
  norm_num at hA

end MathLibrary.OpticalCoherence

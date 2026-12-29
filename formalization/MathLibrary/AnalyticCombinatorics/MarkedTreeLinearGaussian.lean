import MathLibrary.AnalyticCombinatorics.ConditionalPoissonFourier

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology Matrix InnerProductSpace
noncomputable section

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
def markLinearVector (J : Finset ℕ) (t : ℕ→ℝ) : EuclideanSpace ℝ (↥J) :=
  WithLp.toLp 2 (fun r : ↥J=>t r)

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
def markLinearMap (J : Finset ℕ) (t : ℕ→ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (↥J)) :=
  InnerProductSpace.toDualMap ℝ _ (markLinearVector J t)

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
def markedLinearTreeProbability (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  (markedTreeProbability J n).map (markLinearMap J t).continuous.measurable.aemeasurable

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
def realGaussianProbability (m v : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal m v.toNNReal,by infer_instance⟩

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem markLinearVector_apply (J : Finset ℕ) (t : ℕ→ℝ) (r : ↥J) :
    (markLinearVector J t).ofLp r=t r := rfl

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem markLinearSigma_eq (J : Finset ℕ) (t : ℕ→ℝ) :
    oneBoxMarkSigma J (extendMarkVector J (markLinearVector J t).ofLp)=oneBoxMarkSigma J t := by
  simp only [oneBoxMarkSigma,oneBoxMarkQ,oneBoxMarkSecond,oneBoxMarkMean,oneBoxMarkLinearCov]
  have h (r : ℕ) (hr : r∈J) : extendMarkVector J (markLinearVector J t).ofLp r=t r := by
    simp [extendMarkVector,hr,markLinearVector]
  have h1 : (∑ r∈J,boxPoissonMass r*extendMarkVector J (markLinearVector J t).ofLp r)=
      ∑ r∈J,boxPoissonMass r*t r :=
    sum_congr rfl (fun r hr=>by rw [h r hr])
  have h2 : (∑ r∈J,boxPoissonMass r*(extendMarkVector J (markLinearVector J t).ofLp r)^2)=
      ∑ r∈J,boxPoissonMass r*(t r)^2 :=
    sum_congr rfl (fun r hr=>by rw [h r hr])
  have h3 : (∑ r∈J,boxPoissonMass r*extendMarkVector J (markLinearVector J t).ofLp r*((r:ℝ)-1))=
      ∑ r∈J,boxPoissonMass r*t r*((r:ℝ)-1) :=
    sum_congr rfl (fun r hr=>by rw [h r hr])
  rw [h1,h2,h3]

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem markLinearMap_gaussian (J : Finset ℕ) (t : ℕ→ℝ) :
    (centeredMarkGaussian J).map (markLinearMap J t).continuous.measurable.aemeasurable =
      realGaussianProbability 0 (oneBoxMarkSigma J t) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := multivariateGaussian 0 (markSigmaMatrix J)
  let L := markLinearMap J t
  let u := markLinearVector J t
  change μ.map L=gaussianReal 0 (oneBoxMarkSigma J t).toNNReal
  rw [IsGaussian.map_eq_gaussianReal L]
  have hmean : (∫ x, L x ∂μ)=0 := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id L]
    dsimp [μ]
    rw [integral_id_multivariateGaussian,L.map_zero]
  have hvar : variance L μ=oneBoxMarkSigma J t := by
    change variance (fun x=>⟪u,x⟫_ℝ) μ=_
    rw [←covarianceBilin_self (IsGaussian.memLp_id μ 2 (by norm_num)),covarianceBilin_multivariateGaussian
      (markSigmaMatrix_posDef J).posSemidef,markSigmaMatrix_quadratic,markLinearSigma_eq]
  rw [hmean,hvar]

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem markedLinearTree_gaussian_limit (J : Finset ℕ) (t : ℕ→ℝ) :
    Tendsto (markedLinearTreeProbability J t) atTop
      (𝓝 (realGaussianProbability 0 (oneBoxMarkSigma J t))) := by
  rw [←markLinearMap_gaussian]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (markedTreeProbability J) (centeredMarkGaussian J) (markedTree_joint_gaussian_limit J)
    (markLinearMap J t).continuous

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem markLinearMap_occupancy_exact (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) (a : Fin n→ℕ) :
    markLinearMap J t (normalizedOccupancyMark J n a)=
      (∑ r∈J,t r*((occupancyMarkCount n a r:ℝ)-(n:ℝ)*boxPoissonMass r))/Real.sqrt n := by
  rw [markLinearMap,InnerProductSpace.toDualMap_apply_apply,PiLp.inner_apply]
  simp only [markLinearVector_apply,normalizedOccupancyMark,PiLp.toLp_apply]
  rw [sum_div,←sum_attach J]
  apply sum_congr rfl
  intro r _
  change (((occupancyMarkCount n a r:ℝ)-(n:ℝ)*boxPoissonMass r)/Real.sqrt n)*t r = _
  ring

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem markedLinearTreeProbability_is_actual (J : Finset ℕ) (t : ℕ→ℝ) (n : ℕ) :
    (markedLinearTreeProbability J t n : Measure ℝ)=
      ((jointTreePMF n n).toMeasure).map (fun a=>
        (∑ r∈J,t r*((occupancyMarkCount n a r:ℝ)-(n:ℝ)*boxPoissonMass r))/Real.sqrt n) := by
  change (((jointTreePMF n n).toMeasure).map (normalizedOccupancyMark J n)).map (markLinearMap J t)=_
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  congr 1
  funext a
  exact markLinearMap_occupancy_exact J t n a

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
def baseMarkP : ℝ := Real.exp (-1)

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem boxPoisson_mass_012 :
    boxPoissonMass 0=baseMarkP ∧ boxPoissonMass 1=baseMarkP ∧ boxPoissonMass 2=baseMarkP/2 := by
  norm_num [boxPoissonMass_formula,baseMarkP]

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem markSigma_01_entries :
    oneBoxSigmaEntry 0 0=baseMarkP-2*baseMarkP^2 ∧
    oneBoxSigmaEntry 1 1=baseMarkP-baseMarkP^2 ∧
    oneBoxSigmaEntry 0 1= -baseMarkP^2 ∧
    oneBoxSigmaEntry 1 0= -baseMarkP^2 := by
  have ⟨h0,h1,_⟩ := boxPoisson_mass_012
  simp only [oneBoxSigmaEntry,oneBoxQEntry,oneBoxVEntry,h0,h1]
  norm_num
  constructor <;> try ring

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
def leafDegreeTwoMarks : Finset ℕ := {0,1}

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
def leafDegreeTwoContrast (r : ℕ) : ℝ := if r=0 then 1 else -1

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem leafDegreeTwoContrast_covariance :
    oneBoxMarkSigma leafDegreeTwoMarks leafDegreeTwoContrast=2*baseMarkP-baseMarkP^2 := by
  have ⟨h0,h1,_⟩ := boxPoisson_mass_012
  simp [oneBoxMarkSigma,oneBoxMarkQ,oneBoxMarkSecond,oneBoxMarkMean,oneBoxMarkLinearCov,
    leafDegreeTwoMarks,leafDegreeTwoContrast,h0,h1]
  ring

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
def leafDegreeTwoContrastProbability (n : ℕ) : ProbabilityMeasure ℝ :=
  (⟨((jointTreePMF n n).toMeasure).map (fun a=>
      ((occupancyMarkCount n a 0:ℝ)-occupancyMarkCount n a 1)/Real.sqrt n),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩ : ProbabilityMeasure ℝ)

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem leafDegreeTwoContrastProbability_eq (n : ℕ) :
    leafDegreeTwoContrastProbability n=
    markedLinearTreeProbability leafDegreeTwoMarks leafDegreeTwoContrast n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [markedLinearTreeProbability_is_actual]
  change ((jointTreePMF n n).toMeasure).map _=((jointTreePMF n n).toMeasure).map _
  congr 1
  funext a
  have ⟨h0,h1,_⟩ := boxPoisson_mass_012
  simp [leafDegreeTwoMarks,leafDegreeTwoContrast,h0,h1]

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem leafDegreeTwoContrast_limit :
    Tendsto leafDegreeTwoContrastProbability atTop (𝓝 (realGaussianProbability 0
      (2*baseMarkP-baseMarkP^2))) := by
  simp_rw [funext leafDegreeTwoContrastProbability_eq]
  rw [←leafDegreeTwoContrast_covariance]
  exact markedLinearTree_gaussian_limit leafDegreeTwoMarks leafDegreeTwoContrast

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem leafDegreeTwoContrast_mean_scaled_zero :
    Tendsto (fun n : ℕ=>(markedTypeMean n 0-markedTypeMean n 1)/Real.sqrt n) atTop (𝓝 0) := by
  have h := (markedTypeMean_scaled_error_limit 1).sub (markedTypeMean_scaled_error_limit 0)
  simp only [sub_self] at h
  apply h.congr
  intro n
  have ⟨h0,h1,_⟩ := boxPoisson_mass_012
  rw [h0,h1]
  ring

/-- Math Workspace anchor: h-272c7846a451a9dd -/
def leafDoubleDegreeThreeMarks : Finset ℕ := {0,2}

/-- Math Workspace anchor: h-272c7846a451a9dd -/
def leafDoubleDegreeThreeWeight (r : ℕ) : ℝ := if r=0 then 1 else 2

/-- Math Workspace anchor: h-272c7846a451a9dd -/
theorem leafDoubleDegreeThree_single_box :
    oneBoxMarkMean leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight=2*baseMarkP ∧
    oneBoxMarkSecond leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight=3*baseMarkP ∧
    oneBoxMarkLinearCov leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight=0 := by
  have ⟨h0,_,h2⟩ := boxPoisson_mass_012
  simp [oneBoxMarkMean,oneBoxMarkSecond,oneBoxMarkLinearCov,
    leafDoubleDegreeThreeMarks,leafDoubleDegreeThreeWeight,h0,h2]
  constructor
  · ring
  constructor <;> ring

/-- Math Workspace anchor: h-272c7846a451a9dd -/
theorem leafDoubleDegreeThree_preserved_variance :
    oneBoxMarkSigma leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight =
        oneBoxMarkQ leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight ∧
    oneBoxMarkSigma leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight =
        3*baseMarkP-4*baseMarkP^2 := by
  have ⟨hmean,hsecond,hcov⟩ := leafDoubleDegreeThree_single_box
  unfold oneBoxMarkSigma oneBoxMarkQ
  rw [hmean,hsecond,hcov]
  constructor <;> ring

/-- Math Workspace anchor: h-272c7846a451a9dd -/
def leafDoubleDegreeThreeProbability (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((jointTreePMF n n).toMeasure).map (fun a=>
      ((occupancyMarkCount n a 0:ℝ)+2*occupancyMarkCount n a 2-2*(n:ℝ)*baseMarkP)/Real.sqrt n),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- Math Workspace anchor: h-272c7846a451a9dd -/
theorem leafDoubleDegreeThreeProbability_eq (n : ℕ) :
    leafDoubleDegreeThreeProbability n=
    markedLinearTreeProbability leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [markedLinearTreeProbability_is_actual]
  change ((jointTreePMF n n).toMeasure).map _=((jointTreePMF n n).toMeasure).map _
  congr 1
  funext a
  have ⟨h0,_,h2⟩ := boxPoisson_mass_012
  simp [leafDoubleDegreeThreeMarks,leafDoubleDegreeThreeWeight,h0,h2]
  ring

/-- Math Workspace anchor: h-272c7846a451a9dd -/
theorem leafDoubleDegreeThree_limit :
    Tendsto leafDoubleDegreeThreeProbability atTop (𝓝 (realGaussianProbability 0
      (3*baseMarkP-4*baseMarkP^2))) := by
  simp_rw [funext leafDoubleDegreeThreeProbability_eq]
  rw [←leafDoubleDegreeThree_preserved_variance.2]
  exact markedLinearTree_gaussian_limit leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight

/-- Math Workspace anchor: h-110d760ae0699ab8 -/
theorem leafDegreeTwo_Q_v_entries :
    oneBoxQEntry 0 0=baseMarkP-baseMarkP^2 ∧
    oneBoxQEntry 1 1=baseMarkP-baseMarkP^2 ∧
    oneBoxQEntry 0 1= -baseMarkP^2 ∧
    oneBoxQEntry 1 0= -baseMarkP^2 ∧
    oneBoxVEntry 0= -baseMarkP ∧ oneBoxVEntry 1=0 := by
  have ⟨h0,h1,_⟩ := boxPoisson_mass_012
  simp only [oneBoxQEntry,oneBoxVEntry,h0,h1]
  norm_num
  ring

/-- Math Workspace anchor: h-272c7846a451a9dd -/
theorem oneBoxMark_actual_expectation (J : Finset ℕ) (t : ℕ→ℝ) :
    (∫ k,oneBoxMark J t k ∂poissonMeasure 1)=oneBoxMarkMean J t :=
  (boxPoisson_integral_of_summable (oneBoxMark_weight_summable J t)).trans (oneBoxMark_mean J t)

/-- Math Workspace anchor: h-272c7846a451a9dd -/
theorem oneBoxMark_actual_second (J : Finset ℕ) (t : ℕ→ℝ) :
    (∫ k,(oneBoxMark J t k)^2 ∂poissonMeasure 1)=oneBoxMarkSecond J t :=
  (boxPoisson_integral_of_summable (oneBoxMark_second_summable J t)).trans (oneBoxMark_second J t)

/-- Math Workspace anchor: h-272c7846a451a9dd -/
theorem oneBoxMark_actual_variance (J : Finset ℕ) (t : ℕ→ℝ) :
    variance (oneBoxMark J t) (poissonMeasure 1)=oneBoxMarkQ J t := by
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    (boxPoisson_integrable_of_summable (oneBoxMark_second_summable J t)))]
  simp only [Pi.pow_apply,oneBoxMark_actual_second,oneBoxMark_actual_expectation,oneBoxMarkQ]

/-- Math Workspace anchor: h-272c7846a451a9dd -/
theorem leafDoubleDegreeThree_mark_is_indicators (k : ℕ) :
    oneBoxMark leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight k =
      (if k=0 then 1 else 0)+2*(if k=2 then 1 else 0) := by
  unfold oneBoxMark leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight
  by_cases h0 : k=0
  · simp [h0]
  · by_cases h2 : k=2 <;> simp [h0,h2]

/-- The single actual independent Poisson box has this mean, second moment and variance. Math Workspace anchor: h-272c7846a451a9dd -/
theorem leafDoubleDegreeThree_actual_PoissonBox :
    (∫ k,(if k=0 then (1:ℝ) else 0)+2*(if k=2 then 1 else 0) ∂poissonMeasure 1)=2*baseMarkP ∧
    (∫ k,((if k=0 then (1:ℝ) else 0)+2*(if k=2 then 1 else 0))^2 ∂poissonMeasure 1)=3*baseMarkP ∧
    variance (fun k=> (if k=0 then (1:ℝ) else 0)+2*(if k=2 then 1 else 0)) (poissonMeasure 1)=
      3*baseMarkP-4*baseMarkP^2 := by
  have he := funext leafDoubleDegreeThree_mark_is_indicators
  have hm := oneBoxMark_actual_expectation leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight
  have hs := oneBoxMark_actual_second leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight
  have hv := oneBoxMark_actual_variance leafDoubleDegreeThreeMarks leafDoubleDegreeThreeWeight
  have ⟨h1,h2,_⟩ := leafDoubleDegreeThree_single_box
  rw [he,h1] at hm
  rw [he,h2] at hs
  rw [he,←leafDoubleDegreeThree_preserved_variance.1,leafDoubleDegreeThree_preserved_variance.2] at hv
  exact ⟨hm,hs,hv⟩

end
end MathLibrary.AnalyticCombinatorics

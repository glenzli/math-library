import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.SpectralOptimum.SpectralGaussian

/-!
# Backward Gaussian realization from independent error and reproduction vectors
-/

open scoped BigOperators ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Matrix Set
open MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

private def pairCoordinates (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] (n : ℕ) :
    ((Fin n → α) × (Fin n → β)) ≃ᵐ (Fin n → α × β) where
  toFun w i := (w.1 i,w.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv x := funext fun i => Prod.eta (x i)
  measurable_toFun := by
    change Measurable (fun w : (Fin n → α) × (Fin n → β) => fun i => (w.1 i,w.2 i))
    fun_prop
  measurable_invFun := by fun_prop

private theorem coordinateCoupling_zip {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (P : Fin n → Measure (α × β)) [∀ i, IsProbabilityMeasure (P i)] :
    (coordinateCoupling n P).map (pairCoordinates α β n) = Measure.pi P := by
  induction n with
  | zero =>
    rw [coordinateCoupling,Measure.map_dirac' (pairCoordinates α β 0).measurable,
      Measure.pi_of_empty]
    congr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [coordinateCoupling,combineCouplings,
      Measure.map_map (pairCoordinates α β (n+1)).measurable (MeasurableEquiv.measurable _),
      Measure.map_map ((pairCoordinates α β (n+1)).measurable.comp (MeasurableEquiv.measurable _))
        (MeasurableEquiv.measurable _)]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α × β) 0).symm
    trans ((P 0).prod (coordinateCoupling n (fun i => P i.succ))).map
      (e ∘ Prod.map id (pairCoordinates α β n))
    · congr 1
      funext w i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [← Measure.map_map e.measurable (measurable_id.prodMap (pairCoordinates α β n).measurable),
      ← Measure.map_prod_map _ _ measurable_id (pairCoordinates α β n).measurable,
      Measure.map_id,ih,← pi_split_first P]
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α × β) 0).map_symm_map

private theorem combineCouplings_product {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (A : Measure α) (B : Measure β) (C : Measure γ) (D : Measure δ)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] [IsProbabilityMeasure C] [IsProbabilityMeasure D] :
    combineCouplings (A.prod B) (C.prod D) = (A.prod C).prod (B.prod D) := by
  refine (Measure.prod_eq_generateFrom generateFrom_prod generateFrom_prod
      isPiSystem_prod isPiSystem_prod
      (A.toFiniteSpanningSetsIn.prod C.toFiniteSpanningSetsIn)
      (B.toFiniteSpanningSetsIn.prod D.toFiniteSpanningSetsIn) ?_).symm
  rintro _ ⟨s,hs,t,ht,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩
  rw [combineCouplings,Measure.map_apply (MeasurableEquiv.measurable _) ((hs.prod ht).prod (hu.prod hv))]
  have h : (fun w : (α × β) × (γ × δ) => ((w.1.1,w.2.1),(w.1.2,w.2.2))) ⁻¹'
      ((s ×ˢ t) ×ˢ (u ×ˢ v)) = (s ×ˢ u) ×ˢ (t ×ˢ v) := by
    ext w
    simp only [mem_preimage,mem_prod]
    tauto
  change ((A.prod B).prod (C.prod D))
    ((fun w : (α × β) × (γ × δ) => ((w.1.1,w.2.1),(w.1.2,w.2.2))) ⁻¹'
      ((s ×ˢ t) ×ˢ (u ×ˢ v))) = _
  rw [h]
  simp only [Measure.prod_prod]
  ac_rfl

private theorem coordinateCoupling_product {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (n : ℕ) (A : Fin n → Measure α) (B : Fin n → Measure β)
    [∀ i, IsProbabilityMeasure (A i)] [∀ i, IsProbabilityMeasure (B i)] :
    coordinateCoupling n (fun i => (A i).prod (B i)) = (Measure.pi A).prod (Measure.pi B) := by
  induction n with
  | zero =>
    rw [coordinateCoupling,Measure.pi_of_empty,Measure.pi_of_empty,Measure.dirac_prod_dirac]
    congr
  | succ n ih =>
    rw [coordinateCoupling,ih,combineCouplings_product]
    let eA := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) 0).symm
    let eB := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => β) 0).symm
    change (((A 0).prod (Measure.pi fun i : Fin n => A i.succ)).prod
      ((B 0).prod (Measure.pi fun i : Fin n => B i.succ))).map (Prod.map eA eB) = _
    rw [← Measure.map_prod_map _ _ eA.measurable eB.measurable,← pi_split_first A,← pi_split_first B]
    have hA : ((Measure.pi A).map eA.symm).map eA = Measure.pi A := eA.map_map_symm
    have hB : ((Measure.pi B).map eB.symm).map eB = Measure.pi B := eB.map_map_symm
    change ((Measure.pi A).map eA.symm |>.map eA).prod ((Measure.pi B).map eB.symm |>.map eB) = _
    rw [hA,hB]

def vectorResidualShear (n : ℕ) : (RealVector n × RealVector n) ≃ᵐ (RealVector n × RealVector n) where
  toFun w := (w.1+w.2,w.2)
  invFun w := (w.1-w.2,w.2)
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp
  measurable_toFun := by fun_prop
  measurable_invFun := by fun_prop

private theorem waterTestCoordinate_as_product (v θ : ℝ≥0) :
    waterTestCoordinate v θ =
      ((gaussianReal 0 (min v θ)).prod (gaussianReal 0 (v - min v θ))).map residualShear := by
  by_cases h : θ < v
  · simp [waterTestCoordinate,h,min_eq_right h.le,gaussianBackwardJoint,gaussianResidualReference]
  · simp only [waterTestCoordinate,h,if_false,min_eq_left (le_of_not_gt h),tsub_self,gaussianReal_zero_var]
    unfold constantReproduction
    rw [Measure.prod_dirac,Measure.map_map residualShear.measurable (by fun_prop)]
    change (gaussianReal 0 v).map (fun x => (x,0)) = (gaussianReal 0 v).map (fun x => (x+0,0))
    simp

theorem waterTestJoint_as_product {n : ℕ} (v : Fin n → ℝ≥0) (θ : ℝ≥0) :
    waterTestJoint v θ =
      ((independentGaussian (fun i => min (v i) θ)).prod
        (independentGaussian (fun i => v i - min (v i) θ))).map (vectorResidualShear n) := by
  let P i := (gaussianReal 0 (min (v i) θ)).prod (gaussianReal 0 (v i - min (v i) θ))
  let z := pairCoordinates ℝ ℝ n
  apply z.map_measurableEquiv_injective
  rw [waterTestJoint,coordinateCoupling_zip,independentGaussian,independentGaussian,
    ← coordinateCoupling_product,Measure.map_map z.measurable (vectorResidualShear n).measurable]
  change _ = (coordinateCoupling n P).map (z ∘ vectorResidualShear n)
  have h : (z ∘ vectorResidualShear n) =
      (fun X : Fin n → ℝ × ℝ => fun i => residualShear (X i)) ∘ z := rfl
  have hm : Measurable (fun X : Fin n → ℝ × ℝ => fun i => residualShear (X i)) :=
    measurable_pi_lambda _ fun i => residualShear.measurable.comp (measurable_pi_apply i)
  rw [h,← Measure.map_map hm z.measurable,
    coordinateCoupling_zip,Measure.pi_map_pi (fun i => residualShear.measurable.aemeasurable)]
  congr 1
  funext i
  exact waterTestCoordinate_as_product _ _

theorem orthogonalCoordinates_add {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) (x y : RealVector n) :
    orthogonalCoordinates b (x+y) = orthogonalCoordinates b x + orthogonalCoordinates b y := by
  change basisCoordinates b (WithLp.toLp 2 (x+y)) =
    basisCoordinates b (WithLp.toLp 2 x) + basisCoordinates b (WithLp.toLp 2 y)
  exact map_add _ _ _

def gaussianBackwardVector {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) : VectorJoint n :=
  ((gaussianVectorLaw B).prod (gaussianVectorLaw A)).map (vectorResidualShear n)

instance gaussianBackwardVector_probability {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (gaussianBackwardVector B A) := by
  exact ((gaussianVectorLaw B).prod (gaussianVectorLaw A)).isProbabilityMeasure_map
    (vectorResidualShear n).measurable.aemeasurable

theorem gaussianBackwardVector_independent {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) :
    (gaussianBackwardVector B A).map (vectorResidualShear n).symm =
      (gaussianVectorLaw B).prod (gaussianVectorLaw A) :=
  (vectorResidualShear n).map_symm_map

theorem gaussianBackwardVector_rotated {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) (hA : A.PosSemidef)
    (b : OrthonormalBasis (Fin n) ℝ (GaussianSpace n)) (v : Fin n → ℝ≥0) (θ : ℝ≥0)
    (hNoise : ∀ i, B *ᵥ ⇑(b i) = ((min (v i) θ : ℝ≥0):ℝ) • ⇑(b i))
    (hOutput : ∀ i, A *ᵥ ⇑(b i) = ((v i - min (v i) θ : ℝ≥0):ℝ) • ⇑(b i)) :
    (gaussianBackwardVector B A).map ((orthogonalCoordinates b).prodCongr (orthogonalCoordinates b)) =
      waterTestJoint v θ := by
  let e := orthogonalCoordinates b
  let E := e.prodCongr e
  have hComm : E ∘ vectorResidualShear n = vectorResidualShear n ∘ E := by
    funext w
    exact Prod.ext (orthogonalCoordinates_add b w.1 w.2) rfl
  rw [gaussianBackwardVector,Measure.map_map E.measurable (vectorResidualShear n).measurable]
  change _ = waterTestJoint v θ
  rw [hComm,← Measure.map_map (vectorResidualShear n).measurable E.measurable]
  change (((gaussianVectorLaw B).prod (gaussianVectorLaw A)).map (Prod.map e e)).map _ = _
  rw [← Measure.map_prod_map _ _ e.measurable e.measurable,
    gaussianVectorLaw_diagonalize_of_basis hB b _ hNoise,
    gaussianVectorLaw_diagonalize_of_basis hA b _ hOutput,
    waterTestJoint_as_product]

/-- A Gaussian joint law actually attains the optimum, and each rotated coordinate has
the stated capped distortion. In those coordinates its backward residual and output
have the product of centered Gaussian laws with the prescribed variances. -/
theorem gaussianVector_attains_reverseWaterFilling {n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (D : ℝ≥0)
    (hD : (D:ℝ) ∈ Ioo 0 K.trace) :
    let v := eigenVariances hK
    let t := Real.toNNReal (waterLevel (fun i => (v i:ℝ)) D)
    let e := orthogonalCoordinates hK.1.eigenvectorBasis
    let E := e.prodCongr e
    ∃ μ : VectorJoint n, IsProbabilityMeasure μ ∧ μ.fst = gaussianVectorLaw K ∧
      vectorSquareDistortion μ = (D:ℝ≥0∞) ∧
      jointInformation μ = vectorRateDistortion (gaussianVectorLaw K) (D:ℝ≥0∞) ∧
      (∀ i, squareDistortion (componentCoupling (μ.map E) i) = ((min (v i) t : ℝ≥0):ℝ≥0∞)) ∧
      ((μ.map E).map (vectorResidualShear n).symm =
        (independentGaussian (fun i => min (v i) t)).prod
          (independentGaussian (fun i => v i - min (v i) t))) := by
  dsimp only
  let v := eigenVariances hK
  let t := waterLevel (fun i => (v i:ℝ)) D
  let θ := Real.toNNReal t
  let b := hK.1.eigenvectorBasis
  let e := orthogonalCoordinates b
  let E := e.prodCongr e
  let ν := waterTestJoint v θ
  let μ := ν.map E.symm
  have heig : K.trace = totalVariance (fun i => (v i:ℝ)) :=
    hK.1.trace_eq_sum_eigenvalues
  have hDb : (D:ℝ) ∈ Ioo 0 (totalVariance (fun i => (v i:ℝ))) := heig ▸ hD
  obtain ⟨ht,hfill⟩ := waterLevel_spec (fun i => (v i:ℝ)) (fun i => NNReal.coe_nonneg (v i)) hDb
  have hcast : (θ:ℝ) = t := Real.coe_toNNReal _ ht.le
  have hθ : 0 < θ := NNReal.coe_pos.mp (hcast.symm ▸ ht)
  have hsum : ∑ i, min (v i) θ = D := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum,NNReal.coe_min,hcast]
    exact hfill
  have hrot : μ.map E = ν := E.map_map_symm
  letI : IsProbabilityMeasure μ := ν.isProbabilityMeasure_map E.symm.measurable.aemeasurable
  refine ⟨μ,inferInstance,?_,?_,?_,?_,?_⟩
  · apply e.map_measurableEquiv_injective
    rw [gaussianVectorLaw_diagonalize hK,← waterTestJoint_input v θ]
    change μ.fst.map e = ν.fst
    rw [← hrot]
    change (μ.map Prod.fst).map e = (μ.map E).map Prod.fst
    rw [Measure.map_map e.measurable measurable_fst,Measure.map_map measurable_fst E.measurable]
    rfl
  · have hd : vectorSquareDistortion (μ.map E) = vectorSquareDistortion μ := by
      rw [vectorSquareDistortion,vectorSquareDistortion,lintegral_map_equiv _ E]
      exact lintegral_congr fun w => congrArg ENNReal.ofReal (orthogonalCoordinates_squareLoss b w.1 w.2)
    rw [← hd,hrot,waterTestJoint_distortion,hsum]
  · have hi := jointInformation_coordinate_map μ e e
    change jointInformation (μ.map E) = jointInformation μ at hi
    rw [← hi,hrot,waterTestJoint_information _ _ hθ,hcast,
      gaussianVectorRate_diagonalize_of_basis hK b v hK.1.mulVec_eigenvectorBasis,
      independentGaussian_rateDistortion_interior _ _ hDb]
    rfl
  · change ∀ i, squareDistortion (componentCoupling (μ.map E) i) = ((min (v i) θ : ℝ≥0):ℝ≥0∞)
    intro i
    rw [hrot]
    change squareDistortion (componentCoupling (waterTestJoint v θ) i) = _
    rw [componentCoupling,waterTestJoint,coordinateCoupling_coordinate,waterTestCoordinate_distortion]
  · change (μ.map E).map (vectorResidualShear n).symm = _
    rw [hrot]
    change (waterTestJoint v θ).map (vectorResidualShear n).symm = _
    rw [waterTestJoint_as_product]
    exact (vectorResidualShear n).map_symm_map

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian

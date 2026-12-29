import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.JointInformation.ProductCouplings
import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianOptimum.GaussianOptimum

/-!
# The vector squared-error objective and its coordinate decompositions
-/

open scoped BigOperators ENNReal NNReal MeasureTheory
open Classical MeasureTheory InformationTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

open ScalarGaussian

noncomputable section

abbrev RealVector (n : ℕ) := Fin n → ℝ
abbrev VectorJoint (n : ℕ) := Measure (RealVector n × RealVector n)

def vectorSquareLoss {n : ℕ} (w : RealVector n × RealVector n) : ℝ := ∑ i, (w.1 i - w.2 i)^2

theorem measurable_vectorSquareLoss {n : ℕ} : Measurable (vectorSquareLoss (n := n)) := by
  unfold vectorSquareLoss
  fun_prop

def vectorSquareDistortion {n : ℕ} (μ : VectorJoint n) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (vectorSquareLoss w) ∂μ

def vectorAdmissible {n : ℕ} (P : Measure (RealVector n)) (D : ℝ≥0∞) (μ : VectorJoint n) : Prop :=
  IsProbabilityMeasure μ ∧ μ.fst = P ∧ vectorSquareDistortion μ ≤ D

def vectorRateDistortion {n : ℕ} (P : Measure (RealVector n)) (D : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {r | ∃ μ, vectorAdmissible P D μ ∧ jointInformation μ = r}

theorem vectorRateDistortion_le {n : ℕ} {P : Measure (RealVector n)} {D : ℝ≥0∞}
    {μ : VectorJoint n} (h : vectorAdmissible P D μ) :
    vectorRateDistortion P D ≤ jointInformation μ :=
  sInf_le ⟨μ,h,rfl⟩

theorem le_vectorRateDistortion {n : ℕ} {P : Measure (RealVector n)} {D c : ℝ≥0∞}
    (h : ∀ μ, vectorAdmissible P D μ → c ≤ jointInformation μ) :
    c ≤ vectorRateDistortion P D := by
  apply le_sInf
  rintro z ⟨μ,hμ,rfl⟩
  exact h μ hμ

theorem vectorRateDistortion_antitone {n : ℕ} (P : Measure (RealVector n)) :
    Antitone (vectorRateDistortion P) := by
  intro a b hab
  apply le_vectorRateDistortion
  rintro μ ⟨hP, hsrc, ha⟩
  exact vectorRateDistortion_le ⟨hP,hsrc,ha.trans hab⟩

def componentCoupling {n : ℕ} (μ : VectorJoint n) (i : Fin n) : RealJointLaw :=
  μ.map (fun w => (w.1 i,w.2 i))

instance componentCoupling_probability {n : ℕ} (μ : VectorJoint n) [IsProbabilityMeasure μ] (i : Fin n) :
    IsProbabilityMeasure (componentCoupling μ i) :=
  μ.isProbabilityMeasure_map ((by fun_prop : Measurable (fun w : RealVector n × RealVector n => (w.1 i,w.2 i))).aemeasurable)

theorem inputLaw_componentCoupling {n : ℕ} (μ : VectorJoint n) (i : Fin n) :
    inputLaw (componentCoupling μ i) = μ.fst.map (fun w => w i) := by
  change (μ.map (fun w => (w.1 i,w.2 i))).map Prod.fst = (μ.map Prod.fst).map (fun w => w i)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map (by fun_prop) measurable_fst]
  rfl

theorem outputLaw_componentCoupling {n : ℕ} (μ : VectorJoint n) (i : Fin n) :
    outputLaw (componentCoupling μ i) = μ.snd.map (fun w => w i) := by
  change (μ.map (fun w => (w.1 i,w.2 i))).map Prod.snd = (μ.map Prod.snd).map (fun w => w i)
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_map (by fun_prop) measurable_snd]
  rfl

theorem vectorSquareDistortion_sum {n : ℕ} (μ : VectorJoint n) :
    vectorSquareDistortion μ = ∑ i, squareDistortion (componentCoupling μ i) := by
  rw [vectorSquareDistortion]
  simp only [vectorSquareLoss, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  rw [lintegral_finset_sum _ (fun i _ => by fun_prop)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [squareDistortion,componentCoupling,lintegral_map
    (show Measurable (fun w => ENNReal.ofReal (squareLoss w)) from
      ENNReal.measurable_ofReal.comp measurable_squareLoss) (by fun_prop)]
  rfl

def independentGaussian {n : ℕ} (v : Fin n → ℝ≥0) : Measure (RealVector n) :=
  Measure.pi fun i => gaussianReal 0 (v i)

instance independentGaussian_probability {n : ℕ} (v : Fin n → ℝ≥0) :
    IsProbabilityMeasure (independentGaussian v) := by
  unfold independentGaussian
  infer_instance

theorem componentCoupling_input_gaussian {n : ℕ} (μ : VectorJoint n) (v : Fin n → ℝ≥0)
    (hμ : μ.fst = independentGaussian v) (i : Fin n) :
    inputLaw (componentCoupling μ i) = gaussianReal 0 (v i) := by
  rw [inputLaw_componentCoupling,hμ,independentGaussian,Measure.pi_map_eval]
  simp

theorem independentGaussian_information_lower {n : ℕ} (μ : VectorJoint n) [IsProbabilityMeasure μ]
    (v : Fin n → ℝ≥0) (hμ : μ.fst = independentGaussian v) :
    (∑ i, mutualInformationNats (componentCoupling μ i)) ≤ jointInformation μ := by
  have h := independentSource_information_lower n (fun i => gaussianReal 0 (v i)) μ hμ
    (fun i w => w i) (fun i => measurable_pi_apply i)
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mutualInformationNats,productMarginals,componentCoupling_input_gaussian μ v hμ,
    outputLaw_componentCoupling,componentCoupling]

theorem vectorRateDistortion_coordinate_equiv {n : ℕ} (P : Measure (RealVector n)) (D : ℝ≥0∞)
    (e : RealVector n ≃ᵐ RealVector n)
    (h : ∀ x y, vectorSquareLoss (e x,e y) = vectorSquareLoss (x,y)) :
    vectorRateDistortion (P.map e) D = vectorRateDistortion P D := by
  let E := e.prodCongr e
  have hfst (μ : VectorJoint n) : (μ.map E).fst = μ.fst.map e := by
    change (μ.map E).map Prod.fst = (μ.map Prod.fst).map e
    rw [Measure.map_map measurable_fst E.measurable,Measure.map_map e.measurable measurable_fst]
    rfl
  have hdist (μ : VectorJoint n) : vectorSquareDistortion (μ.map E) = vectorSquareDistortion μ := by
    rw [vectorSquareDistortion,vectorSquareDistortion,lintegral_map_equiv _ E]
    exact lintegral_congr fun w => congrArg ENNReal.ofReal (h w.1 w.2)
  apply le_antisymm
  · apply le_vectorRateDistortion
    rintro μ ⟨hprob,hsrc,hd⟩
    letI : IsProbabilityMeasure μ := hprob
    have ha : vectorAdmissible (P.map e) D (μ.map E) :=
      ⟨μ.isProbabilityMeasure_map E.measurable.aemeasurable, by rw [hfst,hsrc], by rw [hdist]; exact hd⟩
    exact (vectorRateDistortion_le ha).trans (jointInformation_coordinate_map μ e e).le
  · apply le_vectorRateDistortion
    rintro μ ⟨hprob,hsrc,hd⟩
    letI : IsProbabilityMeasure μ := hprob
    let ν := μ.map E.symm
    letI : IsProbabilityMeasure ν := μ.isProbabilityMeasure_map E.symm.measurable.aemeasurable
    have hre : ν.map E = μ := E.map_map_symm
    have hn : vectorAdmissible P D ν := by
      refine ⟨inferInstance,?_,?_⟩
      · have hf := hfst ν
        rw [hre,hsrc] at hf
        exact e.map_measurableEquiv_injective hf.symm
      · rwa [← hdist ν,hre]
    have hi := jointInformation_coordinate_map ν e e
    change jointInformation (ν.map E) = jointInformation ν at hi
    rw [hre] at hi
    exact (vectorRateDistortion_le hn).trans hi.ge

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian

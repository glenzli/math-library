import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.DiagonalOptimum.VectorModel
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.WaterLevel.Allocation

/-!
# Exact squared-error rate distortion for independent Gaussian coordinates
-/

open scoped BigOperators ENNReal NNReal MeasureTheory
open Classical MeasureTheory InformationTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

open ScalarGaussian

noncomputable section

theorem scalar_positive_coordinate_distortion (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (hv : 0 < v) (hp : inputLaw μ = gaussianReal 0 v)
    (hinfo : mutualInformationNats μ ≠ ⊤) : squareDistortion μ ≠ 0 := by
  intro hd
  letI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal hv.ne'
  have h := scalarRateDistortion_le
    (show isAdmissible (gaussianReal 0 v) 0 μ from ⟨inferInstance,hp,hd.le⟩)
  rw [nonatomic_scalarRateDistortion_zero] at h
  exact hinfo (le_antisymm le_top h)

theorem scalar_coordinate_rate_bound (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (v : ℝ≥0) (hp : inputLaw μ = gaussianReal 0 v)
    (hcost : squareDistortion μ ≠ ⊤) (hinfo : mutualInformationNats μ ≠ ⊤) :
    ENNReal.ofReal (max 0 (Real.log ((v:ℝ)/(squareDistortion μ).toReal))/2) ≤
      mutualInformationNats μ := by
  by_cases hv : v = 0
  · simp [hv]
  have hpos : 0 < v := pos_iff_ne_zero.mpr hv
  have hc := scalar_positive_coordinate_distortion μ v hpos hp hinfo
  let d := (squareDistortion μ).toNNReal
  have hd : d ≠ 0 := by
    intro hz
    apply hc
    rw [← ENNReal.coe_toNNReal hcost]
    change (↑d : ℝ≥0∞) = 0
    rw [hz,ENNReal.coe_zero]
  have ha : isAdmissible (gaussianReal 0 v) (d:ℝ≥0∞) μ :=
    ⟨inferInstance,hp,(ENNReal.coe_toNNReal hcost).symm.le⟩
  have hm := scalarRateDistortion_le ha
  change ENNReal.ofReal (max 0 (Real.log ((v:ℝ)/(d:ℝ)))/2) ≤ mutualInformationNats μ
  by_cases hl : d < v
  · rw [gaussianRateDistortion_interior v d (pos_iff_ne_zero.mpr hd) hl] at hm
    have hratio : 1 ≤ (v:ℝ)/(d:ℝ) :=
      (one_le_div (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd))).mpr (NNReal.coe_le_coe.mpr hl.le)
    rwa [max_eq_right (Real.log_nonneg hratio)]
  · have hratio : (v:ℝ)/(d:ℝ) ≤ 1 :=
      (div_le_one (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd))).mpr (NNReal.coe_le_coe.mpr (le_of_not_gt hl))
    rw [max_eq_left (Real.log_nonpos (by positivity) hratio),zero_div,ENNReal.ofReal_zero]
    exact zero_le _

theorem independentGaussian_waterFilling_lower {n : ℕ} [NeZero n]
    (μ : VectorJoint n) [IsProbabilityMeasure μ] (v : Fin n → ℝ≥0) (D : ℝ≥0)
    (hD : (D:ℝ) ∈ Ioo 0 (totalVariance fun i => (v i:ℝ)))
    (hp : μ.fst = independentGaussian v) (hb : vectorSquareDistortion μ ≤ (D:ℝ≥0∞)) :
    ENNReal.ofReal (budgetRate (fun i => (v i:ℝ)) D) ≤ jointInformation μ := by
  by_cases hI : jointInformation μ = ⊤
  · rw [hI]
    exact le_top
  let d (i : Fin n) := (squareDistortion (componentCoupling μ i)).toReal
  let spectrum (i : Fin n) : ℝ := v i
  let θ := waterLevel spectrum D
  have hspectrum (i : Fin n) : 0 ≤ spectrum i := NNReal.coe_nonneg _
  have hθ := waterLevel_spec spectrum hspectrum hD
  have hS := independentGaussian_information_lower μ v hp
  have hIfin (i : Fin n) : mutualInformationNats (componentCoupling μ i) ≠ ⊤ := by
    exact ne_top_of_le_ne_top hI ((Finset.single_le_sum (fun j _ => zero_le _)
      (Finset.mem_univ i)).trans hS)
  have hVfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hb
  have hdfin (i : Fin n) : squareDistortion (componentCoupling μ i) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hVfin ?_
    rw [vectorSquareDistortion_sum]
    exact Finset.single_le_sum (f := fun j => squareDistortion (componentCoupling μ j))
      (fun j _ => zero_le _) (Finset.mem_univ i)
  have hdi (i : Fin n) (hi : 0 < spectrum i) : 0 < d i :=
    ENNReal.toReal_pos (scalar_positive_coordinate_distortion _ (v i) (NNReal.coe_pos.mp hi)
      (componentCoupling_input_gaussian μ v hp i) (hIfin i)) (hdfin i)
  have hbr : (∑ i, d i) ≤ (D:ℝ) := by
    have hh := ENNReal.toReal_mono ENNReal.coe_ne_top hb
    rw [vectorSquareDistortion_sum, ENNReal.toReal_sum (fun i _ => hdfin i), ENNReal.coe_toReal] at hh
    exact hh
  have hl := allocationRate_minimized_by_waterLevel spectrum d θ hspectrum hθ.1
    (fun _ => ENNReal.toReal_nonneg) hdi (hθ.2.symm ▸ hbr)
  have hm : ENNReal.ofReal (allocationRate spectrum d) ≤
      ∑ i, mutualInformationNats (componentCoupling μ i) := by
    rw [allocationRate, ENNReal.ofReal_sum_of_nonneg
      (fun i _ => div_nonneg (le_max_left _ _) (by norm_num))]
    exact Finset.sum_le_sum fun i _ => scalar_coordinate_rate_bound _ _
      (componentCoupling_input_gaussian μ v hp i) (hdfin i) (hIfin i)
  exact (ENNReal.ofReal_le_ofReal hl).trans (hm.trans hS)

def waterTestCoordinate (v θ : ℝ≥0) : RealJointLaw :=
  if θ < v then gaussianBackwardJoint v θ else constantReproduction (gaussianReal 0 v) 0

instance waterTestCoordinate_probability (v θ : ℝ≥0) : IsProbabilityMeasure (waterTestCoordinate v θ) := by
  unfold waterTestCoordinate
  split <;> infer_instance

theorem waterTestCoordinate_input (v θ : ℝ≥0) : inputLaw (waterTestCoordinate v θ) = gaussianReal 0 v := by
  unfold waterTestCoordinate
  split
  next h => exact gaussianBackward_input v θ h.le
  next _ => exact constantReproduction_input _ _

theorem waterTestCoordinate_distortion (v θ : ℝ≥0) :
    squareDistortion (waterTestCoordinate v θ) = ((min v θ : ℝ≥0):ℝ≥0∞) := by
  unfold waterTestCoordinate
  split
  next h => rw [gaussianBackward_exact_distortion,min_eq_right h.le]
  next h =>
    rw [gaussian_constant_distortion,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
      ENNReal.ofReal_coe_nnreal,min_eq_left (le_of_not_gt h)]

theorem waterTestCoordinate_information (v θ : ℝ≥0) (hθ : 0 < θ) :
    mutualInformationNats (waterTestCoordinate v θ) =
      ENNReal.ofReal (max 0 (Real.log ((v:ℝ)/(θ:ℝ)))/2) := by
  unfold waterTestCoordinate
  split
  next h =>
    have href := gaussian_reference_information_exact _ v θ (hθ.trans h).ne' hθ.ne'
      (gaussianBackward_input v θ h.le)
    have hlog : 0 ≤ Real.log ((v:ℝ)/(θ:ℝ)) :=
      Real.log_nonneg ((one_le_div (NNReal.coe_pos.mpr hθ)).mpr (NNReal.coe_le_coe.mpr h.le))
    rw [max_eq_right hlog]
    exact href
  next h =>
    have hlog : Real.log ((v:ℝ)/(θ:ℝ)) ≤ 0 := Real.log_nonpos (by positivity)
      ((div_le_one (NNReal.coe_pos.mpr hθ)).mpr (NNReal.coe_le_coe.mpr (le_of_not_gt h)))
    rw [max_eq_left hlog,zero_div,ENNReal.ofReal_zero,constantReproduction_information]

def waterTestJoint {n : ℕ} (v : Fin n → ℝ≥0) (θ : ℝ≥0) : VectorJoint n :=
  coordinateCoupling n (fun i => waterTestCoordinate (v i) θ)

instance waterTestJoint_probability {n : ℕ} (v : Fin n → ℝ≥0) (θ : ℝ≥0) :
    IsProbabilityMeasure (waterTestJoint v θ) := by unfold waterTestJoint; infer_instance

theorem waterTestJoint_input {n : ℕ} (v : Fin n → ℝ≥0) (θ : ℝ≥0) :
    (waterTestJoint v θ).fst = independentGaussian v := by
  rw [waterTestJoint,coordinateCoupling_fst,independentGaussian]
  congr 1
  funext i
  exact waterTestCoordinate_input _ _

theorem waterTestJoint_distortion {n : ℕ} (v : Fin n → ℝ≥0) (θ : ℝ≥0) :
    vectorSquareDistortion (waterTestJoint v θ) = ((∑ i, min (v i) θ : ℝ≥0):ℝ≥0∞) := by
  rw [vectorSquareDistortion_sum,ENNReal.coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [componentCoupling,waterTestJoint,coordinateCoupling_coordinate,waterTestCoordinate_distortion]

theorem waterTestJoint_information {n : ℕ} (v : Fin n → ℝ≥0) (θ : ℝ≥0) (hθ : 0 < θ) :
    jointInformation (waterTestJoint v θ) = ENNReal.ofReal (levelRate (fun i => (v i:ℝ)) θ) := by
  rw [waterTestJoint,jointInformation_coordinateCoupling,levelRate,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (le_max_left _ _) (by norm_num))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact waterTestCoordinate_information _ _ hθ

theorem independentGaussian_rateDistortion_interior {n : ℕ} [NeZero n] (v : Fin n → ℝ≥0) (D : ℝ≥0)
    (hD : (D:ℝ) ∈ Ioo 0 (totalVariance fun i => (v i:ℝ))) :
    vectorRateDistortion (independentGaussian v) (D:ℝ≥0∞) =
      ENNReal.ofReal (budgetRate (fun i => (v i:ℝ)) D) := by
  let spectrum (i : Fin n) : ℝ := v i
  let t := waterLevel spectrum D
  let θ := Real.toNNReal t
  obtain ⟨ht,htD⟩ := waterLevel_spec spectrum (fun i => NNReal.coe_nonneg (v i)) hD
  have he : (θ:ℝ) = t := Real.coe_toNNReal _ ht.le
  have hθ : 0 < θ := NNReal.coe_pos.mp (he.symm ▸ ht)
  have hsum : (∑ i, min (v i) θ : ℝ≥0) = D := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum,NNReal.coe_min,he]
    exact htD
  apply le_antisymm
  · refine (vectorRateDistortion_le (μ := waterTestJoint v θ)
      ⟨inferInstance,waterTestJoint_input ..,?_⟩).trans ?_
    · rw [waterTestJoint_distortion,hsum]
    · rw [waterTestJoint_information _ _ hθ,he]
      rfl
  · apply le_vectorRateDistortion
    rintro μ ⟨hm,hp,hb⟩
    letI : IsProbabilityMeasure μ := hm
    exact independentGaussian_waterFilling_lower μ v D hD hp hb

theorem independentGaussian_rateDistortion_high {n : ℕ} (v : Fin n → ℝ≥0) (D : ℝ≥0)
    (hD : (∑ i, v i) ≤ D) :
    vectorRateDistortion (independentGaussian v) (D:ℝ≥0∞) = 0 := by
  let P (i : Fin n) := constantReproduction (gaussianReal 0 (v i)) 0
  let μ := coordinateCoupling n P
  have hsrc : μ.fst = independentGaussian v := by
    change (coordinateCoupling n P).fst = _
    rw [coordinateCoupling_fst,independentGaussian]
    congr 1
    funext i
    exact constantReproduction_input _ _
  have hcost (i : Fin n) : squareDistortion (componentCoupling μ i) = (v i:ℝ≥0∞) := by
    change squareDistortion (componentCoupling (coordinateCoupling n P) i) = _
    rw [componentCoupling,coordinateCoupling_coordinate]
    simp only [P,gaussian_constant_distortion,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      add_zero,ENNReal.ofReal_coe_nnreal]
  have hb : vectorSquareDistortion μ ≤ (D:ℝ≥0∞) := by
    rw [vectorSquareDistortion_sum]
    simp only [hcost, ← ENNReal.coe_finset_sum, ENNReal.coe_le_coe]
    exact hD
  have hInfo : jointInformation μ = 0 := by
    change jointInformation (coordinateCoupling n P) = 0
    rw [jointInformation_coordinateCoupling]
    have hh (i : Fin n) : jointInformation (P i) = 0 :=
      constantReproduction_information (gaussianReal 0 (v i)) 0
    simp only [hh, Finset.sum_const_zero]
  refine le_antisymm ((vectorRateDistortion_le ⟨inferInstance,hsrc,hb⟩).trans hInfo.le) bot_le

theorem independentGaussian_rateDistortion_zero {n : ℕ} (v : Fin n → ℝ≥0)
    (h : ∃ i, 0 < v i) : vectorRateDistortion (independentGaussian v) 0 = ⊤ := by
  apply le_antisymm le_top
  apply le_vectorRateDistortion
  rintro μ ⟨hprob,hp,hb⟩
  letI : IsProbabilityMeasure μ := hprob
  obtain ⟨i,hi⟩ := h
  have hd : squareDistortion (componentCoupling μ i) = 0 := by
    rw [vectorSquareDistortion_sum] at hb
    exact le_antisymm ((Finset.single_le_sum (fun j _ => zero_le _) (Finset.mem_univ i)).trans hb) bot_le
  have hs := independentGaussian_information_lower μ v hp
  have hi' : mutualInformationNats (componentCoupling μ i) = ⊤ := by
    by_contra! hne
    exact scalar_positive_coordinate_distortion _ _ hi (componentCoupling_input_gaussian μ v hp i) hne hd
  rw [← hi']
  exact (Finset.single_le_sum (fun j _ => zero_le _) (Finset.mem_univ i)).trans hs

/-- Math Workspace anchor: #h-4689142070497f81

The complete vector rate-distortion curve in independent Gaussian
coordinates, allowing zero-variance coordinates and retaining zero budget. -/
theorem independentGaussian_rateDistortion_curve {n : ℕ} [NeZero n] (v : Fin n → ℝ≥0)
    (hpos : ∃ i, 0 < v i) (D : ℝ≥0) :
    vectorRateDistortion (independentGaussian v) (D:ℝ≥0∞) =
      if D = 0 then ⊤ else
        if (D:ℝ) < totalVariance (fun i => (v i:ℝ)) then
          ENNReal.ofReal (budgetRate (fun i => (v i:ℝ)) D)
        else 0 := by
  by_cases hD : D = 0
  · subst D
    simpa only [ENNReal.coe_zero, if_pos rfl] using independentGaussian_rateDistortion_zero v hpos
  · rw [if_neg hD]
    by_cases h : (D:ℝ) < totalVariance (fun i => (v i:ℝ))
    · rw [if_pos h]
      exact independentGaussian_rateDistortion_interior v D
        ⟨NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hD),h⟩
    · rw [if_neg h]
      exact independentGaussian_rateDistortion_high v D (NNReal.coe_le_coe.mp
        (by simpa only [NNReal.coe_sum, totalVariance] using le_of_not_gt h))


end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian

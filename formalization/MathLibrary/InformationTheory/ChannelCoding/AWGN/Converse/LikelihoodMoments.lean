import MathLibrary.InformationTheory.ChannelCoding.AWGN.LikelihoodExpurgation.GaussianLikelihood
import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.FailureControl.GaussianMoments

/-!
# Moments of the Gaussian likelihood for a fixed word and a Gaussian input
-/

open scoped BigOperators ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Set
open MathLibrary.InformationTheory.RateDistortion.VectorGaussian

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

private theorem gaussian_integral_cube (N : ℝ≥0) : ∫ z : ℝ, z^3 ∂gaussianReal 0 N = 0 := by
  have hf : Measurable (fun z : ℝ => z^3) := measurable_id.pow_const _
  have hn : Measurable (fun z : ℝ => -z) := measurable_id.neg
  have h := integral_map (μ := gaussianReal 0 N) hn.aemeasurable hf.aestronglyMeasurable
  rw [gaussianReal_map_neg,neg_zero] at h
  have he : (fun z : ℝ => (-z)^3) = fun z => -(z^3) := by funext z; ring
  rw [he,integral_neg] at h
  linarith only [h]

private theorem gaussian_cov_linear_square (N : ℝ≥0) :
    cov[(fun z : ℝ => z),(fun z : ℝ => z^2); gaussianReal 0 N] = 0 := by
  change cov[id,(fun z : ℝ => z^2); gaussianReal 0 N] = 0
  rw [covariance_eq_sub (memLp_id_gaussianReal 2) (gaussian_square_memLp N)]
  simp only [Pi.mul_apply,id_eq,integral_id_gaussianReal,zero_mul,sub_zero]
  change (∫ z : ℝ, z*z^2 ∂gaussianReal 0 N) = 0
  have he (z : ℝ) : z*z^2 = z^3 := by ring
  simp_rw [he,gaussian_integral_cube]

private def inputSquareCoeff (P N : ℝ≥0) : ℝ := 1/(2*((P:ℝ)+N))
private def mixedCoeff (P N : ℝ≥0) : ℝ := 1/((P:ℝ)+N)
private def noiseSquareCoeff (P N : ℝ≥0) : ℝ := -(P:ℝ)/(2*(N:ℝ)*((P:ℝ)+N))

private theorem letterLogLikelihood_onNoise (P N : ℝ≥0) (hN : 0 < N) (x z : ℝ) :
    letterLogLikelihood P N x (x+z) =
      capacityValue P N + inputSquareCoeff P N*x^2 + (mixedCoeff P N*x)*z + noiseSquareCoeff P N*z^2 := by
  have hN₀ : (N:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hN).ne'
  have hsum : (P:ℝ)+N ≠ 0 := (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr hN)).ne'
  unfold letterLogLikelihood inputSquareCoeff mixedCoeff noiseSquareCoeff
  field_simp
  ring

private theorem shiftedLikelihood_memLp (P N : ℝ≥0) (hN : 0 < N) (x : ℝ) :
    MemLp (fun z => letterLogLikelihood P N x (x+z)) 2 (gaussianReal 0 N) := by
  have hc : MemLp (fun _ : ℝ => capacityValue P N + inputSquareCoeff P N*x^2) 2 (gaussianReal 0 N) :=
    memLp_const _
  have h₁ : MemLp (fun z : ℝ => (mixedCoeff P N*x)*z) 2 (gaussianReal 0 N) :=
    (memLp_id_gaussianReal 2).const_mul _
  have h₂ : MemLp (fun z : ℝ => noiseSquareCoeff P N*z^2) 2 (gaussianReal 0 N) :=
    (gaussian_square_memLp N).const_mul _
  simp_rw [letterLogLikelihood_onNoise P N hN]
  exact (hc.add h₁).add h₂

theorem letterLikelihood_memLp (P N : ℝ≥0) (hN : 0 < N) (x : ℝ) :
    MemLp (letterLogLikelihood P N x) 2 (gaussianReal x N) := by
  have hm : Measurable (fun z : ℝ => x+z) := measurable_const.add measurable_id
  have hf := measurable_letterLogLikelihood_fixed P N x
  have h := (memLp_map_measure_iff (μ := gaussianReal 0 N) hf.aestronglyMeasurable hm.aemeasurable).mpr
    (shiftedLikelihood_memLp P N hN x)
  rwa [gaussianReal_map_const_add,zero_add] at h

theorem letterLikelihood_mean (P N : ℝ≥0) (hN : 0 < N) (x : ℝ) :
    (∫ y, letterLogLikelihood P N x y ∂gaussianReal x N) =
      capacityValue P N + (x^2-(P:ℝ))/(2*((P:ℝ)+N)) := by
  have hm : Measurable (fun z : ℝ => x+z) := measurable_const.add measurable_id
  have hf := measurable_letterLogLikelihood_fixed P N x
  have ha := integral_map (μ := gaussianReal 0 N) hm.aemeasurable hf.aestronglyMeasurable
  rw [gaussianReal_map_const_add,zero_add] at ha
  rw [ha]
  simp_rw [letterLogLikelihood_onNoise P N hN]
  have h₁ : Integrable (fun z : ℝ => (mixedCoeff P N*x)*z) (gaussianReal 0 N) :=
    ((memLp_id_gaussianReal (μ := 0) (v := N) 2).integrable (by norm_num)).const_mul _
  have h₂ : Integrable (fun z : ℝ => noiseSquareCoeff P N*z^2) (gaussianReal 0 N) :=
    ((gaussian_square_memLp N).integrable (by norm_num)).const_mul _
  have hc : Integrable (fun _ : ℝ => capacityValue P N + inputSquareCoeff P N*x^2) (gaussianReal 0 N) :=
    integrable_const _
  have hsum : Integrable (fun z : ℝ => capacityValue P N + inputSquareCoeff P N*x^2 +
        (mixedCoeff P N*x)*z) (gaussianReal 0 N) := hc.add h₁
  rw [integral_add hsum h₂,integral_add hc h₁,
    integral_const_mul,integral_const_mul,integral_id_gaussianReal,gaussian_integral_square]
  simp only [integral_const,probReal_univ,one_smul,mul_zero,add_zero]
  have hn : (N:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hN).ne'
  have hs : (P:ℝ)+N ≠ 0 := (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr hN)).ne'
  unfold inputSquareCoeff noiseSquareCoeff
  field_simp
  ring

theorem letterLikelihood_variance (P N : ℝ≥0) (hN : 0 < N) (x : ℝ) :
    Var[letterLogLikelihood P N x; gaussianReal x N] =
      (N:ℝ)*x^2/((P:ℝ)+N)^2+(P:ℝ)^2/(2*((P:ℝ)+N)^2) := by
  have hm : Measurable (fun z : ℝ => x+z) := measurable_const.add measurable_id
  have hf := measurable_letterLogLikelihood_fixed P N x
  have ha := variance_map (μ := gaussianReal 0 N) hf.aemeasurable hm.aemeasurable
  rw [gaussianReal_map_const_add,zero_add] at ha
  rw [ha]
  change Var[fun z : ℝ => letterLogLikelihood P N x (x+z);gaussianReal 0 N] = _
  simp_rw [letterLogLikelihood_onNoise P N hN]
  have h₁ : MemLp (fun z : ℝ => (mixedCoeff P N*x)*z) 2 (gaussianReal 0 N) :=
    (memLp_id_gaussianReal 2).const_mul _
  have h₂ : MemLp (fun z : ℝ => noiseSquareCoeff P N*z^2) 2 (gaussianReal 0 N) :=
    (gaussian_square_memLp N).const_mul _
  have hsum : (fun z : ℝ => capacityValue P N + inputSquareCoeff P N*x^2 +
      (mixedCoeff P N*x)*z + noiseSquareCoeff P N*z^2) =
      fun z => (capacityValue P N + inputSquareCoeff P N*x^2) +
        ((mixedCoeff P N*x)*z + noiseSquareCoeff P N*z^2) := by
    funext z
    ring
  rw [hsum]
  change Var[fun z : ℝ => capacityValue P N + inputSquareCoeff P N*x^2 +
    ((fun u : ℝ => (mixedCoeff P N*x)*u) + (fun u : ℝ => noiseSquareCoeff P N*u^2)) z;
      gaussianReal 0 N] = _
  rw [variance_const_add (h₁.add h₂).aestronglyMeasurable,variance_add h₁ h₂,
    covariance_const_mul_left,covariance_const_mul_right,gaussian_cov_linear_square,
    variance_const_mul,variance_const_mul,variance_fun_id_gaussianReal,gaussian_variance_square]
  have hn : (N:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hN).ne'
  have hs : (P:ℝ)+N ≠ 0 := (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr hN)).ne'
  unfold mixedCoeff noiseSquareCoeff
  field_simp
  ring

def gaussianInputNoisePair (P N : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 P).prod (gaussianReal 0 N)

instance gaussianInputNoisePair_probability (P N : ℝ≥0) :
    IsProbabilityMeasure (gaussianInputNoisePair P N) := by
  unfold gaussianInputNoisePair
  infer_instance

private theorem gaussianInputNoisePair_fst (P N : ℝ≥0) :
    (gaussianInputNoisePair P N).map Prod.fst = gaussianReal 0 P := by
  simp [gaussianInputNoisePair]

private theorem gaussianInputNoisePair_snd (P N : ℝ≥0) :
    (gaussianInputNoisePair P N).map Prod.snd = gaussianReal 0 N := by
  simp [gaussianInputNoisePair]

def gaussianMixedTerm (w : ℝ × ℝ) : ℝ := w.1*w.2

private theorem gaussianMixedTerm_memLp (P N : ℝ≥0) :
    MemLp gaussianMixedTerm 2 (gaussianInputNoisePair P N) := by
  apply (memLp_two_iff_integrable_sq (by unfold gaussianMixedTerm; fun_prop)).mpr
  have hi (v : ℝ≥0) : Integrable (fun z : ℝ => z^2) (gaussianReal 0 v) :=
    (gaussian_square_memLp v).integrable (by norm_num)
  simp_rw [gaussianMixedTerm,mul_pow]
  exact (hi P).mul_prod (hi N)

private theorem gaussianMixedTerm_mean (P N : ℝ≥0) :
    (∫ w, gaussianMixedTerm w ∂gaussianInputNoisePair P N) = 0 := by
  unfold gaussianMixedTerm gaussianInputNoisePair
  rw [integral_prod_mul (fun x : ℝ => x) (fun z : ℝ => z),integral_id_gaussianReal,integral_id_gaussianReal,zero_mul]

private theorem gaussianMixedTerm_variance (P N : ℝ≥0) :
    Var[gaussianMixedTerm; gaussianInputNoisePair P N] = (P:ℝ)*N := by
  rw [variance_eq_sub (gaussianMixedTerm_memLp P N),gaussianMixedTerm_mean]
  have he : gaussianMixedTerm ^ 2 = fun w : ℝ × ℝ => w.1^2*w.2^2 := by
    funext w
    exact mul_pow w.1 w.2 2
  simp only [he,gaussianInputNoisePair,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero]
  rw [integral_prod_mul (fun x : ℝ => x^2) (fun z : ℝ => z^2),gaussian_integral_square,gaussian_integral_square]

private theorem gaussianQuadratic_moments (P N : ℝ≥0) (a b c : ℝ) :
    let Q := gaussianInputNoisePair P N
    let f := fun w : ℝ × ℝ => a*w.1^2+b*gaussianMixedTerm w+c*w.2^2
    MemLp f 2 Q ∧ (∫ w, f w ∂Q) = a*(P:ℝ)+c*N ∧
      Var[f; Q] = a^2*(2*(P:ℝ)^2)+b^2*((P:ℝ)*N)+c^2*(2*(N:ℝ)^2) := by
  dsimp only
  let Q := gaussianInputNoisePair P N
  let X : ℝ × ℝ → ℝ := fun w => w.1^2
  let Y := gaussianMixedTerm
  let Z : ℝ × ℝ → ℝ := fun w => w.2^2
  have hX : MemLp X 2 Q := by
    have h := gaussian_square_memLp P
    rw [← gaussianInputNoisePair_fst P N] at h
    exact h.comp_of_map measurable_fst.aemeasurable
  have hY : MemLp Y 2 Q := gaussianMixedTerm_memLp P N
  have hZ : MemLp Z 2 Q := by
    have h := gaussian_square_memLp N
    rw [← gaussianInputNoisePair_snd P N] at h
    exact h.comp_of_map measurable_snd.aemeasurable
  have hEX : (∫ w, X w ∂Q) = (P:ℝ) := by
    calc
      _ = ∫ x : ℝ, x^2 ∂Q.map Prod.fst := (integral_map measurable_fst.aemeasurable (by fun_prop)).symm
      _ = _ := by rw [gaussianInputNoisePair_fst,gaussian_integral_square]
  have hEY : (∫ w, Y w ∂Q) = 0 := gaussianMixedTerm_mean P N
  have hEZ : (∫ w, Z w ∂Q) = (N:ℝ) := by
    calc
      _ = ∫ z : ℝ, z^2 ∂Q.map Prod.snd := (integral_map measurable_snd.aemeasurable (by fun_prop)).symm
      _ = _ := by rw [gaussianInputNoisePair_snd,gaussian_integral_square]
  have hXvar : Var[X; Q] = 2*(P:ℝ)^2 := by
    calc
      _ = Var[fun x : ℝ => x^2; Q.map Prod.fst] :=
        (variance_map (by fun_prop) measurable_fst.aemeasurable).symm
      _ = _ := by rw [gaussianInputNoisePair_fst,gaussian_variance_square]
  have hYvar : Var[Y; Q] = (P:ℝ)*N := gaussianMixedTerm_variance P N
  have hZvar : Var[Z; Q] = 2*(N:ℝ)^2 := by
    calc
      _ = Var[fun x : ℝ => x^2; Q.map Prod.snd] :=
        (variance_map (by fun_prop) measurable_snd.aemeasurable).symm
      _ = _ := by rw [gaussianInputNoisePair_snd,gaussian_variance_square]
  have hXY : cov[X,Y;Q] = 0 := by
    rw [covariance_eq_sub hX hY,hEY,mul_zero,sub_zero]
    have he : X*Y = fun w : ℝ × ℝ => w.1^3*w.2 := by funext w; dsimp [X,Y,gaussianMixedTerm]; ring
    rw [he]
    exact (integral_prod_mul (μ := gaussianReal 0 P) (ν := gaussianReal 0 N) (fun x => x^3)
      (fun x => x)).trans (by rw [integral_id_gaussianReal,mul_zero])
  have hXZ : cov[X,Z;Q] = 0 := by
    rw [covariance_eq_sub hX hZ,hEX,hEZ]
    exact sub_eq_zero.mpr ((integral_prod_mul (μ := gaussianReal 0 P) (ν := gaussianReal 0 N)
      (fun x => x^2) (fun x => x^2)).trans (by rw [gaussian_integral_square,gaussian_integral_square]))
  have hYZ : cov[Y,Z;Q] = 0 := by
    rw [covariance_eq_sub hY hZ,hEY,zero_mul,sub_zero]
    have he : Y*Z = fun w : ℝ × ℝ => w.1*w.2^3 := by funext w; dsimp [Y,Z,gaussianMixedTerm]; ring
    rw [he]
    exact (integral_prod_mul (μ := gaussianReal 0 P) (ν := gaussianReal 0 N) (fun x => x)
      (fun x => x^3)).trans (by rw [integral_id_gaussianReal,zero_mul])
  let A := fun w => a*X w
  let B := fun w => b*Y w
  let C := fun w => c*Z w
  have hA : MemLp A 2 Q := hX.const_mul a
  have hB : MemLp B 2 Q := hY.const_mul b
  have hC : MemLp C 2 Q := hZ.const_mul c
  change MemLp ((A+B)+C) 2 Q ∧ (∫ w, ((A+B)+C) w ∂Q) = _ ∧ Var[(A+B)+C;Q] = _
  refine ⟨(hA.add hB).add hC,?_ ,?_⟩
  · change (∫ w, (A w+B w)+C w ∂Q) = _
    have hAB : Integrable (fun w => A w+B w) Q := (hA.add hB).integrable (by norm_num)
    rw [integral_add hAB (hC.integrable (by norm_num)),
      integral_add (hA.integrable (by norm_num)) (hB.integrable (by norm_num))]
    simp only [A,B,C,integral_const_mul,hEX,hEY,hEZ,mul_zero,add_zero]
  · rw [variance_add (hA.add hB) hC,covariance_add_left hA hB hC,variance_add hA hB]
    simp only [A,B,C,covariance_const_mul_left,covariance_const_mul_right,hXY,hXZ,hYZ,
      variance_const_mul,hXvar,hYvar,hZvar,mul_zero,add_zero]

theorem gaussianInputLikelihood_moments (P N : ℝ≥0) (hN : 0 < N) :
    let f := fun w : ℝ × ℝ => letterLogLikelihood P N w.1 (w.1+w.2)
    let Q := gaussianInputNoisePair P N
    MemLp f 2 Q ∧ (∫ w, f w ∂Q) = capacityValue P N ∧ Var[f;Q] = (P:ℝ)/((P:ℝ)+N) := by
  dsimp only
  let a := inputSquareCoeff P N
  let b := mixedCoeff P N
  let c := noiseSquareCoeff P N
  let f (w : ℝ × ℝ) := a*w.1^2+b*gaussianMixedTerm w+c*w.2^2
  let Q := gaussianInputNoisePair P N
  have hp : MemLp f 2 Q ∧ (∫ w, f w ∂Q) = a*(P:ℝ)+c*N ∧
      Var[f;Q] = a^2*(2*(P:ℝ)^2)+b^2*((P:ℝ)*N)+c^2*(2*(N:ℝ)^2) :=
    gaussianQuadratic_moments P N a b c
  obtain ⟨hm,hE,hV⟩ := hp
  have hf : (fun w : ℝ × ℝ => letterLogLikelihood P N w.1 (w.1+w.2)) =
      fun w => capacityValue P N+f w := by
    funext w
    rw [letterLogLikelihood_onNoise P N hN]
    change capacityValue P N+a*w.1^2+(b*w.1)*w.2+c*w.2^2 =
      capacityValue P N+(a*w.1^2+b*(w.1*w.2)+c*w.2^2)
    ring
  have hn : (N:ℝ) ≠ 0 := (NNReal.coe_pos.mpr hN).ne'
  have hs : (P:ℝ)+N ≠ 0 := (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr hN)).ne'
  have hc : MemLp (fun _ : ℝ × ℝ => capacityValue P N) 2 Q := memLp_const _
  rw [hf]
  change MemLp (fun w => capacityValue P N+f w) 2 Q ∧
    (∫ w, capacityValue P N+f w ∂Q) = _ ∧ Var[fun w => capacityValue P N+f w;Q] = _
  refine ⟨hc.add hm,?_,?_⟩
  · rw [integral_add (hc.integrable (by norm_num)) (hm.integrable (by norm_num)),
      integral_const,probReal_univ,one_smul,hE]
    dsimp [a,c,inputSquareCoeff,noiseSquareCoeff]
    field_simp
    ring
  · rw [variance_const_add hm.aestronglyMeasurable,hV]
    dsimp [a,b,c,inputSquareCoeff,mixedCoeff,noiseSquareCoeff]
    field_simp
    ring

/-- Math Workspace anchor: #h-8a268c6807571732

The variance under two independent Gaussian inputs differs from the
fixed-energy comparison by the variance of the random conditional mean. -/
theorem awgn_random_input_variance_exercise_17_5 (P N : ℝ≥0) (hN : 0 < N) :
    (∀ x : ℝ, Var[letterLogLikelihood P N x;gaussianReal x N] =
      (N:ℝ)*x^2/((P:ℝ)+N)^2+(P:ℝ)^2/(2*((P:ℝ)+N)^2)) ∧
    (∫ x : ℝ, Var[letterLogLikelihood P N x;gaussianReal x N] ∂gaussianReal 0 P) = dispersionBound P N ∧
    Var[fun x : ℝ => ∫ y, letterLogLikelihood P N x y ∂gaussianReal x N;gaussianReal 0 P] =
      (P:ℝ)^2/(2*((P:ℝ)+N)^2) ∧
    Var[fun w : ℝ × ℝ => letterLogLikelihood P N w.1 (w.1+w.2);gaussianInputNoisePair P N] =
      (P:ℝ)/((P:ℝ)+N) ∧
    (P:ℝ)/((P:ℝ)+N) = dispersionBound P N+(P:ℝ)^2/(2*((P:ℝ)+N)^2) := by
  have hsum : (P:ℝ)+N ≠ 0 := (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr hN)).ne'
  refine ⟨letterLikelihood_variance P N hN,?_,?_,(gaussianInputLikelihood_moments P N hN).2.2,?_⟩
  · simp_rw [letterLikelihood_variance P N hN]
    have he (x : ℝ) : (N:ℝ)*x^2/((P:ℝ)+N)^2 = ((N:ℝ)/((P:ℝ)+N)^2)*x^2 := by ring
    simp_rw [he]
    rw [integral_add (((gaussian_square_memLp P).integrable (by norm_num)).const_mul _) (integrable_const _),
      integral_const_mul,gaussian_integral_square,integral_const,probReal_univ,one_smul]
    unfold dispersionBound
    field_simp
    ring
  · simp_rw [letterLikelihood_mean P N hN]
    have he : (fun x : ℝ => capacityValue P N + (x^2-(P:ℝ))/(2*((P:ℝ)+N))) =
        fun x => (capacityValue P N-(P:ℝ)/(2*((P:ℝ)+N)))+(1/(2*((P:ℝ)+N)))*x^2 := by
      funext x
      ring
    rw [he,variance_const_add (by fun_prop),variance_const_mul,gaussian_variance_square]
    field_simp
  · unfold dispersionBound
    field_simp
    ring

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN

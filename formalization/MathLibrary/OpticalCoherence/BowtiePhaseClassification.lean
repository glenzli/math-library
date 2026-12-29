import MathLibrary.OpticalCoherence.BowtieWeightedDeterminant

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem hermitian_equal_minors_entries {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K Q:Matrix ι ι ℂ) (hK:K.IsHermitian) (hQ:Q.IsHermitian)
    (hm:∀ C:Finset ι,principalMinor K C=principalMinor Q C) :
    (∀ i,K i i=Q i i) ∧ (∀ i j,i≠j→‖K i j‖=‖Q i j‖) := by
  have hd(i:ι):K i i=Q i i:=by
    have hh:=hm {i}
    rw [principal_minor_singleton,principal_minor_singleton] at hh
    exact hh
  refine ⟨hd,?_⟩
  intro i j hij
  have hh:=hm {i,j}
  rw [principal_minor_pair_hermitian K hK i j hij,principal_minor_pair_hermitian Q hQ i j hij,hd i,hd j] at hh
  have he:((‖K i j‖^2:ℝ):ℂ)=((‖Q i j‖^2:ℝ):ℂ):=by linear_combination -hh
  have hs:=Complex.ofReal_inj.mp he
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans ((congrArg Real.sqrt hs).trans (Real.sqrt_sq (norm_nonneg _)))

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem finite_gauge_hermitian {ι:Type*} [Fintype ι] [DecidableEq ι] (d:ι→ℂ)
    (K:Matrix ι ι ℂ) (hK:K.IsHermitian) : (finiteDiagonalGauge d K).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [finite_diagonal_gauge_entry,finite_diagonal_gauge_entry]
  change conj (conj (d j)*K j i*d i)=_
  have he:conj (K j i)=K i j:=hK.apply i j
  rw [map_mul,map_mul,Complex.conj_conj,he]
  ring

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def bowtieGaugeChoice (K:Matrix (Fin 5) (Fin 5) ℂ) : Fin 5→ℂ :=
  fun i=>if i=0 then 1 else conj (K 0 i)/(1/5:ℂ)

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_root_edges_norm (a b:ℂ) (i:Fin 5) (hi:i≠0) :
    ‖bowtieMatrix (1/5) a b 0 i‖=1/5 := by
  fin_cases i <;> norm_num [bowtieMatrix] at *

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_gauge_choice_unit (K:Matrix (Fin 5) (Fin 5) ℂ)
    (hn:∀ i,i≠0→‖K 0 i‖=1/5) (i:Fin 5) :
    ‖bowtieGaugeChoice K i‖=1 := by
  unfold bowtieGaugeChoice
  by_cases hi:i=0
  · simp [hi]
  · rw [if_neg hi,norm_div,Complex.norm_conj,hn i hi]
    norm_num

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_gauge_root_normalized (K:Matrix (Fin 5) (Fin 5) ℂ)
    (hn:∀ i,i≠0→‖K 0 i‖=1/5) (i:Fin 5) (hi:i≠0) :
    finiteDiagonalGauge (bowtieGaugeChoice K) K 0 i=1/5 := by
  rw [finite_diagonal_gauge_entry]
  have hd0:bowtieGaugeChoice K 0=1:=by simp [bowtieGaugeChoice]
  have hdi:bowtieGaugeChoice K i=conj (K 0 i)/(1/5:ℂ):=if_neg hi
  rw [hd0,hdi,map_one,one_mul,←mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn i hi]
  norm_num

set_option maxHeartbeats 700000 in
/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_gauge_normal_form (K:Matrix (Fin 5) (Fin 5) ℂ) (hK:K.IsHermitian) (a b:ℂ)
    (hm:∀ C:Finset (Fin 5),principalMinor K C=principalMinor (bowtieMatrix (1/5) a b) C) :
    (∀ i,‖bowtieGaugeChoice K i‖=1) ∧
    (∃ x y:ℂ,finiteDiagonalGauge (bowtieGaugeChoice K) K=bowtieMatrix (1/5) x y ∧
      ‖x‖=‖a‖ ∧ ‖y‖=‖b‖ ∧
      (∀ C:Finset (Fin 5),principalMinor (bowtieMatrix (1/5) x y) C=
        principalMinor (bowtieMatrix (1/5) a b) C)) := by
  obtain ⟨hd,hn⟩:=hermitian_equal_minors_entries K _ hK (bowtie_hermitian _ _ _) hm
  let d:=bowtieGaugeChoice K
  have hr:∀ i:Fin 5,i≠0→‖K 0 i‖=1/5:=by
    intro i hi
    rw [hn 0 i hi.symm,bowtie_root_edges_norm a b i hi]
  have hdu:∀ i,‖d i‖=1:=bowtie_gauge_choice_unit K hr
  let M:=finiteDiagonalGauge d K
  have hM:M.IsHermitian:=finite_gauge_hermitian d K hK
  have hMmin (C:Finset (Fin 5)):principalMinor M C=principalMinor (bowtieMatrix (1/5) a b) C:=
    (finite_diagonal_gauge_minor d hdu K C).trans (hm C)
  obtain ⟨hdM,hnM⟩:=hermitian_equal_minors_entries M _ hM (bowtie_hermitian _ _ _) hMmin
  have hroot(i:Fin 5) (hi:i≠0):M 0 i=1/5:=bowtie_gauge_root_normalized K hr i hi
  have hroot'(i:Fin 5) (hi:i≠0):M i 0=1/5:=by
    have e:conj (M 0 i)=M i 0:=hM.apply i 0
    rw [←e,hroot i hi]
    have er:((1/5:ℝ):ℂ)=1/5:=by norm_num
    rw [←er,Complex.conj_ofReal]
  have hdiag(i:Fin 5):M i i=1:=by rw [hdM];fin_cases i <;> simp [bowtieMatrix]
  have hzero(i j:Fin 5) (hij:i≠j) (hz:bowtieMatrix (1/5) a b i j=0):M i j=0:=by
    exact norm_eq_zero.mp (by rw [hnM i j hij,hz,norm_zero])
  let x:=M 1 2
  let y:=M 3 4
  have hconjX:M 2 1=conj x:= (hM.apply 2 1).symm
  have hconjY:M 4 3=conj y:= (hM.apply 4 3).symm
  have hform:M=bowtieMatrix (1/5) x y:=by
    ext i j
    have hrho:((1/5:ℝ):ℂ)=1/5:=by norm_num
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · change M 0 1=((1/5:ℝ):ℂ)
      rw [hrho]; exact hroot 1 (by decide)
    · change M 0 2=((1/5:ℝ):ℂ)
      rw [hrho]; exact hroot 2 (by decide)
    · change M 0 3=((1/5:ℝ):ℂ)
      rw [hrho]; exact hroot 3 (by decide)
    · change M 0 4=((1/5:ℝ):ℂ)
      rw [hrho]; exact hroot 4 (by decide)
    · change M 1 0=((1/5:ℝ):ℂ)
      rw [hrho]; exact hroot' 1 (by decide)
    · exact hdiag 1
    · rfl
    · exact hzero 1 3 (by decide) rfl
    · exact hzero 1 4 (by decide) rfl
    · change M 2 0=((1/5:ℝ):ℂ)
      rw [hrho]; exact hroot' 2 (by decide)
    · exact hconjX
    · exact hdiag 2
    · exact hzero 2 3 (by decide) rfl
    · exact hzero 2 4 (by decide) rfl
    · change M 3 0=((1/5:ℝ):ℂ)
      rw [hrho]; exact hroot' 3 (by decide)
    · exact hzero 3 1 (by decide) rfl
    · exact hzero 3 2 (by decide) rfl
    · exact hdiag 3
    · rfl
    · change M 4 0=((1/5:ℝ):ℂ)
      rw [hrho]; exact hroot' 4 (by decide)
    · exact hzero 4 1 (by decide) rfl
    · exact hzero 4 2 (by decide) rfl
    · exact hconjY
    · exact hdiag 4

  refine ⟨hdu,x,y,hform,?_,?_,?_⟩
  · exact hnM 1 2 (by decide)
  · exact hnM 3 4 (by decide)
  · intro C
    rw [←hform]
    exact hMmin C

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem complex_re_norm_ambiguity (z w:ℂ) (hr:z.re=w.re) (hn:‖z‖=‖w‖) :
    z=w ∨ z=conj w := by
  have hs:=congrArg (fun x:ℝ=>x^2) hn
  change ‖z‖^2=‖w‖^2 at hs
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hr] at hs
  have hi:z.im^2=w.im^2:=by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h|h
  · exact Or.inl (Complex.ext hr h)
  · exact Or.inr (Complex.ext (by rw [Complex.conj_re,hr]) (by rw [Complex.conj_im,h]))

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_left_weighted_re (a b:ℂ) (ha:‖a‖=1/5) :
    principalDetPolynomial (bowtieMatrix (1/5) a b) ![1,1,1,0,0]=
      8-6*(1/5:ℂ)^2+(1/5:ℂ)^2*(a+conj a) := by
  rw [bowtie_actual_weighted_det]
  have hs:a*conj a=(1/5:ℂ)^2:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ha];norm_num
  simp [bowtieLeafDet,bowtieLeafCorrection,hs]
  ring

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_right_weighted_re (a b:ℂ) (hb:‖b‖=1/5) :
    principalDetPolynomial (bowtieMatrix (1/5) a b) ![1,0,0,1,1]=
      8-6*(1/5:ℂ)^2+(1/5:ℂ)^2*(b+conj b) := by
  rw [bowtie_actual_weighted_det]
  have hs:b*conj b=(1/5:ℂ)^2:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hb];norm_num
  simp [bowtieLeafDet,bowtieLeafCorrection,hs]
  ring

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_two_corner_choices (a b x y:ℂ)
    (ha:‖a‖=1/5) (hb:‖b‖=1/5) (hx:‖x‖=‖a‖) (hy:‖y‖=‖b‖)
    (hm:∀ C:Finset (Fin 5),principalMinor (bowtieMatrix (1/5) x y) C=
      principalMinor (bowtieMatrix (1/5) a b) C) :
    (x=a ∨ x=conj a) ∧ (y=b ∨ y=conj b) := by
  have he:=(principal_det_equal_iff_minors _ _).mpr hm
  have hl:=he ![1,1,1,0,0]
  have hr:=he ![1,0,0,1,1]
  rw [bowtie_left_weighted_re x y (hx.trans ha),bowtie_left_weighted_re a b ha] at hl
  rw [bowtie_right_weighted_re x y (hy.trans hb),bowtie_right_weighted_re a b hb] at hr
  have hax:x+conj x=a+conj a:=by linear_combination (25:ℂ)*hl
  have hby:y+conj y=b+conj b:=by linear_combination (25:ℂ)*hr
  have hxre:=congrArg Complex.re hax
  have hyre:=congrArg Complex.re hby
  simp only [Complex.add_re,Complex.conj_re] at hxre hyre
  exact ⟨complex_re_norm_ambiguity x a (by linarith) hx,complex_re_norm_ambiguity y b (by linarith) hy⟩

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def bowtieOneRealA : ℂ := 1/5

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def bowtieOneRealB : ℂ := graphPhaseEdge (1/5) (Real.pi/3)

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def bowtieOneRealK : Matrix (Fin 5) (Fin 5) ℂ := bowtieMatrix (1/5) bowtieOneRealA bowtieOneRealB

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def bowtieOneRealK' : Matrix (Fin 5) (Fin 5) ℂ := bowtieMatrix (1/5) bowtieOneRealA (conj bowtieOneRealB)

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_norms :
    ‖bowtieOneRealA‖=1/5 ∧ ‖bowtieOneRealB‖=1/5 := by
  constructor
  · norm_num [bowtieOneRealA]
  · rw [bowtieOneRealB,graph_phase_edge_norm]
    norm_num

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_conj_A : conj bowtieOneRealA=bowtieOneRealA := by
  have h:((1/5:ℝ):ℂ)=bowtieOneRealA:=by norm_num [bowtieOneRealA]
  rw [←h,Complex.conj_ofReal]

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_class_cover (K:Matrix (Fin 5) (Fin 5) ℂ) (hK:K.IsHermitian)
    (hm:∀ C:Finset (Fin 5),principalMinor K C=principalMinor bowtieOneRealK C) :
    ∃ d:Fin 5→ℂ,(∀ i,‖d i‖=1) ∧
      (finiteDiagonalGauge d K=bowtieOneRealK ∨ finiteDiagonalGauge d K=bowtieOneRealK') := by
  obtain ⟨hd,x,y,hform,hx,hy,hmy⟩:=bowtie_gauge_normal_form K hK bowtieOneRealA bowtieOneRealB hm
  obtain ⟨hcx,hcy⟩:=bowtie_two_corner_choices _ _ _ _ bowtie_one_real_norms.1 bowtie_one_real_norms.2 hx hy hmy
  have he:x=bowtieOneRealA:=hcx.elim id (fun h=>h.trans bowtie_one_real_conj_A)
  refine ⟨bowtieGaugeChoice K,hd,?_⟩
  rcases hcy with h|h
  · left;rw [hform,he,h];rfl
  · right;rw [hform,he,h];rfl

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_classes_distinct :
    ∀ d:Fin 5→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d bowtieOneRealK≠bowtieOneRealK' := by
  intro d hd h
  have hh:=finite_triple_gauge_invariant bowtieOneRealK d hd 0 3 4
  rw [h] at hh
  change finiteTripleLoop (bowtieMatrix (1/5) bowtieOneRealA (conj bowtieOneRealB)) 0 3 4=
    finiteTripleLoop (bowtieMatrix (1/5) bowtieOneRealA bowtieOneRealB) 0 3 4 at hh
  rw [bowtie_loop_right,bowtie_loop_right] at hh
  exact graph_phase_nonreal_small _ (by rw [Real.sin_pi_div_three];positivity)
    ((mul_left_cancel₀ (by norm_num : (((1/5:ℝ):ℂ)^2)≠0)) hh).symm

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_global_conj :
    finiteEntryConjugate bowtieOneRealK=bowtieOneRealK' ∧ finiteEntryConjugate bowtieOneRealK'=bowtieOneRealK := by
  have h:finiteEntryConjugate bowtieOneRealK=bowtieOneRealK':=by
    have h5:conj (5:ℂ)=5:=by change conj ((5:ℝ):ℂ)=((5:ℝ):ℂ);rw [Complex.conj_ofReal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finiteEntryConjugate,bowtieOneRealK,bowtieOneRealK',bowtieMatrix,bowtieOneRealA,h5]
  refine ⟨h,?_⟩
  rw [←h]
  ext i j
  simp [finiteEntryConjugate]

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_source_ex03 :
    bowtieOneRealK.PosDef ∧ bowtieOneRealK'.PosDef ∧
      (∀ C:Finset (Fin 5),principalMinor bowtieOneRealK C=principalMinor bowtieOneRealK' C) ∧
      (∀ K:Matrix (Fin 5) (Fin 5) ℂ,K.IsHermitian→
       (∀ C:Finset (Fin 5),principalMinor K C=principalMinor bowtieOneRealK C)→
        ∃ d:Fin 5→ℂ,(∀ i,‖d i‖=1) ∧
          (finiteDiagonalGauge d K=bowtieOneRealK ∨ finiteDiagonalGauge d K=bowtieOneRealK')) ∧
      (∀ d:Fin 5→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d bowtieOneRealK≠bowtieOneRealK') ∧
      finiteEntryConjugate bowtieOneRealK=bowtieOneRealK' ∧ finiteEntryConjugate bowtieOneRealK'=bowtieOneRealK := by
  refine ⟨bowtie_small_posdef _ _ bowtie_one_real_norms.1.le bowtie_one_real_norms.2.le,
    bowtie_small_posdef _ _ bowtie_one_real_norms.1.le (by simpa using bowtie_one_real_norms.2.le),?_,
    bowtie_one_real_class_cover,bowtie_one_real_classes_distinct,bowtie_one_real_global_conj⟩
  exact fun C=>(bowtie_right_conj_all_minors _ _ _ C).symm

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_gaussian_laws {Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ (Fin 5)) (B:Ω'→EuclideanSpace ℂ (Fin 5))
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B)
    (hKA:finiteRowCovariance μ A=bowtieOneRealK)
    (hKB:finiteRowCovariance ν B=bowtieOneRealK') :
    finiteIntensityLaw μ A=finiteIntensityLaw ν B := by
  apply (finite_joint_gaussian_law_iff_minors A B hA hB).mpr
  rw [hKA,hKB]
  exact bowtie_one_real_source_ex03.2.2.1


/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def finiteFieldConjCLM {ι:Type*} [Fintype ι] : EuclideanSpace ℂ ι→L[ℝ] EuclideanSpace ℂ ι :=
  { toFun:=fun x=>WithLp.toLp 2 (fun i=>conj (x.ofLp i))
    map_add':=fun x y=>by
      ext i
      change conj (x.ofLp i+y.ofLp i)=conj (x.ofLp i)+conj (y.ofLp i)
      exact map_add _ _ _
    map_smul':=fun c x=>by
      ext i
      change conj (c • x.ofLp i)=c • conj (x.ofLp i)
      exact map_smul Complex.conjCLE c (x.ofLp i)
    cont:=(PiLp.continuous_toLp 2 (fun _ :ι=>ℂ)).comp (continuous_pi fun i=>Complex.continuous_conj.comp (PiLp.continuous_apply 2 (fun _ :ι=>ℂ) i)) }

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem finiteFieldConj_coord {ι:Type*} [Fintype ι] (x:EuclideanSpace ℂ ι) (i:ι) :
    (finiteFieldConjCLM x).ofLp i=conj (x.ofLp i):=rfl

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem finiteField_conj_integral {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} (f:Ω→ℂ) :
    (∫ p,conj (f p) ∂μ)=conj (∫ p,f p ∂μ):=
  (RCLike.conjLIE (K:=ℂ)).toLinearIsometry.integral_comp_comm f

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem finiteField_conj_covariance {ι Ω:Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ:Measure Ω} (A:Ω→EuclideanSpace ℂ ι) :
    finiteRowCovariance μ (fun p=>finiteFieldConjCLM (A p))=finiteEntryConjugate (finiteRowCovariance μ A):=by
  ext i j
  change (∫ p,conj ((finiteFieldConjCLM (A p)).ofLp i)*(finiteFieldConjCLM (A p)).ofLp j ∂μ)=
    conj (∫ p,conj ((A p).ofLp i)*(A p).ofLp j ∂μ)
  simp_rw [finiteFieldConj_coord,Complex.conj_conj]
  rw [←finiteField_conj_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p=>by
    change (A p).ofLp i*conj ((A p).ofLp j)=conj (conj ((A p).ofLp i)*(A p).ofLp j)
    rw [map_mul,Complex.conj_conj]

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem finiteField_source_conj_proper {ι Ω:Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ:Measure Ω} (A:Ω→EuclideanSpace ℂ ι) (hg:HasGaussianLaw A μ)
    (hm:∀ i,(∫ p,(A p).ofLp i ∂μ)=0)
    (hp:∀ i j,(∫ p,(A p).ofLp i*(A p).ofLp j ∂μ)=0) :
    ProperHilbertGaussian μ (fun p=>finiteFieldConjCLM (A p)) := by
  apply finite_gaussian_source_hypotheses _ (hg.map_fun finiteFieldConjCLM)
  · intro i
    simp_rw [finiteFieldConj_coord]
    rw [finiteField_conj_integral,hm i,map_zero]
  · intro i j
    simp_rw [finiteFieldConj_coord,←map_mul]
    rw [finiteField_conj_integral,hp i j,map_zero]

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_actual_classification {Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ (Fin 5)) (hg:HasGaussianLaw A μ)
    (hm:∀ i,(∫ p,(A p).ofLp i ∂μ)=0)
    (hp:∀ i j,(∫ p,(A p).ofLp i*(A p).ofLp j ∂μ)=0)
    (hKA:finiteRowCovariance μ A=bowtieOneRealK) :
    (∃ B:Ω→EuclideanSpace ℂ (Fin 5),ProperHilbertGaussian μ B ∧ finiteRowCovariance μ B=bowtieOneRealK' ∧
      finiteIntensityLaw μ B=finiteIntensityLaw μ A) ∧
    (∀ C:Ω'→EuclideanSpace ℂ (Fin 5),ProperHilbertGaussian ν C→finiteIntensityLaw ν C=finiteIntensityLaw μ A→
      ∃ d:Fin 5→ℂ,(∀ i,‖d i‖=1)∧
        (finiteDiagonalGauge d (finiteRowCovariance ν C)=bowtieOneRealK ∨
          finiteDiagonalGauge d (finiteRowCovariance ν C)=bowtieOneRealK')) := by
  have hA:=finite_gaussian_source_hypotheses A hg hm hp
  let B:=fun p=>finiteFieldConjCLM (A p)
  have hB:ProperHilbertGaussian μ B:=finiteField_source_conj_proper A hg hm hp
  have hKB:finiteRowCovariance μ B=bowtieOneRealK':=by
    rw [show finiteRowCovariance μ B=finiteEntryConjugate (finiteRowCovariance μ A) from finiteField_conj_covariance A,
      hKA,bowtie_one_real_global_conj.1]
  refine ⟨⟨B,hB,hKB,(bowtie_one_real_gaussian_laws A B hA hB hKA hKB).symm⟩,?_⟩
  intro C hC h
  have hmin:=(finite_joint_gaussian_law_iff_minors C A hC hA).mp h
  rw [hKA] at hmin
  exact bowtie_one_real_class_cover _ (finite_row_cov_psd C hC.memLp).isHermitian hmin


/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def principalTripleEquiv {ι:Type*} [DecidableEq ι] (i j k:ι)
    (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    Fin 3 ≃ {l:ι//l∈({i,j,k}:Finset ι)} :=
  Equiv.ofBijective (fun l=>if l=0 then ⟨i,by simp⟩ else if l=1 then ⟨j,by simp⟩ else ⟨k,by simp⟩) (by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · rintro ⟨l,hl⟩
      rcases Finset.mem_insert.mp hl with hl|hl
      · subst l;exact ⟨0,by simp⟩
      rcases Finset.mem_insert.mp hl with hl|hl
      · subst l;exact ⟨1,by simp⟩
      · have he:=Finset.mem_singleton.mp hl
        subst l;exact ⟨2,by simp⟩)

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem principal_minor_triple_hermitian {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:Matrix ι ι ℂ) (hK:K.IsHermitian) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    principalMinor K {i,j,k} =
      K i i*K j j*K k k-K i i*(‖K j k‖^2:ℝ)-K j j*(‖K k i‖^2:ℝ)-
      K k k*(‖K i j‖^2:ℝ)+finiteTripleLoop K i j k+conj (finiteTripleLoop K i j k) := by
  letI:Fintype {l:ι//l∈({i,j,k}:Finset ι)}:=Subtype.fintype _
  let M:=Matrix.toSquareBlockProp K (fun l=>l∈({i,j,k}:Finset ι))
  let e:=principalTripleEquiv i j k hij hik hjk
  have hd:=Matrix.det_submatrix_equiv_self e M
  change (M.submatrix e e).det=principalMinor K {i,j,k} at hd
  rw [←hd,Matrix.det_fin_three]
  simp [M,e,principalTripleEquiv,Matrix.toSquareBlockProp]
  have f(a b:ι):K a b*K b a=(‖K a b‖^2:ℝ):=by
    rw [←hK.apply b a]
    change K a b*conj (K a b)=_
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have g(a b:ι):conj (K a b)=K b a:=hK.apply b a
  unfold finiteTripleLoop
  rw [map_mul,map_mul,g,g,g]
  simp only [Complex.ofReal_pow] at f
  rw [←f j k,←f k i,←f i j]
  ring

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem finite_triple_minor_choices {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K Q:Matrix ι ι ℂ) (hK:K.IsHermitian) (hQ:Q.IsHermitian)
    (hm:∀ C:Finset ι,principalMinor K C=principalMinor Q C)
    (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    finiteTripleLoop K i j k=finiteTripleLoop Q i j k ∨
      finiteTripleLoop K i j k=conj (finiteTripleLoop Q i j k) := by
  obtain ⟨hd,hn⟩:=hermitian_equal_minors_entries K Q hK hQ hm
  have h:=hm {i,j,k}
  rw [principal_minor_triple_hermitian K hK i j k hij hik hjk,
    principal_minor_triple_hermitian Q hQ i j k hij hik hjk,hd i,hd j,hd k,
    hn i j hij,hn j k hjk,hn k i hik.symm] at h
  have hc:finiteTripleLoop K i j k+conj (finiteTripleLoop K i j k)=
    finiteTripleLoop Q i j k+conj (finiteTripleLoop Q i j k):=by linear_combination h
  apply complex_re_norm_ambiguity
  · have hr:=congrArg Complex.re hc
    simp only [Complex.add_re,Complex.conj_re] at hr
    linarith
  · simp only [finiteTripleLoop,norm_mul]
    rw [hn i j hij,hn j k hjk,hn k i hik.symm]

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def bowtieRelativeGauge (K Q:Matrix (Fin 5) (Fin 5) ℂ) : Fin 5→ℂ :=
  fun i=>if i=0 then 1 else Q 0 i/K 0 i

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_relative_gauge_unit (K Q:Matrix (Fin 5) (Fin 5) ℂ)
    (hn:∀ i,i≠0→‖K 0 i‖=‖Q 0 i‖) (hroot:∀ i,i≠0→K 0 i≠0) :
    ∀ i,‖bowtieRelativeGauge K Q i‖=1 := by
  intro i
  unfold bowtieRelativeGauge
  by_cases hi:i=0
  · simp [hi]
  · rw [if_neg hi,norm_div,←hn i hi]
    exact div_self (norm_ne_zero_iff.mpr (hroot i hi))

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_relative_gauge_root (K Q:Matrix (Fin 5) (Fin 5) ℂ)
    (hroot:∀ i,i≠0→K 0 i≠0) (i:Fin 5) (hi:i≠0) :
    finiteDiagonalGauge (bowtieRelativeGauge K Q) K 0 i=Q 0 i := by
  rw [finite_diagonal_gauge_entry]
  have hz:bowtieRelativeGauge K Q 0=1:=by simp [bowtieRelativeGauge]
  have hw:bowtieRelativeGauge K Q i=Q 0 i/K 0 i:=if_neg hi
  rw [hz,map_one,one_mul,hw,mul_comm,div_mul_cancel₀ _ (hroot i hi)]

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
def bowtieCrossZeros (K:Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  K 1 3=0 ∧ K 1 4=0 ∧ K 2 3=0 ∧ K 2 4=0

set_option maxHeartbeats 800000 in
/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_gauge_from_exact_cycles (K Q:Matrix (Fin 5) (Fin 5) ℂ)
    (hK:K.IsHermitian) (hQ:Q.IsHermitian)
    (hm:∀ C:Finset (Fin 5),principalMinor K C=principalMinor Q C)
    (hroot:∀ i,i≠0→Q 0 i≠0) (hz:bowtieCrossZeros Q)
    (hL:finiteTripleLoop K 0 1 2=finiteTripleLoop Q 0 1 2)
    (hR:finiteTripleLoop K 0 3 4=finiteTripleLoop Q 0 3 4) :
    ∃ d:Fin 5→ℂ,(∀ i,‖d i‖=1)∧finiteDiagonalGauge d K=Q := by
  obtain ⟨hd,hn⟩:=hermitian_equal_minors_entries K Q hK hQ hm
  have hkroot(i:Fin 5) (hi:i≠0):K 0 i≠0:=by
    intro e
    have hh:=hn 0 i hi.symm
    rw [e,norm_zero] at hh
    exact hroot i hi (norm_eq_zero.mp hh.symm)
  let d:=bowtieRelativeGauge K Q
  have hdu:∀ i,‖d i‖=1:=bowtie_relative_gauge_unit K Q (fun i hi=>hn 0 i hi.symm) hkroot
  let M:=finiteDiagonalGauge d K
  have hM:M.IsHermitian:=finite_gauge_hermitian d K hK
  have hMmin(C:Finset (Fin 5)):principalMinor M C=principalMinor Q C:=
    (finite_diagonal_gauge_minor d hdu K C).trans (hm C)
  obtain ⟨hMd,hMn⟩:=hermitian_equal_minors_entries M Q hM hQ hMmin
  have hr(i:Fin 5) (hi:i≠0):M 0 i=Q 0 i:=bowtie_relative_gauge_root K Q hkroot i hi
  have hr'(i:Fin 5) (hi:i≠0):M i 0=Q i 0:=by
    rw [←hM.apply i 0,←hQ.apply i 0,hr i hi]
  have hroot'(i:Fin 5) (hi:i≠0):Q i 0≠0:=by
    rw [←hQ.apply i 0]; exact (map_ne_zero (starRingEnd ℂ)).mpr (hroot i hi)
  have hcorn(i j:Fin 5) (hi:i≠0) (hj:j≠0)
      (hc:finiteTripleLoop K 0 i j=finiteTripleLoop Q 0 i j):M i j=Q i j:=by
    have he:finiteTripleLoop M 0 i j=finiteTripleLoop Q 0 i j:=
      (finite_triple_gauge_invariant K d hdu 0 i j).trans hc
    unfold finiteTripleLoop at he
    rw [hr i hi,hr' j hj] at he
    exact mul_left_cancel₀ (hroot i hi) (mul_right_cancel₀ (hroot' j hj) he)
  have hl:M 1 2=Q 1 2:=hcorn 1 2 (by decide) (by decide) hL
  have hrr:M 3 4=Q 3 4:=hcorn 3 4 (by decide) (by decide) hR
  have flip(i j:Fin 5) (h:M i j=Q i j):M j i=Q j i:=by
    rw [←hM.apply j i,←hQ.apply j i,h]
  have hzero(i j:Fin 5) (hij:i≠j) (e:Q i j=0):M i j=Q i j:=by
    rw [e];exact norm_eq_zero.mp (by rw [hMn i j hij,e,norm_zero])
  have h13:=hzero 1 3 (by decide) hz.1
  have h14:=hzero 1 4 (by decide) hz.2.1
  have h23:=hzero 2 3 (by decide) hz.2.2.1
  have h24:=hzero 2 4 (by decide) hz.2.2.2
  refine ⟨d,hdu,?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact hMd 0
  · exact hr 1 (by decide)
  · exact hr 2 (by decide)
  · exact hr 3 (by decide)
  · exact hr 4 (by decide)
  · exact hr' 1 (by decide)
  · exact hMd 1
  · exact hl
  · exact h13
  · exact h14
  · exact hr' 2 (by decide)
  · exact flip 1 2 hl
  · exact hMd 2
  · exact h23
  · exact h24
  · exact hr' 3 (by decide)
  · exact flip 1 3 h13
  · exact flip 2 3 h23
  · exact hMd 3
  · exact hrr
  · exact hr' 4 (by decide)
  · exact flip 1 4 h14
  · exact flip 2 4 h24
  · exact flip 3 4 hrr
  · exact hMd 4

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem finite_entry_conj_hermitian {ι:Type*} (K:Matrix ι ι ℂ) (hK:K.IsHermitian) :
    (finiteEntryConjugate K).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (conj (K j i))=conj (K i j)
  rw [Complex.conj_conj]
  exact (hK.apply j i).symm

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_general_cover (K Q:Matrix (Fin 5) (Fin 5) ℂ)
    (hK:K.IsHermitian) (hQ:Q.IsHermitian)
    (hm:∀ C:Finset (Fin 5),principalMinor K C=principalMinor Q C)
    (hroot:∀ i,i≠0→Q 0 i≠0) (hz:bowtieCrossZeros Q)
    (hreal:conj (finiteTripleLoop Q 0 1 2)=finiteTripleLoop Q 0 1 2) :
    ∃ d:Fin 5→ℂ,(∀ i,‖d i‖=1)∧
      (finiteDiagonalGauge d K=Q ∨ finiteDiagonalGauge d K=finiteEntryConjugate Q) := by
  have hL:=finite_triple_minor_choices K Q hK hQ hm 0 1 2 (by decide) (by decide) (by decide)
  have hR:=finite_triple_minor_choices K Q hK hQ hm 0 3 4 (by decide) (by decide) (by decide)
  have hl:=hL.elim id (fun h=>h.trans hreal)
  rcases hR with hr|hr
  · obtain ⟨d,hd,h⟩:=bowtie_gauge_from_exact_cycles K Q hK hQ hm hroot hz hl hr
    exact ⟨d,hd,Or.inl h⟩
  · let P:=finiteEntryConjugate Q
    have hP:P.IsHermitian:=finite_entry_conj_hermitian Q hQ
    have hpm(C:Finset (Fin 5)):principalMinor K C=principalMinor P C:=
      (hm C).trans (principal_minor_entry_conj Q hQ C).symm
    have hpr(i:Fin 5) (hi:i≠0):P 0 i≠0:=(map_ne_zero (starRingEnd ℂ)).mpr (hroot i hi)
    have hpz:bowtieCrossZeros P:=by
      obtain ⟨a,b,c,d⟩:=hz
      exact ⟨by change conj (Q 1 3)=0;rw [a,map_zero],
        by change conj (Q 1 4)=0;rw [b,map_zero],
        by change conj (Q 2 3)=0;rw [c,map_zero],
        by change conj (Q 2 4)=0;rw [d,map_zero]⟩
    have hpl:finiteTripleLoop K 0 1 2=finiteTripleLoop P 0 1 2:=by
      rw [finite_triple_conj,hreal];exact hl
    have hphr:finiteTripleLoop K 0 3 4=finiteTripleLoop P 0 3 4:=by
      rw [finite_triple_conj];exact hr
    obtain ⟨d,hd,h⟩:=bowtie_gauge_from_exact_cycles K P hK hP hpm hpr hpz hpl hphr
    exact ⟨d,hd,Or.inr h⟩

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_general_distinct (Q:Matrix (Fin 5) (Fin 5) ℂ)
    (hn:conj (finiteTripleLoop Q 0 3 4)≠finiteTripleLoop Q 0 3 4) :
    ∀ d:Fin 5→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d Q≠finiteEntryConjugate Q := by
  intro d hd h
  have he:=finite_triple_gauge_invariant Q d hd 0 3 4
  rw [h,finite_triple_conj] at he
  exact hn he

/-- Math Workspace anchor: h-0c93c4fc23e804ac。实际有限图主子式与相位分类。 -/
theorem bowtie_one_real_general_actual {Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ (Fin 5)) (hg:HasGaussianLaw A μ)
    (hm:∀ i,(∫ p,(A p).ofLp i ∂μ)=0)
    (hp:∀ i j,(∫ p,(A p).ofLp i*(A p).ofLp j ∂μ)=0)
    (hroot:∀ i,i≠0→finiteRowCovariance μ A 0 i≠0) (hz:bowtieCrossZeros (finiteRowCovariance μ A))
    (hreal:conj (finiteTripleLoop (finiteRowCovariance μ A) 0 1 2)=
      finiteTripleLoop (finiteRowCovariance μ A) 0 1 2)
    (hn:conj (finiteTripleLoop (finiteRowCovariance μ A) 0 3 4)≠
      finiteTripleLoop (finiteRowCovariance μ A) 0 3 4) :
    (∃ B:Ω→EuclideanSpace ℂ (Fin 5),ProperHilbertGaussian μ B ∧
      finiteRowCovariance μ B=finiteEntryConjugate (finiteRowCovariance μ A) ∧
      finiteIntensityLaw μ B=finiteIntensityLaw μ A) ∧
    (∀ C:Ω'→EuclideanSpace ℂ (Fin 5),ProperHilbertGaussian ν C→
      finiteIntensityLaw ν C=finiteIntensityLaw μ A→
      ∃ d:Fin 5→ℂ,(∀ i,‖d i‖=1)∧
        (finiteDiagonalGauge d (finiteRowCovariance ν C)=finiteRowCovariance μ A ∨
          finiteDiagonalGauge d (finiteRowCovariance ν C)=finiteEntryConjugate (finiteRowCovariance μ A))) ∧
    (∀ d:Fin 5→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d (finiteRowCovariance μ A)≠
        finiteEntryConjugate (finiteRowCovariance μ A)) := by
  have hA:=finite_gaussian_source_hypotheses A hg hm hp
  let B:=fun p=>finiteFieldConjCLM (A p)
  have hB:ProperHilbertGaussian μ B:=finiteField_source_conj_proper A hg hm hp
  have hcov:=finiteField_conj_covariance (μ:=μ) A
  refine ⟨⟨B,hB,hcov,(finite_gaussian_conj_law A B hA hB hcov).symm⟩,?_,
    bowtie_one_real_general_distinct _ hn⟩
  intro C hC h
  exact bowtie_one_real_general_cover _ _ (finite_row_cov_psd C hC.memLp).isHermitian
    (finite_row_cov_psd A hA.memLp).isHermitian ((finite_joint_gaussian_law_iff_minors C A hC hA).mp h)
    hroot hz hreal

end MathLibrary.OpticalCoherence

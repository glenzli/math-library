import MathLibrary.OpticalCoherence.SharedEdgeCycleDeterminant

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
def bowtieLeafDet (a x y:ℂ) : ℂ := (1+x)*(1+y)-a*conj a*x*y

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
def bowtieLeafCorrection (a x y:ℂ) : ℂ := x*(1+y)+y*(1+x)-(a+conj a)*x*y

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
def bowtieArrowMatrix {R:Type*} [Zero R]
    (d₀ d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ a₁₂ a₂₁ b₃₄ b₄₃:R) : Matrix (Fin 5) (Fin 5) R :=
  !![d₀,p₁,p₂,p₃,p₄;q₁,d₁,a₁₂,0,0;q₂,a₂₁,d₂,0,0;q₃,0,0,d₃,b₃₄;q₄,0,0,b₄₃,d₄]

set_option maxHeartbeats 1500000 in
/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_arrow_det {R:Type*} [CommRing R]
    (d₀ d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ a₁₂ a₂₁ b₃₄ b₄₃:R) :
    (bowtieArrowMatrix d₀ d₁ d₂ d₃ d₄ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ a₁₂ a₂₁ b₃₄ b₄₃).det=
      d₀*(d₁*d₂-a₁₂*a₂₁)*(d₃*d₄-b₃₄*b₄₃)-
      (p₁*q₁*d₂+p₂*q₂*d₁-p₁*a₁₂*q₂-p₂*a₂₁*q₁)*(d₃*d₄-b₃₄*b₄₃)-
      (p₃*q₃*d₄+p₄*q₄*d₃-p₃*b₃₄*q₄-p₄*b₄₃*q₃)*(d₁*d₂-a₁₂*a₂₁) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ]
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  simp [bowtieArrowMatrix,Fin.succAbove]
  ring

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_actual_weighted_det (r:ℝ) (a b:ℂ) (t:Fin 5→ℂ) :
    principalDetPolynomial (bowtieMatrix r a b) t=
      (1+t 0)*bowtieLeafDet a (t 1) (t 2)*bowtieLeafDet b (t 3) (t 4)-
      (r:ℂ)^2*t 0*bowtieLeafCorrection a (t 1) (t 2)*bowtieLeafDet b (t 3) (t 4)-
      (r:ℂ)^2*t 0*bowtieLeafCorrection b (t 3) (t 4)*bowtieLeafDet a (t 1) (t 2) := by
  unfold principalDetPolynomial
  have hm:1+bowtieMatrix r a b*Matrix.diagonal t=
    bowtieArrowMatrix (1+t 0) (1+t 1) (1+t 2) (1+t 3) (1+t 4)
      ((r:ℂ)*t 1) ((r:ℂ)*t 2) ((r:ℂ)*t 3) ((r:ℂ)*t 4)
      ((r:ℂ)*t 0) ((r:ℂ)*t 0) ((r:ℂ)*t 0) ((r:ℂ)*t 0)
      (a*t 2) (conj a*t 1) (b*t 4) (conj b*t 3) := by
    ext i j
    simp only [Matrix.add_apply,Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [bowtieMatrix,bowtieArrowMatrix]
  rw [hm,bowtie_arrow_det]
  have ha:(1+t 1)*(1+t 2)-a*t 2*(conj a*t 1)=bowtieLeafDet a (t 1) (t 2):=by
    unfold bowtieLeafDet;ring
  have hb:(1+t 3)*(1+t 4)-b*t 4*(conj b*t 3)=bowtieLeafDet b (t 3) (t 4):=by
    unfold bowtieLeafDet;ring
  have hc:(r:ℂ)*t 1*((r:ℂ)*t 0)*(1+t 2)+(r:ℂ)*t 2*((r:ℂ)*t 0)*(1+t 1)-
      (r:ℂ)*t 1*(a*t 2)*((r:ℂ)*t 0)-(r:ℂ)*t 2*(conj a*t 1)*((r:ℂ)*t 0)=
      (r:ℂ)^2*t 0*bowtieLeafCorrection a (t 1) (t 2):=by unfold bowtieLeafCorrection;ring
  have hd:(r:ℂ)*t 3*((r:ℂ)*t 0)*(1+t 4)+(r:ℂ)*t 4*((r:ℂ)*t 0)*(1+t 3)-
      (r:ℂ)*t 3*(b*t 4)*((r:ℂ)*t 0)-(r:ℂ)*t 4*(conj b*t 3)*((r:ℂ)*t 0)=
      (r:ℂ)^2*t 0*bowtieLeafCorrection b (t 3) (t 4):=by unfold bowtieLeafCorrection;ring
  rw [ha,hb,hc,hd]

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_leaf_det_conj (a x y:ℂ) : bowtieLeafDet (conj a) x y=bowtieLeafDet a x y:=by
  simp [bowtieLeafDet,mul_comm (conj a) a]

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_leaf_correction_conj (a x y:ℂ) :
    bowtieLeafCorrection (conj a) x y=bowtieLeafCorrection a x y:=by
  simp [bowtieLeafCorrection,add_comm (conj a) a]

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_left_conj_weighted_det (r:ℝ) (a b:ℂ) (t:Fin 5→ℂ) :
    principalDetPolynomial (bowtieMatrix r (conj a) b) t=principalDetPolynomial (bowtieMatrix r a b) t := by
  rw [bowtie_actual_weighted_det,bowtie_actual_weighted_det,bowtie_leaf_det_conj,bowtie_leaf_correction_conj]

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_right_conj_weighted_det (r:ℝ) (a b:ℂ) (t:Fin 5→ℂ) :
    principalDetPolynomial (bowtieMatrix r a (conj b)) t=principalDetPolynomial (bowtieMatrix r a b) t := by
  rw [bowtie_actual_weighted_det,bowtie_actual_weighted_det,bowtie_leaf_det_conj,bowtie_leaf_correction_conj]

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_left_conj_all_minors (r:ℝ) (a b:ℂ) (B:Finset (Fin 5)) :
    principalMinor (bowtieMatrix r (conj a) b) B=principalMinor (bowtieMatrix r a b) B :=
  (principal_det_equal_iff_minors _ _).mp (bowtie_left_conj_weighted_det r a b) B

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_right_conj_all_minors (r:ℝ) (a b:ℂ) (B:Finset (Fin 5)) :
    principalMinor (bowtieMatrix r a (conj b)) B=principalMinor (bowtieMatrix r a b) B :=
  (principal_det_equal_iff_minors _ _).mp (bowtie_right_conj_weighted_det r a b) B

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_hermitian (r:ℝ) (a b:ℂ) : (bowtieMatrix r a b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [bowtieMatrix]

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_small_posdef (a b:ℂ) (ha:‖a‖≤1/5) (hb:‖b‖≤1/5) :
    (bowtieMatrix (1/5) a b).PosDef := by
  refine finite_unit_diag_offdiag_pd _ (bowtie_hermitian _ _ _) ?_ (1/5) (by norm_num) ?_
  · intro i
    fin_cases i <;> simp [bowtieMatrix]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [bowtieMatrix,Complex.norm_conj] at * <;> assumption

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
def finiteTripleLoop {ι:Type*} (K:Matrix ι ι ℂ) (i j k:ι) : ℂ :=
  K i j*K j k*K k i

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem finite_triple_gauge_invariant {ι:Type*} [Fintype ι] [DecidableEq ι] (K:Matrix ι ι ℂ)
    (d:ι→ℂ) (hd:∀ i,‖d i‖=1) (i j k:ι) :
    finiteTripleLoop (finiteDiagonalGauge d K) i j k=finiteTripleLoop K i j k := by
  have h(v:ι):d v*conj (d v)=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hd v];norm_num
  unfold finiteTripleLoop
  simp only [finite_diagonal_gauge_entry]
  calc
    _=(K i j*K j k*K k i)*(d i*conj (d i))*(d j*conj (d j))*(d k*conj (d k)):=by ring
    _=_:=by rw [h,h,h];simp

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem finite_triple_conj {ι:Type*} (K:Matrix ι ι ℂ) (i j k:ι) :
    finiteTripleLoop (finiteEntryConjugate K) i j k=conj (finiteTripleLoop K i j k) := by
  simp [finiteTripleLoop,finiteEntryConjugate,map_mul]

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_loop_left (r:ℝ) (a b:ℂ) :
    finiteTripleLoop (bowtieMatrix r a b) 0 1 2=(r:ℂ)^2*a := by
  change (r:ℂ)*a*(r:ℂ)=_
  ring

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_loop_right (r:ℝ) (a b:ℂ) :
    finiteTripleLoop (bowtieMatrix r a b) 0 3 4=(r:ℂ)^2*b := by
  change (r:ℂ)*b*(r:ℂ)=_
  ring

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_independent_flip_not_gauge (a b:ℂ) (ha:a≠conj a) (hb:b≠conj b) :
    (∀ d:Fin 5→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d (bowtieMatrix (1/5) a b)≠bowtieMatrix (1/5) (conj a) b) ∧
    (∀ d:Fin 5→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d (finiteEntryConjugate (bowtieMatrix (1/5) a b))≠
        bowtieMatrix (1/5) (conj a) b) := by
  constructor
  · intro d hd he
    have hh:=finite_triple_gauge_invariant (bowtieMatrix (1/5) a b) d hd 0 1 2
    rw [he,bowtie_loop_left,bowtie_loop_left] at hh
    exact ha ((mul_left_cancel₀ (by norm_num : (((1/5:ℝ):ℂ)^2)≠0)) hh).symm
  · intro d hd he
    have hh:=finite_triple_gauge_invariant (finiteEntryConjugate (bowtieMatrix (1/5) a b)) d hd 0 3 4
    rw [he,bowtie_loop_right,finite_triple_conj,bowtie_loop_right,map_mul,map_pow,Complex.conj_ofReal] at hh
    exact hb ((mul_left_cancel₀ (by norm_num : (((1/5:ℝ):ℂ)^2)≠0)) hh)

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem graph_phase_nonreal_small (θ:ℝ) (hθ:0<Real.sin θ) :
    graphPhaseEdge (1/5) θ≠conj (graphPhaseEdge (1/5) θ) := by
  have hi:0<(graphPhaseEdge (1/5) θ).im:=by
    simp [graphPhaseEdge,Complex.mul_im,Complex.exp_im]
    exact hθ
  intro h
  have hh:=congrArg Complex.im h
  rw [Complex.conj_im] at hh
  linarith

/-- Math Workspace anchor: h-c8b34c8fd42d44f9。实际有限图主子式与相位分类。 -/
theorem bowtie_example_two_real_laws {Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ (Fin 5)) (B:Ω'→EuclideanSpace ℂ (Fin 5))
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B)
    (hKA:finiteRowCovariance μ A=bowtieMatrix (1/5) (graphPhaseEdge (1/5) (Real.pi/3)) (graphPhaseEdge (1/5) (Real.pi/4)))
    (hKB:finiteRowCovariance ν B=bowtieMatrix (1/5) (graphPhaseEdge (1/5) (-(Real.pi/3))) (graphPhaseEdge (1/5) (Real.pi/4))) :
    (finiteRowCovariance μ A).PosDef ∧ (finiteRowCovariance ν B).PosDef ∧
    finiteIntensityLaw μ A=finiteIntensityLaw ν B ∧
    (∀ d:Fin 5→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d (finiteRowCovariance μ A)≠finiteRowCovariance ν B) ∧
    (∀ d:Fin 5→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d (finiteEntryConjugate (finiteRowCovariance μ A))≠finiteRowCovariance ν B) := by
  let a:=graphPhaseEdge (1/5) (Real.pi/3)
  let b:=graphPhaseEdge (1/5) (Real.pi/4)
  have ha:‖a‖=1/5:=by rw [show ‖a‖=|1/5| from graph_phase_edge_norm _ _];norm_num
  have hb:‖b‖=1/5:=by rw [show ‖b‖=|1/5| from graph_phase_edge_norm _ _];norm_num
  have hflip:finiteRowCovariance ν B=bowtieMatrix (1/5) (conj a) b:=by
    rw [hKB]
    rw [show conj a=graphPhaseEdge (1/5) (-(Real.pi/3)) from graph_phase_edge_conj _ _]
  have hrealA:a≠conj a:=graph_phase_nonreal_small _ (by rw [Real.sin_pi_div_three];positivity)
  have hrealB:b≠conj b:=graph_phase_nonreal_small _ (by rw [Real.sin_pi_div_four];positivity)
  change finiteRowCovariance μ A=bowtieMatrix (1/5) a b at hKA
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hKA]
    exact bowtie_small_posdef a b ha.le hb.le
  · rw [hflip]
    exact bowtie_small_posdef _ b (by simpa using ha.le) hb.le
  · apply (finite_joint_gaussian_law_iff_minors A B hA hB).mpr
    rw [hKA,hflip]
    exact fun C=>(bowtie_left_conj_all_minors (1/5) a b C).symm
  · rw [hKA,hflip]
    exact (bowtie_independent_flip_not_gauge a b hrealA hrealB).1
  · rw [hKA,hflip]
    exact (bowtie_independent_flip_not_gauge a b hrealA hrealB).2

end MathLibrary.OpticalCoherence

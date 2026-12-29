import MathLibrary.OpticalCoherence.BowtieDeterminant

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem finite_unit_diag_offdiag_pd {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:Matrix ι ι ℂ) (hK:K.IsHermitian) (hdiag:∀ i,K i i=1)
    (r:ℝ) (hr:((Fintype.card ι-1:ℕ):ℝ)*r<1)
    (hbound:∀ i j,i≠j→‖K i j‖≤r) : K.PosDef := by
  apply hK.posDef_iff_eigenvalues_pos.mpr
  intro i
  let v:ι→ℂ:=(hK.eigenvectorBasis i).ofLp
  have hv:v≠0:=by
    intro hz
    have h0:hK.eigenvectorBasis i=0:=WithLp.ofLp_injective 2 hz
    have hn:=hK.eigenvectorBasis.norm_eq_one i
    rw [h0,norm_zero] at hn
    norm_num at hn
  have he:Module.End.HasEigenvalue (Matrix.toLin' K) (hK.eigenvalues i:ℂ):=
    Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (by
        rw [Matrix.toLin'_apply]
        exact hK.mulVec_eigenvectorBasis i),hv⟩)
  obtain ⟨k,hk⟩:=eigenvalue_mem_ball he
  rw [mem_closedBall_iff_norm,hdiag,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hk
  have hb:(∑ j∈Finset.univ.erase k,‖K k j‖)≤((Fintype.card ι-1:ℕ):ℝ)*r:=by
    calc
      _≤∑ _j∈Finset.univ.erase k,r:=Finset.sum_le_sum fun j hj=>hbound k j (Ne.symm (Finset.mem_erase.mp hj).1)
      _=_:=by rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,nsmul_eq_mul]
  have hh:|hK.eigenvalues i-1|<1:=lt_of_le_of_lt (hk.trans hb) hr
  linarith [(abs_lt.mp hh).1]

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
def sharedEdgeMatrix (r:ℝ) (a b:ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,r,r,r;r,1,a,b;r,conj a,1,0;r,conj b,0,1]

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem shared_edge_det_polynomial (r:ℝ) (a b:ℂ) :
    (sharedEdgeMatrix r a b).det=
      (1-2*(r:ℂ)^2)*(1-a*conj a-b*conj b)-
        (r:ℂ)^2*(1-a-b)*(1-conj a-conj b) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  simp [sharedEdgeMatrix,Fin.succAbove]
  ring

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem graph_phase_cross_product (r α β:ℝ) :
    graphPhaseEdge r α*conj (graphPhaseEdge r β)=graphPhaseEdge (r*r) (α-β) := by
  rw [graph_phase_edge_conj]
  unfold graphPhaseEdge
  rw [show (r:ℂ)*Complex.exp ((α:ℂ)*Complex.I)*((r:ℂ)*Complex.exp ((↑(-β):ℂ)*Complex.I))=
    (r:ℂ)*(r:ℂ)*(Complex.exp ((α:ℂ)*Complex.I)*Complex.exp ((↑(-β):ℂ)*Complex.I)) from by ring,
    ←Complex.exp_add,Complex.ofReal_mul]
  congr 1
  congr 1
  push_cast
  ring

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem graph_phase_cross_re (r α β:ℝ) :
    graphPhaseEdge r α*conj (graphPhaseEdge r β)+graphPhaseEdge r β*conj (graphPhaseEdge r α)=
      2*(r:ℂ)^2*(Real.cos (β-α):ℂ) := by
  have h:=graph_phase_edge_re (r*r) (α-β)
  rw [←graph_phase_cross_product] at h
  simp only [map_mul,Complex.conj_conj] at h
  rw [show β-α=-(α-β) by ring,Real.cos_neg]
  push_cast at h ⊢
  linear_combination h

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem shared_edge_det_phase (r α β:ℝ) :
    (sharedEdgeMatrix r (graphPhaseEdge r α) (graphPhaseEdge r β)).det=
      1-5*(r:ℂ)^2+2*(r:ℂ)^4+
      2*(r:ℂ)^3*((Real.cos α:ℂ)+(Real.cos β:ℂ))-
      2*(r:ℂ)^4*(Real.cos (β-α):ℂ) := by
  rw [shared_edge_det_polynomial,graph_phase_edge_sq,graph_phase_edge_sq]
  have ha:=graph_phase_edge_re r α
  have hb:=graph_phase_edge_re r β
  have hc:=graph_phase_cross_re r α β
  have hs: (1-graphPhaseEdge r α-graphPhaseEdge r β)*
      (1-conj (graphPhaseEdge r α)-conj (graphPhaseEdge r β))=
      1-(graphPhaseEdge r α+conj (graphPhaseEdge r α))-
        (graphPhaseEdge r β+conj (graphPhaseEdge r β))+
        graphPhaseEdge r α*conj (graphPhaseEdge r α)+graphPhaseEdge r β*conj (graphPhaseEdge r β)+
        (graphPhaseEdge r α*conj (graphPhaseEdge r β)+graphPhaseEdge r β*conj (graphPhaseEdge r α)):=by ring
  rw [mul_assoc ((r:ℂ)^2),hs,ha,hb,hc,graph_phase_edge_sq,graph_phase_edge_sq]
  ring

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem shared_edge_det_flip (r α β:ℝ) :
    (sharedEdgeMatrix r (graphPhaseEdge r (-α)) (graphPhaseEdge r β)).det-
      (sharedEdgeMatrix r (graphPhaseEdge r α) (graphPhaseEdge r β)).det=
        (4*(r^4)*Real.sin α*Real.sin β:ℝ) := by
  rw [shared_edge_det_phase,shared_edge_det_phase,Real.cos_neg,sub_neg_eq_add,Real.cos_add,Real.cos_sub]
  push_cast
  ring

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem shared_edge_hermitian (r:ℝ) (a b:ℂ) : (sharedEdgeMatrix r a b).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sharedEdgeMatrix]

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem shared_edge_example_posdef (α β:ℝ) :
    (sharedEdgeMatrix (1/5) (graphPhaseEdge (1/5) α) (graphPhaseEdge (1/5) β)).PosDef := by
  refine finite_unit_diag_offdiag_pd _ (shared_edge_hermitian _ _ _) ?_ (1/5) (by norm_num) ?_
  · intro i
    fin_cases i <;> simp [sharedEdgeMatrix]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      norm_num [sharedEdgeMatrix,graph_phase_edge_norm,Complex.norm_conj] at *

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem principal_minor_univ_actual {ι:Type*} [Fintype ι] [DecidableEq ι] (K:Matrix ι ι ℂ) :
    principalMinor K Finset.univ=K.det := by
  letI:Fintype {i:ι//i∈(Finset.univ:Finset ι)}:=Subtype.fintype _
  unfold principalMinor
  exact Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun i:ι=>Finset.mem_univ i)) K

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem shared_edge_example_difference :
    (sharedEdgeMatrix (1/5) (graphPhaseEdge (1/5) (-(Real.pi/3))) (graphPhaseEdge (1/5) (Real.pi/4))).det -
      (sharedEdgeMatrix (1/5) (graphPhaseEdge (1/5) (Real.pi/3)) (graphPhaseEdge (1/5) (Real.pi/4))).det=
        ((Real.sqrt 6/625:ℝ):ℂ) := by
  rw [shared_edge_det_flip,Real.sin_pi_div_three,Real.sin_pi_div_four]
  have hs:Real.sqrt 3*Real.sqrt 2=Real.sqrt 6:=by rw [←Real.sqrt_mul (by norm_num:0≤(3:ℝ))];norm_num
  have he:(4*(1/5:ℝ)^4*(Real.sqrt 3/2)*(Real.sqrt 2/2))=Real.sqrt 6/625:=by rw [←hs];ring
  exact congrArg Complex.ofReal he

/-- Math Workspace anchor: h-9d4759464ce154c5。实际有限图结构与真实主子式行列式。 -/
theorem shared_edge_source_ex04 {Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ (Fin 4)) (B:Ω'→EuclideanSpace ℂ (Fin 4))
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B)
    (hKA:finiteRowCovariance μ A=sharedEdgeMatrix (1/5) (graphPhaseEdge (1/5) (Real.pi/3)) (graphPhaseEdge (1/5) (Real.pi/4)))
    (hKB:finiteRowCovariance ν B=sharedEdgeMatrix (1/5) (graphPhaseEdge (1/5) (-(Real.pi/3))) (graphPhaseEdge (1/5) (Real.pi/4))) :
    (finiteRowCovariance μ A).PosDef ∧ (finiteRowCovariance ν B).PosDef ∧
      (finiteRowCovariance ν B).det-(finiteRowCovariance μ A).det=((Real.sqrt 6/625:ℝ):ℂ) ∧
      0<Real.sqrt 6/625 ∧ finiteIntensityLaw μ A≠finiteIntensityLaw ν B := by
  refine ⟨hKA ▸ shared_edge_example_posdef _ _,hKB ▸ shared_edge_example_posdef _ _,?_,by positivity,?_⟩
  · rw [hKA,hKB]
    exact shared_edge_example_difference
  · intro h
    have hh:=(finite_joint_gaussian_law_iff_minors A B hA hB).mp h Finset.univ
    rw [principal_minor_univ_actual,principal_minor_univ_actual,hKA,hKB] at hh
    have hd:=shared_edge_example_difference
    rw [hh,sub_self] at hd
    have hr:=congrArg Complex.re hd
    rw [Complex.zero_re,Complex.ofReal_re] at hr
    have hp:0<Real.sqrt 6/625:=by positivity
    linarith

end MathLibrary.OpticalCoherence

import MathLibrary.OpticalCoherence.BowtiePhaseClassification
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix SimpleGraph
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
def coherenceSupportGraph {ι:Type*} (K:Matrix ι ι ℂ) (hK:K.IsHermitian) : SimpleGraph ι where
  Adj i j:=i≠j ∧ K i j≠0
  symm:=by
    intro i j h
    refine ⟨h.1.symm,?_⟩
    rw [←hK.apply j i]
    exact (map_ne_zero (starRingEnd ℂ)).mpr h.2
  loopless:=⟨fun _ h=>h.1 rfl⟩

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
def coherenceEdgePhase {ι:Type*} (K:Matrix ι ι ℂ) (i j:ι) : ℂ :=
  conj (K i j)/(‖K i j‖:ℂ)

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_edge_phase_norm {ι:Type*} (K:Matrix ι ι ℂ) (i j:ι) (h:K i j≠0) :
    ‖coherenceEdgePhase K i j‖=1 := by
  unfold coherenceEdgePhase
  rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr h)

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_edge_phase_normalizes {ι:Type*} (K:Matrix ι ι ℂ) (i j:ι) (h:K i j≠0) :
    K i j*coherenceEdgePhase K i j=(‖K i j‖:ℂ) := by
  unfold coherenceEdgePhase
  rw [←mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
def coherenceWalkPhase {ι:Type*} (K:Matrix ι ι ℂ) {G:SimpleGraph ι} :
    {i j:ι}→G.Walk i j→ℂ
  | _,_,.nil=>1
  | i,_,@SimpleGraph.Walk.cons _ _ _ v _ _ p=>coherenceEdgePhase K i v*coherenceWalkPhase K p

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_walk_phase_norm {ι:Type*} (K:Matrix ι ι ℂ) (hK:K.IsHermitian)
    {i j:ι} (p:(coherenceSupportGraph K hK).Walk i j) :
    ‖coherenceWalkPhase K p‖=1 := by
  induction p with
  | nil=>simp [coherenceWalkPhase]
  | @cons u v w h p ih=>
    change ‖coherenceEdgePhase K u v*coherenceWalkPhase K p‖=1
    rw [norm_mul,coherence_edge_phase_norm K u v h.2,ih,mul_one]

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_walk_phase_concat {ι:Type*} (K:Matrix ι ι ℂ) {G:SimpleGraph ι}
    {i j k:ι} (p:G.Walk i j) (h:G.Adj j k) :
    coherenceWalkPhase K (p.concat h)=coherenceWalkPhase K p*coherenceEdgePhase K j k := by
  induction p with
  | nil=>simp [SimpleGraph.Walk.concat_nil,coherenceWalkPhase]
  | cons h' p ih=>simp [SimpleGraph.Walk.concat_cons,coherenceWalkPhase,ih,mul_assoc]

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
def coherenceTreePath {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r i:ι) : G.Walk r i :=
  (hG.existsUnique_path r i).exists.choose

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_path_isPath {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r i:ι) :
    (coherenceTreePath G hG r i).IsPath :=
  (hG.existsUnique_path r i).exists.choose_spec

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
def coherenceTreeGauge {ι:Type*} (K:Matrix ι ι ℂ) (hK:K.IsHermitian)
    (hG:(coherenceSupportGraph K hK).IsTree) (r:ι) : ι→ℂ :=
  fun i=>coherenceWalkPhase K (coherenceTreePath _ hG r i)

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_gauge_unit {ι:Type*} (K:Matrix ι ι ℂ) (hK:K.IsHermitian)
    (hG:(coherenceSupportGraph K hK).IsTree) (r:ι) (i:ι) :
    ‖coherenceTreeGauge K hK hG r i‖=1 :=
  coherence_walk_phase_norm K hK _

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_gauge_edge {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:Matrix ι ι ℂ) (hK:K.IsHermitian) (hG:(coherenceSupportGraph K hK).IsTree)
    (r i j:ι) (h:(coherenceSupportGraph K hK).Adj i j) :
    finiteDiagonalGauge (coherenceTreeGauge K hK hG r) K i j=(‖K i j‖:ℂ) := by
  let G:=coherenceSupportGraph K hK
  let p:=coherenceTreePath G hG r i
  let q:=coherenceTreePath G hG r j
  let d:=coherenceTreeGauge K hK hG r
  have hp:p.IsPath:=coherence_tree_path_isPath G hG r i
  have hq:q.IsPath:=coherence_tree_path_isPath G hG r j
  have hiunit:conj (d i)*d i=1:=by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,coherence_tree_gauge_unit K hK hG r i]
    norm_num
  have hjunit:conj (d j)*d j=1:=by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,coherence_tree_gauge_unit K hK hG r j]
    norm_num
  by_cases hv:i∈q.support
  · have e:q=p.concat h:=hG.isAcyclic.path_concat hp hq h hv
    have hd:d j=d i*coherenceEdgePhase K i j:=by
      change coherenceWalkPhase K q=coherenceWalkPhase K p*coherenceEdgePhase K i j
      rw [e,coherence_walk_phase_concat]
    change finiteDiagonalGauge d K i j=_
    rw [finite_diagonal_gauge_entry,hd]
    calc
      _=(conj (d i)*d i)*(K i j*coherenceEdgePhase K i j):=by ring
      _=_:=by rw [hiunit,one_mul,coherence_edge_phase_normalizes K i j h.2]
  · have hw:j∈p.support:=hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq h hv
    have e:p=q.concat h.symm:=hG.isAcyclic.path_concat hq hp h.symm hw
    have hd:d i=d j*coherenceEdgePhase K j i:=by
      change coherenceWalkPhase K p=coherenceWalkPhase K q*coherenceEdgePhase K j i
      rw [e,coherence_walk_phase_concat]
    have hr:finiteDiagonalGauge d K j i=(‖K j i‖:ℂ):=by
      rw [finite_diagonal_gauge_entry,hd]
      calc
        _=(conj (d j)*d j)*(K j i*coherenceEdgePhase K j i):=by ring
        _=_:=by rw [hjunit,one_mul,coherence_edge_phase_normalizes K j i h.symm.2]
    have he:=finite_gauge_hermitian d K hK
    have hh:‖K j i‖=‖K i j‖:=by rw [←hK.apply j i];exact Complex.norm_conj _
    change finiteDiagonalGauge d K i j=_
    rw [←he.apply i j,hr]
    change conj ((‖K j i‖:ℝ):ℂ)=_
    rw [Complex.conj_ofReal,hh]

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
def treeModulusRepresentative {ι:Type*} [DecidableEq ι] (K:Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j=>if i=j then K i i else (‖K i j‖:ℂ)

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_gauge_representative {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:Matrix ι ι ℂ) (hK:K.IsHermitian) (hG:(coherenceSupportGraph K hK).IsTree)
    (r:ι) : finiteDiagonalGauge (coherenceTreeGauge K hK hG r) K=treeModulusRepresentative K := by
  let d:=coherenceTreeGauge K hK hG r
  ext i j
  change finiteDiagonalGauge d K i j=(if i=j then K i i else (‖K i j‖:ℂ))
  by_cases hij:i=j
  · subst j
    rw [if_pos rfl,finite_diagonal_gauge_entry]
    have hunit:conj (d i)*d i=1:=by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,coherence_tree_gauge_unit K hK hG r i]
      norm_num
    calc
      _=K i i*(conj (d i)*d i):=by ring
      _=_:=by rw [hunit,mul_one]
  · rw [if_neg hij]
    by_cases h:K i j=0
    · rw [finite_diagonal_gauge_entry,h,norm_zero,Complex.ofReal_zero];ring
    · exact coherence_tree_gauge_edge K hK hG r i j ⟨hij,h⟩

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_support_eq_of_minors {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K Q:Matrix ι ι ℂ) (hK:K.IsHermitian) (hQ:Q.IsHermitian)
    (hm:∀ C:Finset ι,principalMinor K C=principalMinor Q C) :
    coherenceSupportGraph K hK=coherenceSupportGraph Q hQ := by
  obtain ⟨_,hn⟩:=hermitian_equal_minors_entries K Q hK hQ hm
  ext i j
  change (i≠j∧K i j≠0)↔(i≠j∧Q i j≠0)
  constructor <;> rintro ⟨hij,h⟩ <;> refine ⟨hij,?_⟩
  · exact norm_ne_zero_iff.mp (by rw [←hn i j hij];exact norm_ne_zero_iff.mpr h)
  · exact norm_ne_zero_iff.mp (by rw [hn i j hij];exact norm_ne_zero_iff.mpr h)

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_representative_eq_of_minors {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K Q:Matrix ι ι ℂ) (hK:K.IsHermitian) (hQ:Q.IsHermitian)
    (hm:∀ C:Finset ι,principalMinor K C=principalMinor Q C) :
    treeModulusRepresentative K=treeModulusRepresentative Q := by
  obtain ⟨hd,hn⟩:=hermitian_equal_minors_entries K Q hK hQ hm
  ext i j
  change (if i=j then K i i else (‖K i j‖:ℂ))=(if i=j then Q i i else (‖Q i j‖:ℂ))
  by_cases hij:i=j
  · simp [hij,hd]
  · simp [hij,hn i j hij]

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem finite_diagonal_gauge_posSemidef {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:Matrix ι ι ℂ) (hK:K.PosSemidef) (d:ι→ℂ) :
    (finiteDiagonalGauge d K).PosSemidef := by
  have h:=hK.conjTranspose_mul_mul_same (Matrix.diagonal d)
  rw [Matrix.diagonal_conjTranspose] at h
  exact h

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_representative_posSemidef {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:Matrix ι ι ℂ) (hK:K.PosSemidef) (hG:(coherenceSupportGraph K hK.isHermitian).IsTree) :
    (treeModulusRepresentative K).PosSemidef := by
  let r:=hG.connected.nonempty.some
  rw [←coherence_tree_gauge_representative K hK.isHermitian hG r]
  exact finite_diagonal_gauge_posSemidef K hK _

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem finite_diagonal_gauge_compose {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:Matrix ι ι ℂ) (d e:ι→ℂ) :
    finiteDiagonalGauge e (finiteDiagonalGauge d K)=finiteDiagonalGauge (fun i=>d i*e i) K := by
  ext i j
  simp only [finite_diagonal_gauge_entry,map_mul]
  ring

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem finite_diagonal_gauge_inverse {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K:Matrix ι ι ℂ) (d:ι→ℂ) (hd:∀ i,‖d i‖=1) :
    finiteDiagonalGauge (fun i=>conj (d i)) (finiteDiagonalGauge d K)=K := by
  rw [finite_diagonal_gauge_compose]
  ext i j
  have h(i:ι):d i*conj (d i)=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hd i];norm_num
  rw [finite_diagonal_gauge_entry,h,h,map_one,one_mul,mul_one]

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_gauge_complete {ι:Type*} [Fintype ι] [DecidableEq ι]
    (K Q:Matrix ι ι ℂ) (hK:K.IsHermitian) (hQ:Q.IsHermitian)
    (hG:(coherenceSupportGraph K hK).IsTree)
    (hm:∀ C:Finset ι,principalMinor K C=principalMinor Q C) :
    ∃ d:ι→ℂ,(∀ i,‖d i‖=1)∧finiteDiagonalGauge d K=Q := by
  have hGQ:(coherenceSupportGraph Q hQ).IsTree:=coherence_support_eq_of_minors K Q hK hQ hm ▸ hG
  let r:=hG.connected.nonempty.some
  let d:=coherenceTreeGauge K hK hG r
  let e:=coherenceTreeGauge Q hQ hGQ r
  have hd(i:ι):‖d i‖=1:=coherence_tree_gauge_unit _ _ _ _ _
  have he(i:ι):‖e i‖=1:=coherence_tree_gauge_unit _ _ _ _ _
  have hsame:finiteDiagonalGauge d K=finiteDiagonalGauge e Q:=by
    rw [coherence_tree_gauge_representative K hK hG r,coherence_tree_gauge_representative Q hQ hGQ r]
    exact coherence_tree_representative_eq_of_minors K Q hK hQ hm
  refine ⟨fun i=>d i*conj (e i),?_,?_⟩
  · intro i
    rw [norm_mul,Complex.norm_conj,hd i,he i,one_mul]
  · rw [←finite_diagonal_gauge_compose,hsame,finite_diagonal_gauge_inverse Q e he]

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_source_ex01 {ι Ω Ω':Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ:Measure Ω} {ν:Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ ι) (B:Ω'→EuclideanSpace ℂ ι)
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B)
    (hG:(coherenceSupportGraph (finiteRowCovariance μ A) (finite_row_cov_psd A hA.memLp).isHermitian).IsTree) :
    (treeModulusRepresentative (finiteRowCovariance μ A)).PosSemidef ∧
    (finiteIntensityLaw μ A=finiteIntensityLaw ν B ↔
     ∃ d:ι→ℂ,(∀ i,‖d i‖=1)∧finiteDiagonalGauge d (finiteRowCovariance μ A)=finiteRowCovariance ν B) ∧
    (finiteIntensityLaw μ A=finiteIntensityLaw ν B→
     treeModulusRepresentative (finiteRowCovariance μ A)=treeModulusRepresentative (finiteRowCovariance ν B)) := by
  let K:=finiteRowCovariance μ A
  let Q:=finiteRowCovariance ν B
  have hK:K.PosSemidef:=finite_row_cov_psd A hA.memLp
  have hQ:Q.PosSemidef:=finite_row_cov_psd B hB.memLp
  refine ⟨coherence_tree_representative_posSemidef K hK hG,?_,?_⟩
  · constructor
    · intro h
      exact coherence_tree_gauge_complete K Q hK.isHermitian hQ.isHermitian hG
        ((finite_joint_gaussian_law_iff_minors A B hA hB).mp h)
    · rintro ⟨d,hd,he⟩
      exact finite_gaussian_gauge_law A B hA hB d hd he.symm
  · intro h
    exact coherence_tree_representative_eq_of_minors K Q hK.isHermitian hQ.isHermitian
      ((finite_joint_gaussian_law_iff_minors A B hA hB).mp h)


/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
def finiteDiagonalGaugeCLM {ι:Type*} [Fintype ι] [DecidableEq ι] (d:ι→ℂ) :
    EuclideanSpace ℂ ι→L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap ((Matrix.toLpLin 2 2) (Matrix.diagonal d))

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem finite_diagonal_gauge_clm_coord {ι:Type*} [Fintype ι] [DecidableEq ι]
    (d:ι→ℂ) (x:EuclideanSpace ℂ ι) (i:ι) :
    (finiteDiagonalGaugeCLM d x).ofLp i=d i*x.ofLp i := by
  change (((Matrix.toLpLin 2 2) (Matrix.diagonal d)) x).ofLp i=_
  rw [Matrix.toLpLin_apply]
  exact Matrix.mulVec_diagonal _ _ _

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem finite_diagonal_gauge_clm_covariance {ι Ω:Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (μ:Measure Ω) (d:ι→ℂ) (A:Ω→EuclideanSpace ℂ ι) :
    finiteRowCovariance μ (fun p=>finiteDiagonalGaugeCLM d (A p))=
      finiteDiagonalGauge d (finiteRowCovariance μ A) := by
  ext i j
  rw [finite_diagonal_gauge_entry]
  simp only [finiteRowCovariance,Matrix.of_apply,finite_diagonal_gauge_clm_coord,map_mul]
  calc
    _=∫ p,conj (d i)*(conj ((A p).ofLp i)*(A p).ofLp j)*d j ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p=>by ring
    _=_ := by
      let f:Ω→ℂ:=fun p=>conj ((A p).ofLp i)*(A p).ofLp j
      change (∫ p,conj (d i)*f p*d j ∂μ)=_
      calc
        _=(∫ p,conj (d i)*f p ∂μ)*d j :=
          integral_mul_const (μ:=μ) (d j) (fun p=>conj (d i)*f p)
        _=_:=congrArg (fun z=>z*d j) (integral_const_mul (μ:=μ) (conj (d i)) f)

/-- Math Workspace anchor: h-52b0a88b7c222c6e。真实有限树路径相位规范与实际Gaussian概率。 -/
theorem coherence_tree_representative_actual_field {ι Ω:Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (A:Ω→EuclideanSpace ℂ ι) (hA:ProperHilbertGaussian μ A)
    (hG:(coherenceSupportGraph (finiteRowCovariance μ A) (finite_row_cov_psd A hA.memLp).isHermitian).IsTree) :
    ∃ B:Ω→EuclideanSpace ℂ ι,ProperHilbertGaussian μ B ∧
      finiteRowCovariance μ B=treeModulusRepresentative (finiteRowCovariance μ A) ∧
      finiteIntensityLaw μ B=finiteIntensityLaw μ A := by
  let K:=finiteRowCovariance μ A
  have hK:K.PosSemidef:=finite_row_cov_psd A hA.memLp
  let r:=hG.connected.nonempty.some
  let d:=coherenceTreeGauge K hK.isHermitian hG r
  have hd:∀ i,‖d i‖=1:=coherence_tree_gauge_unit K hK.isHermitian hG r
  let B:=fun p=>finiteDiagonalGaugeCLM d (A p)
  have hB:ProperHilbertGaussian μ B:=proper_gaussian_linear_map hA (finiteDiagonalGaugeCLM d)
  have hcov:finiteRowCovariance μ B=finiteDiagonalGauge d K:=
    finite_diagonal_gauge_clm_covariance μ d A
  refine ⟨B,hB,hcov.trans (coherence_tree_gauge_representative K hK.isHermitian hG r),?_⟩
  exact (finite_gaussian_gauge_law A B hA hB d hd hcov).symm

end MathLibrary.OpticalCoherence

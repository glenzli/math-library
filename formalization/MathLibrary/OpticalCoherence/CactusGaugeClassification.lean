import MathLibrary.OpticalCoherence.CactusCycleNecessity
import Mathlib.Data.Fintype.Powerset

open Matrix Equiv Finset SimpleGraph MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def matrixPhaseGauge (K Q : Matrix ι ι ℂ) : Prop :=
  ∃ d : ι→ℂ, (∀ i, ‖d i‖=1) ∧ finiteDiagonalGauge d K=Q

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem matrix_phase_gauge_refl (K : Matrix ι ι ℂ) : matrixPhaseGauge K K := by
  refine ⟨fun _=>1,by simp,?_⟩
  ext i j
  rw [finite_diagonal_gauge_entry]
  simp

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem matrix_phase_gauge_symm {K Q : Matrix ι ι ℂ} (h : matrixPhaseGauge K Q) :
    matrixPhaseGauge Q K := by
  obtain ⟨d,hd,he⟩:=h
  exact ⟨fun i=>conj (d i),fun i=>by simp [hd],by rw [←he,finite_diagonal_gauge_inverse K d hd]⟩

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem matrix_phase_gauge_trans {K Q R : Matrix ι ι ℂ}
    (h : matrixPhaseGauge K Q) (h' : matrixPhaseGauge Q R) : matrixPhaseGauge K R := by
  obtain ⟨d,hd,hq⟩:=h
  obtain ⟨e,he,hr⟩:=h'
  refine ⟨fun i=>d i*e i,fun i=>by simp [hd,he],?_⟩
  rw [←finite_diagonal_gauge_compose K d e,hq,hr]

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem matrix_phase_gauge_cycle_product {K Q : Matrix ι ι ℂ}
    (h : matrixPhaseGauge K Q) (c : Equiv.Perm ι) :
    cycleMatrixProduct K c=cycleMatrixProduct Q c := by
  obtain ⟨d,hd,he⟩:=h
  rw [←he,cycle_matrix_product_gauge K c d hd]

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def subTreeMatrixGauge (K : Matrix ι ι ℂ) (T : SimpleGraph ι) (hT : T.IsTree)
    (r : ι) : ι→ℂ :=
  fun i=>coherenceWalkPhase K (coherenceTreePath T hT r i)

omit [Fintype ι] [DecidableEq ι] in
/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem subgraph_walk_phase_unit (K : Matrix ι ι ℂ) (T : SimpleGraph ι)
    (hn : ∀ i j, T.Adj i j→K i j≠0) {i j : ι} (p : T.Walk i j) :
    ‖coherenceWalkPhase K p‖=1 := by
  induction p with
  | nil=>simp [coherenceWalkPhase]
  | @cons u v w h p ih=>
    change ‖coherenceEdgePhase K u v*coherenceWalkPhase K p‖=1
    rw [norm_mul,coherence_edge_phase_norm K u v (hn u v h),ih,mul_one]

omit [Fintype ι] [DecidableEq ι] in
/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem subtree_matrix_gauge_unit (K : Matrix ι ι ℂ) (T : SimpleGraph ι) (hT : T.IsTree)
    (hn : ∀ i j, T.Adj i j→K i j≠0) (r i : ι) : ‖subTreeMatrixGauge K T hT r i‖=1 :=
  subgraph_walk_phase_unit K T hn _

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem subtree_matrix_gauge_edge (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (T : SimpleGraph ι) (hT : T.IsTree) (hn : ∀ i j, T.Adj i j→K i j≠0)
    (r i j : ι) (h : T.Adj i j) :
    finiteDiagonalGauge (subTreeMatrixGauge K T hT r) K i j=(‖K i j‖:ℂ) := by
  let p:=coherenceTreePath T hT r i
  let q:=coherenceTreePath T hT r j
  let d:=subTreeMatrixGauge K T hT r
  have hp:p.IsPath:=coherence_tree_path_isPath T hT r i
  have hq:q.IsPath:=coherence_tree_path_isPath T hT r j
  have hiunit:conj (d i)*d i=1:=(tree_gauge_unit_products d (subtree_matrix_gauge_unit K T hT hn r) i).2
  have hjunit:conj (d j)*d j=1:=(tree_gauge_unit_products d (subtree_matrix_gauge_unit K T hT hn r) j).2
  by_cases hv:i∈q.support
  · have e:q=p.concat h:=hT.isAcyclic.path_concat hp hq h hv
    have hd:d j=d i*coherenceEdgePhase K i j:=by
      change coherenceWalkPhase K q=coherenceWalkPhase K p*coherenceEdgePhase K i j
      rw [e,coherence_walk_phase_concat]
    change finiteDiagonalGauge d K i j=_
    rw [finite_diagonal_gauge_entry,hd]
    calc
      _=(conj (d i)*d i)*(K i j*coherenceEdgePhase K i j):=by ring
      _=_:=by rw [hiunit,one_mul,coherence_edge_phase_normalizes K i j (hn i j h)]
  · have hw:j∈p.support:=hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq h hv
    have e:p=q.concat h.symm:=hT.isAcyclic.path_concat hq hp h.symm hw
    have hd:d i=d j*coherenceEdgePhase K j i:=by
      change coherenceWalkPhase K p=coherenceWalkPhase K q*coherenceEdgePhase K j i
      rw [e,coherence_walk_phase_concat]
    have hr:finiteDiagonalGauge d K j i=(‖K j i‖:ℂ):=by
      rw [finite_diagonal_gauge_entry,hd]
      calc
        _=(conj (d j)*d j)*(K j i*coherenceEdgePhase K j i):=by ring
        _=_:=by rw [hjunit,one_mul,coherence_edge_phase_normalizes K j i (hn j i h.symm)]
    have he:=finite_gauge_hermitian d K hK
    have hh:‖K j i‖=‖K i j‖:=by rw [←hK.apply j i];exact Complex.norm_conj _
    change finiteDiagonalGauge d K i j=_
    rw [←he.apply i j,hr]
    change conj ((‖K j i‖:ℝ):ℂ)=_
    rw [Complex.conj_ofReal,hh]

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem walk_path_chord_cycle (T : SimpleGraph ι) (i j : ι) (p : T.Walk i j)
    (hp : p.IsPath) (hij : i≠j) (hn : ¬T.Adj i j) :
    3 ≤ p.support.length ∧ p.support.formPerm.IsCycle ∧
    p.support.formPerm.support=p.support.toFinset ∧
    p.support.formPerm j=i ∧
    ∀ x∈p.support.formPerm.support, x≠j→T.Adj x (p.support.formPerm x) := by
  have hLen : 2 ≤ p.length := by
    by_contra! h
    have he : p.length=0 ∨ p.length=1 := by omega
    rcases he with he|he
    · exact hij (SimpleGraph.Walk.eq_of_length_eq_zero he)
    · have ha:=p.adj_getVert_succ (i:=0) (by omega)
      rw [SimpleGraph.Walk.getVert_zero,show 0+1=p.length from he.symm,SimpleGraph.Walk.getVert_length] at ha
      exact hn ha
  have hlen : 3 ≤ p.support.length := by rw [SimpleGraph.Walk.length_support];omega
  have hnd:=hp.support_nodup
  have hcs : p.support.formPerm.support=p.support.toFinset := by
    apply List.support_formPerm_of_nodup _ hnd
    intro x hx
    have h:=congrArg List.length hx
    simp at h
    omega
  refine ⟨hlen,List.isCycle_formPerm hnd (by omega),hcs,?_,?_⟩
  · have hh:=List.formPerm_apply_getElem p.support hnd p.length (by rw [p.length_support];omega)
    rw [p.support_getElem_length] at hh
    have hmod : (p.length+1)%p.support.length=0 := by rw [p.length_support,Nat.mod_self]
    simpa only [hmod,p.support_getElem_zero] using hh
  · intro x hx hxj
    rw [hcs,List.mem_toFinset] at hx
    obtain ⟨n,hn',rfl⟩:=List.mem_iff_getElem.mp hx
    have hlt : n<p.length := by
      by_contra! h
      have he:n=p.length:=by rw [p.length_support] at hn';omega
      subst n
      exact hxj p.support_getElem_length
    rw [List.formPerm_apply_lt_getElem p.support hnd n (by rw [p.length_support];omega),
      p.support_getElem_eq_getVert,p.support_getElem_eq_getVert]
    exact p.adj_getVert_succ hlt

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem finite_unit_gauge_norm (K : Matrix ι ι ℂ) (d : ι→ℂ) (hd : ∀ i, ‖d i‖=1) (i j : ι) :
    ‖finiteDiagonalGauge d K i j‖=‖K i j‖ := by
  rw [finite_diagonal_gauge_entry]
  simp [hd]

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem finite_unit_gauge_diag (K : Matrix ι ι ℂ) (d : ι→ℂ) (hd : ∀ i, ‖d i‖=1) (i : ι) :
    finiteDiagonalGauge d K i i=K i i := by
  rw [finite_diagonal_gauge_entry]
  calc
    _=K i i*(conj (d i)*d i):=by ring
    _=_:=by rw [(tree_gauge_unit_products d hd i).2,mul_one]

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem connected_matrix_gauge_complete (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hConn : (coherenceSupportGraph K hK).Connected)
    (hdiag : ∀ i, K i i=Q i i)
    (hnorm : ∀ i j, ‖K i j‖=‖Q i j‖)
    (hcycle : ∀ c, supportedLongCycle K c → cycleMatrixProduct K c=cycleMatrixProduct Q c) :
    matrixPhaseGauge K Q := by
  obtain ⟨T,hsub,hT⟩:=hConn.exists_isTree_le
  let r:=hConn.nonempty.some
  have hnK : ∀ i j, T.Adj i j→K i j≠0 := fun i j h=>(hsub h).2
  have hnQ : ∀ i j, T.Adj i j→Q i j≠0 := fun i j h=>
    norm_ne_zero_iff.mp (by rw [←hnorm];exact norm_ne_zero_iff.mpr (hnK i j h))
  let d:=subTreeMatrixGauge K T hT r
  let e:=subTreeMatrixGauge Q T hT r
  have hd : ∀ i, ‖d i‖=1 := subtree_matrix_gauge_unit K T hT hnK r
  have he : ∀ i, ‖e i‖=1 := subtree_matrix_gauge_unit Q T hT hnQ r
  let M:=finiteDiagonalGauge d K
  let N:=finiteDiagonalGauge e Q
  have htree (i j : ι) (h : T.Adj i j) : M i j=N i j := by
    change finiteDiagonalGauge d K i j=finiteDiagonalGauge e Q i j
    rw [show finiteDiagonalGauge d K i j=(‖K i j‖:ℂ) from subtree_matrix_gauge_edge K hK T hT hnK r i j h,
      show finiteDiagonalGauge e Q i j=(‖Q i j‖:ℂ) from subtree_matrix_gauge_edge Q hQ T hT hnQ r i j h,hnorm]
  have hsame : M=N := by
    ext i j
    by_cases hij:i=j
    · subst j
      change finiteDiagonalGauge d K i i=finiteDiagonalGauge e Q i i
      rw [finite_unit_gauge_diag K d hd,finite_unit_gauge_diag Q e he,hdiag]
    · by_cases ht:T.Adj i j
      · exact htree i j ht
      · by_cases hz:K i j=0
        · have hzQ : Q i j=0 := norm_eq_zero.mp (by rw [←hnorm,hz,norm_zero])
          change finiteDiagonalGauge d K i j=finiteDiagonalGauge e Q i j
          rw [finite_diagonal_gauge_entry,finite_diagonal_gauge_entry,hz,hzQ]
          simp
        · let p:=coherenceTreePath T hT i j
          let c:=p.support.formPerm
          have hp:p.IsPath:=coherence_tree_path_isPath T hT i j
          obtain ⟨hlen,hc,hcs,hcij,hcadj⟩:=walk_path_chord_cycle T i j p hp hij ht
          change 3≤p.support.length at hlen
          change c.IsCycle at hc
          change c.support=p.support.toFinset at hcs
          change c j=i at hcij
          change ∀ x∈c.support,x≠j→T.Adj x (c x) at hcadj
          have hcv : supportedLongCycle K c := by
            refine ⟨hc,?_,?_⟩
            · rwa [hcs,List.toFinset_card_of_nodup hp.support_nodup]
            · intro x hx
              by_cases hxj:x=j
              · subst x
                rw [hcij]
                exact hz
              · exact hnK (c x) x (hcadj x hx hxj).symm
          have hj : j∈c.support := by rw [hcs,List.mem_toFinset]; exact p.end_mem_support
          have hprod : cycleMatrixProduct M c=cycleMatrixProduct N c := by
            change cycleMatrixProduct (finiteDiagonalGauge d K) c=cycleMatrixProduct (finiteDiagonalGauge e Q) c
            rw [cycle_matrix_product_gauge K c d hd,cycle_matrix_product_gauge Q c e he,hcycle c hcv]
          have hrest : (∏ x∈c.support.erase j,M (c x) x)=∏ x∈c.support.erase j,N (c x) x := by
            apply Finset.prod_congr rfl
            intro x hx
            exact htree (c x) x (hcadj x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1).symm
          have hn0 : (∏ x∈c.support.erase j,N (c x) x)≠0 := by
            apply Finset.prod_ne_zero_iff.mpr
            intro x hx
            apply norm_ne_zero_iff.mp
            change ‖finiteDiagonalGauge e Q (c x) x‖≠0
            rw [finite_unit_gauge_norm Q e he, ←hnorm]
            exact norm_ne_zero_iff.mpr (hcv.2.2 x (Finset.mem_erase.mp hx).2)
          unfold cycleMatrixProduct at hprod
          rw [←Finset.mul_prod_erase _ _ hj,←Finset.mul_prod_erase _ _ hj,hrest,hcij] at hprod
          exact mul_right_cancel₀ hn0 hprod
  have hKM : matrixPhaseGauge K M := ⟨d,hd,rfl⟩
  have hQN : matrixPhaseGauge Q N := ⟨e,he,rfl⟩
  rw [←hsame] at hQN
  exact matrix_phase_gauge_trans hKM (matrix_phase_gauge_symm hQN)

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def nonrealCycleClasses (K : Matrix ι ι ℂ) : Finset (Finset (Equiv.Perm ι)) :=
  (Finset.univ.filter fun c : Equiv.Perm ι =>
    supportedLongCycle K c ∧ (cycleMatrixProduct K c).im≠0).image unorientedCycle

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem mem_nonreal_cycle_classes (K : Matrix ι ι ℂ) (C : Finset (Equiv.Perm ι)) :
    C∈nonrealCycleClasses K ↔ ∃ c, supportedLongCycle K c ∧
      (cycleMatrixProduct K c).im≠0 ∧ unorientedCycle c=C := by
  simp [nonrealCycleClasses,and_assoc]

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def covarianceIntensityFiber (K : Matrix ι ι ℂ) :=
  {Q : Matrix ι ι ℂ // Q.PosSemidef ∧ ∀ A : Finset ι, principalMinor K A=principalMinor Q A}

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def intensityGaugeSetoid (K : Matrix ι ι ℂ) : Setoid (covarianceIntensityFiber K) where
  r := fun Q R=>matrixPhaseGauge Q.val R.val
  iseqv := ⟨fun _=>matrix_phase_gauge_refl _,fun h=>matrix_phase_gauge_symm h,
    fun h h'=>matrix_phase_gauge_trans h h'⟩

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def selectedNonrealClasses (K : Matrix ι ι ℂ) (S : Finset (nonrealCycleClasses K)) :
    Set (Finset (Equiv.Perm ι)) :=
  {C| ∃ x∈S,x.val=C}

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem mem_selected_nonreal_class (K : Matrix ι ι ℂ) (S : Finset (nonrealCycleClasses K))
    (x : nonrealCycleClasses K) :
    x.val∈selectedNonrealClasses K S ↔ x∈S := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Subtype.ext he) ▸ hy
  · intro h
    exact ⟨x,h,rfl⟩

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def reversedIntensityFiber (K : Matrix ι ι ℂ) (hK : K.PosSemidef)
    (hD : edgeDisjointCycleSystem K) (S : Finset (nonrealCycleClasses K)) :
    covarianceIntensityFiber K :=
  ⟨cycleReversedMatrix K (selectedNonrealClasses K S),
    cycle_reversed_psd K hK hD _,
    fun A=>(cycle_reversed_principal_minors K hK.isHermitian hD _ A).symm⟩

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def cycleChoiceClass (K : Matrix ι ι ℂ) (hK : K.PosSemidef)
    (hD : edgeDisjointCycleSystem K) (S : Finset (nonrealCycleClasses K)) :
    Quotient (intensityGaugeSetoid K) :=
  Quotient.mk _ (reversedIntensityFiber K hK hD S)

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem cycle_choice_class_injective (K : Matrix ι ι ℂ) (hK : K.PosSemidef)
    (hD : edgeDisjointCycleSystem K) : Function.Injective (cycleChoiceClass K hK hD) := by
  intro S T h
  have he : matrixPhaseGauge (cycleReversedMatrix K (selectedNonrealClasses K S))
      (cycleReversedMatrix K (selectedNonrealClasses K T)) := Quotient.exact h
  ext x
  constructor
  · intro hs
    by_contra! ht
    obtain ⟨c,hc,hIm,hcEq⟩ := (mem_nonreal_cycle_classes K x.val).mp x.prop
    exact cycle_reversal_nonreal_choices_distinct K hD
      (selectedNonrealClasses K S) (selectedNonrealClasses K T) c hc hIm
      (by rw [hcEq,mem_selected_nonreal_class];exact hs)
      (by rw [hcEq,mem_selected_nonreal_class];exact ht) he
  · intro ht
    by_contra! hs
    obtain ⟨c,hc,hIm,hcEq⟩ := (mem_nonreal_cycle_classes K x.val).mp x.prop
    exact cycle_reversal_nonreal_choices_distinct K hD
      (selectedNonrealClasses K T) (selectedNonrealClasses K S) c hc hIm
      (by rw [hcEq,mem_selected_nonreal_class];exact ht)
      (by rw [hcEq,mem_selected_nonreal_class];exact hs) (matrix_phase_gauge_symm he)

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def matrixRecoveredChoices (K Q : Matrix ι ι ℂ) : Finset (nonrealCycleClasses K) :=
  Finset.univ.filter fun x =>
    ∃ c, supportedLongCycle K c ∧ unorientedCycle c=x.val ∧
      cycleMatrixProduct Q c≠cycleMatrixProduct K c

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem same_cycle_class_mismatch_iff (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian) (c d : Equiv.Perm ι)
    (he : unorientedCycle d=unorientedCycle c) :
    (cycleMatrixProduct Q d≠cycleMatrixProduct K d) ↔
      (cycleMatrixProduct Q c≠cycleMatrixProduct K c) := by
  rcases (unoriented_cycle_eq_iff c d).mp he with rfl|rfl
  · rfl
  · rw [cycle_matrix_product_inv Q hQ,cycle_matrix_product_inv K hK]
    exact (starRingEnd ℂ).injective.ne_iff

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem recovered_selection_iff (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian) (hD : edgeDisjointCycleSystem K)
    (hm : ∀ A : Finset ι, principalMinor K A=principalMinor Q A)
    (c : Equiv.Perm ι) (hc : supportedLongCycle K c) :
    unorientedCycle c∈selectedNonrealClasses K (matrixRecoveredChoices K Q) ↔
      cycleMatrixProduct Q c≠cycleMatrixProduct K c := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨d,hd,hde,hmismatch⟩ := (Finset.mem_filter.mp hx).2
    exact (same_cycle_class_mismatch_iff K Q hK hQ c d (hde.trans he)).mp hmismatch
  · intro hne
    have hIm : (cycleMatrixProduct K c).im≠0 := by
      intro hz
      rcases supported_cycle_conjugate_alternative_of_principal_minors K Q hK hQ hD hm c hc with h|h
      · exact hne h
      · apply hne
        rw [h]
        apply Complex.ext
        · simp
        · simp [Complex.conj_im,hz]
    have hx : unorientedCycle c∈nonrealCycleClasses K :=
      (mem_nonreal_cycle_classes K _).mpr ⟨c,hc,hIm,rfl⟩
    refine ⟨⟨unorientedCycle c,hx⟩,?_ ,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,hc,rfl,hne⟩⟩

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem recovered_reversal_gauge_eq (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian) (hD : edgeDisjointCycleSystem K)
    (hConn : (coherenceSupportGraph K hK).Connected)
    (hm : ∀ A : Finset ι, principalMinor K A=principalMinor Q A) :
    matrixPhaseGauge (cycleReversedMatrix K (selectedNonrealClasses K (matrixRecoveredChoices K Q))) Q := by
  let S:=selectedNonrealClasses K (matrixRecoveredChoices K Q)
  let R:=cycleReversedMatrix K S
  have hR : R.IsHermitian := cycle_reversed_hermitian K hK S
  obtain ⟨hdiag,hedge⟩:=hermitian_equal_minors_entries K Q hK hQ hm
  have hnorm : ∀ i j, ‖K i j‖=‖Q i j‖ := by
    intro i j
    by_cases hij:i=j
    · subst j;rw [hdiag]
    · exact hedge i j hij
  have hsupp : coherenceSupportGraph R hR=coherenceSupportGraph K hK :=
    hermitian_support_graph_eq_of_equal_principal_minors R K hR hK
      (cycle_reversed_principal_minors K hK hD S)
  apply connected_matrix_gauge_complete R Q hR hQ (hsupp.symm ▸ hConn)
  · intro i
    exact (cycle_reversed_diag K S i).trans (hdiag i)
  · intro i j
    exact (cycle_reversed_norm K S i j).trans (hnorm i j)
  · intro c hc
    have hcK : supportedLongCycle K c := by
      refine ⟨hc.1,hc.2.1,?_⟩
      intro i hi
      exact norm_ne_zero_iff.mp (by rw [←cycle_reversed_norm K S];exact norm_ne_zero_iff.mpr (hc.2.2 i hi))
    change cycleMatrixProduct (cycleReversedMatrix K S) c=cycleMatrixProduct Q c
    rw [cycle_reversed_product K hD S c hcK]
    by_cases hx:unorientedCycle c∈S
    · rw [if_pos hx]
      have hn := (recovered_selection_iff K Q hK hQ hD hm c hcK).mp hx
      exact ((supported_cycle_conjugate_alternative_of_principal_minors K Q hK hQ hD hm c hcK).resolve_left hn).symm
    · rw [if_neg hx]
      exact (not_ne_iff.mp (fun h=>hx ((recovered_selection_iff K Q hK hQ hD hm c hcK).mpr h))).symm

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem nonreal_cycle_class_iff (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (c : Equiv.Perm ι) (hc : supportedLongCycle K c) :
    unorientedCycle c∈nonrealCycleClasses K ↔ (cycleMatrixProduct K c).im≠0 := by
  constructor
  · intro h
    obtain ⟨d,hd,hIm,hclass⟩:=(mem_nonreal_cycle_classes K _).mp h
    rcases (unoriented_cycle_eq_iff c d).mp hclass with rfl|rfl
    · exact hIm
    · rw [cycle_matrix_product_inv K hK,Complex.conj_im] at hIm
      exact neg_ne_zero.mp hIm
  · intro h
    exact (mem_nonreal_cycle_classes K _).mpr ⟨c,hc,h,rfl⟩

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem cycle_choice_class_surjective (K : Matrix ι ι ℂ) (hK : K.PosSemidef)
    (hD : edgeDisjointCycleSystem K)
    (hConn : (coherenceSupportGraph K hK.isHermitian).Connected) :
    Function.Surjective (cycleChoiceClass K hK hD) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro Q
  refine ⟨matrixRecoveredChoices K Q.val,?_⟩
  apply Quotient.sound
  exact recovered_reversal_gauge_eq K Q.val hK.isHermitian Q.prop.1.isHermitian hD hConn Q.prop.2

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
def cactusChoiceEquiv (K : Matrix ι ι ℂ) (hK : K.PosSemidef)
    (hD : edgeDisjointCycleSystem K)
    (hConn : (coherenceSupportGraph K hK.isHermitian).Connected) :
    Finset (nonrealCycleClasses K) ≃ Quotient (intensityGaugeSetoid K) :=
  Equiv.ofBijective (cycleChoiceClass K hK hD)
    ⟨cycle_choice_class_injective K hK hD,cycle_choice_class_surjective K hK hD hConn⟩

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem cactus_phase_class_count (K : Matrix ι ι ℂ) (hK : K.PosSemidef)
    (hD : edgeDisjointCycleSystem K)
    (hConn : (coherenceSupportGraph K hK.isHermitian).Connected) :
    Nat.card (Quotient (intensityGaugeSetoid K))=2^(nonrealCycleClasses K).card := by
  rw [←Nat.card_congr (cactusChoiceEquiv K hK hD hConn),Nat.card_eq_fintype_card,
    Fintype.card_finset,Fintype.card_coe]

section ActualGaussianFiber
local instance cactusRealInnerEuclidean : InnerProductSpace ℝ (EuclideanSpace ℂ ι) :=
  InnerProductSpace.rclikeToReal ℂ _

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem covariance_fiber_iff_actual_intensity_law {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Ω→EuclideanSpace ℂ ι) (hA : ProperHilbertGaussian μ A) (Q : Matrix ι ι ℂ) :
    (Q.PosSemidef ∧ ∀ C : Finset ι, principalMinor (finiteRowCovariance μ A) C=principalMinor Q C) ↔
    ∃ B : EuclideanSpace ℂ ι→EuclideanSpace ℂ ι,
      ProperHilbertGaussian (stdGaussian (EuclideanSpace ℂ ι)) B ∧
      finiteRowCovariance (stdGaussian (EuclideanSpace ℂ ι)) B=Q ∧
      finiteIntensityLaw (stdGaussian (EuclideanSpace ℂ ι)) B=finiteIntensityLaw μ A := by
  constructor
  · rintro ⟨hQ,hm⟩
    obtain ⟨B,hB,hcov⟩:=gaussian_realizes_every_psd Q hQ
    refine ⟨B,hB,hcov,?_⟩
    apply (finite_joint_gaussian_law_iff_minors B A hB hA).mpr
    intro C
    rw [hcov]
    exact (hm C).symm
  · rintro ⟨B,hB,hcov,hl⟩
    have hQ:=finite_row_cov_psd B hB.memLp
    rw [hcov] at hQ
    refine ⟨hQ,?_⟩
    have hminor:=(finite_joint_gaussian_law_iff_minors B A hB hA).mp hl
    intro C
    rw [←hcov]
    exact (hminor C).symm

/-- Math Workspace anchor: h-55cfc97e6afdb904。实际连通仙人掌图相位规范与真实商分类。 -/
theorem actual_cactus_gaussian_classification {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Ω→EuclideanSpace ℂ ι) (hA : ProperHilbertGaussian μ A)
    (hD : edgeDisjointCycleSystem (finiteRowCovariance μ A))
    (hConn : (coherenceSupportGraph (finiteRowCovariance μ A)
      (finite_row_cov_psd A hA.memLp).isHermitian).Connected) :
    (∀ Q : Matrix ι ι ℂ,
      (Q.PosSemidef ∧ ∀ C : Finset ι, principalMinor (finiteRowCovariance μ A) C=principalMinor Q C) ↔
      ∃ B : EuclideanSpace ℂ ι→EuclideanSpace ℂ ι,
        ProperHilbertGaussian (stdGaussian (EuclideanSpace ℂ ι)) B ∧
        finiteRowCovariance (stdGaussian (EuclideanSpace ℂ ι)) B=Q ∧
        finiteIntensityLaw (stdGaussian (EuclideanSpace ℂ ι)) B=finiteIntensityLaw μ A) ∧
    Function.Bijective (cycleChoiceClass (finiteRowCovariance μ A)
      (finite_row_cov_psd A hA.memLp) hD) ∧
    Nat.card (Quotient (intensityGaugeSetoid (finiteRowCovariance μ A))) =
      2^(nonrealCycleClasses (finiteRowCovariance μ A)).card := by
  let K:=finiteRowCovariance μ A
  have hK:K.PosSemidef:=finite_row_cov_psd A hA.memLp
  exact ⟨covariance_fiber_iff_actual_intensity_law A hA,
    ⟨cycle_choice_class_injective K hK hD,cycle_choice_class_surjective K hK hD hConn⟩,
    cactus_phase_class_count K hK hD hConn⟩

end ActualGaussianFiber
end MathLibrary.OpticalCoherence

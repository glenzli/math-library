import MathLibrary.OpticalCoherence.GaussianPhaseAmbiguity
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Data.List.Permutation

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
def bowtieMatrix (r:ℝ) (a b:ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1,r,r,r,r;r,1,a,0,0;r,conj a,1,0,0;r,0,0,1,b;r,0,0,conj b,1]

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem bowtie_det_polynomial (r:ℝ) (a b:ℂ) :
    (bowtieMatrix r a b).det=(1-a*conj a)*(1-b*conj b)-
      (r:ℂ)^2*(2-a-conj a)*(1-b*conj b)-(r:ℂ)^2*(2-b-conj b)*(1-a*conj a) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ]
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  simp [bowtieMatrix,Fin.succAbove]
  ring

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
def graphPhaseEdge (r θ:ℝ) : ℂ := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem graph_phase_edge_norm (r θ:ℝ) : ‖graphPhaseEdge r θ‖=|r|:=by
  rw [graphPhaseEdge,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem graph_phase_edge_conj (r θ:ℝ) :
    conj (graphPhaseEdge r θ)=graphPhaseEdge r (-θ) := by
  unfold graphPhaseEdge
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj]
  simp [map_mul,Complex.conj_I,mul_neg,neg_mul]

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem graph_phase_edge_sq (r θ:ℝ) :
    graphPhaseEdge r θ*conj (graphPhaseEdge r θ)=(r:ℂ)^2 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,graph_phase_edge_norm,sq_abs,Complex.ofReal_pow]

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem graph_phase_edge_re (r θ:ℝ) :
    graphPhaseEdge r θ+conj (graphPhaseEdge r θ)=2*(r:ℂ)*(Real.cos θ:ℂ) := by
  apply Complex.ext
  · simp [graphPhaseEdge,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    rw [←Complex.ofReal_cos,Complex.ofReal_re]
    ring
  · simp [graphPhaseEdge,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem bowtie_det_source_ex02 (r α β:ℝ) :
    (bowtieMatrix r (graphPhaseEdge r α) (graphPhaseEdge r β)).det=
      1-6*(r:ℂ)^2+5*(r:ℂ)^4+
        2*(r:ℂ)^3*(1-(r:ℂ)^2)*((Real.cos α:ℂ)+(Real.cos β:ℂ)) := by
  rw [bowtie_det_polynomial,graph_phase_edge_sq,graph_phase_edge_sq]
  have ha:2-graphPhaseEdge r α-conj (graphPhaseEdge r α)=2-2*(r:ℂ)*(Real.cos α:ℂ):=by
    rw [sub_sub,graph_phase_edge_re]
  have hb:2-graphPhaseEdge r β-conj (graphPhaseEdge r β)=2-2*(r:ℂ)*(Real.cos β:ℂ):=by
    rw [sub_sub,graph_phase_edge_re]
  rw [ha,hb]
  ring

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem bowtie_full_det_cycle_reversal (r α β:ℝ) :
    (bowtieMatrix r (graphPhaseEdge r (-α)) (graphPhaseEdge r β)).det=
      (bowtieMatrix r (graphPhaseEdge r α) (graphPhaseEdge r β)).det := by
  rw [bowtie_det_source_ex02,bowtie_det_source_ex02,Real.cos_neg]


/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
def bowtieVertexMap (p:List (Fin 5)) (i:Fin 5) : Fin 5 := p.getD i.val 0

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
def bowtieSupportAllowed (i j:Fin 5) : Bool :=
  decide (i=0 ∨ j=0 ∨ (i.val < 3 ∧ j.val < 3) ∨ (2 < i.val ∧ 2 < j.val))

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem bowtie_support_entries (r:ℝ) (a b:ℂ) (hr:r≠0) (ha:a≠0) (hb:b≠0) (i j:Fin 5) :
    bowtieSupportAllowed i j=true ↔ bowtieMatrix r a b i j≠0 := by
  fin_cases i <;> fin_cases j <;> simp [bowtieSupportAllowed,bowtieMatrix,hr,ha,hb]

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
def bowtieEnumerate (n:Nat) (vs:List (Fin 5)) : List (List (Fin 5)) :=
  match n with
  |0=>[[]]
  |n+1=>vs.flatMap fun x=>(bowtieEnumerate n (vs.erase x)).map (x:: ·)

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem bowtie_enumerate_perm (n:Nat) (vs p:List (Fin 5)) (h:vs.length=n) :
    p∈bowtieEnumerate n vs ↔ p.Perm vs := by
  induction n generalizing vs p with
  | zero =>
    have hv:vs=[]:=List.length_eq_zero_iff.mp h
    subst vs
    simp [bowtieEnumerate]
  | succ n ih =>
    constructor
    · intro hp
      rw [bowtieEnumerate,List.mem_flatMap] at hp
      obtain ⟨x,hx,hp⟩:=hp
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      have hl:(vs.erase x).length=n:=by rw [List.length_erase_of_mem hx,h];simp
      exact ((ih _ _ hl).mp hq |>.cons x).trans (List.perm_cons_erase hx).symm
    · intro hp
      cases p with
      | nil => simp at hp;subst vs;simp at h
      | cons x q =>
        have hx:x∈vs:=hp.mem_iff.mp (by simp)
        have hq:q.Perm (vs.erase x):=List.Perm.cons_inv (hp.trans (List.perm_cons_erase hx))
        have hl:(vs.erase x).length=n:=by rw [List.length_erase_of_mem hx,h];simp
        rw [bowtieEnumerate,List.mem_flatMap]
        exact ⟨x,hx,List.mem_map.mpr ⟨q,(ih _ _ hl).mpr hq,rfl⟩⟩

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
def bowtieSupportedPermutations : List (List (Fin 5)) :=
  (bowtieEnumerate 5 [0,1,2,3,4]).filter (fun p=>(List.finRange 5).all fun i=>bowtieSupportAllowed i (bowtieVertexMap p i))

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
def bowtieFixedCount (p:List (Fin 5)) : Nat :=
  (List.finRange 5).countP (fun i=>bowtieVertexMap p i == i)

/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
def bowtieTransposedCount (p:List (Fin 5)) : Nat :=
  (List.finRange 5).countP (fun i=>bowtieVertexMap p i != i && bowtieVertexMap p (bowtieVertexMap p i) == i)

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-d92a1fe8f5a123b4。实际有限图结构与真实主子式行列式。 -/
theorem bowtie_permutation_class_counts :
    bowtieSupportedPermutations.Nodup ∧ bowtieSupportedPermutations.length=20 ∧
    (bowtieSupportedPermutations.filter (fun p=>bowtieFixedCount p==5 && bowtieTransposedCount p==0)).length=1 ∧
    (bowtieSupportedPermutations.filter (fun p=>bowtieFixedCount p==3 && bowtieTransposedCount p==2)).length=6 ∧
    (bowtieSupportedPermutations.filter (fun p=>bowtieFixedCount p==1 && bowtieTransposedCount p==4)).length=5 ∧
    (bowtieSupportedPermutations.filter (fun p=>bowtieFixedCount p==2 && bowtieTransposedCount p==0)).length=4 ∧
    (bowtieSupportedPermutations.filter (fun p=>bowtieFixedCount p==0 && bowtieTransposedCount p==2)).length=4 := by
  decide

end MathLibrary.OpticalCoherence

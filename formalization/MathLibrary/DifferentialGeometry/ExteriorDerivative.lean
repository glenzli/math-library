import MathLibrary.DifferentialGeometry.AlternatingForms
import MathLibrary.DifferentialGeometry.OneFormPullback
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-! Exterior differentiation on actual curve classes. The Euclidean continuous
alternating maps are used only after an exact coordinate transport theorem. -/
namespace MathLibrary.DifferentialGeometry.ExteriorDerivative
open Set Filter Manifold ChartedSpace IsManifold Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.AlternatingForms

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev CAlt (n k : ℕ) := Model n [⋀^Fin k]→L[ℝ] ℝ

noncomputable def unitVec {n : ℕ} (i : Fin n) : Model n := EuclideanSpace.basisFun (Fin n) ℝ i
noncomputable def modelCoord {n : ℕ} (i : Fin n) : Model n →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n => ℝ) i

private theorem alt_sum_apply {V α : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (s : Finset α) (f : α → Alt V k) (v : Fin k → V) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha IH => simp [ha,AlternatingMap.add_apply,IH]

noncomputable def modelWedge {n k : ℕ} (I : Increasing n k) : CAlt n k where
  toAlternatingMap := wedgeList (fun r => (modelCoord (I.1 r)).toLinearMap)
  cont := by
    change Continuous (fun v : Fin k → Model n =>
      wedgeList (fun r => (modelCoord (I.1 r)).toLinearMap) v)
    simp only [wedgeList_apply]
    apply Continuous.matrix_det
    apply continuous_pi
    intro r
    apply continuous_pi
    intro s
    exact (modelCoord (I.1 r)).continuous.comp (continuous_apply s)

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem modelWedge_apply {n k : ℕ} (I : Increasing n k) (v : Fin k → Model n) :
    modelWedge I v = Matrix.det (fun r s => v s (I.1 r)) := by
  change wedgeList _ v = _
  rw [wedgeList_apply]
  rfl

section Manifold
variable {n k : ℕ} {M : Type*} [TopologicalSpace M]
variable [ChartedSpace (Model n) M]
variable [IsManifold (𝓘(ℝ,Model n)) ∞ M]
variable {e f : OpenPartialHomeomorph M (Model n)}

noncomputable def modelForm (omega : KForm (M:=M) (n:=n) k)
    (e : OpenPartialHomeomorph M (Model n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) (x : Model n) : CAlt n k :=
  ∑ I : Increasing n k, kCoeff omega e he I x • modelWedge I

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem modelForm_pullback_at (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M)
    {p : M} (hp : p ∈ e.source) (v : Fin k → Tangent (Model n) p) :
    modelForm omega e he (e p) (fun i => coordinateLinearEquiv he hp (v i)) = omega p v := by
  classical
  have H := congrArg (fun A : Alt (Tangent (Model n) p) k => A v)
    (chart_expansion he hp (omega p))
  dsimp only at H
  rw [alt_sum_apply] at H
  simp only [AlternatingMap.smul_apply,smul_eq_mul] at H
  rw [H,modelForm]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro I _
  have hc : kCoeff omega e he I (e p) = omega p (fun r => coordBasis he hp (I.1 r)) := by
    simp only [kCoeff,dif_pos (e.map_source hp)]
    have HC : ∀ q (hq : q ∈ e.source), q = p →
        omega q (fun r => coordBasis he hq (I.1 r)) = omega p (fun r => coordBasis he hp (I.1 r)) := by
      intro q hq h; subst q; rfl
    exact HC _ _ (e.left_inv hp)
  rw [hc,modelWedge_apply,chartWedge,basisWedge,wedgeList_apply]
  congr 2
  funext r s
  exact (dx_component he hp (I.1 r) (v s)).symm

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem modelForm_read (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M)
    {x : Model n} (hx : x ∈ e.target) (v : Fin k → Model n) :
    modelForm omega e he x v =
      omega (e.symm x) (fun i => (coordinateLinearEquiv he (e.map_target hx)).symm (v i)) := by
  have H := modelForm_pullback_at omega he (e.map_target hx)
    (fun i => (coordinateLinearEquiv he (e.map_target hx)).symm (v i))
  simpa only [e.right_inv hx,LinearEquiv.apply_symm_apply] using H

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem modelForm_contDiffOn {omega : KForm (M:=M) (n:=n) k}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {s : Set (Model n)} {r : WithTop ℕ∞}
    (H : ∀ I, ContDiffOn ℝ r (kCoeff omega e he I) s) :
    ContDiffOn ℝ r (modelForm omega e he) s := by
  unfold modelForm
  exact ContDiffOn.sum (fun I _ => (H I).smul contDiffOn_const)

noncomputable def localExterior (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source) :
    Alt (Tangent (Model n) p) (k+1) :=
  (extDeriv (modelForm omega e he) (e p)).toAlternatingMap.compLinearMap
    (coordinateLinearEquiv he hp).toLinearMap

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem localExterior_apply (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source)
    (v : Fin (k+1) → Tangent (Model n) p) :
    localExterior omega he hp v =
      extDeriv (modelForm omega e he) (e p) (fun i => coordinateLinearEquiv he hp (v i)) := rfl


/-- The actual open overlap, expressed in the second chart. -/
def overlap (e f : OpenPartialHomeomorph M (Model n)) : Set (Model n) :=
  f.target ∩ f.symm ⁻¹' e.source

omit [ChartedSpace (Model n) M] [IsManifold (𝓘(ℝ,Model n)) ∞ M] in
/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem overlap_open (e f : OpenPartialHomeomorph M (Model n)) : IsOpen (overlap e f) :=
  f.continuousOn_symm.isOpen_inter_preimage f.open_target e.open_source

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem transition_smooth
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) :
    ContDiffOn ℝ ∞ (e ∘ f.symm) (overlap e f) :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hf).mono inter_subset_left) inter_subset_right)

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem coordinate_transition
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) (hq : p ∈ f.source)
    (v : Tangent (Model n) p) :
    coordinateLinearEquiv he hp v =
      fderiv ℝ (e ∘ f.symm) (f p) (coordinateLinearEquiv hf hq v) := by
  have h := differential_linear_coordinate_formula
    (F := id) (contMDiff_id (I := 𝓘(ℝ,Model n)) (n := ∞)) hf hq he hp v
  rw [differential_id] at h
  simpa using h

/-- Math Workspace anchor: h-3dd21e1ce93053b4
The chart representatives really are pullbacks by the actual transition map. -/
theorem modelForm_transition (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) :
    EqOn (modelForm omega f hf)
      (fun x => (modelForm omega e he ((e ∘ f.symm) x)).compContinuousLinearMap
        (fderiv ℝ (e ∘ f.symm) x)) (overlap e f) := by
  intro x hx
  ext v
  rw [modelForm_read omega hf hx.1]
  let w : Fin k → Tangent (Model n) (f.symm x) :=
    fun i => (coordinateLinearEquiv hf (f.map_target hx.1)).symm (v i)
  have HC : (fun i => coordinateLinearEquiv he hx.2 (w i)) =
      fun i => fderiv ℝ (e ∘ f.symm) x (v i) := by
    funext i
    rw [coordinate_transition he hx.2 hf (f.map_target hx.1)]
    simp only [w,LinearEquiv.apply_symm_apply,f.right_inv hx.1]
  change omega (f.symm x) w = modelForm omega e he (e (f.symm x))
      (fun i => fderiv ℝ (e ∘ f.symm) x (v i))
  rw [← HC,modelForm_pullback_at omega he hx.2]

/-- Math Workspace anchor: h-3dd21e1ce93053b4
Chart independence requires only differentiability of the first chart's
coefficients at the given point. The transition map itself is smooth. -/
theorem localExterior_independent (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) (hq : p ∈ f.source)
    (H : DifferentiableAt ℝ (modelForm omega e he) (e p)) :
    localExterior omega he hp = localExterior omega hf hq := by
  have hx : f p ∈ overlap e f := ⟨f.map_source hq, by simpa only [mem_preimage,f.left_inv hq]⟩
  have HE := (modelForm_transition omega he hf).eventuallyEq_of_mem
    ((overlap_open e f).mem_nhds hx)
  have HS := (transition_smooth he hf).contDiffAt ((overlap_open e f).mem_nhds hx)
  have H' : DifferentiableAt ℝ (modelForm omega e he) ((e ∘ f.symm) (f p)) := by
    simpa only [Function.comp_apply,f.left_inv hq] using H
  have HP := extDeriv_pullback H' HS (by simp; exact WithTop.coe_le_coe.mpr le_top)
  have HD := HE.extDeriv_eq
  rw [HP] at HD
  ext v
  rw [localExterior_apply,localExterior_apply,HD]
  change extDeriv (modelForm omega e he) (e p) _ =
    extDeriv (modelForm omega e he) ((e ∘ f.symm) (f p))
      (fun i => fderiv ℝ (e ∘ f.symm) (f p) (coordinateLinearEquiv hf hq (v i)))
  simp only [Function.comp_apply,f.left_inv hq]
  congr 1
  funext i
  exact coordinate_transition he hp hf hq (v i)

private theorem direction_sum (L : Model n →L[ℝ] ℝ) (v : Model n) :
    L v = ∑ l : Fin n, (L (unitVec l)) * v l := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hv := b.sum_repr v
  have H := congrArg L hv
  simp only [map_sum,map_smul,smul_eq_mul] at H
  rw [← H]
  apply Finset.sum_congr rfl
  intro i _
  change b.repr v i * L (b i) = L (unitVec i) * v i
  rw [mul_comm]
  rfl

private theorem modelForm_reading_fderiv (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {x : Model n}
    (H : ∀ I, DifferentiableAt ℝ (kCoeff omega e he I) x)
    (v : Fin k → Model n) (w : Model n) :
    fderiv ℝ (fun y => modelForm omega e he y v) x w =
      ∑ I : Increasing n k, fderiv ℝ (kCoeff omega e he I) x w * modelWedge I v := by
  have HF : (fun y => modelForm omega e he y v) =
      fun y => ∑ I : Increasing n k, kCoeff omega e he I y * modelWedge I v := by
    funext y
    simp [modelForm,ContinuousAlternatingMap.sum_apply,smul_eq_mul]
  rw [HF,fderiv_fun_sum (fun I _ => (H I).mul_const _)]
  simp only [ContinuousLinearMap.sum_apply, fderiv_mul_const (H _),
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro I _
  exact mul_comm _ _

private theorem modelForm_differentiableAt (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {x : Model n}
    (H : ∀ I, DifferentiableAt ℝ (kCoeff omega e he I) x) :
    DifferentiableAt ℝ (modelForm omega e he) x :=
  DifferentiableAt.fun_sum (fun I _ => (H I).smul_const _)

/-- This is exactly the textbook determinant wedge with its new first covector. -/
noncomputable def consChartWedge
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source)
    (l : Fin n) (I : Increasing n k) : Alt (Tangent (Model n) p) (k+1) :=
  wedgeList (Fin.cons (dx he hp l : Cotangent (Model n) p) (fun r => dx he hp (I.1 r)))

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem consChartWedge_laplace
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source)
    (l : Fin n) (I : Increasing n k) (v : Fin (k+1) → Tangent (Model n) p) :
    consChartWedge he hp l I v =
      ∑ j : Fin (k+1), (-1 : ℝ)^j.val *
        (coordinateLinearEquiv he hp (v j) l) *
        modelWedge I (fun r => coordinateLinearEquiv he hp (v (j.succAbove r))) := by
  rw [consChartWedge,wedgeList_apply,Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.cons_zero,dx_component,modelWedge_apply]
  congr 2
  funext r s
  simp only [Matrix.submatrix_apply,Fin.cons_succ,dx_component]

/-- Math Workspace anchor: h-3dd21e1ce93053b4
Equality with the exact source local formula: partial derivative of each
coefficient multiplied by its determinant coordinate wedge with a new first covector. -/
theorem localExterior_formula (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source)
    (H : ∀ I, DifferentiableAt ℝ (kCoeff omega e he I) (e p)) :
    localExterior omega he hp =
      ∑ I : Increasing n k, ∑ l : Fin n,
        (fderiv ℝ (kCoeff omega e he I) (e p) (unitVec l)) • consChartWedge he hp l I := by
  ext v
  rw [localExterior_apply,extDeriv_apply (modelForm_differentiableAt omega he H)]
  simp only [modelForm_reading_fderiv omega he H,alt_sum_apply,AlternatingMap.smul_apply,
    smul_eq_mul,consChartWedge_laplace]
  conv_lhs =>
    arg 2
    ext j
    arg 2
    arg 2
    ext I
    arg 1
    rw [direction_sum]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : ℝ)^j.val * (fderiv ℝ (kCoeff omega e he I) (e p) (unitVec l) *
      coordinateLinearEquiv he hp (v j) l * modelWedge I (fun r => coordinateLinearEquiv he hp (v (j.succAbove r)))) = _
  ring


/-- Coordinate regularity on any open subdomain of the manifold; no
regularity is imposed on the arbitrary total extension outside that subdomain. -/
def CkOn (r : WithTop ℕ∞) (omega : KForm (M:=M) (n:=n) k) (U : Set M) : Prop :=
  ∀ (e : OpenPartialHomeomorph M (Model n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) (I : Increasing n k),
      ContDiffOn ℝ r (kCoeff omega e he I) (e.target ∩ e.symm ⁻¹' U)

omit [ChartedSpace (Model n) M] [IsManifold (𝓘(ℝ,Model n)) ∞ M] in
private theorem subdomain_open (e : OpenPartialHomeomorph M (Model n))
    {U : Set M} (hu : IsOpen U) : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
  e.continuousOn_symm.isOpen_inter_preimage e.open_target hu

private theorem coeff_differentiable {omega : KForm (M:=M) (n:=n) k} {U : Set M}
    (hu : IsOpen U) (H : CkOn 1 omega U)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M}
    (hp : p ∈ e.source) (hpu : p ∈ U) (I : Increasing n k) :
    DifferentiableAt ℝ (kCoeff omega e he I) (e p) := by
  have hx : e p ∈ e.target ∩ e.symm ⁻¹' U := ⟨e.map_source hp, by simpa only [mem_preimage,e.left_inv hp]⟩
  exact ((H e he I).contDiffAt ((subdomain_open e hu).mem_nhds hx)).differentiableAt one_ne_zero

/-- A single exterior derivative is obtained by using the chart through each
point. Its agreement with every other chart is proved below. -/
noncomputable def exterior (omega : KForm (M:=M) (n:=n) k) :
    KForm (M:=M) (n:=n) (k+1) :=
  fun p => localExterior omega (chart_mem_maximalAtlas p) (mem_chart_source (Model n) p)

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem exterior_in_chart {omega : KForm (M:=M) (n:=n) k} {U : Set M}
    (hu : IsOpen U) (H : CkOn 1 omega U)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M}
    (hp : p ∈ e.source) (hpu : p ∈ U) :
    exterior omega p = localExterior omega he hp := by
  exact (localExterior_independent omega he hp (chart_mem_maximalAtlas p)
    (mem_chart_source _ p) (modelForm_differentiableAt omega he (coeff_differentiable hu H he hp hpu))).symm

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem exterior_formula {omega : KForm (M:=M) (n:=n) k} {U : Set M}
    (hu : IsOpen U) (H : CkOn 1 omega U)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M}
    (hp : p ∈ e.source) (hpu : p ∈ U) :
    exterior omega p =
      ∑ I : Increasing n k, ∑ l : Fin n,
        (fderiv ℝ (kCoeff omega e he I) (e p) (unitVec l)) • consChartWedge he hp l I := by
  rw [exterior_in_chart hu H he hp hpu,localExterior_formula omega he hp
    (coeff_differentiable hu H he hp hpu)]

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem exterior_coordinate_independence {omega : KForm (M:=M) (n:=n) k} {U : Set M}
    (hu : IsOpen U) (H : CkOn 1 omega U)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) (hq : p ∈ f.source) (hpu : p ∈ U) :
    localExterior omega he hp = localExterior omega hf hq := by
  rw [← exterior_in_chart hu H he hp hpu,← exterior_in_chart hu H hf hq hpu]

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem exterior_above_dimension (omega : KForm (M:=M) (n:=n) k) (h : n ≤ k) (p : M) :
    exterior omega p = 0 :=
  chart_above_dimension (chart_mem_maximalAtlas p) (mem_chart_source (Model n) p) _ (by omega)

/-- Math Workspace anchor: h-69ead8f0fb38769f
The genuine chart representative of the exterior derivative agrees with
the standard Euclidean exterior derivative throughout the actual open chart subdomain. -/
theorem modelForm_exterior {omega : KForm (M:=M) (n:=n) k} {U : Set M}
    (hu : IsOpen U) (H : CkOn 1 omega U)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) :
    EqOn (modelForm (exterior omega) e he) (extDeriv (modelForm omega e he))
      (e.target ∩ e.symm ⁻¹' U) := by
  intro x hx
  ext v
  rw [modelForm_read (exterior omega) he hx.1,exterior_in_chart hu H he (e.map_target hx.1) hx.2,
    localExterior_apply,e.right_inv hx.1]
  simp only [LinearEquiv.apply_symm_apply]

/-- Math Workspace anchor: h-69ead8f0fb38769f -/
theorem modelForm_coeff (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M)
    {x : Model n} (hx : x ∈ e.target) (I : Increasing n k) :
    kCoeff omega e he I x = modelForm omega e he x (fun i => unitVec (I.1 i)) := by
  classical
  rw [modelForm_read omega he hx]
  simp only [kCoeff,dif_pos hx]
  congr 1

/-- Math Workspace anchor: h-69ead8f0fb38769f -/
theorem ckOn_mono {omega : KForm (M:=M) (n:=n) k} {U : Set M} {r s : WithTop ℕ∞}
    (H : CkOn r omega U) (h : s ≤ r) : CkOn s omega U :=
  fun e he I => (H e he I).of_le h

/-- Math Workspace anchor: h-69ead8f0fb38769f
Differentiation lowers the coordinate differentiability order by one;
in particular the C¹ input in the source gives continuous output. -/
theorem exterior_regularity {omega : KForm (M:=M) (n:=n) k} {U : Set M} {r s : WithTop ℕ∞}
    (hu : IsOpen U) (H : CkOn r omega U) (hs : s + 1 ≤ r) (h1 : 1 ≤ r) :
    CkOn s (exterior omega) U := by
  intro e he I
  have Hmodel := modelForm_contDiffOn he (H e he)
  have HD := Hmodel.fderiv_of_isOpen (subdomain_open e hu) (m := s) hs
  have HE : ContDiffOn ℝ s (extDeriv (modelForm omega e he)) (e.target ∩ e.symm ⁻¹' U) := by
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Model n) ℝ).contDiff.comp_contDiffOn HD
  let v : Fin (k+1) → Model n := fun j => unitVec (I.1 j)
  let eval : CAlt n (k+1) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (Model n) ℝ v
  have HH := eval.contDiff.comp_contDiffOn HE
  apply HH.congr
  intro x hx
  rw [modelForm_coeff (exterior omega) he hx.1,modelForm_exterior hu (ckOn_mono H h1) he hx]
  rfl

/-- Math Workspace anchor: h-69ead8f0fb38769f
The second derivative vanishes on every point of an arbitrary open
domain with C² coordinate coefficients. No exactness/closedness is assumed. -/
theorem exterior_square_zero {omega : KForm (M:=M) (n:=n) k} {U : Set M}
    (hu : IsOpen U) (H : CkOn 2 omega U) {p : M} (hp : p ∈ U) :
    exterior (exterior omega) p = 0 := by
  let e := chartAt (Model n) p
  have he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M := chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source _ _
  have hx : e p ∈ e.target ∩ e.symm ⁻¹' U := ⟨e.map_source hpe, by simpa only [mem_preimage,e.left_inv hpe]⟩
  have h1 : CkOn 1 omega U := ckOn_mono H (by norm_num)
  have Hd : CkOn 1 (exterior omega) U := exterior_regularity hu H (by norm_num) (by norm_num)
  have Hmodel := (modelForm_contDiffOn he (H e he)).contDiffAt ((subdomain_open e hu).mem_nhds hx)
  have Heq := (modelForm_exterior hu h1 he).eventuallyEq_of_mem ((subdomain_open e hu).mem_nhds hx)
  have Hzero := extDeriv_extDeriv_apply Hmodel (by simp)
  have Hext := Heq.extDeriv_eq
  rw [Hzero] at Hext
  rw [exterior_in_chart hu Hd he hpe hp]
  ext v
  rw [localExterior_apply,Hext]
  simp



/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem smoothK_CkOn {omega : KForm (M:=M) (n:=n) k}
    (H : SmoothKForm omega) (U : Set M) : CkOn ∞ omega U :=
  fun e he I => (H e he I).mono inter_subset_left

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem exterior_continuous_coefficients {omega : KForm (M:=M) (n:=n) k} {U : Set M}
    (hu : IsOpen U) (H : CkOn 1 omega U) : CkOn 0 (exterior omega) U :=
  exterior_regularity hu H (by norm_num) le_rfl

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem exterior_smooth {omega : KForm (M:=M) (n:=n) k} (H : SmoothKForm omega) :
    SmoothKForm (exterior omega) := by
  intro e he I
  have HS := exterior_regularity isOpen_univ (smoothK_CkOn H univ)
    (s:=∞) (by simp) (by exact WithTop.coe_le_coe.mpr le_top) e he I
  simpa only [preimage_univ,inter_univ] using HS

/-- Math Workspace anchor: h-69ead8f0fb38769f -/
theorem smooth_exterior_square_zero {omega : KForm (M:=M) (n:=n) k} (H : SmoothKForm omega) :
    exterior (exterior omega) = 0 := by
  funext p
  exact exterior_square_zero isOpen_univ
    (ckOn_mono (smoothK_CkOn H univ) (by exact WithTop.coe_le_coe.mpr le_top)) (mem_univ p)

private theorem modelForm_add (omega eta : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) :
    modelForm (omega + eta) e he = modelForm omega e he + modelForm eta e he := by
  funext x
  have HC (I : Increasing n k) : kCoeff (omega + eta) e he I x =
      kCoeff omega e he I x + kCoeff eta e he I x := by
    classical
    simp only [kCoeff]
    split_ifs <;> simp
  simp only [modelForm,HC,add_smul,Finset.sum_add_distrib,Pi.add_apply]

private theorem modelForm_smul (c : ℝ) (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) :
    modelForm (c • omega) e he = c • modelForm omega e he := by
  funext x
  have HC (I : Increasing n k) : kCoeff (c • omega) e he I x = c * kCoeff omega e he I x := by
    classical
    simp only [kCoeff]
    split_ifs <;> simp
  simp only [modelForm,HC,mul_smul,Finset.smul_sum,Pi.smul_apply]

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem localExterior_add (omega eta : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source)
    (Ha : ∀ I, DifferentiableAt ℝ (kCoeff omega e he I) (e p))
    (Hb : ∀ I, DifferentiableAt ℝ (kCoeff eta e he I) (e p)) :
    localExterior (omega + eta) he hp = localExterior omega he hp + localExterior eta he hp := by
  ext v
  simp only [AlternatingMap.add_apply,localExterior_apply,modelForm_add]
  rw [extDeriv_add (modelForm_differentiableAt omega he Ha) (modelForm_differentiableAt eta he Hb)]
  rfl

/-- Math Workspace anchor: h-3dd21e1ce93053b4 -/
theorem localExterior_smul (c : ℝ) (omega : KForm (M:=M) (n:=n) k)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M) {p : M} (hp : p ∈ e.source) :
    localExterior (c • omega) he hp = c • localExterior omega he hp := by
  ext v
  simp only [localExterior_apply,modelForm_smul,extDeriv_smul,AlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply]

/-- Math Workspace anchor: h-3dd21e1ce93053b4
In degree zero the genuine exterior derivative is precisely the ordinary
function differential, evaluated on the one input vector. -/
theorem exterior_zero_degree (omega : KForm (M:=M) (n:=n) 0)
    (H : SmoothKForm omega) (p : M) (v : Fin 1 → Tangent (Model n) p) :
    exterior omega p v =
      OneFormPullback.dFunction (zeroScalar omega) ((smooth_zero_iff omega).mp H) p (v 0) := by
  let e := chartAt (Model n) p
  have he : e ∈ maximalAtlas (𝓘(ℝ,Model n)) ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source _ _
  have hS : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) ∞ (zeroScalar omega) := (smooth_zero_iff omega).mp H
  have Hrep : (modelForm omega e he) =ᶠ[𝓝 (e p)]
      (fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (Model n) (Fin 0) (zeroScalar omega (e.symm x))) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with x hx
    ext w
    rw [modelForm_read omega he hx]
    change omega (e.symm x) _ = zeroScalar omega (e.symm x)
    unfold zeroScalar
    congr 1
    exact Subsingleton.elim _ _
  have HE := Hrep.extDeriv_eq
  change localExterior omega he hp v = _
  rw [localExterior_apply,HE]
  rw [extDeriv_constOfIsEmpty (fun x => zeroScalar omega (e.symm x))]
  rw [OneFormPullback.dFunction,OneFormPullback.localDf_coordinate (hS p) he hp]
  rfl

end Manifold

section PlaneExample
open MathLibrary.DifferentialGeometry.OneFormPullback

noncomputable def planeForm (P Q : Plane → ℝ) : KForm (M:=Plane) (n:=2) 1 :=
  fun p => (AlternatingMap.ofSubsingleton ℝ (Tangent Plane p) ℝ (0 : Fin 1)) (abForm P Q p)

private theorem planeForm_coeff (P Q : Plane → ℝ) (I : Increasing 2 1) :
    kCoeff (planeForm P Q) xyChart xy_mem I = fun x => if I.1 0 = 0 then P x else Q x := by
  funext x
  classical
  simp only [kCoeff,dif_pos (show x ∈ xyChart.target from mem_univ _)]
  change abForm P Q x (coordBasis xy_mem (xy_source x) (I.1 0)) = _
  have hi : I.1 0 = 0 ∨ I.1 0 = 1 := by omega
  rcases hi with h | h <;> simp [abForm,dx0,dy1,LinearMap.add_apply,dx_on_basis,h]

private def singleIdx (i : Fin 2) : Increasing 2 1 :=
  ⟨fun _ => i,fun a b h => by rw [Subsingleton.elim a b] at h; exact (lt_irrefl _ h).elim⟩

private def indexEquiv : Increasing 2 1 ≃ Fin 2 where
  toFun I := I.1 0
  invFun := singleIdx
  left_inv I := by
    apply Subtype.ext
    funext r
    fin_cases r
    rfl
  right_inv _ := rfl

private theorem planeWedge (p : Plane) (l i : Fin 2) :
    consChartWedge xy_mem (xy_source p) l (singleIdx i) =
      wedgeTwo (dx xy_mem (xy_source p) l) (dx xy_mem (xy_source p) i) := by
  unfold consChartWedge wedgeTwo
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Math Workspace anchor: h-dd39d70105db5d6f
The exact two-variable exterior derivative on an arbitrary open subset
of the plane, with smooth coefficients there (not on the whole plane). -/
theorem plane_exterior_formula (P Q : Plane → ℝ) {U : Set Plane}
    (hu : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hQ : ContDiffOn ℝ ∞ Q U)
    {p : Plane} (hp : p ∈ U) :
    exterior (planeForm P Q) p =
      (fderiv ℝ Q p (unitVec 0) - fderiv ℝ P p (unitVec 1)) • wedgeTwo (dx0 p) (dy1 p) := by
  have HP := (hP.contDiffAt (hu.mem_nhds hp)).differentiableAt (by simp)
  have HQ := (hQ.contDiffAt (hu.mem_nhds hp)).differentiableAt (by simp)
  have H (I : Increasing 2 1) : DifferentiableAt ℝ (kCoeff (planeForm P Q) xyChart xy_mem I) p := by
    rw [planeForm_coeff]
    split_ifs <;> assumption
  change localExterior (planeForm P Q) xy_mem (xy_source p) = _
  rw [localExterior_formula _ xy_mem (xy_source p) H]
  change (∑ I : Increasing 2 1, ∑ l : Fin 2,
    fderiv ℝ (kCoeff (planeForm P Q) xyChart xy_mem I) p (unitVec l) •
    consChartWedge xy_mem (xy_source p) l I) = _
  rw [← Equiv.sum_comp indexEquiv.symm]
  change (∑ i : Fin 2, ∑ l : Fin 2,
    fderiv ℝ (kCoeff (planeForm P Q) xyChart xy_mem (singleIdx i)) p (unitVec l) •
    consChartWedge xy_mem (xy_source p) l (singleIdx i)) = _
  simp only [Fin.sum_univ_two]
  rw [planeWedge p 0 0,planeWedge p 1 0,planeWedge p 0 1,planeWedge p 1 1]
  simp only [planeForm_coeff,singleIdx]
  norm_num
  ext v
  simp only [AlternatingMap.add_apply,AlternatingMap.smul_apply,smul_eq_mul,wedgeTwo_apply,dx0,dy1]
  ring

noncomputable def alphaPlane : KForm (M:=Plane) (n:=2) 1 :=
  planeForm (fun _ => 0) (fun p => p 0)

/-- Math Workspace anchor: h-dd39d70105db5d6f -/
theorem alpha_exterior (p : Plane) : exterior alphaPlane p = wedgeTwo (dx0 p) (dy1 p) := by
  have HC : ContDiff ℝ ∞ (fun p : Plane => p 0) := (modelCoord 0).contDiff
  rw [alphaPlane,plane_exterior_formula _ _ isOpen_univ contDiffOn_const HC.contDiffOn (mem_univ p)]
  change ((fderiv ℝ (modelCoord (n:=2) 0) p (unitVec 0)) -
    fderiv ℝ (fun _ : Plane => (0 : ℝ)) p (unitVec 1)) • _ = _
  rw [(modelCoord (n:=2) 0).fderiv]
  simp [modelCoord,unitVec,EuclideanSpace.basisFun_apply]

/-- Math Workspace anchor: h-dd39d70105db5d6f -/
theorem alpha_readings (p : Plane) (h l : ℝ) :
    exterior alphaPlane p ![h • coordBasis xy_mem (xy_source p) 0,l • coordBasis xy_mem (xy_source p) 1] = h*l ∧
    exterior alphaPlane p ![l • coordBasis xy_mem (xy_source p) 1,h • coordBasis xy_mem (xy_source p) 0] = -(h*l) := by
  rw [alpha_exterior,wedgeTwo_apply,wedgeTwo_apply]
  simp [dx0,dy1,smul_eq_mul,dx_on_basis]

end PlaneExample
end MathLibrary.DifferentialGeometry.ExteriorDerivative

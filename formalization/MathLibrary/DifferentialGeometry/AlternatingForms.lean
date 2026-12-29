import MathLibrary.DifferentialGeometry.CotangentOneForms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! True alternating forms, evaluated on the genuine curve-quotient tangent
spaces. Determinant wedges and increasing-coordinate expansion. -/
namespace MathLibrary.DifferentialGeometry.AlternatingForms
open Set Filter Manifold ChartedSpace IsManifold Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {n k : ℕ}

/-- The textbook alternating k-linear form, using Mathlib's genuine
alternating multilinear maps. -/
abbrev Alt (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :=
  V [⋀^Fin k]→ₗ[ℝ] ℝ

/-- The actual determinant wedge of any finite list of linear functionals. -/
noncomputable def wedgeList (alpha : Fin k → V →ₗ[ℝ] ℝ) : Alt V k :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi alpha)

/-- Math Workspace anchor: h-5edcf310b534ed0f
The wedge is a genuine alternating multilinear map and has exactly the
determinant formula with the covectors indexing the rows. -/
theorem wedgeList_apply (alpha : Fin k → V →ₗ[ℝ] ℝ) (v : Fin k → V) :
    wedgeList alpha v = Matrix.det (fun r s => alpha r (v s)) := by
  change Matrix.det (fun s r => alpha r (v s)) = _
  exact Matrix.det_transpose _

/-- Math Workspace anchor: h-5edcf310b534ed0f
Permuting the covectors permutes the rows of the genuine determinant. -/
theorem wedgeList_covector_perm (alpha : Fin k → V →ₗ[ℝ] ℝ)
    (sigma : Equiv.Perm (Fin k)) :
    wedgeList (alpha ∘ sigma) = Equiv.Perm.sign sigma • wedgeList alpha := by
  ext v
  simp only [wedgeList_apply,AlternatingMap.smul_apply]
  simpa only [Function.comp_apply,Units.smul_def,zsmul_eq_mul,Matrix.submatrix,id_eq] using
    Matrix.det_permute sigma (fun r s => alpha r (v s))

/-- Math Workspace anchor: h-5edcf310b534ed0f
Repeated covectors give zero, because the determinant has repeated rows. -/
theorem wedgeList_repeated (alpha : Fin k → V →ₗ[ℝ] ℝ)
    {i j : Fin k} (hij : i ≠ j) (h : alpha i = alpha j) :
    wedgeList alpha = 0 := by
  ext v
  rw [wedgeList_apply,AlternatingMap.zero_apply]
  exact Matrix.det_zero_of_row_eq hij (by simp [h])

/-- The actual increasing tuples of coordinate indices. -/
abbrev Increasing (n k : ℕ) := { I : Fin k → Fin n // StrictMono I }

noncomputable instance increasingFintype (n k : ℕ) : Fintype (Increasing n k) :=
  Fintype.ofFinite _

noncomputable def basisWedge (b : Basis (Fin n) ℝ V) (I : Increasing n k) : Alt V k :=
  wedgeList (fun r => b.dualBasis (I.1 r))

private theorem index_missing (I J : Increasing n k) (h : I ≠ J) :
    ∃ r, ∀ s, J.1 s ≠ I.1 r := by
  classical
  by_contra! H
  let SI : Finset (Fin n) := Finset.univ.image I.1
  let SJ : Finset (Fin n) := Finset.univ.image J.1
  have HS : SI ⊆ SJ := by
    intro x hx
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s,hs⟩ := H r
    exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩
  have Hcard : SI.card = SJ.card := by
    simp only [SI,SJ,Finset.card_image_of_injective _ I.2.injective,
      Finset.card_image_of_injective _ J.2.injective]
  have HEq := Finset.eq_of_subset_of_card_le HS (by omega)
  apply h
  apply Subtype.ext
  apply (I.2.range_inj J.2).mp
  ext x
  have Hx : x ∈ SI ↔ x ∈ SJ := by rw [HEq]
  simpa [SI,SJ] using Hx

/-- Math Workspace anchor: h-5edcf310b534ed0f
The determinant-coordinate wedge has the exact Kronecker reading on
each ordered, increasing coordinate basis tuple. -/
theorem basisWedge_delta (b : Basis (Fin n) ℝ V) (I J : Increasing n k) :
    basisWedge b I (fun i => b (J.1 i)) = if I = J then 1 else 0 := by
  classical
  rw [basisWedge,wedgeList_apply]
  by_cases H : I = J
  · subst J
    rw [if_pos rfl]
    have HM : ((fun r s => b.dualBasis (I.1 r) (b (I.1 s))) : Matrix (Fin k) (Fin k) ℝ) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
      apply Matrix.ext
      intro r s
      change b.dualBasis (I.1 r) (b (I.1 s)) = (1 : Matrix (Fin k) (Fin k) ℝ) r s
      rw [Basis.dualBasis_apply_self,Matrix.one_apply]
      simp only [I.2.injective.eq_iff,eq_comm]
    change Matrix.det ((fun r s => b.dualBasis (I.1 r) (b (I.1 s))) : Matrix (Fin k) (Fin k) ℝ) = 1
    rw [HM]
    exact Matrix.det_one
  · rw [if_neg H]
    obtain ⟨r,hr⟩ := index_missing I J H
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro s
    change b.dualBasis (I.1 r) (b (J.1 s)) = 0
    rw [Basis.dualBasis_apply_self,if_neg (hr s)]

private theorem eq_of_increasing_readings (b : Basis (Fin n) ℝ V) {A B : Alt V k}
    (H : ∀ I : Increasing n k, A (fun r => b (I.1 r)) = B (fun r => b (I.1 r))) :
    A = B := by
  apply b.ext_alternating
  intro v hv
  let σ := Tuple.sort v
  let I : Increasing n k := ⟨v ∘ σ,(Tuple.monotone_sort v).strictMono_of_injective (hv.comp σ.injective)⟩
  calc
    A (fun r => b (v r)) = Equiv.Perm.sign σ • A (fun r => b (I.1 r)) :=
      A.map_congr_perm (fun r => b (v r)) σ
    _ = Equiv.Perm.sign σ • B (fun r => b (I.1 r)) := congrArg _ (H I)
    _ = B (fun r => b (v r)) := (B.map_congr_perm (fun r => b (v r)) σ).symm

private theorem alt_sum_apply {α : Type*} (s : Finset α) (f : α → Alt V k) (v : Fin k → V) :
    (∑ x ∈ s, f x) v = ∑ x ∈ s, f x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha IH => simp [ha,AlternatingMap.add_apply,IH]

/-- Math Workspace anchor: h-5edcf310b534ed0f
All alternating forms have the complete coordinate expansion, not only
equality on the selected increasing tuples. -/
theorem basis_expansion (b : Basis (Fin n) ℝ V) (A : Alt V k) :
    A = ∑ I : Increasing n k, A (fun r => b (I.1 r)) • basisWedge b I := by
  classical
  apply eq_of_increasing_readings b
  intro J
  simp [alt_sum_apply,AlternatingMap.smul_apply,basisWedge_delta,mul_ite]

/-- Math Workspace anchor: h-5edcf310b534ed0f
Every coefficient in any expansion is uniquely determined by its actual
reading on the corresponding increasing basis tuple. -/
theorem basis_coefficients_unique (b : Basis (Fin n) ℝ V) (A : Alt V k)
    (c : Increasing n k → ℝ) (H : A = ∑ I, c I • basisWedge b I) :
    ∀ J : Increasing n k, c J = A (fun r => b (J.1 r)) := by
  classical
  intro J
  rw [H]
  simp [alt_sum_apply,AlternatingMap.smul_apply,basisWedge_delta,mul_ite]

/-- Math Workspace anchor: h-5edcf310b534ed0f
A degree greater than the model dimension gives only the zero form. -/
theorem degree_above_dimension (b : Basis (Fin n) ℝ V) (A : Alt V k) (h : n < k) : A = 0 := by
  apply b.ext_alternating
  intro v hv
  have hc := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at hc
  omega

noncomputable instance increasingZeroUnique : Unique (Increasing n 0) where
  default := ⟨Fin.elim0,fun i => i.elim0⟩
  uniq _ := Subtype.ext (funext fun i => i.elim0)

/-- Math Workspace anchor: h-5edcf310b534ed0f
The empty wedge is the constant one alternating 0-form. -/
theorem empty_wedge_apply (alpha : Fin 0 → V →ₗ[ℝ] ℝ) (v : Fin 0 → V) :
    wedgeList alpha v = 1 := by
  rw [wedgeList_apply,Matrix.det_isEmpty]

/-- Math Workspace anchor: h-5edcf310b534ed0f
The single coefficient of a zero form is its scalar value, and that scalar
identifies the entire alternating zero form. -/
theorem zero_form_scalar (A : Alt V 0) (v w : Fin 0 → V) :
    A v = A w ∧ A = A v • wedgeList Fin.elim0 := by
  have h : v = w := Subsingleton.elim _ _
  constructor
  · rw [h]
  · ext u
    rw [AlternatingMap.smul_apply,empty_wedge_apply,smul_eq_mul,mul_one]
    rw [Subsingleton.elim u v]

end Algebra


section Coordinates

variable {n k : ℕ} {M : Type*} [TopologicalSpace M]
variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M]

/-- A field of genuine alternating multilinear forms on the previously
constructed actual curve-quotient tangent spaces. -/
abbrev KForm (k : ℕ) := ∀ p : M, Alt (Tangent (EuclideanSpace ℝ (Fin n)) p) k

noncomputable def chartWedge {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hp : p ∈ e.source) (I : Increasing n k) : Alt (Tangent (EuclideanSpace ℝ (Fin n)) p) k :=
  basisWedge (coordBasis he hp) I

/-- Math Workspace anchor: h-5edcf310b534ed0f
The unique chart expansion is made of genuine alternating maps on the
actual quotient tangent space at p and true dual-basis wedges. -/
theorem chart_expansion {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hp : p ∈ e.source) (A : Alt (Tangent (EuclideanSpace ℝ (Fin n)) p) k) :
    A = ∑ I : Increasing n k, A (fun r => coordBasis he hp (I.1 r)) • chartWedge he hp I :=
  basis_expansion (coordBasis he hp) A

/-- Math Workspace anchor: h-5edcf310b534ed0f
No other coefficient family expands to the same actual form. -/
theorem chart_coefficients_unique {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hp : p ∈ e.source) (A : Alt (Tangent (EuclideanSpace ℝ (Fin n)) p) k)
    (c : Increasing n k → ℝ)
    (H : A = ∑ I, c I • chartWedge he hp I) :
    ∀ J : Increasing n k, c J = A (fun r => coordBasis he hp (J.1 r)) :=
  basis_coefficients_unique (coordBasis he hp) A c H

/-- Math Workspace anchor: h-5edcf310b534ed0f
Forms of degree above the dimension are zero at every genuine tangent space. -/
theorem chart_above_dimension {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hp : p ∈ e.source) (A : Alt (Tangent (EuclideanSpace ℝ (Fin n)) p) k) (h : n < k) :
    A = 0 := degree_above_dimension (coordBasis he hp) A h

/-- The matrix minor of the actual coordinate change, with row subset I
in the old chart and column subset J in the new chart. -/
noncomputable def jacMinor (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (p : M) (I J : Increasing n k) : ℝ :=
  Matrix.det (fun r s => jacobian e f p (I.1 r) (J.1 s))

/-- Math Workspace anchor: h-5edcf310b534ed0f
Evaluating the true old coordinate wedge on new coordinate basis vectors
gives exactly the determinant of the corresponding actual Jacobian minor. -/
theorem chartWedge_change_reading {p : M}
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hq : p ∈ f.source) (I J : Increasing n k) :
    chartWedge he hp I (fun r => coordBasis hf hq (J.1 r)) = jacMinor e f p I J := by
  rw [chartWedge,basisWedge,wedgeList_apply,jacMinor]
  congr 1
  funext r s
  exact dx_on_other_basis he hp hf hq (I.1 r) (J.1 s)

/-- Math Workspace anchor: h-5edcf310b534ed0f
The actual transformation law of all coefficients uses the Jacobian minors. -/
theorem chart_coefficient_change {p : M}
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hp : p ∈ e.source)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hq : p ∈ f.source) (A : Alt (Tangent (EuclideanSpace ℝ (Fin n)) p) k)
    (J : Increasing n k) :
    A (fun r => coordBasis hf hq (J.1 r)) =
      ∑ I : Increasing n k, A (fun r => coordBasis he hp (I.1 r)) * jacMinor e f p I J := by
  have H := congrArg (fun B : Alt (Tangent (EuclideanSpace ℝ (Fin n)) p) k =>
    B (fun r => coordBasis hf hq (J.1 r))) (chart_expansion he hp A)
  simpa only [alt_sum_apply,AlternatingMap.smul_apply,smul_eq_mul,chartWedge_change_reading] using H

noncomputable def kCoeff (omega : KForm (M := M) (n := n) k)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (I : Increasing n k) (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if hx : x ∈ e.target then omega (e.symm x)
    (fun r => coordBasis he (e.map_target hx) (I.1 r)) else 0

def SmoothKChart (omega : KForm (M := M) (n := n) k)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M) : Prop :=
  ∀ I, ContDiffOn ℝ ∞ (kCoeff omega e he I) e.target

/-- The actual textbook definition of smoothness of an alternating form:
all true coordinate coefficients are smooth on the chart target. -/
def SmoothKForm (omega : KForm (M := M) (n := n) k) : Prop :=
  ∀ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M), SmoothKChart omega e he

private theorem kCoeff_read {omega : KForm (M := M) (n := n) k}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ e.target) (I : Increasing n k) :
    kCoeff omega e he I x =
      omega (e.symm x) (fun r => coordBasis he (e.map_target hx) (I.1 r)) := by
  classical
  simp only [kCoeff,dif_pos hx]

private def overlapK (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) := f.target ∩ f.symm ⁻¹' e.source

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M] in
private theorem overlapK_open (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    IsOpen (overlapK e f) := f.continuousOn_symm.isOpen_inter_preimage f.open_target e.open_source

private theorem transitionK_smooth
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M) :
    ContDiffOn ℝ ∞ (e ∘ f.symm) (overlapK e f) :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hf).mono inter_subset_left) inter_subset_right)

private noncomputable def minorCoord
    (e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (I J : Increasing n k) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Matrix.det (fun r s => fderiv ℝ (e ∘ f.symm) x
    (EuclideanSpace.basisFun (Fin n) ℝ (J.1 s)) (I.1 r))

private theorem kCoeff_change {omega : KForm (M := M) (n := n) k}
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ overlapK e f) (J : Increasing n k) :
    kCoeff omega f hf J x = ∑ I : Increasing n k,
      kCoeff omega e he I (e (f.symm x)) * minorCoord e f I J x := by
  have hp : f.symm x ∈ e.source := hx.2
  have hq : f.symm x ∈ f.source := f.map_target hx.1
  rw [kCoeff_read hf hx.1,chart_coefficient_change he hp hf hq]
  apply Finset.sum_congr rfl
  intro I _
  rw [kCoeff_read he (e.map_source hp)]
  have H : ∀ q (hq' : q ∈ e.source), q = f.symm x →
      omega q (fun r => coordBasis he hq' (I.1 r)) =
        omega (f.symm x) (fun r => coordBasis he hp (I.1 r)) := by
    intro q hq' h
    subst q
    rfl
  rw [H _ _ (e.left_inv hp)]
  simp only [jacMinor,jacobian,minorCoord,f.right_inv hx.1]

private theorem minor_smooth {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (I J : Increasing n k) : ContDiffOn ℝ ∞ (minorCoord e f I J) (overlapK e f) := by
  have HD := (transitionK_smooth he hf).fderiv_of_isOpen (overlapK_open e f) (m := ∞) (by simp)
  have Hentry (r s : Fin k) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (e ∘ f.symm) x
      (EuclideanSpace.basisFun (Fin n) ℝ (J.1 s)) (I.1 r)) (overlapK e f) := by
    let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) (I.1 r)
    have H : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (e ∘ f.symm) x
        (EuclideanSpace.basisFun (Fin n) ℝ (J.1 s))) (overlapK e f) := HD.clm_apply contDiffOn_const
    exact P.contDiff.comp_contDiffOn H
  unfold minorCoord
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (contDiffOn_prod (fun s _ => Hentry (σ s) s))

/-- Math Workspace anchor: h-5edcf310b534ed0f
Finite sums of genuine Jacobian minors and old coefficient functions prove
smoothness of all new coefficients on the true chart overlap. -/
theorem coefficient_smooth_across {omega : KForm (M := M) (n := n) k}
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
    (H : SmoothKChart omega e he) (J : Increasing n k) :
    ContDiffOn ℝ ∞ (kCoeff omega f hf J) (overlapK e f) := by
  have HA (I : Increasing n k) : ContDiffOn ℝ ∞ (fun x => kCoeff omega e he I (e (f.symm x)))
      (overlapK e f) :=
    (H I).comp (transitionK_smooth he hf) (fun _ hx => e.map_source hx.2)
  have HS : ContDiffOn ℝ ∞ (fun x => ∑ I : Increasing n k,
      kCoeff omega e he I (e (f.symm x)) * minorCoord e f I J x) (overlapK e f) :=
    ContDiffOn.sum (fun I _ => (HA I).mul (minor_smooth he hf I J))
  exact HS.congr (fun x hx => kCoeff_change he hf hx J)

/-- Math Workspace anchor: h-5edcf310b534ed0f
Checking any collection of compatible charts covering the domain (one through
every point) is sufficient, as well as necessary. -/
theorem smoothK_iff_cover (omega : KForm (M := M) (n := n) k) :
    SmoothKForm omega ↔ ∀ p : M, ∃
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M),
      p ∈ e.source ∧ SmoothKChart omega e he := by
  constructor
  · intro H p
    exact ⟨chartAt _ p,chart_mem_maximalAtlas p,mem_chart_source _ p,H _ _⟩
  · intro H f hf J x hx
    obtain ⟨e,he,hp,hS⟩ := H (f.symm x)
    exact ((coefficient_smooth_across he hf hS J).contDiffAt
      ((overlapK_open e f).mem_nhds ⟨hx,hp⟩)).contDiffWithinAt

/-- The scalar underlying an actual alternating zero-form field. -/
noncomputable def zeroScalar (omega : KForm (M := M) (n := n) 0) (p : M) : ℝ :=
  omega p Fin.elim0

/-- Math Workspace anchor: h-5edcf310b534ed0f
For zero-forms the coordinate smoothness definition is exactly the usual
smoothness of the scalar function on the manifold. -/
theorem smooth_zero_iff (omega : KForm (M := M) (n := n) 0) :
    SmoothKForm omega ↔ ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) (𝓘(ℝ,ℝ)) ∞ (zeroScalar omega) := by
  have Hcoef (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M)
      (I : Increasing n 0) : EqOn (kCoeff omega e he I) (zeroScalar omega ∘ e.symm) e.target := by
    intro x hx
    rw [kCoeff_read he hx]
    change omega (e.symm x) _ = omega (e.symm x) Fin.elim0
    congr 1
    exact Subsingleton.elim _ _
  constructor
  · intro H p
    let e := chartAt (EuclideanSpace ℝ (Fin n)) p
    have he : e ∈ maximalAtlas (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞ M := chart_mem_maximalAtlas p
    have hp : p ∈ e.source := mem_chart_source _ _
    have hs : ContDiffOn ℝ ∞ (zeroScalar omega ∘ e.symm) e.target :=
      (H e he default).congr (fun x hx => (Hcoef e he default hx).symm)
    have hw : ContMDiffOn (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) (𝓘(ℝ,ℝ)) ∞ (zeroScalar omega) e.source := by
      have htarget : (OpenPartialHomeomorph.refl ℝ) ∈ maximalAtlas (𝓘(ℝ,ℝ)) ∞ ℝ :=
        chart_mem_maximalAtlas (0 : ℝ)
      apply (contMDiffOn_iff_of_mem_maximalAtlas' he htarget Subset.rfl (fun _ _ => mem_univ _)).mpr
      simpa [OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,e.image_source_eq_target] using hs
    exact hw.contMDiffAt (e.open_source.mem_nhds hp)
  · intro H e he I
    have hs : ContDiffOn ℝ ∞ (zeroScalar omega ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.mp (H.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas he))
    exact hs.congr (Hcoef e he I)

end Coordinates

section WedgeTwo

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two covectors wedged by the actual determinant construction. -/
noncomputable def wedgeTwo (alpha beta : V →ₗ[ℝ] ℝ) : Alt V 2 :=
  wedgeList ![alpha,beta]

/-- Math Workspace anchor: h-3172b87a6c4c02cd
The actual two-form evaluates by exactly the textbook alternating formula. -/
theorem wedgeTwo_apply (alpha beta : V →ₗ[ℝ] ℝ) (v : Fin 2 → V) :
    wedgeTwo alpha beta v = alpha (v 0) * beta (v 1) - alpha (v 1) * beta (v 0) := by
  rw [wedgeTwo,wedgeList_apply,Matrix.det_fin_two]
  rfl

/-- Math Workspace anchor: h-f99dafe33c9e4861
The genuine two-covector wedge is zero exactly when the covectors are
linearly dependent. This proof uses the nonzero reading of a covector. -/
theorem wedgeTwo_zero_iff (lambda mu : V →ₗ[ℝ] ℝ) :
    wedgeTwo lambda mu = 0 ↔ ¬ LinearIndependent ℝ ![lambda,mu] := by
  rw [linearIndependent_fin2]
  change wedgeTwo lambda mu = 0 ↔ ¬ (mu ≠ 0 ∧ ∀ a : ℝ, a • mu ≠ lambda)
  constructor
  · intro H Hind
    obtain ⟨w,hw⟩ : ∃ w, mu w ≠ 0 := by
      by_contra! h
      exact Hind.1 (LinearMap.ext fun w => h w)
    have HC : (lambda w / mu w) • mu = lambda := by
      apply LinearMap.ext
      intro v
      have HD := congrArg (fun A : Alt V 2 => A ![w,v]) H
      change wedgeTwo lambda mu ![w,v] = (0 : Alt V 2) ![w,v] at HD
      rw [wedgeTwo_apply,AlternatingMap.zero_apply] at HD
      change lambda w * mu v - lambda v * mu w = 0 at HD
      change (lambda w / mu w) * mu v = lambda v
      field_simp [hw]
      linarith
    exact Hind.2 _ HC
  · intro H
    by_cases hm : mu = 0
    · subst mu
      ext v
      simp [wedgeTwo_apply]
    · obtain ⟨c,hc⟩ : ∃ c : ℝ, c • mu = lambda := by
        by_contra! hh
        exact H ⟨hm,hh⟩
      rw [← hc]
      ext v
      simp only [wedgeTwo_apply,LinearMap.smul_apply,smul_eq_mul,AlternatingMap.zero_apply]
      ring

end WedgeTwo

section ThreeExercise

abbrev Three := EuclideanSpace ℝ (Fin 3)

noncomputable def chartThree : OpenPartialHomeomorph Three Three := OpenPartialHomeomorph.refl Three
theorem chartThree_mem : chartThree ∈ maximalAtlas (𝓘(ℝ,Three)) ∞ Three :=
  chart_mem_maximalAtlas (0 : Three)
theorem chartThree_source (p : Three) : p ∈ chartThree.source := mem_univ _

noncomputable def eThree (p : Three) (i : Fin 3) : Tangent Three p :=
  coordBasis chartThree_mem (chartThree_source p) i

noncomputable def dxThree (p : Three) (i : Fin 3) : Cotangent Three p :=
  dx chartThree_mem (chartThree_source p) i

noncomputable def alphaThree (p : Three) : Cotangent Three p := dxThree p 0 + (2 : ℝ) • dxThree p 1
noncomputable def betaThree (p : Three) : Cotangent Three p := dxThree p 1 + dxThree p 2

/-- Math Workspace anchor: h-3172b87a6c4c02cd
The expansion is an equality of genuine alternating forms on the actual
tangent quotient, for all possible input vectors at every p. -/
theorem exercise_expansion (p : Three) :
    wedgeTwo (alphaThree p) (betaThree p) =
      wedgeTwo (dxThree p 0) (dxThree p 1) + wedgeTwo (dxThree p 0) (dxThree p 2) +
        (2 : ℝ) • wedgeTwo (dxThree p 1) (dxThree p 2) := by
  ext v
  simp only [alphaThree,betaThree,wedgeTwo_apply,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,AlternatingMap.add_apply,AlternatingMap.smul_apply]
  ring

noncomputable def uThree (p : Three) : Tangent Three p := eThree p 0 + eThree p 2
noncomputable def vThree (p : Three) : Tangent Three p := eThree p 1 + eThree p 2

/-- Math Workspace anchor: h-f99dafe33c9e4861
The two actual quotient vectors have precisely the stated coordinate
components, and all four linear functional readings have the expected values. -/
theorem exercise_readings (p : Three) :
    dxThree p 0 (uThree p) = 1 ∧ dxThree p 1 (uThree p) = 0 ∧ dxThree p 2 (uThree p) = 1 ∧
    dxThree p 0 (vThree p) = 0 ∧ dxThree p 1 (vThree p) = 1 ∧ dxThree p 2 (vThree p) = 1 ∧
    alphaThree p (uThree p) = 1 ∧ betaThree p (vThree p) = 2 ∧
    alphaThree p (vThree p) = 2 ∧ betaThree p (uThree p) = 1 := by
  simp [dxThree,eThree,uThree,vThree,alphaThree,betaThree,dx_on_basis,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul]
  norm_num

/-- Math Workspace anchor: h-f99dafe33c9e4861
The specified pair has zero wedge reading, but the first two basis
vectors give one, so the wedge really is not the zero two-form. -/
theorem exercise_wedge_readings (p : Three) :
    wedgeTwo (alphaThree p) (betaThree p) ![uThree p,vThree p] = 0 ∧
    wedgeTwo (alphaThree p) (betaThree p) ![eThree p 0,eThree p 1] = 1 := by
  rcases exercise_readings p with ⟨_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩
  constructor
  · rw [wedgeTwo_apply]
    change alphaThree p (uThree p) * betaThree p (vThree p) -
      alphaThree p (vThree p) * betaThree p (uThree p) = 0
    norm_num [h₁,h₂,h₃,h₄]
  · rw [wedgeTwo_apply]
    norm_num [alphaThree,betaThree,dxThree,eThree,dx_on_basis,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,show (2 : Fin 3) ≠ 1 by decide,show (2 : Fin 3) ≠ 0 by decide]

end ThreeExercise
end MathLibrary.DifferentialGeometry.AlternatingForms

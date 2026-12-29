import MathLibrary.DifferentialGeometry.SectionalCurvature
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.DifferentialGeometry.RicciCurvature
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
variable (g : Metric U) (p : U)
local notation "T" => Tangent (Euclidean n) p

def curvatureEndo (v w : T) : T →ₗ[ℝ] T where
  toFun u := curvatureAt (leviCivita g) p u v w
  map_add' u u' := curvatureAt_add_first _ p u u' v w
  map_smul' a u := curvatureAt_smul_first _ p a u v w

/-- Math Workspace anchor: h-faaa99aea8b665a4
Intrinsic Ricci tensor from the genuine curvature endomorphism's trace. -/
def ricci (v w : T) : ℝ := LinearMap.trace ℝ T (curvatureEndo g p v w)

theorem ricci_add_first (v v' w : T) :
    ricci g p (v+v') w=ricci g p v w+ricci g p v' w := by
  have h : curvatureEndo g p (v+v') w=curvatureEndo g p v w+curvatureEndo g p v' w := by
    ext u
    exact curvatureAt_add_second _ p u v v' w
  simp only [ricci,h,map_add]

theorem ricci_smul_first (a : ℝ) (v w : T) :
    ricci g p (a • v) w=a*ricci g p v w := by
  have h : curvatureEndo g p (a • v) w=a • curvatureEndo g p v w := by
    ext u
    exact curvatureAt_smul_second _ p a u v w
  simp only [ricci,h,map_smul,smul_eq_mul]

theorem ricci_add_second (v w w' : T) :
    ricci g p v (w+w')=ricci g p v w+ricci g p v w' := by
  have h : curvatureEndo g p v (w+w')=curvatureEndo g p v w+curvatureEndo g p v w' := by
    ext u
    exact curvatureAt_add_third _ p u v w w'
  simp only [ricci,h,map_add]

theorem ricci_smul_second (a : ℝ) (v w : T) :
    ricci g p v (a • w)=a*ricci g p v w := by
  have h : curvatureEndo g p v (a • w)=a • curvatureEndo g p v w := by
    ext u
    exact curvatureAt_smul_third _ p a u v w
  simp only [ricci,h,map_smul,smul_eq_mul]

def ricciBilin : LinearMap.BilinForm ℝ T where
  toFun v :=
    { toFun := ricci g p v
      map_add' := ricci_add_second g p v
      map_smul' := fun a w => ricci_smul_second g p a v w }
  map_add' v v' := by
    ext w
    exact ricci_add_first g p v v' w
  map_smul' a v := by
    ext w
    exact ricci_smul_first g p a v w

/-- The actual pointwise metric supplies the positive definite inner product. -/
@[implicit_reducible] def metricCore : InnerProductSpace.Core ℝ T where
  inner := fun x y => g.bilinear p x y
  conj_inner_symm x y := by simpa using g.symmetric p y x
  re_inner_nonneg x := by
    change 0 ≤ g.bilinear p x x
    by_cases h : x=0
    · simp [h]
    · exact (g.positive p x h).le
  add_left x y z := by simp [map_add,LinearMap.add_apply]
  smul_left x y r := by simp [map_smul,LinearMap.smul_apply,smul_eq_mul]
  definite x hx := by
    by_contra h
    exact (g.positive p x h).ne' hx

def MetricON (b : Basis (Fin n) ℝ T) : Prop :=
  ∀ i j, g.bilinear p (b i) (b j) = if i=j then 1 else 0

theorem exists_metric_basis : ∃ b : Basis (Fin n) ℝ T, MetricON g p b := by
  letI : InnerProductSpace.Core ℝ T := metricCore g p
  letI : NormedAddCommGroup T := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  letI : InnerProductSpace ℝ T := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ T)
  letI : Module.Finite ℝ T := Module.Finite.of_basis (tangentBasis p)
  let b := (stdOrthonormalBasis ℝ T).reindex (finCongr (tangent_finrank p))
  refine ⟨b.toBasis,?_⟩
  intro i j
  exact (orthonormal_iff_ite.mp b.orthonormal) i j

def metricBasis : Basis (Fin n) ℝ T := Classical.choose (exists_metric_basis g p)

theorem metricBasis_orthonormal : MetricON g p (metricBasis g p) :=
  Classical.choose_spec (exists_metric_basis g p)

omit [Nonempty ↥U] in
theorem metric_basis_repr (b : Basis (Fin n) ℝ T) (hb : MetricON g p b) (x : T) (i : Fin n) :
    b.repr x i=g.bilinear p x (b i) := by
  have H := congrArg (fun v => g.bilinear p v (b i)) (b.sum_repr x)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at H
  unfold MetricON at hb
  simp_rw [hb] at H
  simpa [mul_ite] using H

theorem ricci_orthobasis (b : Basis (Fin n) ℝ T) (hb : MetricON g p b) (v w : T) :
    ricci g p v w=∑ i, curvature4 g p (b i) v w (b i) := by
  rw [ricci,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,metric_basis_repr g p b hb]
  rfl

/-- Metric raising from the actual dual of the curve-quotient tangent space,
not a prescribed endomorphism satisfying a desired trace. -/
def raiseDual : Module.Dual ℝ T →ₗ[ℝ] T where
  toFun f := ∑ i, f (metricBasis g p i) • metricBasis g p i
  map_add' f h := by
    simp [add_smul,Finset.sum_add_distrib]
  map_smul' a f := by
    simp [mul_smul,Finset.smul_sum]

theorem raiseDual_reading (f : Module.Dual ℝ T) (v : T) :
    g.bilinear p (raiseDual g p f) v=f v := by
  let b := metricBasis g p
  change g.bilinear p (∑ i, f (b i) • b i) v=f v
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have H (i : Fin n) : g.bilinear p (b i) v=b.repr v i := by
    rw [g.symmetric p (b i) v,← metric_basis_repr g p b (metricBasis_orthonormal g p)]
  simp only [H]
  calc
    _ = f (∑ i, b.repr v i • b i) := by
      rw [map_sum]
      simp only [map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = f v := by rw [b.sum_repr]

def ricciEndo : T →ₗ[ℝ] T := (raiseDual g p).comp (ricciBilin g p)

theorem ricciEndo_reading (u v : T) : g.bilinear p (ricciEndo g p u) v=ricci g p u v :=
  raiseDual_reading g p (ricciBilin g p u) v

theorem ricciEndo_unique (B : T →ₗ[ℝ] T) (hB : ∀ u v, g.bilinear p (B u) v=ricci g p u v) :
    B=ricciEndo g p := by
  ext u
  have H : B u-ricciEndo g p u=0 := by
    by_contra h
    have hp := g.positive p _ h
    simp only [map_sub,LinearMap.sub_apply,hB,ricciEndo_reading,sub_self] at hp
    exact (lt_irrefl 0) hp
  exact sub_eq_zero.mp H

def scalarCurvature : ℝ := LinearMap.trace ℝ T (ricciEndo g p)

theorem scalar_orthobasis (b : Basis (Fin n) ℝ T) (hb : MetricON g p b) :
    scalarCurvature g p=∑ i, ricci g p (b i) (b i) := by
  rw [scalarCurvature,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,metric_basis_repr g p b hb,ricciEndo_reading]

theorem scalar_zero_dim (hn : n=0) : scalarCurvature g p=0 := by
  subst n
  rw [scalar_orthobasis g p (metricBasis g p) (metricBasis_orthonormal g p)]
  simp

/-- Math Workspace anchor: h-9cdd55b755308c85
Ricci symmetry follows by contraction of the actual first Bianchi identity. -/
theorem ricci_symm (v w : T) : ricci g p v w=ricci g p w v := by
  let b := metricBasis g p
  rw [ricci_orthobasis g p b (metricBasis_orthonormal g p),
    ricci_orthobasis g p b (metricBasis_orthonormal g p)]
  apply Finset.sum_congr rfl
  intro i _
  have H := curvature4_cyclic g p (b i) v w (b i)
  rw [curvature4_last_same g p v w (b i),curvature4_first_skew g p (b i) w v (b i)] at H
  linarith

theorem exists_metric_basis_with_unit (v : T) (hv : g.bilinear p v v=1) (i₀ : Fin n) :
    ∃ b : Basis (Fin n) ℝ T, MetricON g p b ∧ b i₀=v := by
  classical
  letI : InnerProductSpace.Core ℝ T := metricCore g p
  letI : NormedAddCommGroup T := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  letI : InnerProductSpace ℝ T := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ T)
  letI : Module.Finite ℝ T := Module.Finite.of_basis (tangentBasis p)
  let s : Set (Fin n) := {i₀}
  let f : Fin n → T := fun _ => v
  have hf : Orthonormal ℝ (s.restrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i=j := by
      apply Subtype.ext
      have hi : (i : Fin n)=i₀ := i.property
      have hj : (j : Fin n)=i₀ := j.property
      exact hi.trans hj.symm
    rw [if_pos hij]
    exact hv
  have hfin : Module.finrank ℝ T=Fintype.card (Fin n) := by simpa using tangent_finrank p
  obtain ⟨b,hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq hfin
  refine ⟨b.toBasis,?_,hb i₀ (by simp [s])⟩
  intro i j
  exact (orthonormal_iff_ite.mp b.orthonormal) i j

def pairIndex (i j : Fin n) : Fin 2 → Fin n := fun k => if k=0 then i else j

def pairVec (b : Basis (Fin n) ℝ T) (i j : Fin n) : Fin 2 → T := b ∘ pairIndex i j

omit [Nonempty ↥U] in
theorem pairVec_li (b : Basis (Fin n) ℝ T) (i j : Fin n) (hij : i≠j) :
    LinearIndependent ℝ (pairVec p b i j) := by
  apply b.linearIndependent.comp
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [pairIndex]

def spanPlane (b : Basis (Fin n) ℝ T) (i j : Fin n) (hij : i≠j) : SectionPlane p where
  carrier := Submodule.span ℝ (Set.range (pairVec p b i j))
  dim_two := by
    simpa using Module.finrank_eq_card_basis (Basis.span (pairVec_li p b i j hij))

omit [Nonempty ↥U] in
theorem spanPlane_carrier (b : Basis (Fin n) ℝ T) (i j : Fin n) (hij : i≠j) :
    (spanPlane p b i j hij).carrier = Submodule.span ℝ {b i,b j} := by
  change Submodule.span ℝ (Set.range (pairVec p b i j)) = _
  congr 1
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    fin_cases k <;> simp [pairVec,pairIndex]
  · intro h
    rcases Set.mem_insert_iff.mp h with h|h
    · exact ⟨0,by simpa [pairVec,pairIndex] using h.symm⟩
    · have h' : x=b j := h
      exact ⟨1,by simpa [pairVec,pairIndex] using h'.symm⟩

def spanPlaneBasis (b : Basis (Fin n) ℝ T) (i j : Fin n) (hij : i≠j) :
    Basis (Fin 2) ℝ (spanPlane p b i j hij).carrier := Basis.span (pairVec_li p b i j hij)

theorem spanPlane_K (b : Basis (Fin n) ℝ T) (hb : MetricON g p b) (i j : Fin n) (hij : i≠j) :
    sectionalCurvature g p (spanPlane p b i j hij) = curvature4 g p (b i) (b j) (b j) (b i) := by
  let b' := spanPlaneBasis p b i j hij
  have h0 : (b' 0 : T)=b i := by
    change (Basis.span (pairVec_li p b i j hij) 0 : T)=b i
    rw [Basis.coe_span_apply]
    simp [pairVec,pairIndex]
  have h1 : (b' 1 : T)=b j := by
    change (Basis.span (pairVec_li p b i j hij) 1 : T)=b j
    rw [Basis.coe_span_apply]
    simp [pairVec,pairIndex]
  have H := sectional_orthonormal g p (spanPlane p b i j hij) b'
    (by rw [h0,hb i i,if_pos rfl]) (by rw [h1,hb j j,if_pos rfl])
    (by rw [h0,h1,hb i j,if_neg hij])
  rwa [h0,h1] at H

theorem ricci_sectional_sum (b : Basis (Fin n) ℝ T) (hb : MetricON g p b) (i₀ : Fin n) :
    ricci g p (b i₀) (b i₀) =
      ∑ i, if h : i≠i₀ then sectionalCurvature g p (spanPlane p b i i₀ h) else 0 := by
  rw [ricci_orthobasis g p b hb]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · exact (spanPlane_K g p b hb i i₀ h).symm
  · have he : i=i₀ := not_ne_iff.mp h
    subst i
    exact curvature4_first_same g p (b i₀) (b i₀) (b i₀)

theorem ricci_unit_sectional_sum (v : T) (hv : g.bilinear p v v=1) :
    ∃ (b : Basis (Fin n) ℝ T) (i₀ : Fin n), MetricON g p b ∧ b i₀=v ∧
      ricci g p v v = ∑ i, if h : i≠i₀ then sectionalCurvature g p (spanPlane p b i i₀ h) else 0 := by
  have hv0 : v≠0 := by
    intro h
    simp [h] at hv
  letI : Module.Finite ℝ T := Module.Finite.of_basis (tangentBasis p)
  have hpos : 0<Module.finrank ℝ T := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v,hv0⟩
  rw [tangent_finrank] at hpos
  let i₀ : Fin n := ⟨0,hpos⟩
  obtain ⟨b,hb,hi⟩ := exists_metric_basis_with_unit g p v hv i₀
  refine ⟨b,i₀,hb,hi,?_⟩
  rw [← hi]
  exact ricci_sectional_sum g p b hb i₀

theorem scalar_two_dim (hn : n=2) :
    scalarCurvature g p=2*sectionalCurvature g p (wholeSection p hn) := by
  subst n
  let b := metricBasis g p
  have hb := metricBasis_orthonormal g p
  rw [scalar_orthobasis g p b hb,Fin.sum_univ_two]
  rw [ricci_orthobasis g p b hb,ricci_orthobasis g p b hb]
  simp only [Fin.sum_univ_two,curvature4_first_same,zero_add,add_zero]
  have h01 : (0 : Fin 2)≠1 := by decide
  have h10 : (1 : Fin 2)≠0 := by decide
  rw [← spanPlane_K g p b hb 0 1 h01,← spanPlane_K g p b hb 1 0 h10]
  rw [unique_section_in_two p rfl (spanPlane p b 0 1 h01),
    unique_section_in_two p rfl (spanPlane p b 1 0 h10)]
  ring

end
end MathLibrary.DifferentialGeometry.RicciCurvature

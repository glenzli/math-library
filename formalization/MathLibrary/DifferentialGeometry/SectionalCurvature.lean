import MathLibrary.DifferentialGeometry.CurvatureSymmetries
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace MathLibrary.DifferentialGeometry.SectionalCurvature
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CurvatureSymmetries

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
variable (g : Metric U) (p : U)
local notation "T" => Tangent (Euclidean n) p

/-- The genuinely two-dimensional linear subspace of the actual tangent
space, not an abstract labelled pair of vectors. -/
structure SectionPlane where
  carrier : Submodule ℝ T
  dim_two : Module.finrank ℝ carrier = 2

def planeBasis (σ : SectionPlane p) : Basis (Fin 2) ℝ σ.carrier := by
  letI : Module.Finite ℝ T := Module.Finite.of_basis (tangentBasis p)
  exact Module.finBasisOfFinrankEq ℝ σ.carrier σ.dim_two

def gramDet (u v : T) : ℝ :=
  g.bilinear p u u*g.bilinear p v v-(g.bilinear p u v)^2
def gramMatrix (u v : T) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g.bilinear p u u,g.bilinear p u v;g.bilinear p v u,g.bilinear p v v]

omit [Nonempty ↥U] in
theorem gramMatrix_det (u v : T) : (gramMatrix g p u v).det=gramDet g p u v := by
  rw [Matrix.det_fin_two]
  simp [gramMatrix,gramDet,pow_two,g.symmetric p v u]

omit [Nonempty ↥U] in
theorem gramMatrix_congruence (u v : T) (a b c d : ℝ) :
    gramMatrix g p (a • u+b • v) (c • u+d • v) =
      (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ) * gramMatrix g p u v *
        (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] <;> ring

def sectionalRatio (u v : T) : ℝ := curvature4 g p u v v u/gramDet g p u v

omit [Nonempty ↥U] in
/-- A Gram determinant for an actual basis of a true two-plane is strictly
positive, by an actual orthogonalized nonzero vector and actual positivity. -/
theorem basis_gram_pos (σ : Submodule ℝ T) (b : Basis (Fin 2) ℝ σ) :
    0<gramDet g p (b 0 : T) (b 1 : T) := by
  let u : T := b 0
  let v : T := b 1
  have hu : u≠0 := by
    intro h
    have H : b 0=0 := Subtype.ext h
    have H' := congrArg (fun x => b.repr x 0) H
    simp at H'
  have hpos : 0<g.bilinear p u u := g.positive p u hu
  let c := g.bilinear p u v/g.bilinear p u u
  have hw : v-c • u≠0 := by
    intro h
    have H : b 1-c • b 0=0 := Subtype.ext h
    have H' := congrArg (fun x => b.repr x 1) H
    simp [map_sub,map_smul] at H'
  have H := g.positive p (v-c • u) hw
  have HE : gramDet g p u v =
      g.bilinear p u u * g.bilinear p (v-c • u) (v-c • u) := by
    unfold gramDet
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [g.symmetric p v u]
    dsimp [c]
    field_simp [hpos.ne']
    ring
  change 0<gramDet g p u v
  rw [HE]
  exact mul_pos hpos H

theorem curvature4_first_same (u w z : T) : curvature4 g p u u w z=0 := by
  have H := curvature4_first_skew g p u u w z
  linarith
theorem curvature4_last_same (u v w : T) : curvature4 g p u v w w=0 := by
  have H := curvature4_last_skew g p u v w w
  linarith

/-- Alternation in the first pair yields the exact determinant factor. -/
theorem curvature4_first_change (u v w z : T) (a b c d : ℝ) :
    curvature4 g p (a • u+b • v) (c • u+d • v) w z =
      (a*d-b*c)*curvature4 g p u v w z := by
  simp only [curvature4_add_first,curvature4_add_second,curvature4_smul_first,curvature4_smul_second,
    curvature4_first_same,mul_zero]
  rw [curvature4_first_skew g p u v w z]
  ring

/-- The determinant factor in the last pair, here with its arguments reversed
as in the numerator of sectional curvature. -/
theorem curvature4_last_change (u v w z : T) (a b c d : ℝ) :
    curvature4 g p u v (c • w+d • z) (a • w+b • z) =
      (a*d-b*c)*curvature4 g p u v z w := by
  simp only [curvature4_add_third,curvature4_add_fourth,curvature4_smul_third,curvature4_smul_fourth,
    curvature4_last_same,mul_zero]
  rw [curvature4_last_skew g p u v z w]
  ring

/-- The numerator of the true sectional-curvature ratio changes by det². -/
theorem curvature_numerator_change (u v : T) (a b c d : ℝ) :
    curvature4 g p (a • u+b • v) (c • u+d • v) (c • u+d • v) (a • u+b • v) =
      (a*d-b*c)^2 * curvature4 g p u v v u := by
  rw [curvature4_first_change,curvature4_last_change]
  ring

omit [Nonempty ↥U] in
/-- Exact Gram determinant congruence transformation, directly verified
using the actual metric bilinear form and symmetry. -/
theorem gram_change (u v : T) (a b c d : ℝ) :
    gramDet g p (a • u+b • v) (c • u+d • v) =
      (a*d-b*c)^2 * gramDet g p u v := by
  unfold gramDet
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [g.symmetric p v u]
  ring

theorem sectionalRatio_change (u v : T) (a b c d : ℝ)
    (hG : gramDet g p u v≠0) (hδ : a*d-b*c≠0) :
    sectionalRatio g p (a • u+b • v) (c • u+d • v) = sectionalRatio g p u v := by
  unfold sectionalRatio
  rw [curvature_numerator_change,gram_change]
  field_simp [hG,hδ]

omit [Nonempty ↥U] in
/-- Every genuine basis of a two-plane is the asserted linear combination of
every other genuine basis, using actual basis representation. -/
theorem basis_change_first (σ : Submodule ℝ T) (b b' : Basis (Fin 2) ℝ σ) :
    (b' 0 : T) = (b.repr (b' 0) 0) • (b 0 : T) + (b.repr (b' 0) 1) • (b 1 : T) := by
  have H := b.sum_repr (b' 0)
  rw [Fin.sum_univ_two] at H
  exact (congrArg (fun x : σ => (x:T)) H).symm

omit [Nonempty ↥U] in
theorem basis_change_second (σ : Submodule ℝ T) (b b' : Basis (Fin 2) ℝ σ) :
    (b' 1 : T) = (b.repr (b' 1) 0) • (b 0 : T) + (b.repr (b' 1) 1) • (b 1 : T) := by
  have H := b.sum_repr (b' 1)
  rw [Fin.sum_univ_two] at H
  exact (congrArg (fun x : σ => (x:T)) H).symm

include g in
omit [Nonempty ↥U] in
theorem basis_change_det_ne_zero (σ : Submodule ℝ T) (b b' : Basis (Fin 2) ℝ σ) :
    b.repr (b' 0) 0 * b.repr (b' 1) 1 - b.repr (b' 0) 1 * b.repr (b' 1) 0 ≠ 0 := by
  let a := b.repr (b' 0) 0
  let bb := b.repr (b' 0) 1
  let c := b.repr (b' 1) 0
  let d := b.repr (b' 1) 1
  have H := basis_gram_pos g p σ b'
  rw [basis_change_first p σ b b',basis_change_second p σ b b',gram_change] at H
  change 0<(a*d-bb*c)^2 * gramDet g p (b 0 : T) (b 1 : T) at H
  intro hz
  change a*d-bb*c=0 at hz
  rw [hz,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at H
  exact (lt_irrefl 0) H

theorem sectionalRatio_basis_independent (σ : Submodule ℝ T) (b b' : Basis (Fin 2) ℝ σ) :
    sectionalRatio g p (b' 0 : T) (b' 1 : T) =
      sectionalRatio g p (b 0 : T) (b 1 : T) := by
  rw [basis_change_first p σ b b',basis_change_second p σ b b']
  exact sectionalRatio_change g p _ _ _ _ _ _
    (basis_gram_pos g p σ b).ne' (basis_change_det_ne_zero g p σ b b')

/-- Math Workspace anchor: h-d07cc71b64de77bd
Actual well-defined sectional curvature of a genuine two-dimensional
subspace, with exact value in every actual choice of its basis. -/
def sectionalCurvature (σ : SectionPlane p) : ℝ :=
  sectionalRatio g p (planeBasis p σ 0 : T) (planeBasis p σ 1 : T)

theorem sectionalCurvature_eq (σ : SectionPlane p) (b : Basis (Fin 2) ℝ σ.carrier) :
    sectionalCurvature g p σ = sectionalRatio g p (b 0 : T) (b 1 : T) := by
  exact sectionalRatio_basis_independent g p σ.carrier b (planeBasis p σ)

theorem sectional_orthonormal (σ : SectionPlane p) (b : Basis (Fin 2) ℝ σ.carrier)
    (h0 : g.bilinear p (b 0 : T) (b 0 : T)=1)
    (h1 : g.bilinear p (b 1 : T) (b 1 : T)=1)
    (ho : g.bilinear p (b 0 : T) (b 1 : T)=0) :
    sectionalCurvature g p σ=curvature4 g p (b 0 : T) (b 1 : T) (b 1 : T) (b 0 : T) := by
  rw [sectionalCurvature_eq g p σ b,sectionalRatio,gramDet,h0,h1,ho]
  simp

theorem tangent_finrank : Module.finrank ℝ T=n := by
  simpa using Module.finrank_eq_card_basis (tangentBasis p)

theorem no_section_below_two (hn : n<2) : IsEmpty (SectionPlane p) := by
  letI : Module.Finite ℝ T := Module.Finite.of_basis (tangentBasis p)
  refine ⟨fun σ => ?_⟩
  have H := Submodule.finrank_le σ.carrier
  rw [σ.dim_two,tangent_finrank] at H
  exact (not_le_of_gt hn) H

theorem section_is_whole_in_two (hn : n=2) (σ : SectionPlane p) : σ.carrier=⊤ := by
  letI : Module.Finite ℝ T := Module.Finite.of_basis (tangentBasis p)
  apply Submodule.eq_top_of_finrank_eq
  rw [σ.dim_two,tangent_finrank,hn]

def wholeSection (hn : n=2) : SectionPlane p where
  carrier := ⊤
  dim_two := by rw [finrank_top,tangent_finrank,hn]

theorem unique_section_in_two (hn : n=2) (σ : SectionPlane p) :
    σ=wholeSection p hn := by
  cases σ with
  | mk W hW =>
    have H := section_is_whole_in_two p hn ⟨W,hW⟩
    change W=⊤ at H
    subst W
    rfl

end
end MathLibrary.DifferentialGeometry.SectionalCurvature

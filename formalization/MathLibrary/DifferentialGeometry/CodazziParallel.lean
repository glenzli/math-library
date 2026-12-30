import MathLibrary.DifferentialGeometry.CurvatureSymmetries
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace MathLibrary.DifferentialGeometry.CodazziParallel
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.LeviCivita

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
abbrev VF (U : Opens (Euclidean n)) := CoordinateConnection.Field U
abbrev ShapeMatrix (U : Opens (Euclidean n)) := Matrix (Fin n) (Fin n) (Scalar U)

/-- Smooth coefficient tensor acting on the genuine smooth tangent
sections via their full coordinate representation. It is linear over
smooth scalars, not a purely abstract operator. -/
def shape (A : ShapeMatrix U) : VF U →ₗ[ℝ] VF U :=
  A.mulVecLin.restrictScalars ℝ

def shapeAt (A : ShapeMatrix U) (p : U) : (Fin n→ℝ) →ₗ[ℝ] (Fin n→ℝ) :=
  Matrix.mulVecLin (fun i j=>A i j p : Matrix (Fin n) (Fin n) ℝ)

def value (p : U) : VF U →ₗ[ℝ] (Fin n→ℝ) where
  toFun X i := X i p
  map_add' X Y := by funext i; rfl
  map_smul' a X := by funext i; rfl

omit [Nonempty ↥U] in
theorem value_ext {X Y : VF U} (h : ∀ p : U,value p X=value p Y) : X=Y := by
  funext i
  apply ContMDiffMap.ext
  intro p
  exact congrFun (h p) i

omit [Nonempty ↥U] in
theorem shape_value (A : ShapeMatrix U) (p : U) (X : VF U) :
    value p (shape A X)=shapeAt A p (value p X) := by
  funext i
  change (ContMDiffMap.evalRingHom p) (∑ j,A i j*X j)=∑ j,A i j p*X j p
  simp only [map_sum,map_mul]
  rfl

/-- The computed action really reads the corresponding linear map on an
actual curve-quotient tangent vector, not a free-standing vector space. -/
theorem shape_tangent_read (A : ShapeMatrix U) (p : U) (X : VF U) (i : Fin n) :
    (tangentBasis p).repr (realize (shape A X) p) i=shapeAt A p (value p X) i := by
  rw [realize_coordinate]
  exact congrFun (shape_value A p X) i

/-- The source hypothesis of two distinct constant principal directions
whose two eigenspaces span each actual tangent fiber. The full smooth
field decomposition is derived, rather than assumed. -/
def TwoRoots (A : ShapeMatrix U) (lam mu : ℝ) : Prop :=
  ∀ (p : U) (x : Fin n→ℝ),∃ a b : Fin n→ℝ,
    a+b=x ∧ shapeAt A p a=lam • a ∧ shapeAt A p b=mu • b

omit [Nonempty ↥U] in
theorem pointwise_polynomial (A : ShapeMatrix U) (lam mu : ℝ) (h : TwoRoots A lam mu)
    (p : U) (x : Fin n→ℝ) :
    shapeAt A p (shapeAt A p x)=(lam+mu) • shapeAt A p x-(lam*mu) • x := by
  obtain ⟨a,b,hx,ha,hb⟩ := h p x
  rw [←hx]
  simp only [map_add,map_smul,ha,hb]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

omit [Nonempty ↥U] in
theorem shape_polynomial (A : ShapeMatrix U) (lam mu : ℝ) (h : TwoRoots A lam mu)
    (X : VF U) : shape A (shape A X)=(lam+mu) • shape A X-(lam*mu) • X := by
  apply value_ext
  intro p
  rw [shape_value,shape_value,map_sub,map_smul,map_smul,shape_value]
  exact pointwise_polynomial A lam mu h p (value p X)

omit [Nonempty ↥U] in
theorem root_image (A : ShapeMatrix U) (lam mu : ℝ) (h : TwoRoots A lam mu)
    (X : VF U) :
    shape A (mu • X-shape A X)=lam • (mu • X-shape A X) := by
  rw [map_sub,map_smul,shape_polynomial A lam mu h X]
  simp only [smul_sub,smul_smul]
  module

omit [Nonempty ↥U] in
theorem roots_swap (A : ShapeMatrix U) (lam mu : ℝ) (h : TwoRoots A lam mu) : TwoRoots A mu lam := by
  intro p x
  obtain ⟨a,b,hab,ha,hb⟩ := h p x
  exact ⟨b,a,by rwa [add_comm],hb,ha⟩

omit [Nonempty ↥U] in
theorem common_eigen_zero (A : ShapeMatrix U) (lam mu : ℝ) (hne : lam≠mu) (X : VF U)
    (hlam : shape A X=lam • X) (hmu : shape A X=mu • X) : X=0 := by
  have h : (lam-mu) • X=0 := by rw [sub_smul,←hlam,←hmu,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

omit [Nonempty ↥U] in
theorem smooth_split (A : ShapeMatrix U) (lam mu : ℝ) (hne : lam≠mu) (h : TwoRoots A lam mu)
    (X : VF U) :
    ∃ L M : VF U,L+M=X ∧ shape A L=lam • L ∧ shape A M=mu • M := by
  let L : VF U := (mu-lam)⁻¹ • (mu • X-shape A X)
  let M : VF U := (lam-mu)⁻¹ • (lam • X-shape A X)
  have hL : shape A L=lam • L := by
    dsimp [L]
    rw [map_smul,root_image A lam mu h]
    simp only [smul_smul,mul_comm]
  have hM : shape A M=mu • M := by
    dsimp [M]
    rw [map_smul,root_image A mu lam (roots_swap A lam mu h)]
    simp only [smul_smul,mul_comm]
  refine ⟨L,M,?_,hL,hM⟩
  have hmulam : mu-lam≠0 := sub_ne_zero.mpr hne.symm
  have hlammu : lam-mu≠0 := sub_ne_zero.mpr hne
  have H₁ : (mu-lam)⁻¹*mu+(lam-mu)⁻¹*lam=1 := by field_simp [hmulam,hlammu]; ring
  have H₂ : (mu-lam)⁻¹+(lam-mu)⁻¹=0 := by field_simp [hmulam,hlammu]; ring
  dsimp [L,M]
  simp only [smul_sub,smul_smul]
  calc
    _ = ((mu-lam)⁻¹*mu+(lam-mu)⁻¹*lam) • X-((mu-lam)⁻¹+(lam-mu)⁻¹) • shape A X := by
      rw [add_smul,add_smul]; abel
    _ = X := by rw [H₁,H₂,one_smul,zero_smul,sub_zero]

def selfAdjoint (g : Metric U) (A : ShapeMatrix U) : Prop :=
  ∀ X Y, pairing (metricTensor g) (shape A X) Y=pairing (metricTensor g) X (shape A Y)

def nablaS (g : Metric U) (A : ShapeMatrix U) (X Y : VF U) : VF U :=
  (leviCivita g).nabla X (shape A Y)-shape A ((leviCivita g).nabla X Y)

def codazzi (g : Metric U) (A : ShapeMatrix U) : Prop :=
  ∀ X Y,nablaS g A X Y=nablaS g A Y X

/-- Here mu is explicitly a real scalar, not a smooth function. The
ℝ-linearity of the genuine connection is precisely the step using
constancy of the principal curvature. -/
theorem constant_root_derivative (g : Metric U) (A : ShapeMatrix U) (mu : ℝ)
    (X Y : VF U) (hY : shape A Y=mu • Y) :
    nablaS g A X Y=mu • (leviCivita g).nabla X Y-shape A ((leviCivita g).nabla X Y) := by
  rw [nablaS,hY,map_smul]

/-- With a variable eigenvalue the extra genuine directional derivative
cannot be dropped. -/
theorem varying_root_derivative (g : Metric U) (A : ShapeMatrix U) (f : Scalar U)
    (X Y : VF U) (hY : shape A Y=scale f Y) :
    nablaS g A X Y=scale (direction X f) Y+
      scale f ((leviCivita g).nabla X Y)-shape A ((leviCivita g).nabla X Y) := by
  rw [nablaS,hY,(leviCivita g).leibniz]

theorem mixed_principal (g : Metric U) (A : ShapeMatrix U) (lam mu : ℝ)
    (hne : lam≠mu) (h : TwoRoots A lam mu) (hc : codazzi g A)
    (X Y : VF U) (hx : shape A X=lam • X) (hy : shape A Y=mu • Y) :
    shape A ((leviCivita g).nabla Y X)=lam • (leviCivita g).nabla Y X ∧
    shape A ((leviCivita g).nabla X Y)=mu • (leviCivita g).nabla X Y := by
  let D := leviCivita g
  let L : VF U := mu • D.nabla X Y-shape A (D.nabla X Y)
  let M : VF U := lam • D.nabla Y X-shape A (D.nabla Y X)
  have H : L=M := by
    dsimp [L,M,D]
    rw [←constant_root_derivative g A mu X Y hy,←constant_root_derivative g A lam Y X hx]
    exact hc X Y
  have hL : shape A L=lam • L := root_image A lam mu h (D.nabla X Y)
  have hM : shape A M=mu • M := root_image A mu lam (roots_swap A lam mu h) (D.nabla Y X)
  rw [←H] at hM
  have hL0 : L=0 := common_eigen_zero A lam mu hne L hL hM
  have hM0 : M=0 := H.symm.trans hL0
  exact ⟨(sub_eq_zero.mp hM0).symm,(sub_eq_zero.mp hL0).symm⟩

theorem pair_smul_left (g : Metric U) (a : ℝ) (X Y : VF U) :
    pairing (metricTensor g) (a • X) Y=a • pairing (metricTensor g) X Y := by
  apply ContMDiffMap.ext
  intro p
  rw [pairing_actual,realize_smul]
  simp only [map_smul,LinearMap.smul_apply,ContMDiffMap.coe_smul,Pi.smul_apply,pairing_actual]

theorem pair_smul_right (g : Metric U) (a : ℝ) (X Y : VF U) :
    pairing (metricTensor g) X (a • Y)=a • pairing (metricTensor g) X Y := by
  rw [pairing_symm _ X (a • Y),pair_smul_left,pairing_symm _ Y X]

def pairLinearLeft (g : Metric U) (Y : VF U) : VF U →ₗ[ℝ] Scalar U :=
  {toFun X:=pairing (metricTensor g) X Y,
   map_add' X X':=pairing_add_left _ X X' Y,
   map_smul' a X:=pair_smul_left g a X Y}

theorem pair_sub_left (g : Metric U) (X Y Z : VF U) :
    pairing (metricTensor g) (X-Y) Z=pairing (metricTensor g) X Z-pairing (metricTensor g) Y Z :=
  (pairLinearLeft g Z).map_sub X Y

theorem principal_orthogonal (g : Metric U) (A : ShapeMatrix U) (lam mu : ℝ) (hne : lam≠mu)
    (hA : selfAdjoint g A) (X Y : VF U)
    (hx : shape A X=lam • X) (hy : shape A Y=mu • Y) : pairing (metricTensor g) X Y=0 := by
  have H := hA X Y
  rw [hx,hy,pair_smul_left,pair_smul_right] at H
  have H' : (lam-mu) • pairing (metricTensor g) X Y=0 := by rw [sub_smul,H,sub_self]
  exact (smul_eq_zero.mp H').resolve_left (sub_ne_zero.mpr hne)

theorem positive_pair_zero (g : Metric U) (X : VF U) (h : pairing (metricTensor g) X X=0) :
    X=0 := by
  funext i
  apply ContMDiffMap.ext
  intro p
  have H := congrArg (fun f : Scalar U=>f p) h
  change pairing (metricTensor g) X X p=0 at H
  rw [pairing_actual] at H
  change g.bilinear p (realize X p) (realize X p)=0 at H
  have Hp : realize X p=0 := by
    by_contra h'
    exact (g.positive p _ h').ne' H
  rw [←realize_coordinate X p i,Hp,map_zero,Finsupp.zero_apply]
  rfl

/-- Orthogonality and the true Levi-Civita metric compatibility rule
force the same-distribution derivative to remain in that distribution.
Choose the projected opposite component of the derivative itself, so
no unproved smooth eigenfield extension is needed. -/
theorem same_principal (g : Metric U) (A : ShapeMatrix U) (lam mu : ℝ)
    (hne : lam≠mu) (h : TwoRoots A lam mu) (hA : selfAdjoint g A) (hc : codazzi g A)
    (X X' : VF U) (hx : shape A X=lam • X) (hx' : shape A X'=lam • X') :
    shape A ((leviCivita g).nabla X X')=lam • (leviCivita g).nabla X X' := by
  let D := leviCivita g
  let V := D.nabla X X'
  let Y := lam • V-shape A V
  have hy : shape A Y=mu • Y := root_image A mu lam (roots_swap A lam mu h) V
  have HXY := principal_orthogonal g A lam mu hne hA X' Y hx' hy
  have hDY : shape A (D.nabla X Y)=mu • D.nabla X Y :=
    (mixed_principal g A lam mu hne h hc X Y hx hy).2
  have HXD := principal_orthogonal g A lam mu hne hA X' (D.nabla X Y) hx' hDY
  have H := (leviCivita_properties g).2 X X' Y
  change direction X (pairing (metricTensor g) X' Y)=
    pairing (metricTensor g) V Y+pairing (metricTensor g) X' (D.nabla X Y) at H
  rw [HXY,HXD,add_zero] at H
  have hzero : direction X (0 : Scalar U)=0 := (directionLinear X).map_zero
  rw [hzero] at H
  have HVY : pairing (metricTensor g) V Y=0 := H.symm
  have HYY : pairing (metricTensor g) Y Y=0 := by
    change pairing (metricTensor g) (lam • V-shape A V) Y=0
    rw [pair_sub_left,pair_smul_left,hA V Y,hy,pair_smul_right,HVY,smul_zero,smul_zero,sub_zero]
  have HY0 := positive_pair_zero g Y HYY
  exact (sub_eq_zero.mp HY0).symm

/-- Math Workspace anchor: h-ce5756f807e34155
Original Ex38.1: both independently requested derivative identities
hold in every genuine local coordinate domain and use only the source
Codazzi and constant-eigenspace hypotheses. -/
theorem original_example (g : Metric U) (A : ShapeMatrix U) (lam mu : ℝ)
    (hne : lam≠mu) (h : TwoRoots A lam mu) (hA : selfAdjoint g A) (hc : codazzi g A)
    (X X' Y : VF U) (hx : shape A X=lam • X) (hx' : shape A X'=lam • X')
    (hy : shape A Y=mu • Y) :
    shape A ((leviCivita g).nabla Y X)=lam • (leviCivita g).nabla Y X ∧
    shape A ((leviCivita g).nabla X X')=lam • (leviCivita g).nabla X X' :=
  ⟨(mixed_principal g A lam mu hne h hc X Y hx hy).1,same_principal g A lam mu hne h hA hc X X' hx hx'⟩

theorem arbitrary_direction_preserves (g : Metric U) (A : ShapeMatrix U) (lam mu : ℝ)
    (hne : lam≠mu) (h : TwoRoots A lam mu) (hA : selfAdjoint g A) (hc : codazzi g A)
    (Z X : VF U) (hx : shape A X=lam • X) :
    shape A ((leviCivita g).nabla Z X)=lam • (leviCivita g).nabla Z X := by
  obtain ⟨L,M,hZ,hL,hM⟩ := smooth_split A lam mu hne h Z
  rw [←hZ,map_add,LinearMap.add_apply,map_add,
    same_principal g A lam mu hne h hA hc L X hL hx,
    (mixed_principal g A lam mu hne h hc X M hx hM).1,smul_add]

end
end MathLibrary.DifferentialGeometry.CodazziParallel

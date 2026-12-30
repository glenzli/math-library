import MathLibrary.DifferentialGeometry.CodazziParallel

namespace MathLibrary.DifferentialGeometry.MixedGauss
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.ConnectionCurvature (curvature)
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CodazziParallel

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]

/-- The curvature built from the actual connection and the actual
bracket preserves the smooth eigendistribution. -/
theorem curvature_preserves (g : Metric U) (A : ShapeMatrix U) (lam mu : ℝ)
    (hne : lam≠mu) (h : TwoRoots A lam mu) (hA : selfAdjoint g A) (hc : codazzi g A)
    (X Y Z : VF U) (hz : shape A Z=lam • Z) :
    shape A (curvature (leviCivita g) X Y Z)=lam • curvature (leviCivita g) X Y Z := by
  let D := leviCivita g
  have hYZ : shape A (D.nabla Y Z)=lam • D.nabla Y Z :=
    arbitrary_direction_preserves g A lam mu hne h hA hc Y Z hz
  have hXZ : shape A (D.nabla X Z)=lam • D.nabla X Z :=
    arbitrary_direction_preserves g A lam mu hne h hA hc X Z hz
  unfold curvature
  rw [map_sub,map_sub,
    arbitrary_direction_preserves g A lam mu hne h hA hc X (D.nabla Y Z) hYZ,
    arbitrary_direction_preserves g A lam mu hne h hA hc Y (D.nabla X Z) hXZ,
    arbitrary_direction_preserves g A lam mu hne h hA hc (bracket X Y) Z hz,
    smul_sub,smul_sub]

def constantField (x : Fin n→ℝ) : VF U := fun i=>ContMDiffMap.const (x i)

omit [Nonempty ↥U] in
theorem constant_value (p : U) (x : Fin n→ℝ) : value p (constantField x : VF U)=x := rfl

omit [Nonempty ↥U] in
/-- Every vector in either actual principal space at an arbitrary base
point extends to an actual smooth field in that eigen-distribution.
Use the already derived smooth spectral projector. -/
theorem eigen_extension (A : ShapeMatrix U) (lam mu : ℝ) (hne : lam≠mu)
    (h : TwoRoots A lam mu) (p : U) (x : Fin n→ℝ)
    (hx : shapeAt A p x=lam • x) :
    ∃ X : VF U, value p X=x ∧ shape A X=lam • X := by
  let W : VF U := constantField x
  let X : VF U := (mu-lam)⁻¹ • (mu • W-shape A W)
  refine ⟨X,?_,?_⟩
  · dsimp [X,W]
    rw [map_smul,map_sub,map_smul,shape_value,constant_value,hx,
      ←sub_smul,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm),one_smul]
  · dsimp [X]
    rw [map_smul,root_image A lam mu h]
    simp only [smul_smul,mul_comm]

theorem metric_positive_at (g : Metric U) (p : U) (X : VF U) (hX : value p X≠0) :
    0<pairing (metricTensor g) X X p := by
  rw [pairing_actual]
  change 0<g.bilinear p (realize X p) (realize X p)
  apply g.positive
  intro H
  apply hX
  funext i
  change X i p=0
  rw [←realize_coordinate X p i,H,map_zero,Finsupp.zero_apply]

/-- The source's ordinary Gauss identity for a constant-curvature
ambient hypersurface. The intrinsic curvature is the actual previously
defined Levi-Civita curvature, and the shape tensor is the actual
smooth fiberwise linear map. This is the supplied Gauss equation, not
an assumption of the desired principal-curvature product. -/
def spaceGauss (g : Metric U) (A : ShapeMatrix U) (c : ℝ) : Prop :=
  ∀ (p : U) (X Y : VF U),
    pairing (metricTensor g) (curvature (leviCivita g) X Y Y) X p=
      c*(pairing (metricTensor g) X X p*pairing (metricTensor g) Y Y p-
         pairing (metricTensor g) X Y p*pairing (metricTensor g) Y X p)+
      pairing (metricTensor g) (shape A X) X p*pairing (metricTensor g) (shape A Y) Y p-
      pairing (metricTensor g) (shape A X) Y p*pairing (metricTensor g) (shape A Y) X p

/-- Nonzero representatives in the two positive-rank principal spaces
at a base point. These follow from the source's positive multiplicities. -/
def BothNonzero (A : ShapeMatrix U) (lam mu : ℝ) : Prop :=
  ∃ (p : U) (x y : Fin n→ℝ),x≠0 ∧ y≠0 ∧
    shapeAt A p x=lam • x ∧ shapeAt A p y=mu • y

/-- Actual mixed tangent curvature pairing is zero, independently of
the ambient Gauss equation, by preservation of the two distributions. -/
theorem mixed_curvature_zero (g : Metric U) (A : ShapeMatrix U) (lam mu : ℝ)
    (hne : lam≠mu) (h : TwoRoots A lam mu) (hA : selfAdjoint g A) (hc : codazzi g A)
    (X Y : VF U) (hx : shape A X=lam • X) (hy : shape A Y=mu • Y) :
    pairing (metricTensor g) (curvature (leviCivita g) X Y Y) X=0 := by
  have H := curvature_preserves g A mu lam hne.symm (roots_swap A lam mu h) hA hc X Y Y hy
  exact principal_orthogonal g A mu lam hne.symm hA _ X H hx

/-- From the actual mixed curvature and the source Gauss equation,
obtain the necessary constant principal-curvature product (38.2). -/
theorem principal_product (g : Metric U) (A : ShapeMatrix U) (lam mu c : ℝ)
    (hne : lam≠mu) (h : TwoRoots A lam mu) (hA : selfAdjoint g A) (hc : codazzi g A)
    (hG : spaceGauss g A c) (hN : BothNonzero A lam mu) : lam*mu= -c := by
  obtain ⟨p,x,y,hx,hy,hxe,hye⟩ := hN
  obtain ⟨X,hX,hXe⟩ := eigen_extension A lam mu hne h p x hxe
  obtain ⟨Y,hY,hYe⟩ := eigen_extension A mu lam hne.symm (roots_swap A lam mu h) p y hye
  have hXX : 0<pairing (metricTensor g) X X p := metric_positive_at g p X (by rwa [hX])
  have hYY : 0<pairing (metricTensor g) Y Y p := metric_positive_at g p Y (by rwa [hY])
  have hXY := principal_orthogonal g A lam mu hne hA X Y hXe hYe
  have hYX := principal_orthogonal g A mu lam hne.symm hA Y X hYe hXe
  have hCurv := mixed_curvature_zero g A lam mu hne h hA hc X Y hXe hYe
  have H := hG p X Y
  rw [hCurv,hXe,hYe] at H
  simp only [pair_smul_left,hXY,hYX,ContMDiffMap.coe_zero,Pi.zero_apply,
    ContMDiffMap.coe_smul,Pi.smul_apply,smul_eq_mul,smul_zero,mul_zero,sub_zero] at H
  let a := pairing (metricTensor g) X X p
  let b := pairing (metricTensor g) Y Y p
  change (0:ℝ)=c*(a*b)+(lam*a)*(mu*b) at H
  have HF : (c+lam*mu)*(a*b)=0 := by linear_combination -H
  have hAB : a*b≠0 := (mul_pos hXX hYY).ne'
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp HF).resolve_right hAB)

/-- Either orientation or factor ordering of the actual spherical
product shape from the preceding source paragraph. Its two principal
curvatures must have opposite signs and product -1. -/
def spherePattern (a b : ℝ) : Prop :=
  ∃ R r : ℝ,0<R ∧ 0<r ∧ R^2+r^2=1 ∧
    ((a= -r/R ∧ b=R/r) ∨ (b= -r/R ∧ a=R/r) ∨
      (a=r/R ∧ b= -R/r) ∨ (b=r/R ∧ a= -R/r))

theorem sphere_pattern_product {a b : ℝ} (h : spherePattern a b) : a*b= -1 := by
  obtain ⟨R,r,hR,hr,_,h|h|h|h⟩ := h
  all_goals
    rw [h.1,h.2]
    field_simp [hR.ne',hr.ne']

theorem not_spherical {a b : ℝ} (ha : 0<a) (hb : 0<b) : ¬spherePattern a b := by
  intro h
  have H := sphere_pattern_product h
  linarith [mul_pos ha hb]

/-- Math Workspace anchor: h-086dc4e6dc2c498c
Original Ex38.5: in negative ambient curvature -4 and with a unit
principal curvature, the other is 4. The positive product is
incompatible with every spherical-product principal curvature pattern;
the numerical necessary condition does not extend that classification. -/
theorem original_example (g : Metric U) (A : ShapeMatrix U) (mu : ℝ)
    (hne : (1:ℝ)≠mu) (h : TwoRoots A 1 mu) (hA : selfAdjoint g A) (hc : codazzi g A)
    (hG : spaceGauss g A (-4)) (hN : BothNonzero A 1 mu) :
    mu=4 ∧ 0<mu ∧ ¬spherePattern 1 mu := by
  have H := principal_product g A 1 mu (-4) hne h hA hc hG hN
  norm_num at H
  exact ⟨H,by linarith,not_spherical one_pos (by linarith)⟩

end
end MathLibrary.DifferentialGeometry.MixedGauss

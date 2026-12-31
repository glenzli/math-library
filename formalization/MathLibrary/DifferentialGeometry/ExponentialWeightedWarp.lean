import MathLibrary.DifferentialGeometry.GaussianWeightedBochner
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace MathLibrary.DifferentialGeometry.ExponentialWeightedWarp
open Set TopologicalSpace Manifold ChartedSpace IsManifold InnerProductSpace Matrix Module
open scoped ContDiff Manifold Topology InnerProductSpace Real BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves (Tangent)
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean)
open MathLibrary.DifferentialGeometry.LeviCivita (Metric)
open MathLibrary.DifferentialGeometry.RicciCurvature
  (ricci ricci_symm ricciEndo ricciEndo_reading scalarCurvature scalar_orthobasis MetricON metric_basis_repr)
open MathLibrary.DifferentialGeometry.GaussianWeightedBochner
  (linearForm linear_gradient linear_hessian linear_laplace actualRicci actual_ricci_zero hessian)
noncomputable section

/-- Euclidean base of every positive dimension n=m+1; k is any positive
fiber dimension. Index 0 is exactly the source direction x₁. -/
abbrev E (m : ℕ) := Euclidean (m+1)
def basis (m : ℕ) (i : Fin (m+1)) : E m := EuclideanSpace.basisFun (Fin (m+1)) ℝ i

theorem basis_pair (m : ℕ) (i j : Fin (m+1)) :
    inner ℝ (basis m i) (basis m j)=if i=j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (m+1)) ℝ).orthonormal i j

theorem basis_norm (m : ℕ) (i : Fin (m+1)) : ‖basis m i‖=1 :=
  (EuclideanSpace.basisFun (Fin (m+1)) ℝ).orthonormal.1 i

def axis (m : ℕ) (b : ℝ) : E m := b • basis m 0

def weight (m k : ℕ) (b : ℝ) : E m→ℝ := linearForm (axis m (- (k:ℝ)*b))

def scale (m : ℕ) (b : ℝ) (x : E m) : ℝ := Real.exp (linearForm (axis m b) x)

theorem weight_coordinate (m k : ℕ) (b : ℝ) (x : E m) :
    weight m k b x= -(k:ℝ)*b*x 0 := by
  rw [weight,linearForm,axis,real_inner_smul_left,basis]
  exact congrArg (fun y : ℝ=> -(k:ℝ)*b*y) (EuclideanSpace.basisFun_inner (Fin (m+1)) ℝ x 0)

theorem scale_coordinate (m : ℕ) (b : ℝ) (x : E m) :
    scale m b x=Real.exp (b*x 0) := by
  rw [scale,linearForm,axis,real_inner_smul_left,basis]
  exact congrArg (fun y : ℝ=>Real.exp (b*y)) (EuclideanSpace.basisFun_inner (Fin (m+1)) ℝ x 0)

theorem scale_positive (m : ℕ) (b : ℝ) (x : E m) : 0<scale m b x := Real.exp_pos _

theorem scale_from_weight (m k : ℕ) (hk : 0<k) (b : ℝ) (x : E m) :
    scale m b x=Real.exp (-weight m k b x/(k:ℝ)) := by
  rw [scale_coordinate,weight_coordinate]
  congr 1
  have H : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

theorem weight_gradient (m k : ℕ) (b : ℝ) (x : E m) :
    gradient (weight m k b) x=axis m (-(k:ℝ)*b) := linear_gradient _ _

theorem weight_hessian (m k : ℕ) (b : ℝ) (x v w : E m) :
    hessian (weight m k b) x v w=0 := linear_hessian _ _ _ _

theorem weight_laplacian (m k : ℕ) (b : ℝ) (x : E m) :
    Laplacian.laplacian (weight m k b) x=0 := linear_laplace _ _

theorem weight_norm_sq (m k : ℕ) (b : ℝ) (x : E m) :
    ‖gradient (weight m k b) x‖^2=(k:ℝ)^2*b^2 := by
  rw [weight_gradient,axis,norm_smul,basis_norm,mul_one,Real.norm_eq_abs,sq_abs]
  ring

/-- Actual Fréchet derivative of the exponential warping factor. -/
theorem scale_hasFDeriv (m : ℕ) (b : ℝ) (x : E m) :
    HasFDerivAt (scale m b) (scale m b x • innerSL ℝ (axis m b)) x :=
  ((innerSL ℝ (axis m b)).hasFDerivAt (x:=x)).exp

theorem scale_gradient (m : ℕ) (b : ℝ) (x : E m) :
    gradient (scale m b) x=scale m b x • axis m b := by
  have H : HasGradientAt (scale m b) (scale m b x • axis m b) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert scale_hasFDeriv m b x using 1
    ext v
    simp [toDual_apply_apply]
  exact H.gradient

/-- The actual second derivatives used by (52.3) and (52.4). -/
theorem scale_hessian (m : ℕ) (b : ℝ) (x v w : E m) :
    hessian (scale m b) x v w=
      scale m b x*inner ℝ (axis m b) v*inner ℝ (axis m b) w := by
  unfold hessian
  rw [show gradient (scale m b)=(fun y=>scale m b y • axis m b) from funext (scale_gradient m b)]
  rw [((scale_hasFDeriv m b x).smul_const (axis m b)).fderiv]
  simp [real_inner_smul_left,smul_eq_mul]

theorem scale_second (m : ℕ) (b : ℝ) (x v w : E m) :
    iteratedFDeriv ℝ 2 (scale m b) x ![v,w]=
      scale m b x*inner ℝ (axis m b) v*inner ℝ (axis m b) w := by
  rw [iteratedFDeriv_two_apply]
  rw [show fderiv ℝ (scale m b)=(fun y=>scale m b y • innerSL ℝ (axis m b)) from
    funext (fun y=>(scale_hasFDeriv m b y).fderiv)]
  rw [((scale_hasFDeriv m b x).smul_const (innerSL ℝ (axis m b))).fderiv]
  simp [smul_eq_mul]

theorem axis_pair (m : ℕ) (b : ℝ) (i : Fin (m+1)) :
    inner ℝ (axis m b) (basis m i)=if i=0 then b else 0 := by
  rw [axis,real_inner_smul_left,basis_pair]
  by_cases hi : i=0 <;> simp [hi,eq_comm]

theorem scale_laplacian (m : ℕ) (b : ℝ) (x : E m) :
    Laplacian.laplacian (scale m b) x=scale m b x*b^2 := by
  have H := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (scale m b) (EuclideanSpace.basisFun (Fin (m+1)) ℝ)) x
  rw [show Laplacian.laplacian (scale m b) x=
    ∑ i : Fin (m+1),iteratedFDeriv ℝ 2 (scale m b) x ![basis m i,basis m i] from H]
  simp_rw [scale_second,axis_pair]
  rw [Finset.sum_eq_single (0:Fin (m+1))]
  · simp [pow_two,mul_assoc]
  · intro i _ hi; simp [hi]
  · simp

theorem scale_gradient_norm (m : ℕ) (b : ℝ) (x : E m) :
    ‖gradient (scale m b) x‖^2=(scale m b x)^2*b^2 := by
  rw [scale_gradient,axis,norm_smul,norm_smul,basis_norm,mul_one,
    Real.norm_of_nonneg (scale_positive m b x).le,Real.norm_eq_abs,mul_pow,sq_abs]

theorem cross_index_ne {m k : ℕ} (i : Fin (m+1)) (j : Fin k) :
    Fin.castAdd k i≠Fin.natAdd (m+1) j := by
  intro h
  have H := congrArg Fin.val h
  simp at H
  omega

section Actual
variable {m k : ℕ} {U : Opens (Euclidean (m+1+k))} [Nonempty ↥U]
variable (G : Metric U) (p : U) (x : E m) (b : ℝ)
variable (B : Basis (Fin (m+1+k)) ℝ (Tangent (Euclidean (m+1+k)) p))

def H (i : Fin (m+1)) : Tangent (Euclidean (m+1+k)) p := B (Fin.castAdd k i)
def V (j : Fin k) : Tangent (Euclidean (m+1+k)) p := B (Fin.natAdd (m+1) j)

/-- The exact tensor entries supplied by the preceding geometric
warped-curvature theorem for actual warped Riemannian metric G. The
horizontal vectors are lifts of the Euclidean coordinate frame;
the vertical vectors are the scaled fiber-orthonormal frame.
Ricci is the actual trace of the previously constructed LC curvature.
These are precisely (52.4), (52.5) and the vanishing mixed terms, before
substituting any particular values for Hess(a), Δa or |∇a|². The
flatness of the fiber is the original exercise hypothesis. -/
structure SourceWarpRicci : Prop where
  horiz : ∀ i j : Fin (m+1),ricci G p (H p B i) (H p B j)=
    actualRicci x (basis m i) (basis m j)-(k:ℝ)*
      hessian (scale m b) x (basis m i) (basis m j)/scale m b x
  vert : ∀ i j : Fin k,ricci G p (V p B i) (V p B j)=
    (if i=j then 1 else 0)*
      (-Laplacian.laplacian (scale m b) x/scale m b x-
       ((k:ℝ)-1)*‖gradient (scale m b) x‖^2/(scale m b x)^2)
  mixed : ∀ (i : Fin (m+1)) (j : Fin k),ricci G p (H p B i) (V p B j)=0

theorem horiz_read (S : SourceWarpRicci G p x b B) (i j : Fin (m+1)) :
    ricci G p (H p B i) (H p B j)=if i=0 ∧ j=0 then -(k:ℝ)*b^2 else 0 := by
  rw [S.horiz,actual_ricci_zero,scale_hessian,axis_pair,axis_pair]
  have ha := (scale_positive m b x).ne'
  by_cases hi:i=0 <;> by_cases hj:j=0 <;> simp [hi,hj]
  field_simp [ha]

theorem vert_read (S : SourceWarpRicci G p x b B) (i j : Fin k) :
    ricci G p (V p B i) (V p B j)=if i=j then -(k:ℝ)*b^2 else 0 := by
  rw [S.vert,scale_laplacian,scale_gradient_norm]
  have ha := (scale_positive m b x).ne'
  by_cases hij:i=j
  · simp only [if_pos hij,one_mul]
    field_simp [ha]
    ring
  · simp [hij]

/-- True metric-raised Ricci spectral values in every horizontal
coordinate direction; off-diagonal entries, including mixed terms,
are verified rather than assuming a principal coordinate frame. -/
theorem horizontal_eigen (hb : MetricON G p B)
    (S : SourceWarpRicci G p x b B) (i : Fin (m+1)) :
    ricciEndo G p (H p B i)=(if i=0 then -(k:ℝ)*b^2 else 0) • H p B i := by
  apply B.repr.injective
  ext j
  rw [metric_basis_repr G p B hb,ricciEndo_reading,metric_basis_repr G p B hb]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change ricci G p (H p B i) (B j)=
    (if i=0 then -(k:ℝ)*b^2 else 0)*G.bilinear p (B (Fin.castAdd k i)) (B j)
  rw [hb]
  refine Fin.addCases ?_ ?_ j
  · intro l
    change ricci G p (H p B i) (H p B l)=_
    rw [horiz_read G p x b B S]
    by_cases hi : i=0 <;> by_cases hl : l=0 <;> simp [hi,hl,eq_comm]
  · intro l
    rw [show ricci G p (H p B i) (B (Fin.natAdd (m+1) l))=0 from S.mixed _ _]
    simp [cross_index_ne i l]

theorem vertical_eigen (hb : MetricON G p B)
    (S : SourceWarpRicci G p x b B) (i : Fin k) :
    ricciEndo G p (V p B i)=(-(k:ℝ)*b^2) • V p B i := by
  apply B.repr.injective
  ext j
  rw [metric_basis_repr G p B hb,ricciEndo_reading,metric_basis_repr G p B hb]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change ricci G p (V p B i) (B j)=
    (-(k:ℝ)*b^2)*G.bilinear p (B (Fin.natAdd (m+1) i)) (B j)
  rw [hb]
  refine Fin.addCases ?_ ?_ j
  · intro l
    rw [ricci_symm G p,show ricci G p (B (Fin.castAdd k l)) (V p B i)=0 from S.mixed _ _]
    simp [(cross_index_ne l i).symm]
  · intro l
    change ricci G p (V p B i) (V p B l)=_
    rw [vert_read G p x b B S]
    by_cases h : i=l
    · subst l; simp
    · have hn : Fin.natAdd (m+1) i≠Fin.natAdd (m+1) l := by
        intro he
        apply h
        apply Fin.ext
        have H := congrArg Fin.val he
        simpa using H
      simp [h,hn]

theorem scalar_read (hb : MetricON G p B) (S : SourceWarpRicci G p x b B) :
    scalarCurvature G p= -(k:ℝ)*((k:ℝ)+1)*b^2 := by
  rw [scalar_orthobasis G p B hb,Fin.sum_univ_add]
  change (∑ i : Fin (m+1),ricci G p (H p B i) (H p B i))+
    (∑ j : Fin k,ricci G p (V p B j) (V p B j))=_
  simp_rw [horiz_read G p x b B S,vert_read G p x b B S]
  simp [Finset.sum_ite_eq',Finset.sum_const,nsmul_eq_mul]
  ring

theorem scalar_formula (hk : 0<k) (hb : MetricON G p B) (S : SourceWarpRicci G p x b B) :
    scalarCurvature G p =
      0+2*Laplacian.laplacian (weight m k b) x-
      (1+1/(k:ℝ))*‖gradient (weight m k b) x‖^2+0 := by
  rw [scalar_read G p x b B hb S,weight_laplacian,weight_norm_sq]
  have h : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp
  ring

/-- Math Workspace anchor: h-cf345108208900bc
The actual source Ricci readings and scalar trace for every positive
base and integer fiber dimension, with true exp derivatives, and an
explicit use of the chapter's previously derived curvature reduction. -/
theorem original_exercise (hk : 0<k) (_hbpos : 0<b) (hb : MetricON G p B)
    (S : SourceWarpRicci G p x b B) :
    scale m b x=Real.exp (-weight m k b x/(k:ℝ)) ∧
    weight m k b x= -(k:ℝ)*b*x 0 ∧
    (∀ v w,hessian (scale m b) x v w/scale m b x=
      inner ℝ (axis m b) v*inner ℝ (axis m b) w) ∧
    (∀ i : Fin (m+1),ricciEndo G p (H p B i)=
      (if i=0 then -(k:ℝ)*b^2 else 0) • H p B i) ∧
    (∀ i : Fin k,ricciEndo G p (V p B i)=(-(k:ℝ)*b^2) • V p B i) ∧
    scalarCurvature G p= -(k:ℝ)*((k:ℝ)+1)*b^2 ∧
    scalarCurvature G p=0+2*Laplacian.laplacian (weight m k b) x-
      (1+1/(k:ℝ))*‖gradient (weight m k b) x‖^2+0 := by
  refine ⟨scale_from_weight m k hk b x,weight_coordinate m k b x,?_,
    horizontal_eigen G p x b B hb S,vertical_eigen G p x b B hb S,
    scalar_read G p x b B hb S,scalar_formula G p x b B hk hb S⟩
  intro v w
  rw [scale_hessian]
  field_simp [(scale_positive m b x).ne']

end Actual
end
end MathLibrary.DifferentialGeometry.ExponentialWeightedWarp

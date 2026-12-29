import MathLibrary.DifferentialGeometry.CurvatureAlgebraExercises
import MathLibrary.DifferentialGeometry.WarpedCoordinate
import MathLibrary.DifferentialGeometry.GeodesicCoordinate

namespace MathLibrary.DifferentialGeometry.VariationCurvature
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.WarpedCoordinate

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
variable {W : Opens (Euclidean 2)} [Nonempty ↥W]

abbrev Variation (W : Opens (Euclidean 2)) (U : Opens (Euclidean n)) :=
  C^∞⟮𝓘(ℝ,Euclidean 2), W; 𝓘(ℝ,Euclidean n), U⟯

variable (F : Variation W U)

/-- Actual pullback of smooth scalar maps along a true smooth variation. -/
def pullScalar : Scalar U →+* Scalar W where
  toFun f := ⟨f ∘ F,f.contMDiff.comp F.contMDiff⟩
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' f g := by ext; rfl
  map_mul' f g := by ext; rfl

omit [Nonempty ↥U] [Nonempty ↥W] in
@[simp] theorem pullScalar_apply (f : Scalar U) (p : W) : pullScalar F f p=f (F p) := rfl

def targetCoordinate (i : Fin n) : Scalar U :=
  ⟨fun p => (p : Euclidean n) i,
    (EuclideanSpace.proj i : Euclidean n →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_subtype_val⟩

theorem targetCoordinate_partial (i j : Fin n) :
    partialD i (targetCoordinate (U:=U) j) = if i=j then 1 else 0 := by
  apply ContMDiffMap.ext
  intro p
  have h : chartFunction (targetCoordinate (U:=U) j) =ᶠ[𝓝 (p:Euclidean n)] (fun x:Euclidean n=>x j) := by
    filter_upwards [U.isOpen.mem_nhds p.property] with x hx
    have ht : x∈(coordinates U).target := by rwa [coordinates_target]
    change ((coordinates U).symm x : Euclidean n) j=x j
    rw [← coordinates_apply ((coordinates U).symm x),(coordinates U).right_inv ht]
  change fderiv ℝ (chartFunction (targetCoordinate (U:=U) j)) (p:Euclidean n) _=_
  rw [h.fderiv_eq]
  change fderiv ℝ (EuclideanSpace.proj j : Euclidean n →L[ℝ] ℝ) (p:Euclidean n)
    (EuclideanSpace.basisFun (Fin n) ℝ i)=_
  rw [ContinuousLinearMap.fderiv]
  by_cases hij : i=j <;> simp [EuclideanSpace.basisFun_apply,hij,eq_comm]

theorem targetCoordinate_differential (p : U) (v : Tangent (Euclidean n) p) (j : Fin n) :
    dFunction (targetCoordinate (U:=U) j) (targetCoordinate j).contMDiff p v=(tangentBasis p).repr v j := by
  have H : dFunction (targetCoordinate (U:=U) j) (targetCoordinate j).contMDiff p=(tangentBasis p).coord j := by
    apply (tangentBasis p).ext
    intro i
    rw [← partial_actual,targetCoordinate_partial]
    by_cases h : i=j <;> simp [h]
  rw [H,Basis.coord_apply]

/-- A field along a variation, represented in genuine target tangent bases. -/
abbrev AlongComponents := Fin n → Scalar W

def realizeAlong (V : AlongComponents (n:=n) (W:=W)) (p : W) : Tangent (Euclidean n) (F p) :=
  ∑ i, V i p • tangentBasis (F p) i

omit [Nonempty ↥W] in
theorem realizeAlong_coordinate (V : AlongComponents (n:=n) (W:=W)) (p : W) (i : Fin n) :
    (tangentBasis (F p)).repr (realizeAlong F V p) i=V i p := by
  simp [realizeAlong,Finsupp.finset_sum_apply,smul_eq_mul,Basis.repr_self,Finsupp.single_apply]

def SmoothAlongSection :=
  {V : ∀ p : W, Tangent (Euclidean n) (F p) //
    ∀ i : Fin n, ContMDiff (𝓘(ℝ,Euclidean 2)) (𝓘(ℝ,ℝ)) ∞
      (fun p => (tangentBasis (F p)).repr (V p) i)}

def alongEquiv : AlongComponents (n:=n) (W:=W) ≃ SmoothAlongSection F where
  toFun V := ⟨realizeAlong F V,fun i => by simpa only [realizeAlong_coordinate] using (V i).contMDiff⟩
  invFun V i := ⟨fun p => (tangentBasis (F p)).repr (V.1 p) i,V.2 i⟩
  left_inv V := by
    funext i
    apply ContMDiffMap.ext
    intro p
    exact realizeAlong_coordinate F V p i
  right_inv V := by
    apply Subtype.ext
    funext p
    exact (tangentBasis (F p)).sum_repr (V.1 p)

/-- Actual parameter derivative of the variation's coordinate functions. -/
def velocity (a : Fin 2) : AlongComponents (n:=n) (W:=W) :=
  fun i => partialD a (pullScalar F (targetCoordinate i))

theorem velocity_actual (a : Fin 2) (p : W) :
    realizeAlong F (velocity F a) p = differential F F.contMDiff (tangentBasis p a) := by
  apply (tangentBasis (F p)).repr.injective
  ext i
  rw [realizeAlong_coordinate]
  change partialD a (pullScalar F (targetCoordinate i)) p=_
  rw [partial_actual]
  have H := congrArg (fun eta : CovectorField (M:=W) (Euclidean 2) => eta p (tangentBasis p a))
    (pullback_dFunction F.contMDiff (targetCoordinate (U:=U) i).contMDiff)
  change dFunction (targetCoordinate (U:=U) i) (targetCoordinate i).contMDiff (F p)
    (differential F F.contMDiff (tangentBasis p a)) =
      dFunction (pullScalar F (targetCoordinate i)) (pullScalar F (targetCoordinate i)).contMDiff p (tangentBasis p a) at H
  rw [targetCoordinate_differential] at H
  exact H.symm

theorem pull_chain (a : Fin 2) (f : Scalar U) :
    partialD a (pullScalar F f)=∑ i, velocity F a i * pullScalar F (partialD i f) := by
  apply ContMDiffMap.ext
  intro p
  rw [partial_actual]
  have H := congrArg (fun eta : CovectorField (M:=W) (Euclidean 2) => eta p (tangentBasis p a))
    (pullback_dFunction F.contMDiff f.contMDiff)
  change dFunction f f.contMDiff (F p) (differential F F.contMDiff (tangentBasis p a)) =
    dFunction (pullScalar F f) (pullScalar F f).contMDiff p (tangentBasis p a) at H
  rw [← H,← velocity_actual,realizeAlong,map_sum]
  simp only [map_smul,smul_eq_mul]
  change _ = (ContMDiffMap.evalRingHom p) (∑ i, velocity F a i * pullScalar F (partialD i f))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change velocity F a i p * dFunction f f.contMDiff (F p) (tangentBasis (F p) i) =
    velocity F a i p * (pullScalar F (partialD i f)) p
  rw [← partial_actual,pullScalar_apply]

omit [Nonempty ↥U] in
theorem velocity_mixed (i : Fin n) :
    partialD 0 (velocity F 1 i)=partialD 1 (velocity F 0 i) := partial_comm _ _ _

abbrev Mat (W : Opens (Euclidean 2)) (n : ℕ) := Matrix (Fin n) (Fin n) (Scalar W)

def deltaVec (a : Fin 2) (V : AlongComponents (n:=n) (W:=W)) : AlongComponents (n:=n) (W:=W) :=
  fun k => partialD a (V k)
def deltaMat (a : Fin 2) (A : Mat W n) : Mat W n := fun i j => partialD a (A i j)

theorem deltaVec_add (a : Fin 2) (V V' : AlongComponents (n:=n) (W:=W)) :
    deltaVec a (V+V')=deltaVec a V+deltaVec a V' := by
  funext i
  exact partial_add a _ _

theorem deltaVec_comm (a b : Fin 2) (V : AlongComponents (n:=n) (W:=W)) :
    deltaVec a (deltaVec b V)=deltaVec b (deltaVec a V) := by
  funext i
  exact partial_comm _ _ _

theorem deltaVec_mulVec (a : Fin 2) (A : Mat W n) (V : AlongComponents (n:=n) (W:=W)) :
    deltaVec a (A *ᵥ V)=deltaMat a A *ᵥ V + A *ᵥ deltaVec a V := by
  funext i
  change partialD a (∑ j, A i j*V j)=_
  change (partialLinear a) (∑ j, A i j*V j)=_
  rw [map_sum]
  change ∑ j, partialD a (A i j*V j)=_
  simp [partial_mul,Matrix.mulVec,dotProduct,deltaVec,deltaMat,Finset.sum_add_distrib]

def Gamma (c : Connection U) (i : Fin n) : Matrix (Fin n) (Fin n) (Scalar U) :=
  fun k j => coefficients c k i j

def pullMatrix (A : Matrix (Fin n) (Fin n) (Scalar U)) : Mat W n :=
  A.map (pullScalar F)

def AMatrix (c : Connection U) (a : Fin 2) : Mat W n :=
  ∑ i, velocity F a i • pullMatrix F (Gamma c i)

/-- Actual covariant derivatives along the genuine parameter directions,
as the coordinate formula on the true along-variation section. -/
def covD (c : Connection U) (a : Fin 2) (V : AlongComponents (n:=n) (W:=W)) :
    AlongComponents (n:=n) (W:=W) :=
  deltaVec a V + AMatrix F c a *ᵥ V

theorem covD_read (c : Connection U) (a : Fin 2) (V : AlongComponents (n:=n) (W:=W)) (k : Fin n) :
    covD F c a V k=partialD a (V k)+
      ∑ i,∑ j, pullScalar F (coefficients c k i j) * velocity F a i * V j := by
  simp only [covD,deltaVec,Pi.add_apply,AMatrix,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,pullMatrix,Matrix.map_apply,Gamma,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Math Workspace anchor: h-7ffcb6fe3b1d9247
Torsion-free exchange of the two actual variations' velocity derivatives. -/
theorem variation_exchange (c : Connection U) (hc : TorsionFree c) :
    covD F c 0 (velocity F 1)=covD F c 1 (velocity F 0) := by
  funext k
  rw [covD_read,covD_read,velocity_mixed]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(torsion_iff c).mp hc j i k]
  ring

theorem variation_exchange_actual (g : Metric U) (p : W) :
    realizeAlong F (covD F (leviCivita g) 0 (velocity F 1)) p =
      realizeAlong F (covD F (leviCivita g) 1 (velocity F 0)) p := by
  rw [variation_exchange F (leviCivita g) (leviCivita_properties g).1]

theorem covD_comm_matrix (c : Connection U) (V : AlongComponents (n:=n) (W:=W)) :
    covD F c 0 (covD F c 1 V)-covD F c 1 (covD F c 0 V) =
      (deltaMat 0 (AMatrix F c 1)-deltaMat 1 (AMatrix F c 0)+
        AMatrix F c 0*AMatrix F c 1-AMatrix F c 1*AMatrix F c 0) *ᵥ V := by
  unfold covD
  rw [deltaVec_add,deltaVec_add,deltaVec_mulVec,deltaVec_mulVec,deltaVec_comm 0 1]
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.add_mulVec]
  abel

def targetDelta (i : Fin n) (A : Matrix (Fin n) (Fin n) (Scalar U)) :
    Matrix (Fin n) (Fin n) (Scalar U) := fun k j => partialD i (A k j)

def curvatureMatrix (c : Connection U) (i j : Fin n) : Matrix (Fin n) (Fin n) (Scalar U) :=
  targetDelta i (Gamma c j) - targetDelta j (Gamma c i) +
    Gamma c i * Gamma c j - Gamma c j * Gamma c i

omit [Nonempty ↥U] [Nonempty ↥W] in
theorem pullMatrix_add (A B : Matrix (Fin n) (Fin n) (Scalar U)) :
    pullMatrix F (A+B)=pullMatrix F A+pullMatrix F B := by
  apply Matrix.ext
  intro i j
  exact map_add (pullScalar F) _ _

omit [Nonempty ↥U] [Nonempty ↥W] in
theorem pullMatrix_sub (A B : Matrix (Fin n) (Fin n) (Scalar U)) :
    pullMatrix F (A-B)=pullMatrix F A-pullMatrix F B := by
  apply Matrix.ext
  intro i j
  exact map_sub (pullScalar F) _ _

omit [Nonempty ↥U] [Nonempty ↥W] in
theorem pullMatrix_mul (A B : Matrix (Fin n) (Fin n) (Scalar U)) :
    pullMatrix F (A*B)=pullMatrix F A*pullMatrix F B := by
  exact map_mul (RingHom.mapMatrix (pullScalar F)) _ _

theorem deltaMat_sum {α : Type*} (a : Fin 2) (s : Finset α) (A : α→Mat W n) :
    deltaMat a (∑ i∈s,A i)=∑ i∈s,deltaMat a (A i) := by
  apply Matrix.ext
  intro i j
  simp only [deltaMat,Matrix.sum_apply]
  exact map_sum (partialLinear a) _ _

theorem deltaMat_smul (a : Fin 2) (f : Scalar W) (A : Mat W n) :
    deltaMat a (f • A)=partialD a f • A+f • deltaMat a A := by
  apply Matrix.ext
  intro i j
  exact partial_mul a f (A i j)

theorem pull_deltaMat (a : Fin 2) (A : Matrix (Fin n) (Fin n) (Scalar U)) :
    deltaMat a (pullMatrix F A)=∑ i, velocity F a i • pullMatrix F (targetDelta i A) := by
  apply Matrix.ext
  intro k j
  simp only [deltaMat,pullMatrix,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,targetDelta]
  exact pull_chain F a (A k j)

theorem AMatrix_derivative (c : Connection U) (a b : Fin 2) :
    deltaMat a (AMatrix F c b)=
      (∑ i, partialD a (velocity F b i) • pullMatrix F (Gamma c i)) +
      ∑ i,∑ j, (velocity F b i*velocity F a j) • pullMatrix F (targetDelta j (Gamma c i)) := by
  unfold AMatrix
  rw [deltaMat_sum]
  simp_rw [deltaMat_smul,pull_deltaMat,Finset.smul_sum,smul_smul,Finset.sum_add_distrib]

theorem AMatrix_derivative_comm (c : Connection U) :
    deltaMat 0 (AMatrix F c 1)-deltaMat 1 (AMatrix F c 0)=
      ∑ i,∑ j, (velocity F 0 i*velocity F 1 j) •
        pullMatrix F (targetDelta i (Gamma c j)-targetDelta j (Gamma c i)) := by
  have H : (∑ i,∑ j, (velocity F 1 i*velocity F 0 j) • pullMatrix F (targetDelta j (Gamma c i))) =
      ∑ i,∑ j, (velocity F 0 i*velocity F 1 j) • pullMatrix F (targetDelta i (Gamma c j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  rw [AMatrix_derivative,AMatrix_derivative,H]
  simp_rw [velocity_mixed]
  calc
    _ = (∑ i,∑ j, (velocity F 0 i*velocity F 1 j) • pullMatrix F (targetDelta i (Gamma c j))) -
      (∑ i,∑ j, (velocity F 0 i*velocity F 1 j) • pullMatrix F (targetDelta j (Gamma c i))) := by abel
    _ = _ := by
      simp only [pullMatrix_sub,smul_sub,Finset.sum_sub_distrib]

theorem AMatrix_product (c : Connection U) (a b : Fin 2) :
    AMatrix F c a*AMatrix F c b =
      ∑ i,∑ j, (velocity F a i*velocity F b j) • pullMatrix F (Gamma c i*Gamma c j) := by
  unfold AMatrix
  rw [Matrix.sum_mul]
  simp_rw [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pullMatrix_mul]

theorem AMatrix_product_comm (c : Connection U) :
    AMatrix F c 0*AMatrix F c 1-AMatrix F c 1*AMatrix F c 0 =
      ∑ i,∑ j, (velocity F 0 i*velocity F 1 j) •
        pullMatrix F (Gamma c i*Gamma c j-Gamma c j*Gamma c i) := by
  have H : (∑ i,∑ j, (velocity F 1 i*velocity F 0 j) • pullMatrix F (Gamma c i*Gamma c j)) =
      ∑ i,∑ j, (velocity F 0 i*velocity F 1 j) • pullMatrix F (Gamma c j*Gamma c i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  rw [AMatrix_product,AMatrix_product,H]
  simp only [pullMatrix_sub,smul_sub,Finset.sum_sub_distrib]

theorem AMatrix_curvature (c : Connection U) :
    deltaMat 0 (AMatrix F c 1)-deltaMat 1 (AMatrix F c 0)+
      AMatrix F c 0*AMatrix F c 1-AMatrix F c 1*AMatrix F c 0 =
    ∑ i,∑ j, (velocity F 0 i*velocity F 1 j) • pullMatrix F (curvatureMatrix c i j) := by
  rw [add_sub_assoc,AMatrix_derivative_comm,AMatrix_product_comm]
  simp only [curvatureMatrix,pullMatrix_sub,pullMatrix_add,smul_sub,smul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

theorem unit_nabla_read (c : Connection U) (i k : Fin n) (V : VField U) :
    c.nabla (unit i) V k=partialD i (V k)+∑ j, V j*coefficients c k i j := by
  rw [nabla_formula]
  simp [connectionFormula,unit,ite_mul,Finset.sum_ite_eq',direction_unit]

/-- Actual curvature coefficient read in a genuine coordinate basis, with
no postulated curvature matrix. -/
theorem curvatureMatrix_read (c : Connection U) (i j l k : Fin n) :
    curvature c (unit i) (unit j) (unit l) k = curvatureMatrix c i j k l := by
  simp only [curvature,bracket_units,map_zero,LinearMap.zero_apply,Pi.sub_apply,Pi.zero_apply,sub_zero]
  rw [unit_nabla_read c i k (c.nabla (unit j) (unit l)),
    unit_nabla_read c j k (c.nabla (unit i) (unit l))]
  change partialD i (coefficients c k j l) + ∑ a, coefficients c a j l*coefficients c k i a -
    (partialD j (coefficients c k i l)+∑ a, coefficients c a i l*coefficients c k j a) = _
  simp only [curvatureMatrix,targetDelta,Gamma,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply]
  have H₁ : (∑ a, coefficients c a j l*coefficients c k i a) =
      ∑ a, coefficients c k i a*coefficients c a j l := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  have H₂ : (∑ a, coefficients c a i l*coefficients c k j a) =
      ∑ a, coefficients c k j a*coefficients c a i l := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [H₁,H₂]
  ring

theorem curvatureAt_coordinate_read (c : Connection U) (p : U)
    (u v w : Tangent (Euclidean n) p) (k : Fin n) :
    (tangentBasis p).repr (curvatureAt c p u v w) k =
      ∑ i,∑ j,∑ l, (tangentBasis p).repr u i*(tangentBasis p).repr v j*(tangentBasis p).repr w l*
        curvatureMatrix c i j k l p := by
  rw [curvatureAt,realize_coordinate,curvature_components]
  have h (x : Tangent (Euclidean n) p) (i : Fin n) :
      extendTangent p x i p=(tangentBasis p).repr x i := by
    have H := congrArg (fun y => (tangentBasis p).repr y i) (extendTangent_value p x)
    simpa only [realize_coordinate] using H
  simp only [h,curvatureMatrix_read]

theorem weighted_curvature_actual (c : Connection U) (V : AlongComponents (n:=n) (W:=W))
    (p : W) :
    realizeAlong F ((∑ i,∑ j, (velocity F 0 i*velocity F 1 j) • pullMatrix F (curvatureMatrix c i j)) *ᵥ V) p =
      curvatureAt c (F p) (realizeAlong F (velocity F 0) p) (realizeAlong F (velocity F 1) p)
        (realizeAlong F V p) := by
  apply (tangentBasis (F p)).repr.injective
  ext k
  rw [realizeAlong_coordinate,curvatureAt_coordinate_read]
  simp only [realizeAlong_coordinate,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  change (ContMDiffMap.evalRingHom p) (∑ i,∑ j, velocity F 0 i*velocity F 1 j *
      (pullMatrix F (curvatureMatrix c i j) *ᵥ V) k)=_
  simp only [map_sum,map_mul,Matrix.mulVec,dotProduct,pullMatrix,Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change velocity F 0 i p * velocity F 1 j p *
    (pullScalar F (curvatureMatrix c i j k l) p * V l p)=_
  rw [pullScalar_apply]
  ring

/-- The second identity of 11.2 on an actual smooth variation, valid even
where its derivative is singular. -/
theorem variation_curvature_commutator (c : Connection U)
    (V : AlongComponents (n:=n) (W:=W)) (p : W) :
    realizeAlong F (covD F c 0 (covD F c 1 V)-covD F c 1 (covD F c 0 V)) p =
      curvatureAt c (F p) (realizeAlong F (velocity F 0) p) (realizeAlong F (velocity F 1) p)
        (realizeAlong F V p) := by
  rw [covD_comm_matrix,AMatrix_curvature,weighted_curvature_actual]

omit [Nonempty ↥W] in
theorem realizeAlong_sub (V V' : AlongComponents (n:=n) (W:=W)) (p : W) :
    realizeAlong F (V-V') p=realizeAlong F V p-realizeAlong F V' p := by
  simp [realizeAlong,Pi.sub_apply,ContMDiffMap.coe_sub,sub_smul,Finset.sum_sub_distrib]

theorem variation_curvature_commutator_actual (g : Metric U)
    (V : AlongComponents (n:=n) (W:=W)) (p : W) :
    realizeAlong F (covD F (leviCivita g) 0 (covD F (leviCivita g) 1 V)) p -
    realizeAlong F (covD F (leviCivita g) 1 (covD F (leviCivita g) 0 V)) p =
      curvatureAt (leviCivita g) (F p)
        (differential F F.contMDiff (tangentBasis p 0))
        (differential F F.contMDiff (tangentBasis p 1)) (realizeAlong F V p) := by
  rw [← realizeAlong_sub,variation_curvature_commutator,velocity_actual,velocity_actual]


open MathLibrary.DifferentialGeometry.GeodesicCoordinate

/-- An actual one-parameter slice in a fixed parameter direction.
The small interval is required only to lie in the open variation domain. -/
def sliceRaw (q : W) (a : Fin 2) (t : ℝ) : Euclidean 2 :=
  (q:Euclidean 2)+t • EuclideanSpace.basisFun (Fin 2) ℝ a

omit [Nonempty ↥W] in
theorem sliceRaw_smooth (q : W) (a : Fin 2) : ContDiff ℝ ∞ (sliceRaw q a) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

omit [Nonempty ↥W] in
theorem sliceRaw_deriv (q : W) (a : Fin 2) (t : ℝ) :
    HasDerivAt (sliceRaw q a) (EuclideanSpace.basisFun (Fin 2) ℝ a) t := by
  have H := (hasDerivAt_const t (q:Euclidean 2)).add
    ((hasDerivAt_id' t).smul_const (EuclideanSpace.basisFun (Fin 2) ℝ a))
  change HasDerivAt (sliceRaw q a) _ t at H
  simpa using H

def slicePoint (q : W) (a : Fin 2) (t : ℝ) : W := (coordinates W).symm (sliceRaw q a t)

theorem slicePoint_reading (q : W) (a : Fin 2) (t : ℝ) (ht : sliceRaw q a t∈W) :
    (slicePoint q a t : Euclidean 2)=sliceRaw q a t :=
  (coordinates W).right_inv (by rwa [coordinates_target])

def sliceScalar (q : W) (a : Fin 2) (f : Scalar W) (t : ℝ) : ℝ :=
  chartFunction f (sliceRaw q a t)

@[simp] theorem sliceScalar_value (q : W) (a : Fin 2) (f : Scalar W) (t : ℝ) :
    sliceScalar q a f t=f (slicePoint q a t) := rfl

theorem sliceScalar_smooth (q : W) (a : Fin 2) (f : Scalar W) {I : Opens ℝ}
    (hI : MapsTo (sliceRaw q a) I W) : ContDiffOn ℝ ∞ (sliceScalar q a f) I :=
  (chartFunction_smooth f).comp (sliceRaw_smooth q a).contDiffOn hI

theorem sliceScalar_derivative (q : W) (a : Fin 2) (f : Scalar W) (t : ℝ)
    (ht : sliceRaw q a t∈W) :
    deriv (sliceScalar q a f) t=partialD a f (slicePoint q a t) := by
  have H := (chartFunction_diff f (slicePoint q a t)).hasFDerivAt
  rw [slicePoint_reading q a t ht] at H
  have HD := H.comp_hasDerivAt t (sliceRaw_deriv q a t)
  change HasDerivAt (sliceScalar q a f) _ t at HD
  rw [HD.deriv]
  change _ = fderiv ℝ (chartFunction f) (slicePoint q a t : Euclidean 2) _
  rw [slicePoint_reading q a t ht]

/-- Genuine C¹ curve obtained by holding one of the actual variation
parameters fixed. All data outside I are irrelevant for the curve. -/
def sliceCurve (q : W) (a : Fin 2) (I : Opens ℝ)
    (hI : MapsTo (sliceRaw q a) I W) : C1Curve U I where
  x t := F (slicePoint q a t)
  maps t ht := (F (slicePoint q a t)).property
  c1 := by
    have H : ContDiffOn ℝ ∞ (fun x : Euclidean 2 => (F ((coordinates W).symm x) : Euclidean n)) W := by
      rw [← coordinates_target]
      exact contMDiffOn_iff_contDiffOn.mp
        ((contMDiff_subtype_val.comp F.contMDiff).comp_contMDiffOn
          (contMDiffOn_symm_of_mem_maximalAtlas coordinates_mem))
    exact (H.comp (sliceRaw_smooth q a).contDiffOn hI).of_le (by simp)

omit [Nonempty ↥U] in
theorem sliceCurve_velocity (q : W) (a : Fin 2) (I : Opens ℝ)
    (hI : MapsTo (sliceRaw q a) I W) (t : ↥I) (i : Fin n) :
    deriv (sliceCurve F q a I hI).x t i = velocity F a i (slicePoint q a t) := by
  have H := (EuclideanSpace.proj i : Euclidean n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (t:ℝ)
    (curve_hasDeriv (sliceCurve F q a I hI) t)
  change HasDerivAt (sliceScalar q a (pullScalar F (targetCoordinate i))) _ t at H
  have H' := H.deriv
  change deriv (sliceScalar q a (pullScalar F (targetCoordinate i))) t=
    deriv (sliceCurve F q a I hI).x t i at H'
  rw [sliceScalar_derivative q a _ t (hI t.property)] at H'
  exact H'.symm

def sliceAlong (q : W) (a : Fin 2) (I : Opens ℝ) (hI : MapsTo (sliceRaw q a) I W)
    (V : AlongComponents (n:=n) (W:=W)) : AlongField (sliceCurve F q a I hI) :=
  fieldFromComponents (sliceCurve F q a I hI) (fun k => sliceScalar q a (V k))
    (fun k => (sliceScalar_smooth q a (V k) hI).of_le (by simp))

/-- Actual (11.1) as the chapter-9 covariant derivative of the actual
one-parameter slice, not merely a matrix operation with no path semantics. -/
theorem covD_slice_actual (c : Connection U) (q : W) (a : Fin 2) (I : Opens ℝ)
    (hI : MapsTo (sliceRaw q a) I W) (V : AlongComponents (n:=n) (W:=W)) (t : ↥I) :
    covDerivative c (sliceCurve F q a I hI) (sliceAlong F q a I hI V) t =
      realizeAlong F (covD F c a V) (slicePoint q a t) := by
  apply (tangentBasis (F (slicePoint q a t))).repr.injective
  ext k
  change (tangentBasis (point (sliceCurve F q a I hI) t)).repr
    (covDerivative c (sliceCurve F q a I hI) (sliceAlong F q a I hI V) t) k = _
  unfold sliceAlong
  rw [covDerivative_formula,realizeAlong_coordinate,covD_read,
    sliceScalar_derivative q a (V k) t (hI t.property)]
  simp only [sliceCurve_velocity,sliceScalar_value]
  change _ = (ContMDiffMap.evalRingHom (slicePoint q a t))
    (partialD a (V k)+∑ i,∑ j, pullScalar F (coefficients c k i j)*velocity F a i*V j)
  simp only [map_add,map_sum,map_mul]
  rfl


omit [Nonempty ↥W] in
/-- Every parameter point really has a small open straight slice in both
directions, irrespective of the variation map's rank. -/
theorem slice_interval_exists (q : W) (a : Fin 2) :
    ∃ ε : ℝ, 0<ε ∧ MapsTo (sliceRaw q a) (Ioo (-ε) ε) W := by
  have H : IsOpen ((sliceRaw q a) ⁻¹' (W : Set (Euclidean 2))) :=
    W.isOpen.preimage (sliceRaw_smooth q a).continuous
  have H0 : (0:ℝ)∈((sliceRaw q a) ⁻¹' (W : Set (Euclidean 2))) := by
    change sliceRaw q a 0∈W
    simp [sliceRaw]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp H 0 H0
  refine ⟨ε,hε,?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ht

theorem slicePoint_zero (q : W) (a : Fin 2) : slicePoint q a 0=q := by
  apply Subtype.ext
  have H : sliceRaw q a 0∈W := by simp [sliceRaw]
  rw [slicePoint_reading q a 0 H]
  simp [sliceRaw]

/-- The original two-interval variation is a specialization of the true
smooth-map formalization (no immersion condition imposed). -/
abbrev ProductVariation (J I : Opens ℝ) (U : Opens (Euclidean n)) :=
  Variation (stripDomain J I) U


end
end MathLibrary.DifferentialGeometry.VariationCurvature

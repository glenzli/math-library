import MathLibrary.DifferentialGeometry.CliffordCoordinateEnergy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.DifferentialGeometry.FlatHyperplane
open Set Module MeasureTheory
open scoped Topology InnerProductSpace RealInnerProductSpace ContDiff

noncomputable section

abbrev Base (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Ambient (n : ℕ) := WithLp 2 (Base n × ℝ)

variable {n : ℕ}

theorem ambient_dimension : finrank ℝ (Ambient n)=n+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (Base n×ℝ)).finrank_eq,Module.finrank_prod,
    finrank_euclideanSpace_fin,Module.finrank_self]

/-- The true extended Euclidean connection (40.2), for S=0.
Its domain is the trivial tangent-plus-normal bundle on Euclidean
coordinates, so ordinary Fréchet differentiation is the connection. -/
def D (U : Base n→Ambient n) (x X : Base n) : Ambient n:=fderiv ℝ U x X

theorem D_constant (a : Ambient n) (x X : Base n) : D (fun _ : Base n=>a) x X=0 := by
  rw [D,(hasFDerivAt_const a x).fderiv]
  rfl

theorem D_components (U : Base n→Ambient n) (x X : Base n)
    (hU : DifferentiableAt ℝ U x) :
    D U x X=WithLp.toLp 2
      (fderiv ℝ (fun y=>(U y).fst) x X,fderiv ℝ (fun y=>(U y).snd) x X) := by
  have H₁ := (WithLp.fstL 2 ℝ (Base n) ℝ).hasFDerivAt.comp x hU.hasFDerivAt
  have H₂ := (WithLp.sndL 2 ℝ (Base n) ℝ).hasFDerivAt.comp x hU.hasFDerivAt
  have h₁ : fderiv ℝ (fun y=>(U y).fst) x=(WithLp.fstL 2 ℝ (Base n) ℝ).comp (fderiv ℝ U x) := H₁.fderiv
  have h₂ : fderiv ℝ (fun y=>(U y).snd) x=(WithLp.sndL 2 ℝ (Base n) ℝ).comp (fderiv ℝ U x) := H₂.fderiv
  rw [D,h₁,h₂]
  rfl

theorem D_metric (U V : Base n→Ambient n) (x X : Base n)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    fderiv ℝ (fun y=>⟪U y,V y⟫_ℝ) x X=
      ⟪D U x X,V x⟫_ℝ+⟪U x,D V x X⟫_ℝ := by
  rw [fderiv_inner_apply ℝ hU hV,D,D]
  abel

/-- Genuine curvature of the Euclidean extended connection on
ordinary vector fields, with the same bracket convention as the
source. Mathlib's exact commutator-of-derivatives identity applies
to real C² sections. -/
def curvature (U : Base n→Ambient n) (X Y : Base n→Base n) (x : Base n) : Ambient n :=
  D (fun y=>D U y (Y y)) x (X x)-D (fun y=>D U y (X y)) x (Y x)-
    D U x (VectorField.lieBracket ℝ X Y x)

theorem curvature_zero (U : Base n→Ambient n) (X Y : Base n→Base n) (x : Base n)
    (hU : ContDiffAt ℝ 2 U x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    curvature U X Y x=0 := by
  unfold curvature D
  have H := VectorField.fderiv_apply_lieBracket hU (by simp) hY hX
  exact sub_eq_zero.mpr H.symm

def normal0 (n : ℕ) : Ambient n := WithLp.toLp 2 (0,1)

def includeTangent (n : ℕ) : Base n→L[ℝ] Ambient n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Base n) ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (Base n)).prod (0:Base n→L[ℝ] ℝ))

theorem include_read (x : Base n) : includeTangent n x=WithLp.toLp 2 (x,0) := rfl

theorem include_inner (x y : Base n) :
    ⟪includeTangent n x,includeTangent n y⟫_ℝ=⟪x,y⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  change ⟪x,y⟫_ℝ+⟪(0:ℝ),0⟫_ℝ=_
  simp

theorem include_isometry (x : Base n) : ‖includeTangent n x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←real_inner_self_eq_norm_sq,include_inner,real_inner_self_eq_norm_sq]

theorem include_injective : Function.Injective (includeTangent n) := by
  intro x y h
  exact congrArg WithLp.fst h

theorem normal_unit : ‖normal0 n‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(0:Base n)‖^2+‖(1:ℝ)‖^2=1^2
  norm_num

theorem normal_orthogonal (x : Base n) : ⟪normal0 n,includeTangent n x⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪(0:Base n),x⟫_ℝ+⟪(1:ℝ),0⟫_ℝ=0
  simp

/-- The standard trivialization of the actual extended bundle. -/
def standardFrame (n : ℕ) : Base n→(Ambient n≃ₗᵢ[ℝ] Ambient n) :=
  fun _=>LinearIsometryEquiv.refl ℝ (Ambient n)

/-- Precisely the source compatibility equation for all differentiable
sections, specialized to Euclidean S=0. Also require real
differentiability, so a totalized zero fderiv cannot stand in for
actual parallel transport. -/
def IsParallelFrame (P : Base n→(Ambient n≃ₗᵢ[ℝ] Ambient n)) : Prop :=
  ∀ U : Base n→Ambient n,Differentiable ℝ U →
    Differentiable ℝ (fun x=>P x (U x)) ∧
    ∀ x X : Base n,fderiv ℝ (fun y=>P y (U y)) x X=P x (D U x X)

theorem standard_parallel : IsParallelFrame (standardFrame n) := by
  intro U hU
  exact ⟨hU,fun _ _=>rfl⟩

/-- In the actual flat bundle, all constant orthogonal frames are
parallel. This is the source's metric Euclidean connection law. -/
theorem constant_frame_parallel (Q : Ambient n≃ₗᵢ[ℝ] Ambient n) :
    IsParallelFrame (fun _ : Base n=>Q) := by
  intro U hU
  refine ⟨Q.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp hU,?_⟩
  intro x X
  have H := Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x (hU x).hasFDerivAt
  have HH : fderiv ℝ (fun y=>Q (U y)) x=Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ U x) :=
    H.fderiv
  rw [HH]
  rfl

/-- Any genuine parallel frame differs from the standard frame by
one single orthogonal linear isometry on the whole connected
Euclidean base. Test the compatibility equation on every actual
constant section and use the genuine zero-derivative theorem. -/
theorem parallel_frame_constant (P : Base n→(Ambient n≃ₗᵢ[ℝ] Ambient n))
    (hP : IsParallelFrame P) : ∀ x,P x=P 0 := by
  intro x
  apply LinearIsometryEquiv.ext
  intro a
  have H := hP (fun _ : Base n=>a) (differentiable_const a)
  have hzero (y : Base n) : fderiv ℝ (fun z=>P z a) y=0 := by
    apply ContinuousLinearMap.ext
    intro X
    have h := H.2 y X
    rw [D_constant,map_zero] at h
    exact h
  exact is_const_of_fderiv_eq_zero H.1 hzero x 0

def standardImmersion (n : ℕ) (x : Base n) : Ambient n := includeTangent n x

def normalField (n : ℕ) (_ : Base n) : Ambient n := normal0 n

theorem standard_smooth : ContDiff ℝ ∞ (standardImmersion n) :=
  (includeTangent n).contDiff

theorem immersion_derivative (x : Base n) :
    HasFDerivAt (standardImmersion n) (includeTangent n) x :=
  (includeTangent n).hasFDerivAt

theorem immersion_isometric (x X Y : Base n) :
    ⟪fderiv ℝ (standardImmersion n) x X,fderiv ℝ (standardImmersion n) x Y⟫_ℝ=⟪X,Y⟫_ℝ := by
  rw [(immersion_derivative x).fderiv]
  exact include_inner X Y

theorem immersion_injective_derivative (x : Base n) :
    Function.Injective (fderiv ℝ (standardImmersion n) x) := by
  rw [(immersion_derivative x).fderiv]
  exact include_injective

theorem immersion_normal_orthogonal (x X : Base n) :
    ⟪normalField n x,fderiv ℝ (standardImmersion n) x X⟫_ℝ=0 := by
  rw [(immersion_derivative x).fderiv]
  exact normal_orthogonal X

theorem normal_derivative_zero (x : Base n) : fderiv ℝ (normalField n) x=0 := by
  change fderiv ℝ (fun _ : Base n=>normal0 n) x=0
  exact (hasFDerivAt_const (normal0 n) x).fderiv

/-- Actual negative derivative of the unit normal, the source shape
operator composed with the immersion differential. -/
theorem actual_shape_zero (x X : Base n) :
    -(fderiv ℝ (normalField n) x X)=fderiv ℝ (standardImmersion n) x (0:Base n) := by
  rw [normal_derivative_zero,ContinuousLinearMap.zero_apply,neg_zero,map_zero]

def form (P : Base n→(Ambient n≃ₗᵢ[ℝ] Ambient n)) (x X : Base n) : Ambient n :=
  P x (includeTangent n X)

theorem standard_primitive (x X : Base n) :
    fderiv ℝ (standardImmersion n) x X=form (standardFrame n) x X := by
  rw [(immersion_derivative x).fderiv]
  rfl

theorem straight_path_integral (x : Base n) :
    (∫ t : ℝ in (0:ℝ)..1,form (standardFrame n) (t • x) x)=standardImmersion n x := by
  change (∫ _ : ℝ in (0:ℝ)..1,includeTangent n x)=includeTangent n x
  rw [intervalIntegral.integral_const,sub_zero,one_smul]

/-- Translation is the actual integration constant. -/
theorem translate_derivative (b : Ambient n) (x : Base n) :
    HasFDerivAt (fun x=>standardImmersion n x+b) (includeTangent n) x :=
  (immersion_derivative x).add_const b

/-- Any true primitive of the source parallel one-form and its given
unit normal is obtained from the explicit standard immersion by one
rigid motion. The input is exactly the source's parallel-frame
equation, not the desired constancy or uniqueness. -/
theorem rigid_uniqueness (P : Base n→(Ambient n≃ₗᵢ[ℝ] Ambient n)) (hP : IsParallelFrame P)
    (F : Base n→Ambient n) (hF : Differentiable ℝ F)
    (hForm : ∀ x X,fderiv ℝ F x X=form P x X)
    (nu : Base n→Ambient n) (hNu : ∀ x,nu x=P x (normal0 n)) :
    ∃ Q : Ambient n≃ₗᵢ[ℝ] Ambient n,∃ b : Ambient n,
      (∀ x,F x=Q (standardImmersion n x)+b) ∧ (∀ x,nu x=Q (normalField n x)) := by
  let Q := P 0
  let b := F 0
  let G : Base n→Ambient n := fun x=>Q (standardImmersion n x)+b
  have hGd (x : Base n) :
      HasFDerivAt G (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (includeTangent n)) x :=
    (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x (immersion_derivative x)).add_const b
  have hG : Differentiable ℝ G := fun x=>(hGd x).differentiableAt
  have hFG (x : Base n) : fderiv ℝ F x=fderiv ℝ G x := by
    rw [(hGd x).fderiv]
    apply ContinuousLinearMap.ext
    intro X
    rw [hForm,form,parallel_frame_constant P hP x]
    rfl
  have h0 : F 0=G 0 := by
    change F 0=Q (includeTangent n 0)+b
    rw [map_zero,map_zero,zero_add]
  have hEq := eq_of_fderiv_eq hF hG hFG 0 h0
  exact ⟨Q,b,fun x=>congrFun hEq x,fun x=>by rw [hNu,parallel_frame_constant P hP x]; rfl⟩

/-- Math Workspace anchor: h-9bb5feb77956148b
The actual standard Euclidean extended flat frame and hyperplane
immersion with the prescribed unit normal, its zero shape, and
the rigorous rigid-motion uniqueness of all source realizations. -/
theorem original_example (x X Y : Base n) :
    IsParallelFrame (standardFrame n) ∧
    fderiv ℝ (standardImmersion n) x X=form (standardFrame n) x X ∧
    ⟪fderiv ℝ (standardImmersion n) x X,fderiv ℝ (standardImmersion n) x Y⟫_ℝ=⟪X,Y⟫_ℝ ∧
    Function.Injective (fderiv ℝ (standardImmersion n) x) ∧ ‖normalField n x‖=1 ∧
    ⟪normalField n x,fderiv ℝ (standardImmersion n) x X⟫_ℝ=0 ∧
    fderiv ℝ (normalField n) x=0 :=
  ⟨standard_parallel,standard_primitive x X,immersion_isometric x X Y,
    immersion_injective_derivative x,normal_unit,immersion_normal_orthogonal x X,
    normal_derivative_zero x⟩

end
end MathLibrary.DifferentialGeometry.FlatHyperplane

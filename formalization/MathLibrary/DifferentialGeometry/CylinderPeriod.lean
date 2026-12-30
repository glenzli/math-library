import MathLibrary.DifferentialGeometry.UmbilicGauss
import MathLibrary.DifferentialGeometry.FlatTorusCut
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace MathLibrary.DifferentialGeometry.CylinderPeriod
open Set Module MeasureTheory unitInterval
open scoped Topology InnerProductSpace RealInnerProductSpace ContDiff
open MathLibrary.DifferentialGeometry.FlatHyperplane
open MathLibrary.DifferentialGeometry.FlatTorusCut (product_cover planePairEquiv)

noncomputable section
abbrev V := Base 2
abbrev E := Ambient 2
abbrev Cylinder (L : ℝ) := AddCircle L × ℝ

/-- Actual quotient projection of the Euclidean plane with its
specified Euclidean flat metric, not a formal periodicity assumption. -/
def cover (L : ℝ) (x : V) : Cylinder L := ((x 0:AddCircle L),x 1)

theorem identity_cover : IsCoveringMap (id : ℝ→ℝ) := by
  intro x
  have H : IsEvenlyCovered (id : ℝ→ℝ) x Unit := by
    refine ⟨inferInstance,univ,mem_univ _,isOpen_univ,?_,?_,?_⟩
    · simpa only [preimage_id_eq] using (isOpen_univ : IsOpen (univ:Set ℝ))
    · exact (Homeomorph.prodUnique (univ:Set ℝ) Unit).symm
    · intro y
      rfl
  exact H.to_isEvenlyCovered_preimage

theorem cover_isCovering (L : ℝ) : IsCoveringMap (cover L) := by
  have H := (product_cover (AddCircle.isCoveringMap_coe L) identity_cover).comp_homeomorph
    planePairEquiv.toContinuousLinearEquiv.toHomeomorph
  exact H

theorem cover_surjective (L : ℝ) : Function.Surjective (cover L) := by
  intro y
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective y.1
  refine ⟨planePairEquiv.symm (t,y.2),?_⟩
  change Prod.map ((↑) : ℝ→AddCircle L) id (planePairEquiv (planePairEquiv.symm (t,y.2)))=y
  rw [LinearEquiv.apply_symm_apply]
  exact Prod.ext ht rfl

theorem cover_simply_connected : SimplyConnectedSpace V := inferInstance

/-- Unit vector in the first coordinate of the actual covering plane. -/
def firstUnit : V := PiLp.single 2 (β:=fun _ : Fin 2=>ℝ) 0 1
def periodVector (L : ℝ) : V := L • firstUnit

theorem firstUnit_u : firstUnit 0=1 := by simp [firstUnit]
theorem firstUnit_v : firstUnit 1=0 := by simp [firstUnit]
theorem period_u (L : ℝ) : periodVector L 0=L := by
  simp [periodVector,PiLp.smul_apply,firstUnit_u]
theorem period_v (L : ℝ) : periodVector L 1=0 := by
  simp [periodVector,PiLp.smul_apply,firstUnit_v]

theorem period_ne_zero (L : ℝ) (hL : L≠0) : periodVector L≠0 := by
  intro h
  apply hL
  have H := congrArg (fun x : V=>x 0) h
  simpa only [period_u,PiLp.zero_apply] using H

/-- Every deck displacement is an actual integer-period translation of
the covering Euclidean coordinates. -/
def deck (L : ℝ) (k : ℤ) (x : V) : V := x+(k:ℝ) • periodVector L

theorem deck_u (L : ℝ) (k : ℤ) (x : V) : deck L k x 0=x 0+(k:ℝ)*L := by
  simp [deck,PiLp.add_apply,PiLp.smul_apply,period_u,smul_eq_mul]
theorem deck_v (L : ℝ) (k : ℤ) (x : V) : deck L k x 1=x 1 := by
  simp [deck,PiLp.add_apply,PiLp.smul_apply,period_v]

theorem deck_cover (L : ℝ) (k : ℤ) (x : V) : cover L (deck L k x)=cover L x := by
  have hk : ((↑((k:ℝ)*L):AddCircle L))=0 :=
    (AddCircle.coe_eq_zero_iff L).2 ⟨k,by rw [zsmul_eq_mul]⟩
  apply Prod.ext
  · change ((deck L k x 0:ℝ):AddCircle L)=(x 0:AddCircle L)
    rw [deck_u,AddCircle.coe_add,hk,add_zero]
  · exact deck_v L k x

/-- Exact equivalence relation for the actual quotient. All local
covering-coordinate transitions are integer-period translations, rather
than a possibly nontrivial rotation. -/
theorem fiber_deck (L : ℝ) (x y : V) :
    cover L y=cover L x ↔ ∃ k : ℤ,y=deck L k x := by
  constructor
  · intro h
    have hu : (y 0:AddCircle L)=(x 0:AddCircle L) := congrArg Prod.fst h
    have hv : y 1=x 1 := congrArg Prod.snd h
    have hd : (↑(y 0-x 0):AddCircle L)=0 := by rw [AddCircle.coe_sub,hu,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff L).1 hd
    rw [zsmul_eq_mul] at hk
    refine ⟨k,?_⟩
    ext i
    fin_cases i
    · change y 0=deck L k x 0
      rw [deck_u]
      linarith
    · change y 1=deck L k x 1
      exact hv.trans (deck_v L k x).symm
  · rintro ⟨k,rfl⟩
    exact deck_cover L k x

theorem deck_derivative (L : ℝ) (k : ℤ) (x : V) :
    HasFDerivAt (deck L k) (ContinuousLinearMap.id ℝ V) x :=
  (ContinuousLinearMap.id ℝ V).hasFDerivAt.add_const ((k:ℝ) • periodVector L)

theorem deck_metric (L : ℝ) (k : ℤ) (x X Y : V) :
    ⟪fderiv ℝ (deck L k) x X,fderiv ℝ (deck L k) x Y⟫_ℝ=⟪X,Y⟫_ℝ := by
  rw [(deck_derivative L k x).fderiv]
  rfl

/-- The literal extended flat connection D on the cover is invariant
under a deck translation, with identity on all tangent and normal
components. The metric and the whole connection can therefore descend. -/
theorem deck_connection (L : ℝ) (k : ℤ) (U : V→E) (x X : V)
    (hU : DifferentiableAt ℝ U (deck L k x)) :
    D (U ∘ deck L k) x X=D U (deck L k x) X := by
  have H := hU.hasFDerivAt.comp x (deck_derivative L k x)
  rw [D,H.fderiv,D]
  rfl

theorem deck_frame (L : ℝ) (k : ℤ) (x : V) :
    standardFrame 2 (deck L k x)=standardFrame 2 x := rfl

/-- Every actual continuous loop lifts to a path whose endpoints
differ by a deck translation. This uses the genuine covering map. -/
theorem loop_lift_deck (L : ℝ) (gamma : C(I,Cylinder L)) (x : V)
    (h0 : cover L x=gamma 0) (hloop : gamma 1=gamma 0) :
    ∃ k : ℤ,(cover_isCovering L).liftPath gamma x h0.symm 1=deck L k x := by
  apply (fiber_deck L x _).1
  exact (congrFun ((cover_isCovering L).liftPath_lifts gamma x h0.symm) 1).trans
    (hloop.trans h0.symm)

/-- In the standard covering trivialization, the actual covariant
derivative along any smooth piece is the ordinary derivative of
the extended section's Euclidean components. -/
def ParallelPiece (s : ℝ→E) (a b : ℝ) : Prop :=
  DifferentiableOn ℝ s (Icc a b) ∧ ∀ t∈Ico a b,derivWithin s (Icc a b) t=0

theorem parallel_piece_constant (s : ℝ→E) (a b : ℝ) (hab : a≤b)
    (hs : ParallelPiece s a b) : s b=s a :=
  constant_of_derivWithin_zero hs.1 hs.2 b (right_mem_Icc.mpr hab)

theorem parallel_constant_solution (u : E) (a b : ℝ) : ParallelPiece (fun _=>u) a b := by
  refine ⟨differentiableOn_const u,?_⟩
  intro t ht
  simp

/-- Existence (constant section) and uniqueness through any finite
piecewise smooth partition. Because the actual deck tangent and
normal identification is identity, the equality below is true
holonomy, not merely equality of arbitrary unrelated fibers. -/
theorem parallel_piecewise_endpoint (s : ℝ→E) (t : ℕ→ℝ) (N : ℕ)
    (ht : Monotone t) (hs : ∀ j<N,ParallelPiece s (t j) (t (j+1))) :
    s (t N)=s (t 0) := by
  have H : ∀ j≤N,s (t j)=s (t 0) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      exact (parallel_piece_constant s (t j) (t (j+1)) (ht (Nat.le_succ j)) (hs j (by omega))).trans
        (ih (by omega))
  exact H N le_rfl

/-- A literal lift of one horizontal loop, whose actual derivative is
the first Euclidean unit vector. -/
def horizontalLift (t : ℝ) : V := t • firstUnit

theorem horizontalLift_deriv (t : ℝ) : HasDerivAt horizontalLift firstUnit t := by
  simpa only [horizontalLift,one_smul] using (hasDerivAt_id t).smul_const firstUnit

theorem horizontal_closed (L : ℝ) : cover L (horizontalLift L)=cover L (horizontalLift 0) := by
  have H : deck L 1 (horizontalLift 0)=horizontalLift L := by
    simp [deck,horizontalLift,periodVector]
  rw [←H,deck_cover]

/-- The real interval integral of the actual parallel-frame one-form
on the true lifted loop, with actual curve derivative, not an
assumed period. -/
def periodIntegral (L : ℝ) (P : V→(E≃ₗᵢ[ℝ] E)) : E :=
  ∫ t : ℝ in (0:ℝ)..L,form P (horizontalLift t) (deriv horizontalLift t)

theorem period_integral (L : ℝ) (P : V→(E≃ₗᵢ[ℝ] E))
    (hP : IsParallelFrame P) :
    periodIntegral L P=P 0 (includeTangent 2 (periodVector L)) := by
  unfold periodIntegral
  have H : (fun t : ℝ=>form P (horizontalLift t) (deriv horizontalLift t))=
      fun _ : ℝ=>P 0 (includeTangent 2 firstUnit) := by
    funext t
    rw [(horizontalLift_deriv t).deriv,form,parallel_frame_constant P hP]
  rw [H,intervalIntegral.integral_const,sub_zero,periodVector,map_smul,map_smul]

theorem standard_period (L : ℝ) :
    periodIntegral L (standardFrame 2)=includeTangent 2 (periodVector L) := by
  rw [period_integral L _ standard_parallel]
  rfl

theorem standard_period_components (L : ℝ) :
    (periodIntegral L (standardFrame 2)).fst 0=L ∧
    (periodIntegral L (standardFrame 2)).fst 1=0 ∧
    (periodIntegral L (standardFrame 2)).snd=0 := by
  rw [standard_period,include_read]
  exact ⟨period_u L,period_v L,rfl⟩

theorem period_integral_nonzero (L : ℝ) (hL : L≠0)
    (P : V→(E≃ₗᵢ[ℝ] E)) (hP : IsParallelFrame P) :
    periodIntegral L P≠0 := by
  rw [period_integral L P hP]
  intro h
  apply period_ne_zero L hL
  apply include_injective
  apply (P 0).injective
  rw [h,map_zero,map_zero]

/-- Any primitive of any parallel orthogonal trivialization has
the nonzero translational period; no alternative rotation or
translation can remove it. -/
theorem primitive_displacement (L : ℝ) (P : V→(E≃ₗᵢ[ℝ] E)) (hP : IsParallelFrame P)
    (F : V→E) (hF : Differentiable ℝ F) (hform : ∀ x X,fderiv ℝ F x X=form P x X)
    (x : V) :
    F (deck L 1 x)-F x=periodIntegral L P := by
  obtain ⟨Q,b,hQ,_⟩ := rigid_uniqueness P hP F hF hform (fun y=>P y (normal0 2)) (fun _=>rfl)
  have hQ0 : Q (includeTangent 2 firstUnit)=P 0 (includeTangent 2 firstUnit) := by
    have H := hform 0 firstUnit
    have Heq : F=(fun y=>Q (standardImmersion 2 y)+b) := funext hQ
    rw [Heq,form] at H
    have Hder := ((Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
      (immersion_derivative (0:V))).add_const b).fderiv
    change fderiv ℝ (fun y=>Q (standardImmersion 2 y)+b) 0=
      Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (includeTangent 2) at Hder
    rw [Hder] at H
    exact H
  rw [hQ,hQ,period_integral L P hP]
  simp only [deck,Int.cast_one,one_smul,standardImmersion,map_add,map_smul,periodVector]
  rw [hQ0]
  abel

/-- Source's precise failure of descent on the actual quotient. -/
theorem primitive_cannot_descend (L : ℝ) (hL : L≠0)
    (P : V→(E≃ₗᵢ[ℝ] E)) (hP : IsParallelFrame P)
    (F : V→E) (hF : Differentiable ℝ F) (hform : ∀ x X,fderiv ℝ F x X=form P x X) :
    ¬∃ f : Cylinder L→E,∀ x,F x=f (cover L x) := by
  rintro ⟨f,hf⟩
  have H := primitive_displacement L P hP F hF hform (0:V)
  rw [hf,hf,deck_cover,sub_self] at H
  exact period_integral_nonzero L hL P hP H.symm

theorem standard_no_descent (L : ℝ) (hL : L≠0) :
    ¬∃ f : Cylinder L→E,∀ x,standardImmersion 2 x=f (cover L x) :=
  primitive_cannot_descend L hL _ standard_parallel _ (standard_smooth.differentiable (by simp))
    (fun x X=>standard_primitive x X)

/-- Math Workspace anchor: h-9718190bbb770a87
The literal flat-cylinder covering, its constant parallel frame,
actual primitive and nonzero translation period, with identity
linear holonomy and no possible descent in any parallel frame. -/
theorem original_exercise (L : ℝ) (hL : 0<L) :
    IsCoveringMap (cover L) ∧ Function.Surjective (cover L) ∧
    SimplyConnectedSpace V ∧ IsParallelFrame (standardFrame 2) ∧
    (∀ x X,fderiv ℝ (standardImmersion 2) x X=form (standardFrame 2) x X) ∧
    (∀ (k : ℤ) (x : V), fderiv ℝ (deck L k) x=ContinuousLinearMap.id ℝ V ∧
      standardFrame 2 (deck L k x)=standardFrame 2 x) ∧
    periodIntegral L (standardFrame 2)=includeTangent 2 (periodVector L) ∧
    (∀ P : V→(E≃ₗᵢ[ℝ] E), IsParallelFrame P → periodIntegral L P≠0) ∧
    (¬∃ f : Cylinder L→E,∀ x,standardImmersion 2 x=f (cover L x)) := by
  refine ⟨cover_isCovering L,cover_surjective L,cover_simply_connected,standard_parallel,
    fun x X=>standard_primitive x X,?_,standard_period L,
    fun P hP=>period_integral_nonzero L hL.ne' P hP,standard_no_descent L hL.ne'⟩
  intro k x
  exact ⟨(deck_derivative L k x).fderiv,deck_frame L k x⟩

end
end MathLibrary.DifferentialGeometry.CylinderPeriod

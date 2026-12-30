import MathLibrary.DifferentialGeometry.AssociateShape
import MathLibrary.DifferentialGeometry.OctantHolonomy

namespace MathLibrary.DifferentialGeometry.CatenoidHelicoid
open Set Matrix Module
open scoped Topology ContDiff BigOperators InnerProductSpace RealInnerProductSpace
open MathLibrary.DifferentialGeometry.CotangentOneForms (Plane)
open MathLibrary.DifferentialGeometry.CurvatureExamples
  (vec3 vec3_0 vec3_1 vec3_2 vec3_smooth vec3_fderiv vec3_dot)
open MathLibrary.DifferentialGeometry.GaussCylinder (basis0 basis1 plane_inner)
open MathLibrary.DifferentialGeometry.OctantHolonomy (cross)

noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def uCoord : Plane→L[ℝ] ℝ := EuclideanSpace.proj 0
def vCoord : Plane→L[ℝ] ℝ := EuclideanSpace.proj 1
def cu : Plane→ℝ := Real.cos ∘ uCoord
def su : Plane→ℝ := Real.sin ∘ uCoord
def ch : Plane→ℝ := Real.cosh ∘ vCoord
def sh : Plane→ℝ := Real.sinh ∘ vCoord
def cc : Plane→ℝ := ch*cu
def cs : Plane→ℝ := ch*su
def sc : Plane→ℝ := sh*cu
def ss : Plane→ℝ := sh*su

theorem cu_smooth : ContDiff ℝ ∞ cu := Real.contDiff_cos.comp uCoord.contDiff
theorem su_smooth : ContDiff ℝ ∞ su := Real.contDiff_sin.comp uCoord.contDiff
theorem ch_smooth : ContDiff ℝ ∞ ch := Real.contDiff_cosh.comp vCoord.contDiff
theorem sh_smooth : ContDiff ℝ ∞ sh := Real.contDiff_sinh.comp vCoord.contDiff
theorem cc_smooth : ContDiff ℝ ∞ cc := ch_smooth.mul cu_smooth
theorem cs_smooth : ContDiff ℝ ∞ cs := ch_smooth.mul su_smooth
theorem sc_smooth : ContDiff ℝ ∞ sc := sh_smooth.mul cu_smooth
theorem ss_smooth : ContDiff ℝ ∞ ss := sh_smooth.mul su_smooth

theorem cuD (q z : Plane) : fderiv ℝ cu q z= -su q*z 0 := by
  have H := (Real.hasDerivAt_cos (q 0)).hasFDerivAt.comp q uCoord.hasFDerivAt
  change HasFDerivAt cu _ q at H
  rw [H.fderiv]
  simp [ContinuousLinearMap.comp_apply,su,uCoord,mul_comm,smul_eq_mul]
theorem suD (q z : Plane) : fderiv ℝ su q z=cu q*z 0 := by
  have H := (Real.hasDerivAt_sin (q 0)).hasFDerivAt.comp q uCoord.hasFDerivAt
  change HasFDerivAt su _ q at H
  rw [H.fderiv]
  simp [ContinuousLinearMap.comp_apply,cu,uCoord,mul_comm,smul_eq_mul]
theorem chD (q z : Plane) : fderiv ℝ ch q z=sh q*z 1 := by
  have H := (Real.hasDerivAt_cosh (q 1)).hasFDerivAt.comp q vCoord.hasFDerivAt
  change HasFDerivAt ch _ q at H
  rw [H.fderiv]
  simp [ContinuousLinearMap.comp_apply,sh,vCoord,mul_comm,smul_eq_mul]
theorem shD (q z : Plane) : fderiv ℝ sh q z=ch q*z 1 := by
  have H := (Real.hasDerivAt_sinh (q 1)).hasFDerivAt.comp q vCoord.hasFDerivAt
  change HasFDerivAt sh _ q at H
  rw [H.fderiv]
  simp [ContinuousLinearMap.comp_apply,ch,vCoord,mul_comm,smul_eq_mul]

theorem mulD (f g : Plane→ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (q z : Plane) :
    fderiv ℝ (f*g) q z=f q*fderiv ℝ g q z+g q*fderiv ℝ f q z := by
  rw [fderiv_mul (hf.differentiable (by simp) q) (hg.differentiable (by simp) q)]
  rfl

theorem ccD (q z : Plane) : fderiv ℝ cc q z= -(z 0*cs q)+z 1*sc q := by
  rw [cc,mulD _ _ ch_smooth cu_smooth,cuD,chD]
  simp [cs,sc]
  ring
theorem csD (q z : Plane) : fderiv ℝ cs q z=z 0*cc q+z 1*ss q := by
  rw [cs,mulD _ _ ch_smooth su_smooth,suD,chD]
  simp [cc,ss]
  ring
theorem scD (q z : Plane) : fderiv ℝ sc q z= -(z 0*ss q)+z 1*cc q := by
  rw [sc,mulD _ _ sh_smooth cu_smooth,cuD,shD]
  simp [ss,cc]
  ring
theorem ssD (q z : Plane) : fderiv ℝ ss q z=z 0*sc q+z 1*cs q := by
  rw [ss,mulD _ _ sh_smooth su_smooth,suD,shD]
  simp [sc,cs]
  ring

/-- The actual source immersions on the entire Euclidean parameter plane. -/
def F (q : Plane) : Space := vec3 (cc q) (cs q) (vCoord q)
def G (q : Plane) : Space := vec3 (ss q) (-sc q) (uCoord q)

theorem F_formula (q : Plane) :
    F q=vec3 (Real.cosh (q 1)*Real.cos (q 0)) (Real.cosh (q 1)*Real.sin (q 0)) (q 1) := rfl
theorem G_formula (q : Plane) :
    G q=vec3 (Real.sinh (q 1)*Real.sin (q 0)) (-Real.sinh (q 1)*Real.cos (q 0)) (q 0) := by
  simp [G,ss,sc,sh,su,cu,uCoord,vCoord,neg_mul]

theorem F_smooth : ContDiff ℝ ∞ F := vec3_smooth cc_smooth cs_smooth vCoord.contDiff
theorem G_smooth : ContDiff ℝ ∞ G := vec3_smooth ss_smooth sc_smooth.neg uCoord.contDiff

def Fu (q : Plane) : Space := vec3 (-cs q) (cc q) 0
def Fv (q : Plane) : Space := vec3 (sc q) (ss q) 1
def Fuu (q : Plane) : Space := vec3 (-cc q) (-cs q) 0
def Fuv (q : Plane) : Space := vec3 (-ss q) (sc q) 0
def Fvv (q : Plane) : Space := vec3 (cc q) (cs q) 0

/-- Genuine first derivatives in all parameter directions. -/
theorem F_derivative (q z : Plane) : fderiv ℝ F q z=z 0 • Fu q+z 1 • Fv q := by
  unfold F
  rw [vec3_fderiv _ _ _ cc_smooth cs_smooth vCoord.contDiff,ccD,csD,vCoord.hasFDerivAt.fderiv]
  ext i
  fin_cases i <;> simp [Fu,Fv,vCoord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

theorem G_derivative (q z : Plane) : fderiv ℝ G q z=z 0 • Fv q-z 1 • Fu q := by
  unfold G
  rw [vec3_fderiv _ _ _ ss_smooth sc_smooth.neg uCoord.contDiff,ssD]
  change vec3 _ (fderiv ℝ (-sc) q z) _=_
  rw [fderiv_neg,ContinuousLinearMap.neg_apply,scD,uCoord.hasFDerivAt.fderiv]
  ext i
  fin_cases i <;> simp [Fu,Fv,uCoord,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem F_partial0 (q : Plane) : fderiv ℝ F q basis0=Fu q := by
  rw [F_derivative]
  simp [basis0,EuclideanSpace.basisFun_apply]
theorem F_partial1 (q : Plane) : fderiv ℝ F q basis1=Fv q := by
  rw [F_derivative]
  simp [basis1,EuclideanSpace.basisFun_apply]
theorem G_partial0 (q : Plane) : fderiv ℝ G q basis0=Fv q := by
  rw [G_derivative]
  simp [basis0,EuclideanSpace.basisFun_apply]
theorem G_partial1 (q : Plane) : fderiv ℝ G q basis1=-Fu q := by
  rw [G_derivative]
  simp [basis1,EuclideanSpace.basisFun_apply]

/-- Genuine derivatives of the first-partial maps, yielding all
actual pure and mixed second derivatives. -/
theorem Fu_derivative (q z : Plane) : fderiv ℝ Fu q z=z 0 • Fuu q+z 1 • Fuv q := by
  unfold Fu
  rw [vec3_fderiv _ _ _ cs_smooth.neg cc_smooth contDiff_const]
  change vec3 (fderiv ℝ (-cs) q z) _ _=_
  rw [fderiv_neg,ContinuousLinearMap.neg_apply,csD,ccD,fderiv_const_apply,ContinuousLinearMap.zero_apply]
  ext i
  fin_cases i <;> simp [Fuu,Fuv,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem Fv_derivative (q z : Plane) : fderiv ℝ Fv q z=z 0 • Fuv q+z 1 • Fvv q := by
  unfold Fv
  rw [vec3_fderiv _ _ _ sc_smooth ss_smooth contDiff_const,scD,ssD,fderiv_const_apply,
    ContinuousLinearMap.zero_apply]
  ext i
  fin_cases i <;> simp [Fuv,Fvv,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]

theorem trig_identity (q : Plane) : su q^2+cu q^2=1 := Real.sin_sq_add_cos_sq (q 0)
theorem hyp_identity (q : Plane) : ch q^2-sh q^2=1 := Real.cosh_sq_sub_sinh_sq (q 1)
theorem ch_pos (q : Plane) : 0<ch q := Real.cosh_pos (q 1)

theorem tangent_gram (q : Plane) :
    ⟪Fu q,Fu q⟫_ℝ=ch q^2 ∧ ⟪Fv q,Fv q⟫_ℝ=ch q^2 ∧ ⟪Fu q,Fv q⟫_ℝ=0 := by
  have T := trig_identity q
  have H := hyp_identity q
  unfold Fu Fv
  simp only [vec3_dot,cc,cs,sc,ss,Pi.mul_apply]
  constructor
  · linear_combination ch q^2*T
  constructor
  · linear_combination sh q^2*T-H
  · ring

/-- Equality of the actual pullback metrics for all tangent directions. -/
theorem F_metric (q x y : Plane) :
    ⟪fderiv ℝ F q x,fderiv ℝ F q y⟫_ℝ=ch q^2*⟪x,y⟫_ℝ := by
  obtain ⟨H0,H1,H01⟩ := tangent_gram q
  have H10 : ⟪Fv q,Fu q⟫_ℝ=0 := by rw [real_inner_comm,H01]
  rw [F_derivative,F_derivative,plane_inner]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,H0,H1,H01,H10]
  ring

theorem G_metric (q x y : Plane) :
    ⟪fderiv ℝ G q x,fderiv ℝ G q y⟫_ℝ=ch q^2*⟪x,y⟫_ℝ := by
  obtain ⟨H0,H1,H01⟩ := tangent_gram q
  have H10 : ⟪Fv q,Fu q⟫_ℝ=0 := by rw [real_inner_comm,H01]
  rw [G_derivative,G_derivative,plane_inner]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,H0,H1,H01,H10]
  ring

theorem immersion_of_metric (H : Plane→Space) (q : Plane)
    (h : ∀ x y : Plane,⟪fderiv ℝ H q x,fderiv ℝ H q y⟫_ℝ=ch q^2*⟪x,y⟫_ℝ) :
    Function.Injective (fderiv ℝ H q) := by
  intro x y hxy
  have H0 : fderiv ℝ H q (x-y)=0 := by rw [map_sub,hxy,sub_self]
  have HH := h (x-y) (x-y)
  rw [H0,inner_zero_left] at HH
  have HH0 := (mul_eq_zero.mp HH.symm).resolve_left (pow_ne_zero _ (ch_pos q).ne')
  exact sub_eq_zero.mp (inner_self_eq_zero.mp HH0)

theorem F_immersion (q : Plane) : Function.Injective (fderiv ℝ F q) :=
  immersion_of_metric F q (F_metric q)
theorem G_immersion (q : Plane) : Function.Injective (fderiv ℝ G q) :=
  immersion_of_metric G q (G_metric q)

/-- The actual common unit normal, with the source's negative tanh. -/
def nu (q : Plane) : Space := vec3 (cu q/ch q) (su q/ch q) (-sh q/ch q)

theorem nu_formula (q : Plane) :
    nu q=vec3 (Real.cos (q 0)/Real.cosh (q 1)) (Real.sin (q 0)/Real.cosh (q 1))
      (-Real.tanh (q 1)) := by
  rw [nu,Real.tanh_eq_sinh_div_cosh]
  simp [cu,su,ch,sh,uCoord,vCoord,neg_div]

theorem nu_unit (q : Plane) : ⟪nu q,nu q⟫_ℝ=1 := by
  have T := trig_identity q
  have H := hyp_identity q
  unfold nu
  rw [vec3_dot]
  field_simp [(ch_pos q).ne']
  linear_combination T-H

theorem nu_perp (q : Plane) :
    ⟪nu q,Fu q⟫_ℝ=0 ∧ ⟪nu q,Fv q⟫_ℝ=0 := by
  have T := trig_identity q
  unfold nu Fu Fv
  simp only [vec3_dot,cc,cs,sc,ss,Pi.mul_apply]
  constructor
  · field_simp [(ch_pos q).ne']
    ring
  · field_simp [(ch_pos q).ne']
    linear_combination sh q*T

theorem common_normal_perp (q z : Plane) :
    ⟪nu q,fderiv ℝ F q z⟫_ℝ=0 ∧ ⟪nu q,fderiv ℝ G q z⟫_ℝ=0 := by
  rw [F_derivative,G_derivative]
  simp [inner_add_right,inner_sub_right,real_inner_smul_right,(nu_perp q).1,(nu_perp q).2]

/-- The actual ordered cross products agree and are positive multiples
of the common normal, so the normal is genuinely oriented. -/
theorem F_cross (q : Plane) : cross (Fu q) (Fv q)=ch q^2 • nu q := by
  have T := trig_identity q
  ext i
  fin_cases i
  · simp [cross,Fu,Fv,nu,cc,cs,sc,ss,PiLp.smul_apply,smul_eq_mul]
    field_simp [(ch_pos q).ne']
  · simp [cross,Fu,Fv,nu,cc,cs,sc,ss,PiLp.smul_apply,smul_eq_mul]
    field_simp [(ch_pos q).ne']
  · simp [cross,Fu,Fv,nu,cc,cs,sc,ss,PiLp.smul_apply,smul_eq_mul]
    field_simp [(ch_pos q).ne']
    linear_combination -sh q*T

theorem G_cross (q : Plane) : cross (Fv q) (-Fu q)=ch q^2 • nu q := by
  rw [←F_cross]
  ext i
  fin_cases i <;> simp [cross,PiLp.neg_apply] <;> ring

theorem actual_oriented_normals (q : Plane) :
    cross (fderiv ℝ F q basis0) (fderiv ℝ F q basis1)=ch q^2 • nu q ∧
    cross (fderiv ℝ G q basis0) (fderiv ℝ G q basis1)=ch q^2 • nu q ∧
    0<ch q^2 ∧ ⟪nu q,nu q⟫_ℝ=1 := by
  rw [F_partial0,F_partial1,G_partial0,G_partial1]
  exact ⟨F_cross q,G_cross q,sq_pos_of_pos (ch_pos q),nu_unit q⟩

/-- The genuine normal pairings of every computed second derivative. -/
theorem second_pairings (q : Plane) :
    ⟪Fuu q,nu q⟫_ℝ= -1 ∧ ⟪Fuv q,nu q⟫_ℝ=0 ∧ ⟪Fvv q,nu q⟫_ℝ=1 := by
  have T := trig_identity q
  unfold Fuu Fuv Fvv nu
  simp only [vec3_dot,cc,cs,sc,ss,Pi.mul_apply]
  constructor
  · field_simp [(ch_pos q).ne']
    linear_combination -ch q*T
  constructor
  · field_simp [(ch_pos q).ne']
    ring
  · field_simp [(ch_pos q).ne']
    linear_combination ch q*T

def e (i : Fin 2) : Plane := EuclideanSpace.basisFun (Fin 2) ℝ i

/-- Actual second derivative first in parameter j, then in i. -/
def secondDerivative (H : Plane→Space) (q : Plane) (i j : Fin 2) : Space :=
  fderiv ℝ (fun x=>fderiv ℝ H x (e j)) q (e i)

theorem FuD0 (q : Plane) : fderiv ℝ Fu q basis0=Fuu q := by
  rw [Fu_derivative]; simp [basis0,EuclideanSpace.basisFun_apply]
theorem FuD1 (q : Plane) : fderiv ℝ Fu q basis1=Fuv q := by
  rw [Fu_derivative]; simp [basis1,EuclideanSpace.basisFun_apply]
theorem FvD0 (q : Plane) : fderiv ℝ Fv q basis0=Fuv q := by
  rw [Fv_derivative]; simp [basis0,EuclideanSpace.basisFun_apply]
theorem FvD1 (q : Plane) : fderiv ℝ Fv q basis1=Fvv q := by
  rw [Fv_derivative]; simp [basis1,EuclideanSpace.basisFun_apply]

theorem F_second (q : Plane) :
    secondDerivative F q 0 0=Fuu q ∧ secondDerivative F q 1 0=Fuv q ∧
    secondDerivative F q 0 1=Fuv q ∧ secondDerivative F q 1 1=Fvv q := by
  have H0 : (fun x=>fderiv ℝ F x (e 0))=Fu := funext F_partial0
  have H1 : (fun x=>fderiv ℝ F x (e 1))=Fv := funext F_partial1
  exact ⟨by rw [secondDerivative,H0]; exact FuD0 q,
    by rw [secondDerivative,H0]; exact FuD1 q,
    by rw [secondDerivative,H1]; exact FvD0 q,
    by rw [secondDerivative,H1]; exact FvD1 q⟩

theorem G_second (q : Plane) :
    secondDerivative G q 0 0=Fuv q ∧ secondDerivative G q 1 0=Fvv q ∧
    secondDerivative G q 0 1= -Fuu q ∧ secondDerivative G q 1 1= -Fuv q := by
  have H0 : (fun x=>fderiv ℝ G x (e 0))=Fv := funext G_partial0
  have H1 : (fun x=>fderiv ℝ G x (e 1))= -Fu := funext G_partial1
  exact ⟨by rw [secondDerivative,H0]; exact FvD0 q,
    by rw [secondDerivative,H0]; exact FvD1 q,
    by rw [secondDerivative,H1,fderiv_neg,ContinuousLinearMap.neg_apply]; exact congrArg Neg.neg (FuD0 q),
    by rw [secondDerivative,H1,fderiv_neg,ContinuousLinearMap.neg_apply]; exact congrArg Neg.neg (FuD1 q)⟩

/-- First and second fundamental matrices literally defined from the
actual immersion derivative and second derivative/normal pairing. -/
def firstMatrix (H : Plane→Space) (q : Plane) : Mat :=
  fun i j=>⟪fderiv ℝ H q (e i),fderiv ℝ H q (e j)⟫_ℝ
def secondMatrix (H : Plane→Space) (q : Plane) : Mat :=
  fun i j=>⟪secondDerivative H q i j,nu q⟫_ℝ

theorem F_first (q : Plane) : firstMatrix F q=ch q^2 • (1:Mat) := by
  ext i j
  rw [firstMatrix,F_metric,plane_inner]
  fin_cases i <;> fin_cases j <;> simp [e,EuclideanSpace.basisFun_apply,Matrix.smul_apply,smul_eq_mul]
theorem G_first (q : Plane) : firstMatrix G q=firstMatrix F q := by
  ext i j
  rw [firstMatrix,firstMatrix,G_metric,F_metric]

theorem F_secondMatrix (q : Plane) : secondMatrix F q=!![-1,0;0,1] := by
  obtain ⟨H00,H10,H01,H11⟩ := F_second q
  obtain ⟨N00,N01,N11⟩ := second_pairings q
  ext i j
  fin_cases i <;> fin_cases j
  · change ⟪secondDerivative F q 0 0,nu q⟫_ℝ= -1
    rw [H00,N00]
  · change ⟪secondDerivative F q 0 1,nu q⟫_ℝ=0
    rw [H01,N01]
  · change ⟪secondDerivative F q 1 0,nu q⟫_ℝ=0
    rw [H10,N01]
  · change ⟪secondDerivative F q 1 1,nu q⟫_ℝ=1
    rw [H11,N11]

theorem G_secondMatrix (q : Plane) : secondMatrix G q=!![0,1;1,0] := by
  obtain ⟨H00,H10,H01,H11⟩ := G_second q
  obtain ⟨N00,N01,N11⟩ := second_pairings q
  ext i j
  fin_cases i <;> fin_cases j
  · change ⟪secondDerivative G q 0 0,nu q⟫_ℝ=0
    rw [H00,N01]
  · change ⟪secondDerivative G q 0 1,nu q⟫_ℝ=1
    rw [H01,inner_neg_left,N00,neg_neg]
  · change ⟪secondDerivative G q 1 0,nu q⟫_ℝ=1
    rw [H10,N11]
  · change ⟪secondDerivative G q 1 1,nu q⟫_ℝ=0
    rw [H11,inner_neg_left,N01,neg_zero]

/-- Actual metric raising in the displayed conformal coordinates.
The equality below verifies that the prescribed matrix is the
shape operator of the actual first and second forms. -/
def shapeMatrix (H : Plane→Space) (q : Plane) : Mat :=
  (ch q^2)⁻¹ • secondMatrix H q

theorem shape_raises (H : Plane→Space) (q : Plane) (h : firstMatrix H q=ch q^2 • (1:Mat)) :
    firstMatrix H q*shapeMatrix H q=secondMatrix H q := by
  rw [h,shapeMatrix,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ (ch_pos q).ne'),one_smul]

theorem F_shape_read (q : Plane) :
    shapeMatrix F q=AssociateShape.S (-(ch q^2)⁻¹) 0 := by
  rw [shapeMatrix,F_secondMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AssociateShape.S,Matrix.smul_apply,smul_eq_mul]
theorem G_shape_read (q : Plane) :
    shapeMatrix G q=AssociateShape.S 0 (ch q^2)⁻¹ := by
  rw [shapeMatrix,G_secondMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AssociateShape.S,Matrix.smul_apply,smul_eq_mul]

theorem associate_angle (q : Plane) :
    shapeMatrix G q=AssociateShape.family (-(ch q^2)⁻¹) 0 (-Real.pi/2) := by
  rw [G_shape_read,AssociateShape.family_matrix]
  simp [AssociateShape.aPrime,AssociateShape.bPrime,show -Real.pi/2= -(Real.pi/2) by ring,
    Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]

theorem shape_rotation (q : Plane) :
    shapeMatrix G q= -(AssociateShape.J*shapeMatrix F q) := by
  rw [G_shape_read,F_shape_read,AssociateShape.J_mul_S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [AssociateShape.S]

theorem shape_distinct (q : Plane) : shapeMatrix F q≠shapeMatrix G q := by
  intro h
  rw [F_shape_read,G_shape_read] at h
  have H := congrArg (fun M : Mat=>M 0 1) h
  change (0:ℝ)=(ch q^2)⁻¹ at H
  exact (inv_ne_zero (pow_ne_zero _ (ch_pos q).ne')) H.symm

/-- Both actual shape operators are trace-free, i.e. the two
actual immersions have zero mean curvature. -/
theorem both_minimal (q : Plane) :
    Matrix.trace (shapeMatrix F q)=0 ∧ Matrix.trace (shapeMatrix G q)=0 := by
  rw [F_shape_read,G_shape_read,AssociateShape.S_trace,AssociateShape.S_trace]
  exact ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-bf8820161a0e0f40
Exact Ex41.5. Actual smooth immersed parameter plane; same metric,
same positive oriented unit normal, actual second derivative
pairings and source associate-family rotation. -/
theorem original_exercise (q x y : Plane) :
    ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
    Function.Injective (fderiv ℝ F q) ∧ Function.Injective (fderiv ℝ G q) ∧
    ⟪fderiv ℝ F q x,fderiv ℝ F q y⟫_ℝ=ch q^2*⟪x,y⟫_ℝ ∧
    ⟪fderiv ℝ G q x,fderiv ℝ G q y⟫_ℝ=ch q^2*⟪x,y⟫_ℝ ∧
    cross (fderiv ℝ F q basis0) (fderiv ℝ F q basis1)=ch q^2 • nu q ∧
    cross (fderiv ℝ G q basis0) (fderiv ℝ G q basis1)=ch q^2 • nu q ∧
    ⟪nu q,nu q⟫_ℝ=1 ∧
    secondMatrix F q=!![-1,0;0,1] ∧ secondMatrix G q=!![0,1;1,0] ∧
    shapeMatrix G q=AssociateShape.family (-(ch q^2)⁻¹) 0 (-Real.pi/2) ∧
    Matrix.trace (shapeMatrix F q)=0 ∧ Matrix.trace (shapeMatrix G q)=0 :=
  ⟨F_smooth,G_smooth,F_immersion q,G_immersion q,F_metric q x y,G_metric q x y,
    (actual_oriented_normals q).1,(actual_oriented_normals q).2.1,nu_unit q,
    F_secondMatrix q,G_secondMatrix q,associate_angle q,(both_minimal q).1,(both_minimal q).2⟩

end
end MathLibrary.DifferentialGeometry.CatenoidHelicoid

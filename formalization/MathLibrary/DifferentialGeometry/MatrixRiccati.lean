import MathLibrary.DifferentialGeometry.FlatPolarDensity
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace MathLibrary.DifferentialGeometry.MatrixRiccati
open Set Filter Matrix
open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

theorem matrix_deriv_entries {F : ℝ→Mat n} {D : Mat n} {t : ℝ} :
    HasDerivAt F D t ↔ ∀ i j, HasDerivAt (fun s => F s i j) (D i j) t := by
  have H : HasDerivAt (fun (s : ℝ) (i j : Fin n) => F s i j)
      (fun (i j : Fin n) => D i j) t ↔
      ∀ i : Fin n, HasDerivAt (fun (s : ℝ) (j : Fin n) => F s i j) (fun j => D i j) t :=
    hasDerivAt_pi
  exact H.trans ⟨fun h i => hasDerivAt_pi.mp (h i),fun h i => hasDerivAt_pi.mpr (h i)⟩

theorem transpose_hasDerivAt {F : ℝ→Mat n} {D : Mat n} {t : ℝ}
    (hf : HasDerivAt F D t) : HasDerivAt (fun s => (F s)ᵀ) Dᵀ t := by
  apply matrix_deriv_entries.mpr
  intro i j
  exact matrix_deriv_entries.mp hf j i

theorem matrixMul_hasDerivAt {F G : ℝ→Mat n} {D E : Mat n} {t : ℝ}
    (hf : HasDerivAt F D t) (hg : HasDerivAt G E t) :
    HasDerivAt (fun s => F s*G s) (D*G t+F t*E) t := by
  apply matrix_deriv_entries.mpr
  intro i j
  have H : ∀ k : Fin n, HasDerivAt (fun s => F s i k*G s k j)
      (D i k*G t k j+F t i k*E k j) t := by
    intro k
    exact (matrix_deriv_entries.mp hf i k).mul (matrix_deriv_entries.mp hg k j)
  have hh := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => H k)
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using hh

/-- The determinant itself, a continuous multilinear map of the rows.
Continuity follows directly from the finite permutation formula. -/
def detMultilinear (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n→ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous (fun A : Mat n => A.det)
    simp only [Matrix.det_apply']
    fun_prop

theorem detMultilinear_apply (A : Mat n) : detMultilinear n A=A.det := rfl

theorem determinant_hasDerivAt {A : ℝ→Mat n} {D : Mat n} {t : ℝ}
    (hA : HasDerivAt A D t) :
    HasDerivAt (fun s => (A s).det) (∑ i, ((A t).updateRow i (D i)).det) t := by
  have H := ((detMultilinear n).hasFDerivAt (A t)).comp_hasDerivAt t hA
  simpa only [detMultilinear_apply,ContinuousMultilinearMap.linearDeriv_apply,Matrix.updateRow] using H

/-- The nonsingular Jacobi determinant derivative, obtained by the
true multilinear derivative and row replacement, rather than assumed. -/
theorem determinant_jacobi {A : ℝ→Mat n} {D : Mat n} {t : ℝ}
    (hA : HasDerivAt A D t) (hdet : (A t).det≠0) :
    HasDerivAt (fun s => (A s).det) ((A t).det*(D*(A t)⁻¹).trace) t := by
  convert determinant_hasDerivAt hA using 1
  let S := D*(A t)⁻¹
  have HS : S*A t=D := by simp [S,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
  have Hrow (i : Fin n) : (∑ j, S i j • A t j)=D i := by
    funext k
    have h := congrArg (fun B : Mat n => B i k) HS
    simpa only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  calc
    (A t).det * S.trace = ∑ i, S i i * (A t).det := by
      rw [Matrix.trace,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = ∑ i, ((A t).updateRow i (D i)).det := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Hrow i,Matrix.det_updateRow_sum,smul_eq_mul]

theorem updateRow_hasDerivAt {A : ℝ→Mat n} {D : Mat n} {t : ℝ}
    (hA : HasDerivAt A D t) (i : Fin n) (w : Fin n→ℝ) :
    HasDerivAt (fun s => (A s).updateRow i w) (D.updateRow i 0) t := by
  apply matrix_deriv_entries.mpr
  intro j k
  by_cases h : j=i
  · subst j
    simpa only [Matrix.updateRow_self,Pi.zero_apply] using hasDerivAt_const t (w k)
  · simpa only [Matrix.updateRow_ne h] using matrix_deriv_entries.mp hA j k

theorem inverse_formula (A : Mat n) : A⁻¹=A.det⁻¹ • A.adjugate := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv]

theorem inverse_differentiableAt {A : ℝ→Mat n} {D : Mat n} {t : ℝ}
    (hA : HasDerivAt A D t) (hdet : (A t).det≠0) :
    DifferentiableAt ℝ (fun s => (A s)⁻¹) t := by
  have Hd := (determinant_hasDerivAt hA).differentiableAt
  have Ha (i j : Fin n) : DifferentiableAt ℝ (fun s => (A s).adjugate i j) t := by
    simp only [Matrix.adjugate_apply]
    exact (determinant_hasDerivAt (updateRow_hasDerivAt hA j (Pi.single i 1))).differentiableAt
  have hentry (i j : Fin n) : DifferentiableAt ℝ (fun s => (A s)⁻¹ i j) t := by
    simp only [inverse_formula,Matrix.smul_apply,smul_eq_mul]
    exact (Hd.inv hdet).mul (Ha i j)
  exact (matrix_deriv_entries.mpr (fun i j => (hentry i j).hasDerivAt)).differentiableAt

theorem inverse_hasDerivAt {A : ℝ→Mat n} {D : Mat n} {t : ℝ}
    (hA : HasDerivAt A D t) (hdet : (A t).det≠0) :
    HasDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹*D*(A t)⁻¹)) t := by
  let B : ℝ→Mat n := fun s => (A s)⁻¹
  have hB : HasDerivAt B (deriv B t) t := (inverse_differentiableAt hA hdet).hasDerivAt
  have hp := matrixMul_hasDerivAt hA hB
  have Heq : (fun s => A s*B s) =ᶠ[𝓝 t] fun _ => (1:Mat n) := by
    filter_upwards [(determinant_hasDerivAt hA).continuousAt.eventually_ne hdet] with s hs
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)
  have hz : D*B t+A t*deriv B t=0 := by
    rw [← hp.deriv,Heq.deriv_eq,deriv_const]
  have hneg : A t*deriv B t=-(D*B t) := eq_neg_of_add_eq_zero_right hz
  have hcalc : deriv B t=-(B t*D*B t) := by
    calc
      _ = B t*(A t*deriv B t) := by
        rw [← Matrix.mul_assoc,show B t*A t=1 from Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mul]
      _ = B t*(-(D*B t)) := by rw [hneg]
      _ = _ := by simp [Matrix.mul_assoc]
  rwa [hcalc] at hB

/-- Exact source (16.1)'s true matrix ODE on an arbitrary connected
open parameter interval containing the initial time.  A' is not a
formal symbol: its value is the genuine derivative of A. -/
structure JacobiMatrix (I : Set ℝ) (n : ℕ) where
  A : ℝ→Mat n
  V : ℝ→Mat n
  R : ℝ→Mat n
  dA : ∀ t∈I, HasDerivAt A (V t) t
  dV : ∀ t∈I, HasDerivAt V (-(R t*A t)) t
  symmetry : ∀ t∈I, (R t)ᵀ=R t
  initialA : A 0=0
  initialV : V 0=1

def wronskian {I : Set ℝ} (J : JacobiMatrix I n) (t : ℝ) : Mat n :=
  (J.A t)ᵀ*J.V t-(J.V t)ᵀ*J.A t

theorem wronskian_derivative {I : Set ℝ} (J : JacobiMatrix I n) {t : ℝ} (ht : t∈I) :
    HasDerivAt (wronskian J) 0 t := by
  have hp := matrixMul_hasDerivAt (transpose_hasDerivAt (J.dA t ht)) (J.dV t ht)
  have hq := matrixMul_hasDerivAt (transpose_hasDerivAt (J.dV t ht)) (J.dA t ht)
  have h := hp.sub hq
  change HasDerivAt (wronskian J) _ t at h
  simpa only [Matrix.transpose_neg,Matrix.transpose_mul,J.symmetry t ht,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_assoc,add_comm,sub_self] using h

theorem wronskian_zero {I : Set ℝ} (J : JacobiMatrix I n)
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I) {t : ℝ} (ht : t∈I) :
    wronskian J t=0 := by
  ext i j
  have H (s : ℝ) (hs : s∈I) := matrix_deriv_entries.mp (wronskian_derivative J hs) i j
  have hzero : wronskian J 0 i j=0 := by simp [wronskian,J.initialA,J.initialV]
  have he := hI.eqOn_of_deriv_eq hc
    (f:=fun r => wronskian J r i j) (g:=fun _ => (0:ℝ))
    (fun r hr => (H r hr).differentiableAt.differentiableWithinAt)
    (fun r _ => (hasDerivAt_const r (0:ℝ)).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(H r hr).deriv,deriv_const,Matrix.zero_apply]) h0 hzero ht
  exact he

def shape {I : Set ℝ} (J : JacobiMatrix I n) (t : ℝ) : Mat n := J.V t*(J.A t)⁻¹
def density {I : Set ℝ} (J : JacobiMatrix I n) (t : ℝ) : ℝ := (J.A t).det
def mean {I : Set ℝ} (J : JacobiMatrix I n) (t : ℝ) : ℝ := (shape J t).trace

theorem shape_symmetric {I : Set ℝ} (J : JacobiMatrix I n)
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I) {t : ℝ} (ht : t∈I)
    (hdet : (J.A t).det≠0) : (shape J t)ᵀ=shape J t := by
  let A := J.A t
  let V := J.V t
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have H : Aᵀ*V=Vᵀ*A := sub_eq_zero.mp (wronskian_zero J hI hc h0 ht)
  have hl : A⁻¹ᵀ*Aᵀ=1 := by rw [← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ hU,Matrix.transpose_one]
  have hr : A*A⁻¹=1 := Matrix.mul_nonsing_inv _ hU
  change (V*A⁻¹)ᵀ=V*A⁻¹
  rw [Matrix.transpose_mul]
  calc
    _ = (A⁻¹)ᵀ*Vᵀ*(A*A⁻¹) := by rw [hr,Matrix.mul_one]
    _ = (A⁻¹)ᵀ*(Vᵀ*A)*A⁻¹ := by simp [Matrix.mul_assoc]
    _ = (A⁻¹)ᵀ*(Aᵀ*V)*A⁻¹ := by rw [H]
    _ = _ := by rw [← Matrix.mul_assoc,hl,Matrix.one_mul]

theorem shape_derivative {I : Set ℝ} (J : JacobiMatrix I n) {t : ℝ} (ht : t∈I)
    (hdet : (J.A t).det≠0) :
    HasDerivAt (shape J) (-((shape J t)*(shape J t))-J.R t) t := by
  let A := J.A t
  let V := J.V t
  let R := J.R t
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have h := matrixMul_hasDerivAt (J.dV t ht) (inverse_hasDerivAt (J.dA t ht) hdet)
  change HasDerivAt (shape J) (-(R*A)*A⁻¹+V*(-(A⁻¹*V*A⁻¹))) t at h
  have hh : -(R*A)*A⁻¹+V*(-(A⁻¹*V*A⁻¹))= -((V*A⁻¹)*(V*A⁻¹))-R := by
    rw [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hU,Matrix.mul_one]
    simp [Matrix.mul_assoc,sub_eq_add_neg,add_comm]
  rwa [hh] at h

theorem logDensity_derivative {I : Set ℝ} (J : JacobiMatrix I n) {t : ℝ} (ht : t∈I)
    (hdet : (J.A t).det≠0) : HasDerivAt (fun s => Real.log (density J s)) (mean J t) t := by
  have H := determinant_jacobi (J.dA t ht) hdet
  have h := (Real.hasDerivAt_log hdet).comp t H
  change HasDerivAt (fun s => Real.log (density J s)) ((J.A t).det⁻¹*((J.A t).det*mean J t)) t at h
  rwa [← mul_assoc,inv_mul_cancel₀ hdet,one_mul] at h

theorem trace_hasDerivAt {A : ℝ→Mat n} {D : Mat n} {t : ℝ} (h : HasDerivAt A D t) :
    HasDerivAt (fun s => (A s).trace) D.trace t := by
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => matrix_deriv_entries.mp h i i)

theorem mean_derivative {I : Set ℝ} (J : JacobiMatrix I n) {t : ℝ} (ht : t∈I)
    (hdet : (J.A t).det≠0) :
    HasDerivAt (mean J) (-((shape J t)*(shape J t)).trace-(J.R t).trace) t := by
  simpa only [Matrix.trace_sub,Matrix.trace_neg] using trace_hasDerivAt (shape_derivative J ht hdet)

/-- Math Workspace anchor: h-8399f23f2efcef77
Proposition 16.1, acting on the original actual matrix ODE (16.1)
at every nonsingular time in its connected parameter domain. The trace
of R is the radial Ricci contraction in (16.1); no conclusion of the
Riccati proposition is assumed. -/
theorem matrix_riccati {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I)
    (hc : IsPreconnected I) (h0 : 0∈I) {t : ℝ} (ht : t∈I)
    (hdet : (J.A t).det≠0) :
    (shape J t)ᵀ=shape J t ∧
    deriv (shape J) t+shape J t*shape J t+J.R t=0 ∧
    deriv (fun s => Real.log (density J s)) t=mean J t ∧
    deriv (mean J) t+(shape J t*shape J t).trace+(J.R t).trace=0 := by
  refine ⟨shape_symmetric J hI hc h0 ht hdet,?_,(logDensity_derivative J ht hdet).deriv,?_⟩
  · rw [(shape_derivative J ht hdet).deriv]
    abel
  · rw [(mean_derivative J ht hdet).deriv]
    ring

/-- The trace term of the source is exactly the radial Ricci from
(16.1), whose geometric identification is an explicit prior input
of the original matrix proposition. -/
theorem matrix_riccati_ricci {I : Set ℝ} (J : JacobiMatrix I n)
    (ricciRadial : ℝ→ℝ) (hRic : ∀ t∈I, ricciRadial t=(J.R t).trace)
    {t : ℝ} (ht : t∈I) (hdet : (J.A t).det≠0) :
    deriv (mean J) t+(shape J t*shape J t).trace+ricciRadial t=0 := by
  rw [hRic t ht,(mean_derivative J ht hdet).deriv]
  ring

end
end MathLibrary.DifferentialGeometry.MatrixRiccati

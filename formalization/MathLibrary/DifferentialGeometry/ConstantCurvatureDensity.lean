import MathLibrary.DifferentialGeometry.MatrixRiccati
import MathLibrary.DifferentialGeometry.IndexForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.DifferentialGeometry.ConstantCurvatureDensity
open Set Filter Matrix TopologicalSpace
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.IndexForm (constantSectional normal_curvature_bilinear)
open scoped Topology BigOperators Matrix Matrix.Norms.Elementwise Real
open MathLibrary.DifferentialGeometry.MatrixRiccati
noncomputable section

/-- The precise scalar model solution in (16.3), for every real
sectional curvature, with physical radius as parameter. -/
def modelScale (κ t : ℝ) : ℝ :=
  if 0<κ then Real.sin (Real.sqrt κ*t)/Real.sqrt κ
  else if κ=0 then t else Real.sinh (Real.sqrt (-κ)*t)/Real.sqrt (-κ)

def modelCos (κ t : ℝ) : ℝ :=
  if 0<κ then Real.cos (Real.sqrt κ*t)
  else if κ=0 then 1 else Real.cosh (Real.sqrt (-κ)*t)

theorem modelScale_zero (κ : ℝ) : modelScale κ 0=0 := by
  unfold modelScale
  split <;> simp

theorem modelCos_zero (κ : ℝ) : modelCos κ 0=1 := by
  unfold modelCos
  split <;> simp

theorem modelScale_derivative (κ t : ℝ) :
    HasDerivAt (modelScale κ) (modelCos κ t) t := by
  by_cases h : 0<κ
  · have hn := (Real.sqrt_pos.mpr h).ne'
    have H := (((Real.hasDerivAt_sin (Real.sqrt κ*t)).comp t
      ((hasDerivAt_id' t).const_mul (Real.sqrt κ))).div_const (Real.sqrt κ))
    rw [show modelScale κ = (fun r => Real.sin (Real.sqrt κ*r)/Real.sqrt κ) from
      funext fun r => by simp [modelScale,h],modelCos,if_pos h]
    simpa [hn] using H
  · by_cases hz : κ=0
    · subst κ
      rw [show modelScale 0 = (fun r => r) from funext fun r => by simp [modelScale]]
      simpa [modelCos] using hasDerivAt_id' t
    · have hneg : 0< -κ := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hz)
      have hn := (Real.sqrt_pos.mpr hneg).ne'
      have H := (((Real.hasDerivAt_sinh (Real.sqrt (-κ)*t)).comp t
        ((hasDerivAt_id' t).const_mul (Real.sqrt (-κ)))).div_const (Real.sqrt (-κ)))
      rw [show modelScale κ = (fun r => Real.sinh (Real.sqrt (-κ)*r)/Real.sqrt (-κ)) from
        funext fun r => by simp [modelScale,h,hz],modelCos,if_neg h,if_neg hz]
      simpa [hn] using H

theorem modelCos_derivative (κ t : ℝ) :
    HasDerivAt (modelCos κ) (-κ*modelScale κ t) t := by
  by_cases h : 0<κ
  · have hn := (Real.sqrt_pos.mpr h).ne'
    have H := (Real.hasDerivAt_cos (Real.sqrt κ*t)).comp t
      ((hasDerivAt_id' t).const_mul (Real.sqrt κ))
    rw [show modelCos κ = (fun r => Real.cos (Real.sqrt κ*r)) from
      funext fun r => by simp [modelCos,h],modelScale,if_pos h]
    convert H using 1
    field_simp [hn]
    rw [Real.sq_sqrt h.le]
  · by_cases hz : κ=0
    · subst κ
      rw [show modelCos 0 = (fun _ => (1:ℝ)) from funext fun r => by simp [modelCos]]
      simpa using hasDerivAt_const t (1:ℝ)
    · have hneg : 0< -κ := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hz)
      have hn := (Real.sqrt_pos.mpr hneg).ne'
      have H := (Real.hasDerivAt_cosh (Real.sqrt (-κ)*t)).comp t
        ((hasDerivAt_id' t).const_mul (Real.sqrt (-κ)))
      rw [show modelCos κ = (fun r => Real.cosh (Real.sqrt (-κ)*r)) from
        funext fun r => by simp [modelCos,h,hz],modelScale,if_neg h,if_neg hz]
      convert H using 1
      field_simp [hn]
      rw [Real.sq_sqrt hneg.le]
      ring

theorem modelScale_ode (κ t : ℝ) :
    deriv (deriv (modelScale κ)) t+κ*modelScale κ t=0 := by
  have he : deriv (modelScale κ)=modelCos κ := funext fun r => (modelScale_derivative κ r).deriv
  rw [he,(modelCos_derivative κ t).deriv]
  ring

theorem modelScale_initial (κ : ℝ) :
    modelScale κ 0=0 ∧ deriv (modelScale κ) 0=1 :=
  ⟨modelScale_zero κ,(modelScale_derivative κ 0).deriv.trans (modelCos_zero κ)⟩

/-- Actual ordinary derivative uniqueness for an arbitrary connected
open parameter domain, used to evaluate scalar conserved quantities. -/
theorem constant_from_derivative_zero {I : Set ℝ} {f : ℝ→ℝ}
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (hf : ∀ s∈I, HasDerivAt f 0 s) {t : ℝ} (ht : t∈I) : f t=f 0 := by
  exact hI.eqOn_of_deriv_eq hc
    (f:=f) (g:=fun _ => f 0)
    (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt)
    (fun r _ => (hasDerivAt_const r (f 0)).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(hf r hr).deriv,deriv_const]) h0 rfl ht

theorem model_energy (κ t : ℝ) : (modelCos κ t)^2+κ*(modelScale κ t)^2=1 := by
  let E : ℝ→ℝ := fun s => (modelCos κ s)^2+κ*(modelScale κ s)^2
  have H (s : ℝ) : HasDerivAt E 0 s := by
    have h := ((modelCos_derivative κ s).pow 2).add
      (((modelScale_derivative κ s).pow 2).const_mul κ)
    convert h using 1
    ring
  have he := constant_from_derivative_zero isOpen_univ isPreconnected_univ (mem_univ (0:ℝ))
    (fun s _ => H s) (mem_univ t)
  simpa [E,modelCos_zero,modelScale_zero] using he

/-- Every genuine scalar solution of w'=z, z'=-κw with initial
w(0)=0,z(0)=a is the explicit model, on an arbitrary connected
open parameter interval.  This proves uniqueness without assuming it. -/
theorem scalar_jacobi_model (κ a : ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    {w z : ℝ→ℝ} (hw : ∀ s∈I, HasDerivAt w (z s) s)
    (hz : ∀ s∈I, HasDerivAt z (-κ*w s) s)
    (hw0 : w 0=0) (hz0 : z 0=a) {t : ℝ} (ht : t∈I) :
    w t=modelScale κ t*a ∧ z t=modelCos κ t*a := by
  let F : ℝ→ℝ := fun s => modelCos κ s*w s-modelScale κ s*z s
  let G : ℝ→ℝ := fun s => κ*modelScale κ s*w s+modelCos κ s*z s
  have hF (s : ℝ) (hs : s∈I) : HasDerivAt F 0 s := by
    have h := ((modelCos_derivative κ s).mul (hw s hs)).sub
      ((modelScale_derivative κ s).mul (hz s hs))
    convert h using 1
    ring
  have hG (s : ℝ) (hs : s∈I) : HasDerivAt G 0 s := by
    have h := (((modelScale_derivative κ s).mul (hw s hs)).const_mul κ).add
      ((modelCos_derivative κ s).mul (hz s hs))
    convert h using 1
    · funext y
      dsimp [G]
      ring
    · ring
  have hFt : F t=0 := (constant_from_derivative_zero hI hc h0 hF ht).trans (by
    simp [F,modelCos_zero,modelScale_zero,hw0])
  have hGt : G t=a := (constant_from_derivative_zero hI hc h0 hG ht).trans (by
    simp [G,modelCos_zero,modelScale_zero,hw0,hz0])
  refine ⟨?_,?_⟩
  · calc
      w t = ((modelCos κ t)^2+κ*(modelScale κ t)^2)*w t := by rw [model_energy,one_mul]
      _ = modelCos κ t*F t+modelScale κ t*G t := by dsimp [F,G]; ring
      _ = _ := by rw [hFt,hGt,mul_zero,zero_add]
  · calc
      z t = ((modelCos κ t)^2+κ*(modelScale κ t)^2)*z t := by rw [model_energy,one_mul]
      _ = -κ*modelScale κ t*F t+modelCos κ t*G t := by dsimp [F,G]; ring
      _ = _ := by rw [hFt,hGt,mul_zero,zero_add]

variable {n : ℕ}

/-- The true matrix system (16.1), at constant curvature, necessarily
has the stated actual matrix A and derivative V on its whole domain. -/
theorem constant_curvature_matrix (κ : ℝ) {I : Set ℝ} (J : JacobiMatrix I n)
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (hR : ∀ t∈I, J.R t=κ • (1:Mat n)) {t : ℝ} (ht : t∈I) :
    J.A t=modelScale κ t • (1:Mat n) ∧ J.V t=modelCos κ t • (1:Mat n) := by
  have H (i j : Fin n) :
      J.A t i j=modelScale κ t*(1:Mat n) i j ∧
      J.V t i j=modelCos κ t*(1:Mat n) i j := by
    apply scalar_jacobi_model κ ((1:Mat n) i j) hI hc h0
      (w:=fun r => J.A r i j) (z:=fun r => J.V r i j) ?_ ?_ ?_ ?_ ht
    · exact fun r hr => matrix_deriv_entries.mp (J.dA r hr) i j
    · intro r hr
      have h := matrix_deriv_entries.mp (J.dV r hr) i j
      rwa [hR r hr,Matrix.smul_mul,Matrix.one_mul,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,← neg_mul] at h
    · change J.A 0 i j=0
      rw [J.initialA,Matrix.zero_apply]
    · change J.V 0 i j=(1:Mat n) i j
      rw [J.initialV]
  exact ⟨Matrix.ext fun i j => (H i j).1,Matrix.ext fun i j => (H i j).2⟩

theorem density_model (κ : ℝ) {I : Set ℝ} (J : JacobiMatrix I n)
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (hR : ∀ t∈I, J.R t=κ • (1:Mat n)) {t : ℝ} (ht : t∈I) :
    density J t=(modelScale κ t)^n := by
  simp [density,(constant_curvature_matrix κ J hI hc h0 hR ht).1]

theorem model_positive_curvature (κ t : ℝ) (hκ : 0<κ) (ht : 0<t)
    (hbefore : t<Real.pi/Real.sqrt κ) : 0<modelScale κ t := by
  have hroot := Real.sqrt_pos.mpr hκ
  have ha : 0<Real.sqrt κ*t := mul_pos hroot ht
  have hb : Real.sqrt κ*t<Real.pi := by
    rw [mul_comm]
    exact (lt_div_iff₀ hroot).mp hbefore
  rw [modelScale,if_pos hκ]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi ha hb) hroot

theorem model_first_positive_zero (κ : ℝ) (hκ : 0<κ) :
    0<Real.pi/Real.sqrt κ ∧ modelScale κ (Real.pi/Real.sqrt κ)=0 ∧
    (∀ t, 0<t → t<Real.pi/Real.sqrt κ → modelScale κ t≠0) := by
  have hroot := Real.sqrt_pos.mpr hκ
  refine ⟨div_pos Real.pi_pos hroot,?_,fun t ht hb => (model_positive_curvature κ t hκ ht hb).ne'⟩
  rw [modelScale,if_pos hκ,mul_div_cancel₀ _ hroot.ne',Real.sin_pi,zero_div]

theorem model_nonpositive_curvature (κ t : ℝ) (hκ : κ≤0) (ht : 0<t) :
    0<modelScale κ t := by
  rw [modelScale,if_neg (not_lt.mpr hκ)]
  by_cases hz : κ=0
  · rwa [if_pos hz]
  · rw [if_neg hz]
    have hn : 0< -κ := neg_pos.mpr (lt_of_le_of_ne hκ hz)
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr hn) ht)) (Real.sqrt_pos.mpr hn)

theorem determinant_first_positive_zero (κ : ℝ) {I : Set ℝ} (J : JacobiMatrix I n)
    (hn : 0<n) (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (hR : ∀ t∈I, J.R t=κ • (1:Mat n)) (hκ : 0<κ) :
    (∀ t∈I, 0<t → t<Real.pi/Real.sqrt κ → 0<density J t) ∧
    (Real.pi/Real.sqrt κ∈I → density J (Real.pi/Real.sqrt κ)=0) := by
  refine ⟨?_,?_⟩
  · intro t ht hp hb
    rw [density_model κ J hI hc h0 hR ht]
    exact pow_pos (model_positive_curvature κ t hκ hp hb) _
  · intro ht
    rw [density_model κ J hI hc h0 hR ht,(model_first_positive_zero κ hκ).2.1,zero_pow hn.ne']

theorem determinant_nonpositive (κ : ℝ) {I : Set ℝ} (J : JacobiMatrix I n)
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (hR : ∀ t∈I, J.R t=κ • (1:Mat n)) (hκ : κ≤0) {t : ℝ} (ht : t∈I) (hp : 0<t) :
    0<density J t := by
  rw [density_model κ J hI hc h0 hR ht]
  exact pow_pos (model_nonpositive_curvature κ t hκ hp) _

theorem shape_model (κ : ℝ) {I : Set ℝ} (J : JacobiMatrix I n)
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (hR : ∀ t∈I, J.R t=κ • (1:Mat n)) {t : ℝ} (ht : t∈I)
    (hs : modelScale κ t≠0) :
    shape J t=(modelCos κ t/modelScale κ t) • (1:Mat n) := by
  obtain ⟨hA,hV⟩ := constant_curvature_matrix κ J hI hc h0 hR ht
  have hinv : (J.A t)⁻¹=(modelScale κ t)⁻¹ • (1:Mat n) := by
    rw [hA]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hs,one_smul]
  rw [shape,hV,hinv,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,div_eq_mul_inv]

/-- Actual constant positive curvature shape, following from the
already proved genuine nonsingular matrix solution. -/
theorem shape_model_positive (κ : ℝ) {I : Set ℝ} (J : JacobiMatrix I n)
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (hR : ∀ t∈I, J.R t=κ • (1:Mat n)) (hκ : 0<κ) {t : ℝ} (ht : t∈I)
    (hp : 0<t) (hb : t<Real.pi/Real.sqrt κ) :
    shape J t=(Real.sqrt κ*Real.cot (Real.sqrt κ*t)) • (1:Mat n) := by
  rw [shape_model κ J hI hc h0 hR ht (model_positive_curvature κ t hκ hp hb).ne']
  simp only [modelCos,modelScale,if_pos hκ,Real.cot_eq_cos_div_sin]
  congr 1
  rw [div_div_eq_mul_div]
  ring

/-- The unique true Jacobi matrix solution and its determinant. -/
theorem constant_curvature_density (κ : ℝ) {I : Set ℝ} (J : JacobiMatrix I n)
    (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (hR : ∀ t∈I, J.R t=κ • (1:Mat n)) {t : ℝ} (ht : t∈I) :
    J.A t=modelScale κ t • (1:Mat n) ∧ density J t=(modelScale κ t)^n :=
  ⟨(constant_curvature_matrix κ J hI hc h0 hR ht).1,density_model κ J hI hc h0 hR ht⟩

/-- Reuse the prior truly intrinsic constant-sectional-curvature theorem
on actual tangent vectors to derive (rather than assume) the radial
curvature matrix in any genuine normal orthonormal frame. -/
theorem geometric_radial_matrix {d : ℕ} {U : Opens (Euclidean d)} [Nonempty ↥U]
    (g : Metric U) (κ : ℝ) (hK : constantSectional g κ) (p : U)
    (T : Tangent (Euclidean d) p) (E : Fin n→Tangent (Euclidean d) p)
    (hT : g.bilinear p T T=1)
    (hN : ∀ i, g.bilinear p (E i) T=0)
    (hE : ∀ i j, g.bilinear p (E i) (E j)=if i=j then 1 else 0) :
    (fun i j => curvature4 g p (E j) T T (E i)) = (κ • (1:Mat n)) := by
  ext i j
  rw [normal_curvature_bilinear g κ hK p (E j) T (E i) hT (hN j) (hN i),hE j i,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases hij : i=j <;> simp [hij,eq_comm]

/-- Math Workspace anchor: h-851417c122a53a7d
Original Example 16.3 with the genuine constant-sectional curvature
geometry and actual radial frame input from (16.1).
The radial curvature matrix is proved from the actual curvature tensor;
all solutions of the genuine matrix ODE are the claimed density model. -/
theorem geometric_constant_curvature_density {d : ℕ} {U : Opens (Euclidean d)} [Nonempty ↥U]
    (g : Metric U) (κ : ℝ) (hK : constantSectional g κ)
    {I : Set ℝ} (J : JacobiMatrix I n) (hI : IsOpen I) (hc : IsPreconnected I) (h0 : 0∈I)
    (p : I→U) (T : (s : I)→Tangent (Euclidean d) (p s))
    (E : (s : I)→Fin n→Tangent (Euclidean d) (p s))
    (hT : ∀ s, g.bilinear (p s) (T s) (T s)=1)
    (hN : ∀ s i, g.bilinear (p s) (E s i) (T s)=0)
    (hE : ∀ s i j, g.bilinear (p s) (E s i) (E s j)=if i=j then 1 else 0)
    (hR : ∀ s : I, J.R s=fun i j => curvature4 g (p s) (E s j) (T s) (T s) (E s i))
    {t : ℝ} (ht : t∈I) :
    J.A t=modelScale κ t • (1:Mat n) ∧ density J t=(modelScale κ t)^n := by
  apply constant_curvature_density κ J hI hc h0 ?_ ht
  intro s hs
  let x : I := ⟨s,hs⟩
  exact (hR x).trans (geometric_radial_matrix g κ hK (p x) (T x) (E x) (hT x) (hN x) (hE x))

end
end MathLibrary.DifferentialGeometry.ConstantCurvatureDensity

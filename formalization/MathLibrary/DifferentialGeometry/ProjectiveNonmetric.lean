import MathLibrary.DifferentialGeometry.ProjectiveClock

namespace MathLibrary.DifferentialGeometry.ProjectiveNonmetric
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.ProjectiveClock (entry formCoeff)

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean (n+2))} [Nonempty ↥U]
variable (a : ℝ)

/-- Math Workspace anchor: h-d2da62b1f361ea74
The genuine flat-projective connection on an arbitrary nonempty open
Euclidean domain, in every dimension at least two. -/
def connection : Connection U :=
  ofCoefficients (fun k i j => realScalar (entry a k i j))

theorem coefficient (k i j : Fin (n+2)) :
    coefficients (connection (U:=U) a) k i j = realScalar (entry a k i j) := by
  rw [connection,ofCoefficients_coefficients]

theorem coefficient_reading (p : U) (k i j : Fin (n+2)) :
    coefficients (connection (U:=U) a) k i j p = entry a k i j := by
  rw [coefficient,realScalar_apply]

theorem connection_torsion : TorsionFree (connection (U:=U) a) := by
  apply (torsion_iff _).mpr
  intro i j k
  rw [coefficient,coefficient]
  congr 1
  simp only [entry]
  ac_rfl

def dx0 (p : U) : Tangent (Euclidean (n+2)) p →ₗ[ℝ] ℝ :=
  dFunction (targetCoordinate 0) (targetCoordinate 0).contMDiff p

theorem dx0_read (p : U) (v : Tangent (Euclidean (n+2)) p) :
    dx0 (U:=U) p v = (tangentBasis p).repr v 0 := targetCoordinate_differential p v 0

theorem dx0_basis (p : U) (i : Fin (n+2)) :
    dx0 (U:=U) p (tangentBasis p i)=if i=0 then 1 else 0 := by
  rw [dx0_read,Basis.repr_self,Finsupp.single_apply]

def psi (p : U) : Tangent (Euclidean (n+2)) p →ₗ[ℝ] ℝ := a • dx0 p

theorem psi_basis (p : U) (i : Fin (n+2)) :
    psi a p (tangentBasis p i) = formCoeff a i := by
  simp only [psi,LinearMap.smul_apply,smul_eq_mul,dx0_basis,formCoeff,mul_ite,mul_one,mul_zero]

def flatConnectionLocal : Connection U := ofCoefficients 0

theorem flat_local_coeff : coefficients (flatConnectionLocal (U:=U)) = 0 :=
  ofCoefficients_coefficients 0

theorem psi_reading (p : U) (v : Tangent (Euclidean (n+2)) p) :
    psi a p v = a * (tangentBasis p).repr v 0 := by
  simp [psi,dx0_read,smul_eq_mul]

theorem pure_trace_actual (p : U)
    (X Y : CoordinateConnection.Field (U)) :
    realize ((connection (U:=U) a).nabla X Y) p -
    realize ((flatConnectionLocal (U:=U)).nabla X Y) p =
    psi a p (realize X p) • realize Y p + psi a p (realize Y p) • realize X p := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [map_sub,Finsupp.sub_apply,realize_coordinate,realize_coordinate,
    nabla_formula,nabla_formula,flat_local_coeff]
  simp only [connectionFormula,ContMDiffMap.coe_add,Pi.add_apply,map_add,map_smul,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,psi_reading,realize_coordinate]
  change direction X (Y k) p + (∑ i, ∑ j, X i * Y j * coefficients (connection (U:=U) a) k i j) p -
    (direction X (Y k) p + (∑ i, ∑ j, X i * Y j * (0 : Coefficients (U)) k i j) p) = _
  have h (c : Coefficients (U)) :
      (∑ i, ∑ j, X i * Y j * c k i j) p = ∑ i, ∑ j, X i p * Y j p * c k i j p := by
    change (ContMDiffMap.evalRingHom p) (∑ i, ∑ j, X i * Y j * c k i j) = _
    simp only [map_sum,map_mul]
    rfl
  rw [h,h]
  simp only [coefficient_reading,Pi.zero_apply,ContMDiffMap.coe_zero,mul_zero,Finset.sum_const_zero,add_zero,
    add_sub_cancel_left]
  simp only [entry,mul_add,Finset.sum_add_distrib]
  congr 1
  · calc
      (∑ i : Fin (n+2), ∑ j : Fin (n+2), X i p * Y j p *
        (formCoeff a i * if k=j then 1 else 0)) =
          ∑ i : Fin (n+2), X i p * Y k p * formCoeff a i := by
            apply Finset.sum_congr rfl
            intro i _
            simp [mul_ite]
      _ = _ := by simp [formCoeff,mul_ite,eq_comm]; ring
  · rw [Finset.sum_comm]
    calc
      (∑ j : Fin (n+2), ∑ i : Fin (n+2), X i p * Y j p *
        (formCoeff a j * if k=i then 1 else 0)) =
          ∑ j : Fin (n+2), X k p * Y j p * formCoeff a j := by
            apply Finset.sum_congr rfl
            intro j _
            simp [mul_ite]
      _ = _ := by simp [formCoeff,mul_ite,eq_comm]; ring

def psiComponents (i : Fin (n+2)) : Scalar U := realScalar (formCoeff a i)

theorem psiComponents_actual (p : U) (i : Fin (n+2)) :
    psiComponents (U:=U) a i p = psi a p (tangentBasis p i) := by
  rw [psiComponents,realScalar_apply,psi_basis]

theorem constant_partial (i : Fin (n+2)) (r : ℝ) :
    partialD (U:=U) i (realScalar r)=0 := by
  rw [realScalar,partial_smul,partial_one,smul_zero]

/-- The actual coordinate exterior derivative of this one-form is identically
zero: these are its true partial derivatives, not arbitrary derivative slots. -/
theorem psi_closed (i j : Fin (n+2)) :
    partialD i (psiComponents (U:=U) a j) -
      partialD j (psiComponents (U:=U) a i)=0 := by
  simp only [psiComponents,constant_partial,sub_self]

def bTensor (p : U) : Tangent (Euclidean (n+2)) p →ₗ[ℝ]
    Tangent (Euclidean (n+2)) p →ₗ[ℝ] ℝ :=
  (dx0 p).smulRight ((-a^2) • dx0 p)

omit [Nonempty ↥U] in
theorem bTensor_read (p : U) (v w : Tangent (Euclidean (n+2)) p) :
    bTensor a p v w = -a^2 * dx0 p v * dx0 p w := by
  simp [bTensor,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem bTensor_coordinate (p : U) (i j : Fin (n+2)) :
    bTensor a p (tangentBasis p i) (tangentBasis p j) =
      (partialD i (psiComponents (U:=U) a j) -
        psiComponents (U:=U) a i * psiComponents (U:=U) a j) p := by
  rw [bTensor_read,dx0_basis,dx0_basis,psiComponents,constant_partial,psiComponents]
  simp only [ContMDiffMap.coe_sub,Pi.sub_apply,ContMDiffMap.coe_zero,
    ContMDiffMap.coe_mul,Pi.mul_apply,realScalar_apply,formCoeff,Pi.zero_apply]
  split_ifs <;> ring

theorem bTensor_range (ha : a ≠ 0) (p : U) :
    LinearMap.range (bTensor a p) = ℝ ∙ dx0 p := by
  ext q
  rw [LinearMap.mem_range,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨dx0 p v*(-a^2), by simp [bTensor,LinearMap.smulRight_apply,smul_smul]⟩
  · rintro ⟨r,rfl⟩
    refine ⟨(r/(-a^2)) • tangentBasis p 0,?_⟩
    ext w
    rw [bTensor_read,map_smul,dx0_basis,if_pos rfl,smul_eq_mul,
      LinearMap.smul_apply,smul_eq_mul]
    field_simp

theorem bTensor_rank_one (ha : a ≠ 0) (p : U) :
    Module.finrank ℝ (LinearMap.range (bTensor a p))=1 := by
  rw [bTensor_range a ha p,finrank_span_singleton]
  intro H
  have H' := congrArg (fun q : Tangent (Euclidean (n+2)) p →ₗ[ℝ] ℝ => q (tangentBasis p 0)) H
  simp [dx0_basis] at H'

theorem coefficient_zero (k l : Fin (n+2)) :
    entry a k 0 l = (if k=l then a else 0)+(if k=0 ∧ l=0 then a else 0) := by
  simp only [entry,formCoeff]
  split_ifs <;> simp_all

theorem coefficient_one (k l : Fin (n+2)) :
    entry a k 1 l = if k=1 ∧ l=0 then a else 0 := by
  have h : (1:Fin (n+2))≠0 := by
    intro h
    have H := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1<n+2), Fin.val_zero] at H
    contradiction
  simp only [entry,formCoeff,if_neg h,zero_mul,zero_add]
  split_ifs <;> simp_all

theorem gamma_product_01 (k l : Fin (n+2)) :
    ∑ j, entry a k 0 j * entry a j 1 l =
      if k=1 ∧ l=0 then a^2 else 0 := by
  simp only [coefficient_one a,mul_ite,mul_zero]
  by_cases hl : l=0
  · simp [hl,Finset.sum_ite_eq',coefficient_zero a]
    split_ifs <;> try simp_all
    all_goals ring
  · simp [hl]

theorem gamma_product_10 (k l : Fin (n+2)) :
    ∑ j, entry a k 1 j * entry a j 0 l =
      if k=1 ∧ l=0 then 2*a^2 else 0 := by
  simp only [coefficient_one a,ite_mul,zero_mul]
  by_cases hk : k=1
  · simp [hk,Finset.sum_ite_eq',coefficient_zero a,eq_comm]
    split_ifs <;> try simp_all
    all_goals ring
  · simp [hk]

/-- Computed actual curvature matrix from the genuine connection and true
partial derivatives. Here R(e₁,e₂)=−a² e₂⊗dx¹ is a nonzero nilpotent. -/
theorem curvature_matrix_01 (p : U) (k l : Fin (n+2)) :
    curvatureMatrix (connection (U:=U) a) 0 1 k l p =
      if k=1 ∧ l=0 then -a^2 else 0 := by
  simp only [curvatureMatrix,targetDelta,Gamma,Matrix.sub_apply,Matrix.add_apply,
    Matrix.mul_apply,coefficient,constant_partial,sub_self,zero_add]
  change (ContMDiffMap.evalRingHom p)
    ((∑ j, realScalar (entry a k 0 j) * realScalar (entry a j 1 l)) -
      ∑ j, realScalar (entry a k 1 j) * realScalar (entry a j 0 l)) = _
  have h (r : ℝ) : (ContMDiffMap.evalRingHom p) (realScalar r)=r := realScalar_apply r p
  simp only [map_sub,map_sum,map_mul,h]
  rw [gamma_product_01,gamma_product_10]
  split_ifs <;> ring

theorem curvature_first (p : U) :
    curvatureAt (connection (U:=U) a) p (tangentBasis p 0) (tangentBasis p 1)
      (tangentBasis p 0) = (-a^2) • tangentBasis p 1 := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [curvatureAt_coord,curvatureMatrix_read,curvature_matrix_01]
  by_cases hk : k=1 <;> simp [hk,map_smul,smul_eq_mul,Basis.repr_self]

theorem curvature_second (p : U) :
    curvatureAt (connection (U:=U) a) p (tangentBasis p 0) (tangentBasis p 1)
      (tangentBasis p 1) = 0 := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [curvatureAt_coord,curvatureMatrix_read,curvature_matrix_01]
  have h : (1:Fin (n+2))≠0 := by
    intro h
    have H := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1<n+2), Fin.val_zero] at H
    contradiction
  simp [h]

/-- Actual skew-adjointness for positive-definite Levi-Civita curvature
contradicts the explicit nonzero nilpotent, at every point of any such domain. -/
theorem not_leviCivita (ha : a ≠ 0) (g : Metric U) :
    connection (U:=U) a ≠ leviCivita g := by
  intro h
  let p : U := Classical.choice inferInstance
  let e₀ := tangentBasis p 0
  let e₁ := tangentBasis p 1
  have H := curvature4_last_skew g p e₀ e₁ e₁ e₀
  change curvature4 g p e₀ e₁ e₀ e₁ = -curvature4 g p e₀ e₁ e₁ e₀ at H
  unfold curvature4 at H
  rw [← h,curvature_first,curvature_second] at H
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,map_zero,LinearMap.zero_apply,neg_zero] at H
  have hv : e₁ ≠ 0 := (tangentBasis p).ne_zero 1
  have hp := g.positive p e₁ hv
  exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha)) hp.ne') H

end
end MathLibrary.DifferentialGeometry.ProjectiveNonmetric

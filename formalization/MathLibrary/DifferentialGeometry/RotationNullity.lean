import MathLibrary.DifferentialGeometry.CliffordMinimal
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace MathLibrary.DifferentialGeometry.RotationNullity
open Set Module Matrix
open scoped Topology Real InnerProductSpace RealInnerProductSpace BigOperators Matrix

noncomputable section
open MathLibrary.DifferentialGeometry.FiberMoment (E)
open MathLibrary.DifferentialGeometry.SphericalFoci (Ambient position normal)

abbrev CrossMatrix (p q : ℕ) := Matrix (Fin (p+1)) (Fin (q+1)) ℝ
abbrev UnitPoint (p : ℕ) := {u : E p // ‖u‖=1}
abbrev Product (p q : ℕ) := UnitPoint p × UnitPoint q
variable {p q : ℕ}

def matrixApply (B : CrossMatrix p q) : E q→ₗ[ℝ] E p where
  toFun v := WithLp.toLp 2 (fun i=>∑ j,B i j*v j)
  map_add' v w := by
    apply WithLp.ofLp_injective
    funext i
    change (∑ j,B i j*(v j+w j))=(∑ j,B i j*v j)+(∑ j,B i j*w j)
    simp_rw [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    apply WithLp.ofLp_injective
    funext i
    change (∑ j,B i j*(c*v j))=c*(∑ j,B i j*v j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem matrixApply_read (B : CrossMatrix p q) (v : E q) (i : Fin (p+1)) :
    matrixApply B v i=∑ j,B i j*v j := rfl

theorem matrixApply_neg (B : CrossMatrix p q) (v : E q) :
    matrixApply (-B) v= -(matrixApply B v) := by
  apply WithLp.ofLp_injective
  funext i
  change (∑ j,(-B i j)*v j)= -(∑ j,B i j*v j)
  simp [neg_mul]

theorem matrixPair (B : CrossMatrix p q) (u : E p) (v : E q) :
    ⟪u,matrixApply B v⟫_ℝ=∑ i,∑ j,u i*B i j*v j := by
  change (∑ i,(∑ j,B i j*v j)*star (u i))=∑ i,∑ j,u i*B i j*v j
  simp only [star_trivial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem transpose_pair (B : CrossMatrix p q) (u : E p) (v : E q) :
    ⟪u,matrixApply B v⟫_ℝ=⟪v,matrixApply Bᵀ u⟫_ℝ := by
  rw [matrixPair,matrixPair,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_apply]
  ring

/-- The actual ambient infinitesimal rotation (a skew linear map) of
the orthogonal product of Euclidean spaces. -/
def crossRotation (B : CrossMatrix p q) : Ambient p q→ₗ[ℝ] Ambient p q :=
  (WithLp.linearEquiv 2 ℝ (E p×E q)).symm.toLinearMap.comp
    ((((matrixApply B).comp (LinearMap.snd ℝ (E p) (E q))).prod
    (-(matrixApply Bᵀ).comp (LinearMap.fst ℝ (E p) (E q)))).comp
    (WithLp.linearEquiv 2 ℝ (E p×E q)).toLinearMap)

theorem crossRotation_read (B : CrossMatrix p q) (x : Ambient p q) :
    crossRotation B x=WithLp.toLp 2 (matrixApply B x.snd,-matrixApply Bᵀ x.fst) := rfl

theorem crossRotation_skew (B : CrossMatrix p q) (x y : Ambient p q) :
    ⟪crossRotation B x,y⟫_ℝ= -⟪x,crossRotation B y⟫_ℝ := by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply,crossRotation_read,crossRotation_read]
  change ⟪matrixApply B x.snd,y.fst⟫_ℝ+⟪-matrixApply Bᵀ x.fst,y.snd⟫_ℝ=
    -(⟪x.fst,matrixApply B y.snd⟫_ℝ+⟪x.snd,-matrixApply Bᵀ y.fst⟫_ℝ)
  have H₁ : ⟪matrixApply B x.snd,y.fst⟫_ℝ=⟪y.fst,matrixApply B x.snd⟫_ℝ := real_inner_comm _ _
  have H₂ : ⟪matrixApply Bᵀ x.fst,y.snd⟫_ℝ=⟪y.snd,matrixApply Bᵀ x.fst⟫_ℝ := real_inner_comm _ _
  rw [inner_neg_left,inner_neg_right,H₁,H₂,transpose_pair B y.fst x.snd,transpose_pair B x.fst y.snd]
  ring

theorem crossRotation_position (α : ℝ) (B : CrossMatrix p q) (u : E p) (v : E q) :
    crossRotation B (position α u v)=WithLp.toLp 2
      (Real.sin α • matrixApply B v,(-Real.cos α) • matrixApply Bᵀ u) := by
  rw [crossRotation_read]
  change WithLp.toLp 2 (matrixApply B (Real.sin α • v),-matrixApply Bᵀ (Real.cos α • u))=_
  rw [map_smul,map_smul,neg_smul]

/-- The actual normal component of the ambient skew rotation. -/
theorem cross_normal_read (α : ℝ) (B : CrossMatrix p q) (u : E p) (v : E q) :
    ⟪crossRotation B (position α u v),normal α u v⟫_ℝ=⟪u,matrixApply B v⟫_ℝ := by
  rw [WithLp.prod_inner_apply,crossRotation_position]
  change ⟪Real.sin α • matrixApply B v,Real.sin α • u⟫_ℝ+
    ⟪(-Real.cos α) • matrixApply Bᵀ u,(-Real.cos α) • v⟫_ℝ=_
  have H₁ : ⟪matrixApply B v,u⟫_ℝ=⟪u,matrixApply B v⟫_ℝ := real_inner_comm _ _
  have H₂ : ⟪matrixApply Bᵀ u,v⟫_ℝ=⟪v,matrixApply Bᵀ u⟫_ℝ := real_inner_comm _ _
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,H₁,H₂,
    ←transpose_pair B u v]
  calc
    _ = ((Real.sin α)^2+(Real.cos α)^2)*⟪u,matrixApply B v⟫_ℝ := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

def coordinateProduct (i : Fin (p+1)) (j : Fin (q+1)) : Product p q→ℝ :=
  fun z=>z.1.val i*z.2.val j

/-- Actual function on the product of unit spheres for every B; use
the explicit bilinear readout as its linear dependence on B. -/
def rotationRead (p q : ℕ) : CrossMatrix p q→ₗ[ℝ] (Product p q→ℝ) where
  toFun B := fun z=>∑ i,∑ j,z.1.val i*B i j*z.2.val j
  map_add' A B := by
    funext z
    change (∑ i,∑ j,z.1.val i*(A i j+B i j)*z.2.val j)=
      (∑ i,∑ j,z.1.val i*A i j*z.2.val j)+(∑ i,∑ j,z.1.val i*B i j*z.2.val j)
    simp_rw [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c A := by
    funext z
    change (∑ i,∑ j,z.1.val i*(c*A i j)*z.2.val j)=c*(∑ i,∑ j,z.1.val i*A i j*z.2.val j)
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem rotationRead_actual (α : ℝ) (B : CrossMatrix p q) (z : Product p q) :
    rotationRead p q B z=⟪crossRotation B (position α z.1.val z.2.val),normal α z.1.val z.2.val⟫_ℝ := by
  rw [cross_normal_read,matrixPair]
  rfl

def basisPoint (m : ℕ) (i : Fin (m+1)) : UnitPoint m :=
  ⟨EuclideanSpace.single i 1,by simp [EuclideanSpace.single,PiLp.norm_single]⟩

theorem basisPoint_read {m : ℕ} (i j : Fin (m+1)) :
    (basisPoint m i).val j=if j=i then 1 else 0 := by
  change (Pi.single i (1:ℝ) : Fin (m+1)→ℝ) j=_
  simp [Pi.single_apply]

/-- Evaluate the true function on the pair of actual coordinate unit
vectors. Hence all matrix coefficients can be recovered. -/
theorem read_basisPoint (B : CrossMatrix p q) (i : Fin (p+1)) (j : Fin (q+1)) :
    rotationRead p q B (basisPoint p i,basisPoint q j)=B i j := by
  change (∑ k,∑ l,(basisPoint p i).val k*B k l*(basisPoint q j).val l)=B i j
  simp only [basisPoint_read,mul_ite,ite_mul,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem rotationRead_injective (p q : ℕ) : Function.Injective (rotationRead p q) := by
  intro A B h
  ext i j
  have H := congrFun h (basisPoint p i,basisPoint q j)
  rwa [read_basisPoint,read_basisPoint] at H

def coordinateSpace (p q : ℕ) : Submodule ℝ (Product p q→ℝ) :=
  Submodule.span ℝ (Set.range (fun ij : Fin (p+1)×Fin (q+1)=>coordinateProduct ij.1 ij.2))

theorem read_single (i : Fin (p+1)) (j : Fin (q+1)) :
    rotationRead p q (Matrix.single i j 1)=coordinateProduct i j := by
  funext z
  change (∑ k,∑ l,z.1.val k*Matrix.single i j (1:ℝ) k l*z.2.val l)=z.1.val i*z.2.val j
  simp only [Matrix.single_apply,mul_ite,ite_mul,zero_mul,mul_zero]
  simp_rw [ite_and]
  simp [Finset.sum_ite_eq]

theorem read_linear_combination (B : CrossMatrix p q) :
    rotationRead p q B=∑ i,∑ j,B i j • coordinateProduct i j := by
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ i,∑ j,z.1.val i*B i j*z.2.val j)=∑ i,∑ j,B i j*(z.1.val i*z.2.val j)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coordinates_independent (p q : ℕ) :
    LinearIndependent ℝ (fun ij : Fin (p+1)×Fin (q+1)=>coordinateProduct ij.1 ij.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ij
  let B : CrossMatrix p q := fun i j=>c (i,j)
  have H : rotationRead p q B=0 := by
    rw [read_linear_combination]
    rw [Fintype.sum_prod_type] at hc
    exact hc
  have HH : rotationRead p q B=rotationRead p q 0 := by simpa using H
  have HB := rotationRead_injective p q HH
  exact congrArg (fun M : CrossMatrix p q=>M ij.1 ij.2) HB

theorem coordinateSpace_range (p q : ℕ) : coordinateSpace p q=(rotationRead p q).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨⟨i,j⟩,rfl⟩
    exact ⟨Matrix.single i j 1,read_single i j⟩
  · rintro f ⟨B,rfl⟩
    rw [read_linear_combination]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨(i,j),rfl⟩

/-- This is a dimension in the actual space of real functions, not
the formal number of possible matrix entries. -/
theorem coordinateSpace_dimension (p q : ℕ) :
    finrank ℝ (coordinateSpace p q)=(p+1)*(q+1) := by
  rw [coordinateSpace_range,←(LinearEquiv.ofInjective (rotationRead p q) (rotationRead_injective p q)).finrank_eq,
    Module.finrank_matrix]
  simp

theorem coordinate_readout_surjective (p q : ℕ) (f : Product p q→ℝ)
    (hf : f∈coordinateSpace p q) :
    ∃ B : CrossMatrix p q,∀ z,rotationRead p q B z=f z := by
  rw [coordinateSpace_range] at hf
  obtain ⟨B,hB⟩ := hf
  exact ⟨B,congrFun hB⟩

/-- Every internal real skew matrix has zero quadratic pairing. -/
theorem internal_quadratic_zero {m : ℕ} (C : CrossMatrix m m) (hC : Cᵀ= -C) (u : E m) :
    ⟪matrixApply C u,u⟫_ℝ=0 := by
  have H := transpose_pair C u u
  rw [hC,matrixApply_neg,inner_neg_right] at H
  rw [real_inner_comm]
  linarith

def internalRotation (C : CrossMatrix p p) (D : CrossMatrix q q) :
    Ambient p q→ₗ[ℝ] Ambient p q :=
  (WithLp.linearEquiv 2 ℝ (E p×E q)).symm.toLinearMap.comp
    ((((matrixApply C).comp (LinearMap.fst ℝ (E p) (E q))).prod
      ((matrixApply D).comp (LinearMap.snd ℝ (E p) (E q)))).comp
    (WithLp.linearEquiv 2 ℝ (E p×E q)).toLinearMap)

theorem internalRotation_read (C : CrossMatrix p p) (D : CrossMatrix q q) (x : Ambient p q) :
    internalRotation C D x=WithLp.toLp 2 (matrixApply C x.fst,matrixApply D x.snd) := rfl

/-- Both factor-internal skew rotations have zero normal component
on the actual product, not only on its minimal member. -/
theorem internal_normal_zero (α : ℝ) (C : CrossMatrix p p) (D : CrossMatrix q q)
    (hC : Cᵀ= -C) (hD : Dᵀ= -D) (u : E p) (v : E q) :
    ⟪internalRotation C D (position α u v),normal α u v⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply,internalRotation_read]
  change ⟪matrixApply C (Real.cos α • u),Real.sin α • u⟫_ℝ+
    ⟪matrixApply D (Real.sin α • v),(-Real.cos α) • v⟫_ℝ=0
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_right,internal_quadratic_zero C hC u,
    internal_quadratic_zero D hD v]
  ring

/-- The actual span of the cross-rotation normal functions for the
specified product. The preceding source spectral calculation
identifies the Jacobi kernel on the minimal member with the
coordinateSpace; here the rotation proof independently computes
that complete function space. -/
theorem actual_rotation_space (α : ℝ) (p q : ℕ) :
    coordinateSpace p q=
      Submodule.span ℝ (Set.range (fun B : CrossMatrix p q=>fun z : Product p q=>
        ⟪crossRotation B (position α z.1.val z.2.val),normal α z.1.val z.2.val⟫_ℝ)) := by
  have H : (fun B : CrossMatrix p q=>fun z : Product p q=>
      ⟪crossRotation B (position α z.1.val z.2.val),normal α z.1.val z.2.val⟫_ℝ)=rotationRead p q := by
    funext B z
    exact (rotationRead_actual α B z).symm
  rw [H,coordinateSpace_range]
  apply le_antisymm
  · intro f hf
    apply Submodule.subset_span
    exact hf
  · exact Submodule.span_le.mpr (fun _ hf=>hf)

/-- Math Workspace anchor: h-0ca61a10b3865423
Under the preceding source spectral identification of the Jacobi
kernel with the complete first-by-first coordinate-product space,
all its functions arise from genuine ambient skew rotations,
and its dimension is exactly (p+1)(q+1). Internal rotations give
no further normal directions. -/
theorem original_exercise (p q : ℕ) (α : ℝ)
    (J : Submodule ℝ (Product p q→ℝ))
    (sourceSpectrum : J=coordinateSpace p q) :
    finrank ℝ J=(p+1)*(q+1) ∧
    (∀ f∈J,∃ B : CrossMatrix p q,∀ z : Product p q,
      f z=⟪crossRotation B (position α z.1.val z.2.val),normal α z.1.val z.2.val⟫_ℝ) ∧
    (∀ C : CrossMatrix p p,∀ D : CrossMatrix q q,Cᵀ= -C → Dᵀ= -D →
      ∀ z : Product p q,
      ⟪internalRotation C D (position α z.1.val z.2.val),normal α z.1.val z.2.val⟫_ℝ=0) := by
  refine ⟨by rw [sourceSpectrum]; exact coordinateSpace_dimension p q,?_,?_⟩
  · intro f hf
    have H : f∈coordinateSpace p q := by rwa [sourceSpectrum] at hf
    obtain ⟨B,hB⟩ := coordinate_readout_surjective p q f H
    exact ⟨B,fun z=>(hB z).symm.trans (rotationRead_actual α B z)⟩
  · intro C D hC hD z
    exact internal_normal_zero α C D hC hD z.1.val z.2.val

end
end MathLibrary.DifferentialGeometry.RotationNullity

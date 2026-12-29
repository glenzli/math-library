import MathLibrary.OpticalCoherence.GramGluing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.ColumnRowPartitioned

open Matrix Complex Set
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {S U V : Type*} [Fintype S] [Fintype U] [Fintype V]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def glueLeftIndex : S⊕U → S⊕(U⊕V)
  | .inl i => .inl i
  | .inr j => .inr (.inl j)

def glueRightIndex : S⊕V → S⊕(U⊕V)
  | .inl i => .inl i
  | .inr j => .inr (.inr j)

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
def glueVectorFamily (s:S→E) (t:S→F) (u:U→E) (v:V→F) (h:gram s=gram t) : S⊕(U⊕V) → WithLp 2 (E×F) :=
  Sum.elim (glueLeft ∘ s)
    (Sum.elim (glueLeft ∘ u) (glueRight (LinearMap.range (gramCoeffMap t))
      (LinearMap.range (gramCoeffMap s)) (gramCommonIso s t h) ∘ v))

omit [Fintype U] [Fintype V] [FiniteDimensional ℂ F] in
/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem glue_vector_family_left (s:S→E) (t:S→F) (u:U→E) (v:V→F) (h:gram s=gram t) :
    ∀ i j:S⊕U,
      (gram (glueVectorFamily s t u v h)) (glueLeftIndex (V:=V) i) (glueLeftIndex (V:=V) j) =
        gram (Sum.elim s u) i j := by
  intro i j
  have he (i:S⊕U) : glueVectorFamily s t u v h (glueLeftIndex (V:=V) i) =
      glueLeft (F:=F) (Sum.elim s u i) := by cases i <;> rfl
  simp only [gram_apply,he,glue_left_inner]

omit [Fintype U] [Fintype V] in
/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem glue_vector_family_right (s:S→E) (t:S→F) (u:U→E) (v:V→F) (h:gram s=gram t) :
    ∀ i j:S⊕V,
      (gram (glueVectorFamily s t u v h)) (glueRightIndex (U:=U) i) (glueRightIndex (U:=U) j) =
        gram (Sum.elim t v) i j := by
  intro i j
  have he (i:S⊕V) : glueVectorFamily s t u v h (glueRightIndex (U:=U) i) =
      glueRight (LinearMap.range (gramCoeffMap t)) (LinearMap.range (gramCoeffMap s))
        (gramCommonIso s t h) (Sum.elim t v i) := by
    cases i with
    | inl k => exact (gram_glue_common_vector s t h k).symm
    | inr k => rfl
  simp only [gram_apply,he,glue_right_inner]

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem glue_actual_gram_matrices (s:S→E) (t:S→F) (u:U→E) (v:V→F) (h:gram s=gram t) :
    ∃ R : Matrix (S⊕(U⊕V)) (S⊕(U⊕V)) ℂ, R.PosSemidef ∧
      R.submatrix (glueLeftIndex (V:=V)) glueLeftIndex = gram (Sum.elim s u) ∧
      R.submatrix (glueRightIndex (U:=U)) glueRightIndex = gram (Sum.elim t v) := by
  refine ⟨gram (glueVectorFamily s t u v h),gram_posSemidef _,?_,?_⟩
  · ext i j
    exact glue_vector_family_left s t u v h i j
  · ext i j
    exact glue_vector_family_right s t u v h i j

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
def gramFactorVectors {ι : Type*} [Fintype ι] (B:Matrix ι ι ℂ) (i:ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun k=>conj (B i k))

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem gram_factor_vectors {ι:Type*} [Fintype ι] (B:Matrix ι ι ℂ) :
    gram (gramFactorVectors B)=B*Bᴴ := by
  ext i j
  rw [gram_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply]
  simp [gramFactorVectors,dotProduct,Pi.star_apply,Matrix.conjTranspose_apply,mul_comm]

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem glue_psd_common_block (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hl:(Matrix.fromBlocks A B Bᴴ D).PosSemidef) (hr:(Matrix.fromBlocks A C Cᴴ E').PosSemidef) :
    ∃ R : Matrix (S⊕(U⊕V)) (S⊕(U⊕V)) ℂ, R.PosSemidef ∧
      R.submatrix (glueLeftIndex (V:=V)) glueLeftIndex = Matrix.fromBlocks A B Bᴴ D ∧
      R.submatrix (glueRightIndex (U:=U)) glueRightIndex = Matrix.fromBlocks A C Cᴴ E' := by
  haveI : DecidableEq (S⊕U) := Classical.decEq _
  haveI : DecidableEq (S⊕V) := Classical.decEq _
  obtain ⟨BL,hBL⟩ := positive_factor _ hl
  obtain ⟨BR,hBR⟩ := positive_factor _ hr
  let left:=gramFactorVectors BL
  let right:=gramFactorVectors BR
  have hLeft : gram left = Matrix.fromBlocks A B Bᴴ D := (gram_factor_vectors BL).trans hBL.symm
  have hRight : gram right = Matrix.fromBlocks A C Cᴴ E' := (gram_factor_vectors BR).trans hBR.symm
  let s:S→EuclideanSpace ℂ (S⊕U) := left ∘ Sum.inl
  let t:S→EuclideanSpace ℂ (S⊕V) := right ∘ Sum.inl
  let u:U→EuclideanSpace ℂ (S⊕U) := left ∘ Sum.inr
  let v:V→EuclideanSpace ℂ (S⊕V) := right ∘ Sum.inr
  have hCommon : gram s=gram t := by
    ext i j
    change (gram left) (Sum.inl i) (Sum.inl j)=(gram right) (Sum.inl i) (Sum.inl j)
    rw [hLeft,hRight]
    rfl
  obtain ⟨R,hR,hRL,hRR⟩ := glue_actual_gram_matrices s t u v hCommon
  have hl' : Sum.elim s u=left := by funext i;cases i <;> rfl
  have hr' : Sum.elim t v=right := by funext i;cases i <;> rfl
  rw [hl',hLeft] at hRL
  rw [hr',hRight] at hRR
  exact ⟨R,hR,hRL,hRR⟩

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
def threeBlockMatrix (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ) (F':Matrix U V ℂ) :
    Matrix (S⊕(U⊕V)) (S⊕(U⊕V)) ℂ :=
  Matrix.fromBlocks A (Matrix.fromCols B C) (Matrix.fromCols B C)ᴴ (Matrix.fromBlocks D F' F'ᴴ E')

/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem glue_psd_three_block (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hl:(Matrix.fromBlocks A B Bᴴ D).PosSemidef) (hr:(Matrix.fromBlocks A C Cᴴ E').PosSemidef) :
    ∃ F':Matrix U V ℂ,(threeBlockMatrix A B C D E' F').PosSemidef := by
  obtain ⟨R,hR,hRL,hRR⟩ := glue_psd_common_block A B C D E' hl hr
  let F':Matrix U V ℂ := fun u v=> R (Sum.inr (Sum.inl u)) (Sum.inr (Sum.inr v))
  refine ⟨F',?_⟩
  have hleft (i j:S⊕U) :
      R (glueLeftIndex (V:=V) i) (glueLeftIndex (V:=V) j) = Matrix.fromBlocks A B Bᴴ D i j :=
    congrFun (congrFun hRL i) j
  have hright (i j:S⊕V) :
      R (glueRightIndex (U:=U) i) (glueRightIndex (U:=U) j) = Matrix.fromBlocks A C Cᴴ E' i j :=
    congrFun (congrFun hRR i) j
  have hEq : R=threeBlockMatrix A B C D E' F' := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact hleft (Sum.inl i) (Sum.inl j)
    · rcases j with j|j
      · exact hleft (Sum.inl i) (Sum.inr j)
      · exact hright (Sum.inl i) (Sum.inr j)
    · rcases i with i|i
      · exact hleft (Sum.inr i) (Sum.inl j)
      · exact hright (Sum.inr i) (Sum.inl j)
    · rcases i with i|i <;> rcases j with j|j
      · exact hleft (Sum.inr i) (Sum.inr j)
      · rfl
      · change R (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) =
          star (R (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i)))
        exact (congrFun (congrFun hR.isHermitian.eq (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inl j))).symm
      · exact hright (Sum.inr i) (Sum.inr j)
  exact hEq ▸ hR


/-- Math Workspace anchor: h-23c5606972848e2f。实际有限 Gram 拼接与奇异块。 -/
theorem glue_psd_disjoint (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hD:D.PosSemidef) (hE:E'.PosSemidef) :
    (Matrix.fromBlocks D 0 0 E').PosSemidef := by
  haveI : DecidableEq U := Classical.decEq _
  haveI : DecidableEq V := Classical.decEq _
  obtain ⟨BL,hBL⟩ := positive_factor D hD
  obtain ⟨BR,hBR⟩ := positive_factor E' hE
  let left := gramFactorVectors BL
  let right := gramFactorVectors BR
  have hLeft : gram left=D := (gram_factor_vectors BL).trans hBL.symm
  have hRight : gram right=E' := (gram_factor_vectors BR).trans hBR.symm
  let w:U⊕V→WithLp 2 (EuclideanSpace ℂ U × EuclideanSpace ℂ V) :=
    Sum.elim (fun i=>WithLp.toLp 2 (left i,0)) (fun j=>WithLp.toLp 2 (0,right j))
  have he : gram w=Matrix.fromBlocks D 0 0 E' := by
    ext i j
    cases i <;> cases j
    · simpa [w,gram_apply,WithLp.prod_inner_apply] using congrFun (congrFun hLeft _) _
    · simp [w,gram_apply,WithLp.prod_inner_apply]
    · simp [w,gram_apply,WithLp.prod_inner_apply]
    · simpa [w,gram_apply,WithLp.prod_inner_apply] using congrFun (congrFun hRight _) _
  exact he ▸ gram_posSemidef w

/-- Math Workspace anchor: h-4ed50a92431129ad。实际有限 Gram 拼接与奇异块。 -/
def singularCompletion (f:ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,1,1/2,Complex.I/2;1,1,1/2,Complex.I/2;
    1/2,1/2,1,f;-Complex.I/2,-Complex.I/2,conj f,1]

/-- Math Workspace anchor: h-4ed50a92431129ad。实际有限 Gram 拼接与奇异块。 -/
def singularGramVectors : Fin 4 → EuclideanSpace ℂ (Fin 3) :=
  ![WithLp.toLp 2 ![(1:ℂ),0,0],
    WithLp.toLp 2 ![(1:ℂ),0,0],
    WithLp.toLp 2 ![(1/2:ℂ),((Real.sqrt 3/2:ℝ):ℂ),0],
    WithLp.toLp 2 ![Complex.I/2,0,((Real.sqrt 3/2:ℝ):ℂ)]]

/-- Math Workspace anchor: h-4ed50a92431129ad。实际有限 Gram 拼接与奇异块。 -/
theorem singular_gram_exact :
    gram singularGramVectors=singularCompletion (Complex.I/4) := by
  have hs : Real.sqrt 3 ^ 2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  ext i j
  rw [gram_apply,EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [singularGramVectors,singularCompletion,dotProduct,Fin.sum_univ_three,
      Matrix.cons_val_two,Matrix.cons_val_three,Pi.star_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;>
    nlinarith

/-- Math Workspace anchor: h-4ed50a92431129ad。实际有限 Gram 拼接与奇异块。 -/
theorem singular_source_ex04_exists :
    (singularCompletion (Complex.I/4)).PosSemidef ∧
      singularCompletion (Complex.I/4) 2 3=Complex.I/4 := by
  constructor
  · rw [← singular_gram_exact]
    exact gram_posSemidef _
  · rfl

/-- Math Workspace anchor: h-4ed50a92431129ad。实际有限 Gram 拼接与奇异块。 -/
theorem singular_source_ex04_rows_equal (f:ℂ) (h:(singularCompletion f).PosSemidef) :
    singularCompletion f 0=singularCompletion f 1 := by
  obtain ⟨B,hB⟩ := positive_factor _ h
  let v:=gramFactorVectors B
  have hv : gram v=singularCompletion f := (gram_factor_vectors B).trans hB.symm
  have h00 : inner ℂ (v 0) (v 0)=1 := by
    change (gram v) 0 0=1
    rw [hv];rfl
  have h11 : inner ℂ (v 1) (v 1)=1 := by
    change (gram v) 1 1=1
    rw [hv];rfl
  have h01 : inner ℂ (v 0) (v 1)=1 := by
    change (gram v) 0 1=1
    rw [hv];rfl
  have h0 : ‖v 0‖^2=1 := by
    rw [inner_self_eq_norm_sq_to_K] at h00
    have hh := congrArg Complex.re h00
    change ((((‖v 0‖:ℝ):ℂ)^2).re)=1 at hh
    rw [←Complex.ofReal_pow,Complex.ofReal_re] at hh
    exact hh
  have h1 : ‖v 1‖^2=1 := by
    rw [inner_self_eq_norm_sq_to_K] at h11
    have hh := congrArg Complex.re h11
    change ((((‖v 1‖:ℝ):ℂ)^2).re)=1 at hh
    rw [←Complex.ofReal_pow,Complex.ofReal_re] at hh
    exact hh
  have he : v 0=v 1 := by
    have hsq := norm_sub_sq (𝕜:=ℂ) (v 0) (v 1)
    rw [h0,h1,h01] at hsq
    norm_num at hsq
    exact sub_eq_zero.mp hsq
  funext j
  rw [←hv,gram_apply,gram_apply,he]


/-- Math Workspace anchor: h-4ed50a92431129ad。实际有限 Gram 拼接与奇异块。 -/
theorem singular_source_ex04_all_det_zero (f:ℂ) (h:(singularCompletion f).PosSemidef) :
    (singularCompletion f).det=0 :=
  Matrix.det_zero_of_row_eq (i:=0) (j:=1) (by decide) (singular_source_ex04_rows_equal f h)

/-- Math Workspace anchor: h-4ed50a92431129ad。实际有限 Gram 拼接与奇异块。 -/
theorem singular_source_ex04_null_vector (f:ℂ) (h:(singularCompletion f).PosSemidef) :
    (singularCompletion f).mulVec ![1,-1,0,0]=0 ∧ (![1,-1,0,0]:Fin 4→ℂ)≠0 := by
  have hrows := singular_source_ex04_rows_equal f h
  have hcols : ∀ j:Fin 4, singularCompletion f j 0=singularCompletion f j 1 := by
    intro j
    have h0 := congrFun (congrFun h.isHermitian.eq j) (0:Fin 4)
    have h1 := congrFun (congrFun h.isHermitian.eq j) (1:Fin 4)
    change star (singularCompletion f 0 j)=singularCompletion f j 0 at h0
    change star (singularCompletion f 1 j)=singularCompletion f j 1 at h1
    rw [←h0,←h1,congrFun hrows j]
  constructor
  · ext j
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,hcols]
  · intro h0
    have hh := congrFun h0 (0:Fin 4)
    norm_num at hh

end MathLibrary.OpticalCoherence

import MathLibrary.NetworkFlow.BipartiteDimerKernel

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Matrix

namespace MathLibrary.NetworkFlow.BipartiteDimers

variable {E : Type*} [DecidableEq E]

/-- Restrict an edge kernel to the rows and columns in a finite edge set. -/
def principal (L : Matrix E E ℝ) (J : Finset E) : Matrix J J ℝ :=
  L.submatrix (fun i : J => i.val) Subtype.val

section Probability

variable [Fintype E]

/-- Joint inclusion probability for a mass function on sets of occupied edges. -/
noncomputable def joint (μ : Finset E → ℝ) (J : Finset E) : ℝ :=
  ∑ S : Finset E, if J ⊆ S then μ S else 0

/-- The defining joint inclusion identities of a determinantal edge law. -/
def HasDeterminantalJoints (μ : Finset E → ℝ) (L : Matrix E E ℝ) : Prop :=
  ∀ J, joint μ J = (principal L J).det

noncomputable def presentConditional (μ : Finset E → ℝ) (F J : Finset E) : ℝ :=
  joint μ (F ∪ J) / joint μ F

noncomputable def jointWithAbsent (μ : Finset E → ℝ) (e : E) (J : Finset E) : ℝ :=
  ∑ S : Finset E, if J ⊆ S ∧ e ∉ S then μ S else 0

noncomputable def absentConditional (μ : Finset E → ℝ) (e : E) (J : Finset E) : ℝ :=
  jointWithAbsent μ e J / jointWithAbsent μ e ∅

private theorem jointWithAbsent_eq_sub (μ : Finset E → ℝ) (e : E) (J : Finset E) :
    jointWithAbsent μ e J = joint μ J - joint μ (insert e J) := by
  simp only [jointWithAbsent, joint, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hJ : J ⊆ S <;> by_cases he : e ∈ S <;> simp [hJ, he, Finset.insert_subset_iff]

end Probability

private noncomputable def unionIndices {F J : Finset E} (h : Disjoint F J) : F ⊕ J ≃ ↥(F ∪ J) :=
  (Equiv.Set.union (s := (F : Set E)) (t := (J : Set E))
    (Set.disjoint_left.mpr (fun _ hF hJ => Finset.disjoint_left.mp h hF hJ))).symm.trans
      (Equiv.setCongr (Finset.coe_union F J).symm)

private def insertIndices {e : E} {J : Finset E} (he : e ∉ J) : Unit ⊕ J ≃ ↥(insert e J) where
  toFun
    | .inl _ => ⟨e, Finset.mem_insert_self e J⟩
    | .inr j => ⟨j.val, Finset.mem_insert_of_mem j.property⟩
  invFun x := if h : x.val = e then .inl () else .inr ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left h⟩
  left_inv := by
    rintro (u | j)
    · cases u
      simp
    · have hn : j.val ≠ e := fun h => he (h ▸ j.property)
      simp [hn]
  right_inv := by
    intro x
    dsimp only
    by_cases h : x.val = e
    · rw [dif_pos h]
      exact Subtype.ext h.symm
    · rw [dif_neg h]

/-- The conditional kernel when all edges in the indexed block are present. -/
noncomputable def presentKernel (L : Matrix E E ℝ) (F : Finset E) : Matrix E E ℝ :=
  L - L.submatrix id (fun i : F => i.val) * (principal L F)⁻¹ * L.submatrix (fun i : F => i.val) id

private theorem principal_union_present (L : Matrix E E ℝ) (F J : Finset E) (h : Disjoint F J)
    (hUnit : IsUnit (principal L F).det) :
    (principal L (F ∪ J)).det = (principal L F).det * (principal (presentKernel L F) J).det := by
  let A := principal L F
  let B : Matrix F J ℝ := L.submatrix (fun i : F => i.val) (fun j : J => j.val)
  let C : Matrix J F ℝ := L.submatrix (fun i : J => i.val) (fun j : F => j.val)
  let D := principal L J
  letI : Invertible A := Matrix.invertibleOfIsUnitDet A hUnit
  have hBlock : (principal L (F ∪ J)).submatrix (unionIndices h) (unionIndices h) =
      Matrix.fromBlocks A B C D := by
    ext (i | i) (j | j) <;> rfl
  have hSchur : D - C * A⁻¹ * B = principal (presentKernel L F) J := by
    ext i j
    rfl
  rw [← Matrix.det_submatrix_equiv_self (unionIndices h), hBlock,
    Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hSchur]

/-- Joint probabilities conditioned on a positive inclusion event are the principal minors
of the Schur complement of the included block.

Math Workspace anchor: h-0bc7415f4c1efe17 -/
theorem present_conditional_determinant [Fintype E] (μ : Finset E → ℝ) (L : Matrix E E ℝ)
    (hLaw : HasDeterminantalJoints μ L) (F J : Finset E) (h : Disjoint F J) (hPos : 0 < joint μ F) :
    presentConditional μ F J = (principal (presentKernel L F) J).det := by
  have hNonzero : (principal L F).det ≠ 0 := by rw [← hLaw F]; exact ne_of_gt hPos
  rw [presentConditional, hLaw (F ∪ J), hLaw F,
    principal_union_present L F J h (isUnit_iff_ne_zero.mpr hNonzero), mul_div_cancel_left₀ _ hNonzero]

/-- The rank-one update of the kernel when the given edge is absent. -/
noncomputable def absentKernel (L : Matrix E E ℝ) (e : E) : Matrix E E ℝ :=
  fun i j => L i j + L i e * L e j / (1 - L e e)

private def scalarBlock (a : ℝ) : Matrix Unit Unit ℝ := fun _ _ => a

private theorem scalarBlock_one : scalarBlock 1 = 1 := by
  ext i j
  cases i
  cases j
  simp [scalarBlock]

private theorem det_insert_blocks (L : Matrix E E ℝ) (e : E) (J : Finset E) (he : e ∉ J) :
    (principal L (insert e J)).det =
      (Matrix.fromBlocks (scalarBlock (L e e)) (fun _ (j : J) => L e j.val)
        (fun (i : J) _ => L i.val e) (principal L J)).det := by
  have hMat : (principal L (insert e J)).submatrix (insertIndices he) (insertIndices he) =
      Matrix.fromBlocks (scalarBlock (L e e)) (fun _ (j : J) => L e j.val)
        (fun (i : J) _ => L i.val e) (principal L J) := by
    ext (i | i) (j | j) <;> rfl
  rw [← Matrix.det_submatrix_equiv_self (insertIndices he), hMat]

private theorem det_absence_difference {W : Type*} [Fintype W] [DecidableEq W] (a : ℝ)
    (B : Matrix Unit W ℝ) (C : Matrix W Unit ℝ) (D : Matrix W W ℝ) :
    (Matrix.fromBlocks (scalarBlock (1 - a)) (-B) C D).det =
      D.det - (Matrix.fromBlocks (scalarBlock a) B C D).det := by
  let X := Matrix.fromBlocks (scalarBlock a) B C D
  let Y := Matrix.fromBlocks (scalarBlock (1 - a)) (-B) C D
  let Z := Matrix.fromBlocks (scalarBlock 1) (0 : Matrix Unit W ℝ) C D
  let pivot : Unit ⊕ W := Sum.inl ()
  have hReplaceX : X.updateRow pivot (X pivot) = X := by
    ext i j
    by_cases h : i = pivot <;> simp [Matrix.updateRow_apply, h]
  have hReplaceY : X.updateRow pivot (Y pivot) = Y := by
    ext (i | i) (j | j) <;> simp [pivot, X, Y, Matrix.updateRow_apply]
  have hReplaceZ : X.updateRow pivot (X pivot + Y pivot) = Z := by
    ext (i | i) (j | j) <;> simp [pivot, X, Y, Z, Matrix.updateRow_apply, scalarBlock, add_sub_cancel]
  have hDet := Matrix.det_updateRow_add X pivot (X pivot) (Y pivot)
  rw [hReplaceX, hReplaceY, hReplaceZ] at hDet
  have hZ : Z.det = D.det := by simp [Z, scalarBlock_one, Matrix.det_fromBlocks_zero₁₂]
  rw [hZ] at hDet
  change Y.det = D.det - X.det
  apply (eq_sub_iff_add_eq).2
  rw [add_comm]
  exact hDet.symm

private theorem det_scalar_schur {W : Type*} [Fintype W] [DecidableEq W] {a : ℝ} (ha : a ≠ 0)
    (B : Matrix Unit W ℝ) (C : Matrix W Unit ℝ) (D : Matrix W W ℝ) :
    (Matrix.fromBlocks (scalarBlock a) B C D).det =
      a * Matrix.det ((fun i j => D i j - C i () * B () j / a) : Matrix W W ℝ) := by
  have hA : (scalarBlock a).det = a := Matrix.det_unique _
  have hInverse : (scalarBlock a)⁻¹ = scalarBlock a⁻¹ := by
    apply Matrix.inv_eq_left_inv
    ext i j
    cases i
    cases j
    simp [scalarBlock, Matrix.mul_apply, inv_mul_cancel₀ ha]
  letI : Invertible (scalarBlock a) := Matrix.invertibleOfIsUnitDet (scalarBlock a)
    (hA.symm ▸ isUnit_iff_ne_zero.mpr ha)
  have hSchur : D - C * scalarBlock a⁻¹ * B = (fun i j => D i j - C i () * B () j / a) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sub_apply, scalarBlock, div_eq_mul_inv, mul_assoc, mul_comm]
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hInverse, hA, hSchur]

private theorem principal_singleton (L : Matrix E E ℝ) (e : E) :
    (principal L {e}).det = L e e := by
  letI : Unique (↥({e} : Finset E)) :=
    ⟨⟨⟨e, Finset.mem_singleton_self e⟩⟩, fun v => Subtype.ext (Finset.mem_singleton.mp v.property)⟩
  exact Matrix.det_unique _

private theorem principal_empty (L : Matrix E E ℝ) : (principal L ∅).det = 1 :=
  Matrix.det_isEmpty

/-- The probability of excluding one edge, which vanishes when its inclusion probability is one. -/
theorem absence_probability [Fintype E] (μ : Finset E → ℝ) (L : Matrix E E ℝ)
    (hLaw : HasDeterminantalJoints μ L) (e : E) : jointWithAbsent μ e ∅ = 1 - L e e := by
  rw [jointWithAbsent_eq_sub, hLaw ∅, principal_empty]
  change (1 : ℝ) - joint μ {e} = _
  rw [hLaw {e}, principal_singleton]

/-- Excluding one edge adds a rank-one term. Joint probabilities for remaining edges
are its corresponding principal minors whenever the exclusion event has positive probability.

Math Workspace anchor: h-2a39f75945f31dd8 -/
theorem absent_conditional_determinant [Fintype E] (μ : Finset E → ℝ) (L : Matrix E E ℝ)
    (hLaw : HasDeterminantalJoints μ L) (e : E) (hPos : L e e < 1) (J : Finset E) (he : e ∉ J) :
    absentConditional μ e J = (principal (absentKernel L e) J).det := by
  let B : Matrix Unit J ℝ := fun _ j => L e j.val
  let C : Matrix J Unit ℝ := fun i _ => L i.val e
  let D := principal L J
  have hDen := absence_probability μ L hLaw e
  have hNum : jointWithAbsent μ e J = (1 - L e e) * (principal (absentKernel L e) J).det := by
    rw [jointWithAbsent_eq_sub, hLaw J, hLaw (insert e J), det_insert_blocks L e J he]
    change D.det - (Matrix.fromBlocks (scalarBlock (L e e)) B C D).det = _
    have hSchur : ((fun i j => D i j - C i () * (-B) () j / (1 - L e e)) : Matrix J J ℝ) =
        principal (absentKernel L e) J := by
      ext i j
      simp [D, principal, absentKernel, B, C, sub_eq_add_neg, div_eq_mul_inv]
    rw [← det_absence_difference (L e e) B C D, det_scalar_schur (ne_of_gt (sub_pos.mpr hPos)), hSchur]
  rw [absentConditional, hNum, hDen, mul_div_cancel_left₀ _ (ne_of_gt (sub_pos.mpr hPos))]

end MathLibrary.NetworkFlow.BipartiteDimers

import MathLibrary.LinearAlgebra.CanonicalFlagColumnExistence
import MathLibrary.LinearAlgebra.CoordinateFlagRanks
import MathLibrary.LinearAlgebra.BifiltrationClassification
import MathLibrary.LinearAlgebra.PermutationFlagProfile
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module

variable {n : ℕ}

/-- A matrix position above its column pivot and outside all earlier pivot rows.
Math Workspace anchor: h-9ff5bf0f8e3702e0 -/
abbrev FreeFlagEntry (σ : Equiv.Perm (Fin n)) :=
  {p : Fin n × Fin n // p.1 < σ p.2 ∧ ∀ c, c < p.2 → p.1 ≠ σ c}

/-- A pair of columns in increasing order whose pivot rows are in decreasing order.
Math Workspace anchor: h-9ff5bf0f8e3702e0 -/
abbrev FlagInversion (σ : Equiv.Perm (Fin n)) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ σ p.2 < σ p.1}

/-- Send a free row and column `(a, j)` to the inversion `(j, σ.symm a)`.
Math Workspace anchor: h-9ff5bf0f8e3702e0 -/
def flag_free_entries_equiv_inversions (σ : Equiv.Perm (Fin n)) :
    FreeFlagEntry σ ≃ FlagInversion σ where
  toFun p := by
    refine ⟨(p.val.2, σ.symm p.val.1), ?_, ?_⟩
    · rcases lt_trichotomy (σ.symm p.val.1) p.val.2 with h | h | h
      · exact False.elim ((p.prop.2 (σ.symm p.val.1) h) (σ.apply_symm_apply p.val.1).symm)
      · exact False.elim (p.prop.1.ne ((σ.apply_symm_apply p.val.1).symm.trans (congrArg σ h)))
      · exact h
    · simpa only [Equiv.apply_symm_apply] using p.prop.1
  invFun p := by
    refine ⟨(σ p.val.2, p.val.1), p.prop.2, ?_⟩
    intro c hc hEq
    have hh : p.val.2 = c := σ.injective hEq
    exact (not_lt_of_ge p.prop.1.le) (hh ▸ hc)
  left_inv p := Subtype.ext (Prod.ext (σ.apply_symm_apply _) rfl)
  right_inv p := Subtype.ext (Prod.ext rfl (σ.symm_apply_apply _))

/-- The number of free coefficients is the inversion number of the column permutation.
Math Workspace anchor: h-9ff5bf0f8e3702e0 -/
theorem card_free_flag_entries (σ : Equiv.Perm (Fin n)) :
    Fintype.card (FreeFlagEntry σ) = Fintype.card (FlagInversion σ) :=
  Fintype.card_congr (flag_free_entries_equiv_inversions σ)

variable {K : Type*} [Field K]

/-- The invertible matrices in canonical column form for the chosen permutation.
Math Workspace anchor: h-8d11941463ff3d4a -/
abbrev CanonicalFlagMatrix (K : Type*) [Field K] (σ : Equiv.Perm (Fin n)) :=
  {A : (Matrix (Fin n) (Fin n) K)ˣ // CanonicalFlagColumns σ A.val}

private theorem canonical_flag_columns_ext {σ : Equiv.Perm (Fin n)}
    {A B : Matrix (Fin n) (Fin n) K}
    (hA : CanonicalFlagColumns σ A) (hB : CanonicalFlagColumns σ B)
    (hFree : ∀ p : FreeFlagEntry σ, A p.val.1 p.val.2 = B p.val.1 p.val.2) : A = B := by
  ext a b
  rcases lt_trichotomy a (σ b) with hlt | heq | hgt
  · by_cases hEarlier : ∃ c, c < b ∧ a = σ c
    · obtain ⟨c, hc, rfl⟩ := hEarlier
      exact (hA.previous_pivot c b hc).trans (hB.previous_pivot c b hc).symm
    · exact hFree ⟨(a, b), hlt, fun c hc he => hEarlier ⟨c, hc, he⟩⟩
  · rw [heq, hA.pivot, hB.pivot]
  · rw [hA.below_pivot a b hgt, hB.below_pivot a b hgt]

private def extend_flag_coefficients (σ : Equiv.Perm (Fin n)) (u : FreeFlagEntry σ → K) :
    Matrix (Fin n) (Fin n) K :=
  fun a b => if h : a < σ b ∧ ∀ c, c < b → a ≠ σ c then u ⟨(a, b), h⟩ else 0

private noncomputable def matrix_of_flag_parameters (σ : Equiv.Perm (Fin n))
    (u : FreeFlagEntry σ → K) : CanonicalFlagMatrix K σ :=
  let h := canonical_flag_matrix_realizes σ (extend_flag_coefficients σ u)
  ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩

private theorem matrix_of_flag_parameters_entry (σ : Equiv.Perm (Fin n))
    (u : FreeFlagEntry σ → K) (p : FreeFlagEntry σ) :
    (matrix_of_flag_parameters σ u).val.val p.val.1 p.val.2 = u p := by
  exact ((Classical.choose_spec (canonical_flag_matrix_realizes σ
    (extend_flag_coefficients σ u))).2.2.1 p.val.1 p.val.2 p.prop.1 p.prop.2).trans
      (dif_pos p.prop)

/-- Fill all free entries independently. Reading their coefficients gives the inverse.
Math Workspace anchor: h-8d11941463ff3d4a -/
noncomputable def flag_parameters_equiv_canonical_matrices (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin n)) :
    (FreeFlagEntry σ → K) ≃ CanonicalFlagMatrix K σ where
  toFun := matrix_of_flag_parameters σ
  invFun A p := A.val.val p.val.1 p.val.2
  left_inv u := funext (matrix_of_flag_parameters_entry σ u)
  right_inv A := by
    apply Subtype.ext
    apply Units.ext
    exact canonical_flag_columns_ext (matrix_of_flag_parameters σ
      (fun p => A.val.val p.val.1 p.val.2)).prop A.prop
        (matrix_of_flag_parameters_entry σ (fun p => A.val.val p.val.1 p.val.2))

/-- Complete flags with the same intersection dimensions against the coordinate flag as the column permutation.
Math Workspace anchor: h-8d11941463ff3d4a -/
abbrev CoordinateFlagCell (K : Type*) [Field K] (σ : Equiv.Perm (Fin n)) :=
  {G : Fin (n + 1) →o Submodule K (Fin n → K) //
    G 0 = ⊥ ∧ G (Fin.last n) = ⊤ ∧ (∀ j, finrank K (G j) = j.val) ∧
      ∀ i j, finrank K ↥(coordinate_prefix K i ⊓ G j) =
        Bifiltration.permutation_prefix_card σ.symm i j}

private def coordinate_prefix_order (K : Type*) [Field K] (n : ℕ) :
    Fin (n + 1) →o Submodule K (Fin n → K) where
  toFun := coordinate_prefix K
  monotone' := by
    intro i j hij x hx
    exact (mem_coordinate_prefix_iff j x).mpr (fun a ha =>
      (mem_coordinate_prefix_iff i x).mp hx a ((show i.val ≤ j.val from hij).trans ha))

private theorem coordinate_prefix_zero : coordinate_prefix K (0 : Fin (n + 1)) = ⊥ := by
  ext x
  rw [mem_coordinate_prefix_iff, Submodule.mem_bot]
  constructor
  · intro hx
    funext a
    exact hx a (Nat.zero_le a.val)
  · intro hx
    subst x
    exact fun _ _ => rfl

private theorem coordinate_prefix_last : coordinate_prefix K (Fin.last n) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => (mem_coordinate_prefix_iff _ x).mpr ?_
  exact fun a ha => False.elim (Nat.not_le_of_lt a.isLt ha)

private theorem coordinate_flag_has_matrix (G : Fin (n + 1) →o Submodule K (Fin n → K))
    (hG₀ : G 0 = ⊥) (hG₁ : G (Fin.last n) = ⊤) (hDim : ∀ j, finrank K (G j) = j.val) :
    ∃ A : (Matrix (Fin n) (Fin n) K)ˣ,
      ∀ j, (coordinate_prefix K j).map A.val.mulVecLin = G j := by
  let F := coordinate_prefix_order K n
  have hInter (i j : Fin (n + 1)) : finrank K ↥(F i ⊓ F j) = finrank K ↥(G i ⊓ G j) := by
    rcases le_total i j with h | h
    · rw [inf_eq_left.mpr (F.monotone h), inf_eq_left.mpr (G.monotone h), hDim i]
      exact finrank_coordinate_prefix i
    · rw [inf_eq_right.mpr (F.monotone h), inf_eq_right.mpr (G.monotone h), hDim j]
      exact finrank_coordinate_prefix j
  have hTable (a b : Fin n) :
      Bifiltration.cell_dimension_difference (F a.castSucc) (F a.succ) (F b.castSucc) (F b.succ) =
        Bifiltration.cell_dimension_difference (G a.castSucc) (G a.succ) (G b.castSucc) (G b.succ) := by
    unfold Bifiltration.cell_dimension_difference
    rw [hInter, hInter, hInter, hInter]
  obtain ⟨e, he, _⟩ := (Bifiltration.exists_equiv_map_bifiltrations_iff F F G G
    coordinate_prefix_zero coordinate_prefix_zero coordinate_prefix_last coordinate_prefix_last
    hG₀ hG₀ hG₁ hG₁).mpr hTable
  let A := Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hAction : A.val.mulVecLin = e.toLinearMap := by
    change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' e.toLinearMap) = _
    exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' e.toLinearMap
  exact ⟨A, fun j => by rw [hAction]; exact he j⟩

private noncomputable def flag_of_parameters (σ : Equiv.Perm (Fin n))
    (u : FreeFlagEntry σ → K) : CoordinateFlagCell K σ := by
  let A := (matrix_of_flag_parameters σ u).val
  let F := coordinate_prefix_order K n
  let G : Fin (n + 1) →o Submodule K (Fin n → K) :=
    ⟨fun j => (coordinate_prefix K j).map A.val.mulVecLin,
      fun _ _ h => Submodule.map_mono (F.monotone h)⟩
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · change (coordinate_prefix K 0).map _ = ⊥
    rw [coordinate_prefix_zero, Submodule.map_bot]
  · change (coordinate_prefix K (Fin.last n)).map _ = ⊤
    rw [coordinate_prefix_last, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr A.isUnit)
  · intro j
    change finrank K ↥((coordinate_prefix K j).map A.val.mulVecLin) = _
    have hInjective : Function.Injective A.val.mulVecLin :=
      Matrix.mulVec_injective_of_isUnit A.isUnit
    exact (Submodule.equivMapOfInjective _ hInjective _).finrank_eq.symm.trans
      (finrank_coordinate_prefix j)
  · intro i j
    have hRank := (Classical.choose_spec
      (canonical_flag_matrix_realizes σ (extend_flag_coefficients σ u))).2.2.2 i j
    exact hRank.trans (finrank_coordinate_prefix_inter_permMatrix σ i j)

private theorem flag_of_parameters_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (flag_of_parameters (K := K) σ) := by
  intro u v h
  have hFlags (cut : Fin (n + 1)) :
      (coordinate_prefix K cut).map (matrix_of_flag_parameters σ v).val.val.mulVecLin =
        (coordinate_prefix K cut).map (matrix_of_flag_parameters σ u).val.val.mulVecLin :=
    (congrArg (fun G : CoordinateFlagCell K σ => G.val cut) h).symm
  have hMat := canonical_flag_columns_unique σ (matrix_of_flag_parameters σ u).val
    (matrix_of_flag_parameters σ v).val (matrix_of_flag_parameters σ u).prop
    (matrix_of_flag_parameters σ v).prop hFlags
  exact (flag_parameters_equiv_canonical_matrices K σ).injective (Subtype.ext hMat.symm)

private theorem flag_of_parameters_surjective (σ : Equiv.Perm (Fin n)) :
    Function.Surjective (flag_of_parameters (K := K) σ) := by
  intro G
  obtain ⟨A, hA⟩ := coordinate_flag_has_matrix G.val G.prop.1 G.prop.2.1 G.prop.2.2.1
  have hProfile (i j : Fin (n + 1)) :
      finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map A.val.mulVecLin) =
        Bifiltration.permutation_prefix_card σ.symm i j := by
    rw [hA]
    exact G.prop.2.2.2 i j
  obtain ⟨B, ⟨hCanonical, hSame⟩, _⟩ := canonical_flag_columns_exists_unique σ A hProfile
  obtain ⟨u, hu⟩ := (flag_parameters_equiv_canonical_matrices K σ).surjective ⟨B, hCanonical⟩
  refine ⟨u, Subtype.ext (OrderHom.ext _ _ (funext fun j => ?_))⟩
  change (coordinate_prefix K j).map (matrix_of_flag_parameters σ u).val.val.mulVecLin = G.val j
  have hUnit : (matrix_of_flag_parameters σ u).val = B := congrArg Subtype.val hu
  rw [hUnit, hSame, hA]

/-- The complete flags of the specified position have one scalar coordinate for each inversion.
Math Workspace anchor: h-8d11941463ff3d4a -/
noncomputable def flag_cell_parameterization (K : Type*) [Field K]
    (σ : Equiv.Perm (Fin n)) :
    (Fin (Fintype.card (FlagInversion σ)) → K) ≃ CoordinateFlagCell K σ := by
  let indices := (Fintype.equivFin (FlagInversion σ)).symm.trans
    (flag_free_entries_equiv_inversions σ).symm
  exact (indices.arrowCongr (Equiv.refl K)).trans
    (Equiv.ofBijective (flag_of_parameters σ)
      ⟨flag_of_parameters_injective σ, flag_of_parameters_surjective σ⟩)

end MathLibrary.LinearAlgebra

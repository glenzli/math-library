import MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTables
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveTripleIncidence

open Module ProjectiveCoordinateChanges ProjectivePlaneDuality ProjectiveIncidenceTables
open scoped Matrix

noncomputable section

private theorem coordinates_finrank : finrank ℝ (Fin 3 → ℝ) = 3 := by
  norm_num [Module.finrank_pi]

private theorem rank_nullity_coordinates (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.rank + finrank ℝ A.mulVecLin.ker = 3 := by
  simpa only [Matrix.rank, coordinates_finrank] using A.mulVecLin.finrank_range_add_finrank_ker

/-- A real three-by-three matrix has determinant zero exactly when its rank is below three. -/
theorem det_zero_iff_rank_lt_three (A : Matrix (Fin 3) (Fin 3) ℝ) : A.det = 0 ↔ A.rank < 3 := by
  have hr := rank_nullity_coordinates A
  constructor
  · intro h
    have hn : A.rank ≠ 3 := by
      intro h₃
      have hk : finrank ℝ A.mulVecLin.ker = 0 := by omega
      have hi : Function.Injective A.mulVec := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
      exact (A.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero h
    omega
  · intro h
    by_contra hdet
    have hfull := Matrix.rank_of_isUnit A (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
    norm_num at hfull
    omega

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem dimension_of_basis (b : Basis (Fin 3) ℝ V) : finrank ℝ V = 3 := by
  rw [finrank_eq_card_basis b]
  decide

/-- The three given vectors span the subspace on which a common equation must vanish. -/
def columnSpan (v : Fin 3 → V) : Submodule ℝ V := Submodule.span ℝ (Set.range v)

omit [FiniteDimensional ℝ V] in
/-- The rank of the column matrix is the dimension of the span of the given vectors. -/
theorem pointColumns_rank (b : Basis (Fin 3) ℝ V) (v : Fin 3 → V) :
    (pointColumns b v).rank = finrank ℝ (columnSpan v) := by
  have heq : (columnSpan v).map b.equivFun.toLinearMap = Submodule.span ℝ (Set.range (pointColumns b v).col) := by
    rw [columnSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [Matrix.rank_eq_finrank_span_cols, ← heq]
  exact (Submodule.equivMapOfInjective _ b.equivFun.injective (columnSpan v)).finrank_eq.symm

omit [FiniteDimensional ℝ V] in
/-- All three points lie on a line exactly when it contains the span of their representatives. -/
theorem all_points_incident_iff (v : Fin 3 → V) (hv : ∀ j, v j ≠ 0) (L : Line V) :
    (∀ j, Incident (Projectivization.mk ℝ (v j) (hv j)) L) ↔ columnSpan v ≤ L.val := by
  rw [columnSpan, Submodule.span_le, Set.range_subset_iff]
  change (∀ j, Incident (Projectivization.mk ℝ (v j) (hv j)) L) ↔ ∀ j, v j ∈ L.val
  simp only [mk_incident_iff]

/-- Math Workspace anchor: h-017162a1140ff17b. Three points, allowing repetitions, are
collinear precisely when their column determinant vanishes. -/
theorem collinear_iff_det_zero (b : Basis (Fin 3) ℝ V) (v : Fin 3 → V) (hv : ∀ j, v j ≠ 0) :
    (∃ L : Line V, ∀ j, Incident (Projectivization.mk ℝ (v j) (hv j)) L) ↔ (pointColumns b v).det = 0 := by
  rw [det_zero_iff_rank_lt_three, pointColumns_rank]
  constructor
  · rintro ⟨L, hL⟩
    have hle := Submodule.finrank_mono ((all_points_incident_iff v hv L).mp hL)
    rw [L.property] at hle
    omega
  · intro h
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (columnSpan v)
    rw [dimension_of_basis b] at hd
    have hn : (columnSpan v).dualAnnihilator ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at hd
      omega
    obtain ⟨f, hf, hfn⟩ := (columnSpan v).dualAnnihilator.ne_bot_iff.mp hn
    refine ⟨functionalLine (dimension_of_basis b) f hfn, (all_points_incident_iff v hv _).mpr ?_⟩
    rw [Submodule.mem_dualAnnihilator] at hf
    exact fun w hw => hf w hw

/-- If the column rank is two, there is exactly one common line. -/
theorem unique_line_of_rank_two (b : Basis (Fin 3) ℝ V) (v : Fin 3 → V) (hv : ∀ j, v j ≠ 0)
    (hr : (pointColumns b v).rank = 2) : ∃! L : Line V, ∀ j, Incident (Projectivization.mk ℝ (v j) (hv j)) L := by
  have hs := (pointColumns_rank b v).symm.trans hr
  let L : Line V := ⟨columnSpan v, hs⟩
  refine ⟨L, (all_points_incident_iff v hv L).mpr le_rfl, ?_⟩
  intro M hM
  apply Subtype.ext
  exact (Submodule.eq_of_le_of_finrank_le ((all_points_incident_iff v hv M).mp hM) (by rw [M.property, hs])).symm

/-- If the column rank is one, the three points all coincide. -/
theorem points_eq_of_rank_one (b : Basis (Fin 3) ℝ V) (v : Fin 3 → V) (hv : ∀ j, v j ≠ 0)
    (hr : (pointColumns b v).rank = 1) (i j : Fin 3) : Projectivization.mk ℝ (v i) (hv i) = Projectivization.mk ℝ (v j) (hv j) := by
  have hs := (pointColumns_rank b v).symm.trans hr
  have eq_span (k : Fin 3) : (Projectivization.mk ℝ (v k) (hv k)).submodule = columnSpan v := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨k, rfl⟩
    · rw [hs, Projectivization.finrank_submodule]
  exact Projectivization.submodule_injective ((eq_span i).trans (eq_span j).symm)

/-- At rank one any line through the coincident point contains all three points. -/
theorem lines_at_rank_one_iff (b : Basis (Fin 3) ℝ V) (v : Fin 3 → V) (hv : ∀ j, v j ≠ 0)
    (hr : (pointColumns b v).rank = 1) (L : Line V) :
    (∀ j, Incident (Projectivization.mk ℝ (v j) (hv j)) L) ↔ Incident (Projectivization.mk ℝ (v 0) (hv 0)) L := by
  exact ⟨fun h => h 0, fun h j => (points_eq_of_rank_one b v hv hr j 0).symm ▸ h⟩

/-- In the rank-one case there are at least two distinct common lines. -/
theorem distinct_lines_at_rank_one (b : Basis (Fin 3) ℝ V) (v : Fin 3 → V) (hv : ∀ j, v j ≠ 0)
    (hr : (pointColumns b v).rank = 1) :
    ∃ L M : Line V, L ≠ M ∧
      (∀ j, Incident (Projectivization.mk ℝ (v j) (hv j)) L) ∧
      (∀ j, Incident (Projectivization.mk ℝ (v j) (hv j)) M) := by
  let P := Projectivization.mk ℝ (v 0) (hv 0)
  let W := dualLine (dimension_of_basis b) P
  have hW : W.val ≠ ⊥ := by
    intro h
    have hd := W.property
    rw [h, finrank_bot] at hd
    omega
  obtain ⟨f, hf, hfn⟩ := W.val.ne_bot_iff.mp hW
  have hnot : ¬ W.val ≤ ℝ ∙ f := by
    intro h
    have hle := Submodule.finrank_mono h
    rw [W.property, finrank_span_singleton hfn] at hle
    omega
  obtain ⟨g, hg, hgs⟩ := SetLike.not_le_iff_exists.mp hnot
  have hgn : g ≠ 0 := by
    rintro rfl
    exact hgs (Submodule.zero_mem _)
  let F := Projectivization.mk ℝ f hfn
  let G := Projectivization.mk ℝ g hgn
  let e := dualPointEquiv (V := V) (dimension_of_basis b)
  have hne : F ≠ G := by
    intro he
    have hspan := congrArg Projectivization.submodule he
    change (Projectivization.mk ℝ f hfn).submodule = (Projectivization.mk ℝ g hgn).submodule at hspan
    rw [Projectivization.submodule_mk, Projectivization.submodule_mk] at hspan
    exact hgs (hspan.symm ▸ Submodule.mem_span_singleton_self g)
  have common (Q : Projectivization ℝ (Dual ℝ V)) (hQ : Incident Q W) :
      ∀ j, Incident (Projectivization.mk ℝ (v j) (hv j)) (e.symm Q) := by
    apply (lines_at_rank_one_iff b v hv hr _).mpr
    apply (incident_dual_iff (dimension_of_basis b) P (e.symm Q)).mpr
    change Incident (e (e.symm Q)) W
    simpa only [Equiv.apply_symm_apply] using hQ
  exact ⟨e.symm F, e.symm G, fun he => hne (e.symm.injective he),
    common F ((mk_incident_iff hfn W).mpr hf), common G ((mk_incident_iff hgn W).mpr hg)⟩

/-- The common kernel of the three nonzero functional equations. -/
def equationKernel (f : Fin 3 → Dual ℝ V) : Submodule ℝ V := LinearMap.ker (LinearMap.pi f)

omit [FiniteDimensional ℝ V] in
/-- The equation matrix represents the linear map whose kernel is the common kernel. -/
theorem equationRows_rank (b : Basis (Fin 3) ℝ V) (f : Fin 3 → Dual ℝ V) :
    (equationRows b f).rank = finrank ℝ (LinearMap.range (LinearMap.pi f)) := by
  have h : LinearMap.toMatrix b (Pi.basisFun ℝ (Fin 3)) (LinearMap.pi f) = equationRows b f := by
    ext i j
    simp [LinearMap.toMatrix_apply, equationRows, equationRow]
  rw [← h, Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ (Fin 3)) b, Matrix.toLin_toMatrix]

/-- The common kernel has dimension three minus the rank of the equation matrix. -/
theorem equationKernel_finrank (b : Basis (Fin 3) ℝ V) (f : Fin 3 → Dual ℝ V) :
    finrank ℝ (equationKernel f) = 3 - (equationRows b f).rank := by
  have h := (LinearMap.pi f).finrank_range_add_finrank_ker
  rw [← equationRows_rank b f, dimension_of_basis b] at h
  exact Nat.eq_sub_of_add_eq' h

/-- The common points are precisely the projectivization of the common kernel. -/
theorem all_lines_incident_iff (b : Basis (Fin 3) ℝ V) (f : Fin 3 → Dual ℝ V) (hf : ∀ i, f i ≠ 0)
    (P : Projectivization ℝ V) :
    (∀ i, Incident P (functionalLine (dimension_of_basis b) (f i) (hf i))) ↔ P.submodule ≤ equationKernel f := by
  induction P using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    change (∀ i, Incident (Projectivization.mk ℝ v hv) (functionalLine (dimension_of_basis b) (f i) (hf i))) ↔ (LinearMap.pi f) v = 0
    simp only [mk_incident_functionalLine_iff, funext_iff, LinearMap.pi_apply, Pi.zero_apply]

/-- Three lines, allowing repetitions, are concurrent precisely when the equation determinant vanishes. -/
theorem concurrent_iff_det_zero (b : Basis (Fin 3) ℝ V) (f : Fin 3 → Dual ℝ V) (hf : ∀ i, f i ≠ 0) :
    (∃ P : Projectivization ℝ V, ∀ i, Incident P (functionalLine (dimension_of_basis b) (f i) (hf i))) ↔ (equationRows b f).det = 0 := by
  rw [det_zero_iff_rank_lt_three]
  have hd := equationKernel_finrank b f
  constructor
  · rintro ⟨P, hP⟩
    have hle := (all_lines_incident_iff b f hf P).mp hP
    have hpos := Submodule.finrank_mono hle
    rw [P.finrank_submodule] at hpos
    omega
  · intro hr
    have hn : equationKernel f ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at hd
      omega
    obtain ⟨v, hv, hvn⟩ := (equationKernel f).ne_bot_iff.mp hn
    refine ⟨Projectivization.mk ℝ v hvn, (all_lines_incident_iff b f hf _).mpr ?_⟩
    rwa [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

/-- If the equation matrix has rank two, it defines exactly one common projective point. -/
theorem unique_point_of_rank_two (b : Basis (Fin 3) ℝ V) (f : Fin 3 → Dual ℝ V) (hf : ∀ i, f i ≠ 0)
    (hr : (equationRows b f).rank = 2) :
    ∃! P : Projectivization ℝ V, ∀ i, Incident P (functionalLine (dimension_of_basis b) (f i) (hf i)) := by
  have hd : finrank ℝ (equationKernel f) = 1 := by rw [equationKernel_finrank b f, hr]
  let P := Projectivization.mk'' (equationKernel f) hd
  have hP : P.submodule = equationKernel f := Projectivization.submodule_mk'' _ _
  refine ⟨P, (all_lines_incident_iff b f hf P).mpr (le_of_eq hP), ?_⟩
  intro Q hQ
  apply Projectivization.submodule_injective
  rw [hP]
  apply Submodule.eq_of_le_of_finrank_le ((all_lines_incident_iff b f hf Q).mp hQ)
  rw [hd, Q.finrank_submodule]

/-- At rank one all three lines coincide and their common point set is the entire line. -/
theorem coincident_lines_of_rank_one (b : Basis (Fin 3) ℝ V) (f : Fin 3 → Dual ℝ V) (hf : ∀ i, f i ≠ 0)
    (hr : (equationRows b f).rank = 1) :
    ∃ L : Line V, (∀ i, functionalLine (dimension_of_basis b) (f i) (hf i) = L) ∧
      {P : Projectivization ℝ V | ∀ i, Incident P (functionalLine (dimension_of_basis b) (f i) (hf i))} = L.val.projectivization := by
  have hd : finrank ℝ (equationKernel f) = 2 := by rw [equationKernel_finrank b f, hr]
  let L : Line V := ⟨equationKernel f, hd⟩
  have hline (i : Fin 3) : functionalLine (dimension_of_basis b) (f i) (hf i) = L := by
    apply Subtype.ext
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · intro w hw
      exact congrFun (show (LinearMap.pi f) w = 0 from hw) i
    · exact (functionalLine (dimension_of_basis b) (f i) (hf i)).property.trans hd.symm |>.le
  refine ⟨L, hline, ?_⟩
  ext P
  change (∀ i, Incident P (functionalLine (dimension_of_basis b) (f i) (hf i))) ↔ Incident P L
  simp only [hline]
  exact ⟨fun he => he 0, fun h _ => h⟩

/-- Invertible row operations preserve the common kernel. -/
theorem kernel_left_multiply (E : Matrix.GeneralLinearGroup (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (E.val * B).mulVecLin.ker = B.mulVecLin.ker := by
  ext u
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  exact ⟨fun he => by_contra fun hn => column_mul_ne_zero E hn he, fun he => by rw [he, Matrix.mulVec_zero]⟩

/-- Invertible column operations preserve the column span, i.e. the matrix range. -/
theorem range_right_multiply (X : Matrix (Fin 3) (Fin 3) ℝ) (F : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
    LinearMap.range (X * F.val).mulVecLin = LinearMap.range X.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨F.val *ᵥ u, hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨(F⁻¹).val *ᵥ u, ?_⟩
    have he : F.val *ᵥ (F⁻¹).val *ᵥ u = u := by rw [Matrix.mulVec_mulVec, F.mul_inv, Matrix.one_mulVec]
    rwa [he]

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveTripleIncidence

import MathLibrary.AffineProjectiveGeometry.PencilCrossRatioCorrespondence
import MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateChanges
import Mathlib.LinearAlgebra.Dual.Basis

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveDualMotion

open Module ProjectivePlaneDuality ProjectiveCoordinateChanges PencilParameterSpaces
open ProjectiveDualTransversal (embedPoint lineCrossRatio lineCrossRatio_equiv)
open scoped Matrix

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An ambient linear motion acts on the underlying two-dimensional line space. -/
def lineMotion (A : V ≃ₗ[ℝ] V) (L : Line V) : Line V :=
  ⟨L.val.map A.toLinearMap,
    (Submodule.equivMapOfInjective A.toLinearMap A.injective L.val).finrank_eq.symm.trans L.property⟩

/-- The restriction of the motion gives a linear equivalence of the old and new line spaces. -/
def lineMotionEquiv (A : V ≃ₗ[ℝ] V) (L : Line V) : L.val ≃ₗ[ℝ] (lineMotion A L).val :=
  Submodule.equivMapOfInjective A.toLinearMap A.injective L.val

/-- The restricted motion sends the ambient point to its actual projective image. -/
theorem lineMotion_embed (A : V ≃ₗ[ℝ] V) (L : Line V) (P : Projectivization ℝ L.val) :
    embedPoint (lineMotion A L) (projectivizeEquiv (lineMotionEquiv A L) P) = projectivizeEquiv A (embedPoint L P) := by
  induction P using Projectivization.ind with
  | h v hv =>
    simp only [projectivizeEquiv_mk, embedPoint, Projectivization.map_mk]
    rfl

/-- A point is on a line precisely when its image is on the image line. -/
theorem lineMotion_incident (A : V ≃ₗ[ℝ] V) (L : Line V) (P : Projectivization ℝ V) :
    Incident (projectivizeEquiv A P) (lineMotion A L) ↔ Incident P L := by
  induction P using Projectivization.ind with
  | h v hv =>
    rw [projectivizeEquiv_mk, mk_incident_iff, mk_incident_iff]
    change A v ∈ L.val.map A.toLinearMap ↔ v ∈ L.val
    rw [Submodule.mem_map]
    exact ⟨fun ⟨w, hw, he⟩ => A.injective he ▸ hw, fun hv' => ⟨v, hv', rfl⟩⟩

/-- Pulling a target equation back along the original map describes its preimage. -/
theorem equation_preimage (A : V ≃ₗ[ℝ] V) (g : Dual ℝ V) :
    (A.dualMap g).ker = g.ker.comap A.toLinearMap := rfl

/-- Rescaling a motion rescales its transported covectors by the reciprocal scalar. -/
theorem dual_motion_rescale (A B : V ≃ₗ[ℝ] V) {k : ℝ} (hk : k ≠ 0) (hB : ∀ v, B v = k • A v)
    (f : Dual ℝ V) : B.symm.dualMap f = k⁻¹ • A.symm.dualMap f := by
  ext v
  have h : B.symm v = k⁻¹ • A.symm v := by
    apply B.injective
    rw [B.apply_symm_apply, map_smul, hB (A.symm v), A.apply_symm_apply, smul_smul, inv_mul_cancel₀ hk, one_smul]
  simp [LinearEquiv.dualMap_apply, h]

/-- A nonzero scalar multiple of the linear motion gives the same projective motion of the dual plane. -/
theorem projective_dual_rescale (A B : V ≃ₗ[ℝ] V) {k : ℝ} (hk : k ≠ 0) (hB : ∀ v, B v = k • A v)
    (P : Projectivization ℝ (Dual ℝ V)) :
    projectivizeEquiv B.symm.dualMap P = projectivizeEquiv A.symm.dualMap P := by
  induction P using Projectivization.ind with
  | h f hf =>
    rw [projectivizeEquiv_mk, projectivizeEquiv_mk]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨k⁻¹, (dual_motion_rescale A B hk hB f).symm⟩

/-- A coefficient column in the dual basis is multiplied by the inverse transpose. -/
theorem dual_motion_column {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (A : Matrix.GeneralLinearGroup ι ℝ) (f : Dual ℝ V) :
    (b.dualBasis.repr ((motion b A).symm.dualMap f) : ι → ℝ) = (A⁻¹).val.transpose *ᵥ (b.dualBasis.repr f : ι → ℝ) := by
  have he (g : Dual ℝ V) : (b.dualBasis.repr g : ι → ℝ) = equationRow b g :=
    funext (b.dualBasis_repr g)
  rw [he, he, Matrix.mulVec_transpose]
  exact motion_row b A f

variable [FiniteDimensional ℝ V]

/-- Math Workspace anchor: h-1e08c3206a575ca0. Sending a line to its image agrees on dual points
with projectivizing the inverse dual map. -/
theorem dual_motion_line (hDim : finrank ℝ V = 3) (A : V ≃ₗ[ℝ] V) (L : Line V) :
    dualPoint hDim (lineMotion A L) = projectivizeEquiv A.symm.dualMap (dualPoint hDim L) := by
  let P := dualPoint hDim L
  let f := P.rep
  have hf : f ≠ 0 := P.rep_nonzero
  have hOld : L.val = f.ker := (dualPoint_eq_mk_iff hDim L f hf).mp (Projectivization.mk_rep P).symm
  have hNew : (lineMotion A L).val = (A.symm.dualMap f).ker := by
    change L.val.map A.toLinearMap = (movedEquation A f).ker
    rw [hOld, movedEquation_ker]
  change dualPoint hDim (lineMotion A L) = projectivizeEquiv A.symm.dualMap P
  rw [← Projectivization.mk_rep P, projectivizeEquiv_mk]
  exact (dualPoint_eq_mk_iff _ _ _ _).mpr hNew

private theorem covector_motion_mem (hDim : finrank ℝ V = 3) (A : V ≃ₗ[ℝ] V)
    (C : Projectivization ℝ V) (f : Dual ℝ V) :
    A.symm.dualMap f ∈ (dualLine hDim (projectivizeEquiv A C)).val ↔ f ∈ (dualLine hDim C).val := by
  induction C using Projectivization.ind with
  | h c hc =>
    rw [projectivizeEquiv_mk, dualLine_mk_ker_eval, dualLine_mk_ker_eval, LinearMap.mem_ker, LinearMap.mem_ker]
    simp [Dual.eval_apply, LinearEquiv.dualMap_apply]

/-- The dual motion carries precisely the pencil at a center onto the pencil at the moved center. -/
theorem dual_motion_pencil_incident (hDim : finrank ℝ V = 3) (A : V ≃ₗ[ℝ] V) (C : Projectivization ℝ V)
    (F : Projectivization ℝ (Dual ℝ V)) :
    Incident (projectivizeEquiv A.symm.dualMap F) (dualLine hDim (projectivizeEquiv A C)) ↔ Incident F (dualLine hDim C) := by
  induction F using Projectivization.ind with
  | h f hf =>
    rw [projectivizeEquiv_mk, mk_incident_iff, mk_incident_iff]
    exact covector_motion_mem hDim A C f

/-- Restrict the inverse dual map to the two pencil coefficient spaces. -/
def pencilMotionEquiv (hDim : finrank ℝ V = 3) (A : V ≃ₗ[ℝ] V) (C : Projectivization ℝ V) :
    (dualLine hDim C).val ≃ₗ[ℝ] (dualLine hDim (projectivizeEquiv A C)).val := by
  let S := (dualLine hDim C).val
  let T := (dualLine hDim (projectivizeEquiv A C)).val
  let F : S →ₗ[ℝ] T := (A.symm.dualMap.toLinearMap.comp S.subtype).codRestrict T fun f =>
    (covector_motion_mem hDim A C f.val).mpr f.property
  have hF : Function.Injective F := fun f g h => Subtype.ext (A.symm.dualMap.injective (congrArg Subtype.val h))
  have hd : finrank ℝ S = finrank ℝ T := (dualLine hDim C).property.trans (dualLine hDim (projectivizeEquiv A C)).property.symm
  exact LinearEquiv.ofInjectiveOfFinrankEq (K := ℝ) (V := S) (V' := T) F hF hd

private theorem pencilMotionEquiv_apply (hDim : finrank ℝ V = 3) (A : V ≃ₗ[ℝ] V) (C : Projectivization ℝ V)
    (f : (dualLine hDim C).val) : (pencilMotionEquiv hDim A C f).val = A.symm.dualMap f.val := by
  change (((pencilMotionEquiv hDim A C).toLinearMap f).val) = _
  rw [pencilMotionEquiv, LinearEquiv.coe_ofInjectiveOfFinrankEq]
  rfl

/-- The restricted pencil motion sends actual projective equation classes by the ambient dual motion. -/
theorem pencilMotion_embed (hDim : finrank ℝ V = 3) (A : V ≃ₗ[ℝ] V) (C : Projectivization ℝ V)
    (F : Projectivization ℝ (dualLine hDim C).val) :
    embedPoint (dualLine hDim (projectivizeEquiv A C)) (projectivizeEquiv (pencilMotionEquiv hDim A C) F) =
      projectivizeEquiv A.symm.dualMap (embedPoint (dualLine hDim C) F) := by
  induction F using Projectivization.ind with
  | h f hf =>
    simp only [projectivizeEquiv_mk, embedPoint, Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul]; exact (pencilMotionEquiv_apply hDim A C f).symm⟩

omit [FiniteDimensional ℝ V] in
/-- The cross ratio of any four points of the old row is unchanged in the image row. -/
theorem lineMotion_crossRatio (A : V ≃ₗ[ℝ] V) (L : Line V) (b : Basis (Fin 2) ℝ L.val)
    (b' : Basis (Fin 2) ℝ (lineMotion A L).val) (P : Fin 4 → Projectivization ℝ L.val) (hP : Function.Injective P) :
    let e := lineMotionEquiv A L
    lineCrossRatio b' (projectivizeEquiv e ∘ P) ((projectivizeEquiv e).injective.comp hP) = lineCrossRatio b P hP :=
  lineCrossRatio_equiv b b' (lineMotionEquiv A L) P hP

/-- The cross ratio of any four members of the old pencil is unchanged in the image pencil. -/
theorem pencilMotion_crossRatio (hDim : finrank ℝ V = 3) (A : V ≃ₗ[ℝ] V) (C : Projectivization ℝ V)
    (b : Basis (Fin 2) ℝ (dualLine hDim C).val) (b' : Basis (Fin 2) ℝ (dualLine hDim (projectivizeEquiv A C)).val)
    (P : Fin 4 → Projectivization ℝ (dualLine hDim C).val) (hP : Function.Injective P) :
    let E : Projectivization ℝ (dualLine hDim C).val ≃ Projectivization ℝ (dualLine hDim (projectivizeEquiv A C)).val :=
      projectivizeEquiv (W := (dualLine hDim C).val) (U := (dualLine hDim (projectivizeEquiv A C)).val) (pencilMotionEquiv hDim A C)
    lineCrossRatio b' (E ∘ P) (E.injective.comp hP) = lineCrossRatio b P hP :=
  lineCrossRatio_equiv (W := (dualLine hDim C).val) (U := (dualLine hDim (projectivizeEquiv A C)).val)
    b b' (pencilMotionEquiv hDim A C) P hP

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveDualMotion

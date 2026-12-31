import MathLibrary.AffineProjectiveGeometry.PencilParameterSpaces
import Mathlib.LinearAlgebra.Dual.Basis

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveJoiningAndSection

open Module ProjectivePlaneDuality ProjectiveDualJoins ProjectiveDualTransversal PencilParameterSpaces

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

attribute [local simp] Matrix.cons_val_two

/-- Math Workspace anchor: h-dfa475346fd28e54. Joining to an exterior center identifies
the entire point row with the center's entire pencil. -/
def centerJoin (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val) :
    PointRow L ≃ PencilAt (Projectivization.mk ℝ c hc) :=
  (pointRowParameters L).symm.trans
    ((projectivizeEquiv (pencilEquiv b L hc hcL)).trans
      (pencilParameters (dimension_of_basis b) (Projectivization.mk ℝ c hc)).symm)

private theorem centerJoin_parameter (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val)
    (P : PointRow L) :
    pencilParameters (dimension_of_basis b) (Projectivization.mk ℝ c hc) (centerJoin b L hc hcL P) =
      projectivizeEquiv (pencilEquiv b L hc hcL) ((pointRowParameters L).symm P) := by
  unfold centerJoin
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

private theorem centerSection_parameter (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val)
    (M : PencilAt (Projectivization.mk ℝ c hc)) :
    (pointRowParameters L).symm ((centerJoin b L hc hcL).symm M) =
      projectivizeEquiv (pencilEquiv b L hc hcL).symm
        (pencilParameters (dimension_of_basis b) (Projectivization.mk ℝ c hc) M) := by
  unfold centerJoin
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

/-- The image pencil member is incident with the original point. -/
theorem centerJoin_incident (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val)
    (P : PointRow L) : Incident P.val (centerJoin b L hc hcL P).val := by
  let C := Projectivization.mk ℝ c hc
  let K := dualLine (dimension_of_basis b) C
  let Z := (pointRowParameters L).symm P
  let M := centerJoin b L hc hcL P
  let e : L.val ≃ₗ[ℝ] K.val := pencilEquiv b L hc hcL
  let R : Projectivization ℝ K.val := projectivizeEquiv (W := L.val) (U := K.val) e Z
  have he : pencilParameters (dimension_of_basis b) C M = R := centerJoin_parameter b L hc hcL P
  have hDual : embedPoint K R = dualPoint (dimension_of_basis b) M.val := by
    rw [← he]
    exact pencilParameters_embed _ _ M
  have hPoint : embedPoint L Z = P.val := by
    rw [show Z = liftPoint L P.val P.property from rfl, embedPoint_liftPoint]
  have hI := (transversal_intersection b L hc hcL Z (embedPoint K R)).mpr rfl
  rw [hPoint, hDual] at hI
  exact (incident_dual_iff (dimension_of_basis b) P.val M.val).mpr hI.1

/-- The join is the unique line incident with both the exterior center and the given point. -/
theorem centerJoin_unique (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val)
    (P : PointRow L) (M : Line V) :
    Incident (Projectivization.mk ℝ c hc) M ∧ Incident P.val M ↔ M = (centerJoin b L hc hcL P).val := by
  let C := Projectivization.mk ℝ c hc
  let N := centerJoin b L hc hcL P
  have hCP : C ≠ P.val := by
    intro he
    apply hcL
    apply (mk_incident_iff hc L).mp
    change Incident C L
    rw [he]
    exact P.property
  have hN : Incident C N.val ∧ Incident P.val N.val := ⟨N.property, centerJoin_incident b L hc hcL P⟩
  obtain ⟨T, _, hu⟩ := exists_unique_joinLine hCP
  exact ⟨fun hm => (hu M hm).trans (hu N.val hN).symm, by rintro rfl; exact hN⟩

/-- The inverse of joining is precisely intersection with the base line. -/
theorem centerSection_unique (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val)
    (M : PencilAt (Projectivization.mk ℝ c hc)) (P : Projectivization ℝ V) :
    Incident P M.val ∧ Incident P L ↔ P = ((centerJoin b L hc hcL).symm M).val := by
  let j := centerJoin b L hc hcL
  let X := j.symm M
  have hne : M.val ≠ L := by
    intro he
    exact hcL ((mk_incident_iff hc L).mp (he ▸ M.property))
  have hXM : Incident X.val M.val := by
    have h := centerJoin_incident b L hc hcL X
    change Incident X.val (j X).val at h
    rw [show j X = M from j.apply_symm_apply M] at h
    exact h
  have hX := And.intro hXM X.property
  obtain ⟨T, _, hu⟩ := exists_unique_intersection (dimension_of_basis b) hne
  exact ⟨fun hp => (hu P hp).trans (hu X.val hX).symm, by rintro rfl; exact hX⟩

/-- In their two-dimensional parameter spaces, the point-to-pencil join is a projective correspondence. -/
theorem centerJoin_projective (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val) :
    IsProjectiveCorrespondence (fun P => pencilParameters (dimension_of_basis b) (Projectivization.mk ℝ c hc)
      (centerJoin b L hc hcL (pointRowParameters L P))) := by
  refine ⟨L.property, (dualLine (dimension_of_basis b) (Projectivization.mk ℝ c hc)).property,
    pencilEquiv b L hc hcL, ?_⟩
  funext P
  rw [centerJoin_parameter, Equiv.symm_apply_apply]

/-- Projection between two lines avoiding the center is joining followed by section. -/
def centralProjection (b : Basis (Fin 3) ℝ V) (L M : Line V) {c : V} (hc : c ≠ 0)
    (hcL : c ∉ L.val) (hcM : c ∉ M.val) : PointRow L ≃ PointRow M :=
  (centerJoin b L hc hcL).trans (centerJoin b M hc hcM).symm

/-- Each image of the central projection is the unique intersection of the center join with the target line. -/
theorem centralProjection_incident (b : Basis (Fin 3) ℝ V) (L M : Line V) {c : V} (hc : c ≠ 0)
    (hcL : c ∉ L.val) (hcM : c ∉ M.val) (P : PointRow L) (Q : Projectivization ℝ V) :
    Incident Q (centerJoin b L hc hcL P).val ∧ Incident Q M ↔ Q = (centralProjection b L M hc hcL hcM P).val :=
  centerSection_unique b M hc hcM (centerJoin b L hc hcL P) Q

private theorem projectivize_comp {W U T : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] (e : W ≃ₗ[ℝ] U) (f : U ≃ₗ[ℝ] T) (P : Projectivization ℝ W) :
    projectivizeEquiv (e.trans f) P = projectivizeEquiv f (projectivizeEquiv e P) := by
  induction P using Projectivization.ind with
  | h w hw => rw [projectivizeEquiv_mk, projectivizeEquiv_mk, projectivizeEquiv_mk]; rfl

/-- The projection between two base lines is induced by the composite of the two corresponding linear maps. -/
theorem centralProjection_projective (b : Basis (Fin 3) ℝ V) (L M : Line V) {c : V} (hc : c ≠ 0)
    (hcL : c ∉ L.val) (hcM : c ∉ M.val) : IsProjectiveCorrespondence
      (fun P => (pointRowParameters M).symm (centralProjection b L M hc hcL hcM (pointRowParameters L P))) := by
  refine ⟨L.property, M.property, (pencilEquiv b L hc hcL).trans (pencilEquiv b M hc hcM).symm, ?_⟩
  funext P
  unfold centralProjection
  rw [Equiv.trans_apply, centerSection_parameter, centerJoin_parameter, Equiv.symm_apply_apply]
  exact (projectivize_comp (W := L.val) (U := (dualLine (dimension_of_basis b) (Projectivization.mk ℝ c hc)).val)
    (T := M.val) (pencilEquiv b L hc hcL) (pencilEquiv b M hc hcM).symm P).symm

omit [FiniteDimensional ℝ V] in
/-- A basis of the base line followed by any exterior center representative is an ambient basis. -/
theorem exists_adapted_basis (hDim : finrank ℝ V = 3) (L : Line V) {c : V} (hcL : c ∉ L.val)
    (u : Basis (Fin 2) ℝ L.val) : ∃ b : Basis (Fin 3) ℝ V, b 0 = (u 0).val ∧ b 1 = (u 1).val ∧ b 2 = c := by
  let w : Fin 2 → V := L.val.subtype ∘ u
  have hW : LinearIndependent ℝ w := u.linearIndependent.map' L.val.subtype L.val.ker_subtype
  have hspan : Submodule.span ℝ (Set.range w) ≤ L.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (u i).property
  have hFamily : LinearIndependent ℝ (Fin.snoc w c) :=
    linearIndependent_fin_snoc.mpr ⟨hW, fun he => hcL (hspan he)⟩
  have hCard : Fintype.card (Fin 3) = finrank ℝ V := by rw [hDim, Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hFamily hCard
  have he : (b : Fin 3 → V) = Fin.snoc w c := coe_basisOfLinearIndependentOfCardEqFinrank hFamily hCard
  exact ⟨b, congrFun he 0, congrFun he 1, congrFun he 2⟩

/-- In the adapted dual basis the join functional has coefficients `(-t,s,0)`. -/
theorem adapted_pencil_coefficients (b : Basis (Fin 3) ℝ V) (L : Line V)
    (hu : b 0 ∈ L.val) (hv : b 1 ∈ L.val) (hc : b 2 ∉ L.val) (s t : ℝ) :
    let w : L.val := ⟨s • b 0 + t • b 1, L.val.add_mem (L.val.smul_mem s hu) (L.val.smul_mem t hv)⟩
    (pencilEquiv b L (b.ne_zero 2) hc w).val = -t • b.dualBasis 0 + s • b.dualBasis 1 := by
  dsimp only
  apply b.ext
  intro i
  rw [pencilEquiv_apply, Basis.det_apply, Matrix.det_fin_three]
  fin_cases i <;>
    norm_num [Basis.toMatrix_apply, Basis.repr_self, Finsupp.single_apply, Basis.dualBasis_apply_self,
      map_add, map_smul, smul_eq_mul, Fin.ext_iff]

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveJoiningAndSection

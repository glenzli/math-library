import MathLibrary.AffineProjectiveGeometry.ProjectivePlaneDuality

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveDualJoins

open Module ProjectivePlaneDuality

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem join_finrank {P Q : Projectivization ℝ V} (hn : P ≠ Q) :
    finrank ℝ (P.submodule ⊔ Q.submodule : Submodule ℝ V) = 2 := by
  have hp := Submodule.isAtom_iff_finrank_eq_one.mpr P.finrank_submodule
  have hq := Submodule.isAtom_iff_finrank_eq_one.mpr Q.finrank_submodule
  have hdisjoint := hp.disjoint_of_ne hq (fun he => hn (Projectivization.submodule_injective he))
  have h := Submodule.finrank_sup_add_finrank_inf_eq P.submodule Q.submodule
  rw [hdisjoint.eq_bot, finrank_bot, add_zero, P.finrank_submodule, Q.finrank_submodule] at h
  exact h

/-- The line joining two distinct projective points. -/
def joinLine (P Q : Projectivization ℝ V) (h : P ≠ Q) : Line V :=
  ⟨P.submodule ⊔ Q.submodule, join_finrank h⟩

/-- Both defining points are incident with their join. -/
theorem joinLine_incident {P Q : Projectivization ℝ V} (h : P ≠ Q) :
    Incident P (joinLine P Q h) ∧ Incident Q (joinLine P Q h) := by
  simp only [incident_iff_le]
  exact ⟨le_sup_left, le_sup_right⟩

variable [FiniteDimensional ℝ V]

/-- The join is the only line through its defining points. -/
theorem eq_joinLine_of_incident {P Q : Projectivization ℝ V} (h : P ≠ Q) (L : Line V)
    (hP : Incident P L) (hQ : Incident Q L) : L = joinLine P Q h := by
  apply Subtype.ext
  change L.val = P.submodule ⊔ Q.submodule
  refine (Submodule.eq_of_le_of_finrank_le (sup_le ((incident_iff_le _ _).mp hP) ((incident_iff_le _ _).mp hQ)) ?_).symm
  rw [L.property, join_finrank h]

/-- Any different pair of points determines a unique projective line. -/
theorem exists_unique_joinLine {P Q : Projectivization ℝ V} (h : P ≠ Q) : ∃! L : Line V, Incident P L ∧ Incident Q L :=
  ⟨joinLine P Q h, joinLine_incident h, fun L hL => eq_joinLine_of_incident h L hL.1 hL.2⟩

/-- The two dual lines of distinct points meet exactly at the dual point of their join. -/
theorem dualLines_common_iff (hDim : finrank ℝ V = 3) {P Q : Projectivization ℝ V} (hPQ : P ≠ Q)
    (S : Projectivization ℝ (Dual ℝ V)) :
    Incident S (dualLine hDim P) ∧ Incident S (dualLine hDim Q) ↔ S = dualPoint hDim (joinLine P Q hPQ) := by
  constructor
  · rintro ⟨hP, hQ⟩
    let L := (dualPointEquiv hDim).symm S
    have hL : dualPoint hDim L = S := (dualPointEquiv hDim).apply_symm_apply S
    have hPL : Incident P L := (incident_dual_iff hDim P L).mpr (hL.symm ▸ hP)
    have hQL : Incident Q L := (incident_dual_iff hDim Q L).mpr (hL.symm ▸ hQ)
    exact hL.symm.trans (congrArg (dualPoint hDim) (eq_joinLine_of_incident hPQ L hPL hQL))
  · rintro rfl
    have h := joinLine_incident hPQ
    exact ⟨(incident_dual_iff hDim _ _).mp h.1, (incident_dual_iff hDim _ _).mp h.2⟩

/-- Math Workspace anchor: h-14d28d907f7aa997. The intersection of two dual lines is the dual point of the join. -/
theorem dualLines_inter_eq_singleton (hDim : finrank ℝ V = 3) {P Q : Projectivization ℝ V} (hPQ : P ≠ Q) :
    ((dualLine hDim P).val.projectivization : Set (Projectivization ℝ (Dual ℝ V))) ∩
      (dualLine hDim Q).val.projectivization = {dualPoint hDim (joinLine P Q hPQ)} := by
  ext S
  exact dualLines_common_iff hDim hPQ S

/-- Distinct primal lines give distinct dual points. -/
theorem dualPoints_ne (hDim : finrank ℝ V = 3) {L M : Line V} (h : L ≠ M) : dualPoint hDim L ≠ dualPoint hDim M :=
  (dualPointEquiv hDim).injective.ne h

/-- A common point dualizes precisely to the join of the two dual points. -/
theorem incidents_iff_dual_join (hDim : finrank ℝ V = 3) {L M : Line V} (hLM : L ≠ M) (R : Projectivization ℝ V) :
    Incident R L ∧ Incident R M ↔ dualLine hDim R = joinLine (dualPoint hDim L) (dualPoint hDim M) (dualPoints_ne hDim hLM) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact eq_joinLine_of_incident (dualPoints_ne hDim hLM) _ ((incident_dual_iff hDim _ _).mp h₁)
      ((incident_dual_iff hDim _ _).mp h₂)
  · intro he
    have hi := joinLine_incident (dualPoints_ne hDim hLM)
    rw [← he] at hi
    exact ⟨(incident_dual_iff hDim _ _).mpr hi.1, (incident_dual_iff hDim _ _).mpr hi.2⟩

/-- Distinct projective lines have a unique common point. -/
theorem exists_unique_intersection (hDim : finrank ℝ V = 3) {L M : Line V} (hLM : L ≠ M) :
    ∃! R : Projectivization ℝ V, Incident R L ∧ Incident R M := by
  obtain ⟨R, hR⟩ := (dualLine_bijective hDim).surjective (joinLine (dualPoint hDim L) (dualPoint hDim M) (dualPoints_ne hDim hLM))
  refine ⟨R, (incidents_iff_dual_join hDim hLM R).mpr hR, ?_⟩
  intro S hS
  exact (dualLine_bijective hDim).injective (((incidents_iff_dual_join hDim hLM S).mp hS).trans hR.symm)

/-- The points of a line give exactly the family of dual lines through its dual point. -/
theorem line_points_dual_image (hDim : finrank ℝ V = 3) (L : Line V) :
    (dualLine hDim) '' (L.val.projectivization : Set (Projectivization ℝ V)) =
      {M : Line (Dual ℝ V) | Incident (dualPoint hDim L) M} := by
  ext M
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact (incident_dual_iff hDim P L).mp hP
  · intro hM
    obtain ⟨P, rfl⟩ := (dualLine_bijective hDim).surjective M
    exact ⟨P, (incident_dual_iff hDim P L).mpr hM, rfl⟩

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveDualJoins

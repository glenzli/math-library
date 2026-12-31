import MathLibrary.AffineProjectiveGeometry.PencilCrossRatioCorrespondence

namespace MathLibrary.AffineProjectiveGeometry.PencilDualProjectionExercise

open Module ProjectivePlaneDuality ProjectiveDualJoins ProjectiveDualTransversal
open PencilParameterSpaces ProjectiveJoiningAndSection PencilCrossRatioDefinition PencilCrossRatioCorrespondence

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The dual of the projection center misses the dual point of every base line avoiding the center. -/
theorem dual_section_avoids (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val) :
    ¬ Incident (dualPoint (dimension_of_basis b) L) (dualLine (dimension_of_basis b) (Projectivization.mk ℝ c hc)) :=
  fun h => hcL ((mk_incident_iff hc L).mp ((incident_dual_iff (dimension_of_basis b) _ _).mpr h))

/-- The intermediate point in the dual construction is the dual of the original join `CX`. -/
def dualPivot (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val)
    (X : PointRow L) : Projectivization ℝ (Dual ℝ V) :=
  dualPoint (dimension_of_basis b) (centerJoin b L hc hcL X).val

/-- The first step meets `Xᵛ` with `Cᵛ` at exactly the specified dual point. -/
theorem dual_first_intersection (b : Basis (Fin 3) ℝ V) (L : Line V) {c : V} (hc : c ≠ 0) (hcL : c ∉ L.val)
    (X : PointRow L) (Q : Projectivization ℝ (Dual ℝ V)) :
    Incident Q (dualLine (dimension_of_basis b) X.val) ∧
      Incident Q (dualLine (dimension_of_basis b) (Projectivization.mk ℝ c hc)) ↔ Q = dualPivot b L hc hcL X := by
  let hd := dimension_of_basis b
  let C := Projectivization.mk ℝ c hc
  let M := centerJoin b L hc hcL X
  let R := dualPivot b L hc hcL X
  have hn : dualLine hd X.val ≠ dualLine hd C := by
    intro he
    have hx := (incident_dual_iff hd X.val L).mp X.property
    rw [he] at hx
    exact dual_section_avoids b L hc hcL hx
  have hR : Incident R (dualLine hd X.val) ∧ Incident R (dualLine hd C) :=
    ⟨(incident_dual_iff hd X.val M.val).mp (centerJoin_incident b L hc hcL X),
      (incident_dual_iff hd C M.val).mp M.property⟩
  obtain ⟨S, _, hu⟩ := exists_unique_intersection (dual_dimension hd) hn
  exact ⟨fun h => (hu Q h).trans (hu R hR).symm, by rintro rfl; exact hR⟩

/-- The second step joins the intermediate point to `L₂ᵛ` and obtains precisely the dual of the projected point. -/
theorem dual_second_join (b : Basis (Fin 3) ℝ V) (L₁ L₂ : Line V) {c : V} (hc : c ≠ 0)
    (hc₁ : c ∉ L₁.val) (hc₂ : c ∉ L₂.val) (X : PointRow L₁) (M : Line (Dual ℝ V)) :
    Incident (dualPivot b L₁ hc hc₁ X) M ∧ Incident (dualPoint (dimension_of_basis b) L₂) M ↔
      M = dualLine (dimension_of_basis b) (centralProjection b L₁ L₂ hc hc₁ hc₂ X).val := by
  let hd := dimension_of_basis b
  let Y := centralProjection b L₁ L₂ hc hc₁ hc₂ X
  let R := dualPivot b L₁ hc hc₁ X
  let N := centerJoin b L₁ hc hc₁ X
  have hn : R ≠ dualPoint hd L₂ := by
    intro he
    have he' : N.val = L₂ := (dualPointEquiv hd).injective he
    exact hc₂ ((mk_incident_iff hc L₂).mp (he' ▸ N.property))
  have hi := (centralProjection_incident b L₁ L₂ hc hc₁ hc₂ X Y.val).mpr rfl
  have hdY : Incident R (dualLine hd Y.val) ∧ Incident (dualPoint hd L₂) (dualLine hd Y.val) :=
    ⟨(incident_dual_iff hd Y.val N.val).mp hi.1, (incident_dual_iff hd Y.val L₂).mp hi.2⟩
  obtain ⟨T, _, hu⟩ := exists_unique_joinLine hn
  exact ⟨fun hM => (hu M hM).trans (hu _ hdY).symm, by rintro rfl; exact hdY⟩

/-- The two dual pencils share precisely the dual line of the intersection of their original base lines. -/
theorem common_dual_member (hDim : finrank ℝ V = 3) (L₁ L₂ : Line V) (hne : L₁ ≠ L₂)
    (S : Projectivization ℝ V) (hS₁ : Incident S L₁) (hS₂ : Incident S L₂) (M : Line (Dual ℝ V)) :
    Incident (dualPoint hDim L₁) M ∧ Incident (dualPoint hDim L₂) M ↔ M = dualLine hDim S := by
  have hne' : dualPoint hDim L₁ ≠ dualPoint hDim L₂ := (dualPointEquiv hDim).injective.ne hne
  have hS : Incident (dualPoint hDim L₁) (dualLine hDim S) ∧ Incident (dualPoint hDim L₂) (dualLine hDim S) :=
    ⟨(incident_dual_iff hDim S L₁).mp hS₁, (incident_dual_iff hDim S L₂).mp hS₂⟩
  obtain ⟨N, _, hu⟩ := exists_unique_joinLine hne'
  exact ⟨fun hM => (hu M hM).trans (hu _ hS).symm, by rintro rfl; exact hS⟩

/-- The common member of the dual pencils is fixed by the correspondence. -/
theorem common_dual_member_fixed (b : Basis (Fin 3) ℝ V) (L₁ L₂ : Line V) {c : V} (hc : c ≠ 0)
    (hc₁ : c ∉ L₁.val) (hc₂ : c ∉ L₂.val) (S : Projectivization ℝ V) (hS₁ : Incident S L₁) (hS₂ : Incident S L₂) :
    dualLine (dimension_of_basis b) (centralProjection b L₁ L₂ hc hc₁ hc₂ ⟨S, hS₁⟩).val =
      dualLine (dimension_of_basis b) S := by
  have he := (centralProjection_incident b L₁ L₂ hc hc₁ hc₂ ⟨S, hS₁⟩ S).mp
    ⟨centerJoin_incident b L₁ hc hc₁ ⟨S, hS₁⟩, hS₂⟩
  rw [← he]

/-- Math Workspace anchor: h-1f2364f4706bc20a. The two actual steps through the dual section
both preserve the ordered cross ratio. -/
theorem dual_projection_crossRatio (b : Basis (Fin 3) ℝ V) (L₁ L₂ : Line V) {c : V} (hc : c ≠ 0)
    (hc₁ : c ∉ L₁.val) (hc₂ : c ∉ L₂.val) (P : Fin 4 → PointRow L₁) (hP : Function.Injective P)
    (b₁ : Basis (Fin 2) ℝ L₁.val) (b₂ : Basis (Fin 2) ℝ L₂.val)
    (bK : Basis (Fin 2) ℝ (dualLine (dimension_of_basis b) (Projectivization.mk ℝ c hc)).val)
    (d₁ : Basis (Fin 2) ℝ (dualLine (dual_dimension (dimension_of_basis b)) (dualPoint (dimension_of_basis b) L₁)).val)
    (d₂ : Basis (Fin 2) ℝ (dualLine (dual_dimension (dimension_of_basis b)) (dualPoint (dimension_of_basis b) L₂)).val) :
    let hd := dimension_of_basis b
    let K := dualLine hd (Projectivization.mk ℝ c hc)
    let F := centralProjection b L₁ L₂ hc hc₁ hc₂
    let D₁ := rowDualPencil hd L₁ ∘ P
    let D₂ := rowDualPencil hd L₂ ∘ F ∘ P
    ∃ (R : Fin 4 → Projectivization ℝ K.val) (hR : Function.Injective R),
      (∀ i, embedPoint K (R i) = dualPivot b L₁ hc hc₁ (P i)) ∧
        pencilCrossRatio (dual_dimension hd) (dualPoint hd L₁) d₁ D₁ ((rowDualPencil hd L₁).injective.comp hP) =
          lineCrossRatio bK R hR ∧
        lineCrossRatio bK R hR = pencilCrossRatio (dual_dimension hd) (dualPoint hd L₂) d₂ D₂
          ((rowDualPencil hd L₂).injective.comp (F.injective.comp hP)) := by
  let hd := dimension_of_basis b
  let K := dualLine hd (Projectivization.mk ℝ c hc)
  let F := centralProjection b L₁ L₂ hc hc₁ hc₂
  let Y : Fin 4 → PointRow L₂ := F ∘ P
  have hY : Function.Injective Y := F.injective.comp hP
  obtain ⟨R, hR, hRI, hRC⟩ := transversal_crossRatio b L₁ K (dual_section_avoids b L₁ hc hc₁)
    (fun i => (P i).val) (Subtype.coe_injective.comp hP) (fun i => (P i).property) b₁ bK
  obtain ⟨S, hS, hSI, hSC⟩ := transversal_crossRatio b L₂ K (dual_section_avoids b L₂ hc hc₂)
    (fun i => (Y i).val) (Subtype.coe_injective.comp hY) (fun i => (Y i).property) b₂ bK
  have hPivot (i : Fin 4) : embedPoint K (R i) = dualPivot b L₁ hc hc₁ (P i) := by
    symm
    exact (hRI i _).mp ((dual_first_intersection b L₁ hc hc₁ (P i) _).mpr rfl)
  have hSame : S = R := by
    funext i
    apply Projectivization.map_injective K.val.subtype Subtype.coe_injective
    change embedPoint K (S i) = embedPoint K (R i)
    rw [hPivot]
    symm
    apply (hSI i _).mp
    exact ⟨((dual_second_join b L₁ L₂ hc hc₁ hc₂ (P i) _).mpr rfl).1,
      ((dual_first_intersection b L₁ hc hc₁ (P i) _).mpr rfl).2⟩
  subst S
  refine ⟨R, hR, hPivot, ?_, ?_⟩
  · exact (crossRatio_dualPencil hd L₁ b₁ d₁ P hP).trans hRC.symm
  · exact hSC.trans (crossRatio_dualPencil hd L₂ b₂ d₂ Y hY).symm

end

end MathLibrary.AffineProjectiveGeometry.PencilDualProjectionExercise

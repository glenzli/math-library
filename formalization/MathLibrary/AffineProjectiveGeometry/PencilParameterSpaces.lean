import MathLibrary.AffineProjectiveGeometry.ProjectiveDualTransversal

namespace MathLibrary.AffineProjectiveGeometry.PencilParameterSpaces

open Module ProjectivePlaneDuality
open ProjectiveDualTransversal (embedPoint embedPoint_incident liftPoint embedPoint_liftPoint)

noncomputable section

section RowsAndPencils

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Math Workspace anchor: h-68c9b9830e5472bf. A point row consists of all projective points on its line. -/
abbrev PointRow (L : Line V) := {P : Projectivization ℝ V // Incident P L}

/-- The pencil at a point is the collection of all projective lines through that point. -/
abbrev PencilAt (C : Projectivization ℝ V) := {L : Line V // Incident C L}

/-- The point row is precisely the projectivization of the underlying two-dimensional subspace. -/
def pointRowParameters (L : Line V) : Projectivization ℝ L.val ≃ PointRow L where
  toFun P := ⟨embedPoint L P, embedPoint_incident L P⟩
  invFun P := liftPoint L P.val P.property
  left_inv P := (Projectivization.map_injective L.val.subtype Subtype.coe_injective)
    (embedPoint_liftPoint L (embedPoint L P) (embedPoint_incident L P))
  right_inv P := Subtype.ext (embedPoint_liftPoint L P.val P.property)

@[simp] theorem pointRowParameters_apply (L : Line V) (P : Projectivization ℝ L.val) :
    (pointRowParameters L P).val = embedPoint L P := rfl

@[simp] theorem pointRowParameters_symm_apply (L : Line V) (P : PointRow L) :
    (pointRowParameters L).symm P = liftPoint L P.val P.property := rfl

variable [FiniteDimensional ℝ V]

/-- The pencil at `C` is the point row of its dual line, via the actual dual point of each member. -/
def pencilAsDualRow (hDim : finrank ℝ V = 3) (C : Projectivization ℝ V) :
    PencilAt C ≃ PointRow (dualLine hDim C) :=
  (dualPointEquiv hDim).subtypeEquiv (incident_dual_iff hDim C)

/-- Parameterize the pencil at `C` by projective classes of functionals vanishing on `C`. -/
def pencilParameters (hDim : finrank ℝ V = 3) (C : Projectivization ℝ V) :
    PencilAt C ≃ Projectivization ℝ (dualLine hDim C).val :=
  (pencilAsDualRow hDim C).trans (pointRowParameters (dualLine hDim C)).symm

/-- Embedding the parameter of a pencil member into the full dual plane gives its dual point. -/
theorem pencilParameters_embed (hDim : finrank ℝ V = 3) (C : Projectivization ℝ V) (M : PencilAt C) :
    embedPoint (dualLine hDim C) (pencilParameters hDim C M) = dualPoint hDim M.val := by
  change embedPoint (dualLine hDim C)
    ((pointRowParameters (dualLine hDim C)).symm (pencilAsDualRow hDim C M)) = _
  rw [pointRowParameters_symm_apply, embedPoint_liftPoint]
  rfl

/-- With a representative `c`, the pencil coefficients are exactly the projective points of `(ℝ ∙ c)°`. -/
theorem pencil_dual_image_mk (hDim : finrank ℝ V = 3) {c : V} (hc : c ≠ 0) :
    (dualPoint hDim) '' {L : Line V | Incident (Projectivization.mk ℝ c hc) L} =
      ((ℝ ∙ c).dualAnnihilator.projectivization : Set (Projectivization ℝ (Dual ℝ V))) := by
  rw [← dualLine_mk hDim hc]
  ext Q
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact (incident_dual_iff hDim _ _).mp hL
  · intro h
    obtain ⟨M, rfl⟩ := (dualPointEquiv hDim).surjective Q
    exact ⟨M, (incident_dual_iff hDim _ _).mpr h, rfl⟩

end RowsAndPencils

section ProjectiveMaps

variable {W U : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]

/-- A linear equivalence induces an equivalence between the projective point spaces. -/
def projectivizeEquiv (e : W ≃ₗ[ℝ] U) : Projectivization ℝ W ≃ Projectivization ℝ U where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv P := by
    induction P using Projectivization.ind with
    | h w hw =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simp⟩
  right_inv P := by
    induction P using Projectivization.ind with
    | h w hw =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simp⟩

/-- Math Workspace anchor: h-5594adfc7d20df9a. A projective correspondence of line spaces
is induced by an actual linear equivalence. -/
def IsProjectiveCorrespondence (f : Projectivization ℝ W → Projectivization ℝ U) : Prop :=
  finrank ℝ W = 2 ∧ finrank ℝ U = 2 ∧ ∃ e : W ≃ₗ[ℝ] U, f = projectivizeEquiv e

/-- The projectivization of a linear equivalence of two-dimensional spaces is a projective correspondence. -/
theorem isProjectiveCorrespondence_projectivize (hW : finrank ℝ W = 2) (hU : finrank ℝ U = 2) (e : W ≃ₗ[ℝ] U) :
    IsProjectiveCorrespondence (projectivizeEquiv e) := ⟨hW, hU, e, rfl⟩

/-- The induced correspondence sends `[w]` to `[e w]` on every nonzero representative. -/
theorem projectivizeEquiv_mk (e : W ≃ₗ[ℝ] U) {w : W} (hw : w ≠ 0) :
    projectivizeEquiv e (Projectivization.mk ℝ w hw) = Projectivization.mk ℝ (e w) (map_zero e ▸ e.injective.ne hw) :=
  Projectivization.map_mk e.toLinearMap e.injective w hw

/-- Every projective correspondence is a bijection of actual projective spaces. -/
theorem IsProjectiveCorrespondence.bijective {f : Projectivization ℝ W → Projectivization ℝ U}
    (h : IsProjectiveCorrespondence f) : Function.Bijective f := by
  obtain ⟨_, _, e, rfl⟩ := h
  exact (projectivizeEquiv e).bijective

end ProjectiveMaps

end

end MathLibrary.AffineProjectiveGeometry.PencilParameterSpaces

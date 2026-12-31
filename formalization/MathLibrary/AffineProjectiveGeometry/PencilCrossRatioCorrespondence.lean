import MathLibrary.AffineProjectiveGeometry.PencilCrossRatioDefinition
import MathLibrary.AffineProjectiveGeometry.ProjectiveJoiningAndSection

namespace MathLibrary.AffineProjectiveGeometry.PencilCrossRatioCorrespondence

open Module ProjectivePlaneDuality ProjectiveDualTransversal PencilParameterSpaces
open ProjectiveJoiningAndSection PencilCrossRatioDefinition

noncomputable section

private theorem lineCrossRatio_congr {W : Type*} [AddCommGroup W] [Module ℝ W] (b : Basis (Fin 2) ℝ W)
    {P Q : Fin 4 → Projectivization ℝ W} {hP : Function.Injective P} {hQ : Function.Injective Q}
    (he : P = Q) : lineCrossRatio b P hP = lineCrossRatio b Q hQ := by
  subst Q
  rfl

/-- Math Workspace anchor: h-adce6e39cdc2bebe. A projective correspondence preserves the
cross ratio of any four distinct points, in order. -/
theorem crossRatio_projective {W U : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (b : Basis (Fin 2) ℝ W) (c : Basis (Fin 2) ℝ U) {F : Projectivization ℝ W → Projectivization ℝ U}
    (hF : IsProjectiveCorrespondence F) (P : Fin 4 → Projectivization ℝ W) (hP : Function.Injective P) :
    lineCrossRatio c (F ∘ P) (hF.bijective.injective.comp hP) = lineCrossRatio b P hP := by
  obtain ⟨_, _, e, rfl⟩ := hF
  exact lineCrossRatio_equiv b c e P hP

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem section_coordinates (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0) (hqL : q ∉ L.val)
    (M : PencilAt (Projectivization.mk ℝ q hq)) :
    (pointRowParameters L).symm ((centerJoin b L hq hqL).symm M) =
      projectivizeEquiv (pencilEquiv b L hq hqL).symm
        (pencilParameters (dimension_of_basis b) (Projectivization.mk ℝ q hq) M) := by
  unfold centerJoin
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

/-- The ordered cross ratio of four pencil lines equals the ordered cross ratio of their section. -/
theorem crossRatio_section (b : Basis (Fin 3) ℝ V) (L : Line V) {q : V} (hq : q ≠ 0) (hqL : q ∉ L.val)
    (bL : Basis (Fin 2) ℝ L.val)
    (bK : Basis (Fin 2) ℝ (dualLine (dimension_of_basis b) (Projectivization.mk ℝ q hq)).val)
    (M : Fin 4 → PencilAt (Projectivization.mk ℝ q hq)) (hM : Function.Injective M) :
    let S := (centerJoin b L hq hqL).symm
    pointRowCrossRatio L bL (S ∘ M) (S.injective.comp hM) = pencilCrossRatio (dimension_of_basis b) _ bK M hM := by
  dsimp only
  unfold pointRowCrossRatio pencilCrossRatio
  let C := Projectivization.mk ℝ q hq
  let K := dualLine (dimension_of_basis b) C
  let e : K.val ≃ₗ[ℝ] L.val := (pencilEquiv b L hq hqL).symm
  let P : Fin 4 → Projectivization ℝ K.val := pencilParameters (dimension_of_basis b) C ∘ M
  have hP : Function.Injective P := (pencilParameters (dimension_of_basis b) C).injective.comp hM
  have h := lineCrossRatio_equiv (W := K.val) (U := L.val) bK bL e P hP
  refine (lineCrossRatio_congr (W := L.val) bL
    (P := fun i => (pointRowParameters L).symm ((centerJoin b L hq hqL).symm (M i)))
    (Q := fun i => Projectivization.map e.toLinearMap e.injective (P i)) ?_).trans h
  funext i
  exact section_coordinates b L hq hqL (M i)

/-- Duality identifies the points of a line with the pencil at the corresponding dual point. -/
def rowDualPencil (hDim : finrank ℝ V = 3) (L : Line V) : PointRow L ≃ PencilAt (dualPoint hDim L) :=
  (Equiv.ofBijective (dualLine hDim) (dualLine_bijective hDim)).subtypeEquiv fun P => incident_dual_iff hDim P L

/-- Restrict evaluation to the base-line space to obtain the coefficient space of the dual pencil. -/
def evaluationLineEquiv (hDim : finrank ℝ V = 3) (L : Line V) :
    L.val ≃ₗ[ℝ] (dualLine (dual_dimension hDim) (dualPoint hDim L)).val :=
  (Submodule.equivMapOfInjective (Dual.eval ℝ V) (Module.evalEquiv ℝ V).injective L.val).trans
    (LinearEquiv.ofEq _ _ (double_dual_line hDim L).symm)

/-- The double-dual coefficient evaluates a covector on the original point representative. -/
theorem evaluationLineEquiv_apply (hDim : finrank ℝ V = 3) (L : Line V) (w : L.val) :
    (evaluationLineEquiv hDim L w).val = Dual.eval ℝ V w.val := by
  simp [evaluationLineEquiv, LinearEquiv.trans_apply]

private theorem evaluationLine_point (hDim : finrank ℝ V = 3) (L : Line V) (P : Projectivization ℝ L.val) :
    embedPoint (dualLine (dual_dimension hDim) (dualPoint hDim L))
        (projectivizeEquiv (evaluationLineEquiv hDim L) P) = evaluationPoint (embedPoint L P) := by
  induction P using Projectivization.ind with
  | h w hw =>
    simp only [projectivizeEquiv_mk, embedPoint, evaluationPoint, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    exact ⟨1, by rw [one_smul]; exact (evaluationLineEquiv_apply hDim L w).symm⟩

/-- The coordinate point of a dual pencil member is precisely induced by the evaluation equivalence. -/
theorem dualRow_parameter (hDim : finrank ℝ V = 3) (L : Line V) (P : PointRow L) :
    pencilParameters (dual_dimension hDim) (dualPoint hDim L) (rowDualPencil hDim L P) =
      projectivizeEquiv (evaluationLineEquiv hDim L) ((pointRowParameters L).symm P) := by
  let K := dualLine (dual_dimension hDim) (dualPoint hDim L)
  apply Projectivization.map_injective K.val.subtype Subtype.coe_injective
  change embedPoint K (pencilParameters (dual_dimension hDim) (dualPoint hDim L) (rowDualPencil hDim L P)) = _
  rw [pencilParameters_embed]
  change dualPoint (dual_dimension hDim) (dualLine hDim P.val) =
    embedPoint K (projectivizeEquiv (evaluationLineEquiv hDim L) ((pointRowParameters L).symm P))
  rw [double_dual_point, evaluationLine_point, pointRowParameters_symm_apply, embedPoint_liftPoint]

/-- The cross ratio of four points equals that of the corresponding lines in the dual pencil. -/
theorem crossRatio_dualPencil (hDim : finrank ℝ V = 3) (L : Line V) (bL : Basis (Fin 2) ℝ L.val)
    (bK : Basis (Fin 2) ℝ (dualLine (dual_dimension hDim) (dualPoint hDim L)).val)
    (P : Fin 4 → PointRow L) (hP : Function.Injective P) :
    pencilCrossRatio (dual_dimension hDim) (dualPoint hDim L) bK (rowDualPencil hDim L ∘ P)
      ((rowDualPencil hDim L).injective.comp hP) = pointRowCrossRatio L bL P hP := by
  unfold pencilCrossRatio pointRowCrossRatio
  let K := dualLine (dual_dimension hDim) (dualPoint hDim L)
  let e : L.val ≃ₗ[ℝ] K.val := evaluationLineEquiv hDim L
  let Q : Fin 4 → Projectivization ℝ L.val := (pointRowParameters L).symm ∘ P
  have hQ : Function.Injective Q := (pointRowParameters L).symm.injective.comp hP
  have h := lineCrossRatio_equiv (W := L.val) (U := K.val) bL bK e Q hQ
  refine (lineCrossRatio_congr (W := K.val) bK
    (Q := fun i => Projectivization.map e.toLinearMap e.injective (Q i)) ?_).trans h
  funext i
  exact dualRow_parameter hDim L (P i)

end

end MathLibrary.AffineProjectiveGeometry.PencilCrossRatioCorrespondence

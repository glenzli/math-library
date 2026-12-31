import MathLibrary.SheafTheory.ContinuousExamples
import MathLibrary.SheafTheory.EtaleSheafification

/-! # The sheafification of bounded continuous functions on the real line -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

private abbrev realSpace := TopCat.of ℝ
private abbrev boundedPresheaf := boundedRealPresheaf realSpace
private abbrev continuousSheaf := TopCat.sheafToTop (X := realSpace) realSpace

/-- The inclusion of bounded continuous functions is injective on each open set.

Math Workspace anchor: h-be5a041a27b7f574 -/
theorem boundedRealForget_app_injective (U : Opens ℝ) :
    Function.Injective ((boundedRealForget realSpace).app (op U)) := by
  intro f g h
  change BoundedContinuousFunction ↥U ℝ at f g
  apply BoundedContinuousFunction.ext
  intro x
  exact congrArg (fun k : (Opens.toTopCat realSpace).obj U ⟶ realSpace => k x) h

/-- Every continuous real function is bounded on a smaller open neighborhood of any
point in its domain.

Math Workspace anchor: h-be5a041a27b7f574 -/
theorem boundedRealForget_isLocallySurjective :
    TopCat.Presheaf.IsLocallySurjective (boundedRealForget realSpace) := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U f x hx
  let g : (Opens.toTopCat realSpace).obj U ⟶ realSpace := f
  let x₀ : U := ⟨x, hx⟩
  let S : Set U := g ⁻¹' Set.Ioo (g x₀ - 1) (g x₀ + 1)
  have hS : IsOpen S := isOpen_Ioo.preimage g.hom.continuous
  let V : Opens ℝ := ⟨Subtype.val '' S, U.isOpen.isOpenMap_subtype_val _ hS⟩
  have hVU : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
  let i : ↥V → ↥U := Set.inclusion hVU
  have hxV : x ∈ V := ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩
  let t : BoundedContinuousFunction ↥V ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y : V => g (i y))
      (g.hom.continuous.comp (continuous_subtype_val.subtype_mk (fun y : ↥V => hVU y.2)))
        (|g x₀| + 1) fun y => by
        obtain ⟨z, hz, hyz⟩ := y.2
        have hzy : i y = z := Subtype.ext hyz.symm
        change ‖g (i y)‖ ≤ |g x₀| + 1
        rw [hzy, Real.norm_eq_abs]
        change g x₀ - 1 < g z ∧ g z < g x₀ + 1 at hz
        exact abs_le.mpr ⟨by linarith [neg_abs_le (g x₀), hz.1],
          by linarith [le_abs_self (g x₀), hz.2]⟩
  refine ⟨V, hVU, ⟨t, ?_⟩, hxV⟩
  exact TopCat.ext (fun _ => rfl)

/-- The inclusion of bounded continuous functions is bijective on all stalks.

Math Workspace anchor: h-be5a041a27b7f574 -/
theorem boundedRealForget_stalk_bijective (x : ℝ) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor (Type 0) (X := realSpace) x).map
      (boundedRealForget realSpace)) :=
  ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective (f := boundedRealForget realSpace)
      boundedRealForget_app_injective x,
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (boundedRealForget realSpace)).mp
      boundedRealForget_isLocallySurjective x⟩

/-- The sheafification of the bounded presheaf is the continuous-function sheaf.

Math Workspace anchor: h-be5a041a27b7f574 -/
noncomputable def boundedRealSheafificationIso :
    etaleSheafification boundedPresheaf ≅ continuousSheaf := by
  letI : IsIso (etaleSheafificationLift (G := continuousSheaf) (boundedRealForget realSpace)) :=
    isIso_etaleSheafificationLift_of_stalk_bijective _ boundedRealForget_stalk_bijective
  exact asIso (etaleSheafificationLift (G := continuousSheaf) (boundedRealForget realSpace))

/-- The sheafification comparison extends the original inclusion.

Math Workspace anchor: h-be5a041a27b7f574 -/
theorem boundedRealSheafificationIso_fac :
    GermSpace.toSections boundedPresheaf ≫ boundedRealSheafificationIso.hom.1 =
      boundedRealForget realSpace := by
  change GermSpace.toSections boundedPresheaf ≫
    (etaleSheafificationLift (G := continuousSheaf) (boundedRealForget realSpace)).1 = _
  exact etaleSheafificationLift_fac (G := continuousSheaf) (boundedRealForget realSpace)

private def continuousIdentity :
    continuousSheaf.presheaf.obj (op (iSup realExhaustion)) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The global identity section in the sheafification. Its open domain is the union
of the intervals of positive integer radius, which is the entire real line.

Math Workspace anchor: h-be5a041a27b7f574 -/
noncomputable def sheafifiedRealIdentity :
    (etaleSheafification boundedPresheaf).presheaf.obj (op (iSup realExhaustion)) :=
  boundedRealSheafificationIso.inv.1.app (op (iSup realExhaustion)) continuousIdentity

/-- The section is represented locally by the original bounded identity functions
on the intervals of positive integer radius.

Math Workspace anchor: h-be5a041a27b7f574 -/
theorem sheafifiedRealIdentity_local_representatives :
    (etaleSheafification boundedPresheaf).presheaf.IsGluing realExhaustion
      (fun n => (GermSpace.toSections boundedPresheaf).app (op (realExhaustion n))
        (realExhaustionSections n)) sheafifiedRealIdentity := by
  intro n
  let B := (etaleSheafification boundedPresheaf).presheaf
  let C := continuousSheaf.presheaf
  let e := (TopCat.Sheaf.forget (Type 0) realSpace).mapIso boundedRealSheafificationIso
  let r := (Opens.leSupr (X := realSpace) realExhaustion n).op
  let U := op (iSup realExhaustion : Opens ℝ)
  let V := op (realExhaustion n)
  have he : e.hom.app U sheafifiedRealIdentity = continuousIdentity :=
    congrArg (fun f : continuousSheaf ⟶ continuousSheaf =>
      f.1.app U continuousIdentity) boundedRealSheafificationIso.inv_hom_id
  apply (e.app V).toEquiv.injective
  change e.hom.app V (B.map r sheafifiedRealIdentity) =
    e.hom.app V ((GermSpace.toSections boundedPresheaf).app V (realExhaustionSections n))
  have hg : C.map r continuousIdentity =
      (boundedRealForget realSpace).app V (realExhaustionSections n) :=
    realExhaustion_has_continuousGluing n
  have hl : (boundedRealForget realSpace).app V (realExhaustionSections n) =
      e.hom.app V ((GermSpace.toSections boundedPresheaf).app V (realExhaustionSections n)) :=
    (congrArg (fun k : boundedPresheaf ⟶ C =>
      k.app V (realExhaustionSections n)) boundedRealSheafificationIso_fac).symm
  exact (FunctorToTypes.naturality B C e.hom r sheafifiedRealIdentity).trans
    ((congrArg (C.map r) he).trans (hg.trans hl))

end MathLibrary.SheafTheory

import MathLibrary.SheafTheory.GodementEmbedding

/-! # Flasque abelian sheaves are acyclic for global sections -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} {F : X.Sheaf AddCommGrpCat.{u}}

private def resolutionStep (I : InjectiveResolution F) (n : ℕ) :
    ShortComplex (X.Sheaf AddCommGrpCat.{u}) :=
  ShortComplex.mk (I.cocomplex.iCycles n) (I.cocomplex.toCycles n (n + 1)) (by
    rw [← cancel_mono (I.cocomplex.iCycles (n + 1)), Category.assoc,
      HomologicalComplex.toCycles_i, HomologicalComplex.iCycles_d, zero_comp])

private theorem resolutionStep_shortExact (I : InjectiveResolution F) (n : ℕ) :
    (resolutionStep I n).ShortExact := by
  let K := I.cocomplex
  have hKernel : IsLimit (KernelFork.ofι (resolutionStep I n).f (resolutionStep I n).zero) := by
    refine KernelFork.isLimitOfIsLimitOfIff' (K.cyclesIsKernel n (n + 1) (by simp))
      (K.toCycles n (n + 1)) (fun {W} g => ?_)
    constructor
    · intro hg
      apply (cancel_mono (K.iCycles (n + 1))).mp
      rw [Category.assoc, HomologicalComplex.toCycles_i, hg, zero_comp]
    · intro hg
      rw [← HomologicalComplex.toCycles_i K n (n + 1), ← Category.assoc, hg, zero_comp]
  have hEpi : Epi (K.toCycles n (n + 1)) :=
    Preadditive.epi_of_isZero_cokernel' _ (K.homologyIsCokernel n (n + 1) (by simp))
      (I.cocomplex_exactAt_succ n).isZero_homology
  exact { exact := (resolutionStep I n).exact_of_f_is_kernel hKernel
          mono_f := inferInstanceAs (Mono (K.iCycles n))
          epi_g := hEpi }

private theorem isFlasque_resolutionCycles (I : InjectiveResolution F) (hF : F.IsFlasque) (n : ℕ) :
    (I.cocomplex.cycles n).IsFlasque := by
  induction n with
  | zero =>
      let e : F ≅ I.cocomplex.cycles 0 := I.isLimitKernelFork.conePointUniqueUpToIso
        (I.cocomplex.cyclesIsKernel 0 1 (by simp))
      exact isFlasque_retract e.inv e.hom e.inv_hom_id hF
  | succ n hn =>
      let S := resolutionStep I n
      letI : S.X₁.IsFlasque := hn
      letI : S.X₂.IsFlasque := injective_isFlasque _ (I.injective n)
      exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (resolutionStep_shortExact I n)

private theorem resolutionStep_globalSections_shortExact (I : InjectiveResolution F) (hF : F.IsFlasque)
    (n : ℕ) : ((resolutionStep I n).map (abelianSheafGlobalSections X)).ShortExact := by
  let S := resolutionStep I n
  let Γ := abelianSheafGlobalSections X
  have hS := resolutionStep_shortExact I n
  have hLeft := (Γ.preservesFiniteLimits_iff_forall_exact_map_and_mono).mp
    (abelianSheafGlobalSections_preservesFiniteLimits X) S hS
  letI : S.X₁.IsFlasque := isFlasque_resolutionCycles I hF n
  have hRight : Epi (Γ.map S.g) := TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := ⊤) hS
  exact { exact := hLeft.1, mono_f := hLeft.2, epi_g := hRight }

/-- Applying global sections to any injective resolution of a flasque sheaf gives a
complex that is exact in all positive degrees.

Math Workspace anchor: h-e236b47e0f3bf0e0 -/
theorem globalSections_injectiveResolution_exactAt_succ (I : InjectiveResolution F) (hF : F.IsFlasque)
    (n : ℕ) : (((abelianSheafGlobalSections X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      I.cocomplex).ExactAt (n + 1) := by
  let Γ := abelianSheafGlobalSections X
  let K := I.cocomplex
  let C := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  let A := (resolutionStep I (n + 1)).map Γ
  let B := (resolutionStep I n).map Γ
  let D := (resolutionStep I (n + 2)).map Γ
  let T := C.sc' n (n + 1) (n + 2)
  have hT₁ : B.g ≫ A.f = T.f := by
    change Γ.map (K.toCycles n (n + 1)) ≫ Γ.map (K.iCycles (n + 1)) = Γ.map (K.d n (n + 1))
    rw [← Γ.map_comp, HomologicalComplex.toCycles_i]
  have hT₂ : A.g ≫ D.f = T.g := by
    change Γ.map (K.toCycles (n + 1) (n + 2)) ≫ Γ.map (K.iCycles (n + 2)) =
      Γ.map (K.d (n + 1) (n + 2))
    rw [← Γ.map_comp, HomologicalComplex.toCycles_i]
  have hWA : T.f ≫ A.g = 0 := by
    rw [← hT₁]
    exact (Category.assoc B.g A.f A.g).trans ((congrArg (fun f => B.g ≫ f) A.zero).trans (comp_zero))
  let W := ShortComplex.mk T.f A.g hWA
  let φ : W ⟶ A :=
    { τ₁ := B.g
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change B.g ≫ A.f = T.f ≫ 𝟙 _
        rw [Category.comp_id]
        exact hT₁
      comm₂₃ := by change A.g ≫ 𝟙 _ = 𝟙 _ ≫ A.g; simp }
  let ψ : W ⟶ T :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := D.f
      comm₁₂ := by change T.f ≫ 𝟙 _ = 𝟙 _ ≫ T.f; simp
      comm₂₃ := by
        change 𝟙 _ ≫ T.g = A.g ≫ D.f
        rw [Category.id_comp]
        exact hT₂.symm }
  letI : Epi φ.τ₁ := (resolutionStep_globalSections_shortExact I hF n).epi_g
  letI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 A.X₂))
  letI : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 A.X₃))
  have hW : W.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr
    (resolutionStep_globalSections_shortExact I hF (n + 1)).exact
  letI : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 T.X₁))
  letI : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 T.X₂))
  letI : Mono ψ.τ₃ := (resolutionStep_globalSections_shortExact I hF (n + 2)).mono_f
  exact (HomologicalComplex.exactAt_iff' C n (n + 1) (n + 2) (by simp)
    (by simp only [CochainComplex.next]; rfl)).mpr
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp hW)

/-- The positive cohomology of a flasque abelian sheaf vanishes.

Math Workspace anchor: h-e236b47e0f3bf0e0 -/
theorem isZero_cohomology_flasque_succ (hF : F.IsFlasque) (n : ℕ) :
    IsZero ((abelianSheafCohomology X (n + 1)).obj F) := by
  letI : EnoughInjectives (X.Sheaf AddCommGrpCat.{u}) := abelianSheavesEnoughInjectives X
  let I := (HasInjectiveResolution.out (Z := F)).some
  exact (globalSections_injectiveResolution_exactAt_succ I hF n).isZero_homology.of_iso
    (abelianSheafCohomologyIsoOfResolution I (n + 1))

/-- A flasque sheaf remains acyclic for sections on every open subspace.

Math Workspace anchor: h-e236b47e0f3bf0e0 -/
theorem isZero_cohomology_openRestriction_flasque_succ (U : Opens X) (hF : F.IsFlasque) (n : ℕ) :
    IsZero ((abelianSheafCohomology (TopCat.of U) (n + 1)).obj
      ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion').obj F)) :=
  isZero_cohomology_flasque_succ (isFlasque_openRestriction U F hF) n

end

end MathLibrary.SheafTheory

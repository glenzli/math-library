import MathLibrary.SheafTheory.GodementEmbedding

/-! # The Godement resolution by iterated sheaf cokernels -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits TopCat

universe u

noncomputable section

variable {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u})

/-- The successive sheaf quotients in the Godement construction, starting with the original sheaf.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
def godementQuotientStage : ℕ → X.Sheaf AddCommGrpCat.{u}
  | 0 => F
  | n + 1 => cokernel (godementIncl (godementQuotientStage n))

/-- The short complex at each stage of the Godement resolution.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
def godementResolutionStep (n : ℕ) : ShortComplex (X.Sheaf AddCommGrpCat.{u}) :=
  ShortComplex.mk (godementIncl (godementQuotientStage F n))
    (cokernel.π (godementIncl (godementQuotientStage F n))) (cokernel.condition _)

/-- Each stage consists of the Godement monomorphism followed by its sheaf cokernel.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
theorem godementResolutionStep_shortExact (n : ℕ) : (godementResolutionStep F n).ShortExact where
  exact := ShortComplex.exact_cokernel (godementIncl (godementQuotientStage F n))
  mono_f := godementIncl_mono (godementQuotientStage F n)
  epi_g := inferInstanceAs (Epi (cokernel.π (godementIncl (godementQuotientStage F n))))

private def godementDifferential (n : ℕ) :
    godementSheaf (godementQuotientStage F n) ⟶ godementSheaf (godementQuotientStage F (n + 1)) :=
  (godementResolutionStep F n).g ≫ (godementResolutionStep F (n + 1)).f

/-- The Godement cochain complex uses the cokernel projection followed by the next embedding.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
def godementCochainComplex : CochainComplex (X.Sheaf AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (fun n => godementSheaf (godementQuotientStage F n))
    (godementDifferential F) (fun n => by
      let A := godementResolutionStep F n
      let B := godementResolutionStep F (n + 1)
      let C := godementResolutionStep F (n + 2)
      change (A.g ≫ B.f) ≫ (B.g ≫ C.f) = 0
      have h : B.f ≫ B.g ≫ C.f = 0 :=
        (Category.assoc B.f B.g C.f).symm.trans
          ((congrArg (fun k => k ≫ C.f) B.zero).trans (zero_comp : 0 ≫ C.f = 0))
      exact (Category.assoc A.g B.f _).trans
        ((congrArg (fun k => A.g ≫ k) h).trans (comp_zero : A.g ≫ 0 = 0)))

/-- The differential at each degree is the stated composition of the adjacent stage maps.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
theorem godementCochainComplex_d (n : ℕ) :
    (godementCochainComplex F).d n (n + 1) =
      (godementResolutionStep F n).g ≫ (godementResolutionStep F (n + 1)).f :=
  CochainComplex.of_d _ _ _ n

/-- Every term in the Godement cochain complex is a flasque abelian sheaf.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
theorem godementCochainComplex_term_isFlasque (n : ℕ) :
    ((godementCochainComplex F).X n).IsFlasque :=
  godementSheaf_isFlasque (godementQuotientStage F n)

private theorem godementCochainComplex_kernel_condition (n : ℕ) :
    (godementResolutionStep F n).f ≫ (godementCochainComplex F).d n (n + 1) = 0 := by
  rw [godementCochainComplex_d]
  let A := godementResolutionStep F n
  let B := godementResolutionStep F (n + 1)
  exact (Category.assoc A.f A.g B.f).symm.trans
    ((congrArg (fun k => k ≫ B.f) A.zero).trans (zero_comp : 0 ≫ B.f = 0))

private def godementCochainComplex_kernel (n : ℕ) :
    IsLimit (KernelFork.ofι (godementResolutionStep F n).f (godementCochainComplex_kernel_condition F n)) := by
  exact isKernelCompMono (godementResolutionStep_shortExact F n).fIsKernel
    (godementResolutionStep F (n + 1)).f
    (hg := (godementResolutionStep_shortExact F (n + 1)).mono_f) (godementCochainComplex_d F n)

/-- The original sheaf is the kernel of the first differential via the canonical Godement map.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
def godementAugmentationKernel :
    IsLimit (KernelFork.ofι (godementIncl F) (godementCochainComplex_kernel_condition F 0)) :=
  godementCochainComplex_kernel F 0

/-- The Godement cochain complex is exact in every positive degree.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
theorem godementCochainComplex_exactAt_succ (n : ℕ) : (godementCochainComplex F).ExactAt (n + 1) := by
  let C := godementCochainComplex F
  let S := C.sc' n (n + 1) (n + 2)
  let T := ShortComplex.mk (godementResolutionStep F (n + 1)).f S.g
    (godementCochainComplex_kernel_condition F (n + 1))
  have hT : T.Exact := T.exact_of_f_is_kernel (godementCochainComplex_kernel F (n + 1))
  let φ : S ⟶ T :=
    { τ₁ := (godementResolutionStep F n).g
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change (godementResolutionStep F n).g ≫ (godementResolutionStep F (n + 1)).f =
          C.d n (n + 1) ≫ 𝟙 _
        rw [Category.comp_id]
        exact (godementCochainComplex_d F n).symm
      comm₂₃ := by change 𝟙 _ ≫ S.g = S.g ≫ 𝟙 _; simp }
  letI : Epi φ.τ₁ := (godementResolutionStep_shortExact F n).epi_g
  letI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 T.X₂))
  letI : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 T.X₃))
  exact (HomologicalComplex.exactAt_iff' C n (n + 1) (n + 2) (by simp)
    (by simp only [CochainComplex.next]; rfl)).mpr
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hT)

/-- The Godement embedding gives the augmentation from the original sheaf in degree zero.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
def godementAugmentation :
    (CochainComplex.single₀ (X.Sheaf AddCommGrpCat.{u})).obj F ⟶ godementCochainComplex F :=
  (CochainComplex.fromSingle₀Equiv (godementCochainComplex F) F).symm
    ⟨godementIncl F, godementCochainComplex_kernel_condition F 0⟩

/-- The augmentation is a quasi-isomorphism, so the flasque complex resolves the original sheaf.

Math Workspace anchor: h-ab57e3ec84015cf7 -/
theorem godementAugmentation_quasiIso : QuasiIso (godementAugmentation F) := by
  let C := godementCochainComplex F
  let Z := (CochainComplex.single₀ (X.Sheaf AddCommGrpCat.{u})).obj F
  let a := godementAugmentation F
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
      let hK := C.cyclesIsKernel 0 1 (by simp)
      let hF := godementAugmentationKernel F
      let e : F ≅ C.cycles 0 := hF.conePointUniqueUpToIso hK
      let e₀ : Z.cycles 0 ≅ F := HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 F
      have he : e.hom ≫ C.iCycles 0 = godementIncl F :=
        IsLimit.conePointUniqueUpToIso_hom_comp hF hK WalkingParallelPair.zero
      have ha : a.f 0 = godementIncl F := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
      have h₀ : e₀.inv ≫ Z.iCycles 0 = 𝟙 F := by
        simpa only [CochainComplex.single₀ObjXSelf, Iso.refl_inv] using
          HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles (ComplexShape.up ℕ) 0 F
      have hcyc : e₀.inv ≫ HomologicalComplex.cyclesMap a 0 = e.hom := by
        apply (cancel_mono (C.iCycles 0)).mp
        rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc, h₀]
        exact (Category.id_comp (a.f 0)).trans (ha.trans he.symm)
      have hmap : HomologicalComplex.cyclesMap a 0 = e₀.hom ≫ e.hom := by
        rw [← cancel_epi e₀.inv, hcyc, Iso.inv_hom_id_assoc]
      let comparison := Z.isoHomologyπ₀.symm ≪≫ e₀ ≪≫ e ≪≫ C.isoHomologyπ₀
      have hcomp : HomologicalComplex.homologyMap a 0 = comparison.hom := by
        apply (cancel_epi (Z.homologyπ 0)).mp
        rw [HomologicalComplex.homologyπ_naturality, hmap]
        simp [comparison, C]
      rw [quasiIsoAt_iff_isIso_homologyMap, hcomp]
      exact comparison.isIso_hom
  | succ n =>
      exact (quasiIsoAt_iff_exactAt a (n + 1)
        (CochainComplex.exactAt_succ_single_obj _ _)).mpr (godementCochainComplex_exactAt_succ F n)

end

end MathLibrary.SheafTheory

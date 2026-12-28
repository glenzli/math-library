import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.InjectiveSpliceDimensionShifting

variable {A D : Type*} [Category A] [Category D] [Abelian A] [Abelian D]
variable (S : ShortComplex A) (hS : S.ShortExact)
variable (R : InjectiveResolution S.X₃)

theorem prependZero : (S.g ≫ R.ι.f 0) ≫ R.cocomplex.d 0 1 = 0 := by simp

/-- Genuine upper-indexed cochain splice: X₂ in degree zero,
then the actual injective resolution of X₃. -/
noncomputable def prepended : CochainComplex A ℕ :=
  R.cocomplex.augment (S.g ≫ R.ι.f 0) (prependZero S R)

noncomputable def initialRow : ShortComplex A :=
  ShortComplex.mk S.f (S.g ≫ R.ι.f 0) (by simp [← Category.assoc,S.zero])

noncomputable def initialRowMap : S ⟶ initialRow S R where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := R.ι.f 0
  comm₁₂ := by simp [initialRow]
  comm₂₃ := by simp [initialRow]

include hS in
theorem initialExact : (initialRow S R).Exact := by
  letI : Epi (initialRowMap S R).τ₁ := by change Epi (𝟙 S.X₁); infer_instance
  letI : IsIso (initialRowMap S R).τ₂ := by change IsIso (𝟙 S.X₂); infer_instance
  letI : Mono (initialRowMap S R).τ₃ := by change Mono (R.ι.f 0); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (initialRowMap S R)).1 hS.exact

noncomputable def nextRow : ShortComplex A :=
  ShortComplex.mk (S.g ≫ R.ι.f 0) (R.cocomplex.d 0 1) (prependZero S R)

noncomputable def resolutionStart : ShortComplex A :=
  ShortComplex.mk (R.ι.f 0) (R.cocomplex.d 0 1) R.ι_f_zero_comp_complex_d

noncomputable def nextRowMap : nextRow S R ⟶ resolutionStart S R where
  τ₁ := S.g
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by simp [nextRow,resolutionStart]
  comm₂₃ := by simp [nextRow,resolutionStart]

include hS in
theorem nextExact : (nextRow S R).Exact := by
  letI : Epi (nextRowMap S R).τ₁ := hS.epi_g
  letI : IsIso (nextRowMap S R).τ₂ := by change IsIso (𝟙 (R.cocomplex.X 0)); infer_instance
  letI : Mono (nextRowMap S R).τ₃ := by change Mono (𝟙 (R.cocomplex.X 1)); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono (nextRowMap S R)).2 R.exact₀

include hS in
theorem prepended_exact_succ (i : ℕ) : (prepended S R).ExactAt (i+1) := by
  rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+2) (by simp) (by simp)]
  cases i with
  | zero => exact nextExact S hS R
  | succ i => exact R.exact_succ i

theorem augmentationZero : S.f ≫ (prepended S R).d 0 1 = 0 := by
  change S.f ≫ S.g ≫ R.ι.f 0 = 0
  rw [← Category.assoc,S.zero,zero_comp]

noncomputable def augmentation :
    (CochainComplex.single₀ A).obj S.X₁ ⟶ prepended S R :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨S.f,augmentationZero S R⟩

theorem augmentation_f0 : (augmentation S R).f 0 = S.f :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The spliced cochain complex is an actual injective resolution of X₁,
with the initial monomorphism as augmentation. -/
noncomputable def spliceResolution [Injective S.X₂] : InjectiveResolution S.X₁ where
  cocomplex := prepended S R
  injective n := by
    cases n with
    | zero => change Injective S.X₂; infer_instance
    | succ n => change Injective (R.cocomplex.X n); infer_instance
  ι := augmentation S R
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · simpa only [shortComplexFunctor'_map_τ₂,augmentation_f0,shortComplexFunctor'_obj_g] using
          (show (initialRow S R).Exact ∧ Mono S.f from ⟨initialExact S hS R,hS.mono_f⟩)
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact prepended_exact_succ S hS R n
      · exact CochainComplex.exactAt_succ_single_obj _ _⟩

variable [HasInjectiveResolutions A] (G : A ⥤ D) [G.Additive]

/-- The actual image of the splice under the additive functor. -/
noncomputable abbrev imageSplice := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj (prepended S R)
noncomputable abbrev imageOriginal := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex

/-- In strictly positive degrees of the original resolution, the mapped
short complex is literally the shifted one in the splice. -/
noncomputable def mappedTailIso (i : ℕ) :
    (imageSplice S R G).sc' (i+1) (i+2) (i+3) ≅
      (imageOriginal S R G).sc' i (i+1) (i+2) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [prepended]) (by simp [prepended])

/-- Higher cohomology agrees by comparing actual homology objects, with
no long-exact-sequence axiom for the generic right-derived functor. -/
noncomputable def shiftHigher [Injective S.X₂] (i : ℕ) :
    (G.rightDerived (i+2)).obj S.X₁ ≅ (G.rightDerived (i+1)).obj S.X₃ :=
  (spliceResolution S hS R).isoRightDerivedObj G (i+2) ≪≫
  (imageSplice S R G).homologyIsoSc' (i+1) (i+2) (i+3) (by simp) (by simp) ≪≫
  (ShortComplex.homologyFunctor D).mapIso (mappedTailIso S R G i) ≪≫
  ((imageOriginal S R G).homologyIsoSc' i (i+1) (i+2) (by simp) (by simp)).symm ≪≫
  (R.isoRightDerivedObj G (i+1)).symm

/-- At the splice's first positive degree the cycles are G(X₃), because
a left exact functor preserves the actual kernel giving the augmentation. -/
noncomputable def imageFirst := (imageSplice S R G).sc' 0 1 2

omit [HasInjectiveResolutions A] in
theorem mappedKernelCondition :
    G.map (R.ι.f 0) ≫ (imageFirst S R G).g = 0 := by
  change G.map (R.ι.f 0) ≫ G.map (R.cocomplex.d 0 1) = 0
  rw [← G.map_comp,R.ι_f_zero_comp_complex_d,G.map_zero]

noncomputable def mappedKernel [PreservesFiniteLimits G] :
    IsLimit (KernelFork.ofι (G.map (R.ι.f 0)) (mappedKernelCondition S R G)) := by
  exact isLimitForkMapOfIsLimit' G R.ι_f_zero_comp_complex_d R.isLimitKernelFork

omit [HasInjectiveResolutions A] in
/-- The induced boundary into those cycles is exactly G(S.g), not
merely an arbitrarily chosen arrow with the same cokernel. -/
theorem boundaryIntoMappedCycles [PreservesFiniteLimits G] :
    (mappedKernel S R G).lift (KernelFork.ofι (imageFirst S R G).f
      (imageFirst S R G).zero) = G.map S.g := by
  letI : Mono (G.map (R.ι.f 0)) := mono_of_isLimit_fork (mappedKernel S R G)
  apply (cancel_mono (G.map (R.ι.f 0))).1
  rw [show (mappedKernel S R G).lift (KernelFork.ofι (imageFirst S R G).f
      (imageFirst S R G).zero) ≫ G.map (R.ι.f 0) = (imageFirst S R G).f from
        (mappedKernel S R G).fac _ WalkingParallelPair.zero]
  change G.map (S.g ≫ R.ι.f 0) = G.map S.g ≫ G.map (R.ι.f 0)
  exact G.map_comp _ _

/-- Actual left homology data with the actual mapped kernel and the
actual cokernel of G(S.g). -/
noncomputable def mappedFirstHomologyData [PreservesFiniteLimits G] :
    (imageFirst S R G).LeftHomologyData where
  K := G.obj S.X₃
  H := cokernel (G.map S.g)
  i := G.map (R.ι.f 0)
  π := cokernel.π _
  wi := mappedKernelCondition S R G
  hi := mappedKernel S R G
  wπ := by rw [boundaryIntoMappedCycles]; simp
  hπ := by
    apply CokernelCofork.IsColimit.ofπ'
    intro Y k hk
    have hk' : G.map S.g ≫ k = 0 := by
      rw [← boundaryIntoMappedCycles S R G]
      exact hk
    exact ⟨cokernel.desc _ k hk',by simp⟩

/-- Actual R¹G(X₁) is the cokernel of G(X₂)→G(X₃), when X₂ is injective
and G is left exact, as required in the source. -/
noncomputable def firstDerivedCokernel [Injective S.X₂] [PreservesFiniteLimits G] :
    (G.rightDerived 1).obj S.X₁ ≅ cokernel (G.map S.g) :=
  (spliceResolution S hS R).isoRightDerivedObj G 1 ≪≫
  (imageSplice S R G).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
  (mappedFirstHomologyData S R G).homologyIso

section TwoRows

variable (T : ShortComplex A) (hT : T.ShortExact)
variable (e : S.X₃ ≅ T.X₁)
variable [Injective S.X₂] [Injective T.X₂]

/-- The first expression requested in exercise 5.2: R²G(X) is the
actual cokernel of G(J)→G(W). -/
noncomputable def exerciseR2 [PreservesFiniteLimits G] :
    (G.rightDerived 2).obj S.X₁ ≅ cokernel (G.map T.g) :=
  shiftHigher S hS (injectiveResolution S.X₃) G 0 ≪≫
  (G.rightDerived 1).mapIso e ≪≫
  firstDerivedCokernel T hT (injectiveResolution T.X₃) G

/-- The second requested expression: R³G(X) is the actual R¹G(W). -/
noncomputable def exerciseR3 :
    (G.rightDerived 3).obj S.X₁ ≅ (G.rightDerived 1).obj T.X₃ :=
  shiftHigher S hS (injectiveResolution S.X₃) G 1 ≪≫
  (G.rightDerived 2).mapIso e ≪≫
  shiftHigher T hT (injectiveResolution T.X₃) G 0

/-- Literal left exactness in the source's short-exact-row formulation
is equivalent to the Mathlib finite-limit formulation used above. -/
noncomputable def exerciseR2_of_leftExact
    (hle : ∀ (U : ShortComplex A), U.ShortExact → (U.map G).Exact ∧ Mono (G.map U.f)) :
    (G.rightDerived 2).obj S.X₁ ≅ cokernel (G.map T.g) := by
  letI : PreservesFiniteLimits G :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono G).2 hle
  exact exerciseR2 S hS G T hT e

end TwoRows
end MathLibrary.HomologicalAlgebra.InjectiveSpliceDimensionShifting

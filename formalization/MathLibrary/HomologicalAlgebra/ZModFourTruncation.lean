import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated ZeroObject
open HomologicalComplex

namespace MathLibrary.HomologicalAlgebra.ZModFourTruncation

abbrev A := ModuleCat.of ℤ (ZMod 4)
abbrev B := ModuleCat.of ℤ (ZMod 2)

/-- The actual doubling morphism on the integer module of residues modulo four. -/
def twice : A ⟶ A := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4))

def adjacent : (ComplexShape.up ℤ).Rel (-1) 0 := by decide

/-- The actual two-term cochain complex in degrees -1 and 0. -/
noncomputable def X : CochainComplex (ModuleCat ℤ) ℤ := double twice adjacent

noncomputable def Xneg : X.X (-1) ≅ A := doubleXIso₀ twice adjacent
noncomputable def Xzero : X.X 0 ≅ A := doubleXIso₁ twice adjacent (by decide)

/-- The nonzero differential is exactly multiplication by two in the designated coordinates. -/
theorem differential : X.d (-1) 0 ≫ Xzero.hom = Xneg.hom ≫ twice := by
  unfold X Xzero Xneg
  rw [double_d twice adjacent (by decide)]
  simp

theorem X_outside (i : ℤ) (h₁ : i ≠ -1) (h₀ : i ≠ 0) : IsZero (X.X i) :=
  isZero_double_X twice adjacent i h₁ h₀

theorem X_d_in (i : ℤ) : X.d i (-1) = 0 :=
  double_d_eq_zero₁ twice adjacent i (-1) (by decide)

theorem X_d_out (j : ℤ) : X.d 0 j = 0 :=
  double_d_eq_zero₀ twice adjacent 0 j (by decide)

/-- Actual cycles before the nonzero differential are the kernel of doubling. -/
noncomputable def negCyclesKernel : X.cycles (-1) ≅ kernel twice :=
  (X.cyclesIsKernel (-1) 0 (by simp)).conePointUniqueUpToIso (kernelIsKernel _) ≪≫
    kernel.mapIso _ twice Xneg Xzero differential

/-- Actual opcycles after the nonzero differential are the cokernel of doubling. -/
noncomputable def zeroOpcyclesCokernel : X.opcycles 0 ≅ cokernel twice :=
  (X.opcyclesIsCokernel (-1) 0 (by simp)).coconePointUniqueUpToIso (cokernelIsCokernel _) ≪≫
    cokernel.mapIso _ twice Xneg Xzero differential

/-- The kernel consists of the even residue classes, identified with Z/2 by 1 ↦ 2. -/
noncomputable def kernelTwice : kernel twice ≅ B :=
  ModuleCat.kernelIsoKer twice ≪≫
    (zmod_multiplication_kernel_gcd 2 4 (by decide)).symm.toIntLinearEquiv.toModuleIso

/-- The cokernel is the reduction of the residue class modulo two. -/
noncomputable def cokernelTwice : cokernel twice ≅ B :=
  ModuleCat.cokernelIsoRangeQuotient twice ≪≫
    (zmod_multiplication_cokernel_gcd 2 4).toIntLinearEquiv.toModuleIso

theorem twice_ker_even (x : ZMod 4) :
    x ∈ LinearMap.ker twice.hom ↔ x = 0 ∨ x = 2 := by
  change (2 : ℤ) • x = 0 ↔ x = 0 ∨ x = 2
  decide +revert

theorem twice_range_even (x : ZMod 4) :
    x ∈ LinearMap.range twice.hom ↔ x = 0 ∨ x = 2 := by
  change (∃ y : ZMod 4, (2 : ℤ) • y = x) ↔ x = 0 ∨ x = 2
  decide +revert

noncomputable def HXneg : X.homology (-1) ≅ B :=
  (X.isoHomologyπ (-2) (-1) (by simp) (X_d_in (-2))).symm ≪≫
    negCyclesKernel ≪≫ kernelTwice

noncomputable def HXzero : X.homology 0 ≅ B :=
  X.isoHomologyι 0 1 (by simp) (X_d_out 1) ≪≫ zeroOpcyclesCokernel ≪≫ cokernelTwice

theorem HXother (i : ℤ) (h₁ : i ≠ -1) (h₀ : i ≠ 0) : IsZero (X.homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (X_outside i h₁ h₀)

/-- The two literal good truncations in the statement, using Mathlib's actual truncation functors. -/
noncomputable def lower : CochainComplex (ModuleCat ℤ) ℤ := X.truncLE (-1)
noncomputable def upper : CochainComplex (ModuleCat ℤ) ℤ := X.truncGE 0

/-- Top term of the lower truncation is the actual cycle kernel, not the old source module. -/
noncomputable def lowerTerm : lower.X (-1) ≅ kernel twice :=
  X.truncLEXIsoCycles (ComplexShape.embeddingUpIntLE (-1)) (i := 0)
    (by simp) (by simp [ComplexShape.boundaryLE_embeddingUpIntLE_iff]) ≪≫ negCyclesKernel

/-- Bottom term of the upper truncation is the actual quotient by boundaries. -/
noncomputable def upperTerm : upper.X 0 ≅ cokernel twice :=
  X.truncGEXIsoOpcycles (ComplexShape.embeddingUpIntGE 0) (i := 0)
    (by simp) (by simp [ComplexShape.boundaryGE_embeddingUpIntGE_iff]) ≪≫ zeroOpcyclesCokernel

noncomputable def lowerTermB : lower.X (-1) ≅ B := lowerTerm ≪≫ kernelTwice
noncomputable def upperTermB : upper.X 0 ≅ B := upperTerm ≪≫ cokernelTwice

theorem lowerOutside (i : ℤ) (hi : i ≠ -1) : IsZero (lower.X i) := by
  rcases lt_or_gt_of_ne hi with h | h
  · have hle : i ≤ -1 := le_of_lt h
    obtain ⟨n, hn⟩ := Int.le.dest hle
    have hn0 : n ≠ 0 := by
      intro hn0
      subst n
      omega
    exact (X_outside i hi (by omega)).of_iso
      (X.truncLEXIso (ComplexShape.embeddingUpIntLE (-1)) (i := n)
        (by simp; omega) (by simpa [ComplexShape.boundaryLE_embeddingUpIntLE_iff]))
  · exact (X.truncLE (-1)).isZero_of_isStrictlyLE (-1) i h

theorem upperOutside (i : ℤ) (hi : i ≠ 0) : IsZero (upper.X i) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact (X.truncGE 0).isZero_of_isStrictlyGE 0 i h
  · obtain ⟨n, hn⟩ := Int.le.dest (le_of_lt h : 0 ≤ i)
    have hn0 : n ≠ 0 := by
      intro hn0
      subst n
      omega
    exact (X_outside i (by omega) hi).of_iso
      (X.truncGEXIso (ComplexShape.embeddingUpIntGE 0) (i := n)
        (by simp; omega) (by simpa [ComplexShape.boundaryGE_embeddingUpIntGE_iff]))

theorem lowerD (i j : ℤ) : lower.d i j = 0 := by
  by_cases hi : i = -1
  · by_cases hj : j = -1
    · subst i
      subst j
      exact lower.shape _ _ (by decide)
    · exact (lowerOutside j hj).eq_of_tgt _ _
  · exact (lowerOutside i hi).eq_of_src _ _

theorem upperD (i j : ℤ) : upper.d i j = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i
      subst j
      exact upper.shape _ _ (by decide)
    · exact (upperOutside j hj).eq_of_tgt _ _
  · exact (upperOutside i hi).eq_of_src _ _

/-- The lower truncation is genuinely the single complex Z/2 in degree -1. -/
noncomputable def lowerSingle : lower ≅ (single (ModuleCat ℤ) (ComplexShape.up ℤ) (-1)).obj B := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) ?_
  · by_cases hi : i = -1
    · subst i
      exact lowerTermB ≪≫ (singleObjXSelf _ _ _).symm
    · exact (lowerOutside i hi).isoZero ≪≫
        (isZero_single_obj_X _ _ _ _ hi).isoZero.symm
  · intro i j hij
    simp [lowerD]

/-- The upper truncation is genuinely the single complex Z/2 in degree zero. -/
noncomputable def upperSingle : upper ≅ (single (ModuleCat ℤ) (ComplexShape.up ℤ) 0).obj B := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) ?_
  · by_cases hi : i = 0
    · subst i
      exact upperTermB ≪≫ (singleObjXSelf _ _ _).symm
    · exact (upperOutside i hi).isoZero ≪≫
        (isZero_single_obj_X _ _ _ _ hi).isoZero.symm
  · intro i j hij
    simp [upperD]

/-- The homology comparisons are the genuine canonical truncation maps. -/
noncomputable def lowerH : lower.homology (-1) ≅ B := by
  let f : lower.homology (-1) ⟶ X.homology (-1) := homologyMap (X.ιTruncLE (-1)) (-1)
  have hf : IsIso f :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (CochainComplex.quasiIsoAt_ιTruncLE X (-1) (-1) le_rfl)
  letI := hf
  exact asIso f ≪≫ HXneg

noncomputable def upperH : upper.homology 0 ≅ B :=
  haveI : QuasiIsoAt (X.πTruncGE 0) 0 := CochainComplex.quasiIsoAt_πTruncGE X 0 0 le_rfl
  (asIso (homologyMap (X.πTruncGE 0) 0)).symm ≪≫ HXzero

theorem lowerHother (i : ℤ) (hi : i ≠ -1) : IsZero (lower.homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (lowerOutside i hi)

theorem upperHother (i : ℤ) (hi : i ≠ 0) : IsZero (upper.homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (upperOutside i hi)

section Derived

variable [HasDerivedCategory (ModuleCat ℤ)]

open DerivedCategory

noncomputable def comparison : (X.shortComplexTruncLE (-1)).X₃ ⟶ upper :=
  X.shortComplexTruncLEX₃ToTruncGE (-1) 0 (by decide)

instance comparison_quasiIso : QuasiIso comparison := by
  unfold comparison
  exact inferInstanceAs (QuasiIso (HomologicalComplex.shortComplexTruncLEX₃ToTruncGE X
    (ComplexShape.Embedding.embeddingUpInt_areComplementary (-1) 0 (by decide))))

/-- The canonical truncation triangle via the true pointwise cokernel and its quasi-isomorphism. -/
noncomputable def comparisonIso : (Q (C := ModuleCat ℤ)).obj (X.shortComplexTruncLE (-1)).X₃ ≅
    (Q (C := ModuleCat ℤ)).obj upper := by
  let f := (Q (C := ModuleCat ℤ)).map comparison
  have hf : IsIso f := (isIso_Q_map_iff_quasiIso (ModuleCat ℤ) comparison).2 comparison_quasiIso
  letI := hf
  exact asIso f

noncomputable def truncationTriangle : Triangle (DerivedCategory (ModuleCat ℤ)) :=
  Triangle.mk (Q.map (X.ιTruncLE (-1))) (Q.map (X.πTruncGE 0))
    (comparisonIso.inv ≫
      (triangleOfSES (X.shortComplexTruncLE_shortExact (-1))).mor₃)

theorem truncation_distinguished :
    truncationTriangle ∈ distTriang (DerivedCategory (ModuleCat ℤ)) := by
  have h := X.shortComplexTruncLE_shortExact (-1)
  refine isomorphic_distinguished _ (triangleOfSES_distinguished h) _ (Iso.symm ?_)
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    comparisonIso ?_ ?_ ?_
  · dsimp [truncationTriangle]
    simp
    rfl
  · dsimp [truncationTriangle]
    change _ ≫ Q.map comparison = _
    rw [← Q.map_comp, id_comp]
    have hg : (X.shortComplexTruncLE (-1)).g ≫ comparison = X.πTruncGE 0 :=
      CochainComplex.g_shortComplexTruncLEX₃ToTruncGE X (-1) 0 (by decide)
    exact congrArg (fun f : X ⟶ upper => (Q (C := ModuleCat ℤ)).map f) hg
  · dsimp [truncationTriangle]
    simp

/-- The derived left and right objects retain exactly the negative and zero cohomology. -/
noncomputable def derivedLowerH :
    (DerivedCategory.homologyFunctor (ModuleCat ℤ) (-1)).obj (Q.obj lower) ≅ B :=
  (homologyFunctorFactors (ModuleCat ℤ) (-1)).app lower ≪≫ lowerH

noncomputable def derivedUpperH :
    (DerivedCategory.homologyFunctor (ModuleCat ℤ) 0).obj (Q.obj upper) ≅ B :=
  (homologyFunctorFactors (ModuleCat ℤ) 0).app upper ≪≫ upperH

theorem derivedLowerHother (i : ℤ) (hi : i ≠ -1) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat ℤ) i).obj (Q.obj lower)) :=
  (lowerHother i hi).of_iso ((homologyFunctorFactors (ModuleCat ℤ) i).app lower)

theorem derivedUpperHother (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat ℤ) i).obj (Q.obj upper)) :=
  (upperHother i hi).of_iso ((homologyFunctorFactors (ModuleCat ℤ) i).app upper)

end Derived

end MathLibrary.HomologicalAlgebra.ZModFourTruncation

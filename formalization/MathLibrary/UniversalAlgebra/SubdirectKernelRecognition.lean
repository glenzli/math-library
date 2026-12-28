import MathLibrary.UniversalAlgebra.BirkhoffSubdirect
import MathLibrary.UniversalAlgebra.SemanticFreeQuotient

namespace MathLibrary.UniversalAlgebra.SubdirectKernelRecognition

open FirstOrder SemanticFreeQuotient
attribute [local instance] coordinate_structure languageQuotientStructure
universe u v a b j w

section Kernel

variable {L : Language.{u,v}} {A : Type a} [L.Structure A]
variable {B : Type b} [L.Structure B]

/-- Math Workspace anchor: h-1c07f2d116470b5b surjectiveKernelFactor. -/
noncomputable def surjectiveKernelFactor (f : A →[L] B) :
    Quotient (languageHomKernel f).val →[L] B :=
  quotientFactorHom (languageHomKernel f) f le_rfl

/-- Math Workspace anchor: h-1c07f2d116470b5b surjective_kernel_factor_on_class. -/
theorem surjective_kernel_factor_on_class (f : A →[L] B) (x : A) :
    surjectiveKernelFactor f (Quotient.mk _ x) = f x := rfl

/-- Math Workspace anchor: h-1c07f2d116470b5b surjective_kernel_factor_injective. -/
theorem surjective_kernel_factor_injective (f : A →[L] B) :
    Function.Injective (surjectiveKernelFactor f) := by
  intro x y h
  obtain ⟨x,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (show (languageHomKernel f).val.r x y from h)

/-- Math Workspace anchor: h-1c07f2d116470b5b surjective_kernel_factor_surjective. -/
theorem surjective_kernel_factor_surjective (f : A →[L] B) (hf : Function.Surjective f) :
    Function.Surjective (surjectiveKernelFactor f) := by
  intro y
  obtain ⟨x,hx⟩ := hf y
  exact ⟨Quotient.mk _ x,hx⟩

/-- Math Workspace anchor: h-1c07f2d116470b5b surjectiveKernelEquiv. -/
noncomputable def surjectiveKernelEquiv (hL : L.IsAlgebraic) (f : A →[L] B)
    (hf : Function.Surjective f) : Quotient (languageHomKernel f).val ≃[L] B :=
  algebraHomEquivOfBijective hL (surjectiveKernelFactor f)
    ⟨surjective_kernel_factor_injective f,surjective_kernel_factor_surjective f hf⟩

/-- Math Workspace anchor: h-1c07f2d116470b5b surjective_kernel_equiv_on_class. -/
theorem surjective_kernel_equiv_on_class (hL : L.IsAlgebraic) (f : A →[L] B)
    (hf : Function.Surjective f) (x : A) :
    surjectiveKernelEquiv hL f hf (Quotient.mk _ x) = f x := rfl

end Kernel

section Product

variable {L : Language.{u,v}} {I : Type j} {A : Type a} [L.Structure A]
variable {B : I → Type b} [∀ i, L.Structure (B i)]
variable {C : I → Type w} [∀ i, L.Structure (C i)]

/-- Math Workspace anchor: h-1c07f2d116470b5b languagePiEquiv. -/
def languagePiEquiv (hL : L.IsAlgebraic) (e : ∀ i, C i ≃[L] B i) :
    (∀ i,C i) ≃[L] (∀ i,B i) where
  toEquiv := Equiv.piCongrRight (fun i => (e i).toEquiv)
  map_fun' := by
    intro n f xs
    funext i
    exact (e i).map_fun' f (fun k => xs k i)
  map_rel' := fun f _ => (hL _).elim f

/-- Math Workspace anchor: h-1c07f2d116470b5b language_pi_equiv_apply. -/
theorem language_pi_equiv_apply (hL : L.IsAlgebraic) (e : ∀ i,C i ≃[L] B i)
    (x : ∀ i,C i) (i : I) : languagePiEquiv hL e x i = e i (x i) := rfl

/-- Math Workspace anchor: h-1c07f2d116470b5b language_pi_equiv_symm_apply. -/
theorem language_pi_equiv_symm_apply (hL : L.IsAlgebraic) (e : ∀ i,C i ≃[L] B i)
    (y : ∀ i,B i) (i : I) : (languagePiEquiv hL e).symm y i = (e i).symm (y i) := rfl

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirectCoordinateKernel. -/
def subdirectCoordinateKernel (e : A →[L] (∀ i,B i)) (i : I) :
    AlgebraCongruence (interpretedFinitaryOperations L A) :=
  languageHomKernel (productCoordinateHom e i)

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirect_coordinate_kernel_rel. -/
theorem subdirect_coordinate_kernel_rel (e : A →[L] (∀ i,B i))
    (i : I) (x y : A) :
    (subdirectCoordinateKernel e i).val.r x y ↔ e x i = e y i := Iff.rfl

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirect_coordinate_kernels_inf. -/
theorem subdirect_coordinate_kernels_inf (e : A →[L] (∀ i,B i))
    (he : Function.Injective e) :
    sInf (Set.range (subdirectCoordinateKernel e)) = ⊥ :=
  (product_hom_kernel_inf_iff_injective e).2 he

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirectCoordinateEquiv. -/
noncomputable def subdirectCoordinateEquiv (hL : L.IsAlgebraic)
    (e : A →[L] (∀ i,B i)) (hs : ∀ i, Function.Surjective (productCoordinateHom e i)) (i : I) :
    Quotient (subdirectCoordinateKernel e i).val ≃[L] B i :=
  surjectiveKernelEquiv hL (productCoordinateHom e i) (hs i)

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirect_coordinate_equiv_on_class. -/
theorem subdirect_coordinate_equiv_on_class (hL : L.IsAlgebraic)
    (e : A →[L] (∀ i,B i)) (hs : ∀ i, Function.Surjective (productCoordinateHom e i))
    (i : I) (x : A) :
    subdirectCoordinateEquiv hL e hs i (Quotient.mk _ x) = e x i := rfl

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirectProductEquiv. -/
noncomputable def subdirectProductEquiv (hL : L.IsAlgebraic)
    (e : A →[L] (∀ i,B i)) (hs : ∀ i,Function.Surjective (productCoordinateHom e i)) :
    (∀ i,Quotient (subdirectCoordinateKernel e i).val) ≃[L] (∀ i,B i) :=
  languagePiEquiv hL (subdirectCoordinateEquiv hL e hs)

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirect_product_equiv_on_tuple. -/
theorem subdirect_product_equiv_on_tuple (hL : L.IsAlgebraic)
    (e : A →[L] (∀ i,B i)) (hs : ∀ i, Function.Surjective (productCoordinateHom e i))
    (q : ∀ i,Quotient (subdirectCoordinateKernel e i).val) (i : I) :
    subdirectProductEquiv hL e hs q i = subdirectCoordinateEquiv hL e hs i (q i) := rfl

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirect_kernel_diagonal_recovers_embedding. -/
theorem subdirect_kernel_diagonal_recovers_embedding (hL : L.IsAlgebraic)
    (e : A →[L] (∀ i,B i)) (hs : ∀ i,Function.Surjective (productCoordinateHom e i)) :
    (subdirectProductEquiv hL e hs).toHom.comp
      (quotientFamilyMap hL (subdirectCoordinateKernel e)) = e := by
  ext x i
  rfl

/-- Math Workspace anchor: h-1c07f2d116470b5b subdirect_recognition. -/
theorem subdirect_recognition (hL : L.IsAlgebraic)
    (e : A →[L] (∀ i,B i)) (he : Function.Injective e)
    (hs : ∀ i,Function.Surjective (productCoordinateHom e i)) :
    sInf (Set.range (subdirectCoordinateKernel e)) = ⊥ ∧
    (∀ i x, subdirectCoordinateEquiv hL e hs i (Quotient.mk _ x) = e x i) ∧
    (subdirectProductEquiv hL e hs).toHom.comp
      (quotientFamilyMap hL (subdirectCoordinateKernel e)) = e :=
  ⟨subdirect_coordinate_kernels_inf e he,subdirect_coordinate_equiv_on_class hL e hs,
    subdirect_kernel_diagonal_recovers_embedding hL e hs⟩

end Product

end MathLibrary.UniversalAlgebra.SubdirectKernelRecognition

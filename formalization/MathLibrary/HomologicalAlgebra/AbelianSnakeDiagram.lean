import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Refinements

/-! The arbitrary two-row short exact diagram of Theorem 1.9, with
literal component kernels and cokernels, instantiated by Mathlib's
standard snake lemma (not an independent reproving of it). -/
namespace MathLibrary.HomologicalAlgebra.AbelianSnakeDiagram
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {C : Type*} [Category C] [Abelian C]
variable {S T : ShortComplex C} (φ : S ⟶ T)

def kernelRow : ShortComplex C where
  f := kernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂
  g := kernel.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃
  zero := by
    apply (cancel_mono (kernel.ι φ.τ₃)).mp
    simp [assoc]

def cokernelRow : ShortComplex C where
  f := cokernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂
  g := cokernel.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃
  zero := by
    apply (cancel_epi (cokernel.π φ.τ₁)).mp
    simp [assoc]

def kernelRowι : kernelRow φ ⟶ S where
  τ₁ := kernel.ι φ.τ₁
  τ₂ := kernel.ι φ.τ₂
  τ₃ := kernel.ι φ.τ₃
  comm₁₂ := by simp [kernelRow]
  comm₂₃ := by simp [kernelRow]

def cokernelRowπ : T ⟶ cokernelRow φ where
  τ₁ := cokernel.π φ.τ₁
  τ₂ := cokernel.π φ.τ₂
  τ₃ := cokernel.π φ.τ₃
  comm₁₂ := by simp [cokernelRow]
  comm₂₃ := by simp [cokernelRow]

/-- Genuine SnakeInput with all three vertical kernels and cokernels
literally the Mathlib kernel/cokernel of the original components. -/
def snakeInput (hS : S.ShortExact) (hT : T.ShortExact) : ShortComplex.SnakeInput C where
  L₀ := kernelRow φ
  L₁ := S
  L₂ := T
  L₃ := cokernelRow φ
  v₀₁ := kernelRowι φ
  v₁₂ := φ
  v₂₃ := cokernelRowπ φ
  w₀₂ := by ext <;> simp [kernelRowι]
  w₁₃ := by ext <;> simp [cokernelRowπ]
  h₀ := by
    apply ShortComplex.isLimitOfIsLimitπ <;>
      apply (KernelFork.isLimitMapConeEquiv _ _).2 <;> exact kernelIsKernel _
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ <;>
      apply (CokernelCofork.isColimitMapCoconeEquiv _ _).2 <;> exact cokernelIsCokernel _
  L₁_exact := hS.exact
  L₂_exact := hT.exact
  epi_L₁_g := hS.epi_g
  mono_L₂_f := hT.mono_f

variable (hS : S.ShortExact) (hT : T.ShortExact)

/-- The connecting morphism of the actual arbitrary two-row diagram. -/
def connecting : kernel φ.τ₃ ⟶ cokernel φ.τ₁ := (snakeInput φ hS hT).δ

include hS hT in
theorem leftMono : Mono (kernelRow φ).f := by
  haveI : Mono (snakeInput φ hS hT).L₁.f := hS.mono_f
  exact (snakeInput φ hS hT).mono_L₀_f

include hS hT in
theorem rightEpi : Epi (cokernelRow φ).g := by
  haveI : Epi (snakeInput φ hS hT).L₂.g := hT.epi_g
  exact (snakeInput φ hS hT).epi_L₃_g

theorem snakeExact :
    (ComposableArrows.mk₅ (kernelRow φ).f (kernelRow φ).g (connecting φ hS hT)
      (cokernelRow φ).f (cokernelRow φ).g).Exact :=
  (snakeInput φ hS hT).snake_lemma

/-- The literal representative/refinement formula, for any test object
and compatible lifts into the actual upper middle and lower left terms. -/
theorem connectingFormula {A : C} (x : A ⟶ kernel φ.τ₃)
    (b : A ⟶ S.X₂) (a : A ⟶ T.X₁)
    (hb : b ≫ S.g = x ≫ kernel.ι φ.τ₃)
    (ha : a ≫ T.f = b ≫ φ.τ₂) :
    x ≫ connecting φ hS hT = a ≫ cokernel.π φ.τ₁ :=
  (snakeInput φ hS hT).δ_eq x b a hb ha

/-- The pullback identity in the source proof: r followed by δ equals
the actual lift into A' followed by the cokernel projection. -/
theorem connectingPullbackFormula :
    pullback.snd S.g (kernel.ι φ.τ₃) ≫ connecting φ hS hT =
      (snakeInput φ hS hT).φ₁ ≫ cokernel.π φ.τ₁ :=
  (snakeInput φ hS hT).snd_δ

section Naturality
variable {S' T' : ShortComplex C} (φ' : S' ⟶ T')
  (u : S ⟶ S') (v : T ⟶ T') (h : φ ≫ v = u ≫ φ')

def kernelRowMap : kernelRow φ ⟶ kernelRow φ' where
  τ₁ := kernel.map φ.τ₁ φ'.τ₁ u.τ₁ v.τ₁ (congrArg ShortComplex.Hom.τ₁ h)
  τ₂ := kernel.map φ.τ₂ φ'.τ₂ u.τ₂ v.τ₂ (congrArg ShortComplex.Hom.τ₂ h)
  τ₃ := kernel.map φ.τ₃ φ'.τ₃ u.τ₃ v.τ₃ (congrArg ShortComplex.Hom.τ₃ h)
  comm₁₂ := by
    apply (cancel_mono (kernel.ι φ'.τ₂)).mp
    simp [kernelRow,assoc,u.comm₁₂]
  comm₂₃ := by
    apply (cancel_mono (kernel.ι φ'.τ₃)).mp
    simp [kernelRow,assoc,u.comm₂₃]

def cokernelRowMap : cokernelRow φ ⟶ cokernelRow φ' where
  τ₁ := cokernel.map φ.τ₁ φ'.τ₁ u.τ₁ v.τ₁ (congrArg ShortComplex.Hom.τ₁ h)
  τ₂ := cokernel.map φ.τ₂ φ'.τ₂ u.τ₂ v.τ₂ (congrArg ShortComplex.Hom.τ₂ h)
  τ₃ := cokernel.map φ.τ₃ φ'.τ₃ u.τ₃ v.τ₃ (congrArg ShortComplex.Hom.τ₃ h)
  comm₁₂ := by
    apply (cancel_epi (cokernel.π φ.τ₁)).mp
    simp [cokernelRow,assoc,v.comm₁₂_assoc]
  comm₂₃ := by
    apply (cancel_epi (cokernel.π φ.τ₂)).mp
    simp [cokernelRow,assoc,v.comm₂₃_assoc]

variable (hS' : S'.ShortExact) (hT' : T'.ShortExact)

def snakeInputMap : snakeInput φ hS hT ⟶ snakeInput φ' hS' hT' where
  f₀ := kernelRowMap φ φ' u v h
  f₁ := u
  f₂ := v
  f₃ := cokernelRowMap φ φ' u v h
  comm₀₁ := by ext <;> simp [snakeInput,kernelRowMap,kernelRowι]
  comm₁₂ := h.symm
  comm₂₃ := by ext <;> simp [snakeInput,cokernelRowMap,cokernelRowπ]

theorem connectingNatural :
    connecting φ hS hT ≫ (cokernelRowMap φ φ' u v h).τ₁ =
      (kernelRowMap φ φ' u v h).τ₃ ≫ connecting φ' hS' hT' :=
  ShortComplex.SnakeInput.naturality_δ (snakeInputMap φ hS hT φ' u v h hS' hT')

end Naturality
end
end MathLibrary.HomologicalAlgebra.AbelianSnakeDiagram

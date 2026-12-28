import MathLibrary.HomologicalAlgebra.ShortExactChainContraction
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! Proposition 2.8 uses integer chain indices. Extend the previously
verified three-term natural-index chain by zero, preserving and reflecting
the actual homotopies and acyclicity, rather than reprove the contraction. -/
namespace MathLibrary.HomologicalAlgebra.IntegerDegreeShortExactChain
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open HomologicalComplex
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

def nonnegativeEmbedding : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n => n)
    (fun a b h => by change (a:ℤ)=(b:ℤ) at h; exact_mod_cast h)
    (by dsimp; lia)

instance embeddingRelIff : nonnegativeEmbedding.IsRelIff := by
  unfold nonnegativeEmbedding
  infer_instance

variable {A : Type*} [Category A] [Abelian A] (S : ShortComplex A)
abbrev natChain := ShortExactChainContraction.chain S

/-- Literal chain indexed by integers, extending the natural chain by zero
in negative degrees. -/
def intChain : ChainComplex A ℤ := (natChain S).extend nonnegativeEmbedding

def termIso (n : ℕ) : (intChain S).X (n:ℤ) ≅ (natChain S).X n :=
  (natChain S).extendXIso nonnegativeEmbedding rfl

theorem intChainDifferential (n : ℕ) :
    (intChain S).d ((n+1:ℕ):ℤ) (n:ℤ) =
      (termIso S (n+1)).hom ≫ ShortExactChainContraction.differential S n ≫
      (termIso S n).inv := by
  unfold intChain termIso
  rw [extend_d_eq _ _ (show nonnegativeEmbedding.f (n+1) = ((n+1:ℕ):ℤ) from rfl)
    (show nonnegativeEmbedding.f n = (n:ℤ) from rfl),ShortExactChainContraction.chain_d]

theorem negativeZero (n : ℤ) (hn : n < 0) : IsZero ((intChain S).X n) :=
  (natChain S).isZero_extend_X nonnegativeEmbedding n (by
    intro m hm
    change (m:ℤ)=n at hm
    omega)

theorem aboveTwoZero (n : ℕ) : IsZero ((intChain S).X ((n+3:ℕ):ℤ)) :=
  IsZero.of_iso (ShortExactChainContraction.chain_zero_above S n) (termIso S (n+3))

/-- Actual acyclicity in every integer degree, not just natural degrees. -/
theorem intChainAcyclic (hS : S.ShortExact) : (intChain S).Acyclic := by
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact (extend_exactAt_iff (natChain S) nonnegativeEmbedding
      (show nonnegativeEmbedding.f m = (m:ℤ) from rfl)).2
      (ShortExactChainContraction.chain_acyclic S hS m)
  · exact extend_exactAt (natChain S) nonnegativeEmbedding n (by
      intro m hm
      change (m:ℤ)=n at hm
      omega)

/-- Restriction and extension are genuine inverse operations on the
homotopy types between the two specified chain maps. -/
def contractionEquiv :
    Homotopy (𝟙 (natChain S)) (0 : natChain S ⟶ natChain S) ≃
      Homotopy (𝟙 (intChain S)) (0 : intChain S ⟶ intChain S) := by
  let e := Homotopy.extendEquiv (f:=𝟙 (natChain S)) (g:=0) nonnegativeEmbedding
  rw [extendMap_id,extendMap_zero] at e
  exact e

theorem intContractibleIffSection (hS : S.ShortExact) :
    Nonempty (Homotopy (𝟙 (intChain S)) (0 : intChain S ⟶ intChain S)) ↔
      ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · rintro ⟨h⟩
    exact (ShortExactChainContraction.contractible_iff_section S hS).1
      ⟨(contractionEquiv S).symm h⟩
  · intro h
    obtain ⟨k⟩ := (ShortExactChainContraction.contractible_iff_section S hS).2 h
    exact ⟨(contractionEquiv S) k⟩

end
end MathLibrary.HomologicalAlgebra.IntegerDegreeShortExactChain

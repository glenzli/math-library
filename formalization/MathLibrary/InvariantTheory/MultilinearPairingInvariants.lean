import MathLibrary.InvariantTheory.SymmetricPlaceTensorSpan
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

open scoped TensorProduct

namespace MathLibrary.InvariantTheory

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Math Workspace anchor: h-8f9cb189f0a84d3f

A scalar form multilinear in the vector slots and in the covector slots.
`MultilinearMap.currySumEquiv` identifies this curried form with a multilinear map on
the disjoint union of the two families of slots. -/
abbrev MixedMultilinearForm (K ι V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  MultilinearMap K (fun _ : ι => V) (MultilinearMap K (fun _ : ι => Module.Dual K V) K)

/-- Math Workspace anchor: h-8f9cb189f0a84d3f

The general linear group acts on vectors by evaluation and on covectors
by precomposition with the inverse. -/
def MixedMultilinearForm.IsGLInvariant (F : MixedMultilinearForm K ι V) : Prop :=
  ∀ (g : (Module.End K V)ˣ) (v : ι → V) (φ : ι → Module.Dual K V),
    F (fun i => (g : Module.End K V) (v i))
      (fun i => (φ i).comp (↑(g⁻¹) : Module.End K V)) = F v φ

variable [Fintype ι] [FiniteDimensional K V]

/-- Math Workspace anchor: h-8f9cb189f0a84d3f

Endomorphisms of the tensor power correspond linearly to mixed multilinear forms
by pairing the tensor of the covectors with the endomorphism applied to the vector tensor. -/
noncomputable def tensorEndMixedMultilinearEquiv :
    Module.End K (⨂[K] _ : ι, V) ≃ₗ[K] MixedMultilinearForm K ι V := by
  classical
  let T := (⨂[K] _ : ι, V)
  let TD := (⨂[K] _ : ι, Module.Dual K V)
  letI : FiniteDimensional K T :=
    Module.Finite.of_basis (Basis.piTensorProduct (fun _ : ι => Module.finBasis K V))
  let D : TD ≃ₗ[K] Module.Dual K T := PiTensorProduct.dualDistribEquiv
  let h : T ≃ₗ[K] MultilinearMap K (fun _ : ι => Module.Dual K V) K :=
    (Module.evalEquiv K T).trans
      ((D.symm.arrowCongr (LinearEquiv.refl K K)).trans PiTensorProduct.lift.symm)
  exact ((LinearEquiv.refl K T).arrowCongr h).trans PiTensorProduct.lift.symm

/-- Math Workspace anchor: h-8f9cb189f0a84d3f

Evaluating the correspondence on a tuple is the tensor-product dual pairing. -/
theorem tensorEndMixedMultilinearEquiv_apply (A : Module.End K (⨂[K] _ : ι, V))
    (v : ι → V) (φ : ι → Module.Dual K V) :
    tensorEndMixedMultilinearEquiv A v φ =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod K φ) (A (PiTensorProduct.tprod K v)) := by
  rfl

omit [FiniteDimensional K V] in
private theorem dual_tensor_comp (f : Module.End K V) (φ : ι → Module.Dual K V) :
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod K (fun i => (φ i).comp f)) =
      (PiTensorProduct.dualDistrib (PiTensorProduct.tprod K φ)).comp
        (PiTensorProduct.map (fun _ : ι => f)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.dualDistrib_apply,
    LinearMap.comp_apply, PiTensorProduct.map_tprod]

/-- Math Workspace anchor: h-8f9cb189f0a84d3f

The mixed form is invariant under the general linear group exactly when its
tensor endomorphism commutes with all invertible diagonal tensor actions. -/
theorem mixedMultilinear_isGLInvariant_iff_mem_tensorCentralizer
    (A : Module.End K (⨂[K] _ : ι, V)) :
    (tensorEndMixedMultilinearEquiv A).IsGLInvariant ↔
    A ∈ (Set.range fun g : (Module.End K V)ˣ =>
      PiTensorProduct.map (fun _ : ι => (g : Module.End K V))).centralizer := by
  let T := (⨂[K] _ : ι, V)
  let ρ : Module.End K V →* Module.End K T :=
    PiTensorProduct.mapMonoidHom.comp (Pi.constMonoidHom ι _)
  let u (g : (Module.End K V)ˣ) := Units.map ρ g
  have transport (g : (Module.End K V)ˣ) (v : ι → V) (φ : ι → Module.Dual K V) :
      tensorEndMixedMultilinearEquiv A (fun i => (g : Module.End K V) (v i))
        (fun i => (φ i).comp (↑(g⁻¹) : Module.End K V)) =
      tensorEndMixedMultilinearEquiv
        ((↑((u g)⁻¹) : Module.End K T) * A * (↑(u g) : Module.End K T)) v φ := by
    simp only [tensorEndMixedMultilinearEquiv_apply, dual_tensor_comp,
      LinearMap.comp_apply, Module.End.mul_apply]
    change PiTensorProduct.dualDistrib (PiTensorProduct.tprod K φ)
        (PiTensorProduct.map (fun _ : ι => (↑(g⁻¹) : Module.End K V))
          (A (PiTensorProduct.tprod K (fun i => (g : Module.End K V) (v i))))) =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod K φ)
        (PiTensorProduct.map (fun _ : ι => (↑(g⁻¹) : Module.End K V))
          (A (PiTensorProduct.map (fun _ : ι => (g : Module.End K V)) (PiTensorProduct.tprod K v))))
    rw [PiTensorProduct.map_tprod]
  unfold MixedMultilinearForm.IsGLInvariant
  simp only [Set.mem_centralizer_iff, Set.forall_mem_range, transport]
  apply forall_congr'
  intro g
  let G : Module.End K T := u g
  let Gi : Module.End K T := ↑((u g)⁻¹)
  have hGGi : G * Gi = 1 := (u g).mul_inv
  have hGiG : Gi * G = 1 := (u g).inv_mul
  change (∀ (v : ι → V) (φ : ι → Module.Dual K V),
    tensorEndMixedMultilinearEquiv (Gi * A * G) v φ = tensorEndMixedMultilinearEquiv A v φ) ↔
    G * A = A * G
  constructor
  · intro h
    have hfix : Gi * A * G = A := by
      apply tensorEndMixedMultilinearEquiv.injective
      ext v φ
      exact h v φ
    calc
      G * A = G * (Gi * A * G) := congrArg (G * ·) hfix.symm
      _ = A * G := by rw [← mul_assoc, ← mul_assoc, hGGi, one_mul]
  · intro h v φ
    have hfix : Gi * A * G = A := by
      rw [mul_assoc, ← h, ← mul_assoc, hGiG, one_mul]
    rw [hfix]

/-- Math Workspace anchor: h-8f9cb189f0a84d3f

The monomial determined by a bijection matching each covector with one vector. -/
noncomputable def multilinearPairingMonomial (σ : Equiv.Perm ι) : MixedMultilinearForm K ι V :=
  tensorEndMixedMultilinearEquiv ((PiTensorProduct.reindex K (fun _ : ι => V) σ.symm).toLinearMap)

/-- Math Workspace anchor: h-8f9cb189f0a84d3f

The matching monomial evaluates to the product of the ordinary pairings. -/
theorem multilinearPairingMonomial_apply (σ : Equiv.Perm ι)
    (v : ι → V) (φ : ι → Module.Dual K V) :
    multilinearPairingMonomial σ v φ = ∏ i, φ i (v (σ i)) := by
  simp only [multilinearPairingMonomial, tensorEndMixedMultilinearEquiv_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, Equiv.symm_symm, PiTensorProduct.dualDistrib_apply]

omit [Fintype ι] [FiniteDimensional K V] in
/-- Math Workspace anchor: h-8f9cb189f0a84d3f

Invariant mixed multilinear forms with equally many vector and covector slots
are exactly the complex linear span of the bijective matching monomials. -/
theorem isGLInvariant_iff_mem_span_multilinear_pairing_monomials {E : Type*}
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (d : ℕ)
    (F : MixedMultilinearForm ℂ (Fin d) E) :
    F.IsGLInvariant ↔ F ∈ Submodule.span ℂ (Set.range fun σ : Equiv.Perm (Fin d) =>
      (multilinearPairingMonomial σ : MixedMultilinearForm ℂ (Fin d) E)) := by
  let e := (tensorEndMixedMultilinearEquiv :
    Module.End ℂ (⨂[ℂ] _ : Fin d, E) ≃ₗ[ℂ] MixedMultilinearForm ℂ (Fin d) E)
  let P (σ : Equiv.Perm (Fin d)) :=
    (PiTensorProduct.reindex ℂ (fun _ : Fin d => E) σ).toLinearMap
  let S := Submodule.span ℂ (Set.range P)
  have hspan : S.map e.toLinearMap = Submodule.span ℂ (Set.range fun σ : Equiv.Perm (Fin d) =>
      (multilinearPairingMonomial σ : MixedMultilinearForm ℂ (Fin d) E)) := by
    change (Submodule.span ℂ (Set.range P)).map e.toLinearMap = _
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext H
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.symm, by simp [multilinearPairingMonomial, P, e]⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.symm, rfl⟩
  obtain ⟨A, rfl⟩ := e.surjective F
  rw [← hspan, Submodule.mem_map]
  have hmem : (∃ B ∈ S, e B = e A) ↔ A ∈ S := by
    constructor
    · rintro ⟨B, hB, h⟩
      exact e.injective h ▸ hB
    · intro hA
      exact ⟨A, hA, rfl⟩
  change (e A).IsGLInvariant ↔ ∃ B ∈ S, e B = e A
  rw [hmem]
  change (tensorEndMixedMultilinearEquiv A).IsGLInvariant ↔ A ∈ S
  rw [mixedMultilinear_isGLInvariant_iff_mem_tensorCentralizer,
    invertible_tensor_powers_centralizer_eq_span_place_permutations]
  rfl

end MathLibrary.InvariantTheory

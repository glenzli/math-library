import MathLibrary.ModelTheory.FiniteRealization
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Principal ultraproducts and finite ultrapowers

Projection to the selected coordinate gives a structure isomorphism for a
principal ultrafilter. Over a finite domain every class contains a constant.
-/

set_option autoImplicit false

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace MathLibrary.ModelTheory

universe u v w z

private abbrev PrincipalProduct {I : Type z} (M : I → Type w) (i₀ : I) :=
  (↑(pure i₀ : Ultrafilter I) : Filter I).Product M

private def principalProjection {I : Type z} {M : I → Type w} (i₀ : I) :
    PrincipalProduct M i₀ → M i₀ :=
  Quotient.lift (fun a => a i₀) fun _ _ equal => by
    change ∀ᶠ i in (↑(pure i₀ : Ultrafilter I) : Filter I), _ at equal
    simpa [Ultrafilter.coe_pure] using equal

private theorem principalProjection_bijective {I : Type z} {M : I → Type w}
    [∀ i, Nonempty (M i)] (i₀ : I) : Function.Bijective (principalProjection (M := M) i₀) := by
  classical
  constructor
  · intro a b equal
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        apply Quotient.sound'
        change ∀ᶠ i in (↑(pure i₀ : Ultrafilter I) : Filter I), a i = b i
        simpa [Ultrafilter.coe_pure] using equal
  · intro a
    let representative (i : I) : M i :=
      if h : i = i₀ then h.symm ▸ a else Classical.choice (inferInstance : Nonempty (M i))
    refine ⟨(↑representative : PrincipalProduct M i₀), ?_⟩
    change representative i₀ = a
    simp [representative]

/-- Math Workspace anchor: h-2b9e286fd1d04324 (The principal isomorphism).
Evaluation at the principal coordinate respects all function and relation symbols. -/
noncomputable def principalUltraproductEquiv {I : Type z} (M : I → Type w) (i₀ : I)
    {L : Language.{u,v}} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] :
    (PrincipalProduct M i₀) ≃[L] M i₀ where
  toEquiv := Equiv.ofBijective (principalProjection i₀) (principalProjection_bijective i₀)
  map_fun' := by
    intro n f x
    classical
    have represents (j : Fin n) : ∃ a : ∀ i, M i, (↑a : PrincipalProduct M i₀) = x j :=
      Quotient.exists_rep (x j)
    choose a ha using represents
    have hx : x = (fun j => (↑(a j) : PrincipalProduct M i₀)) :=
      funext fun j => (ha j).symm
    rw [hx]
    have casts := Ultraproduct.funMap_cast (M := M)
      (u := (pure i₀ : Ultrafilter I)) f a
    exact congrArg (principalProjection (M := M) i₀) casts
  map_rel' := by
    intro n r x
    classical
    have represents (j : Fin n) : ∃ a : ∀ i, M i, (↑a : PrincipalProduct M i₀) = x j :=
      Quotient.exists_rep (x j)
    choose a ha using represents
    have hx : x = (fun j => (↑(a j) : PrincipalProduct M i₀)) :=
      funext fun j => (ha j).symm
    rw [hx]
    have truth := relMap_quotient_mk' ((↑(pure i₀ : Ultrafilter I) : Filter I).productSetoid M) r a
    change RelMap (L := L) (M := M i₀) r (fun j => a j i₀) ↔ _
    have atPrincipal : RelMap (L := L) (M := M i₀) r (fun j => a j i₀) ↔
        ∀ᶠ i in (↑(pure i₀ : Ultrafilter I) : Filter I), RelMap r (fun j => a j i) := by
      simp [Ultrafilter.coe_pure]
    exact atPrincipal.trans truth.symm

/-- On representatives the principal isomorphism is the indicated coordinate value. -/
theorem principalUltraproductEquiv_apply {I : Type z} (M : I → Type w) (i₀ : I)
    {L : Language.{u,v}} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] (a : ∀ i, M i) :
    principalUltraproductEquiv M i₀ (L := L) (↑a) = a i₀ :=
  rfl

/-- Math Workspace anchor: h-2b9e286fd1d04324 (Surjectivity on a finite domain).
In a finite ultrapower a fiber of every representative belongs to the ultrafilter. -/
theorem ultrapowerDiagonal_surjective_of_finite
    {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] [Finite M]
    {I : Type z} (U : Ultrafilter I) : Function.Surjective (ultrapowerDiagonal (L := L) (M := M) U) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ a =>
    have hasFiber : ∀ᶠ i in U, ∃ m : M, m = a i :=
      Eventually.of_forall fun i => ⟨a i, rfl⟩
    obtain ⟨m, agrees⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hasFiber
    exact ⟨m, Quotient.sound' agrees⟩

end MathLibrary.ModelTheory

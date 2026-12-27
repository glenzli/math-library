import MathLibrary.UniversalAlgebra.PlonkaRegularIdentities
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Hom.Lattice

/-! The actual index projection and quotient of a Płonka sum, and maps
induced by morphisms of semilattice-indexed systems. -/

namespace MathLibrary.UniversalAlgebra

universe u v w z z2

variable {I : Type w} [SemilatticeSup I] {Ω : Type v} {arity : Ω → ℕ}
variable {A : I → Type z}

/-- Math Workspace anchor: h-3412af9370ae069f plonka_index_op. -/
def plonka_index_op (s : Ω) (x : Fin (arity s+1) → I) : I := positive_join x

/-- Math Workspace anchor: h-3412af9370ae069f plonka_projection. -/
def plonka_projection (A : I → Type z) : (Σ i, A i) → I := Sigma.fst

/-- Math Workspace anchor: h-3412af9370ae069f plonka_projection_hom. -/
theorem plonka_projection_hom (P : PlonkaSystem A arity) (s : Ω)
    (x : Fin (arity s+1) → (Σ i, A i)) :
    plonka_projection A (plonka_sum_op P s x) =
      plonka_index_op s (fun i => plonka_projection A (x i)) := rfl

omit [SemilatticeSup I] in
/-- Math Workspace anchor: h-3412af9370ae069f plonka_projection_surjective. -/
theorem plonka_projection_surjective (hA : ∀ i, Nonempty (A i)) :
    Function.Surjective (plonka_projection A) := by
  intro i
  obtain ⟨a⟩ := hA i
  exact ⟨⟨i,a⟩,rfl⟩

/-- Math Workspace anchor: h-3412af9370ae069f plonka_projection_kernel. -/
def plonka_projection_kernel (A : I → Type z) : Setoid (Σ i, A i) :=
  Setoid.ker (plonka_projection A)

omit [SemilatticeSup I] in
/-- Math Workspace anchor: h-3412af9370ae069f plonka_kernel_iff_same_fiber. -/
theorem plonka_kernel_iff_same_fiber (x y : Σ i, A i) :
    (plonka_projection_kernel A).r x y ↔ x.1 = y.1 := Iff.rfl

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_kernel_compatible. -/
theorem plonka_kernel_compatible (P : PlonkaSystem A arity) (s : Ω)
    (x y : Fin (arity s+1) → (Σ i, A i))
    (h : ∀ r, (plonka_projection_kernel A).r (x r) (y r)) :
    (plonka_projection_kernel A).r (plonka_sum_op P s x) (plonka_sum_op P s y) := by
  change positive_join (fun r => (x r).1) = positive_join (fun r => (y r).1)
  rw [show (fun r => (x r).1) = (fun r => (y r).1) from funext h]

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_kernel_equiv_index. -/
noncomputable def plonka_kernel_equiv_index (hA : ∀ i, Nonempty (A i)) :
    Quotient (plonka_projection_kernel A) ≃ I :=
  Setoid.quotientKerEquivOfSurjective _ (plonka_projection_surjective hA)

omit [SemilatticeSup I] in
/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_kernel_equiv_index_mk. -/
theorem plonka_kernel_equiv_index_mk (hA : ∀ i, Nonempty (A i)) (a : Σ i, A i) :
    plonka_kernel_equiv_index hA (Quotient.mk _ a) = a.1 := rfl

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_quotient_op. -/
noncomputable def plonka_quotient_op (hA : ∀ i, Nonempty (A i)) (s : Ω)
    (x : Fin (arity s+1) → Quotient (plonka_projection_kernel A)) :
    Quotient (plonka_projection_kernel A) :=
  (plonka_kernel_equiv_index hA).symm
    (plonka_index_op s (fun r => plonka_kernel_equiv_index hA (x r)))

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_quotient_op_projection. -/
theorem plonka_quotient_op_projection (hA : ∀ i, Nonempty (A i)) (s : Ω)
    (x : Fin (arity s+1) → Quotient (plonka_projection_kernel A)) :
    plonka_kernel_equiv_index hA (plonka_quotient_op hA s x) =
      plonka_index_op s (fun r => plonka_kernel_equiv_index hA (x r)) :=
  (plonka_kernel_equiv_index hA).apply_symm_apply _

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_quotient_op_mk. -/
theorem plonka_quotient_op_mk (P : PlonkaSystem A arity) (hA : ∀ i, Nonempty (A i))
    (s : Ω) (x : Fin (arity s+1) → (Σ i, A i)) :
    plonka_quotient_op hA s (fun r => Quotient.mk _ (x r)) =
      Quotient.mk _ (plonka_sum_op P s x) := by
  apply (plonka_kernel_equiv_index hA).injective
  rw [plonka_quotient_op_projection, plonka_kernel_equiv_index_mk]
  rfl

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_quotient_op_unique. -/
theorem plonka_quotient_op_unique (P : PlonkaSystem A arity) (hA : ∀ i, Nonempty (A i))
    (s : Ω) (f : (Fin (arity s+1) → Quotient (plonka_projection_kernel A)) →
      Quotient (plonka_projection_kernel A))
    (hf : ∀ x : Fin (arity s+1) → (Σ i, A i),
      f (fun r => Quotient.mk _ (x r)) = Quotient.mk _ (plonka_sum_op P s x)) :
    f = plonka_quotient_op hA s := by
  classical
  funext x
  have hs : ∀ r, ∃ a : Σ i, A i, Quotient.mk (plonka_projection_kernel A) a = x r :=
    fun r => Quotient.exists_rep (x r)
  choose a ha using hs
  have hEq : x = fun r => Quotient.mk _ (a r) := funext (fun r => (ha r).symm)
  rw [hEq, hf, plonka_quotient_op_mk P]

omit [SemilatticeSup I] in
/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_projection_injective_singleton_fibers. -/
theorem plonka_projection_injective_singleton_fibers (hS : ∀ i, Subsingleton (A i)) :
    Function.Injective (plonka_projection A) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change i = j at h
  subst j
  have hxy : x = y := (hS i).elim x y
  rw [hxy]

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_singleton_equiv_index. -/
noncomputable def plonka_singleton_equiv_index (hA : ∀ i, Nonempty (A i))
    (hS : ∀ i, Subsingleton (A i)) : (Σ i, A i) ≃ I :=
  Equiv.ofBijective (plonka_projection A)
    ⟨plonka_projection_injective_singleton_fibers hS, plonka_projection_surjective hA⟩

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_singleton_equiv_preserves. -/
theorem plonka_singleton_equiv_preserves (P : PlonkaSystem A arity)
    (hA : ∀ i, Nonempty (A i)) (hS : ∀ i, Subsingleton (A i))
    (s : Ω) (x : Fin (arity s+1) → (Σ i, A i)) :
    plonka_singleton_equiv_index hA hS (plonka_sum_op P s x) =
      plonka_index_op s (fun r => plonka_singleton_equiv_index hA hS (x r)) :=
  plonka_projection_hom P s x

/-- Math Workspace anchor: h-1e12c7e7e94bcfae plonka_singleton_equiv_symm_preserves. -/
theorem plonka_singleton_equiv_symm_preserves (P : PlonkaSystem A arity)
    (hA : ∀ i, Nonempty (A i)) (hS : ∀ i, Subsingleton (A i))
    (s : Ω) (x : Fin (arity s+1) → I) :
    (plonka_singleton_equiv_index hA hS).symm (plonka_index_op s x) =
      plonka_sum_op P s (fun r => (plonka_singleton_equiv_index hA hS).symm (x r)) := by
  apply (plonka_singleton_equiv_index hA hS).injective
  rw [Equiv.apply_symm_apply, plonka_singleton_equiv_preserves]
  congr 1
  funext r
  exact (Equiv.apply_symm_apply _ _).symm

variable {J : Type u} [SemilatticeSup J] {B : J → Type z2}

/-- Math Workspace anchor: h-48c5e2e30a5437fe PlonkaSystemMorphism. -/
structure PlonkaSystemMorphism (P : PlonkaSystem A arity) (Q : PlonkaSystem B arity) where
  index : SupHom I J
  fiber : ∀ i, A i → B (index i)
  fiber_hom : ∀ i s (x : Fin (arity s+1) → A i),
    fiber i (P.ops i s x) = Q.ops (index i) s (fun r => fiber i (x r))
  natural : ∀ {i j} (h : i ≤ j) (x : A i),
    fiber j (P.transport h x) = Q.transport (OrderHomClass.monotone index h) (fiber i x)

/-- Math Workspace anchor: h-48c5e2e30a5437fe sup_hom_preserves_positive_join. -/
theorem sup_hom_preserves_positive_join (f : SupHom I J) {m : ℕ} (x : Fin (m+1) → I) :
    f (positive_join x) = positive_join (fun r => f (x r)) :=
  map_finset_sup' f _ x

/-- Math Workspace anchor: h-48c5e2e30a5437fe plonka_sum_map. -/
def plonka_sum_map {P : PlonkaSystem A arity} {Q : PlonkaSystem B arity}
    (f : PlonkaSystemMorphism P Q) (x : Σ i, A i) : Σ j, B j :=
  ⟨f.index x.1, f.fiber x.1 x.2⟩

/-- Math Workspace anchor: h-48c5e2e30a5437fe plonka_sum_map_preserves. -/
theorem plonka_sum_map_preserves {P : PlonkaSystem A arity} {Q : PlonkaSystem B arity}
    (f : PlonkaSystemMorphism P Q) (s : Ω) (x : Fin (arity s+1) → (Σ i, A i)) :
    plonka_sum_map f (plonka_sum_op P s x) =
      plonka_sum_op Q s (fun r => plonka_sum_map f (x r)) := by
  let j := positive_join (fun r => (x r).1)
  have hj : positive_join (fun r => (plonka_sum_map f (x r)).1) = f.index j :=
    (sup_hom_preserves_positive_join f.index (fun r => (x r).1)).symm
  have hle (r : Fin (arity s+1)) : (plonka_sum_map f (x r)).1 ≤ f.index j :=
    OrderHomClass.monotone f.index (input_le_positive_join (fun r => (x r).1) r)
  rw [plonka_sum_op_at Q s _ (f.index j) hj hle]
  change (⟨f.index j, f.fiber j (P.ops j s _)⟩ : Σ j, B j) = _
  rw [f.fiber_hom]
  congr 1
  congr 1
  funext r
  exact f.natural (input_le_positive_join (fun r => (x r).1) r) (x r).2

end MathLibrary.UniversalAlgebra

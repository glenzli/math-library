import MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution
import Mathlib.Data.List.Cycle
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Degree-zero Hochschild homology of tensor algebras

We use the actual normalized Hochschild bar groups in degrees zero and
one and compute the cokernel of their differential. The quotient of words
by cyclic permutation gives precisely its basis, in every characteristic.
-/

set_option autoImplicit false
open Module Finsupp
open scoped TensorProduct
namespace MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildZero
open FreeAlgebraWordCutResolution

section Normalized
variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]

abbrev Reduced := A ⧸ k ∙ (1 : A)

/-- The commutator, bilinear over the base field. -/
noncomputable def commutator_bilinear : A →ₗ[k] A →ₗ[k] A :=
  LinearMap.mul k A - (LinearMap.mul k A).flip

@[simp] lemma commutator_bilinear_apply (a c : A) :
    commutator_bilinear k A a c = a*c-c*a := rfl

/-- Commutators descend in the second variable modulo scalars because the
commutator with 1 vanishes. -/
noncomputable def reduced_commutator (a : A) : Reduced k A →ₗ[k] A :=
  Submodule.liftQSpanSingleton (1 : A) (commutator_bilinear k A a) (by simp)

@[simp] lemma reduced_commutator_mk (a c : A) :
    reduced_commutator k A a (Submodule.Quotient.mk c) = a*c-c*a := by
  simp [reduced_commutator]

noncomputable def reduced_commutator_bilinear : A →ₗ[k] Reduced k A →ₗ[k] A where
  toFun := reduced_commutator k A
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨c, rfl⟩ := (k ∙ (1 : A)).mkQ_surjective x
    change reduced_commutator k A (a+b) (Submodule.Quotient.mk c) =
      reduced_commutator k A a (Submodule.Quotient.mk c) +
      reduced_commutator k A b (Submodule.Quotient.mk c)
    simp [add_mul, mul_add]
    abel
  map_smul' r a := by
    apply LinearMap.ext
    intro x
    obtain ⟨c, rfl⟩ := (k ∙ (1 : A)).mkQ_surjective x
    change reduced_commutator k A (r • a) (Submodule.Quotient.mk c) =
      r • reduced_commutator k A a (Submodule.Quotient.mk c)
    simp [smul_sub]

/-- The degree-one normalized Hochschild bar differential
b(a[c]) = ac - ca, with no higher-degree model assumed. -/
noncomputable def normalized_boundary : A ⊗[k] Reduced k A →ₗ[k] A :=
  TensorProduct.lift (reduced_commutator_bilinear k A)

@[simp] theorem normalized_boundary_tmul (a c : A) :
    normalized_boundary k A (a ⊗ₜ[k] (Submodule.Quotient.mk c)) = a*c-c*a :=
  reduced_commutator_mk k A a c

/-- Degree-zero normalized Hochschild homology: all degree-zero chains
are cycles, so H_0 is the quotient by the degree-one bar differential. -/
abbrev HH0 := A ⧸ LinearMap.range (normalized_boundary k A)

noncomputable def bar_class : A →ₗ[k] HH0 k A :=
  (LinearMap.range (normalized_boundary k A)).mkQ

theorem bar_class_commute (a c : A) :
    bar_class k A (a*c) = bar_class k A (c*a) := by
  apply (Submodule.Quotient.eq _).2
  exact ⟨a ⊗ₜ[k] Submodule.Quotient.mk c, normalized_boundary_tmul k A a c⟩

end Normalized

section BasedAlgebra
variable (k : Type*) [Field k] (α : Type*)
variable (A : Type*) [Ring A] [Algebra k A]
variable (B : Basis (List α) k A)
variable (hB : ∀ l r : List α, B l * B r = B (l++r))

/-- Maps each word basis vector to its necklace basis vector. -/
noncomputable def cycle_map : A →ₗ[k] (Cycle α →₀ k) :=
  B.constr k fun w => single (w : Cycle α) 1

@[simp] lemma cycle_map_basis (w : List α) :
    cycle_map k α A B (B w) = single (w : Cycle α) 1 := by
  simp [cycle_map]

include hB

lemma cycle_map_product_zero (l r : List α) :
    cycle_map k α A B (B l * B r - B r * B l) = 0 := by
  have h : ((l ++ r : List α) : Cycle α) = ((r ++ l : List α) : Cycle α) :=
    Cycle.coe_eq_coe.mpr List.isRotated_append
  rw [hB l r, hB r l, map_sub, cycle_map_basis, cycle_map_basis, h, sub_self]

/-- The word-to-cycle map kills every commutator, by bilinearity and the
actual basis; not just the generators. -/
lemma cycle_map_commutator (a c : A) :
    cycle_map k α A B (a*c-c*a) = 0 := by
  have h : (LinearMap.comp (cycle_map k α A B) (commutator_bilinear k A a)) = 0 := by
    apply B.ext
    intro w
    change cycle_map k α A B (a * B w - B w * a) = 0
    have h' : (cycle_map k α A B).comp ((commutator_bilinear k A).flip (B w)) = 0 := by
      apply B.ext
      intro v
      exact cycle_map_product_zero k α A B hB v w
    exact LinearMap.congr_fun h' a
  exact LinearMap.congr_fun h c

lemma cycle_map_vanishes :
    LinearMap.range (normalized_boundary k A) ≤ LinearMap.ker (cycle_map k α A B) := by
  intro x hx
  obtain ⟨t, rfl⟩ := hx
  change cycle_map k α A B (normalized_boundary k A t) = 0
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    obtain ⟨c, rfl⟩ := (k ∙ (1 : A)).mkQ_surjective y
    change cycle_map k α A B
      (normalized_boundary k A (a ⊗ₜ[k] Submodule.Quotient.mk c)) = 0
    rw [normalized_boundary_tmul]
    exact cycle_map_commutator k α A B hB a c
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_zero]

noncomputable def hh0_to_cycles : HH0 k A →ₗ[k] (Cycle α →₀ k) :=
  (LinearMap.range (normalized_boundary k A)).liftQ (cycle_map k α A B)
    (cycle_map_vanishes k α A B hB)

@[simp] lemma hh0_to_cycles_basis (w : List α) :
    hh0_to_cycles k α A B hB (bar_class k A (B w)) = single (w : Cycle α) 1 := by
  change cycle_map k α A B (B w) = _
  exact cycle_map_basis k α A B w

lemma rotated_class_eq {l r : List α} (hr : List.IsRotated l r) :
    bar_class k A (B l) = bar_class k A (B r) := by
  obtain ⟨n, rfl⟩ := hr
  let s := l.take (n % l.length)
  let t := l.drop (n % l.length)
  have hst : s ++ t = l := List.take_append_drop _ _
  have hts : t ++ s = l.rotate n := List.rotate_eq_drop_append_take_mod.symm
  calc
    bar_class k A (B l) = bar_class k A (B s * B t) := by rw [hB, hst]
    _ = bar_class k A (B t * B s) := bar_class_commute k A (B s) (B t)
    _ = bar_class k A (B (l.rotate n)) := by rw [hB, hts]

/-- Taking a representative of the cycle yields a well-defined homology
class, because every rotation is a cut followed by concatenation. -/
noncomputable def cycle_class : Cycle α → HH0 k A :=
  Quotient.lift (fun w : List α => bar_class k A (B w))
    (fun _ _ h => rotated_class_eq k α A B hB h)

@[simp] lemma cycle_class_coe (w : List α) :
    cycle_class k α A B hB (w : Cycle α) = bar_class k A (B w) := rfl

noncomputable def cycles_to_hh0 : (Cycle α →₀ k) →ₗ[k] HH0 k A :=
  Finsupp.linearCombination k (cycle_class k α A B hB)

@[simp] lemma cycles_to_hh0_single (c : Cycle α) :
    cycles_to_hh0 k α A B hB (single c 1) = cycle_class k α A B hB c := by
  simp [cycles_to_hh0]

/-- Actual degree-zero normalized bar homology is the free vector space on
rotation classes of words. This holds over arbitrary characteristic. -/
noncomputable def hh0_cycle_equiv : HH0 k A ≃ₗ[k] (Cycle α →₀ k) :=
  LinearEquiv.ofLinear (hh0_to_cycles k α A B hB) (cycles_to_hh0 k α A B hB)
    (by
      apply Finsupp.lhom_ext'
      intro c
      apply LinearMap.ext_ring
      obtain ⟨w⟩ := c
      simp [LinearMap.comp_apply]) (by
      apply LinearMap.ext
      intro x
      obtain ⟨x, rfl⟩ := (LinearMap.range (normalized_boundary k A)).mkQ_surjective x
      have h : ((cycles_to_hh0 k α A B hB).comp
          (hh0_to_cycles k α A B hB)).comp (bar_class k A) = bar_class k A := by
        apply B.ext
        intro w
        simp [LinearMap.comp_apply]
      exact LinearMap.congr_fun h x)

@[simp] theorem hh0_cycle_equiv_class (w : List α) :
    hh0_cycle_equiv k α A B hB (bar_class k A (B w)) = single (w : Cycle α) 1 :=
  hh0_to_cycles_basis k α A B hB w

noncomputable def hh0_cycle_basis : Basis (Cycle α) k (HH0 k A) :=
  Finsupp.basisSingleOne.map (hh0_cycle_equiv k α A B hB).symm

@[simp] theorem hh0_cycle_basis_class (w : List α) :
    hh0_cycle_basis k α A B hB (w : Cycle α) = bar_class k A (B w) := by
  apply (hh0_cycle_equiv k α A B hB).injective
  simp [hh0_cycle_basis]

omit hB in
/-- The length-m part of the degree-zero homology, defined as the span of
actual classes of words with exactly that length. -/
noncomputable def hh0_degree (m : ℕ) : Submodule k (HH0 k A) :=
  Submodule.span k (Set.range fun w : {w : List α // w.length = m} =>
    bar_class k A (B w.1))

theorem hh0_cycle_equiv_degree (m : ℕ) :
    (hh0_degree k α A B m).map (hh0_cycle_equiv k α A B hB).toLinearMap =
      Finsupp.supported k k {c : Cycle α | c.length = m} := by
  rw [hh0_degree, Submodule.map_span, Finsupp.supported_eq_span_single]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
    exact ⟨(w : Cycle α), (Cycle.length_coe w).trans hw,
      (hh0_cycle_equiv_class k α A B hB w).symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨w⟩ := c
    change w.length = m at hc
    exact ⟨bar_class k A (B w), ⟨⟨w,hc⟩, rfl⟩,
      hh0_cycle_equiv_class k α A B hB w⟩

/-- Each homogeneous piece is the free vector space on the rotation classes
of the prescribed word length. -/
noncomputable def hh0_degree_equiv (m : ℕ) :
    hh0_degree k α A B m ≃ₗ[k] ({c : Cycle α // c.length = m} →₀ k) :=
  ((hh0_cycle_equiv k α A B hB).submoduleMap _).trans
    ((LinearEquiv.ofEq _ _ (hh0_cycle_equiv_degree k α A B hB m)).trans
      (Finsupp.supportedEquivFinsupp {c : Cycle α | c.length = m}))

omit hB in
noncomputable def hh0_degree_word_class {m : ℕ}
    (w : {w : List α // w.length = m}) : hh0_degree k α A B m :=
  ⟨bar_class k A (B w.1), Submodule.subset_span ⟨w, rfl⟩⟩

theorem hh0_degree_equiv_class {m : ℕ} (w : {w : List α // w.length = m}) :
    hh0_degree_equiv k α A B hB m (hh0_degree_word_class k α A B w) =
      single ⟨(w.1 : Cycle α), (Cycle.length_coe w.1).trans w.2⟩ 1 := by
  classical
  let e := Finsupp.supportedEquivFinsupp (R := k) (M := k) {c : Cycle α | c.length = m}
  apply e.symm.injective
  apply Subtype.ext
  change (e.symm (e ((LinearEquiv.ofEq _ _
    (hh0_cycle_equiv_degree k α A B hB m))
    ((hh0_cycle_equiv k α A B hB).submoduleMap _
      (hh0_degree_word_class k α A B w)))) : Cycle α →₀ k) = _
  rw [LinearEquiv.symm_apply_apply]
  change hh0_cycle_equiv k α A B hB (bar_class k A (B w.1)) = _
  rw [hh0_cycle_equiv_class]
  exact (Finsupp.supportedEquivFinsupp_symm_single (R := k)
    {c : Cycle α | c.length = m}
    ⟨(w.1 : Cycle α), (Cycle.length_coe w.1).trans w.2⟩ (1 : k)).symm

omit hB in
theorem cycle_length_zero_unique (c : Cycle α) : c.length = 0 ↔ c = Cycle.nil := by
  obtain ⟨w⟩ := c
  change w.length = 0 ↔ (w : Cycle α) = Cycle.nil
  rw [Cycle.coe_eq_nil, List.length_eq_zero_iff]

@[implicit_reducible]
noncomputable def unique_length_zero_cycle : Unique {c : Cycle α // c.length = 0} where
  default := ⟨Cycle.nil, Cycle.length_nil⟩
  uniq c := Subtype.ext ((cycle_length_zero_unique α c.1).mp c.2)

/-- The empty word contributes one copy of the base field, not an empty
homogeneous component. -/
noncomputable def hh0_degree_zero_equiv : hh0_degree k α A B 0 ≃ₗ[k] k :=
  letI := unique_length_zero_cycle α
  (hh0_degree_equiv k α A B hB 0).trans
    (Finsupp.LinearEquiv.finsuppUnique k k {c : Cycle α // c.length = 0})

end BasedAlgebra

section TensorAlgebra
variable (k : Type*) [Field k] (α V : Type*) [AddCommGroup V] [Module k V]
variable (b : Basis α k V)

local notation "A" => TensorAlgebra k V

/-- The word basis transported from the already published free-algebra
basis to the actual tensor algebra of V. -/
noncomputable def tensor_word_basis : Basis (List α) k A :=
  (algebra_word_basis k α).map (TensorAlgebra.equivFreeAlgebra b).symm.toLinearEquiv

lemma tensor_word_basis_mul (l r : List α) :
    tensor_word_basis k α V b l * tensor_word_basis k α V b r =
      tensor_word_basis k α V b (l ++ r) := by
  change (TensorAlgebra.equivFreeAlgebra b).symm (algebra_word_basis k α l) *
    (TensorAlgebra.equivFreeAlgebra b).symm (algebra_word_basis k α r) =
      (TensorAlgebra.equivFreeAlgebra b).symm (algebra_word_basis k α (l ++ r))
  rw [← map_mul, algebra_word_basis_mul]

@[simp] theorem tensor_word_basis_nil : tensor_word_basis k α V b [] = 1 := by
  have h : LinearMap.mulLeft k (tensor_word_basis k α V b []) = LinearMap.id := by
    apply (tensor_word_basis k α V b).ext
    intro w
    change tensor_word_basis k α V b [] * tensor_word_basis k α V b w =
      tensor_word_basis k α V b w
    rw [tensor_word_basis_mul]
    rfl
  simpa using LinearMap.congr_fun h (1 : A)

@[simp] theorem tensor_word_basis_singleton (a : α) :
    tensor_word_basis k α V b [a] = TensorAlgebra.ι k (b a) := by
  change (TensorAlgebra.equivFreeAlgebra b).symm (algebra_word_basis k α [a]) = _
  rw [algebra_word_basis_singleton]
  apply (TensorAlgebra.equivFreeAlgebra b).injective
  simp [TensorAlgebra.equivFreeAlgebra_ι_apply]

theorem tensor_word_basis_cons (a : α) (w : List α) :
    tensor_word_basis k α V b (a::w) =
      TensorAlgebra.ι k (b a) * tensor_word_basis k α V b w := by
  rw [← tensor_word_basis_singleton k α V b a, tensor_word_basis_mul]
  rfl

/-- Actual normalized bar HH_0 of the textbook tensor algebra, with the
full rotation-orbit basis and no restriction on the characteristic. -/
noncomputable def tensor_hh0_cycle_equiv : HH0 k A ≃ₗ[k] (Cycle α →₀ k) :=
  hh0_cycle_equiv k α A (tensor_word_basis k α V b) (tensor_word_basis_mul k α V b)

@[simp] theorem tensor_hh0_cycle_equiv_class (w : List α) :
    tensor_hh0_cycle_equiv k α V b (bar_class k A (tensor_word_basis k α V b w)) =
      single (w : Cycle α) 1 :=
  hh0_cycle_equiv_class k α A _ _ w

noncomputable def tensor_hh0_degree_basis (m : ℕ) :
    Basis {c : Cycle α // c.length = m} k (hh0_degree k α A (tensor_word_basis k α V b) m) :=
  Finsupp.basisSingleOne.map
    (hh0_degree_equiv k α A (tensor_word_basis k α V b) (tensor_word_basis_mul k α V b) m).symm

theorem tensor_hh0_degree_basis_class {m : ℕ} (w : {w : List α // w.length = m}) :
    tensor_hh0_degree_basis k α V b m
      ⟨(w.1 : Cycle α), (Cycle.length_coe w.1).trans w.2⟩ =
      hh0_degree_word_class k α A (tensor_word_basis k α V b) w := by
  apply (hh0_degree_equiv k α A (tensor_word_basis k α V b)
    (tensor_word_basis_mul k α V b) m).injective
  simp [tensor_hh0_degree_basis, hh0_degree_equiv_class]

noncomputable def tensor_hh0_degree_zero_equiv :
    hh0_degree k α A (tensor_word_basis k α V b) 0 ≃ₗ[k] k :=
  hh0_degree_zero_equiv k α A (tensor_word_basis k α V b) (tensor_word_basis_mul k α V b)

theorem tensor_hh0_degree_zero_unit :
    tensor_hh0_degree_zero_equiv k α V b
      (hh0_degree_word_class k α A (tensor_word_basis k α V b) ⟨[], rfl⟩) = 1 := by
  letI := unique_length_zero_cycle α
  change Finsupp.LinearEquiv.finsuppUnique k k {c : Cycle α // c.length = 0}
    (hh0_degree_equiv k α A (tensor_word_basis k α V b) _ 0
      (hh0_degree_word_class k α A (tensor_word_basis k α V b) ⟨[],rfl⟩)) = 1
  rw [hh0_degree_equiv_class, Finsupp.LinearEquiv.finsuppUnique_apply]
  rw [show (default : {c : Cycle α // c.length = 0}) =
    ⟨↑([] : List α), rfl⟩ from Subsingleton.elim _ _]
  exact Finsupp.single_eq_same

end TensorAlgebra
end MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildZero

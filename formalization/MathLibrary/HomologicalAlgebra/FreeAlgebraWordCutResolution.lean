import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Abel
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorAlgebra.Basis

/-!
# The free tensor-algebra word-cut resolution

Marked letters and the two adjacent cuts give a split exact word-basis
sequence over the ground field. The contraction is explicit and finite on
each word. Canonical tensor bases then transport exactness to the actual
tensor terms. The resulting maps satisfy the multiplication and boundary
formulas on arbitrary pure tensors and commute with both outer actions.
-/

set_option autoImplicit false

open Finsupp
namespace MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution
variable (k : Type*) [Field k] (α : Type*)

abbrev WordModule := List α →₀ k
abbrev CutModule := (List α × List α) →₀ k
abbrev MarkModule := (List α × α × List α) →₀ k

noncomputable def word_basis (w : List α) : WordModule k α :=
  Finsupp.single w 1

noncomputable def cut_basis (l r : List α) : CutModule k α :=
  Finsupp.single (l, r) 1

noncomputable def mark_basis (l : List α) (a : α) (r : List α) : MarkModule k α :=
  Finsupp.single (l, a, r) 1

noncomputable def multiply_cuts : CutModule k α →ₗ[k] WordModule k α :=
  Finsupp.linearCombination k fun p => word_basis k α (p.1 ++ p.2)

noncomputable def mark_boundary : MarkModule k α →ₗ[k] CutModule k α :=
  Finsupp.linearCombination k fun p =>
    cut_basis k α (p.1 ++ [p.2.1]) p.2.2 - cut_basis k α p.1 (p.2.1 :: p.2.2)

noncomputable def left_section : WordModule k α →ₗ[k] CutModule k α :=
  Finsupp.linearCombination k fun w => cut_basis k α [] w

@[simp] lemma multiply_cuts_basis (l r : List α) :
    multiply_cuts k α (cut_basis k α l r) = word_basis k α (l ++ r) := by
  simp [multiply_cuts, cut_basis]

@[simp] lemma mark_boundary_basis (l : List α) (a : α) (r : List α) :
    mark_boundary k α (mark_basis k α l a r) =
      cut_basis k α (l ++ [a]) r - cut_basis k α l (a :: r) := by
  simp [mark_boundary, mark_basis]

@[simp] lemma left_section_basis (w : List α) :
    left_section k α (word_basis k α w) = cut_basis k α [] w := by
  simp [left_section, word_basis]

noncomputable def sweep (l r : List α) : MarkModule k α :=
  (List.reverseRecOn (motive := fun _ => List α → MarkModule k α) l
    (fun _ => 0) (fun xs a rec rr => rec (a :: rr) + mark_basis k α xs a rr)) r

@[simp] lemma sweep_nil (r : List α) : sweep k α [] r = 0 := by
  simp [sweep]

@[simp] lemma sweep_append_singleton (l : List α) (a : α) (r : List α) :
    sweep k α (l ++ [a]) r = sweep k α l (a :: r) + mark_basis k α l a r := by
  simp [sweep]

lemma mark_boundary_sweep (l r : List α) :
    mark_boundary k α (sweep k α l r) =
      cut_basis k α l r - cut_basis k α [] (l ++ r) := by
  induction l using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton l a ih =>
    rw [sweep_append_singleton, map_add, ih, mark_boundary_basis]
    simp only [List.append_assoc, List.singleton_append]
    abel

noncomputable def sweep_cuts : CutModule k α →ₗ[k] MarkModule k α :=
  Finsupp.linearCombination k fun p => sweep k α p.1 p.2

@[simp] lemma sweep_cuts_basis (l r : List α) :
    sweep_cuts k α (cut_basis k α l r) = sweep k α l r := by
  simp [sweep_cuts, cut_basis]

lemma sweep_after_boundary :
    (sweep_cuts k α).comp (mark_boundary k α) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  rcases i with ⟨l, a, r⟩
  change sweep_cuts k α (mark_boundary k α (mark_basis k α l a r)) =
    mark_basis k α l a r
  rw [mark_boundary_basis, map_sub, sweep_cuts_basis, sweep_cuts_basis,
    sweep_append_singleton]
  abel

lemma multiply_after_section :
    (multiply_cuts k α).comp (left_section k α) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  change multiply_cuts k α (left_section k α (word_basis k α w)) =
    word_basis k α w
  simp

lemma multiply_after_boundary :
    (multiply_cuts k α).comp (mark_boundary k α) = 0 := by
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  rcases i with ⟨l, a, r⟩
  change multiply_cuts k α (mark_boundary k α (mark_basis k α l a r)) = 0
  simp [List.append_assoc]

lemma boundary_after_sweep :
    (mark_boundary k α).comp (sweep_cuts k α) =
      LinearMap.id - (left_section k α).comp (multiply_cuts k α) := by
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  rcases i with ⟨l,r⟩
  change mark_boundary k α (sweep_cuts k α (cut_basis k α l r)) =
    cut_basis k α l r -
      left_section k α (multiply_cuts k α (cut_basis k α l r))
  rw [sweep_cuts_basis, mark_boundary_sweep, multiply_cuts_basis, left_section_basis]

/-- The adjacent marked-letter cut differences give the exact augmented
word-basis sequence for the free associative algebra. -/
theorem two_term_word_cut_exact :
    Function.Injective (mark_boundary k α) ∧
      LinearMap.range (mark_boundary k α) = LinearMap.ker (multiply_cuts k α) ∧
      Function.Surjective (multiply_cuts k α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    have h_sweep (w : MarkModule k α) :
        sweep_cuts k α (mark_boundary k α w) = w :=
      LinearMap.congr_fun (sweep_after_boundary k α) w
    exact (h_sweep u).symm.trans ((congrArg (sweep_cuts k α) h).trans (h_sweep v))
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact LinearMap.congr_fun (multiply_after_boundary k α) v
    · intro hw
      refine ⟨sweep_cuts k α w, ?_⟩
      have hz : multiply_cuts k α w = 0 := hw
      have h := LinearMap.congr_fun (boundary_after_sweep k α) w
      change mark_boundary k α (sweep_cuts k α w) =
        w - left_section k α (multiply_cuts k α w) at h
      simpa [hz] using h
  · intro w
    exact ⟨left_section k α w, LinearMap.congr_fun (multiply_after_section k α) w⟩


open Module
open scoped TensorProduct

noncomputable def algebra_word_basis :
    Basis (List α) k (FreeAlgebra k α) :=
  ((Finsupp.basisSingleOne :
    Basis (FreeMonoid α) k (MonoidAlgebra k (FreeMonoid α))).map
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := k) (X := α)).symm.toLinearEquiv).reindex
    FreeMonoid.toList

noncomputable def algebra_cut_basis :
    Basis (List α × List α) k (FreeAlgebra k α ⊗[k] FreeAlgebra k α) :=
  (algebra_word_basis k α).tensorProduct (algebra_word_basis k α)

noncomputable def letter_basis : Basis α k (α →₀ k) := Finsupp.basisSingleOne

noncomputable def algebra_mark_basis :
    Basis (List α × α × List α) k
      (FreeAlgebra k α ⊗[k] ((α →₀ k) ⊗[k] FreeAlgebra k α)) :=
  (algebra_word_basis k α).tensorProduct
    ((letter_basis k α).tensorProduct (algebra_word_basis k α))

lemma algebra_word_basis_mul (l r : List α) :
    algebra_word_basis k α l * algebra_word_basis k α r =
      algebra_word_basis k α (l ++ r) := by
  let e : FreeAlgebra k α ≃ₐ[k] MonoidAlgebra k (FreeMonoid α) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
  simp only [algebra_word_basis, Basis.reindex_apply, Basis.map_apply,
    Finsupp.coe_basisSingleOne]
  change e.symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1) *
    e.symm (MonoidAlgebra.single (FreeMonoid.ofList r) 1) =
      e.symm (MonoidAlgebra.single (FreeMonoid.ofList (l ++ r)) 1)
  rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]
  rfl

lemma algebra_cut_basis_tmul (l r : List α) :
    algebra_cut_basis k α (l, r) =
      algebra_word_basis k α l ⊗ₜ[k] algebra_word_basis k α r := by
  exact Basis.tensorProduct_apply _ _ l r

lemma algebra_mark_basis_tmul (l : List α) (a : α) (r : List α) :
    algebra_mark_basis k α (l, a, r) =
      algebra_word_basis k α l ⊗ₜ[k]
        (letter_basis k α a ⊗ₜ[k] algebra_word_basis k α r) := by
  simp [algebra_mark_basis, Basis.tensorProduct_apply]

noncomputable def tensor_multiplication :
    (FreeAlgebra k α ⊗[k] FreeAlgebra k α) →ₗ[k] FreeAlgebra k α :=
  (algebra_word_basis k α).repr.symm.toLinearMap.comp
    ((multiply_cuts k α).comp (algebra_cut_basis k α).repr.toLinearMap)

noncomputable def tensor_boundary :
    (FreeAlgebra k α ⊗[k] ((α →₀ k) ⊗[k] FreeAlgebra k α)) →ₗ[k]
      (FreeAlgebra k α ⊗[k] FreeAlgebra k α) :=
  (algebra_cut_basis k α).repr.symm.toLinearMap.comp
    ((mark_boundary k α).comp (algebra_mark_basis k α).repr.toLinearMap)

lemma tensor_multiplication_basis (l r : List α) :
    tensor_multiplication k α
      (algebra_word_basis k α l ⊗ₜ[k] algebra_word_basis k α r) =
      algebra_word_basis k α l * algebra_word_basis k α r := by
  rw [← algebra_cut_basis_tmul, algebra_word_basis_mul]
  change (algebra_word_basis k α).repr.symm
      (multiply_cuts k α ((algebra_cut_basis k α).repr (algebra_cut_basis k α (l,r)))) = _
  rw [Basis.repr_self]
  change (algebra_word_basis k α).repr.symm
      (multiply_cuts k α (cut_basis k α l r)) = _
  rw [multiply_cuts_basis]
  change (algebra_word_basis k α).repr.symm (Finsupp.single (l ++ r) 1) = _
  rw [← (algebra_word_basis k α).repr_self (l ++ r), LinearEquiv.symm_apply_apply]

lemma tensor_boundary_basis (l : List α) (a : α) (r : List α) :
    tensor_boundary k α
      (algebra_word_basis k α l ⊗ₜ[k]
        (letter_basis k α a ⊗ₜ[k] algebra_word_basis k α r)) =
      algebra_word_basis k α (l ++ [a]) ⊗ₜ[k] algebra_word_basis k α r -
      algebra_word_basis k α l ⊗ₜ[k] algebra_word_basis k α (a :: r) := by
  rw [← algebra_mark_basis_tmul, ← algebra_cut_basis_tmul, ← algebra_cut_basis_tmul]
  change (algebra_cut_basis k α).repr.symm
      (mark_boundary k α ((algebra_mark_basis k α).repr (algebra_mark_basis k α (l,a,r)))) = _
  rw [Basis.repr_self]
  change (algebra_cut_basis k α).repr.symm
      (mark_boundary k α (mark_basis k α l a r)) = _
  rw [mark_boundary_basis, map_sub]
  change (algebra_cut_basis k α).repr.symm (Finsupp.single (l ++ [a], r) 1) -
    (algebra_cut_basis k α).repr.symm (Finsupp.single (l, a :: r) 1) = _
  rw [← (algebra_cut_basis k α).repr_self (l ++ [a],r),
      ← (algebra_cut_basis k α).repr_self (l,a :: r)]
  simp


/-- Exact augmented sequence of the tensor terms themselves, obtained by
transporting the word-cut contraction through their canonical tensor bases. -/
theorem free_algebra_two_term_tensor_exact :
    Function.Injective (tensor_boundary k α) ∧
      LinearMap.range (tensor_boundary k α) = LinearMap.ker (tensor_multiplication k α) ∧
      Function.Surjective (tensor_multiplication k α) := by
  let eM := (algebra_mark_basis k α).repr
  let eC := (algebra_cut_basis k α).repr
  let eW := (algebra_word_basis k α).repr
  have transport_boundary (w : FreeAlgebra k α ⊗[k] ((α →₀ k) ⊗[k] FreeAlgebra k α)) :
      eC (tensor_boundary k α w) = mark_boundary k α (eM w) := by
    change eC (eC.symm (mark_boundary k α (eM w))) = _
    exact eC.apply_symm_apply _
  have transport_mul (w : FreeAlgebra k α ⊗[k] FreeAlgebra k α) :
      eW (tensor_multiplication k α w) = multiply_cuts k α (eC w) := by
    change eW (eW.symm (multiply_cuts k α (eC w))) = _
    exact eW.apply_symm_apply _
  obtain ⟨hinj, hker, hsurj⟩ := two_term_word_cut_exact k α
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    apply eM.injective
    apply hinj
    rw [← transport_boundary, ← transport_boundary, h]
  · ext x
    constructor
    · rintro ⟨y, hy⟩
      change tensor_multiplication k α x = 0
      apply eW.injective
      rw [transport_mul, ← hy, transport_boundary, map_zero]
      exact LinearMap.congr_fun (multiply_after_boundary k α) (eM y)
    · intro h
      have hz : tensor_multiplication k α x = 0 := h
      have hc : eC x ∈ LinearMap.ker (multiply_cuts k α) := by
        change multiply_cuts k α (eC x) = 0
        rw [← transport_mul, hz, map_zero]
      rw [← hker] at hc
      obtain ⟨y, hy⟩ := hc
      refine ⟨eM.symm y, ?_⟩
      apply eC.injective
      rw [transport_boundary, eM.apply_symm_apply, hy]
  · intro w
    obtain ⟨v,hv⟩ := hsurj (eW w)
    refine ⟨eC.symm v, ?_⟩
    apply eW.injective
    rw [transport_mul, eC.apply_symm_apply, hv]


lemma tensor_multiplication_eq_mul :
    tensor_multiplication k α = LinearMap.mul' k (FreeAlgebra k α) := by
  apply (algebra_cut_basis k α).ext
  rintro ⟨l, r⟩
  rw [algebra_cut_basis_tmul, tensor_multiplication_basis, LinearMap.mul'_apply]

lemma algebra_word_basis_singleton (a : α) :
    algebra_word_basis k α [a] = FreeAlgebra.ι k a := by
  let e : FreeAlgebra k α ≃ₐ[k] MonoidAlgebra k (FreeMonoid α) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid
  apply e.injective
  simp only [algebra_word_basis, Basis.reindex_apply, Basis.map_apply, Finsupp.coe_basisSingleOne]
  change e (e.symm (MonoidAlgebra.single (FreeMonoid.of a) 1)) =
    FreeAlgebra.lift k (fun x => MonoidAlgebra.of k (FreeMonoid α) (.of x)) (FreeAlgebra.ι k a)
  rw [e.apply_symm_apply, FreeAlgebra.lift_ι_apply, MonoidAlgebra.of_apply]

noncomputable def letters_to_algebra : (α →₀ k) →ₗ[k] FreeAlgebra k α :=
  Finsupp.linearCombination k (FreeAlgebra.ι k)

@[simp] lemma letters_to_algebra_basis (a : α) :
    letters_to_algebra k α (letter_basis k α a) = algebra_word_basis k α [a] := by
  change Finsupp.linearCombination k (FreeAlgebra.ι k) (Finsupp.single a 1) = _
  rw [Finsupp.linearCombination_single, one_smul, algebra_word_basis_singleton]

noncomputable def insert_letter :
    (FreeAlgebra k α ⊗[k] ((α →₀ k) ⊗[k] FreeAlgebra k α)) →ₗ[k]
      (FreeAlgebra k α ⊗[k] (FreeAlgebra k α ⊗[k] FreeAlgebra k α)) :=
  TensorProduct.map LinearMap.id (TensorProduct.map (letters_to_algebra k α) LinearMap.id)

noncomputable def tensor_boundary_formula :
    (FreeAlgebra k α ⊗[k] ((α →₀ k) ⊗[k] FreeAlgebra k α)) →ₗ[k]
      (FreeAlgebra k α ⊗[k] FreeAlgebra k α) :=
  (((TensorProduct.map (LinearMap.mul' k (FreeAlgebra k α)) LinearMap.id).comp
    (TensorProduct.assoc k (FreeAlgebra k α) (FreeAlgebra k α) (FreeAlgebra k α)).symm.toLinearMap) -
    (TensorProduct.map LinearMap.id (LinearMap.mul' k (FreeAlgebra k α)))).comp
    (insert_letter k α)

lemma tensor_boundary_formula_tmul
    (l : FreeAlgebra k α) (v : α →₀ k) (r : FreeAlgebra k α) :
    tensor_boundary_formula k α (l ⊗ₜ[k] (v ⊗ₜ[k] r)) =
      (l * letters_to_algebra k α v) ⊗ₜ[k] r -
        l ⊗ₜ[k] (letters_to_algebra k α v * r) := by
  simp [tensor_boundary_formula, insert_letter, TensorProduct.map_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.mul'_apply]

lemma tensor_boundary_eq_formula :
    tensor_boundary k α = tensor_boundary_formula k α := by
  apply (algebra_mark_basis k α).ext
  rintro ⟨l, a, r⟩
  rw [algebra_mark_basis_tmul, tensor_boundary_basis,
    tensor_boundary_formula_tmul, letters_to_algebra_basis, algebra_word_basis_mul,
    algebra_word_basis_mul]
  rfl

theorem tensor_boundary_tmul
    (l : FreeAlgebra k α) (v : α →₀ k) (r : FreeAlgebra k α) :
    tensor_boundary k α (l ⊗ₜ[k] (v ⊗ₜ[k] r)) =
      (l * letters_to_algebra k α v) ⊗ₜ[k] r -
        l ⊗ₜ[k] (letters_to_algebra k α v * r) := by
  rw [tensor_boundary_eq_formula, tensor_boundary_formula_tmul]


section TensorAlgebra
variable {V : Type*} [AddCommGroup V] [Module k V] (b : Basis α k V)

noncomputable def tensor_cut_equiv :
    (TensorAlgebra k V ⊗[k] TensorAlgebra k V) ≃ₗ[k]
      (FreeAlgebra k α ⊗[k] FreeAlgebra k α) :=
  TensorProduct.congr (TensorAlgebra.equivFreeAlgebra b).toLinearEquiv
    (TensorAlgebra.equivFreeAlgebra b).toLinearEquiv

noncomputable def tensor_mark_equiv :
    (TensorAlgebra k V ⊗[k] (V ⊗[k] TensorAlgebra k V)) ≃ₗ[k]
      (FreeAlgebra k α ⊗[k] ((α →₀ k) ⊗[k] FreeAlgebra k α)) :=
  TensorProduct.congr (TensorAlgebra.equivFreeAlgebra b).toLinearEquiv
    (TensorProduct.congr b.repr (TensorAlgebra.equivFreeAlgebra b).toLinearEquiv)

lemma repr_letter_compatibility (v : V) :
    letters_to_algebra k α (b.repr v) =
      TensorAlgebra.equivFreeAlgebra b (TensorAlgebra.ι k v) := by
  have h : (letters_to_algebra k α).comp b.repr.toLinearMap =
      (TensorAlgebra.equivFreeAlgebra b).toLinearEquiv.toLinearMap.comp
        (TensorAlgebra.ι k) := by
    apply b.ext
    intro a
    change letters_to_algebra k α (b.repr (b a)) =
      TensorAlgebra.equivFreeAlgebra b (TensorAlgebra.ι k (b a))
    rw [Basis.repr_self, TensorAlgebra.equivFreeAlgebra_ι_apply]
    simp [letters_to_algebra]
  exact LinearMap.congr_fun h v

noncomputable def algebra_boundary :
    (TensorAlgebra k V ⊗[k] (V ⊗[k] TensorAlgebra k V)) →ₗ[k]
      (TensorAlgebra k V ⊗[k] TensorAlgebra k V) :=
  (tensor_cut_equiv k α b).symm.toLinearMap.comp
    ((tensor_boundary k α).comp (tensor_mark_equiv k α b).toLinearMap)

noncomputable def algebra_multiplication :
    (TensorAlgebra k V ⊗[k] TensorAlgebra k V) →ₗ[k] TensorAlgebra k V :=
  (TensorAlgebra.equivFreeAlgebra b).symm.toLinearEquiv.toLinearMap.comp
    ((tensor_multiplication k α).comp (tensor_cut_equiv k α b).toLinearMap)

theorem algebra_boundary_tmul (l : TensorAlgebra k V) (v : V) (r : TensorAlgebra k V) :
    algebra_boundary k α b (l ⊗ₜ[k] (v ⊗ₜ[k] r)) =
      (l * TensorAlgebra.ι k v) ⊗ₜ[k] r - l ⊗ₜ[k] (TensorAlgebra.ι k v * r) := by
  let e := TensorAlgebra.equivFreeAlgebra b
  change (tensor_cut_equiv k α b).symm
      (tensor_boundary k α ((tensor_mark_equiv k α b) (l ⊗ₜ[k] (v ⊗ₜ[k] r)))) = _
  rw [tensor_mark_equiv, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
    tensor_boundary_tmul, map_sub, tensor_cut_equiv, TensorProduct.congr_symm,
    TensorProduct.congr_tmul, TensorProduct.congr_tmul]
  change e.symm (e l * letters_to_algebra k α (b.repr v)) ⊗ₜ[k] e.symm (e r) -
      e.symm (e l) ⊗ₜ[k] e.symm (letters_to_algebra k α (b.repr v) * e r) = _
  rw [repr_letter_compatibility k α b]
  simp [e]

theorem algebra_multiplication_tmul (l r : TensorAlgebra k V) :
    algebra_multiplication k α b (l ⊗ₜ[k] r) = l*r := by
  let e := TensorAlgebra.equivFreeAlgebra b
  change e.symm (tensor_multiplication k α ((tensor_cut_equiv k α b) (l ⊗ₜ[k] r))) = _
  rw [tensor_cut_equiv, TensorProduct.congr_tmul, tensor_multiplication_eq_mul,
    LinearMap.mul'_apply]
  change e.symm (e l * e r) = _
  simp [e]

/-- The two-term exact augmented tensor-algebra resolution, in the
textbook's general based-vector-space setting. No finite-dimensionality
assumption is needed for exactness. -/
theorem tensor_algebra_two_term_resolution_exact :
    Function.Injective (algebra_boundary k α b) ∧
      LinearMap.range (algebra_boundary k α b) =
        LinearMap.ker (algebra_multiplication k α b) ∧
      Function.Surjective (algebra_multiplication k α b) := by
  let eM := tensor_mark_equiv k α b
  let eC := tensor_cut_equiv k α b
  let eW := (TensorAlgebra.equivFreeAlgebra b).toLinearEquiv
  have hd (w : TensorAlgebra k V ⊗[k] (V ⊗[k] TensorAlgebra k V)) :
      eC (algebra_boundary k α b w) = tensor_boundary k α (eM w) := by
    change eC (eC.symm (tensor_boundary k α (eM w))) = _
    exact eC.apply_symm_apply _
  have hq (w : TensorAlgebra k V ⊗[k] TensorAlgebra k V) :
      eW (algebra_multiplication k α b w) = tensor_multiplication k α (eC w) := by
    change eW (eW.symm (tensor_multiplication k α (eC w))) = _
    exact eW.apply_symm_apply _
  obtain ⟨hinj, hker, hsurj⟩ := free_algebra_two_term_tensor_exact k α
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    apply eM.injective
    apply hinj
    rw [← hd, ← hd, h]
  · ext x
    constructor
    · rintro ⟨y, hy⟩
      change algebra_multiplication k α b x = 0
      apply eW.injective
      rw [hq, ← hy, hd, map_zero]
      have hz : tensor_boundary k α (eM y) ∈ LinearMap.range (tensor_boundary k α) :=
        ⟨eM y, rfl⟩
      rw [hker] at hz
      exact hz
    · intro h
      have hz : algebra_multiplication k α b x = 0 := h
      have hc : eC x ∈ LinearMap.ker (tensor_multiplication k α) := by
        change tensor_multiplication k α (eC x) = 0
        rw [← hq, hz, map_zero]
      rw [← hker] at hc
      obtain ⟨y, hy⟩ := hc
      refine ⟨eM.symm y, ?_⟩
      apply eC.injective
      rw [hd, eM.apply_symm_apply, hy]
  · intro w
    obtain ⟨v,hv⟩ := hsurj (eW w)
    refine ⟨eC.symm v, ?_⟩
    apply eW.injective
    rw [hq, eC.apply_symm_apply, hv]

/-- The usual left/right outer action on the middle tensor. -/
noncomputable def algebra_cut_outer_action (a c : TensorAlgebra k V) :
    (TensorAlgebra k V ⊗[k] TensorAlgebra k V) →ₗ[k]
      (TensorAlgebra k V ⊗[k] TensorAlgebra k V) :=
  TensorProduct.map (LinearMap.mulLeft k a) (LinearMap.mulRight k c)

noncomputable def algebra_mark_outer_action (a c : TensorAlgebra k V) :
    (TensorAlgebra k V ⊗[k] (V ⊗[k] TensorAlgebra k V)) →ₗ[k]
      (TensorAlgebra k V ⊗[k] (V ⊗[k] TensorAlgebra k V)) :=
  TensorProduct.map (LinearMap.mulLeft k a)
    (TensorProduct.map LinearMap.id (LinearMap.mulRight k c))

theorem algebra_multiplication_outer (a c : TensorAlgebra k V) :
    (algebra_multiplication k α b).comp (algebra_cut_outer_action k a c) =
      ((LinearMap.mulRight k c).comp (LinearMap.mulLeft k a)).comp
        (algebra_multiplication k α b) := by
  apply TensorProduct.ext'
  intro l r
  simp [algebra_cut_outer_action, TensorProduct.map_tmul,
    algebra_multiplication_tmul, mul_assoc]

theorem algebra_boundary_outer (a c : TensorAlgebra k V) :
    (algebra_boundary k α b).comp (algebra_mark_outer_action k a c) =
      (algebra_cut_outer_action k a c).comp (algebra_boundary k α b) := by
  apply TensorProduct.ext'
  intro l z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v r =>
    simp [algebra_mark_outer_action, algebra_cut_outer_action,
      TensorProduct.map_tmul, algebra_boundary_tmul, mul_assoc]
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add] at *
    rw [hx, hy]

end TensorAlgebra

end MathLibrary.HomologicalAlgebra.FreeAlgebraWordCutResolution

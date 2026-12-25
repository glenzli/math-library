import MathLibrary.Topology.FoxDerivative
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# The algebraic closed chains of an integer Laurent presentation

The input is a finite family of words of total exponent zero.
-/

namespace MathLibrary.Topology

open Module

noncomputable section

local notation "Λ" => LaurentPolynomial ℤ

/-- The endpoint boundary of an oriented edge chain in the Laurent model. -/
def first_boundary (n : ℕ) : (Fin n → Λ) →ₗ[Λ] Λ where
  toFun v := (LaurentPolynomial.T 1 - 1) * ∑ i, v i
  map_add' u v := by
    change (LaurentPolynomial.T 1 - 1) * (∑ i, (u i + v i)) = _
    rw [Finset.sum_add_distrib, mul_add]
  map_smul' a v := by
    change (LaurentPolynomial.T 1 - 1) * (∑ i, a * v i) =
      a * ((LaurentPolynomial.T 1 - 1) * ∑ i, v i)
    rw [← Finset.mul_sum, mul_left_comm]

theorem first_boundary_apply {n : ℕ} (v : Fin n → Λ) :
    first_boundary n v = (LaurentPolynomial.T 1 - 1) * ∑ i, v i := rfl

theorem laurent_t_sub_one_ne_zero : (LaurentPolynomial.T 1 - 1 : Λ) ≠ 0 := by
  intro h
  have h' : (LaurentPolynomial.T 1 : Λ) = LaurentPolynomial.T 0 :=
    (sub_eq_zero.mp h).trans LaurentPolynomial.T_zero.symm
  have h'' := congrArg (fun p : Λ => p 1) h'
  simp only [LaurentPolynomial.T_apply] at h''
  norm_num at h''

/-- The Laurent boundary vanishes exactly on the zero-sum coordinate vectors. -/
theorem mem_closed_chains {n : ℕ} (v : Fin n → Λ) :
    v ∈ LinearMap.ker (first_boundary n) ↔ ∑ i, v i = 0 := by
  rw [LinearMap.mem_ker, first_boundary_apply, mul_eq_zero]
  simp [laurent_t_sub_one_ne_zero]

/-- Omitting the last entry identifies closed chains with their first n coordinates. -/
def closed_coordinates (n : ℕ) : LinearMap.ker (first_boundary (n + 1)) ≃ₗ[Λ] (Fin n → Λ) where
  toFun v i := v.val i.castSucc
  invFun v := ⟨Fin.snoc v (-∑ i, v i), (mem_closed_chains _).2 (by
    rw [Fin.sum_univ_castSucc]
    simp)⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hv := (mem_closed_chains v.val).1 v.property
      rw [Fin.sum_univ_castSucc] at hv
      simp only [Fin.snoc_last]
      exact (eq_neg_of_add_eq_zero_right hv).symm
    · simp only [Fin.snoc_castSucc]
  right_inv v := by
    funext i
    change Fin.snoc (α := fun _ : Fin (n + 1) => Λ) v (-∑ j, v j) i.castSucc = v i
    rw [Fin.snoc_castSucc]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def closed_chain_basis (n : ℕ) : Basis (Fin n) Λ (LinearMap.ker (first_boundary (n + 1))) :=
  (Pi.basisFun Λ (Fin n)).map (closed_coordinates n).symm

theorem closed_basis_cast_succ {n : ℕ} (i j : Fin n) :
    (closed_chain_basis n i).val j.castSucc = (Pi.single (M := fun _ : Fin n => Λ) i 1) j := by
  rw [closed_chain_basis, Basis.map_apply, Pi.basisFun_apply]
  simp [closed_coordinates]

theorem closed_basis_last {n : ℕ} (i : Fin n) :
    (closed_chain_basis n i).val (Fin.last n) = (-1 : Λ) := by
  rw [closed_chain_basis, Basis.map_apply, Pi.basisFun_apply]
  let std : Fin n → Λ := Pi.single i 1
  change Fin.snoc (α := fun _ : Fin (n + 1) => Λ) std (-∑ j, std j) (Fin.last n) = -1
  rw [Fin.snoc_last]
  simp [std]

/-- In ambient coordinates the ith basis vector is the ith unit vector minus the last one. -/
theorem closed_basis_vector {n : ℕ} (i : Fin n) :
    (closed_chain_basis n i).val =
      Pi.single i.castSucc (1 : Λ) - Pi.single (Fin.last n) (1 : Λ) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [closed_basis_last]
    simp
  · rw [closed_basis_cast_succ]
    simp [Pi.single_apply]

/-- A projected relation column lies in the kernel because its total exponent is zero. -/
def closed_relator_column {n : ℕ} (r : FreeGroup (Fin n)) (h : exponent_sum r = 0) :
    LinearMap.ker (first_boundary n) :=
  ⟨fun i => projected_fox i r, (LinearMap.mem_ker).2 (projected_relation_boundary_zero r h)⟩

/-- The algebraic quotient of closed chains by the image of the finite relation matrix. -/
abbrev alexander_relation_module {n m : ℕ} (r : Fin m → FreeGroup (Fin (n + 1)))
    (h : ∀ j, exponent_sum (r j) = 0) :=
  LinearMap.ker (first_boundary (n + 1)) ⧸
    LinearMap.range (Fintype.linearCombination Λ (fun j => closed_relator_column (r j) (h j)))

/-- Dropping the last row induces an equivalence of the two relation quotients. -/
def alexander_relation_coordinates {n m : ℕ} (r : Fin m → FreeGroup (Fin (n + 1)))
    (h : ∀ j, exponent_sum (r j) = 0) :
    alexander_relation_module r h ≃ₗ[Λ] (Fin n → Λ) ⧸
      LinearMap.range (Fintype.linearCombination Λ (fun j i => projected_fox i.castSucc (r j))) :=
  Submodule.Quotient.equiv _ _ (closed_coordinates n) (by
    rw [Fintype.range_linearCombination, Fintype.range_linearCombination, Submodule.map_span,
      ← Set.range_comp]
    rfl)

/-- In the two-generator, one-relation case, the first projected entry generates the ideal. -/
def one_relator_coordinates (r : FreeGroup (Fin 2)) (h : exponent_sum r = 0) :
    alexander_relation_module (n := 1) (m := 1) (fun _ => r) (fun _ => h) ≃ₗ[Λ]
      Λ ⧸ Ideal.span {projected_fox 0 r} := by
  let e := LinearEquiv.funUnique (Fin 1) Λ Λ
  let Q := LinearMap.range
    (Fintype.linearCombination Λ (fun (_ : Fin 1) (i : Fin 1) => projected_fox i.castSucc r))
  have hQ : Q.map e.toLinearMap = (Ideal.span {projected_fox 0 r} : Submodule Λ Λ) := by
    dsimp only [Q]
    rw [Fintype.range_linearCombination, Submodule.map_span, ← Set.range_comp]
    change Submodule.span Λ (Set.range (fun _ : Fin 1 => projected_fox 0 r)) = _
    rw [Set.range_const, Ideal.submodule_span_eq]
  exact (alexander_relation_coordinates (fun _ => r) (fun _ => h)).trans
    (Submodule.Quotient.equiv Q _ e hQ)

/-- The commutator relator on the first and second generator, in that order. -/
def commutator_word : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

theorem commutator_exponent_sum : exponent_sum commutator_word = 0 := by
  norm_num [commutator_word]

theorem commutator_projected_entries :
    projected_fox 0 commutator_word = 1 - LaurentPolynomial.T 1 ∧
      projected_fox 1 commutator_word = LaurentPolynomial.T 1 - 1 := by
  constructor
  <;> norm_num [commutator_word, projected_fox_append_inv_of, projected_fox_append_of,
    LaurentPolynomial.T_zero, Fin.ext_iff]

/-- The algebraic first relation quotient for the commutator relator. -/
def commutator_alexander_quotient :
    alexander_relation_module (n := 1) (m := 1) (fun _ => commutator_word)
        (fun _ => commutator_exponent_sum) ≃ₗ[Λ]
      Λ ⧸ Ideal.span {(LaurentPolynomial.T 1 - 1 : Λ)} := by
  refine (one_relator_coordinates commutator_word commutator_exponent_sum).trans
    (Submodule.quotEquivOfEq _ _ ?_)
  have h : (1 - LaurentPolynomial.T 1 : Λ) = -(LaurentPolynomial.T 1 - 1) := by ring
  rw [commutator_projected_entries.1, h, Ideal.span_singleton_neg]

/-- The signed steps of the word y² x⁻², expressed using individual edges. -/
def squared_relator : FreeGroup (Fin 2) :=
  FreeGroup.of 1 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹

theorem squared_relator_powers :
    squared_relator = FreeGroup.of (1 : Fin 2) ^ (2 : ℕ) * FreeGroup.of (0 : Fin 2) ^ (-2 : ℤ) := by
  have hx := zpow_neg (FreeGroup.of (0 : Fin 2)) ((2 : ℕ) : ℤ)
  rw [zpow_natCast, pow_two, mul_inv_rev] at hx
  change squared_relator = FreeGroup.of (1 : Fin 2) ^ (2 : ℕ) *
    FreeGroup.of (0 : Fin 2) ^ (-((2 : ℕ) : ℤ))
  rw [hx, squared_relator, pow_two, mul_assoc]

theorem squared_relator_levels :
    exponent_sum (FreeGroup.of (1 : Fin 2) * FreeGroup.of 1) = 2 ∧
      exponent_sum (FreeGroup.of (1 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) = 1 ∧
      exponent_sum squared_relator = 0 := by
  norm_num [squared_relator]

theorem squared_relator_projected_entries :
    projected_fox 0 squared_relator = -(LaurentPolynomial.T 1 + 1) ∧
      projected_fox 1 squared_relator = LaurentPolynomial.T 1 + 1 := by
  constructor
  <;> norm_num [squared_relator, projected_fox_append_inv_of, projected_fox_append_of,
    LaurentPolynomial.T_zero, Fin.ext_iff]
  all_goals ring

theorem squared_relator_projected_sum :
    (∑ i : Fin 2, projected_fox i squared_relator) = 0 := by
  rw [Fin.sum_univ_two, squared_relator_projected_entries.1,
    squared_relator_projected_entries.2, neg_add_cancel]

/-- The algebraic first relation quotient for the relator y² x⁻². -/
def squared_relator_alexander_quotient :
    alexander_relation_module (n := 1) (m := 1) (fun _ => squared_relator)
        (fun _ => squared_relator_levels.2.2) ≃ₗ[Λ]
      Λ ⧸ Ideal.span {(LaurentPolynomial.T 1 + 1 : Λ)} := by
  refine (one_relator_coordinates squared_relator squared_relator_levels.2.2).trans
    (Submodule.quotEquivOfEq _ _ ?_)
  rw [squared_relator_projected_entries.1, Ideal.span_singleton_neg]

/-- The kernel of the sum map on the additive integer-pair model consists of (a,-a). -/
def integer_pair_sum_kernel :
    (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ).ker ≃+ ℤ where
  toFun x := x.val.1
  invFun a := ⟨(a, -a), by simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hx : x.val.1 + x.val.2 = 0 := x.property
      exact (eq_neg_of_add_eq_zero_right hx).symm
  right_inv _ := rfl
  map_add' _ _ := rfl

end

end MathLibrary.Topology

import MathLibrary.Topology.BurauClosure
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# Two- and three-strand calculations in the reduced Burau action

The signed powers and products use the closed-chain restriction of the projected
Fox matrix. The Laurent quotient is computed by a multiplication identity.
-/

namespace MathLibrary.Topology

noncomputable section

local notation "Λ" => LaurentPolynomial ℤ
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "tInv" => (LaurentPolynomial.T (-1) : Λ)

/-- The substitutions preserving both total exponent and the ordered boundary word. -/
def burau_boundary_aut (n : ℕ) : Subgroup (MulAut (FreeGroup (Fin n))) where
  carrier := {f | (∀ w, exponent_sum (f w) = exponent_sum w) ∧
    f (burau_boundary_word n) = burau_boundary_word n}
  one_mem' := ⟨fun _ => rfl, rfl⟩
  mul_mem' {f g} hf hg := by
    refine ⟨fun w => (hf.1 (g w)).trans (hg.1 w), ?_⟩
    change f (g (burau_boundary_word n)) = burau_boundary_word n
    rw [hg.2, hf.2]
  inv_mem' {f} hf := by
    constructor
    · intro w
      simpa only [MulAut.apply_inv_self] using (hf.1 (f⁻¹ w)).symm
    · apply f.injective
      simp only [MulAut.apply_inv_self, hf.2]

private theorem reduced_burau_matrix_id (n : ℕ) :
    reduced_burau_matrix (n := n) (MonoidHom.id _) (fun _ => rfl) = 1 := by
  have h : reduced_burau_map (n := n + 1) (MonoidHom.id _) (fun _ => rfl) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (burau_jacobian (MonoidHom.id _)).mulVec v.val = v.val
    rw [burau_jacobian_id, Matrix.one_mulVec]
  rw [reduced_burau_matrix, h, LinearMap.toMatrix_id]

private theorem reduced_burau_matrix_comp {n : ℕ}
    (f g : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)))
    (hf : ∀ w, exponent_sum (f w) = exponent_sum w)
    (hg : ∀ w, exponent_sum (g w) = exponent_sum w) :
    reduced_burau_matrix (f.comp g) (fun w => (hf (g w)).trans (hg w)) =
      reduced_burau_matrix f hf * reduced_burau_matrix g hg := by
  have h : reduced_burau_map (f.comp g) (fun w => (hf (g w)).trans (hg w)) =
      (reduced_burau_map f hf).comp (reduced_burau_map g hg) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (burau_jacobian (f.comp g)).mulVec v.val =
      (burau_jacobian f).mulVec ((burau_jacobian g).mulVec v.val)
    rw [burau_jacobian_comp f g hf, Matrix.mulVec_mulVec]
  rw [reduced_burau_matrix, h]
  exact LinearMap.toMatrix_comp (closed_chain_basis n) (closed_chain_basis n) (closed_chain_basis n)
    (reduced_burau_map f hf) (reduced_burau_map g hg)

/-- Multiplication agrees with composition of the restrictions, in the same closed-chain basis. -/
def burau_boundary_aut_matrix (n : ℕ) : burau_boundary_aut (n + 1) →* Matrix (Fin n) (Fin n) Λ where
  toFun f := reduced_burau_matrix f.val.toMonoidHom f.property.1
  map_one' := reduced_burau_matrix_id n
  map_mul' f g := reduced_burau_matrix_comp f.val.toMonoidHom g.val.toMonoidHom f.property.1 g.property.1

private theorem boundary_word_two :
    burau_boundary_word 2 = FreeGroup.of 0 * FreeGroup.of 1 := by
  simp [burau_boundary_word, List.ofFn_succ]

private theorem boundary_word_three :
    burau_boundary_word 3 = FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 2) := by
  simp [burau_boundary_word, List.ofFn_succ]

/-- The positive two-strand generator, acting on the free generators. -/
def burau_two_twist : burau_boundary_aut 2 :=
  ⟨artin_twist_equiv (0 : Fin 2) 1 (by decide), exponent_sum_artin_twist 0 1, by
    change artin_twist (0 : Fin 2) 1 (burau_boundary_word 2) = burau_boundary_word 2
    rw [boundary_word_two]
    exact artin_twist_pair_word 0 1 (by decide)⟩

/-- The positive generator on the first two of three strands. -/
def burau_three_first_twist : burau_boundary_aut 3 :=
  ⟨artin_twist_equiv (0 : Fin 3) 1 (by decide), exponent_sum_artin_twist 0 1, by
    change artin_twist (0 : Fin 3) 1 (burau_boundary_word 3) = burau_boundary_word 3
    have fixed : artin_twist (0 : Fin 3) 1 (FreeGroup.of 2) = FreeGroup.of 2 := by
      rw [artin_twist, FreeGroup.lift_apply_of, if_neg (show (2 : Fin 3) ≠ 0 by decide),
        if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    rw [boundary_word_three, ← mul_assoc, map_mul,
      artin_twist_pair_word (0 : Fin 3) 1 (by decide), fixed]⟩

/-- The positive generator on the final two of three strands. -/
def burau_three_last_twist : burau_boundary_aut 3 :=
  ⟨artin_twist_equiv (1 : Fin 3) 2 (by decide), exponent_sum_artin_twist 1 2, by
    change artin_twist (1 : Fin 3) 2 (burau_boundary_word 3) = burau_boundary_word 3
    have fixed : artin_twist (1 : Fin 3) 2 (FreeGroup.of 0) = FreeGroup.of 0 := by
      rw [artin_twist, FreeGroup.lift_apply_of, if_neg (show (0 : Fin 3) ≠ 1 by decide),
        if_neg (show (0 : Fin 3) ≠ 2 by decide)]
    rw [boundary_word_three, map_mul, artin_twist_pair_word (1 : Fin 3) 2 (by decide), fixed]⟩

/-- The closed-chain multiplier, viewed as a Laurent unit using the one-by-one matrix equivalence. -/
def burau_two_multiplier : burau_boundary_aut 2 →* Λˣ :=
  ((Matrix.uniqueRingEquiv (m := Fin 1) (A := Λ)).toMonoidHom.comp
    (burau_boundary_aut_matrix 1)).toHomUnits

theorem burau_two_positive_multiplier :
    (↑(burau_two_multiplier burau_two_twist) : Λ) = -t := by
  change reduced_burau_matrix (n := 1) (artin_twist (0 : Fin 2) 1)
    (exponent_sum_artin_twist 0 1) 0 0 = -t
  rw [reduced_burau_matrix_apply, burau_two_positive_block]
  change 1 - t - 1 = -t
  ring

theorem burau_two_negative_multiplier :
    (↑((burau_two_multiplier burau_two_twist)⁻¹) : Λ) = -tInv := by
  rw [← map_inv]
  change reduced_burau_matrix (n := 1) (artin_untwist (0 : Fin 2) 1)
    (exponent_sum_artin_untwist 0 1) 0 0 = -tInv
  rw [reduced_burau_matrix_apply, burau_two_negative_block]
  change 0 - tInv = -tInv
  exact zero_sub _

/-- Any signed power acts on the unique closed-chain basis vector by the corresponding power. -/
theorem burau_two_power_reduced (k : ℤ) :
    burau_boundary_aut_matrix 1 (burau_two_twist ^ k) 0 0 =
      (↑(burau_two_multiplier burau_two_twist ^ k) : Λ) := by
  rw [← map_zpow]
  rfl

theorem burau_two_power_determinant (k : ℤ) :
    Matrix.det (1 - burau_boundary_aut_matrix 1 (burau_two_twist ^ k)) =
      1 - (↑(burau_two_multiplier burau_two_twist ^ k) : Λ) := by
  rw [Matrix.det_unique]
  change (1 - burau_boundary_aut_matrix 1 (burau_two_twist ^ k)) (0 : Fin 1) 0 = _
  rw [Matrix.sub_apply, Matrix.one_apply_eq, burau_two_power_reduced]

theorem burau_two_power_factor (k : ℤ) :
    1 + t ∣ Matrix.det (1 - burau_boundary_aut_matrix 1 (burau_two_twist ^ k)) := by
  have factor : burau_geometric_factor 1 = 1 + t := by
    simp [burau_geometric_factor, Fin.sum_univ_succ, LaurentPolynomial.T_zero]
  let f := burau_two_twist ^ k
  rw [← factor]
  exact burau_closure_geometric_dvd f.val.toMonoidHom f.property.1 f.property.2

private theorem last_three : Fin.last 2 = (2 : Fin 3) := by decide

theorem burau_three_first_matrix :
    burau_boundary_aut_matrix 2 burau_three_first_twist = !![1 - t, 1; t, 0] := by
  have h₀ (r : Fin 3) := (burau_twist_pair_entries 0 1 r (by decide)).1
  have h₁ (r : Fin 3) := (burau_twist_pair_entries 0 1 r (by decide)).2
  have h₂ (r : Fin 3) := (burau_pair_unchanged_column (0 : Fin 3) 1 r 2
    (by decide) (by decide)).1
  funext i j
  change reduced_burau_matrix (n := 2) (artin_twist (0 : Fin 3) 1)
      (exponent_sum_artin_twist 0 1) i j = _
  rw [reduced_burau_matrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [last_three] <;> norm_num [h₀, h₁, h₂, Fin.ext_iff]

theorem burau_three_last_matrix :
    burau_boundary_aut_matrix 2 burau_three_last_twist = !![1, 0; -1, -t] := by
  have h₀ (r : Fin 3) := (burau_pair_unchanged_column (1 : Fin 3) 2 r 0
    (by decide) (by decide)).1
  have h₁ (r : Fin 3) := (burau_twist_pair_entries 1 2 r (by decide)).1
  have h₂ (r : Fin 3) := (burau_twist_pair_entries 1 2 r (by decide)).2
  funext i j
  change reduced_burau_matrix (n := 2) (artin_twist (1 : Fin 3) 2)
      (exponent_sum_artin_twist 1 2) i j = _
  rw [reduced_burau_matrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [last_three] <;> norm_num [h₀, h₁, h₂, Fin.ext_iff]

theorem burau_three_last_inverse_matrix :
    burau_boundary_aut_matrix 2 burau_three_last_twist⁻¹ = !![1, 0; -tInv, -tInv] := by
  have h₀ (r : Fin 3) := (burau_pair_unchanged_column (1 : Fin 3) 2 r 0
    (by decide) (by decide)).2
  have h₁ (r : Fin 3) := (burau_untwist_pair_entries 1 2 r (by decide)).1
  have h₂ (r : Fin 3) := (burau_untwist_pair_entries 1 2 r (by decide)).2
  funext i j
  change reduced_burau_matrix (n := 2) (artin_untwist (1 : Fin 3) 2)
      (exponent_sum_artin_untwist 1 2) i j = _
  rw [reduced_burau_matrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [last_three] <;> norm_num [h₀, h₁, h₂, Fin.ext_iff]

private theorem t_squared : (LaurentPolynomial.T 2 : Λ) = t ^ 2 := by
  norm_num [LaurentPolynomial.T_pow]

private theorem t_inv_mul : tInv * t = 1 := by
  rw [← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

theorem burau_two_cubic_quotient :
    Matrix.det (1 - burau_boundary_aut_matrix 1 (burau_two_twist ^ (3 : ℤ))) =
      (1 + t) * (1 - t + LaurentPolynomial.T 2) := by
  have power : (burau_two_multiplier burau_two_twist) ^ (3 : ℤ) =
      (burau_two_multiplier burau_two_twist) ^ (3 : ℕ) := zpow_natCast _ _
  rw [burau_two_power_determinant, power, Units.val_pow_eq_pow_val,
    burau_two_positive_multiplier, t_squared]
  ring

theorem burau_two_cubic_fox_comparison :
    Matrix.det (1 - burau_boundary_aut_matrix 1 (burau_two_twist ^ (3 : ℤ))) =
      (1 + t) * Matrix.det
        !![projected_fox 0 (trefoil_relator 0), projected_fox 0 (trefoil_relator 1);
           projected_fox 1 (trefoil_relator 0), projected_fox 1 (trefoil_relator 1)] := by
  rw [trefoil_fox_minor, burau_two_cubic_quotient]

/-- The Laurent representative of the fifth-power quotient. -/
def burau_two_fifth_representative : Λ :=
  1 - t + LaurentPolynomial.T 2 - LaurentPolynomial.T 3 + LaurentPolynomial.T 4

theorem burau_two_fifth_quotient :
    Matrix.det (1 - burau_boundary_aut_matrix 1 (burau_two_twist ^ (5 : ℤ))) =
      (1 + t) * burau_two_fifth_representative := by
  have power : (burau_two_multiplier burau_two_twist) ^ (5 : ℤ) =
      (burau_two_multiplier burau_two_twist) ^ (5 : ℕ) := zpow_natCast _ _
  have t_cubed : (LaurentPolynomial.T 3 : Λ) = t ^ 3 := by
    norm_num [LaurentPolynomial.T_pow]
  have t_fourth : (LaurentPolynomial.T 4 : Λ) = t ^ 4 := by
    norm_num [LaurentPolynomial.T_pow]
  rw [burau_two_power_determinant, power, Units.val_pow_eq_pow_val, burau_two_positive_multiplier,
    burau_two_fifth_representative, t_squared, t_cubed, t_fourth]
  ring

theorem burau_two_fifth_at_one :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) burau_two_fifth_representative = 1 := by
  norm_num [burau_two_fifth_representative, LaurentPolynomial.eval₂_T, map_add, map_sub]

theorem burau_two_negative_cubic_quotient :
    Matrix.det (1 - burau_boundary_aut_matrix 1 (burau_two_twist ^ (-3 : ℤ))) =
      (1 + t) * (LaurentPolynomial.T (-3) * (1 - t + LaurentPolynomial.T 2)) := by
  let u := burau_two_multiplier burau_two_twist
  have power : u ^ (-3 : ℤ) = u⁻¹ ^ (3 : ℕ) := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  have neg_cube : tInv ^ 3 = LaurentPolynomial.T (-3) := by
    norm_num [LaurentPolynomial.T_pow]
  have cancel : LaurentPolynomial.T (-3) * t ^ 3 = 1 := by
    rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    norm_num [LaurentPolynomial.T_zero]
  rw [burau_two_power_determinant]
  change 1 - (↑(u ^ (-3 : ℤ)) : Λ) = _
  rw [power, Units.val_pow_eq_pow_val, burau_two_negative_multiplier, t_squared]
  calc
    1 - (-tInv) ^ 3 = 1 + LaurentPolynomial.T (-3) := by rw [← neg_cube]; ring
    _ = LaurentPolynomial.T (-3) * (1 + t ^ 3) := by rw [mul_add, mul_one, cancel, add_comm]
    _ = (1 + t) * (LaurentPolynomial.T (-3) * (1 - t + t ^ 2)) := by ring

/-- The endomorphism obtained by applying the last negative twist first. -/
def burau_mixed_three_twist : burau_boundary_aut 3 :=
  burau_three_first_twist * burau_three_last_twist⁻¹

theorem burau_mixed_three_matrix :
    burau_boundary_aut_matrix 2 burau_mixed_three_twist = !![1 - t - tInv, -tInv; t, 0] := by
  rw [burau_mixed_three_twist, map_mul, burau_three_first_matrix,
    burau_three_last_inverse_matrix, Matrix.mul_fin_two]
  simp [sub_eq_add_neg]

theorem burau_mixed_three_trace_det :
    Matrix.trace (burau_boundary_aut_matrix 2 burau_mixed_three_twist) = 1 - t - tInv ∧
      Matrix.det (burau_boundary_aut_matrix 2 burau_mixed_three_twist) = 1 := by
  rw [burau_mixed_three_matrix, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  constructor
  · exact add_zero _
  · rw [mul_zero, zero_sub, neg_mul, neg_neg, t_inv_mul]

theorem burau_mixed_three_square_trace :
    Matrix.trace (burau_boundary_aut_matrix 2 (burau_mixed_three_twist ^ (2 : ℕ))) =
      (1 - t - tInv) ^ 2 - 2 := by
  rw [map_pow, pow_two (burau_boundary_aut_matrix 2 burau_mixed_three_twist),
    burau_mixed_three_matrix, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  have cancel : t * tInv = 1 := (mul_comm _ _).trans t_inv_mul
  simp only [mul_zero, add_zero, mul_neg, neg_mul, cancel, t_inv_mul, pow_two]
  ring

private theorem det_one_sub_fin_two (M : Matrix (Fin 2) (Fin 2) Λ) :
    Matrix.det (1 - M) = 1 - Matrix.trace M + Matrix.det M := by
  rw [Matrix.det_fin_two (1 - M), Matrix.trace_fin_two M, Matrix.det_fin_two M]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.sub_apply, Matrix.one_apply, Fin.zero_ne_one, h10,
    if_false, if_true, zero_sub]
  ring

theorem burau_mixed_three_square_determinant :
    Matrix.det (1 - burau_boundary_aut_matrix 2 (burau_mixed_three_twist ^ (2 : ℕ))) =
      (1 + t + tInv) * (3 - t - tInv) := by
  have hdet : Matrix.det (burau_boundary_aut_matrix 2 (burau_mixed_three_twist ^ (2 : ℕ))) = 1 := by
    rw [map_pow, Matrix.det_pow, burau_mixed_three_trace_det.2, one_pow]
  rw [det_one_sub_fin_two, burau_mixed_three_square_trace, hdet]
  ring

private theorem geometric_factor_three :
    burau_geometric_factor 2 = 1 + t + LaurentPolynomial.T 2 := by
  simp [burau_geometric_factor, Fin.sum_univ_succ, LaurentPolynomial.T_zero, add_assoc]

theorem burau_mixed_three_square_quotient :
    Matrix.det (1 - burau_boundary_aut_matrix 2 (burau_mixed_three_twist ^ (2 : ℕ))) =
      burau_geometric_factor 2 * (tInv * (3 - t - tInv)) := by
  have h : tInv * t ^ 2 = t := by
    rw [pow_two, ← mul_assoc, t_inv_mul, one_mul]
  have hfactor : (1 + t + tInv) = burau_geometric_factor 2 * tInv := by
    rw [geometric_factor_three, t_squared, add_mul, add_mul, one_mul, mul_comm t,
      t_inv_mul, mul_comm (t ^ 2), h]
    ring
  rw [burau_mixed_three_square_determinant, hfactor, mul_assoc]

theorem burau_three_positive_product_matrix :
    burau_boundary_aut_matrix 2 (burau_three_first_twist * burau_three_last_twist) =
      !![-t, -t; t, 0] := by
  rw [map_mul, burau_three_first_matrix, burau_three_last_matrix, Matrix.mul_fin_two]
  simp
  ring

theorem burau_three_positive_product_determinant :
    Matrix.det (1 - burau_boundary_aut_matrix 2 (burau_three_first_twist * burau_three_last_twist)) =
      burau_geometric_factor 2 := by
  rw [det_one_sub_fin_two, burau_three_positive_product_matrix, Matrix.trace_fin_two_of,
    Matrix.det_fin_two_of, geometric_factor_three, t_squared]
  ring

theorem burau_geometric_factor_three_at_one :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) (burau_geometric_factor 2) = 3 := by
  norm_num [geometric_factor_three, LaurentPolynomial.eval₂_T, map_add]

theorem burau_geometric_factor_three_not_unit : ¬ IsUnit (burau_geometric_factor 2) := by
  intro hu
  have image := hu.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
  rw [burau_geometric_factor_three_at_one] at image
  norm_num [Int.isUnit_iff] at image

/-- The three-strand denominator has the unique quotient one in the positive-product example. -/
theorem burau_three_positive_product_quotient (q : Λ) :
    Matrix.det (1 - burau_boundary_aut_matrix 2 (burau_three_first_twist * burau_three_last_twist)) =
      burau_geometric_factor 2 * q ↔ q = 1 := by
  rw [burau_three_positive_product_determinant]
  have nonzero : burau_geometric_factor 2 ≠ 0 := by
    intro h
    have value := burau_geometric_factor_three_at_one
    rw [h, map_zero] at value
    norm_num at value
  constructor
  · intro h
    apply mul_left_cancel₀ nonzero
    rw [mul_one, ← h]
  · rintro rfl
    rw [mul_one]

/-- In the finite endpoint permutation model, every odd power is the transposition. -/
theorem burau_two_odd_endpoint_swap (k : ℤ) (hk : Odd k) :
    (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ^ k = Equiv.swap 0 1 := by
  obtain ⟨m, hm⟩ := hk
  have hk' : k = 2 * m + 1 := by omega
  have square : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ^ (2 : ℤ) = 1 := by
    have exp : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ^ (2 : ℤ) =
        (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ^ (2 : ℕ) := zpow_natCast _ _
    rw [exp, pow_two, Equiv.swap_mul_self]
  rw [hk', zpow_add, zpow_mul, square, one_zpow, zpow_one, one_mul]

/-- The two positive endpoint switches compose to a three-cycle. -/
theorem burau_three_positive_endpoint_cycle :
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 := by
  decide

/-- The squared mixed endpoint switches give the inverse three-cycle. -/
theorem burau_three_mixed_square_endpoint_cycle :
    let π : Equiv.Perm (Fin 3) := (Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹) ^ (2 : ℕ)
    π 0 = 2 ∧ π 2 = 1 ∧ π 1 = 0 := by
  decide

end

end MathLibrary.Topology

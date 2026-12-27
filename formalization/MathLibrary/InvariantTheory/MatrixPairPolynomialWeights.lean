import MathLibrary.InvariantTheory.PairingPolynomialInvariants
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.Abel

namespace MathLibrary.InvariantTheory

open MvPolynomial

variable {K : Type*} [Field K] {p n q : ℕ}

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

The variables of the coordinate polynomial ring on the two matrix factors. -/
abbrev PairingCoordinate (p n q : ℕ) := (Fin n × Fin p) ⊕ (Fin q × Fin n)

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

Each vector column of the first matrix and each covector row of the second
matrix is one input slot. -/
def pairing_input_block : PairingCoordinate p n q → Fin p ⊕ Fin q :=
  Sum.elim (fun i => .inl i.2) (fun i => .inr i.1)

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

An entry contributes one unit of degree in its own input slot. -/
def pairing_input_weight (i : PairingCoordinate p n q) : (Fin p ⊕ Fin q) → ℕ :=
  Pi.single (pairing_input_block i) 1

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

Pullback of polynomials by `(A,B) ↦ (g*A,B*g⁻¹)` on actual matrix entries. -/
noncomputable def pairing_polynomial_substitution (g : (Matrix (Fin n) (Fin n) K)ˣ) :
    PairingPolynomial K p n q →ₐ[K] PairingPolynomial K p n q :=
  aeval (Sum.elim
    (fun i => ∑ k : Fin n, C ((g : Matrix (Fin n) (Fin n) K) i.1 k) * X (.inl (k, i.2)))
    (fun i => ∑ k : Fin n, C ((↑(g⁻¹) : Matrix (Fin n) (Fin n) K) k i.2) * X (.inr (i.1, k))))

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

Evaluating after substitution gives evaluation on the transformed matrix pair. -/
theorem eval_pairing_polynomial_substitution (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    (F : PairingPolynomial K p n q) :
    eval (pairing_matrix_coordinates (A, B)) (pairing_polynomial_substitution g F) =
      eval (pairing_matrix_coordinates
        ((g : Matrix (Fin n) (Fin n) K) * A, B * (↑(g⁻¹) : Matrix (Fin n) (Fin n) K))) F := by
  let z := pairing_matrix_coordinates (A, B)
  let zg := pairing_matrix_coordinates
    ((g : Matrix (Fin n) (Fin n) K) * A, B * (↑(g⁻¹) : Matrix (Fin n) (Fin n) K))
  have h : (aeval z).comp (pairing_polynomial_substitution g) = aeval zg := by
    apply algHom_ext
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · simp only [AlgHom.comp_apply, pairing_polynomial_substitution, aeval_X, Sum.elim_inl,
        map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply]
      change (∑ k, (g : Matrix (Fin n) (Fin n) K) i k * A k j) =
        ((g : Matrix (Fin n) (Fin n) K) * A) i j
      rw [Matrix.mul_apply]
    · simp only [AlgHom.comp_apply, pairing_polynomial_substitution, aeval_X, Sum.elim_inr,
        map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply]
      change (∑ k, (↑(g⁻¹) : Matrix (Fin n) (Fin n) K) k j * B i k) =
        (B * (↑(g⁻¹) : Matrix (Fin n) (Fin n) K)) i j
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  exact DFunLike.congr_fun h F

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

Over an infinite field, pointwise matrix-pair invariance is equivalent to
being fixed as a coordinate polynomial by every matrix substitution. -/
theorem pairing_polynomial_invariant_iff_substitution_fixed [Infinite K]
    (F : PairingPolynomial K p n q) :
    F ∈ pairing_polynomial_invariants K p n q ↔
      ∀ g : (Matrix (Fin n) (Fin n) K)ˣ, pairing_polynomial_substitution g F = F := by
  constructor
  · intro h g
    apply MvPolynomial.funext
    intro z
    let A : Matrix (Fin n) (Fin p) K := Matrix.of fun i j => z (.inl (i, j))
    let B : Matrix (Fin q) (Fin n) K := Matrix.of fun i j => z (.inr (i, j))
    have hz : pairing_matrix_coordinates (A, B) = z := by
      funext i
      rcases i with ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
    rw [← hz, eval_pairing_polynomial_substitution]
    exact h A B g
  · intro h A B g
    change eval (pairing_matrix_coordinates
      ((g : Matrix (Fin n) (Fin n) K) * A, B * (↑(g⁻¹) : Matrix (Fin n) (Fin n) K))) F =
        eval (pairing_matrix_coordinates (A, B)) F
    rw [← eval_pairing_polynomial_substitution, h g]

private theorem weighted_aeval {σ M : Type*} [AddCommMonoid M] (w : σ → M)
    (f : σ → MvPolynomial σ K) (hf : ∀ i, (f i).IsWeightedHomogeneous w (w i))
    {m : M} {F : MvPolynomial σ K} (hF : F.IsWeightedHomogeneous w m) :
    (aeval f F).IsWeightedHomogeneous w m := by
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero] using isWeightedHomogeneous_zero K w m
  | add _ _ _ _ hA hB => simpa only [map_add] using hA.add hB
  | monomial d r hd =>
    have hp := IsWeightedHomogeneous.prod d.support (fun i => f i ^ d i)
      (fun i => d i • w i) (fun i _ => (hf i).pow (d i))
    rw [← hd, Finsupp.weight_apply, Finsupp.sum]
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    exact hp.C_mul r

private theorem weighted_substituted_variable (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (i : PairingCoordinate p n q) :
    (pairing_polynomial_substitution g (X i)).IsWeightedHomogeneous
      pairing_input_weight (pairing_input_weight i) := by
  rcases i with ⟨i, j⟩ | ⟨i, j⟩
  · rw [pairing_polynomial_substitution, aeval_X]
    apply IsWeightedHomogeneous.sum
    intro k _
    exact (isWeightedHomogeneous_X K pairing_input_weight (.inl (k, j))).C_mul _
  · rw [pairing_polynomial_substitution, aeval_X]
    apply IsWeightedHomogeneous.sum
    intro k _
    exact (isWeightedHomogeneous_X K pairing_input_weight (.inr (i, k))).C_mul _

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

The actual matrix substitution preserves all column and row degrees. -/
theorem pairing_substitution_preserves_multidegree (g : (Matrix (Fin n) (Fin n) K)ˣ)
    {F : PairingPolynomial K p n q} {d : (Fin p ⊕ Fin q) → ℕ}
    (hF : F.IsWeightedHomogeneous pairing_input_weight d) :
    (pairing_polynomial_substitution g F).IsWeightedHomogeneous pairing_input_weight d := by
  have h := weighted_aeval pairing_input_weight _ (weighted_substituted_variable g) hF
  rw [aeval_unique (pairing_polynomial_substitution g)]
  exact h

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

Projecting to a multidegree commutes with every internal matrix substitution. -/
theorem pairing_substitution_commutes_with_multidegree_component
    (g : (Matrix (Fin n) (Fin n) K)ˣ) (d : (Fin p ⊕ Fin q) → ℕ)
    (F : PairingPolynomial K p n q) :
    weightedHomogeneousComponent pairing_input_weight d (pairing_polynomial_substitution g F) =
      pairing_polynomial_substitution g (weightedHomogeneousComponent pairing_input_weight d F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial e c =>
    have h : (monomial e c).IsWeightedHomogeneous pairing_input_weight
        (Finsupp.weight pairing_input_weight e) :=
      isWeightedHomogeneous_monomial _ _ _ rfl
    rw [weightedHomogeneousComponent_of_mem (pairing_substitution_preserves_multidegree g h),
      weightedHomogeneousComponent_of_mem h]
    split_ifs <;> simp
  | add F G hF hG =>
    simp only [map_add, hF, hG]

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

Each multihomogeneous component of a matrix-pair invariant is invariant. -/
theorem pairing_invariant_multidegree_component [Infinite K]
    {F : PairingPolynomial K p n q} (hF : F ∈ pairing_polynomial_invariants K p n q)
    (d : (Fin p ⊕ Fin q) → ℕ) :
    weightedHomogeneousComponent pairing_input_weight d F ∈ pairing_polynomial_invariants K p n q := by
  rw [pairing_polynomial_invariant_iff_substitution_fixed] at hF ⊢
  intro g
  rw [← pairing_substitution_commutes_with_multidegree_component, hF g]

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

The scalar character of a multidegree is its total vector degree minus its
total covector degree. -/
def pairing_degree_balance (p q : ℕ) : ((Fin p ⊕ Fin q) → ℕ) →+ ℤ where
  toFun d := (∑ j : Fin p, (d (.inl j) : ℤ)) - ∑ i : Fin q, (d (.inr i) : ℤ)
  map_zero' := by simp
  map_add' d e := by
    simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    abel

private theorem balance_vector_entry (i : Fin n) (j : Fin p) :
    pairing_degree_balance p q (pairing_input_weight (.inl (i, j) : PairingCoordinate p n q)) = 1 := by
  simp [pairing_degree_balance, pairing_input_weight, pairing_input_block, Pi.single_apply,
    Finset.sum_ite_eq']

private theorem balance_covector_entry (i : Fin q) (j : Fin n) :
    pairing_degree_balance p q (pairing_input_weight (.inr (i, j) : PairingCoordinate p n q)) = -1 := by
  simp [pairing_degree_balance, pairing_input_weight, pairing_input_block, Pi.single_apply,
    Finset.sum_ite_eq']

private theorem pairing_scalar_substitution (t : Kˣ) :
    (pairing_polynomial_substitution (Units.map (Matrix.scalar (Fin n)).toMonoidHom t) :
        PairingPolynomial K p n q →ₐ[K] PairingPolynomial K p n q) =
      aeval (fun i => C (↑(t ^ pairing_degree_balance p q (pairing_input_weight i)) : K) * X i) := by
  apply algHom_ext
  rintro (⟨i, j⟩ | ⟨i, j⟩)
  · simp only [pairing_polynomial_substitution, aeval_X, Sum.elim_inl, balance_vector_entry,
      zpow_one]
    change (∑ k : Fin n, C (Matrix.scalar (Fin n) (t : K) i k) *
      X (Sum.inl (k, j) : PairingCoordinate p n q)) =
      C (t : K) * X (Sum.inl (i, j) : PairingCoordinate p n q)
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite, ite_mul, Finset.sum_ite_eq]
  · simp only [pairing_polynomial_substitution, aeval_X, Sum.elim_inr, balance_covector_entry,
      zpow_neg_one]
    change (∑ k : Fin n, C (Matrix.scalar (Fin n) (↑(t⁻¹) : K) k j) *
      X (Sum.inr (i, k) : PairingCoordinate p n q)) =
      C (↑(t⁻¹) : K) * X (Sum.inr (i, j) : PairingCoordinate p n q)
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite, ite_mul, Finset.sum_ite_eq']

private theorem pairing_monomial_scalar (t : Kˣ) (e : PairingCoordinate p n q →₀ ℕ) :
    (∏ i ∈ e.support, (t ^ pairing_degree_balance p q (pairing_input_weight i)) ^ e i) =
      t ^ pairing_degree_balance p q (Finsupp.weight pairing_input_weight e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, map_sum]
  simp only [map_nsmul]
  induction e.support using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]
    congr 1
    rw [← zpow_natCast, ← zpow_mul, nsmul_eq_mul, mul_comm]

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

A multihomogeneous polynomial is multiplied by its scalar character
under the central matrix (t I). -/
theorem pairing_scalar_substitution_of_multidegree (t : Kˣ)
    {F : PairingPolynomial K p n q} {d : (Fin p ⊕ Fin q) → ℕ}
    (hF : F.IsWeightedHomogeneous pairing_input_weight d) :
    pairing_polynomial_substitution (Units.map (Matrix.scalar (Fin n)).toMonoidHom t) F =
      C (↑(t ^ pairing_degree_balance p q d) : K) * F := by
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hP hQ => rw [map_add, hP, hQ, mul_add]
  | monomial e r he =>
    have hprod :
        (∏ i ∈ e.support, (C (↑(t ^ pairing_degree_balance p q (pairing_input_weight i)) : K) :
          PairingPolynomial K p n q) ^ e i) = C (↑(t ^ pairing_degree_balance p q d) : K) := by
      simp only [← map_pow]
      rw [← map_prod]
      change C (∏ i ∈ e.support, Units.coeHom K
        ((t ^ pairing_degree_balance p q (pairing_input_weight i)) ^ e i)) = _
      rw [← map_prod, pairing_monomial_scalar, he]
      rfl
    rw [pairing_scalar_substitution, aeval_monomial, algebraMap_eq, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, hprod]
    rw [monomial_eq, Finsupp.prod]
    ac_rfl

private theorem two_unit_character_eq_one [CharZero K] {z : ℤ}
    (h : (↑((Units.mk0 (2 : K) two_ne_zero) ^ z) : K) = 1) : z = 0 := by
  rw [Units.val_zpow_eq_zpow_val] at h
  change (2 : K) ^ z = 1 at h
  have hpow (m : ℕ) (hm : (2 : K) ^ m = 1) : m = 0 := by
    apply Nat.pow_right_injective (show 2 ≤ (2 : ℕ) from le_rfl)
    apply Nat.cast_injective (R := K)
    simpa using hm
  cases z with
  | ofNat m =>
    change (2 : K) ^ (m : ℤ) = 1 at h
    rw [zpow_natCast] at h
    simp [hpow m h]
  | negSucc m =>
    rw [zpow_negSucc] at h
    have hpos : (2 : K) ^ (m + 1) = 1 := by simpa using congrArg Inv.inv h
    exact (Nat.succ_ne_zero m (hpow (m + 1) hpos)).elim

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

In characteristic zero, a nonzero multihomogeneous matrix-pair invariant
has equal total vector and covector degrees. -/
theorem pairing_invariant_multidegree_balanced [CharZero K]
    {F : PairingPolynomial K p n q} {d : (Fin p ⊕ Fin q) → ℕ}
    (hF : F ∈ pairing_polynomial_invariants K p n q)
    (hd : F.IsWeightedHomogeneous pairing_input_weight d) (hne : F ≠ 0) :
    (∑ j : Fin p, d (.inl j)) = ∑ i : Fin q, d (.inr i) := by
  let t : Kˣ := Units.mk0 2 two_ne_zero
  have hs := (pairing_polynomial_invariant_iff_substitution_fixed F).mp hF
    (Units.map (Matrix.scalar (Fin n)).toMonoidHom t)
  rw [pairing_scalar_substitution_of_multidegree t hd] at hs
  obtain ⟨e, he⟩ := exists_coeff_ne_zero hne
  have hC := congrArg (coeff e) hs
  rw [coeff_C_mul] at hC
  have hunit : (↑(t ^ pairing_degree_balance p q d) : K) = 1 :=
    mul_right_cancel₀ he (by simpa only [one_mul] using hC)
  have hbal := two_unit_character_eq_one hunit
  change (∑ j : Fin p, (d (.inl j) : ℤ)) - ∑ i : Fin q, (d (.inr i) : ℤ) = 0 at hbal
  exact_mod_cast sub_eq_zero.mp hbal

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

A matrix-pair invariant decomposes as the finite sum of its multihomogeneous
invariant components. Every nonzero component has balanced total degrees. -/
theorem pairing_invariant_multihomogeneous_decomposition [CharZero K]
    {F : PairingPolynomial K p n q} (hF : F ∈ pairing_polynomial_invariants K p n q) :
    (finsum fun d => weightedHomogeneousComponent pairing_input_weight d F) = F ∧
      ∀ d : (Fin p ⊕ Fin q) → ℕ,
        let H := weightedHomogeneousComponent pairing_input_weight d F
        H ∈ pairing_polynomial_invariants K p n q ∧ H.IsWeightedHomogeneous pairing_input_weight d ∧
          (H ≠ 0 → (∑ j : Fin p, d (.inl j)) = ∑ i : Fin q, d (.inr i)) := by
  refine ⟨sum_weightedHomogeneousComponent pairing_input_weight F, ?_⟩
  intro d
  have hi := pairing_invariant_multidegree_component hF d
  have hd := weightedHomogeneousComponent_isWeightedHomogeneous (w := pairing_input_weight) d F
  exact ⟨hi, hd, pairing_invariant_multidegree_balanced hi hd⟩

/-- Math Workspace anchor: h-b604df4c5f5fe0fa

In the zero multidegree the projected polynomial is its constant term. -/
theorem pairing_zero_multidegree_component (F : PairingPolynomial K p n q) :
    weightedHomogeneousComponent pairing_input_weight 0 F = C (coeff 0 F) := by
  apply weightedHomogeneousComponent_zero
  intro i hi
  have h := congrFun hi (pairing_input_block i)
  simp [pairing_input_weight] at h


/-- Math Workspace anchor: h-b604df4c5f5fe0fa

An invariant multihomogeneous piece of total vector degree zero is constant. -/
theorem pairing_invariant_zero_total_degree_is_constant [CharZero K]
    {F : PairingPolynomial K p n q} {d : (Fin p ⊕ Fin q) → ℕ}
    (hF : F ∈ pairing_polynomial_invariants K p n q)
    (hd : F.IsWeightedHomogeneous pairing_input_weight d)
    (hzero : (∑ j : Fin p, d (.inl j)) = 0) : F = C (coeff 0 F) := by
  by_cases hFzero : F = 0
  · simp [hFzero]
  have hright : (∑ i : Fin q, d (.inr i)) = 0 :=
    (pairing_invariant_multidegree_balanced hF hd hFzero).symm.trans hzero
  have hd0 : d = 0 := by
    funext i
    cases i with
    | inl j => exact (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_univ j)
    | inr i => exact (Finset.sum_eq_zero_iff.mp hright) i (Finset.mem_univ i)
  calc
    F = weightedHomogeneousComponent pairing_input_weight 0 F := by
      simpa only [hd0] using hd.weightedHomogeneousComponent_same.symm
    _ = C (coeff 0 F) := pairing_zero_multidegree_component F

end MathLibrary.InvariantTheory

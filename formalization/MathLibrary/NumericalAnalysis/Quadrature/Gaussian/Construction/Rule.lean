import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Orthogonal.Polynomial
import Mathlib.Data.Finset.Sort

/-! # Gaussian rules from orthogonal roots, with exact precision and positive weights -/

open Finset Polynomial

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

/-- The polynomial evaluation functional obtained from the actual point-value rule. -/
def Rule.polynomialEval {n : ℕ} (rule : Rule n) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := rule.eval p.eval
  map_add' p q := by simp only [Rule.eval, eval_add, mul_add, sum_add_distrib]
  map_smul' c p := by
    simp only [Rule.eval, eval_smul, RingHom.id_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    ring

/-- Checking the actual moments through degree `d` suffices for polynomial exactness. -/
theorem Rule.exact_of_moments {w : ℝ → ℝ} {a b : ℝ} {n d : ℕ} (weight : PositiveWeight w a b)
    (rule : Rule n) (moments : ∀ k ≤ d, rule.eval (fun x => x ^ k) = polynomialIntegral weight (X ^ k)) :
    rule.ExactThrough weight d := by
  intro p hp
  change rule.polynomialEval p = polynomialIntegral weight p
  rw [p.as_sum_range_C_mul_X_pow' (n := d + 1) (by omega), map_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  rw [← smul_eq_C_mul, map_smul, map_smul]
  have monomial : rule.polynomialEval (X ^ k) = polynomialIntegral weight (X ^ k) := by
    change rule.eval ((X ^ k : ℝ[X]).eval) = polynomialIntegral weight (X ^ k)
    simpa only [eval_pow, eval_X] using moments k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  rw [monomial]

private def orthogonalRoots {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) : Finset ℝ :=
  (orthogonalPolynomial weight n).roots.toFinset

private theorem orthogonal_root_count {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) :
    (orthogonalRoots weight n).card = n :=
  (orthogonalPolynomial_spec weight n).interior_simple_roots.1

/-- Math Workspace anchor: h-5de40e70f42f779d
The Gaussian nodes are the increasing enumeration of the actual polynomial roots. -/
def gaussianNodes {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) : Fin n → ℝ :=
  (orthogonalRoots weight n).orderEmbOfFin (orthogonal_root_count weight n)

theorem gaussianNodes_increasing {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) :
    StrictMono (gaussianNodes weight n) :=
  ((orthogonalRoots weight n).orderEmbOfFin (orthogonal_root_count weight n)).strictMono

private theorem gaussianNode_mem {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) {n : ℕ}
    (i : Fin n) : gaussianNodes weight n i ∈ orthogonalRoots weight n :=
  orderEmbOfFin_mem (orthogonalRoots weight n) (orthogonal_root_count weight n) i

theorem gaussianNodes_interior {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) {n : ℕ}
    (i : Fin n) : gaussianNodes weight n i ∈ Set.Ioo a b :=
  ((orthogonalPolynomial_spec weight n).interior_simple_roots.2 _ (gaussianNode_mem weight i)).1

/-- Math Workspace anchor: h-5de40e70f42f779d
The actual quadrature weights are the weighted integrals of the Lagrange basis. -/
def gaussianRule {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) : Rule n :=
  ⟨gaussianNodes weight n, fun i => polynomialIntegral weight
    (Lagrange.basis Finset.univ (gaussianNodes weight n) i)⟩

theorem gaussianRule_admissible {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) :
    (gaussianRule weight n).Admissible a b :=
  ⟨(gaussianNodes_increasing weight n).injective, fun i => Set.Ioo_subset_Icc_self
    (gaussianNodes_interior weight i)⟩

theorem gaussianRule_nodal {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (n : ℕ) :
    (gaussianRule weight n).nodal = orthogonalPolynomial weight n := by
  let rule := gaussianRule weight n
  let p := orthogonalPolynomial weight n
  have h := orthogonalPolynomial_spec weight n
  have degree : rule.nodal.degree = (n : WithBot ℕ) := by
    rw [degree_eq_natDegree rule.nodal_monic.ne_zero, rule.nodal_degree]
  have lower : (rule.nodal - p).degree < (n : WithBot ℕ) := by
    rw [← degree]
    exact degree_sub_lt (degree.trans h.degree.symm) rule.nodal_monic.ne_zero
      (rule.nodal_monic.leadingCoeff.trans h.monic.leadingCoeff.symm)
  apply eq_of_degree_sub_lt_of_eval_index_eq
    (v := rule.nodes) (s := Finset.univ) (gaussianRule_admissible weight n).distinct.injOn
  · simpa only [card_univ, Fintype.card_fin] using lower
  · intro i _
    have root_member := gaussianNode_mem weight i
    have root : p.IsRoot (rule.nodes i) :=
      (mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp root_member)
    exact (rule.nodal_vanishes i).trans root.symm

/-- Math Workspace anchor: h-5de40e70f42f779d
Integrating the actual sampled interpolant is exactly the defined Gaussian sum. -/
theorem gaussianRule_integrates_interpolant {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (n : ℕ) (f : ℝ → ℝ) : (gaussianRule weight n).eval f = polynomialIntegral weight
      (Lagrange.interpolate Finset.univ (gaussianNodes weight n) (f ∘ gaussianNodes weight n)) := by
  simp only [Rule.eval, gaussianRule, Lagrange.interpolate_apply, map_sum, Function.comp_apply]
  apply sum_congr rfl
  intro i _
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

theorem gaussianRule_exact_low {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) : (gaussianRule weight n).ExactThrough weight (n - 1) := by
  intro p degree
  have lower : p.degree < ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < n by omega))
  have recovered := Lagrange.eq_interpolate (f := p) (s := Finset.univ)
    (gaussianNodes_increasing weight n).injective.injOn lower
  rw [gaussianRule_integrates_interpolant]
  simpa only [Function.comp_def] using congrArg (fun q : ℝ[X] => polynomialIntegral weight q) recovered.symm

/-- A genuine orthogonal nodal polynomial and low-degree exactness imply high-degree exactness
by polynomial division. -/
theorem Rule.exact_of_orthogonal_nodal {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) (rule : Rule n) {p : ℝ[X]} (orthogonal : OrthogonalMonic weight n p)
    (nodal : rule.nodal = p) (low : rule.ExactThrough weight (n - 1)) :
    rule.ExactThrough weight (2 * n - 1) := by
  intro f fd
  let q := f /ₘ p
  let r := f %ₘ p
  have quotient_degree : q.degree < (n : WithBot ℕ) := by
    have less : q.natDegree < n := by
      dsimp only [q]
      rw [natDegree_divByMonic _ orthogonal.monic, orthogonal.natDegree]
      omega
    exact degree_le_natDegree.trans_lt (by exact_mod_cast less)
  have remainder_degree : r.natDegree ≤ n - 1 := by
    by_cases zero : r = 0
    · simp [zero]
    have less : r.degree < (n : WithBot ℕ) := by
      rw [← orthogonal.degree]
      exact degree_modByMonic_lt f orthogonal.monic
    have bounded := (natDegree_lt_iff_degree_lt zero).2 less
    omega
  have decomposition : r + p * q = f := modByMonic_add_div f p
  have term_zero : polynomialIntegral weight (p * q) = 0 := orthogonal.orthogonal q quotient_degree
  calc
    rule.eval f.eval = rule.eval r.eval := by
      simp only [Rule.eval]
      apply sum_congr rfl
      intro i _
      have root : p.eval (rule.nodes i) = 0 := nodal ▸ rule.nodal_vanishes i
      rw [← decomposition, eval_add, eval_mul, root, zero_mul, add_zero]
    _ = polynomialIntegral weight r := low r remainder_degree
    _ = polynomialIntegral weight f := by rw [← decomposition, map_add, term_zero, add_zero]

/-- A rule that is exact through `2*n-1` has that precision, by the squared-node obstruction. -/
theorem Rule.precision_of_optimal_exact {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) (rule : Rule n) (exact_hi : rule.ExactThrough weight (2 * n - 1)) :
    rule.Precision weight (2 * n - 1) := by
  obtain ⟨degree, zero, integral_positive⟩ := rule.square_obstruction weight
  refine ⟨exact_hi, rule.nodal ^ 2, by omega, ?_⟩
  rw [zero]
  exact ne_of_lt integral_positive

/-- Math Workspace anchor: h-947a4fefed7ae3f2
The Gaussian point-value rule has exactly the degree `2*n-1`. -/
theorem gaussianRule_precision {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) : (gaussianRule weight n).Precision weight (2 * n - 1) := by
  let rule := gaussianRule weight n
  exact rule.precision_of_optimal_exact weight positive (rule.exact_of_orthogonal_nodal weight positive
    (orthogonalPolynomial_spec weight n) (gaussianRule_nodal weight n) (gaussianRule_exact_low weight positive))

private theorem gaussianBasis_degree {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (i : Fin n) :
    (Lagrange.basis Finset.univ (gaussianNodes weight n) i).natDegree = n - 1 := by
  simpa only [card_univ, Fintype.card_fin] using Lagrange.natDegree_basis
    (gaussianNodes_increasing weight n).injective.injOn (Finset.mem_univ i)

/-- Math Workspace anchor: h-947a4fefed7ae3f2
Positivity is certified by integrating the square of the actual cardinal polynomial. Its
nodal samples are exactly the same as the samples of that basis polynomial. -/
theorem gaussianWeight_eq_integral_square {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) (i : Fin n) : (gaussianRule weight n).weights i =
    polynomialIntegral weight ((Lagrange.basis Finset.univ (gaussianNodes weight n) i) ^ 2) := by
  let l := Lagrange.basis Finset.univ (gaussianNodes weight n) i
  let rule := gaussianRule weight n
  have l_degree : l.natDegree = n - 1 := gaussianBasis_degree weight i
  have square_degree : (l ^ 2).natDegree ≤ 2 * n - 1 := by
    have d : (l ^ 2).natDegree ≤ 2 * l.natDegree := natDegree_pow_le
    omega
  have chosen : rule.eval (l ^ 2).eval = rule.weights i := by
    rw [Rule.eval, Finset.sum_eq_single i]
    · change rule.weights i * (l ^ 2).eval (gaussianNodes weight n i) = rule.weights i
      rw [eval_pow, Lagrange.eval_basis_self (gaussianNodes_increasing weight n).injective.injOn
        (Finset.mem_univ i), one_pow, mul_one]
    · intro j hj different
      change rule.weights j * (l ^ 2).eval (gaussianNodes weight n j) = 0
      rw [eval_pow, Lagrange.eval_basis_of_ne different.symm hj]
      norm_num
    · simp
  exact chosen.symm.trans ((gaussianRule_precision weight positive).1 (l ^ 2) square_degree)

theorem gaussianWeights_positive {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) (i : Fin n) : 0 < (gaussianRule weight n).weights i := by
  rw [gaussianWeight_eq_integral_square weight positive]
  apply polynomialIntegral_pos_of_nonneg weight
    (pow_ne_zero _ (Lagrange.basis_ne_zero (gaussianNodes_increasing weight n).injective.injOn
      (Finset.mem_univ i)))
  intro t _
  rw [eval_pow]
  exact sq_nonneg _

theorem gaussianWeights_sum {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) : (∑ i, (gaussianRule weight n).weights i) =
      weightedIntegral w a b (fun _ => 1) := by
  have constant := (gaussianRule_precision weight positive).1 1 (by simp)
  simpa only [Rule.eval, eval_one, mul_one, polynomialIntegral_apply] using constant

/-- The nodal polynomial of any optimally exact rule is the monic orthogonal polynomial. -/
theorem Rule.orthogonal_of_exact {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) (rule : Rule n) (exact_hi : rule.ExactThrough weight (2 * n - 1)) :
    OrthogonalMonic weight n rule.nodal := by
  refine ⟨rule.nodal_monic, rule.nodal_degree, ?_⟩
  intro q q_degree
  by_cases zero : q = 0
  · simp [zero]
  have nat_lt := (natDegree_lt_iff_degree_lt zero).2 q_degree
  exact rule.nodal_orthogonal weight positive exact_hi q (by omega)

/-- Math Workspace anchor: h-947a4fefed7ae3f2
Every rule with distinct nodes that is exact through `2*n-1` agrees with the Gaussian
nodes and weights under one permutation of the indices. -/
theorem Rule.gaussian_unique {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) (rule : Rule n) (admissible : rule.Admissible a b)
    (exact_hi : rule.ExactThrough weight (2 * n - 1)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, rule.nodes i = (gaussianRule weight n).nodes (e i) ∧
      rule.weights i = (gaussianRule weight n).weights (e i) := by
  let standard := gaussianRule weight n
  let p := orthogonalPolynomial weight n
  have spec := orthogonalPolynomial_spec weight n
  have orthogonal := rule.orthogonal_of_exact weight positive exact_hi
  have nodal_match : rule.nodal = p := orthogonal.unique spec
  let roots := orthogonalRoots weight n
  have on_roots (i : Fin n) : rule.nodes i ∈ roots := by
    have zero : p.IsRoot (rule.nodes i) := nodal_match ▸ rule.nodal_vanishes i
    exact Multiset.mem_toFinset.mpr ((mem_roots spec.monic.ne_zero).mpr zero)
  let sorted := roots.orderIsoOfFin (orthogonal_root_count weight n)
  let locate := fun i : Fin n => sorted.symm ⟨rule.nodes i, on_roots i⟩
  have located (i : Fin n) : standard.nodes (locate i) = rule.nodes i := by
    change (sorted (locate i) : ℝ) = rule.nodes i
    exact congrArg Subtype.val (sorted.apply_symm_apply ⟨rule.nodes i, on_roots i⟩)
  have injection : Function.Injective locate := fun i j equal =>
    admissible.distinct ((located i).symm.trans ((congrArg standard.nodes equal).trans (located j)))
  let perm : Equiv.Perm (Fin n) := Equiv.ofBijective locate ⟨injection, Finite.surjective_of_injective injection⟩
  refine ⟨perm, fun i => ⟨(located i).symm, ?_⟩⟩
  let l := Lagrange.basis Finset.univ (gaussianNodes weight n) (locate i)
  have l_degree : l.natDegree ≤ 2 * n - 1 := by
    rw [show l.natDegree = n - 1 from gaussianBasis_degree weight (locate i)]
    omega
  have selection : rule.eval l.eval = rule.weights i := by
    rw [Rule.eval, Finset.sum_eq_single i]
    · rw [← located i]
      change rule.weights i * (Lagrange.basis Finset.univ (gaussianNodes weight n) (locate i)).eval
        (gaussianNodes weight n (locate i)) = rule.weights i
      rw [Lagrange.eval_basis_self (gaussianNodes_increasing weight n).injective.injOn
        (Finset.mem_univ (locate i)), mul_one]
    · intro j _ ne
      change rule.weights j * l.eval (rule.nodes j) = 0
      rw [← located j]
      change rule.weights j * (Lagrange.basis Finset.univ (gaussianNodes weight n) (locate i)).eval
        (gaussianNodes weight n (locate j)) = 0
      rw [Lagrange.eval_basis_of_ne (fun equal => ne (injection equal.symm)) (Finset.mem_univ (locate j)), mul_zero]
    · simp
  exact selection.symm.trans (exact_hi l l_degree)

/-- For any monic polynomial of the first excluded degree, subtract the squared orthogonal
polynomial. The remaining lower-degree polynomial is integrated exactly. -/
theorem Rule.optimal_monic_error {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} {rule : Rule n} (exact_hi : rule.ExactThrough weight (2 * n - 1))
    {p : ℝ[X]} (monic : p.Monic) (degree : p.natDegree = 2 * n) :
    polynomialIntegral weight p - rule.eval p.eval = polynomialIntegral weight (rule.nodal ^ 2) := by
  let q := rule.nodal ^ 2
  have q_monic : q.Monic := rule.nodal_monic.pow 2
  obtain ⟨q_degree, q_zero, _⟩ := rule.square_obstruction weight
  have same_degree : p.degree = q.degree := by
    rw [degree_eq_natDegree monic.ne_zero, degree_eq_natDegree q_monic.ne_zero, degree, q_degree]
  have lower : (p - q).natDegree ≤ 2 * n - 1 := by
    by_cases zero : p - q = 0
    · simp [zero]
    have lt := degree_sub_lt same_degree monic.ne_zero (monic.leadingCoeff.trans q_monic.leadingCoeff.symm)
    rw [degree_eq_natDegree zero, degree_eq_natDegree monic.ne_zero, degree] at lt
    have lower_nat : (p - q).natDegree < 2 * n := by exact_mod_cast lt
    omega
  have exact_lower : rule.polynomialEval (p - q) = polynomialIntegral weight (p - q) :=
    exact_hi (p - q) lower
  rw [map_sub, map_sub] at exact_lower
  have evaluates_zero : rule.polynomialEval q = 0 := q_zero
  rw [evaluates_zero, sub_zero] at exact_lower
  change polynomialIntegral weight p - rule.polynomialEval p = _
  rw [exact_lower]
  change polynomialIntegral weight p - (polynomialIntegral weight p - polynomialIntegral weight q) = _
  ring

/-- Math Workspace anchor: h-18f0b1dfa746f505
The first excluded monomial has signed error equal to the weighted squared norm of `π`. -/
theorem gaussian_top_monomial_error {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) : weightedIntegral w a b (fun x => x ^ (2 * n)) -
      (gaussianRule weight n).eval (fun x => x ^ (2 * n)) =
      polynomialIntegral weight ((orthogonalPolynomial weight n) ^ 2) := by
  have error := Rule.optimal_monic_error weight (gaussianRule_precision weight positive).1
    (monic_X_pow (2 * n)) (by simp)
  rw [gaussianRule_nodal] at error
  simpa only [polynomialIntegral_apply, eval_pow, eval_X] using error

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian

import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Panel.Exactness
import MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal.SinglePanel
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Weighted polynomial integration and precision obstructions for point-value rules -/

open Finset MeasureTheory Polynomial intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

/-- Math Workspace anchor: h-0869b090c60898a4
The weight is continuous on the closed interval and strictly positive in the interior. -/
structure PositiveWeight (w : ℝ → ℝ) (a b : ℝ) : Prop where
  ordered : a < b
  continuous : ContinuousOn w (Set.Icc a b)
  positive : ∀ x ∈ Set.Ioo a b, 0 < w x

/-- Math Workspace anchor: h-0869b090c60898a4
Integration against the actual continuous weight. -/
def weightedIntegral (w : ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, w x * f x

theorem nonneg_of_nonneg_on_interior {f : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (continuous : ContinuousOn f (Set.Icc a b))
    (nonnegative : ∀ x ∈ Set.Ioo a b, 0 ≤ f x) {x : ℝ} (inside : x ∈ Set.Icc a b) : 0 ≤ f x := by
  rw [← closure_Ioo ordered.ne] at continuous inside
  exact le_on_closure nonnegative continuousOn_const continuous inside

theorem PositiveWeight.nonnegative {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {x : ℝ} (inside : x ∈ Set.Icc a b) : 0 ≤ w x :=
  nonneg_of_nonneg_on_interior weight.ordered weight.continuous (fun t ht => (weight.positive t ht).le) inside

theorem unitWeight {a b : ℝ} (ordered : a < b) : PositiveWeight (fun _ => 1) a b :=
  ⟨ordered, continuousOn_const, fun _ _ => one_pos⟩

theorem weightedIntegrable {w f : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (continuous : ContinuousOn f (Set.Icc a b)) : IntervalIntegrable (fun x => w x * f x) volume a b :=
  (weight.continuous.mul continuous).intervalIntegrable_of_Icc weight.ordered.le

theorem weightedIntegral_strict_pos {w f : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (continuous : ContinuousOn f (Set.Icc a b)) (nonnegative : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (some_pos : ∃ x ∈ Set.Ioo a b, 0 < f x) : 0 < weightedIntegral w a b f := by
  obtain ⟨c, hc, positive⟩ := some_pos
  simpa only [weightedIntegral, intervalIntegral.integral_zero] using
    integral_lt_integral_of_continuousOn_of_le_of_exists_lt weight.ordered
      (f := fun _ => (0 : ℝ)) (g := fun x => w x * f x) continuousOn_const
      (weight.continuous.mul continuous)
      (fun x hx => mul_nonneg (weight.nonnegative (Set.Ioc_subset_Icc_self hx))
        (nonnegative x (Set.Ioc_subset_Icc_self hx)))
      ⟨c, Set.Ioo_subset_Icc_self hc, mul_pos (weight.positive c hc) positive⟩

/-- Math Workspace anchor: h-0869b090c60898a4
The mass of the weight is strictly positive. -/
theorem weightedMass_pos {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) :
    0 < weightedIntegral w a b (fun _ => 1) := by
  obtain ⟨c, hc⟩ := Set.nonempty_Ioo.mpr weight.ordered
  exact weightedIntegral_strict_pos weight continuousOn_const (fun _ _ => zero_le_one) ⟨c, hc, one_pos⟩

/-- The actual weighted integral as a linear functional on real polynomials. -/
def polynomialIntegral {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := weightedIntegral w a b p.eval
  map_add' p q := by
    simp only [weightedIntegral, eval_add, mul_add]
    exact integral_add (weightedIntegrable weight p.continuousOn) (weightedIntegrable weight q.continuousOn)
  map_smul' c p := by
    simp only [weightedIntegral, eval_smul, RingHom.id_apply, smul_eq_mul]
    rw [show (fun x => w x * (c * p.eval x)) = (fun x => c * (w x * p.eval x)) by
      funext x; ring, intervalIntegral.integral_const_mul]

@[simp] theorem polynomialIntegral_apply {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (p : ℝ[X]) : polynomialIntegral weight p = weightedIntegral w a b p.eval := rfl

theorem polynomialIntegral_unit {a b : ℝ} (ordered : a < b) (p : ℝ[X]) :
    polynomialIntegral (unitWeight ordered) p = ∫ x in a..b, p.eval x := by
  simp [weightedIntegral]

private theorem polynomial_nonzero_somewhere {a b : ℝ} (ordered : a < b) {p : ℝ[X]} (nonzero : p ≠ 0) :
    ∃ x ∈ Set.Ioo a b, p.eval x ≠ 0 := by
  by_contra! everywhere
  have subset : Set.Ioo a b ⊆ (p.roots.toFinset : Set ℝ) := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).2 (everywhere x hx))
  exact (Set.Ioo_infinite ordered).not_finite (p.roots.toFinset.finite_toSet.subset subset)

theorem polynomialIntegral_pos_of_nonneg {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {p : ℝ[X]} (nonzero : p ≠ 0) (interior_nonnegative : ∀ x ∈ Set.Ioo a b, 0 ≤ p.eval x) :
    0 < polynomialIntegral weight p := by
  obtain ⟨c, hc, hcne⟩ := polynomial_nonzero_somewhere weight.ordered nonzero
  exact weightedIntegral_strict_pos weight p.continuousOn
    (fun x hx => nonneg_of_nonneg_on_interior weight.ordered p.continuousOn interior_nonnegative hx)
    ⟨c, hc, lt_of_le_of_ne (interior_nonnegative c hc) hcne.symm⟩

/-- Math Workspace anchor: h-46cc7d11197d100c
The actual bilinear form induced by integrating products of real polynomials. -/
def weightedPairing {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) :
    LinearMap.BilinForm ℝ ℝ[X] :=
  LinearMap.mk₂ ℝ (fun p q => polynomialIntegral weight (p * q))
    (fun p r q => by simp only [add_mul, map_add])
    (fun c p q => by simp only [smul_mul_assoc, map_smul])
    (fun p q r => by simp only [mul_add, map_add])
    (fun c p q => by simp only [mul_smul_comm, map_smul])

theorem weightedPairing_apply {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) (p q : ℝ[X]) :
    weightedPairing weight p q = polynomialIntegral weight (p * q) := rfl

/-- Math Workspace anchor: h-46cc7d11197d100c
The weighted form is symmetric and positive on each nonzero polynomial. -/
theorem weightedPairing_comm_pos {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) :
    (∀ p q, weightedPairing weight p q = weightedPairing weight q p) ∧
      ∀ p : ℝ[X], p ≠ 0 → 0 < weightedPairing weight p p := by
  refine ⟨?_, ?_⟩
  · intro p q
    simp only [weightedPairing_apply, mul_comm]
  · intro p hp
    apply polynomialIntegral_pos_of_nonneg weight (mul_ne_zero hp hp)
    intro x _
    rw [eval_mul]
    exact mul_self_nonneg _

/-- Math Workspace anchor: h-0869b090c60898a4
A point-value rule stores only real nodes and real coefficients. -/
structure Rule (n : ℕ) where
  nodes : Fin n → ℝ
  weights : Fin n → ℝ

/-- The textbook conditions on the nodes, independent of the coefficients. -/
structure Rule.Admissible {n : ℕ} (rule : Rule n) (a b : ℝ) : Prop where
  distinct : Function.Injective rule.nodes
  contained : ∀ i, rule.nodes i ∈ Set.Icc a b

/-- Math Workspace anchor: h-0869b090c60898a4
Each summand uses only the value at its node. -/
def Rule.eval {n : ℕ} (rule : Rule n) (f : ℝ → ℝ) : ℝ :=
  ∑ i, rule.weights i * f (rule.nodes i)

def Rule.ExactThrough {n : ℕ} (rule : Rule n) {w : ℝ → ℝ} {a b : ℝ}
    (weight : PositiveWeight w a b) (d : ℕ) : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ d → rule.eval p.eval = polynomialIntegral weight p

/-- Math Workspace anchor: h-0869b090c60898a4
Algebraic precision also requires a failing polynomial of the next degree. -/
def Rule.Precision {n : ℕ} (rule : Rule n) {w : ℝ → ℝ} {a b : ℝ}
    (weight : PositiveWeight w a b) (d : ℕ) : Prop :=
  rule.ExactThrough weight d ∧ ∃ p : ℝ[X], p.natDegree = d + 1 ∧ rule.eval p.eval ≠ polynomialIntegral weight p

def Rule.nodal {n : ℕ} (rule : Rule n) : ℝ[X] := Lagrange.nodal Finset.univ rule.nodes

theorem Rule.nodal_monic {n : ℕ} (rule : Rule n) : rule.nodal.Monic := Lagrange.nodal_monic

@[simp] theorem Rule.nodal_degree {n : ℕ} (rule : Rule n) : rule.nodal.natDegree = n := by
  simp [Rule.nodal, Lagrange.natDegree_nodal]

@[simp] theorem Rule.nodal_vanishes {n : ℕ} (rule : Rule n) (i : Fin n) :
    rule.nodal.eval (rule.nodes i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)

/-- Math Workspace anchor: h-208dc7935842fa8e
The square of the nodal polynomial has exact degree `2*n` and witnesses failure there. -/
theorem Rule.square_obstruction {w : ℝ → ℝ} {a b : ℝ} {n : ℕ} (weight : PositiveWeight w a b)
    (rule : Rule n) : (rule.nodal ^ 2).natDegree = 2 * n ∧ rule.eval (rule.nodal ^ 2).eval = 0 ∧
    0 < polynomialIntegral weight (rule.nodal ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rule.nodal_monic.natDegree_pow, rule.nodal_degree]
  · simp [Rule.eval]
  · apply polynomialIntegral_pos_of_nonneg weight (pow_ne_zero _ rule.nodal_monic.ne_zero)
    intro x _
    rw [eval_pow]
    exact sq_nonneg _

/-- Math Workspace anchor: h-208dc7935842fa8e
At precision `2*n-1`, the nodal polynomial is orthogonal to all lower-degree polynomials. -/
theorem Rule.nodal_orthogonal {w : ℝ → ℝ} {a b : ℝ} {n : ℕ} (weight : PositiveWeight w a b)
    (rule : Rule n) (positive : 0 < n) (exactly : rule.ExactThrough weight (2 * n - 1))
    (q : ℝ[X]) (degree : q.natDegree ≤ n - 1) : weightedPairing weight rule.nodal q = 0 := by
  have degree_prod : (rule.nodal * q).natDegree ≤ n + (n - 1) := by
    exact natDegree_mul_le.trans (add_le_add (le_of_eq rule.nodal_degree) degree)
  rw [weightedPairing_apply, ← exactly _ (by omega)]
  simp [Rule.eval]

/-- Math Workspace anchor: h-467d26b626b388e7
Including both endpoints produces a failing polynomial of degree `2*n-2`. -/
theorem Rule.endpoint_obstruction {w : ℝ → ℝ} {a b : ℝ} {n : ℕ} (weight : PositiveWeight w a b)
    (rule : Rule n) {left right : Fin n}
    (left_eq : rule.nodes left = a) (right_eq : rule.nodes right = b) :
    ∃ p : ℝ[X], p.natDegree = 2 * n - 2 ∧ rule.eval p.eval = 0 ∧ 0 < polynomialIntegral weight p := by
  have different : left ≠ right := by
    intro eq
    exact weight.ordered.ne (left_eq.symm.trans ((congrArg rule.nodes eq).trans right_eq))
  let interior := (Finset.univ.erase left).erase right
  let q := Lagrange.nodal interior rule.nodes
  let p := (X - C a) * (C b - X) * q ^ 2
  have left_ne : (X - C a : ℝ[X]) ≠ 0 := X_sub_C_ne_zero _
  have right_ne : (C b - X : ℝ[X]) ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.mpr (X_sub_C_ne_zero _)
  have q_ne : q ≠ 0 := Lagrange.nodal_ne_zero
  have p_ne : p ≠ 0 := mul_ne_zero (mul_ne_zero left_ne right_ne) (pow_ne_zero _ q_ne)
  have right_mem : right ∈ Finset.univ.erase left := Finset.mem_erase.mpr ⟨different.symm, Finset.mem_univ _⟩
  have two : 2 ≤ n := by
    have positive_card : 0 < (Finset.univ.erase left).card := Finset.card_pos.mpr ⟨right, right_mem⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ left), Finset.card_univ, Fintype.card_fin] at positive_card
    omega
  have count : interior.card = n - 2 := by
    dsimp [interior]
    rw [card_erase_of_mem right_mem, card_erase_of_mem (Finset.mem_univ left), card_univ, Fintype.card_fin]
    omega
  have q_degree : q.natDegree = n - 2 := by simp [q, Lagrange.natDegree_nodal, count]
  have right_degree : (C b - X : ℝ[X]).natDegree = 1 := by rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
  have zero (i : Fin n) : p.eval (rule.nodes i) = 0 := by
    simp only [p, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    by_cases lhs : i = left
    · subst i; simp [left_eq]
    by_cases rhs : i = right
    · subst i; simp [right_eq]
    have mem : i ∈ interior := Finset.mem_erase.mpr ⟨rhs, Finset.mem_erase.mpr ⟨lhs, Finset.mem_univ _⟩⟩
    rw [show q.eval (rule.nodes i) = 0 from Lagrange.eval_nodal_at_node mem]
    simp
  refine ⟨p, ?_, ?_, polynomialIntegral_pos_of_nonneg weight p_ne ?_⟩
  · simp only [p, natDegree_mul (mul_ne_zero left_ne right_ne) (pow_ne_zero _ q_ne),
      natDegree_mul left_ne right_ne, natDegree_X_sub_C, right_degree, natDegree_pow, q_degree]
    omega
  · simp [Rule.eval, zero]
  · intro x hx
    simp only [p, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le)) (sq_nonneg _)

def endpoints_trapezoid_rule (a b : ℝ) : Rule 2 :=
  ⟨![a, b], ![(b - a) / 2, (b - a) / 2]⟩

def endpoints_simpson_rule (a b : ℝ) : Rule 3 :=
  ⟨![a, Simpson.panelMidpoint a b, b], ![(b - a) / 6, 4 * (b - a) / 6, (b - a) / 6]⟩

private theorem trapezoid_rule_eval (f : ℝ → ℝ) (a b : ℝ) :
    (endpoints_trapezoid_rule a b).eval f = trapezoidal_integral f 1 a b := by
  rw [trapezoidal_integral_one, Rule.eval, Fin.sum_univ_two]
  simp [endpoints_trapezoid_rule]
  ring

private theorem simpson_rule_eval (f : ℝ → ℝ) (a b : ℝ) :
    (endpoints_simpson_rule a b).eval f = Simpson.simpsonPanel f a b := by
  rw [Rule.eval, Fin.sum_univ_three, Simpson.simpsonPanel, Simpson.panelHalfWidth]
  change (b - a) / 6 * f a + 4 * (b - a) / 6 * f (Simpson.panelMidpoint a b) +
    (b - a) / 6 * f b = _
  ring

/-- Math Workspace anchor: h-7d3198c6b092aef3
The actual endpoint trapezoid and Simpson rules attain precision one and three. -/
theorem endpoints_attain_bound {a b : ℝ} (ordered : a < b) :
    ((endpoints_trapezoid_rule a b).Admissible a b ∧
      (endpoints_trapezoid_rule a b).Precision (unitWeight ordered) 1) ∧
    ((endpoints_simpson_rule a b).Admissible a b ∧
      (endpoints_simpson_rule a b).Precision (unitWeight ordered) 3) := by
  have admissible : (endpoints_trapezoid_rule a b).Admissible a b := by
    constructor
    · intro i j equal
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ordered.ne equal) |
        exact False.elim (ordered.ne equal.symm)
    · intro i
      fin_cases i
      · exact ⟨le_rfl, ordered.le⟩
      · exact ⟨ordered.le, le_rfl⟩
  have left_center : a < Simpson.panelMidpoint a b := by
    unfold Simpson.panelMidpoint
    linarith
  have right_center : Simpson.panelMidpoint a b < b := by
    unfold Simpson.panelMidpoint
    linarith
  have increasing : StrictMono (endpoints_simpson_rule a b).nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      first | exact left_center | exact ordered | exact right_center
  have simpson_admissible : (endpoints_simpson_rule a b).Admissible a b := by
    refine ⟨increasing.injective, ?_⟩
    intro i
    exact ⟨increasing.monotone (Fin.zero_le i), increasing.monotone (Fin.le_last i)⟩
  obtain ⟨failure, degree_failure, zero, positive⟩ := Rule.endpoint_obstruction (unitWeight ordered)
    (endpoints_trapezoid_rule a b) (left := 0) (right := 1) rfl rfl
  refine ⟨⟨admissible, ?_⟩, ⟨simpson_admissible, ?_⟩⟩
  · constructor
    · intro p degree
      have expression (t : ℝ) : p.eval t = p.coeff 1 * t + p.coeff 0 := by
        conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
        simp [Finset.sum_range_succ, add_comm]
      have represents : p.eval = fun t => p.coeff 1 * t + p.coeff 0 := funext expression
      rw [trapezoid_rule_eval, polynomialIntegral_unit ordered, represents]
      exact Trapezoidal.trapezoidal_affine_exact _ _ _ _
    · refine ⟨failure, by simpa using degree_failure, ?_⟩
      rw [zero]
      exact ne_of_lt positive
  · obtain ⟨through, failure, degree_failure, fails⟩ := Simpson.simpsonPanel_precision ordered
    refine ⟨?_, failure, degree_failure, ?_⟩
    · intro p degree
      rw [simpson_rule_eval, polynomialIntegral_unit ordered]
      exact through p degree
    · rw [simpson_rule_eval, polynomialIntegral_unit ordered]
      exact fails

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian

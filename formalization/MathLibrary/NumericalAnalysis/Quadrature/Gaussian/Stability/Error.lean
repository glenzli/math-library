import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Legendre.Reference
import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Remainder.General
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Perturbation of fixed samples and convergence on continuous functions -/

open Finset Polynomial
open Set (Icc)
open Filter

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

private theorem abs_weighted_sum_le {n : ℕ} (weights samples : Fin n → ℝ) {bound : ℝ}
    (bounded : ∀ i, |samples i| ≤ bound) :
    |∑ i, weights i * samples i| ≤ (∑ i, |weights i|) * bound := by
  calc
    _ ≤ ∑ i, |weights i * samples i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |weights i| * bound := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bounded i) (abs_nonneg _)
    _ = _ := (sum_mul _ _ _).symm

private theorem gaussian_abs_weights_sum {w : ℝ → ℝ} {a b : ℝ}
    (weight : PositiveWeight w a b) {n : ℕ} (positive : 0 < n) :
    (∑ i, |(gaussianRule weight n).weights i|) = weightedIntegral w a b (fun _ => 1) := by
  simpa only [abs_of_pos (gaussianWeights_positive weight positive _)] using gaussianWeights_sum weight positive

/-- Math Workspace anchor: h-9a56c9f9ddb36292
The actual change in the sample sum is bounded by total mass times the input error. -/
theorem gaussian_sample_perturbation_le {w f : ℝ → ℝ} {a b ε : ℝ}
    (weight : PositiveWeight w a b) {n : ℕ} (positive : 0 < n)
    (δ : Fin n → ℝ) (bounded : ∀ i, |δ i| ≤ ε) :
    |(∑ i, (gaussianRule weight n).weights i * (f ((gaussianRule weight n).nodes i) + δ i)) -
      (gaussianRule weight n).eval f| ≤ weightedIntegral w a b (fun _ => 1) * ε := by
  simp only [Rule.eval, mul_add, sum_add_distrib, add_sub_cancel_left]
  rw [← gaussian_abs_weights_sum weight positive]
  exact abs_weighted_sum_le _ _ bounded

private theorem abs_weightedIntegral_le {w f : ℝ → ℝ} {a b M : ℝ}
    (weight : PositiveWeight w a b) (continuous : ContinuousOn f (Icc a b))
    (bounded : ∀ t ∈ Icc a b, |f t| ≤ M) :
    |weightedIntegral w a b f| ≤ weightedIntegral w a b (fun _ => 1) * M := by
  have constant (c : ℝ) : weightedIntegral w a b (fun _ => c) =
      c * weightedIntegral w a b (fun _ => 1) := by
    simpa only [mul_one] using (weightedIntegral_const_mul (w := w) (a := a) (b := b) (f := fun _ => 1) c)
  have lower := weightedIntegral_mono weight (f := fun _ => -M) continuousOn_const continuous
    (fun t ht => (abs_le.mp (bounded t ht)).1)
  have upper := weightedIntegral_mono weight (g := fun _ => M) continuous continuousOn_const
    (fun t ht => (abs_le.mp (bounded t ht)).2)
  rw [constant, neg_mul, mul_comm M] at lower
  rw [constant, mul_comm M] at upper
  exact abs_le.mpr ⟨lower, upper⟩

private theorem gaussian_approximation_bound {w f : ℝ → ℝ} {a b M : ℝ}
    (weight : PositiveWeight w a b) {n : ℕ} (positive : 0 < n)
    (continuous : ContinuousOn f (Icc a b)) (p : ℝ[X])
    (degree : p.natDegree ≤ 2 * n - 1) (bound : ∀ x ∈ Icc a b, |f x - p.eval x| ≤ M) :
    |weightedIntegral w a b f - (gaussianRule weight n).eval f| ≤
      2 * weightedIntegral w a b (fun _ => 1) * M := by
  let rule := gaussianRule weight n
  let residual := fun x => f x - p.eval x
  let μ := weightedIntegral w a b (fun _ => 1)
  have integral := abs_weightedIntegral_le weight (continuous.sub p.continuousOn) bound
  have discrete : |rule.eval residual| ≤ μ * M := by
    change |∑ i, rule.weights i * residual (rule.nodes i)| ≤ _
    dsimp [μ]
    rw [← gaussian_abs_weights_sum weight positive]
    exact abs_weighted_sum_le _ _ (fun i => bound _ ((gaussianRule_admissible weight n).contained i))
  have subtract : rule.eval residual = rule.eval f - rule.eval p.eval := by
    simp [Rule.eval, residual, mul_sub, sum_sub_distrib]
  have cancel : weightedIntegral w a b residual - rule.eval residual =
      weightedIntegral w a b f - rule.eval f := by
    have exact_polynomial : rule.eval p.eval = weightedIntegral w a b p.eval :=
      (gaussianRule_precision weight positive).1 p degree
    rw [subtract, show residual = (fun x => f x - p.eval x) from rfl,
      weightedIntegral_sub weight continuous p.continuousOn, ← exact_polynomial]
    ring
  rw [← cancel]
  calc
    _ ≤ |weightedIntegral w a b residual| + |rule.eval residual| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (weightedIntegral w a b residual) (rule.eval residual))
    _ ≤ μ * M + μ * M := add_le_add integral discrete
    _ = _ := by dsimp [μ]; ring

/-- Math Workspace anchor: h-9a56c9f9ddb36292
The actual error is at most twice the total mass times the uniform polynomial error. -/
theorem gaussian_approximation_le {w f : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    {n : ℕ} (positive : 0 < n) (continuous : ContinuousOn f (Icc a b))
    (p : ℝ[X]) (degree : p.natDegree ≤ 2 * n - 1) :
    let restriction : C(Icc a b, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_restrict.mp continuous⟩
    |weightedIntegral w a b f - (gaussianRule weight n).eval f| ≤
      2 * weightedIntegral w a b (fun _ => 1) * ‖p.toContinuousMapOn (Icc a b) - restriction‖ := by
  intro restriction
  apply gaussian_approximation_bound weight positive continuous p degree
  intro x hx
  rw [abs_sub_comm]
  exact (p.toContinuousMapOn (Icc a b) - restriction).norm_coe_le_norm ⟨x, hx⟩

/-- Math Workspace anchor: h-261e8ec9f7ccff3c
On the fixed interval every continuous real integrand has convergent Gaussian sums. -/
theorem gaussian_tendsto_of_continuousOn {w f : ℝ → ℝ} {a b : ℝ}
    (weight : PositiveWeight w a b) (continuous : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => (gaussianRule weight n).eval f) atTop (nhds (weightedIntegral w a b f)) := by
  let μ := weightedIntegral w a b (fun _ => 1)
  have mass : 0 < μ := by
    simpa only [μ, polynomialIntegral_apply, eval_one] using
      (polynomialIntegral_pos_of_nonneg weight (p := 1) one_ne_zero (fun _ _ => by simp))
  let restriction : C(Icc a b, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_restrict.mp continuous⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have mass_pos : 0 < 2 * μ := by positivity
  obtain ⟨p, near⟩ := exists_polynomial_near_continuousMap a b restriction (ε / (2 * μ))
    (div_pos hε mass_pos)
  refine ⟨p.natDegree + 1, fun n large => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  calc
    _ ≤ (2 * μ) * ‖p.toContinuousMapOn (Icc a b) - restriction‖ :=
      gaussian_approximation_le weight (by omega) continuous p (by omega)
    _ < (2 * μ) * (ε / (2 * μ)) := mul_lt_mul_of_pos_left near mass_pos
    _ = ε := mul_div_cancel₀ _ mass_pos.ne'

/-- Math Workspace anchor: h-1cbc0ffcc8f0c289
The exact worst-case change is the sum of the absolute weights times the sample bound. -/
theorem Rule.sharp_sample_error {n : ℕ} (rule : Rule n) {ε : ℝ} (nonnegative : 0 ≤ ε) :
    (∀ δ : Fin n → ℝ, (∀ i, |δ i| ≤ ε) →
      |∑ i, rule.weights i * δ i| ≤ (∑ i, |rule.weights i|) * ε) ∧
    ∃ δ : Fin n → ℝ, (∀ i, |δ i| ≤ ε) ∧
      |∑ i, rule.weights i * δ i| = (∑ i, |rule.weights i|) * ε := by
  refine ⟨fun δ bounded => abs_weighted_sum_le _ δ bounded, ?_⟩
  let δ : Fin n → ℝ := fun i => if 0 ≤ rule.weights i then ε else -ε
  have magnitude (i : Fin n) : |δ i| = ε := by
    by_cases h : 0 ≤ rule.weights i <;> simp [δ, h, abs_of_nonneg nonnegative]
  have term (i : Fin n) : rule.weights i * δ i = |rule.weights i| * ε := by
    by_cases h : 0 ≤ rule.weights i
    · simp [δ, h, abs_of_nonneg h]
    · simp [δ, h, abs_of_neg (lt_of_not_ge h)]
  refine ⟨δ, fun i => (magnitude i).le, ?_⟩
  simp only [term, ← sum_mul]
  exact abs_of_nonneg (mul_nonneg (sum_nonneg fun i _ => abs_nonneg (rule.weights i)) nonnegative)

/-- Math Workspace anchor: h-1cbc0ffcc8f0c289
With exact constant integration, negative weights contribute twice their absolute mass. -/
theorem Rule.amplification_of_exact_constant {w : ℝ → ℝ} {a b : ℝ} {n : ℕ} (rule : Rule n)
    (constant : rule.eval (fun _ => 1) = weightedIntegral w a b (fun _ => 1)) :
    (∑ i, |rule.weights i|) = weightedIntegral w a b (fun _ => 1) +
      2 * ∑ i ∈ Finset.univ.filter (fun i => rule.weights i < 0), |rule.weights i| ∧
    weightedIntegral w a b (fun _ => 1) ≤ ∑ i, |rule.weights i| ∧
    ((∑ i, |rule.weights i|) = weightedIntegral w a b (fun _ => 1) ↔
      ∀ i, 0 ≤ rule.weights i) := by
  have mass : ∑ i, rule.weights i = weightedIntegral w a b (fun _ => 1) := by
    simpa only [Rule.eval, mul_one] using constant
  let negative := Finset.univ.filter (fun i => rule.weights i < 0)
  let correction := ∑ i ∈ negative, |rule.weights i|
  have split : (∑ i, |rule.weights i|) = weightedIntegral w a b (fun _ => 1) + 2 * correction := by
    rw [← mass]
    change (∑ i, |rule.weights i|) = (∑ i, rule.weights i) +
      2 * ∑ i ∈ Finset.univ.filter (fun i => rule.weights i < 0), |rule.weights i|
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : rule.weights i < 0
    · rw [if_pos h, abs_of_neg h]
      ring
    · simp [h, abs_of_nonneg (le_of_not_gt h)]
  have nonnegative : 0 ≤ correction := sum_nonneg fun i _ => abs_nonneg (rule.weights i)
  refine ⟨split, by linarith, ?_, ?_⟩
  · intro equality i
    by_contra! hi
    have member : i ∈ negative := Finset.mem_filter.mpr ⟨mem_univ _, hi⟩
    have le : |rule.weights i| ≤ correction :=
      single_le_sum (f := fun j => |rule.weights j|) (fun j _ => abs_nonneg (rule.weights j)) member
    have pos := abs_pos.mpr hi.ne
    linarith
  · intro h
    calc
      _ = ∑ i, rule.weights i := sum_congr rfl (fun i _ => abs_of_nonneg (h i))
      _ = _ := mass

/-- Math Workspace anchor: h-6d6842c2a2e73591
The three prescribed nodes and their unique weights for degree-two exactness. -/
def displacedThree : Rule 3 := ⟨![-1, -1 / 2, 0], ![4 / 3, -8 / 3, 10 / 3]⟩

private theorem displaced_eval (weights : Fin 3 → ℝ) (f : ℝ → ℝ) :
    (Rule.mk displacedThree.nodes weights).eval f =
      weights 0 * f (-1) + weights 1 * f (-1 / 2) + weights 2 * f 0 := by
  rw [Rule.eval, Fin.sum_univ_three]
  rfl

private theorem reference_moments :
    polynomialIntegral legendreWeight 1 = 2 ∧ polynomialIntegral legendreWeight X = 0 ∧
      polynomialIntegral legendreWeight (X ^ 2) = 2 / 3 := by
  have k (j : ℕ) := integral_pow (a := (-1 : ℝ)) (b := 1) (n := j)
  refine ⟨?_, ?_, ?_⟩
  · rw [polynomialIntegral_unit (by norm_num : (-1 : ℝ) < 1)]
    norm_num [intervalIntegral.integral_const]
  · rw [polynomialIntegral_unit (by norm_num : (-1 : ℝ) < 1)]
    simpa only [eval_X, pow_one] using (k 1).trans (by norm_num)
  · rw [polynomialIntegral_unit (by norm_num : (-1 : ℝ) < 1)]
    simpa only [eval_pow, eval_X] using (k 2).trans (by norm_num)

/-- Math Workspace anchor: h-6d6842c2a2e73591
Solving the three moment equations gives exactly the weights in the worked solution. -/
theorem displacedThree_exact_weights (weights : Fin 3 → ℝ) :
    (Rule.mk displacedThree.nodes weights).ExactThrough legendreWeight 2 ↔
      weights = displacedThree.weights := by
  obtain ⟨m₀, m₁, m₂⟩ := reference_moments
  constructor
  · intro exact_rule
    have e₀ := exact_rule (1 : ℝ[X]) (by simp)
    have e₁ := exact_rule X (by simp)
    have e₂ := exact_rule (X ^ 2) (by simp)
    rw [displaced_eval, m₀] at e₀
    rw [displaced_eval, m₁] at e₁
    rw [displaced_eval, m₂] at e₂
    norm_num at e₀ e₁ e₂
    funext i
    fin_cases i
    · change weights 0 = 4 / 3
      linarith
    · change weights 1 = -8 / 3
      linarith
    · change weights 2 = 10 / 3
      linarith
  · rintro rfl
    apply Rule.exact_of_moments
    intro k hk
    rw [displaced_eval]
    interval_cases k
    · simp only [pow_zero, m₀]
      change (4 / 3 : ℝ) * 1 + (-8 / 3) * 1 + (10 / 3) * 1 = 2
      norm_num
    · simp only [pow_one, m₁]
      norm_num [displacedThree]
    · rw [m₂]
      norm_num [displacedThree]

/-- Math Workspace anchor: h-1cbc0ffcc8f0c289
The displaced-node rule has sharp constant `22/3`; the actual three-point Gaussian rule
has sharp constant `2` on the reference interval. -/
theorem displacedThree_vs_gaussian {ε : ℝ} (nonnegative : 0 ≤ ε) :
    ((∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ ε) →
        |∑ i, displacedThree.weights i * δ i| ≤ (22 / 3) * ε) ∧
      ∃ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ ε) ∧
        |∑ i, displacedThree.weights i * δ i| = (22 / 3) * ε) ∧
    ((∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ ε) →
        |∑ i, (gaussianRule legendreWeight 3).weights i * δ i| ≤ 2 * ε) ∧
      ∃ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ ε) ∧
        |∑ i, (gaussianRule legendreWeight 3).weights i * δ i| = 2 * ε) := by
  have displaced : (∑ i, |displacedThree.weights i|) = 22 / 3 := by
    rw [Fin.sum_univ_three]
    change |(4 / 3 : ℝ)| + |(-8 / 3 : ℝ)| + |(10 / 3 : ℝ)| = 22 / 3
    norm_num
  have gaussian : (∑ i, |(gaussianRule legendreWeight 3).weights i|) = 2 := by
    rw [gaussian_abs_weights_sum legendreWeight (by decide)]
    simpa only [polynomialIntegral_apply, eval_one] using reference_moments.1
  exact ⟨displaced ▸ displacedThree.sharp_sample_error nonnegative,
    gaussian ▸ (gaussianRule legendreWeight 3).sharp_sample_error nonnegative⟩

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian

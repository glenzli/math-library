import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

noncomputable section

open scoped BigOperators unitInterval Polynomial Topology
open Filter

namespace MathLibrary.ApproximationTheory

private theorem first_raw_moment (n : ℕ) (x : I) :
    (∑ k : Fin (n + 1), (k : ℝ) * bernstein n k x) = (n : ℝ) * x := by
  have h := congrArg (Polynomial.aeval (x : ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
  simpa only [map_sum, map_nsmul, nsmul_eq_mul, Finset.sum_range, bernstein,
    Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
    Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X] using h

private theorem grid_mean {n : ℕ} (hn : n ≠ 0) (x : I) :
    (∑ k : Fin (n + 1), (bernstein.z k : ℝ) * bernstein n k x) = x := by
  simp only [bernstein.z, div_mul_eq_mul_div, ← Finset.sum_div, first_raw_moment]
  field_simp

/-- Math Workspace anchor: h-c29d414bebe6e433
The centered first moment of the Bernstein weights is zero. -/
theorem centered_first_moment {n : ℕ} (hn : n ≠ 0) (x : I) :
    (∑ k : Fin (n + 1), ((bernstein.z k : ℝ) - x) * bernstein n k x) = 0 := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, bernstein.probability,
    grid_mean hn x, mul_one, sub_self]

/-- Math Workspace anchor: h-c29d414bebe6e433
The centered second moment, expressed with the textbook's subtraction order. -/
theorem centered_second_moment {n : ℕ} (hn : n ≠ 0) (x : I) :
    (∑ k : Fin (n + 1), ((bernstein.z k : ℝ) - x) ^ 2 * bernstein n k x) =
      (x : ℝ) * (1 - x) / n := by
  convert bernstein.variance hn x using 1
  apply Finset.sum_congr rfl
  intro k _
  ring

def identity_map : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

def square_map : C(I, ℝ) := ⟨fun x : I => (x : ℝ) ^ 2, continuous_subtype_val.pow 2⟩

def midpoint : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Math Workspace anchor: h-fdd2e963b175d37d
The linear function is reproduced exactly. -/
theorem bernstein_identity {n : ℕ} (hn : n ≠ 0) (x : I) :
    bernsteinApproximation n identity_map x = x := by
  simpa only [bernsteinApproximation.apply, smul_eq_mul, identity_map,
    ContinuousMap.coe_mk, mul_comm (bernstein n _ x)] using grid_mean hn x

/-- Math Workspace anchor: h-fdd2e963b175d37d
Bernstein approximation of the square, at every interval point. -/
theorem bernstein_square {n : ℕ} (hn : n ≠ 0) (x : I) :
    bernsteinApproximation n square_map x = (x : ℝ) ^ 2 + (x : ℝ) * (1 - x) / n := by
  simp only [bernsteinApproximation.apply, smul_eq_mul, square_map, ContinuousMap.coe_mk]
  calc
    _ = (∑ k : Fin (n + 1), ((bernstein.z k : ℝ) - x) ^ 2 * bernstein n k x) +
        2 * (x : ℝ) * (∑ k : Fin (n + 1), ((bernstein.z k : ℝ) - x) * bernstein n k x) +
        (x : ℝ) ^ 2 * (∑ k : Fin (n + 1), bernstein n k x) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [centered_second_moment hn x, centered_first_moment hn x, bernstein.probability]
      ring

private theorem section_product_le_quarter (x : I) : (x : ℝ) * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]

/-- Math Workspace anchor: h-fdd2e963b175d37d
The exact uniform norm of the square error, attained at the midpoint. -/
theorem bernstein_square_error {n : ℕ} (hn : n ≠ 0) :
    ‖bernsteinApproximation n square_map - square_map‖ = 1 / (4 * (n : ℝ)) ∧
    ‖(bernsteinApproximation n square_map - square_map) midpoint‖ = 1 / (4 * (n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have point (x : I) : ‖(bernsteinApproximation n square_map - square_map) x‖ =
      (x : ℝ) * (1 - x) / n := by
    rw [ContinuousMap.sub_apply, bernstein_square hn x, Real.norm_eq_abs]
    change |(x : ℝ)^2 + (x : ℝ) * (1 - x) / n - (x : ℝ)^2| = _
    rw [add_sub_cancel_left, abs_of_nonneg]
    exact div_nonneg (mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)) hn'.le
  have hm : ‖(bernsteinApproximation n square_map - square_map) midpoint‖ =
      1 / (4 * (n : ℝ)) := by
    rw [point midpoint]
    change (1 / 2 : ℝ) * (1 - 1 / 2) / n = _
    ring
  refine ⟨le_antisymm ?_ ?_, hm⟩
  · apply (ContinuousMap.norm_le_of_nonempty _).mpr
    intro x
    rw [point x, show (1 : ℝ) / (4 * (n : ℝ)) = (1 / 4) / n by ring]
    exact div_le_div_of_nonneg_right (section_product_le_quarter x) hn'.le
  · rw [← hm]
    exact (bernsteinApproximation n square_map - square_map).norm_coe_le_norm midpoint

/-- Math Workspace anchor: h-fdd2e963b175d37d
The one-panel, interior-grid and two-panel midpoint consequences of the formula. -/
theorem bernstein_square_samples :
    (∀ x : I, bernsteinApproximation 1 square_map x = x) ∧
    (∀ {n : ℕ} (k : Fin (n + 1)),
      0 < (k : ℕ) → (k : ℕ) < n →
      square_map (bernstein.z k) < bernsteinApproximation n square_map (bernstein.z k)) ∧
    bernsteinApproximation 2 square_map midpoint = 3 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [bernstein_square (by decide) x]
    push_cast
    ring
  · intro n k hk hk'
    have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hk hk'.le)
    rw [bernstein_square hn]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h₀ : 0 < (bernstein.z k : ℝ) := div_pos (by exact_mod_cast hk) hn'
    have h₁ : (bernstein.z k : ℝ) < 1 := (div_lt_one hn').mpr (by exact_mod_cast hk')
    change (bernstein.z k : ℝ)^2 < _
    exact lt_add_of_pos_right _ (div_pos (mul_pos h₀ (sub_pos.mpr h₁)) hn')
  · rw [bernstein_square (by decide) midpoint]
    norm_num [midpoint]

/-- Math Workspace anchor: h-6ab50ac29e9e2dc1
The actual filtered set of distant Bernstein samples satisfies both tail bounds. -/
theorem bernstein_tail {n : ℕ} (hn : n ≠ 0) (x : I) {δ : ℝ} (hδ : 0 < δ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) =>
      δ ≤ |(bernstein.z k : ℝ) - x|), bernstein n k x) ≤
      (x : ℝ) * (1 - x) / ((n : ℝ) * δ ^ 2) ∧
    (x : ℝ) * (1 - x) / ((n : ℝ) * δ ^ 2) ≤ 1 / (4 * (n : ℝ) * δ ^ 2) := by
  let S := Finset.univ.filter (fun k : Fin (n + 1) => δ ≤ |(bernstein.z k : ℝ) - x|)
  have hδ₂ : 0 < δ ^ 2 := by positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨?_, ?_⟩
  · change ∑ k ∈ S, bernstein n k x ≤ _
    rw [← div_div, le_div_iff₀ hδ₂, ← centered_second_moment hn x, Finset.sum_mul]
    calc
      _ ≤ ∑ k ∈ S, ((bernstein.z k : ℝ) - x)^2 * bernstein n k x := by
        apply Finset.sum_le_sum
        intro k hk
        have h : δ ≤ |(bernstein.z k : ℝ) - x| := (Finset.mem_filter.mp hk).2
        rw [mul_comm (bernstein n k x)]
        apply mul_le_mul_of_nonneg_right _ bernstein_nonneg
        simpa only [sq_abs] using (pow_le_pow_left₀ hδ.le h 2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        mul_nonneg (sq_nonneg _) bernstein_nonneg
  · rw [show (1 : ℝ) / (4 * (n : ℝ) * δ^2) = (1 / 4) / ((n : ℝ) * δ^2) by ring]
    exact div_le_div_of_nonneg_right (section_product_le_quarter x) (mul_nonneg hn'.le hδ₂.le)

/-- The actual polynomial obtained by weighting the Bernstein polynomial basis
by the sample values of the continuous function. -/
def bernstein_poly (n : ℕ) (f : C(I, ℝ)) : ℝ[X] :=
  ∑ k : Fin (n + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ n k

open Polynomial in
private theorem basis_degree_le (n : ℕ) (k : Fin (n + 1)) :
    (bernsteinPolynomial ℝ n k).natDegree ≤ n := by
  have p : ((1 : ℝ[X]) - X).natDegree ≤ 1 :=
    (natDegree_sub_le (1 : ℝ[X]) (X : ℝ[X])).trans (by simp)
  unfold bernsteinPolynomial
  calc
    _ ≤ ((n.choose (k : ℕ) : ℝ[X]) * X ^ (k : ℕ)).natDegree +
        (((1 : ℝ[X]) - X) ^ (n - (k : ℕ))).natDegree := natDegree_mul_le
    _ ≤ (k : ℕ) + (n - (k : ℕ)) := by
      apply add_le_add
      · simpa using (natDegree_mul_le (p := (n.choose (k : ℕ) : ℝ[X]))
          (q := X ^ (k : ℕ)))
      · simpa using natDegree_pow_le_of_le (n - (k : ℕ)) p
    _ = n := Nat.add_sub_of_le k.is_le

private theorem bernstein_poly_degree (n : ℕ) (f : C(I, ℝ)) :
    (bernstein_poly n f).natDegree ≤ n := by
  unfold bernstein_poly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_mul_le).trans (by simpa using basis_degree_le n i)

/-- Math Workspace anchor: h-e204c364373e4bc0
Every displayed Bernstein approximant has the asserted degree and
its restrictions converge in the supremum norm, using Mathlib's standard limit. -/
theorem bernstein_polynomial_uniform (f : C(I, ℝ)) :
    (∀ n, (bernstein_poly n f).natDegree ≤ n ∧
      (bernstein_poly n f).toContinuousMapOn I = bernsteinApproximation n f) ∧
    Tendsto (fun n => ‖(bernstein_poly n f).toContinuousMapOn I - f‖) atTop (𝓝 0) := by
  have restrict (n : ℕ) :
      (bernstein_poly n f).toContinuousMapOn I = bernsteinApproximation n f := by
    ext x
    simp [bernstein_poly, bernsteinApproximation.apply, bernstein,
      Polynomial.toContinuousMapOn, Polynomial.toContinuousMap,
      Polynomial.eval_finset_sum, mul_comm]
  refine ⟨fun n => ⟨bernstein_poly_degree n f, restrict n⟩, ?_⟩
  simp_rw [restrict]
  have hc : Tendsto (fun _ : ℕ => f) atTop (𝓝 f) := tendsto_const_nhds
  simpa using ((bernsteinApproximation_uniform f).sub hc).norm

/-- The finite maximum of the sample differences, not a bound supplied as input. -/
def sample_error (n : ℕ) (f g : C(I, ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) =>
    |f (bernstein.z k) - g (bernstein.z k)|)

private theorem sample_le (n : ℕ) (f g : C(I, ℝ)) (k : Fin (n + 1)) :
    |f (bernstein.z k) - g (bernstein.z k)| ≤ sample_error n f g :=
  Finset.le_sup' (fun i : Fin (n + 1) => |f (bernstein.z i) - g (bernstein.z i)|)
    (Finset.mem_univ k)

private theorem bernstein_diff (n : ℕ) (f g : C(I, ℝ)) (x : I) :
    bernsteinApproximation n f x - bernsteinApproximation n g x =
      ∑ k : Fin (n + 1), bernstein n k x * (f (bernstein.z k) - g (bernstein.z k)) := by
  simp_rw [bernsteinApproximation.apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- Math Workspace anchor: h-f929414ee86fed39
Contraction through the finite maximum and pointwise order from sample order. -/
theorem bernstein_sample_control (n : ℕ) (f g : C(I, ℝ)) :
    ‖bernsteinApproximation n f - bernsteinApproximation n g‖ ≤ sample_error n f g ∧
      sample_error n f g ≤ ‖f - g‖ ∧
      ((∀ k : Fin (n + 1), f (bernstein.z k) ≤ g (bernstein.z k)) →
        ∀ x : I, bernsteinApproximation n f x ≤ bernsteinApproximation n g x) := by
  refine ⟨(ContinuousMap.norm_le_of_nonempty _).mpr ?_, ?_, ?_⟩
  · intro x
    rw [ContinuousMap.sub_apply, bernstein_diff, Real.norm_eq_abs]
    calc
      _ ≤ ∑ k : Fin (n + 1), |bernstein n k x * (f (bernstein.z k) - g (bernstein.z k))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (n + 1), bernstein n k x * sample_error n f g := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg bernstein_nonneg]
        exact mul_le_mul_of_nonneg_left (sample_le n f g k) bernstein_nonneg
      _ = _ := by rw [← Finset.sum_mul, bernstein.probability, one_mul]
  · unfold sample_error
    apply Finset.sup'_le
    intro k _
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      (f - g).norm_coe_le_norm (bernstein.z k)
  · intro h x
    apply sub_nonpos.mp
    rw [bernstein_diff]
    exact Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos bernstein_nonneg (sub_nonpos.mpr (h k))

/-- Math Workspace anchor: h-f929414ee86fed39
The concrete constant functions in the paired solution give equality at one. -/
theorem bernstein_sample_sharp (n : ℕ) :
    sample_error n (ContinuousMap.const I (1 : ℝ)) 0 = 1 ∧
      bernsteinApproximation n (ContinuousMap.const I (1 : ℝ)) = ContinuousMap.const I 1 ∧
      bernsteinApproximation n (0 : C(I, ℝ)) = 0 ∧
      ‖bernsteinApproximation n (ContinuousMap.const I (1 : ℝ)) -
        bernsteinApproximation n (0 : C(I, ℝ))‖ = 1 := by
  have h₁ : bernsteinApproximation n (ContinuousMap.const I (1 : ℝ)) =
      ContinuousMap.const I 1 := by
    ext x
    simp [bernsteinApproximation.apply, smul_eq_mul]
  have h₀ : bernsteinApproximation n (0 : C(I, ℝ)) = 0 := by
    ext x
    simp [bernsteinApproximation.apply]
  refine ⟨by simp [sample_error], h₁, h₀, ?_⟩
  rw [h₁, h₀, sub_zero]
  simp


private theorem weighted_deviation {n : ℕ} (hn : n ≠ 0) (x : I) :
    (∑ k : Fin (n + 1), |(bernstein.z k : ℝ) - x| * bernstein n k x) ≤
      1 / (2 * Real.sqrt n) := by
  let d (k : Fin (n + 1)) := |(bernstein.z k : ℝ) - x|
  let p (k : Fin (n + 1)) := bernstein n k x
  have hp (k : Fin (n + 1)) : 0 ≤ p k := bernstein_nonneg
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
    (s := (Finset.univ : Finset (Fin (n + 1)))) (r := fun k => d k * p k)
    (f := fun k => d k ^ 2 * p k) (g := p)
    (fun k _ => mul_nonneg (sq_nonneg _) (hp k)) (fun k _ => hp k)
    (fun k _ => by ring)
  simp only [d, p, sq_abs, bernstein.probability, centered_second_moment hn x, mul_one] at hcs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hb : (x : ℝ) * (1 - x) / n ≤ (1 / (2 * Real.sqrt n))^2 := by
    calc
      _ ≤ (1 / 4 : ℝ) / n := div_le_div_of_nonneg_right (section_product_le_quarter x) hn'.le
      _ = _ := by rw [div_pow, mul_pow, Real.sq_sqrt hn'.le]; ring
  exact le_of_sq_le_sq (hcs.trans hb) (by positivity)

/-- Math Workspace anchor: h-3d4539e73a140ce6
The exact Lipschitz uniform error rate, including the zero-Lipschitz case. -/
theorem bernstein_lipschitz_rate {n : ℕ} (hn : n ≠ 0) (f : C(I, ℝ)) {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ s t : I, |f s - f t| ≤ L * |(s : ℝ) - t|) :
    ‖bernsteinApproximation n f - f‖ ≤ L / (2 * Real.sqrt n) := by
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro x
  have hdiff :
      bernsteinApproximation n f x - f x =
        ∑ k : Fin (n + 1), (f (bernstein.z k) - f x) * bernstein n k x := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, bernstein.probability,
      mul_one, bernsteinApproximation.apply, smul_eq_mul, mul_comm (bernstein n _ x)]
  rw [ContinuousMap.sub_apply, hdiff, Real.norm_eq_abs]
  calc
    _ ≤ ∑ k : Fin (n + 1), |(f (bernstein.z k) - f x) * bernstein n k x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1), L * (|(bernstein.z k : ℝ) - x| * bernstein n k x) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_of_nonneg bernstein_nonneg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlip _ _) bernstein_nonneg
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (weighted_deviation hn x) hL

end MathLibrary.ApproximationTheory

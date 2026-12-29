import MathLibrary.NumericalAnalysis.Interpolation.Remainder.Error
import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Construction.Rule
import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Hermite.Interpolation
import Mathlib.Topology.Order.IntermediateValue

/-! # Hermite remainder and the Gaussian error for a general positive weight -/

open Finset Polynomial Set
open MathLibrary.NumericalAnalysis.Interpolation

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

private theorem derivative_zero_of_zeros {m : ℕ} {a b : ℝ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    (smooth : ClosedIntervalDerivatives f d (m + 1) a b) (zeros : Finset ℝ)
    (count : zeros.card = m + 1 + 1)
    (inside : ∀ z ∈ zeros, z ∈ Icc a b) (vanishes : ∀ z ∈ zeros, f z = 0) :
    ∃ t ∈ Ioo a b, d (m + 1) t = 0 := by
  let z := zeros.orderEmbOfFin count
  let target := z 0
  let nodes : Fin (m + 1) → ℝ := fun i => z i.succ
  have point_mem (i : Fin (m + 1 + 1)) : z i ∈ zeros := orderEmbOfFin_mem _ count i
  have distinct : Function.Injective nodes := fun i j eq =>
    Fin.succ_injective _ (z.injective eq)
  have off_nodes (i : Fin (m + 1)) : target ≠ nodes i := fun eq =>
    Fin.succ_ne_zero i (z.injective eq).symm
  obtain ⟨t, ht, formula⟩ := lagrange_remainder (p := (0 : ℝ[X])) distinct
    (fun i => inside _ (point_mem i.succ)) smooth (by simp)
    (fun i => by simpa using (vanishes (nodes i) (point_mem i.succ)).symm)
    (inside _ (point_mem 0)) off_nodes
  have hull_mem (x : ℝ) (hx : x ∈ nodes_with_target nodes target) : x ∈ Icc a b := by
    rcases mem_insert.mp hx with rfl | hx
    · exact inside _ (point_mem 0)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact inside _ (point_mem i.succ)
  have product : ∏ i, (target - nodes i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    sub_ne_zero.mpr (off_nodes i)
  have high_zero : d (m + 1) t = 0 := by
    rw [vanishes target (point_mem 0), eval_zero, sub_zero] at formula
    have fraction := (mul_eq_zero.mp formula.symm).resolve_right product
    exact (div_eq_zero_iff.mp fraction).resolve_right (by positivity)
  exact ⟨t, ⟨(hull_mem _ (min'_mem _ _)).1.trans_lt ht.1,
    ht.2.trans_le (hull_mem _ (max'_mem _ _)).2⟩, high_zero⟩

private theorem hermite_repeated_rolle {n : ℕ} (positive : 0 < n)
    {a b x : ℝ} {g : ℕ → ℝ → ℝ} {nodes : Fin n → ℝ}
    (distinct : Function.Injective nodes) (nodes_inside : ∀ i, nodes i ∈ Ioo a b)
    (target_inside : x ∈ Icc a b) (off_nodes : ∀ i, x ≠ nodes i)
    (smooth : ClosedIntervalDerivatives (g 0) g (2 * n) a b)
    (at_target : g 0 x = 0) (at_nodes : ∀ i, g 0 (nodes i) = 0)
    (slope_zeros : ∀ i, g 1 (nodes i) = 0) :
    ∃ t ∈ Ioo a b, g (2 * n) t = 0 := by
  classical
  let original := Finset.univ.image nodes
  have original_count : original.card = n := by
    simp [original, Finset.card_image_of_injective _ distinct]
  let support := insert x original
  have support_count : support.card = n + 1 := by
    change (insert x original).card = n + 1
    rw [card_insert_of_notMem, original_count]
    intro hx
    obtain ⟨i, _, eq⟩ := mem_image.mp hx
    exact off_nodes i eq.symm
  let z := support.orderEmbOfFin support_count
  have properties (i : Fin (n + 1)) : z i ∈ Icc a b ∧ g 0 (z i) = 0 := by
    have member := orderEmbOfFin_mem support support_count i
    change z i ∈ insert x original at member
    rcases mem_insert.mp member with eq | hx
    · rw [eq]
      exact ⟨target_inside, at_target⟩
    · obtain ⟨j, _, eq⟩ := mem_image.mp hx
      rw [← eq]
      exact ⟨Ioo_subset_Icc_self (nodes_inside j), at_nodes j⟩
  have adjacent (i : Fin n) : ∃ t ∈ Ioo (z i.castSucc) (z i.succ), g 1 t = 0 := by
    have left := (properties i.castSucc).1.1
    have right := (properties i.succ).1.2
    apply exists_hasDerivAt_eq_zero (z.strictMono i.castSucc_lt_succ)
      ((smooth.continuous 0 (by omega)).mono (Icc_subset_Icc left right))
      ((properties i.castSucc).2.trans (properties i.succ).2.symm)
    intro t ht
    exact smooth.next 0 (by omega) t ⟨left.trans_lt ht.1, ht.2.trans_le right⟩
  choose r separated root using adjacent
  have increasing : StrictMono r := by
    intro i j hij
    have index : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact Nat.succ_le_of_lt hij
    exact ((separated i).2.trans_le (z.monotone index)).trans (separated j).1
  have new_not_old (i : Fin n) : r i ∉ original := by
    intro hr
    have hi : r i ∈ support := mem_insert_of_mem hr
    obtain ⟨j, hj⟩ : ∃ j, z j = r i := by
      have : r i ∈ Set.range z := by
        rw [range_orderEmbOfFin]
        exact hi
      exact this
    have index : j ≤ i.castSucc ∨ i.succ ≤ j := by
      change j.val ≤ i.val ∨ i.val + 1 ≤ j.val
      omega
    rcases index with index | index
    · have le : r i ≤ z i.castSucc := by
        rw [← hj]
        exact z.monotone index
      exact (not_lt_of_ge le) (separated i).1
    · have le : z i.succ ≤ r i := by
        rw [← hj]
        exact z.monotone index
      exact (not_lt_of_ge le) (separated i).2
  let fresh := Finset.univ.image r
  have disjoint : Disjoint original fresh := by
    refine Finset.disjoint_left.mpr fun t ht hr => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hr
    exact new_not_old i ht
  let zeros := original ∪ fresh
  let m := 2 * n - 2
  have count : zeros.card = m + 1 + 1 := by
    change (original ∪ fresh).card = _
    rw [card_union_of_disjoint disjoint, original_count]
    have : fresh.card = n := by simp [fresh, Finset.card_image_of_injective _ increasing.injective]
    rw [this]
    dsimp [m]
    omega
  have properties' (t : ℝ) (ht : t ∈ zeros) : t ∈ Icc a b ∧ g 1 t = 0 := by
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact ⟨Ioo_subset_Icc_self (nodes_inside i), slope_zeros i⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact ⟨⟨(properties i.castSucc).1.1.trans (separated i).1.le,
        (separated i).2.le.trans (properties i.succ).1.2⟩, root i⟩
  have shifted : ClosedIntervalDerivatives (g 1) (fun k => g (k + 1)) (m + 1) a b :=
    ⟨rfl, fun k hk => smooth.continuous _ (by dsimp [m] at hk; omega),
      fun k hk => smooth.next _ (by dsimp [m] at hk; omega)⟩
  obtain ⟨t, ht, zero⟩ := derivative_zero_of_zeros shifted zeros count
    (fun t ht => (properties' t ht).1) (fun t ht => (properties' t ht).2)
  have order : m + 1 + 1 = 2 * n := by dsimp [m]; omega
  exact ⟨t, ht, order ▸ zero⟩

private theorem iterate_derivative_monic {p : ℝ[X]} {m : ℕ} (monic : p.Monic)
    (degree : p.natDegree = m) : derivative^[m] p = C (m.factorial : ℝ) := by
  have leading : (p - X ^ m).degree < (m : WithBot ℕ) := by
    have pdegree : p.degree = (m : ℕ) := by rw [degree_eq_natDegree monic.ne_zero, degree]
    rw [← pdegree]
    exact degree_sub_lt (by rw [pdegree, degree_X_pow]) monic.ne_zero
      (monic.leadingCoeff.trans (monic_X_pow m).leadingCoeff.symm)
  have removed := iterate_derivative_eq_zero_of_degree_lt leading
  rw [iterate_derivative_sub, sub_eq_zero] at removed
  rw [removed, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self]
  simp

/-- Math Workspace anchor: h-cd2ce1171eaad213
The pointwise Hermite error has the squared nodal polynomial factor. -/
theorem hermite_remainder {n : ℕ} (positive : 0 < n)
    {a b x : ℝ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {nodes : Fin n → ℝ} {p : ℝ[X]}
    (distinct : Function.Injective nodes) (nodes_inside : ∀ i, nodes i ∈ Ioo a b)
    (smooth : ClosedIntervalDerivatives f d (2 * n) a b) (degree : p.natDegree ≤ 2 * n - 1)
    (values : ∀ i, p.eval (nodes i) = f (nodes i))
    (slopes : ∀ i, p.derivative.eval (nodes i) = d 1 (nodes i))
    (inside : x ∈ Icc a b) (off_nodes : ∀ i, x ≠ nodes i) :
    ∃ t ∈ Ioo a b, f x - p.eval x = d (2 * n) t / ((2 * n).factorial : ℝ) *
      (Lagrange.nodal Finset.univ nodes).eval x ^ 2 := by
  let q := Lagrange.nodal Finset.univ nodes
  let s := q ^ 2
  let c := (f x - p.eval x) / s.eval x
  let g := fun k t => d k t - (derivative^[k] p).eval t - c * (derivative^[k] s).eval t
  have q_zeros (i : Fin n) : q.eval (nodes i) = 0 := Lagrange.eval_nodal_at_node (mem_univ i)
  have s_zeros (i : Fin n) : s.eval (nodes i) = 0 := by simp [s, q_zeros]
  have s_slopes (i : Fin n) : s.derivative.eval (nodes i) = 0 := by
    simp [s, derivative_sq, q_zeros]
  have s_ne : s.eval x ≠ 0 := by
    rw [show s = q ^ 2 from rfl, eval_pow]
    exact pow_ne_zero _ (Lagrange.eval_nodal_not_at_node fun i _ => off_nodes i)
  have c_eq : c * s.eval x = f x - p.eval x := div_mul_cancel₀ _ s_ne
  have g_smooth : ClosedIntervalDerivatives (g 0) g (2 * n) a b := by
    refine ⟨rfl, ?_, ?_⟩
    · intro k hk
      exact ((smooth.continuous k hk).sub (derivative^[k] p).continuousOn).sub
        (continuousOn_const.mul (derivative^[k] s).continuousOn)
    · intro k hk t ht
      simpa only [g, Function.iterate_succ_apply'] using
        ((smooth.next k hk t ht).sub ((derivative^[k] p).hasDerivAt t)).sub
          (((derivative^[k] s).hasDerivAt t).const_mul c)
  have target : g 0 x = 0 := by simp [g, smooth.value, c_eq]
  have nodes_zero (i : Fin n) : g 0 (nodes i) = 0 := by
    simp [g, smooth.value, values i, s_zeros i]
  have slopes_zero (i : Fin n) : g 1 (nodes i) = 0 := by
    simp [g, slopes i, s_slopes i]
  obtain ⟨t, ht, high_zero⟩ := hermite_repeated_rolle positive distinct nodes_inside inside
    off_nodes g_smooth target nodes_zero slopes_zero
  have p_high : derivative^[2 * n] p = 0 := iterate_derivative_eq_zero (by omega)
  have s_high : derivative^[2 * n] s = C ((2 * n).factorial : ℝ) := by
    apply iterate_derivative_monic (Lagrange.nodal_monic.pow 2)
    simp [natDegree_pow]
  have equation : d (2 * n) t - c * ((2 * n).factorial : ℝ) = 0 := by
    simpa [g, p_high, s_high] using high_zero
  have c_value : c = d (2 * n) t / ((2 * n).factorial : ℝ) :=
    (eq_div_iff (by positivity)).mpr (sub_eq_zero.mp equation).symm
  refine ⟨t, ht, ?_⟩
  rw [← c_eq, c_value, show s.eval x = q.eval x ^ 2 by rw [show s = q ^ 2 from rfl, eval_pow]]

theorem weightedIntegral_sub {w f g : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    weightedIntegral w a b (fun x => f x - g x) =
      weightedIntegral w a b f - weightedIntegral w a b g := by
  simp only [weightedIntegral, mul_sub]
  exact intervalIntegral.integral_sub (weightedIntegrable weight hf) (weightedIntegrable weight hg)

theorem weightedIntegral_const_mul {w f : ℝ → ℝ} {a b : ℝ} (c : ℝ) :
    weightedIntegral w a b (fun x => c * f x) = c * weightedIntegral w a b f := by
  simp only [weightedIntegral, mul_left_comm (w _) c, intervalIntegral.integral_const_mul]

theorem weightedIntegral_mono {w f g : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (bound : ∀ x ∈ Icc a b, f x ≤ g x) : weightedIntegral w a b f ≤ weightedIntegral w a b g :=
  intervalIntegral.integral_mono_on weight.ordered.le
    (weightedIntegrable weight hf) (weightedIntegrable weight hg)
    (fun x hx => mul_le_mul_of_nonneg_left (bound x hx) (weight.nonnegative hx))

/-- The integral of the squared nodal polynomial is positive even when the weight
vanishes at either endpoint. -/
theorem gaussian_square_integral_pos {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b)
    (n : ℕ) : 0 < polynomialIntegral weight (orthogonalPolynomial weight n ^ 2) :=
  polynomialIntegral_pos_of_nonneg weight (pow_ne_zero _ (orthogonalPolynomial_spec weight n).monic.ne_zero)
    (fun x _ => by rw [eval_pow]; positivity)

/-- Math Workspace anchor: h-2c989b91173c6cc3
Signed Gaussian error for a continuous real weight strictly positive in the interior. -/
theorem gaussian_remainder {w f : ℝ → ℝ} {a b : ℝ} {d : ℕ → ℝ → ℝ}
    (weight : PositiveWeight w a b) {n : ℕ} (positive : 0 < n)
    (smooth : ClosedIntervalDerivatives f d (2 * n) a b) :
    ∃ t ∈ Icc a b, weightedIntegral w a b f - (gaussianRule weight n).eval f =
      d (2 * n) t / ((2 * n).factorial : ℝ) *
        polynomialIntegral weight (orthogonalPolynomial weight n ^ 2) := by
  let nodes := gaussianNodes weight n
  have distinct := (gaussianNodes_increasing weight n).injective
  obtain ⟨p, ⟨degree, values, slopes⟩, _⟩ :=
    existsUnique_hermite_interpolant positive distinct (fun i => f (nodes i)) (fun i => d 1 (nodes i))
  let q := orthogonalPolynomial weight n ^ 2
  let factorial : ℝ := (2 * n).factorial
  have factorial_pos : 0 < factorial := by dsimp [factorial]; positivity
  let error := weightedIntegral w a b f - (gaussianRule weight n).eval f
  let scale := polynomialIntegral weight q / factorial
  have scale_pos : 0 < scale := div_pos (gaussian_square_integral_pos weight n) factorial_pos
  have hcontinuous := smooth.continuous (2 * n) le_rfl
  have nonempty : (Icc a b).Nonempty := nonempty_Icc.mpr weight.ordered.le
  obtain ⟨lo, hlo, lowest⟩ := isCompact_Icc.exists_isMinOn nonempty hcontinuous
  obtain ⟨hi, hhi, highest⟩ := isCompact_Icc.exists_isMaxOn nonempty hcontinuous
  have pointwise (x : ℝ) (hx : x ∈ Icc a b) :
      d (2 * n) lo / factorial * q.eval x ≤ f x - p.eval x ∧
        f x - p.eval x ≤ d (2 * n) hi / factorial * q.eval x := by
    by_cases node : ∃ i, x = nodes i
    · obtain ⟨i, rfl⟩ := node
      have zero : q.eval (nodes i) = 0 := by
        rw [show q = orthogonalPolynomial weight n ^ 2 from rfl, ← gaussianRule_nodal weight n,
          eval_pow]
        change (Lagrange.nodal Finset.univ nodes).eval (nodes i) ^ 2 = 0
        rw [Lagrange.eval_nodal_at_node (mem_univ i)]
        norm_num
      rw [values i, sub_self, zero]
      simp
    · have off_nodes : ∀ i, x ≠ nodes i := fun i eq => node ⟨i, eq⟩
      obtain ⟨t, ht, ht_error⟩ :=
        hermite_remainder positive distinct (gaussianNodes_interior weight)
          smooth degree values slopes hx off_nodes
      change f x - p.eval x = d (2 * n) t / factorial *
        ((gaussianRule weight n).nodal.eval x) ^ 2 at ht_error
      rw [gaussianRule_nodal weight n, ← eval_pow] at ht_error
      have ht' := Ioo_subset_Icc_self ht
      have square : 0 ≤ q.eval x := by simp only [q, eval_pow]; positivity
      rw [ht_error]
      exact ⟨mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (lowest ht') factorial_pos.le) square,
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (highest ht') factorial_pos.le) square⟩
  have f_continuous : ContinuousOn f (Icc a b) := smooth.value ▸ smooth.continuous 0 (by omega)
  have evaluation : (gaussianRule weight n).eval f = polynomialIntegral weight p := by
    calc
      _ = (gaussianRule weight n).eval p.eval := by
        simp only [Rule.eval]
        apply sum_congr rfl
        intro i _
        rw [show (gaussianRule weight n).nodes i = nodes i from rfl, values i]
      _ = _ := (gaussianRule_precision weight positive).1 p degree
  have integrated_error : weightedIntegral w a b (fun x => f x - p.eval x) = error := by
    rw [weightedIntegral_sub weight f_continuous p.continuousOn, ← polynomialIntegral_apply weight, ← evaluation]
  have integral_scale (c : ℝ) :
      weightedIntegral w a b (fun x => c * q.eval x) = c * polynomialIntegral weight q := by
    rw [weightedIntegral_const_mul, polynomialIntegral_apply]
  have lower : d (2 * n) lo * scale ≤ error := by
    have continuous : ContinuousOn (fun x => (d (2 * n) lo / factorial) * q.eval x) (Icc a b) :=
      continuousOn_const.mul q.continuousOn
    have integral := weightedIntegral_mono weight continuous
      (f_continuous.sub p.continuousOn) (fun x hx => (pointwise x hx).1)
    rw [integral_scale, integrated_error] at integral
    calc
      _ = (d (2 * n) lo / factorial) * polynomialIntegral weight q := by dsimp [scale]; ring
      _ ≤ _ := integral
  have upper : error ≤ d (2 * n) hi * scale := by
    have continuous : ContinuousOn (fun x => (d (2 * n) hi / factorial) * q.eval x) (Icc a b) :=
      continuousOn_const.mul q.continuousOn
    have integral := weightedIntegral_mono weight (f_continuous.sub p.continuousOn)
      continuous (fun x hx => (pointwise x hx).2)
    rw [integral_scale, integrated_error] at integral
    calc
      _ ≤ (d (2 * n) hi / factorial) * polynomialIntegral weight q := integral
      _ = _ := by dsimp [scale]; ring
  have between : error / scale ∈ Icc (d (2 * n) lo) (d (2 * n) hi) :=
    ⟨(le_div_iff₀ scale_pos).mpr lower, (div_le_iff₀ scale_pos).mpr upper⟩
  obtain ⟨t, ht, value⟩ := isPreconnected_Icc.intermediate_value hlo hhi hcontinuous between
  refine ⟨t, ht, ?_⟩
  change error = d (2 * n) t / factorial * polynomialIntegral weight q
  calc
    _ = (error / scale) * scale := (div_mul_cancel₀ _ scale_pos.ne').symm
    _ = _ := by rw [← value]; dsimp [scale]; ring

/-- Math Workspace anchor: h-2c989b91173c6cc3
A nonnegative highest derivative gives a signed underestimation. -/
theorem gaussian_remainder_nonnegative {w f : ℝ → ℝ} {a b : ℝ} {d : ℕ → ℝ → ℝ}
    (weight : PositiveWeight w a b) {n : ℕ} (positive : 0 < n)
    (smooth : ClosedIntervalDerivatives f d (2 * n) a b)
    (nonnegative : ∀ t ∈ Icc a b, 0 ≤ d (2 * n) t) :
    (gaussianRule weight n).eval f ≤ weightedIntegral w a b f := by
  obtain ⟨t, ht, error⟩ := gaussian_remainder weight positive smooth
  apply sub_nonneg.mp
  rw [error]
  exact mul_nonneg (div_nonneg (nonnegative t ht) (by positivity))
    (gaussian_square_integral_pos weight n).le

/-- Math Workspace anchor: h-2c989b91173c6cc3
A uniform bound on the highest derivative controls the absolute Gaussian error. -/
theorem gaussian_remainder_abs_le {w f : ℝ → ℝ} {a b M : ℝ} {d : ℕ → ℝ → ℝ}
    (weight : PositiveWeight w a b) {n : ℕ} (positive : 0 < n)
    (smooth : ClosedIntervalDerivatives f d (2 * n) a b)
    (bound : ∀ t ∈ Icc a b, |d (2 * n) t| ≤ M) :
    |weightedIntegral w a b f - (gaussianRule weight n).eval f| ≤
      M * polynomialIntegral weight (orthogonalPolynomial weight n ^ 2) / ((2 * n).factorial : ℝ) := by
  obtain ⟨t, ht, error⟩ := gaussian_remainder weight positive smooth
  have factorial : 0 ≤ (((2 * n).factorial : ℕ) : ℝ) := by positivity
  rw [error, abs_mul, abs_div, abs_of_nonneg factorial,
    abs_of_nonneg (gaussian_square_integral_pos weight n).le, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (bound t ht) factorial)
    (gaussian_square_integral_pos weight n).le

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian

import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Panel.Exactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The signed Simpson remainder on one panel -/

open MeasureTheory Set intervalIntegral
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Simpson

/-- Math Workspace anchor: h-edb3db91989ef618
On the closed interval the four derivative functions are continuous endpoint extensions.
In the interior they are the successive derivatives in the usual two-sided sense. -/
structure C4OnInterval (f d₁ d₂ d₃ d₄ : ℝ → ℝ) (a b : ℝ) : Prop where
  continuous_f : ContinuousOn f (Icc a b)
  continuous_first : ContinuousOn d₁ (Icc a b)
  continuous_second : ContinuousOn d₂ (Icc a b)
  continuous_third : ContinuousOn d₃ (Icc a b)
  continuous_fourth : ContinuousOn d₄ (Icc a b)
  deriv_f : ∀ x ∈ Ioo a b, HasDerivAt f (d₁ x) x
  deriv_first : ∀ x ∈ Ioo a b, HasDerivAt d₁ (d₂ x) x
  deriv_second : ∀ x ∈ Ioo a b, HasDerivAt d₂ (d₃ x) x
  deriv_third : ∀ x ∈ Ioo a b, HasDerivAt d₃ (d₄ x) x

private theorem cauchy_power_ratio {F D : ℝ → ℝ} {h : ℝ} (positive : 0 < h)
    (continuous : ContinuousOn F (Icc 0 h)) (derivative : ∀ x ∈ Ioo 0 h, HasDerivAt F (D x) x)
    (zero : F 0 = 0) {k : ℕ} (exponent : 0 < k) :
    ∃ r ∈ Ioo 0 h, F h / h ^ k = D r / ((k : ℝ) * r ^ (k - 1)) := by
  have power_derivative : ∀ x ∈ Ioo 0 h, HasDerivAt (fun t : ℝ => t ^ k)
      ((k : ℝ) * x ^ (k - 1)) x := by
    intro x _
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).pow k
  obtain ⟨r, inside, slope⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F D positive continuous
    derivative (fun t : ℝ => t ^ k) (fun t : ℝ => (k : ℝ) * t ^ (k - 1))
    (continuous_id.pow k).continuousOn power_derivative
  refine ⟨r, inside, (div_eq_div_iff (pow_ne_zero _ (ne_of_gt positive)) ?_).2 ?_⟩
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt exponent))
      (pow_ne_zero _ (ne_of_gt inside.1))
  · simp only [zero_pow (Nat.ne_of_gt exponent), zero, sub_zero] at slope
    exact slope.symm.trans (mul_comm _ _)

/-- For the reflected sum, the odd derivatives vanish at zero. Iterating Cauchy's mean-value
identity reduces the integration error to its fourth derivative at an interior point. -/
private theorem reflected_remainder {g d₁ d₂ d₃ d₄ : ℝ → ℝ} {h : ℝ} (positive : 0 < h)
    (cont : ContinuousOn g (Icc 0 h)) (cont₁ : ContinuousOn d₁ (Icc 0 h))
    (cont₂ : ContinuousOn d₂ (Icc 0 h)) (cont₃ : ContinuousOn d₃ (Icc 0 h))
    (deriv₀ : ∀ x ∈ Ioo 0 h, HasDerivAt g (d₁ x) x)
    (deriv₁ : ∀ x ∈ Ioo 0 h, HasDerivAt d₁ (d₂ x) x)
    (deriv₂ : ∀ x ∈ Ioo 0 h, HasDerivAt d₂ (d₃ x) x)
    (deriv₃ : ∀ x ∈ Ioo 0 h, HasDerivAt d₃ (d₄ x) x)
    (odd₁ : d₁ 0 = 0) (odd₃ : d₃ 0 = 0) :
    ∃ z ∈ Ioo 0 h, (∫ t in (0 : ℝ)..h, g t) - h / 3 * (g h + 2 * g 0) =
      -h ^ 5 / 180 * d₄ z := by
  let F := fun t : ℝ => (∫ x in (0 : ℝ)..t, g x) - t / 3 * (g t + 2 * g 0)
  let F₁ := fun t : ℝ => 2 / 3 * (g t - g 0) - t / 3 * d₁ t
  let F₂ := fun t : ℝ => (d₁ t - t * d₂ t) / 3
  let F₃ := fun t : ℝ => -(t * d₃ t) / 3
  have interval_integrable : IntervalIntegrable g volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le positive.le]
  have primitive_cont : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, g x) (Icc 0 h) := by
    simpa only [uIcc_of_le positive.le] using
      continuousOn_primitive_interval' interval_integrable left_mem_uIcc
  have continuous_F : ContinuousOn F (Icc 0 h) := primitive_cont.sub
    ((continuousOn_id.div_const 3).mul (cont.add continuousOn_const))
  have continuous_F₁ : ContinuousOn F₁ (Icc 0 h) :=
    (continuousOn_const.mul (cont.sub continuousOn_const)).sub
      ((continuousOn_id.div_const 3).mul cont₁)
  have continuous_F₂ : ContinuousOn F₂ (Icc 0 h) :=
    (cont₁.sub (continuousOn_id.mul cont₂)).div_const 3
  have derivative_F (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt F (F₁ x) x := by
    have continuous_at : ContinuousAt g x :=
      (cont x (Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have measurable : StronglyMeasurableAtFilter g (𝓝 x) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (cont.mono Ioo_subset_Icc_self) x hx
    have subinterval : uIcc 0 x ⊆ uIcc 0 h := by
      rw [uIcc_of_le hx.1.le, uIcc_of_le positive.le]
      exact Icc_subset_Icc le_rfl hx.2.le
    have integral_deriv := integral_hasDerivAt_right
      (interval_integrable.mono_set subinterval) measurable continuous_at
    have product_deriv := ((hasDerivAt_id x).div_const 3).mul
      ((deriv₀ x hx).add_const (2 * g 0))
    convert integral_deriv.sub product_deriv using 1
    simp only [F₁, id_eq]
    ring
  have derivative_F₁ (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt F₁ (F₂ x) x := by
    have first_deriv := ((deriv₀ x hx).sub_const (g 0)).const_mul (2 / 3)
    have second_deriv := ((hasDerivAt_id x).div_const 3).mul (deriv₁ x hx)
    convert first_deriv.sub second_deriv using 1
    simp only [F₂, id_eq]
    ring
  have derivative_F₂ (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt F₂ (F₃ x) x := by
    convert ((deriv₁ x hx).sub ((hasDerivAt_id x).mul (deriv₂ x hx))).div_const 3 using 1
    simp only [F₃, id_eq]
    ring
  have F_zero : F 0 = 0 := by simp [F]
  have F₁_zero : F₁ 0 = 0 := by simp [F₁]
  have F₂_zero : F₂ 0 = 0 := by simp [F₂, odd₁]
  obtain ⟨p, hp, first_ratio⟩ := cauchy_power_ratio positive continuous_F derivative_F F_zero
    (k := 5) (by decide)
  obtain ⟨q, hq, second_ratio⟩ := cauchy_power_ratio hp.1
    (continuous_F₁.mono (Icc_subset_Icc le_rfl hp.2.le))
    (fun x hx => derivative_F₁ x ⟨hx.1, hx.2.trans hp.2⟩) F₁_zero (k := 4) (by decide)
  obtain ⟨r, hr, third_ratio⟩ := cauchy_power_ratio hq.1
    (continuous_F₂.mono (Icc_subset_Icc le_rfl (hq.2.trans hp.2).le))
    (fun x hx => derivative_F₂ x ⟨hx.1, hx.2.trans (hq.2.trans hp.2)⟩) F₂_zero
    (k := 3) (by decide)
  have r_lt : r < h := hr.2.trans (hq.2.trans hp.2)
  obtain ⟨z, hz, slope⟩ := exists_hasDerivAt_eq_slope d₃ d₄ hr.1
    (cont₃.mono (Icc_subset_Icc le_rfl r_lt.le))
    (fun x hx => deriv₃ x ⟨hx.1, hx.2.trans r_lt⟩)
  rw [odd₃, sub_zero, sub_zero] at slope
  norm_num at first_ratio second_ratio third_ratio
  have error_ratio : F h / h ^ 5 = -d₄ z / 180 := calc
    F h / h ^ 5 = F₁ p / (5 * p ^ 4) := first_ratio
    _ = (F₁ p / p ^ 4) / 5 := by rw [div_mul_eq_div_div_swap]
    _ = (F₂ q / (4 * q ^ 3)) / 5 := by rw [second_ratio]
    _ = (F₂ q / q ^ 3) / 4 / 5 := by rw [div_mul_eq_div_div_swap]
    _ = F₃ r / (3 * r ^ 2) / 4 / 5 := by rw [third_ratio]
    _ = -(d₃ r / r) / 180 := by
      dsimp only [F₃]
      field_simp [ne_of_gt hr.1]
      ring
    _ = -d₄ z / 180 := by rw [slope]
  refine ⟨z, ⟨hz.1, hz.2.trans r_lt⟩, ?_⟩
  change F h = _
  calc
    F h = (F h / h ^ 5) * h ^ 5 := (div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt positive))).symm
    _ = -h ^ 5 / 180 * d₄ z := by rw [error_ratio]; ring

private theorem reflected_continuous {g : ℝ → ℝ} {a b c h : ℝ} (s : ℝ)
    (continuous : ContinuousOn g (Icc a b))
    (plus : MapsTo (fun t => c + t) (Icc 0 h) (Icc a b))
    (minus : MapsTo (fun t => c - t) (Icc 0 h) (Icc a b)) :
    ContinuousOn (fun t => g (c + t) + s * g (c - t)) (Icc 0 h) :=
  (continuous.comp (continuousOn_const.add continuousOn_id) plus).add
    (continuousOn_const.mul (continuous.comp (continuousOn_const.sub continuousOn_id) minus))

private theorem reflected_derivative {g d : ℝ → ℝ} {a b c x : ℝ} (s : ℝ)
    (derivative : ∀ t ∈ Ioo a b, HasDerivAt g (d t) t)
    (plus : c + x ∈ Ioo a b) (minus : c - x ∈ Ioo a b) :
    HasDerivAt (fun t => g (c + t) + s * g (c - t)) (d (c + x) + (-s) * d (c - x)) x := by
  have to_right := (derivative (c + x) plus).comp x ((hasDerivAt_id x).const_add c)
  have to_left := (derivative (c - x) minus).comp x ((hasDerivAt_id x).const_sub c)
  convert to_right.add (to_left.const_mul s) using 1
  ring

/-- Math Workspace anchor: h-edb3db91989ef618
The integral minus the panel value equals both textbook forms at the same interior point. -/
theorem simpsonPanel_remainder {f d₁ d₂ d₃ d₄ : ℝ → ℝ} {a b : ℝ} (ordered : a < b)
    (smooth : C4OnInterval f d₁ d₂ d₃ d₄ a b) :
    ∃ ξ ∈ Ioo a b, simpsonError f a b = -(panelHalfWidth a b) ^ 5 / 90 * d₄ ξ ∧
      simpsonError f a b = -(b - a) ^ 5 / 2880 * d₄ ξ := by
  let c := panelMidpoint a b
  let h := panelHalfWidth a b
  have positive : 0 < h := by unfold h panelHalfWidth; linarith
  have c_minus : c - h = a := by unfold c h panelHalfWidth panelMidpoint; ring
  have c_plus : c + h = b := by unfold c h panelHalfWidth panelMidpoint; ring
  have center_left : a < c := by linarith
  have center_right : c < b := by linarith
  have plus : MapsTo (fun t => c + t) (Icc 0 h) (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have minus : MapsTo (fun t => c - t) (Icc 0 h) (Icc a b) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have plus_inside (t : ℝ) (ht : t ∈ Ioo 0 h) : c + t ∈ Ioo a b :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have minus_inside (t : ℝ) (ht : t ∈ Ioo 0 h) : c - t ∈ Ioo a b :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let g := fun t => f (c + t) + f (c - t)
  let g₁ := fun t => d₁ (c + t) - d₁ (c - t)
  let g₂ := fun t => d₂ (c + t) + d₂ (c - t)
  let g₃ := fun t => d₃ (c + t) - d₃ (c - t)
  let g₄ := fun t => d₄ (c + t) + d₄ (c - t)
  have cont : ContinuousOn g (Icc 0 h) := by
    simpa only [g, one_mul] using reflected_continuous 1 smooth.continuous_f plus minus
  have cont₁ : ContinuousOn g₁ (Icc 0 h) := by
    simpa only [g₁, neg_one_mul, sub_eq_add_neg] using
      reflected_continuous (-1) smooth.continuous_first plus minus
  have cont₂ : ContinuousOn g₂ (Icc 0 h) := by
    simpa only [g₂, one_mul] using reflected_continuous 1 smooth.continuous_second plus minus
  have cont₃ : ContinuousOn g₃ (Icc 0 h) := by
    simpa only [g₃, neg_one_mul, sub_eq_add_neg] using
      reflected_continuous (-1) smooth.continuous_third plus minus
  have dg₀ (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt g (g₁ x) x := by
    simpa only [g, g₁, one_mul, neg_one_mul, sub_eq_add_neg] using
      reflected_derivative 1 smooth.deriv_f (plus_inside x hx) (minus_inside x hx)
  have dg₁ (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt g₁ (g₂ x) x := by
    simpa only [g₁, g₂, one_mul, neg_one_mul, neg_neg, sub_eq_add_neg] using
      reflected_derivative (-1) smooth.deriv_first (plus_inside x hx) (minus_inside x hx)
  have dg₂ (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt g₂ (g₃ x) x := by
    simpa only [g₂, g₃, one_mul, neg_one_mul, sub_eq_add_neg] using
      reflected_derivative 1 smooth.deriv_second (plus_inside x hx) (minus_inside x hx)
  have dg₃ (x : ℝ) (hx : x ∈ Ioo 0 h) : HasDerivAt g₃ (g₄ x) x := by
    simpa only [g₃, g₄, one_mul, neg_one_mul, neg_neg, sub_eq_add_neg] using
      reflected_derivative (-1) smooth.deriv_third (plus_inside x hx) (minus_inside x hx)
  obtain ⟨z, hz, remainder⟩ := reflected_remainder positive cont cont₁ cont₂ cont₃
    dg₀ dg₁ dg₂ dg₃ (by simp [g₁]) (by simp [g₃])
  have reflected_integral : (∫ t in (0 : ℝ)..h, g t) = ∫ x in a..b, f x := by
    have right_continuous : ContinuousOn (fun t => f (c + t)) (Icc 0 h) :=
      smooth.continuous_f.comp (continuousOn_const.add continuousOn_id) plus
    have left_continuous : ContinuousOn (fun t => f (c - t)) (Icc 0 h) :=
      smooth.continuous_f.comp (continuousOn_const.sub continuousOn_id) minus
    have right_integrable : IntervalIntegrable (fun t => f (c + t)) volume 0 h := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le positive.le]
    have left_integrable : IntervalIntegrable (fun t => f (c - t)) volume 0 h := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le positive.le]
    simp only [g, integral_add right_integrable left_integrable, integral_comp_add_left,
      integral_comp_sub_left, c_plus, c_minus, add_zero, sub_zero]
    rw [add_comm]
    apply integral_add_adjacent_intervals
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le center_left.le]
      exact smooth.continuous_f.mono (Icc_subset_Icc le_rfl center_right.le)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le center_right.le]
      exact smooth.continuous_f.mono (Icc_subset_Icc center_left.le le_rfl)
  have reflected_value : h / 3 * (g h + 2 * g 0) = simpsonPanel f a b := by
    simp only [g, c_plus, c_minus, add_zero, sub_zero, simpsonPanel]
    change h / 3 * (f b + f a + 2 * (f c + f c)) = h / 3 * (f a + 4 * f c + f b)
    ring
  have intermediate_on : ContinuousOn d₄ (uIcc (c - z) (c + z)) := by
    rw [uIcc_of_le (by linarith [hz.1])]
    exact smooth.continuous_fourth.mono (Icc_subset_Icc
      (minus_inside z hz).1.le (plus_inside z hz).2.le)
  let average := (d₄ (c - z) + d₄ (c + z)) / 2
  have average_between : average ∈ uIcc (d₄ (c - z)) (d₄ (c + z)) := by
    rcases le_total (d₄ (c - z)) (d₄ (c + z)) with lower | upper
    · rw [uIcc_of_le lower]
      exact ⟨by dsimp [average]; linarith, by dsimp [average]; linarith⟩
    · rw [uIcc_of_ge upper]
      exact ⟨by dsimp [average]; linarith, by dsimp [average]; linarith⟩
  obtain ⟨ξ, hξ, avg⟩ := intermediate_value_uIcc intermediate_on average_between
  rw [uIcc_of_le (by linarith [hz.1])] at hξ
  refine ⟨ξ, ⟨(minus_inside z hz).1.trans_le hξ.1, hξ.2.trans_lt (plus_inside z hz).2⟩, ?_⟩
  have value : simpsonError f a b = -h ^ 5 / 90 * d₄ ξ := calc
    simpsonError f a b = (∫ t in (0 : ℝ)..h, g t) - h / 3 * (g h + 2 * g 0) := by
      rw [reflected_integral, reflected_value, simpsonError]
    _ = -h ^ 5 / 180 * g₄ z := remainder
    _ = -h ^ 5 / 90 * d₄ ξ := by rw [avg]; dsimp only [g₄, average]; ring
  refine ⟨value, ?_⟩
  rw [value]
  dsimp only [h, panelHalfWidth]
  ring

end MathLibrary.NumericalAnalysis.Quadrature.Simpson

import MathLibrary.StochasticControl.BeliefKernel
import MathLibrary.StochasticControl.SpanBellman
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Hilbert distance and shared-observation invariance for positive finite filters. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (distribution_eq_of_weights lower_value span span_add_le
  span_eq_of_differences span_le_iff_pairwise span_nonneg span_sub_comm coordinate_diff_le_span)
open Discounted (mean_mono)

noncomputable section

universe u v w
variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Fintype O]

/-- Math Workspace anchor: h-5c2e47ebce05772c

The original joint kernel multiplies transition and next-state likelihood probabilities. -/
def productObservationKernel (P : A → S → Distribution S) (G : A → S → Distribution O) :
    Kernel S A O :=
  fun x a =>
    { weight q := (P a x).weight q.1 * (G a q.1).weight q.2
      nonneg q := mul_nonneg ((P a x).nonneg q.1) ((G a q.1).nonneg q.2)
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, Distribution.sum_eq_one, mul_one] }

/-- Math Workspace anchor: h-5c2e47ebce05772c

The predicted state mass is the actual transition average of the starting probability law. -/
theorem productObservationKernel_prediction (P : A → S → Distribution S) (G : A → S → Distribution O)
    (b : Distribution S) (a : A) (y : S) :
    (prediction (productObservationKernel P G) b a).weight y = b.mean (fun x => (P a x).weight y) := by
  change b.mean (fun x => (stateRow (productObservationKernel P G) x a).weight y) = _
  congr 1
  funext x
  change (∑ o, (P a x).weight y * (G a y).weight o) = _
  rw [← Finset.mul_sum, Distribution.sum_eq_one, mul_one]

/-- Math Workspace anchor: h-5c2e47ebce05772c

The joint prediction factorizes into the predicted coordinate and the original observation likelihood. -/
theorem productObservationKernel_nextMass (P : A → S → Distribution S) (G : A → S → Distribution O)
    (b : Distribution S) (a : A) (y : S) (o : O) :
    nextMass (productObservationKernel P G) b a y o =
      (prediction (productObservationKernel P G) b a).weight y * (G a y).weight o := by
  rw [productObservationKernel_prediction]
  unfold nextMass Distribution.mean
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm

/-- Math Workspace anchor: h-5c2e47ebce05772c

Every predicted coordinate lies between the stated transition probability bounds. -/
theorem productObservationKernel_prediction_bounds
    (P : A → S → Distribution S) (G : A → S → Distribution O) (b : Distribution S) (a : A)
    {lo hi : ℝ} (hrows : ∀ x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi) (y : S) :
    lo ≤ (prediction (productObservationKernel P G) b a).weight y ∧
      (prediction (productObservationKernel P G) b a).weight y ≤ hi := by
  rw [productObservationKernel_prediction]
  exact ⟨by simpa only [Distribution.mean_const] using
    mean_mono b (f := fun _ => lo) (g := fun x => (P a x).weight y) (fun x => (hrows x y).1),
    by simpa only [Distribution.mean_const] using
      mean_mono b (f := fun x => (P a x).weight y) (g := fun _ => hi) (fun x => (hrows x y).2)⟩

variable [Nonempty S]

/-- Math Workspace anchor: h-5c2e47ebce05772c

Every specified strictly positive observation has positive probability after one step. -/
theorem productObservationKernel_observationMass_pos
    (P : A → S → Distribution S) (G : A → S → Distribution O) (b : Distribution S)
    (a : A) (o : O) {lo hi : ℝ} (hlo : 0 < lo)
    (hrows : ∀ x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ y, 0 < (G a y).weight o) :
    0 < observationMass (productObservationKernel P G) b a o := by
  unfold observationMass
  refine Finset.sum_pos (fun y _ => ?_) Finset.univ_nonempty
  rw [productObservationKernel_nextMass]
  exact mul_pos (hlo.trans_le (productObservationKernel_prediction_bounds P G b a hrows y).1) (hobs y)

/-- Math Workspace anchor: h-5c2e47ebce05772c

The original prediction-likelihood formula gives a strictly positive posterior for every initial probability vector. -/
theorem productObservationKernel_posterior_formula
    (P : A → S → Distribution S) (G : A → S → Distribution O) (fallback b : Distribution S)
    (a : A) (o : O) {lo hi : ℝ} (hlo : 0 < lo)
    (hrows : ∀ x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ y, 0 < (G a y).weight o) (y : S) :
    let K := productObservationKernel P G
    (posterior K fallback b a o).weight y =
      ((prediction K b a).weight y * (G a y).weight o) /
        (∑ z, (prediction K b a).weight z * (G a z).weight o) ∧
      0 < (posterior K fallback b a o).weight y := by
  dsimp only
  have hop := productObservationKernel_observationMass_pos P G b a o hlo hrows hobs
  rw [posterior_weight_of_pos _ fallback b a o hop, productObservationKernel_nextMass]
  refine ⟨?_, div_pos (mul_pos
    (hlo.trans_le (productObservationKernel_prediction_bounds P G b a hrows y).1) (hobs y)) hop⟩
  unfold observationMass
  simp only [productObservationKernel_nextMass]

/-- Math Workspace anchor: h-8d3ec586914f395a

Hilbert distance is the span of coordinatewise log ratios. -/
def hilbertDistance (f g : S → ℝ) : ℝ := span fun x => Real.log (f x / g x)

/-- Math Workspace anchor: h-8d3ec586914f395a

The span of the log ratios is nonnegative. -/
theorem hilbertDistance_nonneg (f g : S → ℝ) : 0 ≤ hilbertDistance f g := span_nonneg _

omit [Fintype S] [Nonempty S] in
private theorem logRatio_eq_sub {f g : S → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    (fun x => Real.log (f x / g x)) = (fun x => Real.log (f x)) - (fun x => Real.log (g x)) := by
  funext x
  exact Real.log_div (hf x).ne' (hg x).ne'

/-- Math Workspace anchor: h-8d3ec586914f395a

Reversing the two positive vectors preserves the log-ratio span. -/
theorem hilbertDistance_comm {f g : S → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    hilbertDistance f g = hilbertDistance g f := by
  simp only [hilbertDistance, logRatio_eq_sub hf hg, logRatio_eq_sub hg hf, span_sub_comm]

/-- Math Workspace anchor: h-8d3ec586914f395a

The triangle inequality follows from adding log ratios. -/
theorem hilbertDistance_triangle {f g h : S → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) (hh : ∀ x, 0 < h x) :
    hilbertDistance f h ≤ hilbertDistance f g + hilbertDistance g h := by
  simp only [hilbertDistance, logRatio_eq_sub hf hh, logRatio_eq_sub hf hg, logRatio_eq_sub hg hh]
  let F := fun x => Real.log (f x)
  let G := fun x => Real.log (g x)
  let H := fun x => Real.log (h x)
  change span (F - H) ≤ span (F - G) + span (G - H)
  rw [show F - H = (F - G) + (G - H) by funext x; simp only [Pi.sub_apply, Pi.add_apply]; ring]
  exact span_add_le _ _

/-- Math Workspace anchor: h-8d3ec586914f395a

On positive probability distributions, zero Hilbert distance is equivalent to equality. -/
theorem hilbertDistance_eq_zero_iff (p q : Distribution S)
    (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x) :
    hilbertDistance p.weight q.weight = 0 ↔ p = q := by
  constructor
  · intro hh
    let z := Classical.arbitrary S
    let f (x : S) := Real.log (p.weight x / q.weight x)
    have hratio (x : S) : p.weight x / q.weight x = p.weight z / q.weight z := by
      have hx := coordinate_diff_le_span f x z
      have hz := coordinate_diff_le_span f z x
      change span f = 0 at hh
      have he : f x = f z := by linarith only [hx, hz, hh]
      have hex := congrArg Real.exp he
      change Real.exp (Real.log (p.weight x / q.weight x)) = Real.exp (Real.log (p.weight z / q.weight z)) at hex
      simpa only [Real.exp_log (div_pos (hp _) (hq _))] using hex
    let c := p.weight z / q.weight z
    have hcoord (x : S) : p.weight x = c * q.weight x := (div_eq_iff (hq x).ne').mp (hratio x)
    have hsum : (∑ x, p.weight x) = ∑ x, c * q.weight x := Finset.sum_congr rfl fun x _ => hcoord x
    rw [p.sum_eq_one, ← Finset.mul_sum, q.sum_eq_one, mul_one] at hsum
    exact distribution_eq_of_weights fun x => (hcoord x).trans (by rw [← hsum, one_mul])
  · rintro rfl
    unfold hilbertDistance
    simp only [div_self (hp _).ne', Real.log_one]
    apply le_antisymm _ (span_nonneg _)
    apply span_le_iff_pairwise.mpr
    intro _ _
    norm_num

/-- Math Workspace anchor: h-8d3ec586914f395a

Multiplying both vectors by the same positive coordinate likelihood preserves distance. -/
theorem hilbertDistance_common_likelihood {f g l : S → ℝ} (hl : ∀ x, 0 < l x) :
    hilbertDistance (fun x => f x * l x) (fun x => g x * l x) = hilbertDistance f g := by
  unfold hilbertDistance
  congr 1
  funext x
  rw [mul_div_mul_right _ _ (hl x).ne']

/-- Math Workspace anchor: h-8d3ec586914f395a

Individually normalizing either vector preserves the Hilbert distance. -/
theorem hilbertDistance_scale {f g : S → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hilbertDistance (fun x => a * f x) (fun x => b * g x) = hilbertDistance f g := by
  apply span_eq_of_differences
  intro x y
  have h (z : S) : Real.log ((a * f z) / (b * g z)) = Real.log (f z / g z) + (Real.log a - Real.log b) := by
    rw [Real.log_div (mul_pos ha (hf z)).ne' (mul_pos hb (hg z)).ne',
      Real.log_mul ha.ne' (hf z).ne', Real.log_mul hb.ne' (hg z).ne',
      Real.log_div (hf z).ne' (hg z).ne']
    ring
  rw [h, h]
  ring

/-- Math Workspace anchor: h-8d3ec586914f395a

The actual common-observation posterior has exactly the Hilbert distance of the two predictions. -/
theorem productObservationKernel_posteriorHilbert_eq_prediction
    (P : A → S → Distribution S) (G : A → S → Distribution O) (fallback p q : Distribution S)
    (a : A) (o : O) {lo hi : ℝ} (hlo : 0 < lo)
    (hrows : ∀ x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ y, 0 < (G a y).weight o) :
    let K := productObservationKernel P G
    hilbertDistance (posterior K fallback p a o).weight (posterior K fallback q a o).weight =
      hilbertDistance (prediction K p a).weight (prediction K q a).weight := by
  let K := productObservationKernel P G
  let hp (x : S) := (prediction K p a).weight x
  let hq (x : S) := (prediction K q a).weight x
  let l (x : S) := (G a x).weight o
  let cp := (observationMass K p a o)⁻¹
  let cq := (observationMass K q a o)⁻¹
  have hcp : 0 < cp := inv_pos.mpr (productObservationKernel_observationMass_pos P G p a o hlo hrows hobs)
  have hcq : 0 < cq := inv_pos.mpr (productObservationKernel_observationMass_pos P G q a o hlo hrows hobs)
  have hwp (x : S) : 0 < hp x * l x :=
    mul_pos (hlo.trans_le (productObservationKernel_prediction_bounds P G p a hrows x).1) (hobs x)
  have hwq (x : S) : 0 < hq x * l x :=
    mul_pos (hlo.trans_le (productObservationKernel_prediction_bounds P G q a hrows x).1) (hobs x)
  have he (b : Distribution S) :
      (posterior K fallback b a o).weight =
        fun x => (observationMass K b a o)⁻¹ * ((prediction K b a).weight x * l x) := by
    funext x
    rw [posterior_weight_of_pos _ fallback b a o
      (productObservationKernel_observationMass_pos P G b a o hlo hrows hobs), productObservationKernel_nextMass,
      div_eq_mul_inv, mul_comm]
  change hilbertDistance (posterior K fallback p a o).weight (posterior K fallback q a o).weight =
    hilbertDistance hp hq
  rw [he p, he q]
  exact (hilbertDistance_scale hwp hwq hcp hcq).trans (hilbertDistance_common_likelihood hobs)

end

end MathLibrary.StochasticControl.PartialObservation

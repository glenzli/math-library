import MathLibrary.StochasticControl.SpanBellman
import Mathlib.Topology.MetricSpace.Contracting

/-! Relative value iteration, normalized Bellman solutions, and residual error bounds. -/

open Filter Function
open scoped NNReal Topology

namespace MathLibrary.StochasticControl.AverageCost

universe u v

noncomputable section

variable {S : Type u} [Fintype S] [Nonempty S]
variable {m : Stage.{u, v} S} {ν : Distribution S} {ε : ℝ}

theorem dist_eq_sup_norm_sub (f g : S → ℝ) : dist f g = Discounted.sup_norm (f - g) := by
  apply le_antisymm
  · apply (dist_pi_le_iff (Discounted.sup_norm_nonneg _)).2
    intro x
    exact Discounted.abs_le_sup_norm (f - g) x
  · apply Discounted.sup_norm_le
    intro x
    exact (dist_pi_le_iff (f := f) (g := g) (r := dist f g) dist_nonneg).1 le_rfl x

theorem relative_iterate_span_le (hm : CommonMinorization m ν ε) (z : S) (f g : S → ℝ) (k : ℕ) :
    span ((relative_bellman m z)^[k] f - (relative_bellman m z)^[k] g) ≤
      (1 - ε) ^ k * span (f - g) := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [iterate_succ_apply']
      calc
        _ ≤ (1 - ε) * span ((relative_bellman m z)^[k] f - (relative_bellman m z)^[k] g) :=
          relative_bellman_contraction hm z _ _
        _ ≤ (1 - ε) * ((1 - ε) ^ k * span (f - g)) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hm.le_one)
        _ = _ := by rw [pow_succ]; ring

private theorem normalized_eq_of_span_le_zero {f g : S → ℝ} {z : S}
    (hf : f z = 0) (hg : g z = 0) (hfg : span (f - g) ≤ 0) : f = g := by
  have he : (f - g) z = 0 := by simp [hf, hg]
  apply dist_eq_zero.mp
  exact le_antisymm (by rw [dist_eq_sup_norm_sub]; exact (sup_norm_le_span_at_zero he).trans hfg) dist_nonneg

private theorem normalized_fixed_point_exists (hm : CommonMinorization m ν ε) (z : S) :
    ∃ h : S → ℝ, h z = 0 ∧ relative_bellman m z h = h := by
  let E := {v : S → ℝ // v z = 0}
  have hc : IsClosed {v : S → ℝ | v z = 0} := isClosed_eq (continuous_apply z) continuous_const
  letI : CompleteSpace E := hc.isComplete.completeSpace_coe
  letI : Nonempty E := ⟨⟨fun _ => 0, rfl⟩⟩
  let F (v : E) : E := ⟨relative_bellman m z v.1, relative_bellman_at m z v.1⟩
  have hF (n : ℕ) (p : E) : ((F^[n]) p).1 = (relative_bellman m z)^[n] p.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        change relative_bellman m z ((F^[n]) p).1 = _
        rw [ih]
  have hε₀ : 0 ≤ 1 - ε := sub_nonneg.mpr hm.le_one
  have hε₁ : 1 - ε < 1 := sub_lt_self _ hm.pos
  have ht : Tendsto (fun k : ℕ => 2 * (1 - ε) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hε₀ hε₁).const_mul 2
  obtain ⟨k, hk⟩ := (ht.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  let K : ℝ≥0 := ⟨2 * (1 - ε) ^ k, mul_nonneg (by norm_num) (pow_nonneg hε₀ _)⟩
  have hK : ContractingWith K (F^[k]) := by
    refine ⟨NNReal.coe_lt_one.1 hk, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    let a := (F^[k]) p
    let b := (F^[k]) q
    have hz : (a.1 - b.1) z = 0 := by simp only [Pi.sub_apply, a.2, b.2, sub_self]
    change dist a.1 b.1 ≤ (K : ℝ) * dist p.1 q.1
    rw [dist_eq_sup_norm_sub, dist_eq_sup_norm_sub]
    calc
      _ ≤ span (a.1 - b.1) := sup_norm_le_span_at_zero hz
      _ ≤ (1 - ε) ^ k * span (p.1 - q.1) := by
        change span (((F^[k]) p).1 - ((F^[k]) q).1) ≤ _
        rw [hF, hF]
        exact relative_iterate_span_le hm z p.1 q.1 k
      _ ≤ (1 - ε) ^ k * (2 * Discounted.sup_norm (p.1 - q.1)) :=
        mul_le_mul_of_nonneg_left (span_le_twice_sup_norm _) (pow_nonneg hε₀ _)
      _ = _ := by change _ = (2 * (1 - ε) ^ k) * _; ring
  let h : E := hK.fixedPoint (F^[k])
  have hh : F h = h := ContractingWith.isFixedPt_fixedPoint_iterate hK
  exact ⟨h.1, h.2, congrArg (fun p : E => p.1) hh⟩

omit [Nonempty S] in
theorem relative_fixed_solves {z : S} {h : S → ℝ} (hh : relative_bellman m z h = h) :
    AverageSolution m (average_bellman m h z) h := by
  intro x
  have hx := congrFun hh x
  change average_bellman m h x - average_bellman m h z = h x at hx
  linarith only [hx]

omit [Nonempty S] in
theorem normalized_solution_is_fixed {z : S} {g : ℝ} {h : S → ℝ}
    (hz : h z = 0) (hh : AverageSolution m g h) :
    relative_bellman m z h = h ∧ g = average_bellman m h z := by
  have hg : g = average_bellman m h z := by simpa only [hz, add_zero] using hh z
  refine ⟨funext fun x => ?_, hg⟩
  change average_bellman m h x - average_bellman m h z = h x
  rw [← hh x, ← hg, add_sub_cancel_left]

/-- Math Workspace anchor: h-45e4f43a5ee709ae

The normalized Bellman solution exists and is unique, and its Bellman value at the reference
state gives the scalar gain. -/
theorem normalized_average_solution (hm : CommonMinorization m ν ε) (z : S) :
    ∃! h : S → ℝ, h z = 0 ∧ AverageSolution m (average_bellman m h z) h := by
  obtain ⟨h, hz, hh⟩ := normalized_fixed_point_exists hm z
  refine ⟨h, ⟨hz, relative_fixed_solves hh⟩, ?_⟩
  rintro f ⟨hfz, hf⟩
  have hfix := (normalized_solution_is_fixed hfz hf).1
  have hspan := relative_bellman_contraction hm z f h
  rw [hfix, hh] at hspan
  apply normalized_eq_of_span_le_zero hfz hz
  nlinarith only [hspan, span_nonneg (f - h), hm.pos]

theorem relative_value_iteration_error (hm : CommonMinorization m ν ε) {z : S} {h : S → ℝ}
    (hh : relative_bellman m z h = h) (v : S → ℝ) (k : ℕ) :
    span ((relative_bellman m z)^[k] v - h) ≤ (1 - ε) ^ k * span (v - h) := by
  have hiter (n : ℕ) : (relative_bellman m z)^[n] h = h := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, hh]
  simpa only [hiter] using relative_iterate_span_le hm z v h k

/-- Math Workspace anchor: h-45e4f43a5ee709ae

The iterates converge uniformly on the finite state space from any normalized initial value. -/
theorem relative_value_iteration_tendsto (hm : CommonMinorization m ν ε) {z : S} {h v : S → ℝ}
    (hh : relative_bellman m z h = h) (hz : h z = 0) (hv : v z = 0) :
    Tendsto (fun k : ℕ => (relative_bellman m z)^[k] v) atTop (𝓝 h) := by
  have hzero (k : ℕ) : ((relative_bellman m z)^[k] v) z = 0 := by
    cases k with
    | zero => exact hv
    | succ k => rw [iterate_succ_apply', relative_bellman_at]
  have hb (k : ℕ) : dist ((relative_bellman m z)^[k] v) h ≤ (1 - ε) ^ k * span (v - h) := by
    rw [dist_eq_sup_norm_sub]
    have href : (((relative_bellman m z)^[k] v) - h) z = 0 := by simp only [Pi.sub_apply, hzero, hz, sub_self]
    exact (sup_norm_le_span_at_zero href).trans (relative_value_iteration_error hm hh v k)
  have hl : Tendsto (fun k : ℕ => (1 - ε) ^ k * span (v - h)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hm.le_one) (sub_lt_self _ hm.pos)).mul_const
        (span (v - h))
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hb hl)

/-- Math Workspace anchor: h-45e4f43a5ee709ae

The span of the unnormalized Bellman residual gives an a posteriori error bound. -/
theorem relative_residual_error (hm : CommonMinorization m ν ε) {z : S} {h : S → ℝ}
    (hh : relative_bellman m z h = h) (v : S → ℝ) :
    span (v - h) ≤ span (average_bellman m v - v) / ε := by
  let T := relative_bellman m z
  have htriangle : span (v - h) ≤ span (v - T v) + span (T v - T h) := by
    have hx : v - h = (v - T v) + (T v - T h) := by
      funext x
      change v x - h x = v x - T v x + (T v x - T h x)
      change T h = h at hh
      rw [hh]
      ring
    rw [hx]
    exact span_add_le _ _
  have hres : span (v - T v) = span (average_bellman m v - v) := by
    rw [span_sub_comm v (T v)]
    apply span_eq_of_differences
    intro x y
    simp only [T, relative_bellman, normalize, Pi.sub_apply]
    ring
  have hc := relative_bellman_contraction hm z v h
  change span (T v - T h) ≤ _ at hc
  apply (le_div_iff₀ hm.pos).2
  nlinarith only [htriangle, hres, hc]

theorem span_gap_le_residual {g : ℝ} {h : S → ℝ} (hh : AverageSolution m g h)
    {x : S} {π : Discounted.Strategy m x} {v : S → ℝ} (hπ : GreedyFor π v) :
    average_cost π - g ≤ upper_residual m v - lower_residual m v := by
  linarith only [(residual_brackets_solution hh v).1, limsup_le_residual hπ]

theorem relative_exact_at_unit {z : S} {h : S → ℝ} (hm : CommonMinorization m ν 1)
    (hh : relative_bellman m z h = h) (hz : h z = 0) (v : S → ℝ) : relative_bellman m z v = h := by
  have hs := relative_bellman_contraction hm z v h
  rw [hh, sub_self, zero_mul] at hs
  exact normalized_eq_of_span_le_zero (relative_bellman_at m z v) hz hs

def optimal_discount_value (m : Stage.{u, v} S) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) : S → ℝ :=
  (Discounted.bellman_fixed_point m hβ hβ').exists.choose

theorem optimal_discount_value_fixed (m : Stage.{u, v} S) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    Discounted.bellman m β (optimal_discount_value m hβ hβ') = optimal_discount_value m hβ hβ' :=
  (Discounted.bellman_fixed_point m hβ hβ').exists.choose_spec

theorem optimal_discount_value_isLeast (m : Stage.{u, v} S) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (x : S) :
    IsLeast (Set.range fun π : Discounted.Strategy m x => Discounted.infinite_cost β π)
      (optimal_discount_value m hβ hβ' x) :=
  (Discounted.stationary_optimality m hβ hβ' (optimal_discount_value_fixed m hβ hβ')).2.1 x

def optimal_discount_bias (m : Stage.{u, v} S) (z : S) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) : S → ℝ :=
  normalize z (optimal_discount_value m hβ hβ')

def optimal_discount_gain (m : Stage.{u, v} S) (z : S) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) : ℝ :=
  (1 - β) * optimal_discount_value m hβ hβ' z

theorem optimal_discount_normalized_equation (m : Stage.{u, v} S) (z : S)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    average_bellman m (fun x => β * optimal_discount_bias m z hβ hβ' x) =
      optimal_discount_bias m z hβ hβ' + fun _ => optimal_discount_gain m z hβ hβ' := by
  let p := optimal_discount_value m hβ hβ'
  let q := optimal_discount_bias m z hβ hβ'
  have harg : (fun x => β * q x) + (fun _ => β * p z) = fun x => β * p x := by
    funext x
    change β * (p x - p z) + β * p z = β * p x
    ring
  have hp : average_bellman m (fun x => β * p x) = p := optimal_discount_value_fixed m hβ hβ'
  have he := average_bellman_add_const m (fun x => β * q x) (β * p z)
  rw [harg, hp] at he
  funext x
  have hx := congrFun he x
  change p x = average_bellman m (fun y => β * q y) x + β * p z at hx
  change average_bellman m (fun y => β * q y) x = (p x - p z) + (1 - β) * p z
  linarith only [hx]

theorem optimal_discount_relative_fixed (m : Stage.{u, v} S) (z : S)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    relative_bellman m z (fun x => β * optimal_discount_bias m z hβ hβ' x) =
      optimal_discount_bias m z hβ hβ' := by
  unfold relative_bellman
  rw [optimal_discount_normalized_equation]
  funext x
  simp only [normalize, Pi.add_apply]
  have hz : optimal_discount_bias m z hβ hβ' z = 0 := normalize_at _ _
  rw [hz]
  ring

private theorem span_scale_le {a : ℝ} (ha : 0 ≤ a) (f : S → ℝ) :
    span (fun x => a * f x) ≤ a * span f := by
  apply span_le_iff_pairwise.2
  intro x y
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (coordinate_diff_le_span f x y) ha

omit [Nonempty S] in
private theorem discount_denominator_ge (hm : CommonMinorization m ν ε) {β : ℝ} (hβ' : β < 1) :
    ε ≤ 1 - β * (1 - ε) := by
  have he := mul_le_mul_of_nonneg_right hβ'.le (sub_nonneg.mpr hm.le_one)
  linarith only [he]

/-- Math Workspace anchor: h-dc6e8c901e186552

The normalized optimal discounted bias has the stated span error against the average bias. -/
theorem optimal_discount_bias_span_error (hm : CommonMinorization m ν ε) {z : S} {h : S → ℝ}
    (hh : relative_bellman m z h = h) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    span (optimal_discount_bias m z hβ hβ' - h) ≤
      (1 - β) * (1 - ε) / (1 - β * (1 - ε)) * span h := by
  let H := optimal_discount_bias m z hβ hβ'
  let T := relative_bellman m z
  let a : S → ℝ := fun x => β * H x
  let b : S → ℝ := fun x => β * h x
  have hfix : T a = H := optimal_discount_relative_fixed m z hβ hβ'
  have htriangle : span (H - h) ≤ span (T a - T b) + span (T b - T h) := by
    have he : H - h = (T a - T b) + (T b - T h) := by
      change T h = h at hh
      rw [hfix, hh]
      funext x
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [he]
    exact span_add_le _ _
  have ha : span (a - b) ≤ β * span (H - h) := by
    have he : a - b = fun x => β * (H - h) x := by
      funext x
      change β * H x - β * h x = β * (H x - h x)
      ring
    rw [he]
    exact span_scale_le hβ _
  have hb : span (b - h) ≤ (1 - β) * span h := by
    rw [span_sub_comm b h]
    have he : h - b = fun x => (1 - β) * h x := by
      funext x
      change h x - β * h x = (1 - β) * h x
      ring
    rw [he]
    exact span_scale_le (sub_nonneg.mpr hβ'.le) h
  have h₁ := (relative_bellman_contraction hm z a b).trans
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hm.le_one))
  have h₂ := (relative_bellman_contraction hm z b h).trans
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hm.le_one))
  change span (T a - T b) ≤ _ at h₁
  change span (T b - T h) ≤ _ at h₂
  have hden := hm.pos.trans_le (discount_denominator_ge hm hβ')
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).2
  nlinarith only [htriangle, h₁, h₂]

/-- Math Workspace anchor: h-dc6e8c901e186552

As the discount tends to one from below, the normalized bias converges uniformly and the
scaled reference value converges to the optimal average gain. -/
theorem optimal_discount_tends_to_average (hm : CommonMinorization m ν ε)
    {z : S} {g : ℝ} {h : S → ℝ} (hz : h z = 0) (hh : AverageSolution m g h) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ β : ℝ, ∀ (hβ : 0 ≤ β) (hβ' : β < 1), 1 - β < δ →
      (∀ x, |optimal_discount_bias m z hβ hβ' x - h x| < η) ∧
      |optimal_discount_gain m z hβ hβ' - g| < η := by
  let A := (1 - ε) * span h / ε
  let B := A + Discounted.sup_norm h + 1
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le_one) (span_nonneg h)) hm.pos.le
  have hB : 0 < B := by unfold B; linarith only [hA, Discounted.sup_norm_nonneg h]
  obtain ⟨hfix, hg⟩ := normalized_solution_is_fixed hz hh
  refine ⟨η / B, div_pos hη hB, fun β hβ hβ' hδ => ?_⟩
  let H := optimal_discount_bias m z hβ hβ'
  let a : S → ℝ := fun x => β * H x
  have hd := sub_pos.mpr hβ'
  have hδ' := (lt_div_iff₀ hB).1 hδ
  have hzH : (H - h) z = 0 := by
    change normalize z (optimal_discount_value m hβ hβ') z - h z = 0
    rw [normalize_at, hz, sub_zero]
  have hH : Discounted.sup_norm (H - h) ≤ (1 - β) * A := by
    refine (sup_norm_le_span_at_zero hzH).trans ((optimal_discount_bias_span_error hm hfix hβ hβ').trans ?_)
    calc
      _ = ((1 - β) * (1 - ε) * span h) / (1 - β * (1 - ε)) := by ring
      _ ≤ ((1 - β) * (1 - ε) * span h) / ε :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hm.le_one)) (span_nonneg h))
          hm.pos (discount_denominator_ge hm hβ')
      _ = _ := by unfold A; ring
  have hsup : Discounted.sup_norm (a - h) ≤ (1 - β) * (A + Discounted.sup_norm h) := by
    apply Discounted.sup_norm_le
    intro x
    change |β * H x - h x| ≤ _
    rw [show β * H x - h x = β * (H x - h x) - (1 - β) * h x by ring]
    have hHx : |H x - h x| ≤ (1 - β) * A := (Discounted.abs_le_sup_norm (H - h) x).trans hH
    calc
      _ ≤ |β * (H x - h x)| + |(1 - β) * h x| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (β * (H x - h x)) 0 ((1 - β) * h x)
      _ ≤ β * ((1 - β) * A) + (1 - β) * Discounted.sup_norm h := by
        rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg hd.le]
        exact add_le_add (mul_le_mul_of_nonneg_left hHx hβ)
          (mul_le_mul_of_nonneg_left (Discounted.abs_le_sup_norm h x) hd.le)
      _ ≤ _ := by
        have hc := mul_le_mul_of_nonneg_right hβ'.le (mul_nonneg hd.le hA)
        nlinarith only [hc]
  have hgain : average_bellman m a z = optimal_discount_gain m z hβ hβ' := by
    have he := congrFun (optimal_discount_normalized_equation m z hβ hβ') z
    simpa only [Pi.add_apply, optimal_discount_bias, normalize_at, zero_add] using he
  have hT := Discounted.bellman_contraction m (β := 1) (by norm_num) a h
  rw [bellman_discount_one, bellman_discount_one, one_mul] at hT
  refine ⟨fun x => ((Discounted.abs_le_sup_norm (H - h) x).trans hH).trans_lt ?_, ?_⟩
  · apply (mul_le_mul_of_nonneg_left ?_ hd.le).trans_lt hδ'
    unfold B
    linarith only [Discounted.sup_norm_nonneg h]
  · have hdist := (Discounted.abs_le_sup_norm (average_bellman m a - average_bellman m h) z).trans hT
    change |average_bellman m a z - average_bellman m h z| ≤ _ at hdist
    rw [hgain, ← hg] at hdist
    exact (hdist.trans hsup).trans_lt ((mul_le_mul_of_nonneg_left (by unfold B; linarith) hd.le).trans_lt hδ')

end

end MathLibrary.StochasticControl.AverageCost

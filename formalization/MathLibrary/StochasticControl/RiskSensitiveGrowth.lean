import MathLibrary.StochasticControl.RiskSensitiveSpan
import MathLibrary.StochasticControl.RelativeValueIteration

/-! The normalized additive eigenpair and optimal finite-horizon risk growth. -/

open Filter Function
open scoped NNReal Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

/-- Math Workspace anchor: h-40524405368b1d38

A stationary Bellman iterate equals the original finite-horizon risk optimum. -/
theorem logarithmicBellman_iterate_eq_riskValue {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (g : S → ℝ) (n : ℕ) :
    (logarithmicBellman θ m)^[n] g = riskValue θ g (List.replicate n m) := by
  induction n with
  | zero => exact funext fun x => (riskValue_terminal hθ g x).symm
  | succ n ih =>
    rw [iterate_succ_apply', ih, List.replicate_succ]
    funext x
    exact (logarithmicBellman_isLeast hθ m _ x).unique (riskValue_Bellman hθ g m _ x)

/-- Math Workspace anchor: h-40524405368b1d38

The additive eigen-equation is stated in the original cost units. -/
def LogBellmanSolution (θ : ℝ) (m : Stage.{u, v} S) (rate : ℝ) (h : S → ℝ) : Prop :=
  logarithmicBellman θ m h = fun x => h x + rate

private theorem fixed_of_solution {θ : ℝ} {m : Stage.{u, v} S} {rate : ℝ} {h : S → ℝ} {z : S}
    (hz : h z = 0) (hh : LogBellmanSolution θ m rate h) :
    normalize z (logarithmicBellman θ m h) = h := by
  funext x
  unfold LogBellmanSolution at hh
  simp only [AverageCost.normalize, hh, hz, zero_add]
  ring

variable [Nonempty S]

private theorem span_iterate_contract {B : (S → ℝ) → S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ f g, span (B f - B g) ≤ c * span (f - g)) (f g : S → ℝ) (n : ℕ) :
    span (B^[n] f - B^[n] g) ≤ c ^ n * span (f - g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [iterate_succ_apply']
    calc
      _ ≤ c * span (B^[n] f - B^[n] g) := hB _ _
      _ ≤ c * (c ^ n * span (f - g)) := mul_le_mul_of_nonneg_left ih hc
      _ = _ := by rw [pow_succ]; ring

private theorem normalized_span_fixedPoint {B : (S → ℝ) → S → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hB : ∀ f g, span (B f - B g) ≤ (1 - ε) * span (f - g)) (z : S) :
    ∃ h : S → ℝ, h z = 0 ∧ normalize z (B h) = h := by
  let E := {f : S → ℝ // f z = 0}
  let N := fun f : S → ℝ => normalize z (B f)
  have hc : IsClosed {f : S → ℝ | f z = 0} := isClosed_eq (continuous_apply z) continuous_const
  letI : CompleteSpace E := hc.isComplete.completeSpace_coe
  letI : Nonempty E := ⟨⟨fun _ => 0, rfl⟩⟩
  let F (p : E) : E := ⟨N p.1, normalize_at z (B p.1)⟩
  have hcoe (n : ℕ) (p : E) : ((F^[n]) p).1 = N^[n] p.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact congrArg N ih
  have hN (f g : S → ℝ) : span (N f - N g) ≤ (1 - ε) * span (f - g) :=
    (span_normalized_difference z _ _).trans_le (hB f g)
  have hr : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have ht : Tendsto (fun n : ℕ => 2 * (1 - ε) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr (sub_lt_self _ hε)).const_mul 2
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).exists
  let k : ℝ≥0 := ⟨2 * (1 - ε) ^ n, by positivity⟩
  have hk : ContractingWith k (F^[n]) := by
    refine ⟨NNReal.coe_lt_one.1 hn, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    let a := (F^[n]) p
    let b := (F^[n]) q
    have hz : (a.1 - b.1) z = 0 := by simp only [Pi.sub_apply, a.2, b.2, sub_self]
    change dist a.1 b.1 ≤ (k : ℝ) * dist p.1 q.1
    rw [dist_eq_sup_norm_sub, dist_eq_sup_norm_sub]
    calc
      _ ≤ span (a.1 - b.1) := sup_norm_le_span_at_zero hz
      _ = span (N^[n] p.1 - N^[n] q.1) := by
        change span (((F^[n]) p).1 - ((F^[n]) q).1) = _
        rw [hcoe, hcoe]
      _ ≤ (1 - ε) ^ n * span (p.1 - q.1) := span_iterate_contract hr hN _ _ _
      _ ≤ (1 - ε) ^ n * (2 * Discounted.sup_norm (p.1 - q.1)) :=
        mul_le_mul_of_nonneg_left (span_le_twice_sup_norm _) (pow_nonneg hr _)
      _ = _ := by change _ = (2 * (1 - ε) ^ n) * _; ring
  let p : E := hk.fixedPoint (F^[n])
  have hp : F p = p := ContractingWith.isFixedPt_fixedPoint_iterate hk
  exact ⟨p.1, p.2, congrArg Subtype.val hp⟩

/-- Math Workspace anchor: h-40524405368b1d38

Strictly positive transitions give a unique normalized bias and a unique eigenvalue. -/
theorem logarithmicBellman_unique_eigenpair {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (hrow : ∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y) (z : S) :
    ∃! p : (S → ℝ) × ℝ, p.1 z = 0 ∧ LogBellmanSolution θ m p.2 p.1 := by
  obtain ⟨lo, hi, hε, hε₁, _, _, _, hB⟩ := logarithmicBellman_strict_span_contraction hθ m hrow
  obtain ⟨h, hz, hfix⟩ := normalized_span_fixedPoint hε hε₁ hB z
  let rate := logarithmicBellman θ m h z
  have hs : LogBellmanSolution θ m rate h := by
    funext x
    have hf := congrFun hfix x
    change logarithmicBellman θ m h x - rate = h x at hf
    exact sub_eq_iff_eq_add.mp hf
  refine ⟨(h, rate), ⟨hz, hs⟩, ?_⟩
  rintro ⟨g, ρ⟩ ⟨hgz, hg⟩
  change g z = 0 at hgz
  change LogBellmanSolution θ m ρ g at hg
  have hgfix := fixed_of_solution hgz hg
  have hspan := (span_normalized_difference z (logarithmicBellman θ m g)
    (logarithmicBellman θ m h)).trans_le (hB g h)
  rw [hgfix, hfix] at hspan
  have hz₀ : (g - h) z = 0 := by simp only [Pi.sub_apply, hgz, hz, sub_self]
  have hspan₀ : span (g - h) ≤ 0 := by
    by_contra! ht
    nlinarith only [mul_pos ht hε, hspan]
  have hgh : g = h := by
    apply dist_eq_zero.mp
    rw [dist_eq_sup_norm_sub]
    exact le_antisymm ((sup_norm_le_span_at_zero hz₀).trans hspan₀) (Discounted.sup_norm_nonneg _)
  subst g
  have hh := congrFun hg z
  change logarithmicBellman θ m h z = h z + ρ at hh
  rw [hz, zero_add] at hh
  exact Prod.ext rfl hh.symm

omit [Fintype S] [Nonempty S] in
private theorem iterate_additive_eigenpair {B : (S → ℝ) → S → ℝ} {rate : ℝ} {h : S → ℝ}
    (hshift : ∀ f b, B (fun x => f x + b) = fun x => B f x + b)
    (hh : B h = fun x => h x + rate) (n : ℕ) :
    B^[n] h = fun x => h x + (n : ℝ) * rate := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, hshift, hh]
    funext x
    push_cast
    ring

/-- Math Workspace anchor: h-40524405368b1d38

The span error of the unnormalized iterate contracts geometrically. -/
theorem logarithmicBellman_iterated_span {θ lo hi rate : ℝ} (hθ : 0 < θ) (hhi : 0 < hi) (hle : lo ≤ hi)
    {m : Stage.{u, v} S} {h : S → ℝ} (hh : LogBellmanSolution θ m rate h)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S),
      lo ≤ (m.transition x a).weight y ∧ (m.transition x a).weight y ≤ hi)
    (g : S → ℝ) (n : ℕ) :
    span ((logarithmicBellman θ m)^[n] g - h) ≤ (1 - lo / hi) ^ n * span (g - h) := by
  have hc : 0 ≤ 1 - lo / hi := sub_nonneg.mpr ((div_le_one₀ hhi).mpr hle)
  have hcontract := span_iterate_contract hc (logarithmicBellman_span_contracts hθ hhi m hrows) g h n
  rw [iterate_additive_eigenpair (logarithmicBellman_shift hθ m) hh n] at hcontract
  refine (span_eq_of_differences (g := (logarithmicBellman θ m)^[n] g - fun x => h x + (n : ℝ) * rate)
    (fun x y => ?_)).trans_le hcontract
  simp only [Pi.sub_apply]
  ring

/-- Math Workspace anchor: h-40524405368b1d38

Reference-state normalization gives a geometric uniform bias bound. -/
theorem logarithmicBellman_relative_bias_bound {θ lo hi rate : ℝ} (hθ : 0 < θ) (hhi : 0 < hi)
    (hle : lo ≤ hi) {m : Stage.{u, v} S} {h : S → ℝ} (hh : LogBellmanSolution θ m rate h)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S),
      lo ≤ (m.transition x a).weight y ∧ (m.transition x a).weight y ≤ hi)
    {z : S} (hz : h z = 0) (g : S → ℝ) (n : ℕ) :
    Discounted.sup_norm (normalize z ((logarithmicBellman θ m)^[n] g) - h) ≤
      (1 - lo / hi) ^ n * span (g - h) := by
  have hzero : (normalize z ((logarithmicBellman θ m)^[n] g) - h) z = 0 := by
    rw [Pi.sub_apply, normalize_at, hz, sub_self]
  have hn : normalize z h = h := by
    funext x
    simp only [AverageCost.normalize, hz, sub_zero]
  have hs := span_normalized_difference z ((logarithmicBellman θ m)^[n] g) h
  rw [hn] at hs
  exact (sup_norm_le_span_at_zero hzero).trans
    (hs.trans_le (logarithmicBellman_iterated_span hθ hhi hle hh hrows g n))

/-- Math Workspace anchor: h-40524405368b1d38

The reference-normalized vectors converge to the bias. -/
theorem logarithmicBellman_relative_bias_tendsto {θ lo hi rate : ℝ} (hθ : 0 < θ) (hlo : 0 < lo)
    (hle : lo ≤ hi) {m : Stage.{u, v} S} {h : S → ℝ} (hh : LogBellmanSolution θ m rate h)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S),
      lo ≤ (m.transition x a).weight y ∧ (m.transition x a).weight y ≤ hi)
    {z : S} (hz : h z = 0) (g : S → ℝ) :
    Tendsto (fun n : ℕ => normalize z ((logarithmicBellman θ m)^[n] g)) atTop (𝓝 h) := by
  have hhi := hlo.trans_le hle
  have hc₀ : 0 ≤ 1 - lo / hi := sub_nonneg.mpr ((div_le_one₀ hhi).mpr hle)
  have hc₁ : 1 - lo / hi < 1 := sub_lt_self _ (div_pos hlo hhi)
  have hb (n : ℕ) : dist (normalize z ((logarithmicBellman θ m)^[n] g)) h ≤
      (1 - lo / hi) ^ n * span (g - h) := by
    rw [dist_eq_sup_norm_sub]
    exact logarithmicBellman_relative_bias_bound hθ hhi hle hh hrows hz g n
  have hlim : Tendsto (fun n : ℕ => (1 - lo / hi) ^ n * span (g - h)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).mul_const (span (g - h))
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hb hlim)

theorem iterate_eigenpair_brackets {B : (S → ℝ) → S → ℝ} {rate : ℝ} {h : S → ℝ}
    (hmono : Monotone B) (hshift : ∀ f b, B (fun x => f x + b) = fun x => B f x + b)
    (hh : B h = fun x => h x + rate) (g : S → ℝ) (n : ℕ) (x : S) :
    h x + (n : ℝ) * rate + lower_value (g - h) ≤ B^[n] g x ∧
      B^[n] g x ≤ h x + (n : ℝ) * rate + upper_value (g - h) := by
  have hl (y : S) : h y + lower_value (g - h) ≤ g y := by
    have hb := lower_value_le (g - h) y
    change lower_value (g - h) ≤ g y - h y at hb
    linarith only [hb]
  have hu (y : S) : g y ≤ h y + upper_value (g - h) := by
    have hb := le_upper_value (g - h) y
    change g y - h y ≤ upper_value (g - h) at hb
    linarith only [hb]
  have hshiftN (n : ℕ) (b : ℝ) : B^[n] (fun y => h y + b) = fun y => B^[n] h y + b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hshift]
  have hmonoN : Monotone (B^[n]) := hmono.iterate n
  have h₁ := hmonoN hl x
  have h₂ := hmonoN hu x
  rw [hshiftN, iterate_additive_eigenpair hshift hh] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem eigenpair_iterate_growth {B : (S → ℝ) → S → ℝ} {rate : ℝ} {h : S → ℝ}
    (hmono : Monotone B) (hshift : ∀ f b, B (fun x => f x + b) = fun x => B f x + b)
    (hh : B h = fun x => h x + rate) (g : S → ℝ) (x : S) :
    Tendsto (fun n : ℕ => B^[n] g x / (n : ℝ)) atTop (𝓝 rate) := by
  have hlimit (a : ℝ) : Tendsto (fun n : ℕ => rate + a / (n : ℝ)) atTop (𝓝 rate) := by
    have ht : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using tendsto_const_nhds.add ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlimit (h x + lower_value (g - h))) (hlimit (h x + upper_value (g - h))) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    apply (le_div_iff₀ hn').mpr
    have hb := (iterate_eigenpair_brackets hmono hshift hh g n x).1
    rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm rate]
    linarith only [hb]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    apply (div_le_iff₀ hn').mpr
    have hb := (iterate_eigenpair_brackets hmono hshift hh g n x).2
    rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm rate]
    linarith only [hb]

/-- Math Workspace anchor: h-40524405368b1d38

The optimal risk equivalent per stage converges to the eigenvalue from every starting state. -/
theorem optimal_riskValue_growth {θ rate : ℝ} (hθ : 0 < θ) {m : Stage.{u, v} S} {h : S → ℝ}
    (hh : LogBellmanSolution θ m rate h) (g : S → ℝ) (x : S) :
    Tendsto (fun n : ℕ => riskValue θ g (List.replicate n m) x / (n : ℝ)) atTop (𝓝 rate) := by
  simpa only [logarithmicBellman_iterate_eq_riskValue hθ] using
    eigenpair_iterate_growth (B := logarithmicBellman θ m)
      (fun _ _ hfg => logarithmicBellman_mono hθ m hfg) (logarithmicBellman_shift hθ m) hh g x

end

end MathLibrary.StochasticControl.ExponentialRisk

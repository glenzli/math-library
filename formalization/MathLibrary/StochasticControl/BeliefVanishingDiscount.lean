import MathLibrary.StochasticControl.BeliefCoreCompact
import MathLibrary.StochasticControl.BeliefGridExamples
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Compact-state discount approximation for the positive posterior process. -/

open scoped BigOperators NNReal BoundedContinuousFunction
open Filter Function Set Topology

namespace MathLibrary.StochasticControl.PartialObservation

open Discounted (mean_mono)

noncomputable section

universe u v w
variable {X : Type u} {A : Type v} {O : Type w}

/-- A compact-state description with finitely many observations at each transition. -/
structure CompactBeliefControl (X : Type u) (A : Type v) (O : Type w)
    [TopologicalSpace X] [Fintype O] where
  cost : X → A → ℝ
  law : X → A → Distribution O
  next : X → A → O → X
  cost_continuous : ∀ a, Continuous fun x => cost x a
  weight_continuous : ∀ a o, Continuous fun x => (law x a).weight o
  next_continuous : ∀ a o, Continuous fun x => next x a o

namespace CompactBeliefControl

variable [MetricSpace X] [CompactSpace X] [Fintype A] [Nonempty A] [Fintype O]
variable (m : CompactBeliefControl X A O)

/-- Math Workspace anchor: h-99fe3b9712a8c089

Averages over the original finite observation alternatives. -/
def future (h : X → ℝ) (x : X) (a : A) : ℝ :=
  (m.law x a).mean (fun o => h (m.next x a o))

omit [CompactSpace X] [Fintype A] [Nonempty A] in
/-- Math Workspace anchor: h-99fe3b9712a8c089

Observation averaging preserves continuity on the compact core. -/
theorem continuous_future (h : X →ᵇ ℝ) (a : A) :
    Continuous (fun x => m.future h x a) := by
  unfold future Distribution.mean
  exact continuous_finset_sum _ fun o _ =>
    (m.weight_continuous a o).mul (h.continuous.comp (m.next_continuous a o))

omit [CompactSpace X] [Fintype A] [Nonempty A] in
private theorem future_abs_diff_le (h k : X →ᵇ ℝ) (x : X) (a : A) :
    |m.future h x a - m.future k x a| ≤ dist h k := by
  unfold future
  rw [← Distribution.mean_sub, abs_le]
  have hp (o : O) := BoundedContinuousFunction.dist_coe_le_dist (m.next x a o) (f := h) (g := k)
  simp only [Real.dist_eq] at hp
  constructor
  · simpa only [Distribution.mean_const] using
      mean_mono (m.law x a) (f := fun _ => -dist h k) (g := fun o => h (m.next x a o) - k (m.next x a o))
        (fun o => (abs_le.mp (hp o)).1)
  · simpa only [Distribution.mean_const] using
      mean_mono (m.law x a) (f := fun o => h (m.next x a o) - k (m.next x a o)) (g := fun _ => dist h k)
        (fun o => (abs_le.mp (hp o)).2)

private theorem abs_finiteMin_sub_le (f g : A → ℝ) {r : ℝ}
    (hr : ∀ a, |f a - g a| ≤ r) : |finiteMin f - finiteMin g| ≤ r := by
  obtain ⟨a, ha⟩ := finiteMin_attained f
  obtain ⟨b, hb⟩ := finiteMin_attained g
  have hf := finiteMin_le f b
  have hg := finiteMin_le g a
  rw [abs_le]
  exact ⟨by linarith only [(abs_le.mp (hr a)).1, hg, ha],
    by linarith only [(abs_le.mp (hr b)).2, hf, hb]⟩

/-- Math Workspace anchor: h-99fe3b9712a8c089

The discounted action minimum defines a bounded continuous operator. -/
def bellman (γ : ℝ) (h : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => finiteMin fun a => m.cost x a + γ * m.future h x a,
      finiteMin_continuous _ fun a => (m.cost_continuous a).add
        (continuous_const.mul (m.continuous_future h a))⟩

theorem bellman_apply (γ : ℝ) (h : X →ᵇ ℝ) (x : X) :
    m.bellman γ h x = finiteMin (fun a => m.cost x a + γ * m.future h x a) := rfl

/-- Math Workspace anchor: h-99fe3b9712a8c089

The discounted Bellman map contracts the sup distance. -/
theorem bellman_contracting {γ : ℝ≥0} (hγ : γ < 1) :
    ContractingWith γ (m.bellman γ) := by
  refine ⟨hγ, lipschitzWith_iff_dist_le_mul.mpr fun h k => ?_⟩
  refine (BoundedContinuousFunction.dist_le (mul_nonneg γ.coe_nonneg dist_nonneg)).mpr fun x => ?_
  rw [Real.dist_eq, m.bellman_apply, m.bellman_apply]
  apply abs_finiteMin_sub_le
  intro a
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg γ.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (m.future_abs_diff_le h k x a) γ.coe_nonneg

omit [CompactSpace X] in
private theorem tendsto_of_pointwise_lipschitz (f : ℕ → X →ᵇ ℝ) (h : X →ᵇ ℝ) (L : ℝ)
    (ht : Tendsto f atTop (𝓝 h)) (hL : ∀ n x y, |f n x - f n y| ≤ L * dist x y)
    (x y : X) : |h x - h y| ≤ L * dist x y := by
  exact le_of_tendsto
    (((continuous_eval_const x).tendsto h |>.comp ht).sub
      ((continuous_eval_const y).tendsto h |>.comp ht)).abs
    (Eventually.of_forall fun n => hL n x y)

/-- Math Workspace anchor: h-99fe3b9712a8c089

Zero-terminal iteration converges to the discounted fixed point with the invariant Lipschitz bound. -/
theorem discounted_value_lipschitz
    {γ : ℝ≥0} (hγ : γ < 1) {Lc η L : ℝ} (hL : 0 ≤ L)
    (hcost : ∀ x y a, |m.cost x a - m.cost y a| ≤ Lc * dist x y)
    (hstep : ∀ h : X →ᵇ ℝ, (∀ x y, |h x - h y| ≤ L * dist x y) →
      ∀ x y a, |m.future h x a - m.future h y a| ≤ (η * L) * dist x y)
    (hbound : Lc + (γ : ℝ) * η * L ≤ L) :
    ∃ h : X →ᵇ ℝ, m.bellman γ h = h ∧ ∀ x y, |h x - h y| ≤ L * dist x y := by
  let c := m.bellman_contracting hγ
  let h := c.fixedPoint (m.bellman γ)
  refine ⟨h, c.fixedPoint_isFixedPt, ?_⟩
  apply tendsto_of_pointwise_lipschitz _ h L (c.tendsto_iterate_fixedPoint 0)
  intro n
  induction n with
  | zero =>
      intro x y
      simpa only [Function.iterate_zero_apply, BoundedContinuousFunction.coe_zero, Pi.zero_apply,
        sub_zero, abs_zero]
        using mul_nonneg hL (dist_nonneg (x := x) (y := y))
  | succ n ih =>
      intro x y
      rw [Function.iterate_succ_apply', m.bellman_apply, m.bellman_apply]
      apply abs_finiteMin_sub_le
      intro a
      let f := (m.bellman (γ : ℝ))^[n] (0 : X →ᵇ ℝ)
      change |m.cost x a + (γ : ℝ) * m.future f x a -
        (m.cost y a + (γ : ℝ) * m.future f y a)| ≤ L * dist x y
      rw [show m.cost x a + (γ : ℝ) * m.future f x a -
          (m.cost y a + (γ : ℝ) * m.future f y a) =
          (m.cost x a - m.cost y a) + γ * (m.future f x a - m.future f y a) by ring]
      calc
        _ ≤ |m.cost x a - m.cost y a| + |(γ : ℝ) * (m.future f x a - m.future f y a)| := abs_add_le _ _
        _ ≤ Lc * dist x y + γ * ((η * L) * dist x y) := by
          rw [abs_mul, abs_of_nonneg γ.coe_nonneg]
          exact add_le_add (hcost x y a) (mul_le_mul_of_nonneg_left (hstep f ih x y a) γ.coe_nonneg)
        _ = (Lc + γ * η * L) * dist x y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbound dist_nonneg

private theorem bellman_sub_constant (γ : ℝ) (h : X →ᵇ ℝ) (r : ℝ) (x : X) :
    m.bellman γ (h - BoundedContinuousFunction.const X r) x = m.bellman γ h x - γ * r := by
  rw [sub_eq_add_neg (m.bellman γ h x), m.bellman_apply, m.bellman_apply,
    ← GridExamples.finiteMin_add_constant]
  apply congrArg finiteMin
  funext a
  have he : m.future (h - BoundedContinuousFunction.const X r) x a = m.future h x a - r := by
    change (m.law x a).mean (fun o => h (m.next x a o) - r) = _
    rw [Distribution.mean_sub, Distribution.mean_const, future]
  calc
    m.cost x a + γ * m.future (⇑(h - BoundedContinuousFunction.const X r)) x a =
        m.cost x a + γ * (m.future h x a - r) :=
      congrArg (fun q => m.cost x a + γ * q) he
    _ = _ := by ring

private theorem continuous_bellman_evaluation (x : X) :
    Continuous (fun p : ℝ × (X →ᵇ ℝ) => m.bellman p.1 p.2 x) := by
  simp only [m.bellman_apply]
  refine finiteMin_continuous _ fun a => continuous_const.add (continuous_fst.mul ?_)
  unfold future Distribution.mean
  exact continuous_finset_sum _ fun o _ =>
    continuous_const.mul ((continuous_eval_const (m.next x a o)).comp continuous_snd)

private theorem tendsto_bellman_evaluation {β : ℕ → ℝ} {u : ℕ → X →ᵇ ℝ}
    {γ : ℝ} {h : X →ᵇ ℝ} (x : X)
    (hβ : Tendsto β atTop (𝓝 γ)) (hu : Tendsto u atTop (𝓝 h)) :
    Tendsto (fun n => m.bellman (β n) (u n) x) atTop (𝓝 (m.bellman γ h x)) := by
  change Tendsto ((fun p : ℝ × (X →ᵇ ℝ) => m.bellman p.1 p.2 x) ∘ fun n => (β n, u n)) atTop _
  exact ((m.continuous_bellman_evaluation x).tendsto (γ, h)).comp (hβ.prodMk_nhds hu)

private theorem compact_normalized_lipschitz_family (r : ℕ → X →ᵇ ℝ) (z : X) {L D : ℝ}
    (hL : 0 ≤ L) (hD : ∀ x y : X, dist x y ≤ D)
    (hzero : ∀ n, r n z = 0) (hr : ∀ n x y, |r n x - r n y| ≤ L * dist x y) :
    IsCompact (closure (range r)) := by
  refine BoundedContinuousFunction.arzela_ascoli (Icc (-(L * D)) (L * D)) isCompact_Icc (range r) ?_ ?_
  · rintro _ x ⟨n, rfl⟩
    have hh := (hr n x z).trans (mul_le_mul_of_nonneg_left (hD x z) hL)
    rw [hzero n, sub_zero] at hh
    exact abs_le.mp hh
  · refine Metric.equicontinuous_of_continuity_modulus (fun t => L * t) ?_ _ ?_
    · have hh : Continuous (fun t : ℝ => L * t) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hh.continuousAt (x := (0 : ℝ))).tendsto
    · rintro x y ⟨f, n, rfl⟩
      simpa only [Real.dist_eq] using hr n x y

set_option maxHeartbeats 800000 in
/-- Math Workspace anchor: h-99fe3b9712a8c089

Uniformly bounded relative discounted values yield the average equation by Arzelà–Ascoli. -/
theorem average_equation {Lc η D : ℝ} (hLc : 0 ≤ Lc) (hη : 0 ≤ η) (hη₁ : η < 1)
    (z : X) (hD : ∀ x y : X, dist x y ≤ D)
    (hcost : ∀ x y a, |m.cost x a - m.cost y a| ≤ Lc * dist x y)
    (hstep : ∀ (L : ℝ), 0 ≤ L → ∀ h : X →ᵇ ℝ, (∀ x y, |h x - h y| ≤ L * dist x y) →
      ∀ x y a, |m.future h x a - m.future h y a| ≤ (η * L) * dist x y) :
    ∃ g : ℝ, ∃ h : X →ᵇ ℝ,
      (∀ x, g + h x = finiteMin (fun a => m.cost x a + m.future h x a)) ∧
      (∀ x y, |h x - h y| ≤ (Lc / (1 - η)) * dist x y) := by
  let L := Lc / (1 - η)
  have hL : 0 ≤ L := div_nonneg hLc (by linarith)
  have hL_eq : L * (1 - η) = Lc := div_mul_cancel₀ _ (by linarith)
  let γ (n : ℕ) : ℝ≥0 := ⟨1 - 1 / ((n : ℝ) + 2), by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hγ (n : ℕ) : γ n < 1 := by
    change 1 - 1 / ((n : ℝ) + 2) < 1
    have hp : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have htγ : Tendsto (fun n => (γ n : ℝ)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have hinv := tendsto_inv_atTop_zero.comp hbase
    simpa only [γ, one_div, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hbound (n : ℕ) : Lc + (γ n : ℝ) * η * L ≤ L := by
    have he : ((γ n : ℝ) * (η * L)) ≤ η * L := mul_le_of_le_one_left (mul_nonneg hη hL) (hγ n).le
    nlinarith only [he, hL_eq]
  choose v hv hl using fun n => m.discounted_value_lipschitz (hγ n) hL hcost (hstep L hL) (hbound n)
  let r (n : ℕ) := v n - BoundedContinuousFunction.const X (v n z)
  have hr (n : ℕ) (x y : X) : |r n x - r n y| ≤ L * dist x y := by
    simpa only [r, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.const_apply',
      sub_sub_sub_cancel_right] using hl n x y
  have hr₀ (n : ℕ) : r n z = 0 := sub_self _
  have hcompact := compact_normalized_lipschitz_family r z hL hD hr₀ hr
  obtain ⟨h, -, φ, hφ, hlim⟩ := hcompact.tendsto_subseq (x := r) (fun n => subset_closure (mem_range_self n))
  have hd (n : ℕ) (x : X) : m.bellman (γ n) (r n) x = m.bellman (γ n) (r n) z + r n x := by
    have hb (b : X) : m.bellman (γ n) (r n) b = v n b - (γ n : ℝ) * v n z := by
      dsimp only [r]
      rw [m.bellman_sub_constant, hv n]
    rw [hb x, hb z]
    change _ = _ + (v n x - v n z)
    ring
  have hγlim : Tendsto (fun n : ℕ => (γ (φ n) : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    htγ.comp hφ.tendsto_atTop
  have hconv (x : X) : Tendsto (fun n => m.bellman (γ (φ n)) (r (φ n)) x) atTop
      (𝓝 (m.bellman 1 h x)) :=
    m.tendsto_bellman_evaluation (β := fun n => (γ (φ n) : ℝ)) (u := r ∘ φ) x hγlim hlim
  refine ⟨m.bellman 1 h z, h, fun x => ?_, tendsto_of_pointwise_lipschitz _ h L hlim (fun n => hr (φ n))⟩
  have heval : Continuous (fun f : X →ᵇ ℝ => f x) := continuous_eval_const x
  have hright := (hconv z).add ((heval.tendsto h).comp hlim)
  have hr' : Tendsto (fun n => m.bellman (γ (φ n)) (r (φ n)) x)
      atTop (𝓝 (m.bellman 1 h z + h x)) :=
    hright.congr' (Eventually.of_forall fun n => (hd (φ n) x).symm)
  have hs := tendsto_nhds_unique (hconv x) hr'
  simpa only [m.bellman_apply, one_mul] using hs.symm

end CompactBeliefControl

end

end MathLibrary.StochasticControl.PartialObservation

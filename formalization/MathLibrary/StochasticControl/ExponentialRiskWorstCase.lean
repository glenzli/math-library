import MathLibrary.StochasticControl.ExponentialRiskBellman
import Mathlib.Analysis.SpecificLimits.Basic

/-! Positive-support worst costs as risk aversion tends to infinity. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

theorem supportMaximum_le_iff (p : Distribution S) (f : S → ℝ) (m : ℝ) :
    supportMaximum p f ≤ m ↔ ∀ x, 0 < p.weight x → f x ≤ m := by
  classical
  unfold supportMaximum
  rw [Finset.sup'_le_iff]
  simp

theorem exists_support_maximizer (p : Distribution S) (f : S → ℝ) :
    ∃ x, 0 < p.weight x ∧ supportMaximum p f = f x := by
  classical
  unfold supportMaximum
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' _ f
  exact ⟨x, (Finset.mem_filter.mp hx).2, he⟩

theorem certaintyEquivalent_mono (p : Distribution S) {θ : ℝ} (hθ : 0 < θ)
    {f g : S → ℝ} (hfg : f ≤ g) : certaintyEquivalent p θ f ≤ certaintyEquivalent p θ g := by
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (exponentialMoment_pos p θ f)
      (Discounted.mean_mono p fun x => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hfg x) hθ.le)))
    hθ.le

/-- Math Workspace anchor: h-1f86843b277c804f

The finite exponential certainty equivalent lies within one logarithmic mass penalty of the support maximum. -/
theorem certaintyEquivalent_support_gap (p : Distribution S) {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hbound : ∀ x, 0 < p.weight x → δ ≤ p.weight x) (f : S → ℝ) :
    supportMaximum p f + Real.log δ / θ ≤ certaintyEquivalent p θ f ∧
      certaintyEquivalent p θ f ≤ supportMaximum p f := by
  refine ⟨?_, certaintyEquivalent_le_supportMaximum p hθ f⟩
  obtain ⟨x, hx, he⟩ := exists_support_maximizer p f
  have hterm : p.weight x * Real.exp (θ * f x) ≤ exponentialMoment p θ f := by
    unfold exponentialMoment Distribution.mean
    exact Finset.single_le_sum (f := fun y => p.weight y * Real.exp (θ * f y))
      (fun y _ => mul_nonneg (p.nonneg y) (Real.exp_pos _).le) (Finset.mem_univ x)
  have hlog := Real.log_le_log (mul_pos hδ (Real.exp_pos (θ * f x)))
    ((mul_le_mul_of_nonneg_right (hbound x hx) (Real.exp_pos (θ * f x)).le).trans hterm)
  rw [Real.log_mul hδ.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  rw [he, certaintyEquivalent]
  apply (le_div_iff₀ hθ).mpr
  rw [add_mul, div_mul_cancel₀ _ hθ.ne']
  linarith only [hlog]

private def worstAction (m : Stage.{u, v} S) (w : S → ℝ) (x : S) (a : m.Action x) : ℝ :=
  m.cost x a + supportMaximum (m.transition x a) w

private def worstStep (m : Stage.{u, v} S) (w : S → ℝ) (x : S) : ℝ := by
  classical
  exact (Finset.univ.image (worstAction m w x)).min' (Finset.univ_nonempty.image _)

/-- Math Workspace anchor: h-1f86843b277c804f

Worst-case dynamic programming restricts every successor maximization to positive probability. -/
def worstValue (g : S → ℝ) : List (Stage.{u, v} S) → S → ℝ
  | [], x => g x
  | m :: ms, x => worstStep m (worstValue g ms) x

/-- Math Workspace anchor: h-1f86843b277c804f

The worst-case recursion chooses the least action value at each stage. -/
theorem worstValue_Bellman (g : S → ℝ) (m : Stage.{u, v} S) (ms : List (Stage.{u, v} S)) (x : S) :
    IsLeast (Set.range fun a : m.Action x =>
      m.cost x a + supportMaximum (m.transition x a) (worstValue g ms)) (worstValue g (m :: ms) x) := by
  classical
  let s := Finset.univ.image (worstAction m (worstValue g ms) x)
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  have hw : (worstValue g (m :: ms) x) ∈ s := Finset.min'_mem s hs
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hw
  exact ⟨⟨a, ha⟩, fun _ ⟨b, hb⟩ => hb ▸ Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩

/-- A positive lower bound for every nonzero transition probability in a finite model. -/
def positiveTransitionBound (δ : ℝ) : List (Stage.{u, v} S) → Prop
  | [] => True
  | m :: ms =>
    (∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y →
        δ ≤ (m.transition x a).weight y) ∧ positiveTransitionBound δ ms

theorem positiveTransitionBound_mono {δ δ' : ℝ} (hδ : δ' ≤ δ) {ms : List (Stage.{u, v} S)}
    (h : positiveTransitionBound δ ms) : positiveTransitionBound δ' ms := by
  induction ms with
  | nil => trivial
  | cons m ms ih => exact ⟨fun x a y hy => hδ.trans (h.1 x a y hy), ih h.2⟩

/-- Math Workspace anchor: h-1f86843b277c804f

The same positive weight lower bound applies to every suffix of the model. -/
theorem positiveTransitionBound_drop {δ : ℝ} {ms : List (Stage.{u, v} S)}
    (h : positiveTransitionBound δ ms) (n : ℕ) : positiveTransitionBound δ (ms.drop n) := by
  induction n generalizing ms with
  | zero => exact h
  | succ n ih =>
    cases ms with
    | nil => trivial
    | cons m ms => exact ih h.2

/-- Math Workspace anchor: h-1f86843b277c804f

A single strictly positive lower bound is available for all positive transition weights. -/
theorem exists_positiveTransitionBound (ms : List (Stage.{u, v} S)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ positiveTransitionBound δ ms := by
  classical
  induction ms with
  | nil => exact ⟨1, zero_lt_one, le_rfl, trivial⟩
  | cons m ms ih =>
    obtain ⟨δ, hδ, hδ₁, htail⟩ := ih
    let w (i : (Σ x : S, m.Action x) × S) := (m.transition i.1.1 i.1.2).weight i.2
    let d := insert δ ((Finset.univ.image w).filter (fun z => 0 < z))
    have hd : d.Nonempty := ⟨δ, Finset.mem_insert_self _ _⟩
    let e := d.min' hd
    have hem : e ∈ d := Finset.min'_mem d hd
    have heδ : e ≤ δ := Finset.min'_le d δ (Finset.mem_insert_self _ _)
    have hepos : 0 < e := by
      rcases Finset.mem_insert.mp hem with he | he
      · simpa only [he] using hδ
      · exact (Finset.mem_filter.mp he).2
    refine ⟨e, hepos, heδ.trans hδ₁, ⟨fun x a y hy => ?_, positiveTransitionBound_mono heδ htail⟩⟩
    exact Finset.min'_le d _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem w (Finset.mem_univ (⟨x, a⟩, y)), hy⟩))

/-- Math Workspace anchor: h-1f86843b277c804f

There is at most one logarithmic mass penalty per remaining stage. -/
theorem riskValue_worstValue_bound {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (g : S → ℝ)
    {ms : List (Stage.{u, v} S)} (hprob : positiveTransitionBound δ ms) (x : S) :
    worstValue g ms x + (ms.length : ℝ) * (Real.log δ / θ) ≤ riskValue θ g ms x ∧
      riskValue θ g ms x ≤ worstValue g ms x := by
  induction ms generalizing x with
  | nil => simp [worstValue, riskValue_terminal hθ]
  | cons m ms ih =>
    let e := (ms.length : ℝ) * (Real.log δ / θ)
    let c (a : m.Action x) := m.cost x a + supportMaximum (m.transition x a) (worstValue g ms)
    let d (a : m.Action x) := m.cost x a +
      certaintyEquivalent (m.transition x a) θ (riskValue θ g ms)
    have hd (a : m.Action x) : c a + (e + Real.log δ / θ) ≤ d a ∧ d a ≤ c a := by
      have he := certaintyEquivalent_support_gap (m.transition x a) hθ hδ (hprob.1 x a) (worstValue g ms)
      have hlu := certaintyEquivalent_mono (m.transition x a) hθ (fun y => (ih hprob.2 y).1)
      have hru := certaintyEquivalent_mono (m.transition x a) hθ (fun y => (ih hprob.2 y).2)
      rw [certaintyEquivalent_shift (m.transition x a) hθ] at hlu
      unfold c d
      constructor <;> linarith only [he.1, he.2, hlu, hru]
    have hc : IsLeast (Set.range c) (worstValue g (m :: ms) x) := worstValue_Bellman g m ms x
    have hmin : IsLeast (Set.range d) (riskValue θ g (m :: ms) x) := riskValue_Bellman hθ g m ms x
    obtain ⟨a, ha⟩ := hc.1
    obtain ⟨b, hb⟩ := hmin.1
    have hlow := hc.2 (show c b ∈ Set.range c from ⟨b, rfl⟩)
    have hhigh := hmin.2 (show d a ∈ Set.range d from ⟨a, rfl⟩)
    refine ⟨?_, hhigh.trans ((hd a).2.trans ha.le)⟩
    have hm : (((m :: ms).length : ℕ) : ℝ) * (Real.log δ / θ) = e + Real.log δ / θ := by
      simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, e]
    rw [hm, ← hb]
    exact (add_le_add hlow le_rfl).trans (hd b).1

/-- Math Workspace anchor: h-1f86843b277c804f

The actual optimal risk value converges to worst-case dynamic programming at large risk. -/
theorem riskValue_tendsto_worstValue (g : S → ℝ) (ms : List (Stage.{u, v} S)) (x : S) :
    Tendsto (fun θ => riskValue θ g ms x) atTop (𝓝 (worstValue g ms x)) := by
  obtain ⟨δ, hδ, _, hd⟩ := exists_positiveTransitionBound ms
  have hlow : Tendsto (fun θ : ℝ => worstValue g ms x + (ms.length : ℝ) * (Real.log δ / θ))
      atTop (𝓝 (worstValue g ms x)) := by
    have he : Tendsto (fun θ : ℝ => Real.log δ / θ) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (Real.log δ)
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (he.const_mul (ms.length : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    exact (riskValue_worstValue_bound hθ hδ g hd x).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    exact (riskValue_worstValue_bound hθ hδ g hd x).2

end

end MathLibrary.StochasticControl.ExponentialRisk

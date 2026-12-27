import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Order.LiminfLimsup

/-!
# Mathlib reuse: lower semicontinuity of abstract metric curve length

The extended interval variation is the same exact strict-endpoint
partition supremum verified in CurveLengthAdditiveReuse. Standard Mathlib
lower semicontinuity applies even to pointwise convergence on the interval.
-/

open Set Filter Topology
open scoped ENNReal UniformConvergence

variable {X : Type*} [MetricSpace X]

-- The exact uniform-convergence theorem, with an extended liminf.
example {a b : ℝ} {γ : ℝ → X} {γn : ℕ → ℝ → X}
    (h : TendstoUniformlyOn γn γ atTop (Icc a b)) :
    eVariationOn γ (Icc a b) ≤
      liminf (fun n => eVariationOn (γn n) (Icc a b)) atTop := by
  apply (le_liminf_iff).mpr
  intro v hv
  exact eVariationOn.lowerSemicontinuous_aux (fun t ht => h.tendsto_at ht) hv

-- The stronger pointwise-convergence result used in the original proof.
example {a b : ℝ} {γ : ℝ → X} {γn : ℕ → ℝ → X}
    (h : ∀ t ∈ Icc a b, Tendsto (fun n => γn n t) atTop (𝓝 (γ t))) :
    eVariationOn γ (Icc a b) ≤
      liminf (fun n => eVariationOn (γn n) (Icc a b)) atTop := by
  exact (le_liminf_iff).mpr fun _ hv => eVariationOn.lowerSemicontinuous_aux h hv

-- Infinite limit-length forces an actual infinite extended liminf.
example {a b : ℝ} {γ : ℝ → X} {γn : ℕ → ℝ → X}
    (h : TendstoUniformlyOn γn γ atTop (Icc a b))
    (hinf : eVariationOn γ (Icc a b) = ⊤) :
    liminf (fun n => eVariationOn (γn n) (Icc a b)) atTop = ⊤ := by
  apply top_le_iff.mp
  rw [← hinf]
  exact (le_liminf_iff).mpr fun _ hv =>
    eVariationOn.lowerSemicontinuous_aux (fun t ht => h.tendsto_at ht) hv

-- Actual finite real-valued partition sums converge, even pointwise.
example {a b : ℝ} {γ : ℝ → X} {γn : ℕ → ℝ → X}
    (h : ∀ t ∈ Icc a b, Tendsto (fun n => γn n t) atTop (𝓝 (γ t)))
    (k : ℕ) (u : ℕ → ℝ) (hu : ∀ i ≤ k, u i ∈ Icc a b) :
    Tendsto (fun n => ∑ i ∈ Finset.range k, dist (γn n (u i)) (γn n (u (i+1))))
      atTop (𝓝 (∑ i ∈ Finset.range k, dist (γ (u i)) (γ (u (i+1))))) := by
  apply tendsto_finset_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact (h (u i) (hu i hi'.le)).dist (h (u (i+1)) (hu (i+1) hi'))

-- Lower semicontinuity in the actual topology of uniform convergence on the closed interval.
example (a b : ℝ) :
    LowerSemicontinuous (fun f : ℝ →ᵤ[{Icc a b}] X => eVariationOn f (Icc a b)) :=
  eVariationOn.lowerSemicontinuous_uniformOn (Icc a b)

-- Actual subtype-domain curves: ambient extensions agree with every source
-- curve on its original domain, and satisfy the same exact liminf bound.
example {a b : ℝ} (hab : a ≤ b) {γ : Icc a b → X}
    {γn : ℕ → Icc a b → X} (h : TendstoUniformly γn γ atTop) :
    ∃ (f : ℝ → X) (fn : ℕ → ℝ → X),
      (∀ t : Icc a b, f t = γ t) ∧
      (∀ n (t : Icc a b), fn n t = γn n t) ∧
      eVariationOn f (Icc a b) ≤ liminf (fun n => eVariationOn (fn n) (Icc a b)) atTop := by
  classical
  let f (x : ℝ) := if hx : x ∈ Icc a b then γ ⟨x, hx⟩ else γ ⟨a, le_rfl, hab⟩
  let fn (n : ℕ) (x : ℝ) :=
    if hx : x ∈ Icc a b then γn n ⟨x, hx⟩ else γn n ⟨a, le_rfl, hab⟩
  have hf (t : Icc a b) : f t = γ t := by
    dsimp only [f]
    rw [dif_pos t.property]
  have hfn (n : ℕ) (t : Icc a b) : fn n t = γn n t := by
    dsimp only [fn]
    rw [dif_pos t.property]
  refine ⟨f, fn, hf, hfn, ?_⟩
  have hp : ∀ t ∈ Icc a b, Tendsto (fun n => fn n t) atTop (𝓝 (f t)) := by
    intro t ht
    simpa only [hf ⟨t, ht⟩, hfn _ ⟨t, ht⟩] using h.tendsto_at ⟨t, ht⟩
  exact (le_liminf_iff).mpr fun _ hv => eVariationOn.lowerSemicontinuous_aux hp hv

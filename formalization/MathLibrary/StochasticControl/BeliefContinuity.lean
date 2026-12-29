import MathLibrary.StochasticControl.BeliefKernel
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! The finite probability simplex and continuity of observation-weighted continuation values. -/

open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.PartialObservation

open Filter
open AverageCost (distribution_eq_of_weights)

noncomputable section

variable {S A O : Type*} [Fintype S] [Fintype O]

instance distributionTopology : TopologicalSpace (Distribution S) :=
  TopologicalSpace.induced Distribution.weight inferInstance

theorem continuous_weights : Continuous (Distribution.weight : Distribution S → S → ℝ) :=
  continuous_induced_dom

theorem continuous_weight (x : S) : Continuous fun b : Distribution S => b.weight x :=
  (continuous_apply x).comp continuous_weights

def simplexHomeomorph : Distribution S ≃ₜ stdSimplex ℝ S where
  toFun b := ⟨b.weight, b.nonneg, b.sum_eq_one⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := distribution_eq_of_weights fun _ => rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_weights.subtype_mk _
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val

instance distributionCompact : CompactSpace (Distribution S) :=
  simplexHomeomorph.symm.compactSpace

instance distributionT2 : T2Space (Distribution S) :=
  simplexHomeomorph.symm.t2Space

theorem tendsto_belief_iff_coordinates {T : Type*} {l : Filter T} {f : T → Distribution S} {b : Distribution S} :
    Tendsto f l (𝓝 b) ↔ ∀ x, Tendsto (fun t => (f t).weight x) l (𝓝 (b.weight x)) := by
  change Tendsto f l (@nhds _ (TopologicalSpace.induced Distribution.weight _) b) ↔ _
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

theorem continuous_mean (v : S → ℝ) : Continuous fun b : Distribution S => b.mean v := by
  unfold Distribution.mean
  exact continuous_finset_sum _ fun x _ => (continuous_weight x).mul continuous_const

theorem nextMass_continuous (K : Kernel S A O) (a : A) (y : S) (o : O) :
    Continuous fun b => nextMass K b a y o :=
  continuous_mean fun x => (K x a).weight (y, o)

theorem observationMass_continuous (K : Kernel S A O) (a : A) (o : O) :
    Continuous fun b => observationMass K b a o := by
  unfold observationMass
  exact continuous_finset_sum _ fun y _ => nextMass_continuous K a y o

theorem posterior_continuousAt_of_pos (K : Kernel S A O) (fallback b : Distribution S) (a : A) (o : O)
    (hp : 0 < observationMass K b a o) : ContinuousAt (fun q => posterior K fallback q a o) b := by
  apply tendsto_belief_iff_coordinates.2
  intro y
  have hr := (observationMass_continuous K a o).continuousAt (x := b)
  have he : ∀ᶠ q in 𝓝 b, 0 < observationMass K q a o := continuousAt_const.eventually_lt hr hp
  refine ((nextMass_continuous K a y o).continuousAt.div hr hp.ne').congr_of_eventuallyEq ?_
  filter_upwards [he] with q hq
  exact posterior_weight_of_pos K fallback q a o hq y

def weightedContinuation (K : Kernel S A O) (fallback : Distribution S) (V : Distribution S → ℝ)
    (b : Distribution S) (a : A) (o : O) : ℝ :=
  observationMass K b a o * V (posterior K fallback b a o)

theorem weightedContinuation_of_zero (K : Kernel S A O) (fallback : Distribution S) (V : Distribution S → ℝ)
    (b : Distribution S) (a : A) (o : O) (hz : observationMass K b a o = 0) :
    weightedContinuation K fallback V b a o = 0 := by
  simp [weightedContinuation, hz]

theorem weightedContinuation_fallback_irrelevant (K : Kernel S A O) (d d' : Distribution S)
    (V : Distribution S → ℝ) (b : Distribution S) (a : A) (o : O) :
    weightedContinuation K d V b a o = weightedContinuation K d' V b a o := by
  rcases (observationMass_nonneg K b a o).eq_or_lt with hz | hp
  · rw [weightedContinuation_of_zero K d V b a o hz.symm,
      weightedContinuation_of_zero K d' V b a o hz.symm]
  · have he : posterior K d b a o = posterior K d' b a o := by
      apply distribution_eq_of_weights
      intro x
      rw [posterior_weight_of_pos K d b a o hp, posterior_weight_of_pos K d' b a o hp]
    simp only [weightedContinuation, he]

theorem weightedContinuation_bound (K : Kernel S A O) (fallback : Distribution S) (V : Distribution S → ℝ)
    (hV : Continuous V) (a : A) (o : O) :
    ∃ C : ℝ, ∀ b, |weightedContinuation K fallback V b a o| ≤ observationMass K b a o * C := by
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hV.abs.continuousOn
  refine ⟨C, fun b => ?_⟩
  have hb := observationMass_nonneg K b a o
  rw [weightedContinuation, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (hC ⟨_, Set.mem_univ _, rfl⟩) hb

theorem weightedContinuation_continuous (K : Kernel S A O) (fallback : Distribution S)
    (V : Distribution S → ℝ) (hV : Continuous V) (a : A) (o : O) :
    Continuous fun b => weightedContinuation K fallback V b a o := by
  apply continuous_iff_continuousAt.2
  intro b
  have hr := (observationMass_continuous K a o).continuousAt (x := b)
  rcases (observationMass_nonneg K b a o).eq_or_lt with hz | hp
  · obtain ⟨C, hC⟩ := weightedContinuation_bound K fallback V hV a o
    rw [ContinuousAt, weightedContinuation_of_zero K fallback V b a o hz.symm,
      tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) hC ?_
    simpa only [Pi.mul_apply, ← hz, zero_mul] using (hr.mul (continuousAt_const (y := C))).tendsto
  · exact hr.mul (hV.continuousAt.comp (posterior_continuousAt_of_pos K fallback b a o hp))

end

end MathLibrary.StochasticControl.PartialObservation

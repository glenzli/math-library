import MathLibrary.StochasticControl.BeliefContinuity
import MathLibrary.StochasticControl.BeliefStepLipschitz
import Mathlib.Topology.Order.Lattice

/-! Compactness in Hilbert distance and exact finite belief-model constants. -/

open Filter
open scoped BigOperators Topology

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (lower_value span upper_value)
open StochasticProcesses (tvDistance)

noncomputable section

universe u v w
variable {S : Type u} [Fintype S] [Nonempty S]

omit [Nonempty S] in
/-- Math Workspace anchor: h-d789955307acaf35

The original coordinate-floor core is a compact subset of the probability simplex. -/
theorem beliefCore_isCompact (δ : ℝ) : IsCompact (beliefCore (S := S) δ) := by
  have he : beliefCore (S := S) δ = ⋂ x : S, {b : Distribution S | δ ≤ b.weight x} := by
    ext b
    simp [beliefCore]
  rw [he]
  exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_weight x)).isCompact

/-- Math Workspace anchor: h-d789955307acaf35

Euclidean-coordinate convergence gives convergence in the fixed-target Hilbert distance. -/
theorem beliefCore_continuous_hilbertDistance {δ : ℝ} (hδ : 0 < δ) (q : beliefCore (S := S) δ) :
    Continuous (fun p : beliefCore (S := S) δ => hilbertDistance p.val.weight q.val.weight) := by
  let u (x : S) (p : beliefCore (S := S) δ) := Real.log (p.val.weight x / q.val.weight x)
  have hlog (x : S) : Continuous (u x) := by
    have hp : Continuous (fun p : beliefCore (S := S) δ => p.val.weight x) :=
      (continuous_weight x).comp continuous_subtype_val
    exact (hp.div_const _).log (fun p => (div_pos (hδ.trans_le (p.2 x)) (hδ.trans_le (q.2 x))).ne')
  unfold hilbertDistance span upper_value lower_value
  exact (Continuous.finset_sup'_apply Finset.univ_nonempty (fun x _ => hlog x)).sub
    (Continuous.finset_inf'_apply Finset.univ_nonempty (fun x _ => hlog x))

/-- A copy of the core on which the distance is the Hilbert distance. -/
@[ext]
structure HilbertBeliefCore (δ : ℝ) where
  belief : beliefCore (S := S) δ

/-- Math Workspace anchor: h-d789955307acaf35

The core is equipped with an actual metric whose distance is precisely the Hilbert distance. -/
@[implicit_reducible]
def beliefCoreHilbertMetric {δ : ℝ} (hδ : 0 < δ) : MetricSpace (HilbertBeliefCore (S := S) δ) where
  dist p q := hilbertDistance p.belief.val.weight q.belief.val.weight
  dist_self p := (hilbertDistance_eq_zero_iff p.belief.val p.belief.val
    (fun x => hδ.trans_le (p.belief.2 x)) (fun x => hδ.trans_le (p.belief.2 x))).mpr rfl
  dist_comm p q := hilbertDistance_comm
    (fun x => hδ.trans_le (p.belief.2 x)) (fun x => hδ.trans_le (q.belief.2 x))
  dist_triangle p q r := hilbertDistance_triangle (fun x => hδ.trans_le (p.belief.2 x))
    (fun x => hδ.trans_le (q.belief.2 x)) (fun x => hδ.trans_le (r.belief.2 x))
  eq_of_dist_eq_zero {p q} hh := HilbertBeliefCore.ext (Subtype.ext
    ((hilbertDistance_eq_zero_iff p.belief.val q.belief.val
      (fun x => hδ.trans_le (p.belief.2 x)) (fun x => hδ.trans_le (q.belief.2 x))).mp hh))

/-- Math Workspace anchor: h-d789955307acaf35

The natural map from the coordinate core to the Hilbert metric core is continuous. -/
theorem beliefCore_toHilbert_continuous {δ : ℝ} (hδ : 0 < δ) :
    letI := beliefCoreHilbertMetric (S := S) hδ
    Continuous (HilbertBeliefCore.mk : beliefCore (S := S) δ → HilbertBeliefCore δ) := by
  letI := beliefCoreHilbertMetric (S := S) hδ
  apply continuous_iff_continuousAt.mpr
  intro q
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hc := ((beliefCore_continuous_hilbertDistance hδ q).continuousAt (x := q)).tendsto
  have hz := (hilbertDistance_eq_zero_iff q.val q.val (fun x => hδ.trans_le (q.2 x))
    (fun x => hδ.trans_le (q.2 x))).mpr rfl
  rw [hz] at hc
  exact hc.eventually (eventually_lt_nhds hε)

/-- Math Workspace anchor: h-d789955307acaf35

The core with the actual Hilbert metric is compact. -/
theorem beliefCoreHilbertMetric_compact {δ : ℝ} (hδ : 0 < δ) :
    letI := beliefCoreHilbertMetric (S := S) hδ
    CompactSpace (HilbertBeliefCore (S := S) δ) := by
  letI := beliefCoreHilbertMetric (S := S) hδ
  letI : CompactSpace (beliefCore (S := S) δ) := isCompact_iff_compactSpace.mp (beliefCore_isCompact δ)
  have hs : Function.Surjective (HilbertBeliefCore.mk : beliefCore (S := S) δ → HilbertBeliefCore δ) :=
    fun ⟨q⟩ => ⟨q, rfl⟩
  have hu : IsCompact (Set.univ : Set (beliefCore (S := S) δ)) := isCompact_univ
  have hc := beliefCore_toHilbert_continuous (S := S) hδ
  exact ⟨by simpa only [Set.image_univ_of_surjective hs] using hu.image hc⟩

/-- Math Workspace anchor: h-d789955307acaf35

The Hilbert core and the same core in the simplex topology are homeomorphic. -/
def beliefCoreHilbertHomeomorph {δ : ℝ} (hδ : 0 < δ) :
    letI := beliefCoreHilbertMetric (S := S) hδ
    (beliefCore (S := S) δ) ≃ₜ HilbertBeliefCore (S := S) δ := by
  letI := beliefCoreHilbertMetric (S := S) hδ
  letI : CompactSpace (beliefCore (S := S) δ) := isCompact_iff_compactSpace.mp (beliefCore_isCompact δ)
  let e : (beliefCore (S := S) δ) ≃ HilbertBeliefCore (S := S) δ :=
    ⟨HilbertBeliefCore.mk, HilbertBeliefCore.belief, fun _ => rfl, fun ⟨_⟩ => rfl⟩
  have hc : Continuous e := beliefCore_toHilbert_continuous hδ
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

variable {A : Type v} {O : Type w} [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]

/-- Math Workspace anchor: h-d789955307acaf35

The stated observation floor is the minimum over the finite original model. -/
def observationLikelihoodFloor (G : A → S → Distribution O) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun t : A × S × O => (G t.1 t.2.1).weight t.2.2)

/-- Math Workspace anchor: h-d789955307acaf35

The global observation minimum is attained and positive under the original assumptions. -/
theorem observationLikelihoodFloor_attained (G : A → S → Distribution O)
    (hG : ∀ a y o, 0 < (G a y).weight o) :
    0 < observationLikelihoodFloor G ∧
      (∃ a y o, (G a y).weight o = observationLikelihoodFloor G) ∧
      ∀ a y o, observationLikelihoodFloor G ≤ (G a y).weight o := by
  let w (t : A × S × O) := (G t.1 t.2.1).weight t.2.2
  obtain ⟨⟨a, y, o⟩, _, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  change observationLikelihoodFloor G = (G a y).weight o at he
  refine ⟨he.symm ▸ hG a y o, ⟨a, y, o, he.symm⟩, fun a y o => ?_⟩
  exact Finset.inf'_le w (Finset.mem_univ ((a, y, o) : A × S × O))

/-- Math Workspace anchor: h-d789955307acaf35

The mixing coefficient is the largest total variation of any two rows over all actions. -/
def beliefMixingCoefficient (P : A → S → Distribution S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t : A × S × S => tvDistance (P t.1 t.2.1).weight (P t.1 t.2.2).weight)

/-- Math Workspace anchor: h-d789955307acaf35

The original global row diameter is attained. -/
theorem beliefMixingCoefficient_attained (P : A → S → Distribution S) :
    (∃ a x y, tvDistance (P a x).weight (P a y).weight = beliefMixingCoefficient P) ∧
      ∀ a x y, tvDistance (P a x).weight (P a y).weight ≤ beliefMixingCoefficient P := by
  let f (t : A × S × S) := tvDistance (P t.1 t.2.1).weight (P t.1 t.2.2).weight
  obtain ⟨⟨a, x, y⟩, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨⟨a, x, y, he.symm⟩, fun a x y => Finset.le_sup' f (Finset.mem_univ ⟨a, x, y⟩)⟩

omit [Nonempty O] in
/-- Math Workspace anchor: h-d789955307acaf35

The original coefficient controls the actual prediction and observation-law total variations. -/
theorem productObservationKernel_tv_mixingCoefficient (P : A → S → Distribution S) (G : A → S → Distribution O)
    (p q : Distribution S) (a : A) :
    let K := productObservationKernel P G
    tvDistance (prediction K p a).weight (prediction K q a).weight ≤
      beliefMixingCoefficient P * tvDistance p.weight q.weight ∧
    tvDistance (observationLaw K p a).weight (observationLaw K q a).weight ≤
      beliefMixingCoefficient P * tvDistance p.weight q.weight :=
  ⟨productObservationKernel_prediction_tv_le P G p q a ((beliefMixingCoefficient_attained P).2 a),
    productObservationKernel_observation_tv_le P G p q a ((beliefMixingCoefficient_attained P).2 a)⟩

end

end MathLibrary.StochasticControl.PartialObservation

import MathLibrary.DifferentialGeometry.WeightedIndexSquare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

namespace MathLibrary.DifferentialGeometry.StrictWeightedDiameter
open Set Filter MeasureTheory
open scoped Topology
open MathLibrary.DifferentialGeometry.WeightedIndexSquare
noncomputable section

theorem numerical_model : (5:ℝ)/(6-1)=1 ∧ (6:ℝ)-3=3 ∧
    Real.pi/Real.sqrt (5/(6-1))=Real.pi := by norm_num

/-- The actual zero sine-test model energy at the prospective endpoint. -/
theorem sine_energy_zero :
    (∫ t in 0..Real.pi,(deriv Real.sin t)^2-1*(Real.sin t)^2)=0 := by
  simp only [Real.deriv_sin,one_mul,integral_cos_sq_sub_sin_sq,Real.sin_pi,Real.sin_zero,zero_mul,sub_self]

/-- The preceding index trace formula forces the extra finite-dimensional
square integral to be zero on a segment of length π. -/
theorem forced_square_zero (ric F : ℝ→ℝ) (hric : Continuous ric) (hF : ContDiff ℝ 2 F)
    (hRic : ∀ t∈Icc (0:ℝ) Real.pi,5≤effectiveRicci 3 6 ric F t)
    (hindex : 0 ≤ indexTrace 3 ric Real.sin Real.pi) :
    (∫ t in 0..Real.pi,(deriv F t*Real.sin t+3*Real.cos t)^2)=0 := by
  have hRic' : ∀ t∈Icc (0:ℝ) Real.pi,(6-1)*1≤effectiveRicci 3 6 ric F t := by
    intro t ht
    linarith [hRic t ht]
  have H := index_upper 3 (N:=6) (κ:=1) (l:=Real.pi) (by norm_num) Real.pi_pos.le
    ric F Real.sin hric hF Real.contDiff_sin Real.sin_zero Real.sin_pi hRic'
  rw [sine_energy_zero] at H
  norm_num [Real.deriv_sin] at H
  have hnon : 0≤(∫ t in 0..Real.pi,(deriv F t*Real.sin t+3*Real.cos t)^2) := by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro t _
    exact sq_nonneg _
  linarith

/-- A genuine nonnegative continuous square with zero integral vanishes
on the interior. The actual cotangent quotient follows by division by
positive sin t, only on 0<t<π. -/
theorem square_forces_cotangent (F : ℝ→ℝ) (hF : ContDiff ℝ 2 F)
    (hz : (∫ t in 0..Real.pi,(deriv F t*Real.sin t+3*Real.cos t)^2)=0) :
    ∀ t∈Ioo (0:ℝ) Real.pi,deriv F t=(-3*Real.cos t)/Real.sin t := by
  let g : ℝ→ℝ := fun t=>(deriv F t*Real.sin t+3*Real.cos t)^2
  have hq := (q_smooth hF).continuous
  have hg : Continuous g := ((hq.mul Real.continuous_sin).add (continuous_const.mul Real.continuous_cos)).pow 2
  have hnon : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) Real.pi)] g := Filter.Eventually.of_forall (fun _=>sq_nonneg _)
  have hae : g =ᵐ[volume.restrict (Ioc (0:ℝ) Real.pi)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae Real.pi_pos.le hnon
      (hg.intervalIntegrable _ _)).mp hz
  have he : EqOn g 0 (Ioc (0:ℝ) Real.pi) :=
    Measure.eqOn_Ioc_of_ae_eq volume hae hg.continuousOn continuous_const.continuousOn
  intro t ht
  have hsq : (deriv F t*Real.sin t+3*Real.cos t)^2=0 := he ⟨ht.1,ht.2.le⟩
  have h0 := sq_eq_zero_iff.mp hsq
  apply (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne').mpr
  linarith

/-- Actual solution of the forced interior ODE, without any assumption
that F extends continuously to either endpoint. -/
def singularWeight (b t : ℝ) : ℝ := b-3*Real.log (Real.sin t)

theorem forced_solution (F : ℝ→ℝ)
    (hF : ∀ t∈Ioo (0:ℝ) Real.pi,DifferentiableAt ℝ F t)
    (hq : ∀ t∈Ioo (0:ℝ) Real.pi,deriv F t=(-3*Real.cos t)/Real.sin t) :
    ∃ b : ℝ,EqOn F (singularWeight b) (Ioo (0:ℝ) Real.pi) := by
  let z : ℝ→ℝ := fun t=>F t+3*Real.log (Real.sin t)
  have hd (t : ℝ) (ht : t∈Ioo (0:ℝ) Real.pi) : HasDerivAt z 0 t := by
    have hp := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hl := (Real.hasDerivAt_log hp.ne').comp t (Real.hasDerivAt_sin t)
    have H := (hF t ht).hasDerivAt.add (hl.const_mul 3)
    change HasDerivAt z _ t at H
    convert H using 1
    rw [hq t ht]
    ring
  obtain ⟨b,hb⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun t ht=>(hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(hd t ht).deriv)
  refine ⟨b,fun t ht=>?_⟩
  have H : z t=b := hb t ht
  unfold z at H
  unfold singularWeight
  linarith

/-- Exact logarithmic blow-up of the true source candidate on the
one-sided approach to zero. -/
theorem singular_blowup (b : ℝ) : Tendsto (singularWeight b) (𝓝[>] (0:ℝ)) atTop := by
  have hπ : ∀ᶠ t in 𝓝[>] (0:ℝ),t<Real.pi :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds Real.pi_pos)
  have hsin : Tendsto Real.sin (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousWithinAt Real.sin (Ioi (0:ℝ)) 0 := Real.continuous_sin.continuousAt.continuousWithinAt
      change Tendsto Real.sin (𝓝[>] (0:ℝ)) (𝓝 (Real.sin 0)) at hc
      simpa only [Real.sin_zero] using hc
    · filter_upwards [self_mem_nhdsWithin,hπ] with t ht hlt
      exact Real.sin_pos_of_pos_of_lt_pi ht hlt
  have H := Real.tendsto_log_nhdsGT_zero.comp hsin
  have H' := tendsto_atTop_add_const_left _ b (H.atBot_mul_const_of_neg (by norm_num : (-3:ℝ)<0))
  apply H'.congr'
  filter_upwards [] with t
  unfold singularWeight
  simp only [Function.comp_apply]
  ring

theorem no_continuous_endpoint (F : ℝ→ℝ) (b : ℝ)
    (he : EqOn F (singularWeight b) (Ioo (0:ℝ) Real.pi)) : ¬ContinuousAt F 0 := by
  intro h
  have hπ : ∀ᶠ t in 𝓝[>] (0:ℝ),t<Real.pi :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds Real.pi_pos)
  have H : Tendsto F (𝓝[>] (0:ℝ)) atTop := (singular_blowup b).congr' (by
    filter_upwards [self_mem_nhdsWithin,hπ] with t ht hlt
    exact (he ⟨ht,hlt⟩).symm)
  exact not_tendsto_nhds_of_tendsto_atTop H (F 0) h.continuousWithinAt

theorem no_pi_segment (ric F : ℝ→ℝ) (hric : Continuous ric) (hF : ContDiff ℝ 2 F)
    (hRic : ∀ t∈Icc (0:ℝ) Real.pi,5≤effectiveRicci 3 6 ric F t)
    (hindex : 0 ≤ indexTrace 3 ric Real.sin Real.pi) : False := by
  have hq := square_forces_cotangent F hF (forced_square_zero ric F hric hF hRic hindex)
  obtain ⟨b,hb⟩ := forced_solution F (fun t _=>hF.differentiable (by norm_num) t) hq
  exact no_continuous_endpoint F b hb hF.continuous.continuousAt

/-- A source minimizing unit-speed segment in the actual metric, with
its true smooth restricted weight and scalar Ricci read. The nonnegative
trace identity (51.2) is supplied for every initial minimizing subsegment.
This is the explicit antecedent from the earlier Riemannian geometry,
not a claim to construct the general Levi-Civita connection or index form. -/
def SourceSegment {M : Type*} [PseudoMetricSpace M] (f : M→ℝ) (x y : M)
    (γ : ℝ→M) (ric : ℝ→ℝ) : Prop :=
  γ 0=x ∧ γ (dist x y)=y ∧
  (∀ s∈Icc (0:ℝ) (dist x y),∀ t∈Icc (0:ℝ) (dist x y),dist (γ s) (γ t)=|s-t|) ∧
  ContDiff ℝ 2 (f∘γ) ∧ Continuous ric ∧
  (∀ t∈Icc (0:ℝ) (dist x y),5≤effectiveRicci 3 6 ric (f∘γ) t) ∧
  ∀ l : ℝ, 0 ≤ l → l ≤ dist x y → ∀ φ : ℝ→ℝ, ContDiff ℝ 1 φ → φ 0=0 → φ l=0 →
    0 ≤ indexTrace 3 ric φ l

theorem distance_strict {M : Type*} [PseudoMetricSpace M] (f : M→ℝ) (x y : M)
    (γ : ℝ→M) (ric : ℝ→ℝ) (hseg : SourceSegment f x y γ ric) : dist x y<Real.pi := by
  obtain ⟨_,_,_,hF,hric,hRic,hindex⟩ := hseg
  by_contra! H
  exact no_pi_segment ric (f∘γ) hric hF (fun t ht=>hRic t ⟨ht.1,ht.2.trans H⟩)
    (hindex Real.pi Real.pi_pos.le H Real.sin Real.contDiff_sin Real.sin_zero Real.sin_pi)

/-- True compactness and strict diameter from the already established
proper metric and minimizing-segment antecedents. Once all distances
are <π, compactness is obtained from the closed ball, and compactness
of the product gives a genuinely attained maximum. -/
theorem diameter_strict {M : Type*} [PseudoMetricSpace M] [ProperSpace M] [Nonempty M]
    (f : M→ℝ) (hseg : ∀ x y : M,∃ γ ric,SourceSegment f x y γ ric) :
    IsCompact (univ : Set M) ∧ Metric.diam (univ : Set M)<Real.pi := by
  have hdist (x y : M) : dist x y<Real.pi := by
    obtain ⟨γ,ric,hγ⟩ := hseg x y
    exact distance_strict f x y γ ric hγ
  let o : M := Classical.choice inferInstance
  have hball : Metric.closedBall o Real.pi=(univ : Set M) := by
    ext x
    simp only [Metric.mem_closedBall,mem_univ]
    exact iff_true_intro (hdist x o).le
  have hc : IsCompact (univ : Set M) := hball ▸ isCompact_closedBall o Real.pi
  have hpair : IsCompact (univ : Set (M×M)) := by simpa using hc.prod hc
  obtain ⟨p,_,hp⟩ := hpair.exists_isMaxOn (Set.univ_nonempty : (univ : Set (M×M)).Nonempty)
    (continuous_dist.continuousOn : ContinuousOn (fun p : M×M=>dist p.1 p.2) univ)
  have hD : Metric.diam (univ : Set M)≤dist p.1 p.2 :=
    Metric.diam_le_of_forall_dist_le dist_nonneg (fun x _ y _=>hp (mem_univ (x,y)))
  exact ⟨hc,hD.trans_lt (hdist p.1 p.2)⟩

/-- Math Workspace anchor: h-db9e922e146351fc
Exercise 51.2: numerical model radius, strict actual diameter in the
source geometric setting, and the full singular-weight solution and
blow-up mechanism, proved independently of the contradiction. -/
theorem original_exercise {M : Type*} [PseudoMetricSpace M] [ProperSpace M] [Nonempty M]
    (f : M→ℝ) (hseg : ∀ x y : M,∃ γ ric,SourceSegment f x y γ ric) :
    (5:ℝ)/(6-1)=1 ∧ (6:ℝ)-3=3 ∧ Real.pi/Real.sqrt (5/(6-1))=Real.pi ∧
    IsCompact (univ : Set M) ∧ Metric.diam (univ : Set M)<Real.pi ∧
    (∀ (F : ℝ→ℝ), (∀ t∈Ioo (0:ℝ) Real.pi,DifferentiableAt ℝ F t) →
      (∀ t∈Ioo (0:ℝ) Real.pi,deriv F t=(-3*Real.cos t)/Real.sin t) →
      ∃ b : ℝ,EqOn F (singularWeight b) (Ioo (0:ℝ) Real.pi) ∧
        Tendsto (singularWeight b) (𝓝[>] (0:ℝ)) atTop ∧ ¬ContinuousAt F 0) := by
  have hD := diameter_strict f hseg
  refine ⟨numerical_model.1,numerical_model.2.1,numerical_model.2.2,hD.1,hD.2,?_⟩
  intro F hF hq
  obtain ⟨b,hb⟩ := forced_solution F hF hq
  exact ⟨b,hb,singular_blowup b,no_continuous_endpoint F b hb⟩

end
end MathLibrary.DifferentialGeometry.StrictWeightedDiameter

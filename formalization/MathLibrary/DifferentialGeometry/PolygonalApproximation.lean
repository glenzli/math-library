import MathLibrary.DifferentialGeometry.C1Arclength
import Mathlib.Topology.UniformSpace.HeineCantor

namespace MathLibrary.DifferentialGeometry.PolygonalApproximation

open Set MeasureTheory Filter
open scoped Interval BigOperators Topology

open MathLibrary.DifferentialGeometry.C1Arclength (arclength)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- All nodes numbered from 0 through n; nodes after n are immaterial. -/
structure Partition (a b : ℝ) where
  n : ℕ
  point : ℕ → ℝ
  first : point 0 = a
  last : point n = b
  strict : StrictMonoOn point (Iic n)

namespace Partition

theorem point_mem {a b : ℝ} (P : Partition a b) {k : ℕ} (hk : k ≤ P.n) :
    P.point k ∈ Icc a b := by
  constructor
  · calc
      a = P.point 0 := P.first.symm
      _ ≤ P.point k := P.strict.monotoneOn (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr hk) (Nat.zero_le _)
  · calc
      P.point k ≤ P.point P.n := P.strict.monotoneOn (mem_Iic.mpr hk) (mem_Iic.mpr le_rfl) hk
      _ = b := P.last

theorem step_pos {a b : ℝ} (P : Partition a b) {k : ℕ} (hk : k < P.n) :
    P.point k < P.point (k+1) :=
  P.strict hk.le (Nat.succ_le_of_lt hk) (Nat.lt_succ_self _)

theorem segment_sub {a b : ℝ} (P : Partition a b) {k : ℕ} (hk : k < P.n) :
    Icc (P.point k) (P.point (k+1)) ⊆ Icc a b :=
  Icc_subset_Icc (P.point_mem hk.le).1 (P.point_mem (Nat.succ_le_of_lt hk)).2

/-- The true polygonal chord sum. -/
noncomputable def chord_sum {a b : ℝ} (P : Partition a b) (γ : ℝ → E) : ℝ :=
  ∑ k ∈ Finset.range P.n, ‖γ (P.point (k+1)) - γ (P.point k)‖

/-- Every interval of a finite partition is shorter than δ. -/
def mesh_lt {a b : ℝ} (P : Partition a b) (δ : ℝ) : Prop :=
  ∀ k < P.n, P.point (k+1) - P.point k < δ

theorem sum_width {a b : ℝ} (P : Partition a b) :
    (∑ k ∈ Finset.range P.n, (P.point (k+1) - P.point k)) = b-a := by
  rw [Finset.sum_range_sub, P.last, P.first]

/-- Equal subdivisions yield a partition of arbitrarily small mesh. -/
theorem exists_small_mesh {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ P : Partition a b, P.mesh_lt δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  have hquot : 0 < (b-a)/δ := div_pos (sub_pos.mpr hab) hδ
  have hnpos : 0 < (n : ℝ) := hquot.trans hn
  have hwidth : (b-a)/(n : ℝ) < δ := by
    apply (div_lt_iff₀ hnpos).2
    have h := (div_lt_iff₀ hδ).1 hn
    simpa [mul_comm] using h
  let p : ℕ → ℝ := fun k => a + (k : ℝ) * ((b-a)/(n : ℝ))
  have hpos : 0 < (b-a)/(n : ℝ) := div_pos (sub_pos.mpr hab) hnpos
  let P : Partition a b :=
    { n := n
      point := p
      first := by simp [p]
      last := by
        dsimp [p]
        field_simp
        ring
      strict := by
        intro i hi j hj hij
        have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
        dsimp [p]
        exact add_lt_add_right (mul_lt_mul_of_pos_right hij' hpos) _ }
  refine ⟨P, ?_⟩
  intro k hk
  change p (k+1) - p k < δ
  simp only [p, Nat.cast_add, Nat.cast_one]
  linarith

end Partition

private theorem integral_velocity_on_segment {γ v : ℝ → E} {a b x y : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hxy : x ≤ y) (hsub : Icc x y ⊆ Icc a b) :
    (∫ t in x..y, v t) = γ y - γ x := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy ?_ ?_
    ((hv.mono hsub).intervalIntegrable_of_Icc hxy)
  · exact fun t ht => ((hγ t (hsub ht)).mono hsub).continuousWithinAt
  · intro t ht
    exact ((hγ t (hsub (Ioo_subset_Icc_self ht))).mono (Ioo_subset_Icc_self.trans hsub)).hasDerivAt
      (Ioo_mem_nhds ht.1 ht.2)

private theorem segment_chord_le {γ v : ℝ → E} {a b x y : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hxy : x ≤ y) (hsub : Icc x y ⊆ Icc a b) :
    ‖γ y - γ x‖ ≤ arclength v x y := by
  rw [← integral_velocity_on_segment hγ hv hxy hsub]
  exact intervalIntegral.norm_integral_le_integral_norm hxy

private theorem small_segment_error {γ v : ℝ → E} {a b x y e : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (hxy : x ≤ y) (hsub : Icc x y ⊆ Icc a b)
    (he : ∀ t ∈ Icc x y, ‖v t - v x‖ ≤ e) :
    arclength v x y - ‖γ y - γ x‖ ≤ 2 * e * (y - x) := by
  have hvi : IntervalIntegrable v volume x y := (hv.mono hsub).intervalIntegrable_of_Icc hxy
  have hI := integral_velocity_on_segment hγ hv hxy hsub
  have hconst : IntervalIntegrable (fun _ : ℝ => v x) volume x y :=
    intervalIntegrable_const
  have hdiff : (∫ t in x..y, v t - v x) = (γ y - γ x) - (y-x) • v x := by
    rw [intervalIntegral.integral_sub hvi hconst, intervalIntegral.integral_const, hI]
  have herr : ‖(γ y - γ x) - (y-x) • v x‖ ≤ e * (y-x) := by
    rw [← hdiff]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => v t - v x) (a := x) (b := y) (C := e) (fun t ht =>
        he t (by
          rw [uIoc_of_le hxy] at ht
          exact Ioc_subset_Icc_self ht)))
  have hre : (y-x) * ‖v x‖ - ‖γ y - γ x‖ ≤ e * (y-x) := by
    have hh := norm_sub_norm_le ((y-x) • v x) (γ y - γ x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
    have hh' : ‖(y-x) • v x - (γ y - γ x)‖ ≤ e * (y-x) := by
      calc
        _ = ‖(γ y - γ x) - (y-x) • v x‖ := norm_sub_rev _ _
        _ ≤ _ := herr
    exact hh.trans hh'
  have hlen : arclength v x y ≤ (y-x) * (‖v x‖ + e) := by
    have hc := intervalIntegral.integral_mono_on (g := fun _ => ‖v x‖ + e) hxy hvi.norm intervalIntegrable_const
      (fun t ht => by have := norm_sub_norm_le (v t) (v x); linarith [he t ht])
    simpa [arclength, intervalIntegral.integral_const, mul_add] using hc
  linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem sum_lengths {v : ℝ → E} {a b : ℝ}
    (hv : ContinuousOn v (Icc a b)) (P : Partition a b) :
    ∑ k ∈ Finset.range P.n, arclength v (P.point k) (P.point (k+1)) = arclength v a b := by
  unfold arclength
  rw [intervalIntegral.sum_integral_adjacent_intervals, P.first, P.last]
  exact fun k hk => (hv.norm.mono (P.segment_sub hk)).intervalIntegrable_of_Icc (P.step_pos hk).le

/-- Any strict finite partition produces a chord sum no larger than arclength. -/
theorem chord_sum_le {γ v : ℝ → E} {a b : ℝ}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (P : Partition a b) :
    P.chord_sum γ ≤ arclength v a b := by
  rw [← sum_lengths hv P]
  exact Finset.sum_le_sum fun k hk =>
    segment_chord_le hγ hv (P.step_pos (Finset.mem_range.mp hk)).le
      (P.segment_sub (Finset.mem_range.mp hk))

/-- Math Workspace anchor: h-a3fb842247555771
Uniform convergence over all sufficiently fine strict partitions,
without regularity or a particular partition sequence. -/
theorem polygonal_error_uniform {γ v : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ P : Partition a b, P.mesh_lt δ →
      0 ≤ arclength v a b - P.chord_sum γ ∧ arclength v a b - P.chord_sum γ < ε := by
  let e : ℝ := ε / (4*(b-a))
  have hepos : 0 < e := div_pos hε (mul_pos (by norm_num) (sub_pos.mpr hab))
  obtain ⟨δ,hδ,huni⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hv) e hepos
  refine ⟨δ,hδ,fun P hP => ⟨sub_nonneg.mpr (chord_sum_le hγ hv P),?_⟩⟩
  have hseg (k : ℕ) (hk : k < P.n) :
      arclength v (P.point k) (P.point (k+1)) - ‖γ (P.point (k+1)) - γ (P.point k)‖ ≤
        2*e*(P.point (k+1)-P.point k) := by
    refine small_segment_error hγ hv (P.step_pos hk).le (P.segment_sub hk) fun t ht => ?_
    have hdist : dist t (P.point k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_sub_right ht.2 _).trans_lt (hP k hk)
    have hu := huni t (P.segment_sub hk ht) (P.point k) (P.point_mem hk.le) hdist
    simpa only [dist_eq_norm] using hu.le
  have hsum : arclength v a b - P.chord_sum γ ≤ 2*e*(b-a) := by
    rw [← sum_lengths hv P, Partition.chord_sum, ← Finset.sum_sub_distrib,
      ← P.sum_width, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => hseg k (Finset.mem_range.mp hk)
  calc
    _ ≤ 2*e*(b-a) := hsum
    _ = ε/2 := by
      dsimp [e]
      field_simp [ne_of_gt (sub_pos.mpr hab)]
      ring
    _ < ε := half_lt_self hε

/-- Math Workspace anchor: h-a3fb842247555771
The actual integral of speed is the least upper bound of all polygonal sums. -/
theorem polygonal_isLUB {γ v : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) :
    IsLUB (Set.range (fun P : Partition a b => P.chord_sum γ)) (arclength v a b) := by
  constructor
  · rintro _ ⟨P,rfl⟩
    exact chord_sum_le hγ hv P
  · intro z hz
    by_contra! hlt
    have hε : 0 < arclength v a b - z := sub_pos.mpr hlt
    obtain ⟨δ,hδ,hfine⟩ := polygonal_error_uniform hab hγ hv _ hε
    obtain ⟨P,hP⟩ := Partition.exists_small_mesh hab hδ
    have h := (hfine P hP).2
    have hupper := hz (Set.mem_range_self P)
    linarith

/-- Math Workspace anchor: h-a3fb842247555771
The least upper bound equals the real supremum, which exists by the
explicit fine-partition construction and polygonal upper bound. -/
theorem polygonal_sup_eq {γ v : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) :
    sSup (Set.range (fun P : Partition a b => P.chord_sum γ)) = arclength v a b := by
  obtain ⟨P,_⟩ := Partition.exists_small_mesh hab zero_lt_one
  exact (polygonal_isLUB hab hγ hv).csSup_eq ⟨_, Set.mem_range_self P⟩

/-- Math Workspace anchor: h-a3fb842247555771
Along any family of partitions tending to mesh zero, the chord sums
converge to the integral of the speed. -/
theorem polygonal_tendsto {γ v : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) {ι : Type*} {l : Filter ι}
    (P : ι → Partition a b) (hmesh : ∀ δ > 0, ∀ᶠ i in l, (P i).mesh_lt δ) :
    Tendsto (fun i => (P i).chord_sum γ) l (𝓝 (arclength v a b)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hfine⟩ := polygonal_error_uniform hab hγ hv ε hε
  filter_upwards [hmesh δ hδ] with i hi
  have hh := hfine (P i) hi
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hh.1]
  exact hh.2

end MathLibrary.DifferentialGeometry.PolygonalApproximation

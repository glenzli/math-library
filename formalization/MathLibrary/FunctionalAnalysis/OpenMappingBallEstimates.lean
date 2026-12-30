import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Ball estimates in the proof of the open mapping theorem

The first step uses completeness of the target for a linear surjection. The
second step uses completeness of the domain and continuity of the map.
-/

open Filter Function Set
open scoped BigOperators Pointwise Topology

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Rescale the source and target radii by a positive real scalar. -/
theorem ball_subset_closure_image_ball_scale (T : X →ₗ[𝕜] Y) {p q a : ℝ} (ha : 0 < a)
    (h : Metric.ball (0 : Y) q ⊆ closure (T '' Metric.ball (0 : X) p)) :
    Metric.ball (0 : Y) (a * q) ⊆ closure (T '' Metric.ball (0 : X) (a * p)) := by
  let c : 𝕜 := (a : 𝕜)
  have hc : c ≠ 0 := RCLike.ofReal_ne_zero.mpr ha.ne'
  have hcn : ‖c‖ = a := by
    change ‖(a : 𝕜)‖ = a
    rw [RCLike.norm_ofReal, abs_of_pos ha]
  have hX (s : ℝ) : c • Metric.ball (0 : X) s = Metric.ball (0 : X) (a * s) := by
    rw [smul_ball hc, smul_zero, hcn]
  have hY (s : ℝ) : c • Metric.ball (0 : Y) s = Metric.ball (0 : Y) (a * s) := by
    rw [smul_ball hc, smul_zero, hcn]
  rw [← hY, ← hX, image_smul_comm T c _ (T.map_smul c), closure_smul₀' hc]
  exact smul_set_mono h

private theorem sub_mem_closure_image_ball (T : X →ₗ[𝕜] Y) {R : ℝ} {y z : Y}
    (hy : y ∈ closure (T '' Metric.ball (0 : X) R))
    (hz : z ∈ closure (T '' Metric.ball (0 : X) R)) :
    y - z ∈ closure (T '' Metric.ball (0 : X) (2 * R)) := by
  let S := T '' Metric.ball (0 : X) R
  let D : Y × Y → Y := fun p => p.1 - p.2
  have hp : (y, z) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hy, hz⟩
  have hsubset : D '' (S ×ˢ S) ⊆ T '' Metric.ball (0 : X) (2 * R) := by
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := huv.1
    obtain ⟨w, hw, rfl⟩ := huv.2
    refine ⟨x - w, ?_, T.map_sub x w⟩
    rw [Metric.mem_ball, dist_zero_right] at hx hw ⊢
    exact (norm_sub_le x w).trans_lt (by linarith)
  exact closure_mono hsubset
    ((image_closure_subset_closure_image (continuous_fst.sub continuous_snd)) (mem_image_of_mem D hp))

/-- The closure of the image of the open unit ball contains a ball about zero.

Math Workspace anchor: h-f3874cfd5f30a4e5
-/
theorem exists_ball_subset_closure_image_unitBall [CompleteSpace Y]
    (T : X →ₗ[𝕜] Y) (hT : Surjective T) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (0 : Y) ρ ⊆ closure (T '' Metric.ball (0 : X) 1) := by
  let F (n : ℕ) := closure (T '' Metric.ball (0 : X) ((n : ℝ) + 1))
  have hcover : (⋃ n, F n) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := hT y
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    refine mem_iUnion.mpr ⟨n, subset_closure (mem_image_of_mem T ?_)⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨n, p, hp⟩ := nonempty_interior_of_iUnion_of_closed (f := F) (fun _ => isClosed_closure) hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hcentered : Metric.ball (0 : Y) r ⊆ closure (T '' Metric.ball (0 : X) (2 * R)) := by
    intro z hz
    have hzp : z + p ∈ Metric.ball p r := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right] using hz
    simpa only [add_sub_cancel_right] using
      sub_mem_closure_image_ball T (hball hzp) (hball (Metric.mem_ball_self hr))
  have h2R : 0 < 2 * R := by positivity
  have hunit := ball_subset_closure_image_ball_scale T (inv_pos.mpr h2R) hcentered
  rw [inv_mul_cancel₀ h2R.ne'] at hunit
  exact ⟨r / (2 * R), div_pos hr h2R, by simpa only [div_eq_inv_mul] using hunit⟩

/-- Remove the closure using geometrically decreasing corrections in the domain.

Math Workspace anchor: h-5bb7c269865dc984
-/
theorem ball_half_subset_image_unitBall_of_subset_closure [CompleteSpace X]
    (T : X →L[𝕜] Y) {ρ : ℝ} (hρ : 0 < ρ)
    (h : Metric.ball (0 : Y) ρ ⊆ closure (T '' Metric.ball (0 : X) 1)) :
    Metric.ball (0 : Y) (ρ / 2) ⊆ T '' Metric.ball (0 : X) 1 := by
  intro y hy
  let radius (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
  have hpos (n : ℕ) : 0 < radius n := by dsimp [radius]; positivity
  have hsum : Summable radius := summable_geometric_two' 1
  have ht : (∑' n, radius n) = 1 := tsum_geometric_two' 1
  have hstep (n : ℕ) (z : {z : Y // ‖z‖ < ρ * radius n}) :
      ∃ x : X, ‖x‖ < radius n ∧ ‖(z : Y) - T x‖ < ρ * radius (n + 1) := by
    have hscaled := ball_subset_closure_image_ball_scale T.toLinearMap (hpos n) h
    rw [mul_one] at hscaled
    have hz : (z : Y) ∈ Metric.ball (0 : Y) (radius n * ρ) := by
      simpa only [Metric.mem_ball, dist_zero_right, mul_comm (radius n) ρ] using z.property
    obtain ⟨v, ⟨x, hx, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (hscaled hz) _ (mul_pos hρ (hpos (n + 1)))
    exact ⟨x, by simpa only [Metric.mem_ball, dist_zero_right] using hx,
      by simpa only [dist_eq_norm] using hv⟩
  choose correction hsize herr using hstep
  have hy₀ : ‖y‖ < ρ * radius 0 := by
    have hy' : ‖y‖ < ρ / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    dsimp [radius]
    norm_num
    linarith
  let errors : (n : ℕ) → {z : Y // ‖z‖ < ρ * radius n} :=
    Nat.rec ⟨y, hy₀⟩ fun n z => ⟨z.val - T (correction n z), herr n z⟩
  let u (n : ℕ) : X := correction n (errors n)
  have hsize' (n : ℕ) : ‖u n‖ < radius n := hsize n (errors n)
  have hrec (n : ℕ) : (errors (n + 1)).val = (errors n).val - T (u n) := rfl
  have hsu_norm : Summable fun n => ‖u n‖ :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hsize' n).le)
  have hsu : Summable u := hsu_norm.of_norm
  let x : X := ∑' n, u n
  have hx : ‖x‖ < 1 := by
    calc
      ‖x‖ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm hsu_norm
      _ < ∑' n, radius n := hsu_norm.tsum_lt_tsum (fun n => (hsize' n).le) (hsize' 0) hsum
      _ = 1 := ht
  have herr_lim : Tendsto (fun n => (errors n).val) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (errors n).property.le) ?_
    simpa only [mul_zero] using hsum.tendsto_atTop_zero.const_mul ρ
  have hpartial (n : ℕ) : T (∑ i ∈ Finset.range n, u i) = y - (errors n).val := by
    induction n with
    | zero =>
      change T 0 = y - y
      rw [map_zero, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, hrec]
      abel
  have hmap := (T.continuous.tendsto x).comp hsu.hasSum.tendsto_sum_nat
  change Tendsto (fun n => T (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (T x)) at hmap
  simp only [hpartial] at hmap
  have hlim := tendsto_const_nhds (x := y) |>.sub herr_lim
  refine ⟨x, by simpa only [Metric.mem_ball, dist_zero_right] using hx, ?_⟩
  simpa only [sub_zero] using tendsto_nhds_unique hmap hlim

end MathLibrary.FunctionalAnalysis

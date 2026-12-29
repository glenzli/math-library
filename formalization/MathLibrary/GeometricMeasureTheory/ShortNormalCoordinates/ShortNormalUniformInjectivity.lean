import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-! # Uniform injectivity from local injectivity of normal coordinates -/

open Filter Metric Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E}

/-- The normal offset at a base point of M and a signed normal parameter. -/
def shortNormalMap (ν : M → E) (z : M × ℝ) : E := (z.1 : E) + z.2 • ν z.1

/-- A unit normal makes the signed parameter's magnitude the distance to
the chosen base point. -/
theorem shortNormalMap_dist_base (ν : M → E) (hν : ∀ x, ‖ν x‖ = 1) (z : M × ℝ) :
    dist (shortNormalMap ν z) (z.1 : E) = |z.2| := by
  rw [shortNormalMap, dist_eq_norm, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs]

/-- Local injectivity at the zero section of a compact set implies injectivity
on a uniform open strip of its true unit-normal coordinates. -/
theorem exists_uniform_injOn_short_normal (hM : IsCompact M) (ν : M → E)
    (hν : ∀ x, ‖ν x‖ = 1)
    (hLocal : ∀ x : M, ∃ V : Set (M × ℝ), IsOpen V ∧ (x, 0) ∈ V ∧ InjOn (shortNormalMap ν) V) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn (shortNormalMap ν) {z : M × ℝ | |z.2| < δ} := by
  classical
  by_contra hUniform
  let scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hBadPair (n : ℕ) : ∃ z w : M × ℝ,
      |z.2| < scale n ∧ |w.2| < scale n ∧ shortNormalMap ν z = shortNormalMap ν w ∧ z ≠ w := by
    have hPos : 0 < scale n := by dsimp [scale]; positivity
    have h : ¬ InjOn (shortNormalMap ν) {z : M × ℝ | |z.2| < scale n} :=
      fun hInj => hUniform ⟨scale n, hPos, hInj⟩
    unfold InjOn at h
    push Not at h
    obtain ⟨z, hz, w, hw, heq, hne⟩ := h
    exact ⟨z, w, hz, hw, heq, hne⟩
  choose z w hz hw hEqual hNe using hBadPair
  have hBaseDist (n : ℕ) : dist ((z n).1 : E) ((w n).1 : E) ≤ |(z n).2| + |(w n).2| := by
    calc
      dist ((z n).1 : E) ((w n).1 : E) ≤
          dist ((z n).1 : E) (shortNormalMap ν (z n)) + dist (shortNormalMap ν (z n)) ((w n).1 : E) :=
        dist_triangle _ _ _
      _ = dist (shortNormalMap ν (z n)) ((z n).1 : E) + dist (shortNormalMap ν (w n)) ((w n).1 : E) := by
        rw [dist_comm ((z n).1 : E), hEqual n]
      _ = _ := by simp only [shortNormalMap_dist_base ν hν]
  obtain ⟨x, hx, φ, hφMono, hZBase⟩ :=
    hM.tendsto_subseq (fun n => (z n).1.property)
  let base : M := ⟨x, hx⟩
  have hScale : Tendsto scale atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ) + 1 from le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  have hScaleSub : Tendsto (fun n => scale (φ n)) atTop (𝓝 0) := hScale.comp hφMono.tendsto_atTop
  have hHeight (v : ℕ → M × ℝ) (hv : ∀ n, |(v n).2| < scale n) :
      Tendsto (fun n => (v (φ n)).2) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (hv (φ n)).le) hScaleSub
  have hZSubBase : Tendsto (fun n => (z (φ n)).1) atTop (𝓝 base) :=
    tendsto_subtype_rng.mpr hZBase
  have hZDist : Tendsto (fun n => dist ((z (φ n)).1 : E) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hZBase
  have hWDist : Tendsto (fun n => dist ((w (φ n)).1 : E) x) atTop (𝓝 0) := by
    have hBound (n : ℕ) :
        dist ((w (φ n)).1 : E) x ≤ scale (φ n) + scale (φ n) + dist ((z (φ n)).1 : E) x := by
      calc
        _ ≤ dist ((w (φ n)).1 : E) ((z (φ n)).1 : E) + dist ((z (φ n)).1 : E) x :=
          dist_triangle _ _ _
        _ ≤ _ := by
          rw [dist_comm ((w (φ n)).1 : E)]
          exact add_le_add_left ((hBaseDist (φ n)).trans (add_le_add (hz (φ n)).le (hw (φ n)).le)) _
    refine squeeze_zero (fun _ => dist_nonneg) hBound ?_
    simpa only [zero_add] using (hScaleSub.add hScaleSub).add hZDist
  have hWSubBase : Tendsto (fun n => (w (φ n)).1) atTop (𝓝 base) :=
    tendsto_subtype_rng.mpr (tendsto_iff_dist_tendsto_zero.mpr hWDist)
  have hZ : Tendsto (fun n => z (φ n)) atTop (𝓝 (base, (0 : ℝ))) :=
    hZSubBase.prodMk_nhds (hHeight z hz)
  have hW : Tendsto (fun n => w (φ n)) atTop (𝓝 (base, (0 : ℝ))) :=
    hWSubBase.prodMk_nhds (hHeight w hw)
  obtain ⟨V, hOpen, hMem, hInj⟩ := hLocal base
  have hV : V ∈ 𝓝 (base, (0 : ℝ)) := hOpen.mem_nhds hMem
  obtain ⟨n, hzV, hwV⟩ := ((hZ.eventually hV).and (hW.eventually hV)).exists
  exact hNe (φ n) (hInj hzV hwV (hEqual (φ n)))

end MathLibrary.GeometricMeasureTheory

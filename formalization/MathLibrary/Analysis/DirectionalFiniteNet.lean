import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform control from a finite set of directions

The bound for the normalized remainder compares two directions at the
same positive step. A single radius for a fixed finite net then yields
uniform convergence on the unit sphere.
-/

namespace MathLibrary.Analysis

open Filter Metric Set
open scoped InnerProductSpace NNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x g : E} {L : ℝ≥0} {r δ η : ℝ}

/-- The scalar difference quotient minus its linear prediction in direction u. -/
def directionalRemainder (f : E → ℝ) (x g : E) (r : ℝ) (u : E) : ℝ :=
  (f (x + r • u) - f x) / r - ⟪g, u⟫_ℝ

/-- The directional Lipschitz estimate (24.2), with a constant independent of the step. -/
theorem abs_directionalRemainder_sub_le (hf : LipschitzWith L f) (hr : 0 < r) (u v : E) :
    |directionalRemainder f x g r u - directionalRemainder f x g r v| ≤
      ((L : ℝ) + ‖g‖) * ‖u - v‖ := by
  have hDiff : |f (x + r • u) - f (x + r • v)| ≤ (L : ℝ) * (r * ‖u - v‖) := by
    simpa only [Real.norm_eq_abs, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, abs_of_pos hr]
      using hf.norm_sub_le (x + r • u) (x + r • v)
  have hQuot : |(f (x + r • u) - f (x + r • v)) / r| ≤ (L : ℝ) * ‖u - v‖ := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    exact hDiff.trans_eq (by ring)
  calc
    _ = |(f (x + r • u) - f (x + r • v)) / r - ⟪g, u - v⟫_ℝ| := by
      simp only [directionalRemainder, inner_sub_right]
      congr 1
      ring
    _ ≤ |(f (x + r • u) - f (x + r • v)) / r| + |⟪g, u - v⟫_ℝ| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((f (x + r • u) - f (x + r • v)) / r) (-⟪g, u - v⟫_ℝ)
    _ ≤ (L : ℝ) * ‖u - v‖ + ‖g‖ * ‖u - v‖ :=
      add_le_add hQuot (abs_real_inner_le_norm g (u - v))
    _ = _ := by ring

/-- A bound at the same step on a finite unit-direction net propagates to the whole sphere. -/
theorem abs_directionalRemainder_le_of_finite_net (hf : LipschitzWith L f) (hr : 0 < r)
    (net : Finset (sphere (0 : E) 1))
    (hnet : ∀ u : sphere (0 : E) 1, ∃ v ∈ net, ‖(u : E) - (v : E)‖ ≤ δ)
    (hBound : ∀ v ∈ net, |directionalRemainder f x g r (v : E)| ≤ η)
    (u : sphere (0 : E) 1) :
    |directionalRemainder f x g r (u : E)| ≤ η + ((L : ℝ) + ‖g‖) * δ := by
  obtain ⟨v, hv, hNear⟩ := hnet u
  let Ru := directionalRemainder f x g r (u : E)
  let Rv := directionalRemainder f x g r (v : E)
  change |Ru| ≤ _
  calc
    |Ru| = |(Ru - Rv) + Rv| := by rw [sub_add_cancel]
    _ ≤ |Ru - Rv| + |Rv| := abs_add_le _ _
    _ ≤ ((L : ℝ) + ‖g‖) * δ + η := by
      exact add_le_add
        ((abs_directionalRemainder_sub_le (x := x) (g := g) hf hr (u : E) (v : E)).trans
          (mul_le_mul_of_nonneg_left hNear (by positivity))) (hBound v hv)
    _ = _ := add_comm _ _

/-- Individual eventual bounds at a fixed threshold give one radius for the finite table. -/
theorem exists_pos_radius_for_finite_directions (net : Finset (sphere (0 : E) 1))
    (hEventually : ∀ v ∈ net, ∀ᶠ r in 𝓝[>] (0 : ℝ), |directionalRemainder f x g r (v : E)| ≤ η) :
    ∃ ρ > 0, ∀ r ∈ Ioo 0 ρ, ∀ v ∈ net, |directionalRemainder f x g r (v : E)| ≤ η := by
  obtain ⟨ρ, hρ, hAllρ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((Filter.eventually_all_finset net).mpr hEventually)
  refine ⟨ρ, hρ, fun r hr => hAllρ ⟨?_, hr.1⟩⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1] using hr.2

/-- A dense set on the sphere supplies a finite net of genuine unit directions. -/
theorem exists_finite_unit_direction_net [FiniteDimensional ℝ E] {s : Set E}
    (hs : s ⊆ sphere (0 : E) 1) (hDense : sphere (0 : E) 1 ⊆ closure s) (hδ : 0 < δ) :
    ∃ net : Finset (sphere (0 : E) 1),
      (∀ v ∈ net, (v : E) ∈ s) ∧
        ∀ u : sphere (0 : E) 1, ∃ v ∈ net, ‖(u : E) - (v : E)‖ < δ := by
  let S : Set (sphere (0 : E) 1) := {v | (v : E) ∈ s}
  have hCover : sphere (0 : E) 1 ⊆ ⋃ v ∈ S, ball (v : E) δ := by
    intro u hu
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (hDense hu) δ hδ
    let v₁ : sphere (0 : E) 1 := ⟨v, hs hv⟩
    exact mem_iUnion.mpr ⟨v₁, mem_iUnion.mpr ⟨hv, hdist⟩⟩
  obtain ⟨q, hqS, hqFin, hqCover⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover_image
    (fun (_ : sphere (0 : E) 1) _ => isOpen_ball) hCover
  refine ⟨hqFin.toFinset, fun v hv => hqS (hqFin.mem_toFinset.mp hv), ?_⟩
  intro u
  have hu := hqCover u.property
  simp only [mem_iUnion, Metric.mem_ball] at hu
  obtain ⟨v, hv, hdist⟩ := hu
  exact ⟨v, hqFin.mem_toFinset.mpr hv, by simpa only [dist_eq_norm] using hdist⟩

/-- Choose the net first, then a single positive radius for every unit direction. -/
theorem exists_uniform_directionalRemainder_radius [FiniteDimensional ℝ E] {s : Set E}
    (hf : LipschitzWith L f) (hs : s ⊆ sphere (0 : E) 1)
    (hDense : sphere (0 : E) 1 ⊆ closure s)
    (hLim : ∀ v ∈ s, Tendsto (fun r => directionalRemainder f x g r v) (𝓝[>] 0) (𝓝 0))
    (hη : 0 < η) :
    ∃ ρ > 0, ∀ r ∈ Ioo 0 ρ, ∀ u ∈ sphere (0 : E) 1, |directionalRemainder f x g r u| ≤ η := by
  let C : ℝ := (L : ℝ) + ‖g‖
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  let δ := η / (2 * (C + 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδBound : C * δ ≤ η / 2 := calc
    C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = η / 2 := by
      have hPos : 0 < C + 1 := by positivity
      dsimp [δ]
      field_simp [hPos.ne']
  obtain ⟨net, hNet, hCover⟩ := exists_finite_unit_direction_net hs hDense hδ
  have hOnNet (v : sphere (0 : E) 1) (hv : v ∈ net) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), |directionalRemainder f x g r (v : E)| ≤ η / 2 := by
    filter_upwards [(hLim (v : E) (hNet v hv)).eventually
      (Metric.ball_mem_nhds (0 : ℝ) (half_pos hη))] with r hr
    exact (show |directionalRemainder f x g r (v : E)| < η / 2 by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hr).le
  obtain ⟨ρ, hρ, hAll⟩ := exists_pos_radius_for_finite_directions net hOnNet
  refine ⟨ρ, hρ, fun r hr u hu => ?_⟩
  have hCoverLe (u : sphere (0 : E) 1) : ∃ v ∈ net, ‖(u : E) - (v : E)‖ ≤ δ := by
    obtain ⟨v, hv, hNear⟩ := hCover u
    exact ⟨v, hv, hNear.le⟩
  exact (abs_directionalRemainder_le_of_finite_net hf hr.1 net hCoverLe (hAll r hr) ⟨u, hu⟩).trans
    (show η / 2 + C * δ ≤ η by linarith)

/-- The actual supremum of the normalized absolute remainders on the unit sphere tends to zero. -/
theorem tendsto_sSup_abs_directionalRemainder_of_dense [FiniteDimensional ℝ E] {s : Set E}
    (hf : LipschitzWith L f) (hs : s ⊆ sphere (0 : E) 1)
    (hDense : sphere (0 : E) 1 ⊆ closure s)
    (hLine : ∀ v ∈ s, HasLineDerivAt ℝ f ⟪g, v⟫_ℝ x v) :
    Tendsto (fun r => sSup ((fun u => |directionalRemainder f x g r u|) '' sphere (0 : E) 1))
      (𝓝[>] 0) (𝓝 0) := by
  have hLim (v : E) (hv : v ∈ s) :
      Tendsto (fun r => directionalRemainder f x g r v) (𝓝[>] 0) (𝓝 0) := by
    have hDeriv : HasDerivAt (fun t : ℝ => f (x + t • v)) ⟪g, v⟫_ℝ 0 := hLine v hv
    have hQuot : Tendsto (fun r : ℝ => (f (x + r • v) - f x) / r) (𝓝[>] 0) (𝓝 ⟪g, v⟫_ℝ) := by
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
        using hDeriv.tendsto_slope_zero_right
    have hConst : Tendsto (fun _ : ℝ => ⟪g, v⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪g, v⟫_ℝ) :=
      tendsto_const_nhds
    simpa only [directionalRemainder, sub_self] using hQuot.sub hConst
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨ρ, hρ, hAll⟩ := exists_uniform_directionalRemainder_radius hf hs hDense hLim (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  let S := (fun u => |directionalRemainder f x g r u|) '' sphere (0 : E) 1
  have hNonneg : 0 ≤ sSup S := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨u, _, rfl⟩
    exact abs_nonneg _
  have hUpper : sSup S ≤ ε / 2 := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨u, hu, rfl⟩
    exact hAll r hr u hu
  change dist (sSup S) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
  exact hUpper.trans_lt (half_lt_self hε)

end

end MathLibrary.Analysis

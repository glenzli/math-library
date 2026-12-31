import MathLibrary.OpticalCoherence.InterferometerStationGains
import MathLibrary.OpticalCoherence.TreePathMatrixGaugeAndSplit

open MeasureTheory SimpleGraph
open scoped ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : SimpleGraph ι}

private theorem normalizedOpticalCoherence_reverse (E F : Ω → ℂ) :
    normalizedOpticalCoherence μ F E = conj (normalizedOpticalCoherence μ E F) := by
  have hCross : cross μ F E = conj (cross μ E F) := by
    unfold cross
    calc
      _ = ∫ p, conj (conj (E p) * F p) ∂μ := by
        apply integral_congr_ae (Filter.Eventually.of_forall _)
        intro p
        rw [map_mul, starRingEnd_self_apply, mul_comm]
      _ = _ := integral_conj (f := fun p => conj (E p) * F p)
  rw [normalizedOpticalCoherence, normalizedOpticalCoherence, hCross, map_div₀, Complex.conj_ofReal]
  rw [mul_comm (intensity μ F) (intensity μ E)]

/-- Math Workspace anchor: h-dbc88e3f06d60767. Closed-walk coherence is invariant under
nonzero station gains, and reversing the walk gives its complex conjugate. -/
theorem opticalClosedWalk_invariant_and_reverse (g : ι → ℂ) (E : ι → Ω → ℂ)
    (hg : ∀ i, g i ≠ 0) (hI : ∀ i, 0 < intensity μ (E i)) {i : ι} (p : G.Walk i i) :
    let Γ (u v : ι) := normalizedOpticalCoherence μ (E u) (E v)
    let Γ' (u v : ι) := normalizedOpticalCoherence μ
      (opticalStationGainField g E u) (opticalStationGainField g E v)
    treeEdgeProduct Γ' p = treeEdgeProduct Γ p ∧
      treeEdgeProduct Γ p.reverse = conj (treeEdgeProduct Γ p) := by
  let Γ (u v : ι) := normalizedOpticalCoherence μ (E u) (E v)
  let Γ' (u v : ι) := normalizedOpticalCoherence μ (opticalStationGainField g E u) (opticalStationGainField g E v)
  let d (u : ι) := phase (Complex.arg (g u))
  have hd (u : ι) : ‖d u‖ = 1 := norm_phase _
  have he : Γ' = treeEdgeGauge d Γ := by
    funext u v
    change Γ' u v = conj (d u) * Γ u v * d v
    unfold Γ'
    rw [(opticalStationGain_normalized g E hg hI u v).1, ← temporal_phase_difference]
    change conj (d u) * d v * Γ u v = _
    ring
  refine ⟨?_, tree_edge_product_reverse Γ (fun u v _ => normalizedOpticalCoherence_reverse (E u) (E v)) p⟩
  change treeEdgeProduct Γ' p = _
  rw [he, tree_gauge_walk_product Γ d hd]
  calc
    _ = (conj (d i) * d i) * treeEdgeProduct Γ p := by ring
    _ = _ := by rw [(tree_gauge_unit_products d hd i).2, one_mul]

/-- Math Workspace anchor: h-dbc88e3f06d60767. Nonzero observed edges give
a well-defined closure phase, reversed modulo a whole turn. -/
theorem opticalClosedWalk_phase_reverse (E : ι → Ω → ℂ)
    (h : ∀ u v, G.Adj u v → normalizedOpticalCoherence μ (E u) (E v) ≠ 0)
    {i : ι} (p : G.Walk i i) :
    let Γ (u v : ι) := normalizedOpticalCoherence μ (E u) (E v)
    treeEdgeProduct Γ p ≠ 0 ∧
      (Complex.arg (treeEdgeProduct Γ p.reverse) : Real.Angle) =
        -(Complex.arg (treeEdgeProduct Γ p) : Real.Angle) := by
  let Γ (u v : ι) := normalizedOpticalCoherence μ (E u) (E v)
  have hn {u v : ι} (q : G.Walk u v) : treeEdgeProduct Γ q ≠ 0 := by
    induction q with
    | nil => simp [treeEdgeProduct]
    | @cons u v w huv q ih => exact mul_ne_zero (h u v huv) ih
  refine ⟨hn p, ?_⟩
  rw [tree_edge_product_reverse Γ (fun u v _ => normalizedOpticalCoherence_reverse (E u) (E v)) p]
  exact Complex.arg_conj_coe_angle _

/-- Product of squared station magnitudes for the vertices departed by a walk. -/
def opticalWalkGainWeight (r : ι → ℝ) : {i j : ι} → G.Walk i j → ℝ
  | _, _, .nil => 1
  | i, _, .cons _ q => r i ^ 2 * opticalWalkGainWeight r q

private theorem opticalWalkGainWeight_pos (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    {i j : ι} (p : G.Walk i j) : 0 < opticalWalkGainWeight r p := by
  induction p with
  | nil => exact one_pos
  | @cons u v w huv p ih => exact mul_pos (pow_pos (hr u) 2) ih

private theorem opticalWalkMagnitude_product (r : ι → ℝ) (F : ι → ι → ℂ)
    {i j : ι} (p : G.Walk i j) :
    (r i : ℂ) * treeEdgeProduct (fun u v => ((r u * r v : ℝ) : ℂ) * F u v) p =
      ((opticalWalkGainWeight r p * r j : ℝ) : ℂ) * treeEdgeProduct F p := by
  induction p with
  | nil => simp [opticalWalkGainWeight, treeEdgeProduct]
  | @cons u v w huv p ih =>
    let W := fun x y => ((r x * r y : ℝ) : ℂ) * F x y
    change (r u : ℂ) * (W u v * treeEdgeProduct W p) =
      ((r u ^ 2 * opticalWalkGainWeight r p * r w : ℝ) : ℂ) * (F u v * treeEdgeProduct F p)
    calc
      _ = ((r u : ℂ) ^ 2 * F u v) * ((r v : ℂ) * treeEdgeProduct W p) := by
        simp only [W, Complex.ofReal_mul]
        ring
      _ = _ := by
        rw [ih]
        push_cast
        ring

/-- Math Workspace anchor: h-dbc88e3f06d60767. The unnormalized closure product
acquires just the positive product of visit magnitudes squared. -/
theorem opticalClosedWalk_raw_gain (g : ι → ℂ) (E : ι → Ω → ℂ) (hg : ∀ i, g i ≠ 0)
    {i : ι} (p : G.Walk i i) :
    let K (u v : ι) := cross μ (E u) (E v)
    let K' (u v : ι) := cross μ (opticalStationGainField g E u) (opticalStationGainField g E v)
    let w := opticalWalkGainWeight (fun u => ‖g u‖) p
    0 < w ∧ treeEdgeProduct K' p = (w : ℂ) * treeEdgeProduct K p ∧
      Complex.arg (treeEdgeProduct K' p) = Complex.arg (treeEdgeProduct K p) := by
  let K (u v : ι) := cross μ (E u) (E v)
  let K' (u v : ι) := cross μ (opticalStationGainField g E u) (opticalStationGainField g E v)
  let d (u : ι) := phase (Complex.arg (g u))
  let r (u : ι) := ‖g u‖
  let w := opticalWalkGainWeight r p
  have hd (u : ι) : ‖d u‖ = 1 := norm_phase _
  have hr (u : ι) : 0 < r u := norm_pos_iff.mpr (hg u)
  have hp (u : ι) : g u = (r u : ℂ) * d u := (Complex.norm_mul_exp_arg_mul_I (g u)).symm
  have hk : K' = fun u v => ((r u * r v : ℝ) : ℂ) * treeEdgeGauge d K u v := by
    funext u v
    unfold K'
    rw [opticalStationGain_cross, hp u, hp v]
    simp only [treeEdgeGauge, K, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have he : treeEdgeProduct K' p = (w : ℂ) * treeEdgeProduct K p := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr i).ne')
    rw [hk, opticalWalkMagnitude_product, tree_gauge_walk_product K d hd, Complex.ofReal_mul]
    change (↑w : ℂ) * (r i : ℂ) * (conj (d i) * treeEdgeProduct K p * d i) = _
    calc
      _ = ((conj (d i) * d i) * (r i : ℂ)) * ((w : ℂ) * treeEdgeProduct K p) := by ring
      _ = _ := by rw [(tree_gauge_unit_products d hd i).2, one_mul]
  have hw : 0 < w := opticalWalkGainWeight_pos r hr p
  refine ⟨hw, he, ?_⟩
  rw [he]
  exact Complex.arg_real_mul _ hw

end MathLibrary.OpticalCoherence

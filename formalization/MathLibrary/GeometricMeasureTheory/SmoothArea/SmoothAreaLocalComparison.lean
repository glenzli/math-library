import MathLibrary.GeometricMeasureTheory.SmoothArea.InjectiveAreaEquality
import MathLibrary.GeometricMeasureTheory.LinearHausdorffArea.NormalizedLinearArea
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.MeanValue

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The lower singular-value bound on the compact parameter set is defined
by using all actual unit vectors in the source Euclidean space.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
noncomputable def compactAreaLowerNorm {m n : ℕ}
    (D : 𝔼[m] → (𝔼[m] →L[ℝ] 𝔼[n])) (Q : Set 𝔼[m]) : ℝ :=
  sInf ((fun p : 𝔼[m] × 𝔼[m] => ‖D p.1 p.2‖) '' (Q ×ˢ sphere 0 1))

private def areaDerivativeNearPairs {m : ℕ} (Q : Set 𝔼[m]) (δ : ℝ) :
    Set (𝔼[m] × 𝔼[m]) :=
  (Q ×ˢ Q) ∩ {p | dist p.1 p.2 ≤ δ}

/-- The oscillation uses actual pairs at Euclidean distance at most δ and the
operator norm of the derivative difference.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
noncomputable def compactAreaDerivativeOscillation {m n : ℕ}
    (D : 𝔼[m] → (𝔼[m] →L[ℝ] 𝔼[n])) (Q : Set 𝔼[m]) (δ : ℝ) : ℝ :=
  sSup ((fun p : 𝔼[m] × 𝔼[m] => ‖D p.1 - D p.2‖) '' areaDerivativeNearPairs Q δ)

/-- The true compact minimum is attained, is positive for full-column-rank
derivatives, and bounds every vector in the source Euclidean space.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem compactAreaLowerNorm_attained_pos_and_mul_le {m n : ℕ} (hm : 0 < m)
    {D : 𝔼[m] → (𝔼[m] →L[ℝ] 𝔼[n])} {Q : Set 𝔼[m]}
    (hQ : IsCompact Q) (hQne : Q.Nonempty) (hD : ContinuousOn D Q)
    (hRank : ∀ x ∈ Q, Injective (D x)) :
    (∃ x ∈ Q, ∃ v ∈ sphere (0 : 𝔼[m]) 1, ‖D x v‖ = compactAreaLowerNorm D Q) ∧
      0 < compactAreaLowerNorm D Q ∧
      ∀ x ∈ Q, ∀ v : 𝔼[m], compactAreaLowerNorm D Q * ‖v‖ ≤ ‖D x v‖ := by
  let s := Q ×ˢ sphere (0 : 𝔼[m]) 1
  let g (p : 𝔼[m] × 𝔼[m]) := ‖D p.1 p.2‖
  let i : Fin m := ⟨0, hm⟩
  have hsphere : (sphere (0 : 𝔼[m]) 1).Nonempty := by
    refine ⟨PiLp.single 2 i (1 : ℝ), ?_⟩
    rw [mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
  have hcont : ContinuousOn g s :=
    ((hD.comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
      continuous_snd.continuousOn).norm
  have hcompact : IsCompact (g '' s) := (hQ.prod (isCompact_sphere _ _)).image_of_continuousOn hcont
  obtain ⟨⟨x, v⟩, hxv, heq⟩ := hcompact.sInf_mem ((hQne.prod hsphere).image g)
  change x ∈ Q ∧ v ∈ sphere (0 : 𝔼[m]) 1 at hxv
  have hv : v ≠ 0 := by
    intro hv
    have hh := hxv.2
    rw [mem_sphere, hv, dist_self] at hh
    exact zero_ne_one hh
  have hpos : 0 < compactAreaLowerNorm D Q := by
    change 0 < sInf (g '' s)
    rw [← heq]
    exact norm_pos_iff.mpr (fun hz => hv ((hRank x hxv.1) (hz.trans (D x).map_zero.symm)))
  refine ⟨⟨x, hxv.1, v, hxv.2, heq⟩, hpos, ?_⟩
  intro y hy w
  by_cases hw : w = 0
  · simp [hw]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u := ‖w‖⁻¹ • w
  have hu : u ∈ sphere (0 : 𝔼[m]) 1 := by
    rw [mem_sphere, dist_zero_right, show u = ‖w‖⁻¹ • w from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hle : compactAreaLowerNorm D Q ≤ ‖D y u‖ :=
    csInf_le hcompact.bddBelow ⟨(y, u), ⟨hy, hu⟩, rfl⟩
  rw [show u = ‖w‖⁻¹ • w from rfl, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hn.le)] at hle
  simpa only [mul_comm] using (le_inv_mul_iff₀ hn).mp hle

/-- On a nonempty compact set the derivative oscillation is attained by an
admissible pair and bounds every admissible operator norm difference.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem compactAreaDerivativeOscillation_attained_and_bound {m n : ℕ}
    {D : 𝔼[m] → (𝔼[m] →L[ℝ] 𝔼[n])} {Q : Set 𝔼[m]}
    (hQ : IsCompact Q) (hQne : Q.Nonempty) (hD : ContinuousOn D Q)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (∃ x ∈ Q, ∃ y ∈ Q, dist x y ≤ δ ∧ ‖D x - D y‖ = compactAreaDerivativeOscillation D Q δ) ∧
    ∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ δ → ‖D x - D y‖ ≤ compactAreaDerivativeOscillation D Q δ := by
  let s := areaDerivativeNearPairs Q δ
  let g (p : 𝔼[m] × 𝔼[m]) := ‖D p.1 - D p.2‖
  have hCompact : IsCompact s :=
    (hQ.prod hQ).inter_right (isClosed_le (continuous_fst.dist continuous_snd) continuous_const)
  have hCont : ContinuousOn g s :=
    ((hD.comp continuous_fst.continuousOn (fun _ hp => hp.1.1)).sub
      (hD.comp continuous_snd.continuousOn (fun _ hp => hp.1.2))).norm
  have hRange := hCompact.image_of_continuousOn hCont
  obtain ⟨z, hz⟩ := hQne
  have hn : s.Nonempty := ⟨(z, z), ⟨⟨hz, hz⟩, by simpa using hδ⟩⟩
  obtain ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, heq⟩ := hRange.sSup_mem (hn.image g)
  exact ⟨⟨x, hx, y, hy, hxy, heq⟩,
    fun x hx y hy hxy => le_csSup hRange.bddAbove ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩⟩

/-- Uniform continuity of the derivative on the compact parameter set gives
the required vanishing of the actual oscillation.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem compactAreaDerivativeOscillation_tendsto_zero {m n : ℕ}
    {D : 𝔼[m] → (𝔼[m] →L[ℝ] 𝔼[n])} {Q : Set 𝔼[m]} (hQ : IsCompact Q)
    (hQne : Q.Nonempty) (hD : ContinuousOn D Q) :
    Tendsto (compactAreaDerivativeOscillation D Q) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp (hQ.uniformContinuousOn_of_continuous hD) ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ₀)]
    with η hη hη'
  obtain ⟨⟨x, hx, y, hy, hxy, heq⟩, _⟩ :=
    compactAreaDerivativeOscillation_attained_and_bound hQ hQne hD hη
  rw [← heq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  simpa only [dist_eq_norm] using hδ x hx y hy (hxy.trans_lt hη')

/-- The exact quantitative chord comparison on a convex piece of controlled
diameter, with the linearization taken at an actual point of the piece.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem smoothArea_compact_chord_bound {m n : ℕ} (hm : 0 < m)
    {F : 𝔼[m] → 𝔼[n]} {U Q C : Set 𝔼[m]} {δ : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hQU : Q ⊆ U)
    (hQ : IsCompact Q) (hQne : Q.Nonempty)
    (hRank : ∀ x ∈ U, Injective (fderiv ℝ F x))
    (hC : Convex ℝ C) (hCQ : C ⊆ Q) (hδ : 0 ≤ δ)
    (hDiameter : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ δ)
    {z x y : 𝔼[m]} (hz : z ∈ C) (hx : x ∈ C) (hy : y ∈ C) :
    ‖F x - F y - fderiv ℝ F z (x - y)‖ ≤
      compactAreaDerivativeOscillation (fderiv ℝ F) Q δ * ‖x - y‖ ∧
    compactAreaDerivativeOscillation (fderiv ℝ F) Q δ * ‖x - y‖ ≤
      (compactAreaDerivativeOscillation (fderiv ℝ F) Q δ /
        compactAreaLowerNorm (fderiv ℝ F) Q) * ‖fderiv ℝ F z (x - y)‖ := by
  let D := fderiv ℝ F
  let A := D z
  let ω := compactAreaDerivativeOscillation D Q δ
  let s := compactAreaLowerNorm D Q
  have hD : ContinuousOn D Q := (hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hQU
  obtain ⟨⟨u, hu, v, hv, huv, hmaximum⟩, hω⟩ :=
    compactAreaDerivativeOscillation_attained_and_bound hQ hQne hD hδ
  obtain ⟨_, hs, hlower⟩ :=
    compactAreaLowerNorm_attained_pos_and_mul_le hm hQ hQne hD (fun p hp => hRank p (hQU hp))
  have hωnn : 0 ≤ ω := by
    change 0 ≤ compactAreaDerivativeOscillation D Q δ
    rw [← hmaximum]
    exact norm_nonneg _
  have hDeriv (w : 𝔼[m]) (hw : w ∈ C) :
      HasFDerivWithinAt (fun p => F p - A p) (D w - A) C w := by
    have hwU := hQU (hCQ hw)
    have hDiff := ((hF.differentiableOn (by norm_num)) w hwU).differentiableAt (hU.mem_nhds hwU)
    exact (hDiff.hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt
  have hbound (w : 𝔼[m]) (hw : w ∈ C) : ‖D w - A‖ ≤ ω :=
    hω w (hCQ hw) z (hCQ hz) (hDiameter w hw z hz)
  constructor
  · have hh := hC.norm_image_sub_le_of_norm_hasFDerivWithin_le hDeriv hbound hy hx
    convert hh using 2
    simp only [map_sub]
    abel
  · change ω * ‖x - y‖ ≤ (ω / s) * ‖A (x - y)‖
    calc
      _ = (ω / s) * (s * ‖x - y‖) := by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlower z (hCQ hz) (x - y)) (div_nonneg hωnn hs.le)

/-- The relative oscillation used for the two local area distortion factors
vanishes as the mesh tends to zero.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem compactArea_relativeOscillation_tendsto_zero {m n : ℕ}
    {D : 𝔼[m] → (𝔼[m] →L[ℝ] 𝔼[n])} {Q : Set 𝔼[m]} (hQ : IsCompact Q)
    (hQne : Q.Nonempty) (hD : ContinuousOn D Q) :
    Tendsto (fun δ => compactAreaDerivativeOscillation D Q δ / compactAreaLowerNorm D Q)
      (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  simpa only [zero_div] using
    (compactAreaDerivativeOscillation_tendsto_zero hQ hQne hD).div_const (compactAreaLowerNorm D Q)

/-- The exact two local area inequalities on a fine piece of the compact
parameter set, with the textbook distortion `ω(δ)/s`.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem smoothArea_compact_piece_bounds {m n : ℕ} (hm : 0 < m)
    {F : 𝔼[m] → 𝔼[n]} {U Q C S : Set 𝔼[m]} {δ : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hQU : Q ⊆ U)
    (hQ : IsCompact Q) (hQne : Q.Nonempty)
    (hRank : ∀ x ∈ U, Injective (fderiv ℝ F x))
    (hC : Convex ℝ C) (hCQ : C ⊆ Q) (hSC : S ⊆ C) (hδ : 0 ≤ δ)
    (hDiameter : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ δ) {z : 𝔼[m]} (hz : z ∈ C)
    (hSmall : compactAreaDerivativeOscillation (fderiv ℝ F) Q δ /
      compactAreaLowerNorm (fderiv ℝ F) Q < 1) :
    let ε := (compactAreaDerivativeOscillation (fderiv ℝ F) Q δ /
      compactAreaLowerNorm (fderiv ℝ F) Q).toNNReal
    let label := ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ F z)) * volume S
    (↑(1 - ε : ℝ≥0) : ℝ≥0∞) ^ m * label ≤ normalizedHausdorffMeasure m (F '' S) ∧
    normalizedHausdorffMeasure m (F '' S) ≤ (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m * label := by
  let D := fderiv ℝ F
  let ρ := compactAreaDerivativeOscillation D Q δ / compactAreaLowerNorm D Q
  let ε := ρ.toNNReal
  have hD : ContinuousOn D Q := (hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hQU
  obtain ⟨⟨u, _, v, _, _, hmax⟩, _⟩ := compactAreaDerivativeOscillation_attained_and_bound hQ hQne hD hδ
  obtain ⟨_, hs, _⟩ :=
    compactAreaLowerNorm_attained_pos_and_mul_le hm hQ hQne hD (fun p hp => hRank p (hQU hp))
  have hρ : 0 ≤ ρ := by
    dsimp only [ρ]
    rw [← hmax]
    exact div_nonneg (norm_nonneg (D u - D v)) hs.le
  have hεeq : (ε : ℝ) = ρ := Real.coe_toNNReal _ hρ
  have hε : ε < 1 := by
    exact_mod_cast (show (ε : ℝ) < 1 from hεeq.symm ▸ hSmall)
  have hchord (x : 𝔼[m]) (hx : x ∈ S) (y : 𝔼[m]) (hy : y ∈ S) :
      ‖F y - F x - D z (y - x)‖ ≤ (ε : ℝ) * ‖D z (y - x)‖ := by
    rw [hεeq]
    have h := smoothArea_compact_chord_bound hm hU hF hQU hQ hQne hRank hC hCQ hδ hDiameter
      hz (hSC hy) (hSC hx)
    exact h.1.trans h.2
  have h := euclideanHausdorffMeasure_image_bounds_of_relative_linear_chord_bound
    (hRank z (hQU (hCQ hz))) hε hchord m
  simpa only [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
    euclidean_hausdorff_measure_image_linear_map] using h

end MathLibrary.GeometricMeasureTheory

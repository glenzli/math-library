import MathLibrary.Analysis.JordanAreaBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Uniform linearization of planar squares

The product norm on the plane is the maximum norm. We use the real
supremum of the oscillation of the derivative on pairs of points in the
fixed compact set, and bound the inverses uniformly on that same set.
-/

open Set Metric Filter
open scoped NNReal Topology

namespace MathLibrary.Analysis

noncomputable section

private theorem compact_continuousOn_norm_modulus {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {K : Set X} {A : X → Y} (hK : IsCompact K) (hA : ContinuousOn A K) :
    ∃ ω : ℝ → ℝ, (∀ h, 0 ≤ ω h) ∧ Tendsto ω (𝓝 0) (𝓝 0) ∧
      ∀ h (p q : X), p ∈ K → q ∈ K → dist q p ≤ h → ‖A q - A p‖ ≤ ω h := by
  classical
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hA
  let oscillations (h : ℝ) : Set ℝ :=
    insert 0 {z | ∃ p ∈ K, ∃ q ∈ K, dist q p ≤ h ∧ z = ‖A q - A p‖}
  have hzero (h : ℝ) : 0 ∈ oscillations h := mem_insert _ _
  have hbounded (h : ℝ) : BddAbove (oscillations h) := by
    refine ⟨2 * max M 0, ?_⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨p, hp, q, hq, _, rfl⟩
    · positivity
    · exact (norm_sub_le _ _).trans (by linarith [hM p hp, hM q hq, le_max_left M 0])
  let ω (h : ℝ) := sSup (oscillations h)
  have hnonneg (h : ℝ) : 0 ≤ ω h := le_csSup (hbounded h) (hzero h)
  refine ⟨ω, hnonneg, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hA) (ε / 2) (by positivity)
    filter_upwards [Iio_mem_nhds hδ] with h hh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg h)]
    refine (Real.sSup_le ?_ (by positivity : 0 ≤ ε / 2)).trans_lt (by linarith)
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨p, hp, q, hq, hpq, rfl⟩
    · positivity
    · rw [← dist_eq_norm]
      exact (hclose q hq p hp (hpq.trans_lt hh)).le
  · intro h p q hp hq hpq
    exact le_csSup (hbounded h) (mem_insert_of_mem _ ⟨p, hp, q, hq, hpq, rfl⟩)

/-- A single modulus controls the normalized errors of all squares in a fixed
compact subset of the open `C¹` domain. The side length is `h`, and the local
coordinate square is the maximum-norm ball of radius `h / 2`. The estimates
give the Jordan area bounds as soon as this modulus is less than one. -/
theorem uniform_jordan_square_linearization
    {T : ℝ × ℝ → ℝ × ℝ} {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hT : ContDiffOn ℝ 1 T U) (hinj : InjOn T U) (hdet : ∀ x ∈ U, (fderiv ℝ T x).det ≠ 0) :
    UniformContinuousOn (fderiv ℝ T) K ∧
    ∃ M : ℝ, 1 ≤ M ∧ (∀ a ∈ K, ‖Ring.inverse (fderiv ℝ T a)‖ ≤ M) ∧
      ∃ η : ℝ → ℝ≥0, Tendsto (fun h => (η h : ℝ)) (𝓝[>] 0) (𝓝 0) ∧
        (∀ᶠ h in 𝓝[>] (0 : ℝ), η h < 1) ∧
        ∀ (a : ℝ × ℝ) (h : ℝ), 0 ≤ h → closedBall a (h / 2) ⊆ K →
          let L := fderiv ℝ T a
          let R := Ring.inverse L
          let E := fun y => R (T (a + y) - T a) - y
          let Q₀ : Set (ℝ × ℝ) := closedBall 0 (h / 2)
          R.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
          L.comp R = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
          (∀ y, R (T (a + y) - T a) = y + E y) ∧ E 0 = 0 ∧
          (∀ y ∈ Q₀, HasFDerivAt E (R.comp (fderiv ℝ T (a + y) - L)) y) ∧
          sSup ((fun y => ‖fderiv ℝ E y‖) '' Q₀) ≤ (η h : ℝ) ∧
          LipschitzOnWith (η h) E Q₀ ∧
          (η h < 1 →
            (closedBall 0 ((1 - (η h : ℝ)) * (h / 2)) ⊆ (fun y => y + E y) '' Q₀ ∧
              (fun y => y + E y) '' Q₀ ⊆ closedBall 0 ((1 + (η h : ℝ)) * (h / 2))) ∧
            ∀ I : BoxIntegral.Box (Fin 2),
              (Homeomorph.finTwoArrow (X := ℝ)) ⁻¹' (T '' closedBall a (h / 2)) ⊆ I.Icc →
              |L.det| * (1 - (η h : ℝ)) ^ 2 * h ^ 2 ≤ jordanAreaOnBox I (T '' closedBall a (h / 2)) ∧
                jordanAreaOnBox I (T '' closedBall a (h / 2)) ≤ |L.det| * (1 + (η h : ℝ)) ^ 2 * h ^ 2) := by
  let A := fderiv ℝ T
  have hA : ContinuousOn A K := (hT.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  have hunit (a : ℝ × ℝ) (ha : a ∈ K) : IsUnit (A a) := by
    let L := (A a).toContinuousLinearEquivOfDetNeZero (hdet a (hKU ha))
    exact ⟨L.toUnit, rfl⟩
  have hR : ContinuousOn (fun a => Ring.inverse (A a)) K := by
    intro a ha
    obtain ⟨u, hu⟩ := hunit a ha
    have hcont : ContinuousAt Ring.inverse (A a) := hu ▸ NormedRing.inverse_continuousAt u
    exact hcont.comp_continuousWithinAt (hA a ha)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hR
  let M := max B 1
  have hM : 1 ≤ M := le_max_right _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  obtain ⟨ω, hωnonneg, hωzero, hωbound⟩ := compact_continuousOn_norm_modulus hK hA
  let η (h : ℝ) : ℝ≥0 := ⟨M * ω h, mul_nonneg (zero_le_one.trans hM) (hωnonneg h)⟩
  have hη : Tendsto (fun h => (η h : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun h => M * ω h) (𝓝 0) (𝓝 (M * 0)) := tendsto_const_nhds.mul hωzero
    simpa only [η, NNReal.coe_mk, mul_zero] using ht.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), η h < 1 := by
    filter_upwards [hη.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with h hh
    exact_mod_cast hh
  have hInvBound (a : ℝ × ℝ) (ha : a ∈ K) : ‖Ring.inverse (A a)‖ ≤ M :=
    (hB a ha).trans (le_max_left _ _)
  refine ⟨hK.uniformContinuousOn_of_continuous hA, M, hM, hInvBound, η, hη, hsmall, ?_⟩
  intro a h hh hQ
  let L := A a
  let R := Ring.inverse L
  let E := fun y => R (T (a + y) - T a) - y
  let Q₀ : Set (ℝ × ℝ) := closedBall 0 (h / 2)
  have hr : 0 ≤ h / 2 := by positivity
  have ha : a ∈ K := hQ (mem_closedBall_self hr)
  have hRL : R.comp L = ContinuousLinearMap.id ℝ (ℝ × ℝ) := Ring.inverse_mul_cancel L (hunit a ha)
  have hLR : L.comp R = ContinuousLinearMap.id ℝ (ℝ × ℝ) := Ring.mul_inverse_cancel L (hunit a ha)
  have hE₀ : E 0 = 0 := by simp [E]
  have hnormalize (y : ℝ × ℝ) : R (T (a + y) - T a) = y + E y := by
    dsimp only [E]
    rw [add_comm y, sub_add_cancel]
  have hshift (y : ℝ × ℝ) (hy : y ∈ Q₀) : dist (a + y) a ≤ h / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    simpa only [Q₀, mem_closedBall, dist_zero_right] using hy
  have hDE (y : ℝ × ℝ) (hy : y ∈ Q₀) : HasFDerivAt E (R.comp (A (a + y) - L)) y := by
    have hyU : a + y ∈ U := hKU (hQ (mem_closedBall.mpr (hshift y hy)))
    have hTy : HasFDerivAt T (A (a + y)) (a + y) :=
      ((hT.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by decide)).hasFDerivAt
    have htranslate : HasFDerivAt (fun z : ℝ × ℝ => a + z) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) y := by
      simpa only [zero_add] using (hasFDerivAt_const a y).add (hasFDerivAt_id (𝕜 := ℝ) y)
    have hTshift : HasFDerivAt (fun z => T (a + z)) (A (a + y)) y := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hTy.comp y htranslate
    have hcompose := R.hasFDerivAt.comp y (hTshift.sub_const (T a))
    rw [ContinuousLinearMap.comp_sub, hRL]
    exact hcompose.sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have hDEbound (y : ℝ × ℝ) (hy : y ∈ Q₀) : ‖R.comp (A (a + y) - L)‖ ≤ (η h : ℝ) := by
    have hp := hQ (mem_closedBall.mpr (hshift y hy))
    have hdist := (hshift y hy).trans (by linarith : h / 2 ≤ h)
    calc
      _ ≤ ‖R‖ * ‖A (a + y) - L‖ := R.opNorm_comp_le _
      _ ≤ M * ‖A (a + y) - L‖ := mul_le_mul_of_nonneg_right (hInvBound a ha) (norm_nonneg _)
      _ ≤ M * ω h := mul_le_mul_of_nonneg_left (hωbound h a (a + y) ha hp hdist) hM₀
  have hSup : sSup ((fun y => ‖fderiv ℝ E y‖) '' Q₀) ≤ (η h : ℝ) := by
    refine Real.sSup_le ?_ (η h).coe_nonneg
    rintro _ ⟨y, hy, rfl⟩
    change ‖fderiv ℝ E y‖ ≤ (η h : ℝ)
    rw [(hDE y hy).fderiv]
    exact hDEbound y hy
  have hLip : LipschitzOnWith (η h) E Q₀ :=
    (convex_closedBall 0 (h / 2)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y hy => (hDE y hy).hasFDerivWithinAt) (fun y hy => by exact_mod_cast hDEbound y hy)
  refine ⟨hRL, hLR, hnormalize, hE₀, hDE, hSup, hLip, ?_⟩
  intro hη₁
  refine ⟨normalized_square_image_bounds E (h / 2) hr (η h) hη₁ hE₀ hLip, ?_⟩
  intro I hbox
  have hreconstruct (y : ℝ × ℝ) (_ : y ∈ Q₀) : T (a + y) = T a + L (y + E y) := by
    rw [← hnormalize, ← ContinuousLinearMap.comp_apply, hLR, ContinuousLinearMap.id_apply, add_comm (T a),
      sub_add_cancel]
  have harea := jordan_area_bounds_of_normalized_square hU hT hinj hdet a (h / 2) hr
    (hQ.trans hKU) E (η h) hη₁ hE₀ hLip hreconstruct I hbox
  rwa [show 2 * (h / 2) = h by ring] at harea

end

end MathLibrary.Analysis

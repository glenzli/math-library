import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

namespace MathLibrary.Analysis

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Function NNReal Topology

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compressing the kernel of a noninjective map gives invertible changes of
source coordinates with arbitrarily small determinant and leaves the map invariant. -/
private theorem exists_source_compression
    (A : E →L[ℝ] F) (hA : ¬ Function.Injective A) {η : ℝ} (hη : 0 < η) :
    ∃ B : E ≃L[ℝ] E, (∀ x, A (B x) = A x) ∧
      |(B : E →L[ℝ] E).det| < η := by
  let K := A.toLinearMap.ker
  let P := K.starProjection
  let D (t : ℝ) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + (t - 1) • P
  have hAP (x : E) : A (P x) = 0 :=
    LinearMap.mem_ker.mp (K.starProjection_apply_mem x)
  have hAD (t : ℝ) (x : E) : A (D t x) = A x := by
    simp [D, hAP]
  have hD_of_mem {x : E} (hx : x ∈ K) (t : ℝ) : D t x = t • x := by
    have hP : P x = x := K.starProjection_eq_self_iff.mpr hx
    change x + (t - 1) • P x = t • x
    rw [hP, sub_smul, one_smul]
    abel
  have hDdet : Continuous (fun t : ℝ => (D t).det) :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
  have hD0 : (D 0).det = 0 := by
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    have hK : K ≠ ⊥ := fun h => hA (LinearMap.ker_eq_bot.mp h)
    obtain ⟨x, hx, hxne⟩ := K.ne_bot_iff.mp hK
    exact ((D 0).toLinearMap.ker.ne_bot_iff).mpr
      ⟨x, LinearMap.mem_ker.mpr (by simpa only [zero_smul] using hD_of_mem hx 0), hxne⟩
  have hlimit : Tendsto (fun t : ℝ => |(D t).det|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [hD0, abs_zero] using
      ((hDdet.abs.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hsmall⟩ := (htPos.and (hlimit.eventually (gt_mem_nhds hη))).exists
  have hDne : (D t).toLinearMap.det ≠ 0 := by
    intro h
    have hKer := LinearMap.det_eq_zero_iff_ker_ne_bot.mp h
    obtain ⟨x, hx, hxne⟩ := ((D t).toLinearMap.ker.ne_bot_iff).mp hKer
    have hxD : D t x = 0 := LinearMap.mem_ker.mp hx
    have hxA : A x = 0 := by rw [← hAD t x, hxD, map_zero]
    have htx : t • x = 0 := (hD_of_mem (LinearMap.mem_ker.mpr hxA) t).symm.trans hxD
    exact hxne ((smul_eq_zero.mp htx).resolve_left ht.ne')
  let B := ((D t).toLinearMap.equivOfDetNeZero hDne).toContinuousLinearEquiv
  exact ⟨B, hAD t, hsmall⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

/-- On a set where pairwise increments of a function approximate a fixed
noninjective linear map sufficiently closely, its image has arbitrarily small
relative Hausdorff measure in the dimension of the source. -/
theorem exists_hausdorffMeasure_image_le_of_approximatesLinearOn_rank_loss
    (A : E →L[ℝ] F) (hA : ¬ Function.Injective A) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (s : Set E) (f : E → F),
      ApproximatesLinearOn f A s δ →
      μH[finrank ℝ E] (f '' s) ≤ (ε : ℝ≥0∞) * μH[finrank ℝ E] s := by
  let k : ℝ≥0 := ‖A‖₊ + 1
  let c : ℝ := (k : ℝ) ^ finrank ℝ E
  have hc : 0 < c := by positivity
  obtain ⟨B, hAB, hsmall⟩ := exists_source_compression A hA
    (show 0 < (ε : ℝ) / c by positivity)
  let T : E →L[ℝ] E := B.symm
  let δ : ℝ≥0 := (‖T‖₊ + 1)⁻¹
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun s f hf => ?_⟩
  have hAT (x : E) : A (T x) = A x := by
    have h := (hAB (B.symm x)).symm
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  have hδT : (δ : ℝ) * ‖T‖ ≤ 1 := by
    calc
      (δ : ℝ) * ‖T‖ ≤ (δ : ℝ) * (‖T‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = 1 := by
        simp only [δ, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one, coe_nnnorm]
        exact inv_mul_cancel₀ (by positivity)
  have hApprox : ApproximatesLinearOn (f ∘ T) A (B '' s) 1 := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hTx : T (B x) = x := B.symm_apply_apply x
    have hTy : T (B y) = y := B.symm_apply_apply y
    have hTxy : T (B x - B y) = x - y := by rw [map_sub, hTx, hTy]
    have hAxy : A (B x - B y) = A (x - y) := by rw [← hAT (B x - B y), hTxy]
    calc
      ‖(f ∘ T) (B x) - (f ∘ T) (B y) - A (B x - B y)‖
          = ‖f x - f y - A (x - y)‖ := by
        rw [Function.comp_apply, Function.comp_apply, hTx, hTy, hAxy]
      _ ≤ (δ : ℝ) * ‖x - y‖ := hf x hx y hy
      _ = (δ : ℝ) * ‖T (B x - B y)‖ := by rw [hTxy]
      _ ≤ (δ : ℝ) * (‖T‖ * ‖B x - B y‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (by positivity)
      _ ≤ (1 : ℝ) * ‖B x - B y‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hδT (norm_nonneg _)
  have hLip : LipschitzOnWith k (f ∘ T) (B '' s) :=
    lipschitzOnWith_iff_restrict.mpr hApprox.lipschitz
  have hImages : (f ∘ T) '' (B '' s) = f '' s := by
    rw [Set.image_image]
    congr 1
    funext x
    exact congrArg f (B.symm_apply_apply x)
  have hKpow : (k : ℝ≥0∞) ^ (finrank ℝ E : ℝ) = ENNReal.ofReal c := by
    rw [ENNReal.rpow_natCast]
    simp only [c, ENNReal.ofReal_pow (NNReal.coe_nonneg k), ENNReal.ofReal_coe_nnreal]
  have hCoefficient :
      (k : ℝ≥0∞) ^ (finrank ℝ E : ℝ) * ENNReal.ofReal |(B : E →L[ℝ] E).det| ≤ ε := by
    rw [hKpow, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_coe_nnreal (p := ε)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact ((lt_div_iff₀ hc).mp hsmall).le
  let μ : Measure E := μH[finrank ℝ E]
  have hSource : μ (B '' s) = ENNReal.ofReal |(B : E →L[ℝ] E).det| * μ s := by
    exact μ.addHaar_image_continuousLinearEquiv B s
  calc
    μH[finrank ℝ E] (f '' s) = μH[finrank ℝ E] ((f ∘ T) '' (B '' s)) := by rw [hImages]
    _ ≤ (k : ℝ≥0∞) ^ (finrank ℝ E : ℝ) * μ (B '' s) :=
      hLip.hausdorffMeasure_image_le (by positivity)
    _ ≤ (ε : ℝ≥0∞) * μ s := by
      rw [hSource, ← mul_assoc]
      gcongr

variable [SecondCountableTopology F]

private theorem hausdorffMeasure_image_le_of_rank_loss_bounded
    {s : Set E} {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hRank : ∀ x ∈ s, ¬ Function.Injective (f' x))
    (R : ℝ) (hBound : s ⊆ closedBall 0 R) {ε : ℝ≥0} (hε : 0 < ε) :
    μH[finrank ℝ E] (f '' s) ≤
      (ε : ℝ≥0∞) * (μH[finrank ℝ E] : Measure E) (closedBall 0 R) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let μ : Measure E := μH[finrank ℝ E]
  let ν : Measure F := μH[finrank ℝ E]
  have hExists (A : E →L[ℝ] F) :
      ∃ δ : ℝ≥0, 0 < δ ∧ (¬ Function.Injective A →
          ∀ t : Set E, ApproximatesLinearOn f A t δ → ν (f '' t) ≤ ε * μ t) := by
    by_cases hA : Function.Injective A
    · exact ⟨1, zero_lt_one, fun h => False.elim (h hA)⟩
    · obtain ⟨δ, hδ, h⟩ := exists_hausdorffMeasure_image_le_of_approximatesLinearOn_rank_loss
        A hA hε
      exact ⟨δ, hδ, fun _ t ht => h t f ht⟩
  choose δ hδ using hExists
  obtain ⟨t, A, hDisj, hMeas, hCover, hApprox, hActual⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf δ
      (fun A => (hδ A).1.ne')
  have hRankA (n : ℕ) : ¬ Function.Injective (A n) := by
    obtain ⟨x, hx, heq⟩ := hActual hs n
    rw [heq]
    exact hRank x hx
  change ν (f '' s) ≤ ε * μ (closedBall 0 R)
  calc
    ν (f '' s) ≤ ν (⋃ n, f '' (s ∩ t n)) := by
      rw [← image_iUnion, ← inter_iUnion]
      exact measure_mono (image_mono (subset_inter Subset.rfl hCover))
    _ ≤ ∑' n, ν (f '' (s ∩ t n)) := measure_iUnion_le _
    _ ≤ ∑' n, (ε : ℝ≥0∞) * μ (s ∩ t n) :=
      ENNReal.tsum_le_tsum fun n => (hδ (A n)).2 (hRankA n) (s ∩ t n) (hApprox n)
    _ ≤ (ε : ℝ≥0∞) * ∑' n, μ (closedBall 0 R ∩ t n) := by
      rw [ENNReal.tsum_mul_left]
      gcongr
    _ = (ε : ℝ≥0∞) * μ (⋃ n, closedBall 0 R ∩ t n) := by
      rw [measure_iUnion]
      · exact pairwise_disjoint_mono hDisj (fun _ => inter_subset_right)
      · exact fun n => measurableSet_closedBall.inter (hMeas n)
    _ ≤ (ε : ℝ≥0∞) * μ (closedBall 0 R) := by
      grw [← inter_iUnion, inter_subset_left]

/-- The image of points with a noninjective derivative has zero Hausdorff
measure in the dimension of the source. The codomain can have greater dimension,
and the differentiation set can be arbitrary. -/
theorem hausdorffMeasure_image_eq_zero_of_rank_loss
    {s : Set E} {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hRank : ∀ x ∈ s, ¬ Function.Injective (f' x)) :
    μH[finrank ℝ E] (f '' s) = 0 := by
  suffices hBounded : ∀ R : ℝ, μH[finrank ℝ E] (f '' (s ∩ closedBall 0 R)) = 0 by
    apply le_antisymm _ (zero_le _)
    rw [← iUnion_inter_closedBall_nat s 0, image_iUnion]
    exact (measure_iUnion_le _).trans (by simp only [hBounded, tsum_zero, le_rfl])
  intro R
  let μ : Measure E := μH[finrank ℝ E]
  let ν : Measure F := μH[finrank ℝ E]
  have hSmall : ∀ (ε : ℝ≥0), 0 < ε →
      ν (f '' (s ∩ closedBall 0 R)) ≤ (ε : ℝ≥0∞) * μ (closedBall 0 R) :=
    fun ε hε => hausdorffMeasure_image_le_of_rank_loss_bounded
      (fun x hx => (hf x hx.1).mono inter_subset_left) (fun x hx => hRank x hx.1)
      R inter_subset_right hε
  have hLimit : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) * μ (closedBall 0 R))
      (𝓝[>] 0) (𝓝 0) := by
    have hLim : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) * μ (closedBall 0 R))
        (𝓝 0) (𝓝 (((0 : ℝ≥0) : ℝ≥0∞) * μ (closedBall 0 R))) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_coe.2 tendsto_id)
        (Or.inr measure_closedBall_lt_top.ne)
    simpa only [zero_mul, ENNReal.coe_zero] using hLim.mono_left nhdsWithin_le_nhds
  apply le_antisymm _ (zero_le _)
  apply ge_of_tendsto hLimit
  filter_upwards [self_mem_nhdsWithin] with ε hε using hSmall ε hε

/-- For an Euclidean map, the set where the derivative has less than full
column rank has image of zero source-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_image_critical_set_euclidean
    {m n : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    μH[(m : ℝ)] (f '' {x ∈ U | DifferentiableWithinAt ℝ f U x ∧
        finrank ℝ (fderivWithin ℝ f U x).toLinearMap.range < m}) = 0 := by
  let C := {x ∈ U | DifferentiableWithinAt ℝ f U x ∧
    finrank ℝ (fderivWithin ℝ f U x).toLinearMap.range < m}
  have hDiff (x : EuclideanSpace ℝ (Fin m)) (hx : x ∈ C) :
      HasFDerivWithinAt f (fderivWithin ℝ f U x) C x :=
    hx.2.1.hasFDerivWithinAt.mono (fun _ hy => hy.1)
  have hRank (x : EuclideanSpace ℝ (Fin m)) (hx : x ∈ C) :
      ¬ Function.Injective (fderivWithin ℝ f U x) := by
    intro hInj
    have hKer : (fderivWithin ℝ f U x).toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hInj
    have hDim := (fderivWithin ℝ f U x).toLinearMap.finrank_range_add_finrank_ker
    rw [hKer, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hDim
    exact (not_lt_of_ge hDim.ge) hx.2.2
  simpa only [finrank_euclideanSpace_fin] using
    hausdorffMeasure_image_eq_zero_of_rank_loss hDiff hRank

/-- The normalized Hausdorff measure of an Euclidean critical image is zero.

Math Workspace anchor: h-ca95ed5ccd8322fc
-/
theorem euclideanHausdorffMeasure_image_critical_set
    {m n : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    μHE[m] (f '' {x ∈ U | DifferentiableWithinAt ℝ f U x ∧
        finrank ℝ (fderivWithin ℝ f U x).toLinearMap.range < m}) = 0 := by
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    hausdorffMeasure_image_critical_set_euclidean]
  simp

end

end MathLibrary.Analysis

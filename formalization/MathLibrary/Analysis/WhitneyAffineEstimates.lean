import MathLibrary.Analysis.WhitneyGradientCompatibility

/-!
# Estimates for differences of Whitney affine jets

These estimates use the two parts of the gradient Whitney modulus separately:
one controls the affine error at the base points, and one controls the slopes.
-/

namespace MathLibrary.Analysis.Whitney

open Filter InnerProductSpace Metric Set
open scoped BigOperators ENNReal RealInnerProductSpace Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Compare the two affine jets using the error at the first base point and the
difference of the slopes evaluated relative to that point. -/
theorem gradientWhitneyAffine_sub (a : V → ℝ) (g : V → V) (p q x : V) :
    gradientWhitneyAffine a g p x - gradientWhitneyAffine a g q x =
      a p - gradientWhitneyAffine a g q p + ⟪g p - g q, x - p⟫_ℝ := by
  have hSplit : ⟪g q, x - q⟫_ℝ = ⟪g q, x - p⟫_ℝ + ⟪g q, p - q⟫_ℝ := by
    nth_rw 1 [show x - q = (x - p) + (p - q) by abel]
    rw [inner_add_right]
  simp only [gradientWhitneyAffine, inner_sub_left, hSplit]
  ring

/-- A bound on the actual Whitney modulus controls the slopes and the affine
difference at any evaluation point. Equal base points are included. -/
theorem gradientWhitneyAffine_sub_and_gradient_le
    {E : Set V} {a : V → ℝ} {g : V → V} {p q : V}
    (hp : p ∈ E) (hq : q ∈ E) {r B : ℝ} (hB : 0 ≤ B)
    (hModulus : gradientWhitneyModulus E a g r ≤ ENNReal.ofReal B)
    (hClose : ‖p - q‖ ≤ r) (x : V) :
    |gradientWhitneyAffine a g p x - gradientWhitneyAffine a g q x| ≤
      (‖p - q‖ + ‖x - p‖) * B ∧ ‖g p - g q‖ ≤ B := by
  by_cases hEq : p = q
  · subst q
    exact ⟨by simpa only [sub_self, abs_zero, norm_zero, zero_add] using
        mul_nonneg (norm_nonneg (x - p)) hB, by simpa using hB⟩
  have hd : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
  have hBoth := (gradient_whitney_modulus_le_iff hB).mp hModulus p hp q hq hd hClose
  have hRemNonneg : 0 ≤ gradientWhitneyRemainder a g p q :=
    div_nonneg (abs_nonneg _) hd.le
  have hGradient : ‖g p - g q‖ ≤ B :=
    (le_add_of_nonneg_right hRemNonneg).trans hBoth
  have hRem : gradientWhitneyRemainder a g p q ≤ B :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hBoth
  have hValue : |a p - gradientWhitneyAffine a g q p| ≤ B * ‖p - q‖ :=
    (div_le_iff₀ hd).mp hRem
  refine ⟨?_, hGradient⟩
  rw [gradientWhitneyAffine_sub]
  calc
    _ ≤ |a p - gradientWhitneyAffine a g q p| + |⟪g p - g q, x - p⟫_ℝ| := abs_add_le ..
    _ ≤ B * ‖p - q‖ + B * ‖x - p‖ :=
      add_le_add hValue ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hGradient (norm_nonneg _)))
    _ = _ := by ring


/-- The affine jet has the prescribed gradient at every evaluation point. -/
theorem gradientWhitneyAffine_hasFDerivAt (a : V → ℝ) (g : V → V) (p x : V) :
    HasFDerivAt (gradientWhitneyAffine a g p) (toDualMap ℝ V (g p)) x := by
  have h := (toDualMap ℝ V (g p)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
  simpa only [gradientWhitneyAffine, Function.comp_def, id_eq, ContinuousLinearMap.comp_id,
    toDualMap_apply_apply] using h.const_add (a p)

/-- A local finite partition of unity interpolates the selected affine jets with
the value and derivative losses controlled by the Whitney modulus. -/
theorem finite_whitney_blend_estimates {ι : Type*} (t : Finset ι) {E : Set V}
    {a : V → ℝ} {g : V → V} (p : ι → V) {q x : V} {r B D K : ℝ}
    (hq : q ∈ E) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hModulus : gradientWhitneyModulus E a g r ≤ ENNReal.ofReal B)
    (hNear : ∀ i ∈ t, p i ∈ E ∧ ‖p i - q‖ ≤ r ∧ ‖p i - q‖ + ‖x - p i‖ ≤ D)
    (φ : ι → V → ℝ) (dφ : ι → V →L[ℝ] ℝ)
    (hPart : (fun y => ∑ i ∈ t, φ i y) =ᶠ[𝓝 x] fun _ => 1)
    (hPos : ∀ i ∈ t, 0 ≤ φ i x) (hGrad : ∀ i ∈ t, HasFDerivAt (φ i) (dφ i) x)
    (hGradBound : ∑ i ∈ t, ‖dφ i‖ ≤ K) :
    let F := fun y => ∑ i ∈ t, φ i y * gradientWhitneyAffine a g (p i) y
    DifferentiableAt ℝ F x ∧
      |F x - gradientWhitneyAffine a g q x| ≤ D * B ∧
      ‖fderiv ℝ F x - toDualMap ℝ V (g q)‖ ≤ B + D * B * K := by
  dsimp
  let A (i : ι) := gradientWhitneyAffine a g (p i) x
  let A₀ := gradientWhitneyAffine a g q x
  let L (i : ι) := toDualMap ℝ V (g (p i))
  let L₀ := toDualMap ℝ V (g q)
  have hOne : (∑ i ∈ t, φ i x) = 1 := hPart.eq_of_nhds
  have hSumGrad : HasFDerivAt (fun y => ∑ i ∈ t, φ i y) (∑ i ∈ t, dφ i) x :=
    HasFDerivAt.fun_sum hGrad
  have hZero : (∑ i ∈ t, dφ i) = 0 := by
    exact hSumGrad.unique ((hasFDerivAt_const (c := (1 : ℝ)) x).congr_of_eventuallyEq hPart)
  have hA (i : ι) (hi : i ∈ t) : |A i - A₀| ≤ D * B ∧ ‖L i - L₀‖ ≤ B := by
    obtain ⟨hMem, hDist, hSize⟩ := hNear i hi
    obtain ⟨hAff, hSlope⟩ := gradientWhitneyAffine_sub_and_gradient_le hMem hq hB hModulus hDist x
    refine ⟨hAff.trans (mul_le_mul_of_nonneg_right hSize hB), ?_⟩
    simpa only [L, L₀, ← map_sub, LinearIsometry.norm_map] using hSlope
  have hF : HasFDerivAt (fun y => ∑ i ∈ t, φ i y * gradientWhitneyAffine a g (p i) y)
      (∑ i ∈ t, (φ i x • L i + A i • dφ i)) x :=
    HasFDerivAt.fun_sum fun i hi =>
      (hGrad i hi).mul (gradientWhitneyAffine_hasFDerivAt a g (p i) x)
  refine ⟨hF.differentiableAt, ?_, ?_⟩
  · change |(∑ i ∈ t, φ i x * A i) - A₀| ≤ D * B
    have hRearrange :
        (∑ i ∈ t, φ i x * (A i - A₀)) = (∑ i ∈ t, φ i x * A i) - A₀ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hOne, one_mul]
    rw [← hRearrange]
    calc
      _ ≤ ∑ i ∈ t, |φ i x * (A i - A₀)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ t, φ i x * (D * B) := Finset.sum_le_sum fun i hi => by
        rw [abs_mul, abs_of_nonneg (hPos i hi)]
        exact mul_le_mul_of_nonneg_left (hA i hi).1 (hPos i hi)
      _ = _ := by rw [← Finset.sum_mul, hOne, one_mul]
  · rw [hF.fderiv]
    change ‖(∑ i ∈ t, (φ i x • L i + A i • dφ i)) - L₀‖ ≤ _
    have hRearrange :
        (∑ i ∈ t, (φ i x • (L i - L₀) + (A i - A₀) • dφ i)) =
          (∑ i ∈ t, (φ i x • L i + A i • dφ i)) - L₀ := by
      simp only [smul_sub, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_smul, ← Finset.smul_sum, hOne, hZero, one_smul, smul_zero, sub_zero]
      abel
    rw [← hRearrange]
    calc
      _ ≤ ∑ i ∈ t, ‖φ i x • (L i - L₀) + (A i - A₀) • dφ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ t, (φ i x * B + D * B * ‖dφ i‖) := Finset.sum_le_sum fun i hi => by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, Real.norm_eq_abs (φ i x), abs_of_nonneg (hPos i hi),
          Real.norm_eq_abs (A i - A₀)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hA i hi).2 (hPos i hi))
          (mul_le_mul_of_nonneg_right (hA i hi).1 (norm_nonneg _))
      _ = B + D * B * (∑ i ∈ t, ‖dφ i‖) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hOne, one_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hGradBound (mul_nonneg hD hB))


private theorem near_whitney_modulus_bound {E : Set V} {a : V → ℝ} {g : V → V}
    (hCompatible : Tendsto (gradientWhitneyModulus E a g) (𝓝[>] 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, gradientWhitneyModulus E a g r ≤ ENNReal.ofReal ε := by
  obtain ⟨r, hr, hPairs⟩ := tendsto_gradientWhitneyModulus_iff.mp hCompatible ε hε
  exact ⟨r, hr, (gradient_whitney_modulus_le_iff hε.le).mpr hPairs⟩

omit [InnerProductSpace ℝ V] in
private theorem nearest_whitney_point {E : Set V} (hE : IsCompact E) {q : V} (hq : q ∈ E)
    (x : V) : ∃ p ∈ E, infDist x E = dist x p ∧ ‖x - p‖ ≤ ‖x - q‖ ∧
      ‖p - q‖ ≤ 2 * ‖x - q‖ := by
  obtain ⟨p, hp, hClosest⟩ := hE.exists_infDist_eq_dist ⟨q, hq⟩ x
  have hDist : dist x p ≤ dist x q := hClosest ▸ infDist_le_dist_of_mem hq
  have hBound := dist_triangle p x q
  rw [dist_comm p x] at hBound
  have hPq : dist p q ≤ 2 * dist x q := by linarith
  simp only [dist_eq_norm] at hDist hPq
  exact ⟨p, hp, hClosest, hDist, hPq⟩

/-- Close the differentiability estimates across the compact set. The
exterior assumptions are small-scale errors against the affine jet at a
nearest point. The derivative is the actual Fréchet derivative everywhere. -/
theorem contDiff_one_of_whitney_exterior_estimates [CompleteSpace V] {E : Set V} (hE : IsCompact E)
    {a : V → ℝ} {g : V → V} {F : V → ℝ}
    (hCompatible : Tendsto (gradientWhitneyModulus E a g) (𝓝[>] 0) (𝓝 0))
    (hValues : EqOn F a E) (hOff : ContDiffOn ℝ 1 F Eᶜ)
    (hExterior : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ ⦃x p⦄, x ∉ E → p ∈ E →
      infDist x E = dist x p → dist x p < δ →
      |F x - gradientWhitneyAffine a g p x| ≤ ε * dist x p ∧
        ‖fderiv ℝ F x - toDualMap ℝ V (g p)‖ ≤ ε) :
    ContDiff ℝ 1 F ∧ ∀ q ∈ E, HasGradientAt F (g q) q := by
  have hHas (q : V) (hq : q ∈ E) : HasFDerivAt F (toDualMap ℝ V (g q)) q := by
    apply hasFDerivAt_iff_isLittleO.mpr
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    have hQuarter : 0 < ε / 4 := by positivity
    obtain ⟨r, hr, hMod⟩ := near_whitney_modulus_bound hCompatible hQuarter
    obtain ⟨δ, hδ, hNear⟩ := hExterior (ε / 4) hQuarter
    have hRadius : 0 < min (r / 2) δ := lt_min (half_pos hr) hδ
    filter_upwards [ball_mem_nhds q hRadius] with x hx
    have hSmall := mem_ball.mp hx
    have hXq : ‖x - q‖ < r / 2 := by
      rw [← dist_eq_norm]
      exact hSmall.trans_le (min_le_left ..)
    have hxδ := hSmall.trans_le (min_le_right (r / 2) δ)
    change ‖F x - F q - (toDualMap ℝ V (g q)) (x - q)‖ ≤ ε * ‖x - q‖
    rw [Real.norm_eq_abs, hValues hq, sub_sub]
    change |F x - gradientWhitneyAffine a g q x| ≤ ε * ‖x - q‖
    by_cases hxE : x ∈ E
    · have hRadius' : ‖x - q‖ ≤ r := by linarith
      have hValue := (gradientWhitneyAffine_sub_and_gradient_le hxE hq
        hQuarter.le hMod hRadius' x).1
      rw [hValues hxE]
      simp only [gradientWhitneyAffine, sub_self, inner_zero_right, add_zero, norm_zero] at hValue
      exact (by simpa only [gradientWhitneyAffine] using hValue : _ ≤ ‖x - q‖ * (ε / 4)).trans
        (by nlinarith [norm_nonneg (x - q)])
    · obtain ⟨p, hp, hDist, hpNear, hpq⟩ := nearest_whitney_point hE hq x
      have hpδ : dist x p < δ := by
        rw [dist_eq_norm] at hxδ ⊢
        exact hpNear.trans_lt hxδ
      have hExt := (hNear hxE hp hDist hpδ).1
      have hRadius' : ‖p - q‖ ≤ r := by linarith
      have hValue := (gradientWhitneyAffine_sub_and_gradient_le hp hq
        hQuarter.le hMod hRadius' x).1
      have hTriangle : ‖p - q‖ + ‖x - p‖ ≤ 3 * ‖x - q‖ := by linarith
      have hSmallA := mul_le_mul_of_nonneg_left hpNear hQuarter.le
      have hSmallB := mul_le_mul_of_nonneg_right hTriangle hQuarter.le
      rw [dist_eq_norm] at hExt
      calc
        _ ≤ |F x - gradientWhitneyAffine a g p x| +
            |gradientWhitneyAffine a g p x - gradientWhitneyAffine a g q x| := by
          convert abs_add_le (F x - gradientWhitneyAffine a g p x)
            (gradientWhitneyAffine a g p x - gradientWhitneyAffine a g q x) using 2
          ring
        _ ≤ ε * ‖x - q‖ := by linarith
  have hOffAt (x : V) (hx : x ∉ E) : ContDiffAt ℝ 1 F x :=
    hOff.contDiffAt (hE.isClosed.isOpen_compl.mem_nhds hx)
  have hDiff (x : V) : DifferentiableAt ℝ F x := by
    by_cases hx : x ∈ E
    · exact (hHas x hx).differentiableAt
    · exact (hOffAt x hx).differentiableAt one_ne_zero
  have hCont : Continuous (fderiv ℝ F) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases hq : q ∈ E
    · apply Metric.continuousAt_iff.mpr
      intro ε hε
      have hQuarter : 0 < ε / 4 := by positivity
      obtain ⟨r, hr, hMod⟩ := near_whitney_modulus_bound hCompatible hQuarter
      obtain ⟨δ, hδ, hNear⟩ := hExterior (ε / 4) hQuarter
      refine ⟨min (r / 2) δ, lt_min (half_pos hr) hδ, fun x hx => ?_⟩
      have hXq : ‖x - q‖ < r / 2 := by
        rw [← dist_eq_norm]
        exact hx.trans_le (min_le_left ..)
      have hxδ := hx.trans_le (min_le_right (r / 2) δ)
      rw [(hHas q hq).fderiv]
      by_cases hxE : x ∈ E
      · rw [(hHas x hxE).fderiv, dist_eq_norm, ← map_sub, LinearIsometry.norm_map]
        exact ((gradientWhitneyAffine_sub_and_gradient_le hxE hq
          hQuarter.le hMod (by linarith) x).2).trans_lt (by linarith)
      · obtain ⟨p, hp, hDist, hpNear, hpq⟩ := nearest_whitney_point hE hq x
        have hpδ : dist x p < δ := by
          rw [dist_eq_norm] at hxδ ⊢
          exact hpNear.trans_lt hxδ
        have hBound := (hNear hxE hp hDist hpδ).2
        have hG := (gradientWhitneyAffine_sub_and_gradient_le hp hq
          hQuarter.le hMod (by linarith) x).2
        calc
          _ ≤ dist (fderiv ℝ F x) (toDualMap ℝ V (g p)) +
              dist (toDualMap ℝ V (g p)) (toDualMap ℝ V (g q)) := dist_triangle ..
          _ < ε := by
            rw [dist_eq_norm, dist_eq_norm, ← map_sub, LinearIsometry.norm_map]
            linarith
    · exact (hOffAt q hq).continuousAt_fderiv one_ne_zero
  exact ⟨contDiff_one_iff_fderiv.mpr ⟨hDiff, hCont⟩, fun q hq =>
    hasGradientAt_iff_hasFDerivAt.mpr (hHas q hq)⟩

end MathLibrary.Analysis.Whitney

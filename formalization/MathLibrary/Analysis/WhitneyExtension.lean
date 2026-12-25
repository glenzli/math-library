import MathLibrary.Analysis.WhitneyGapGeometry
import MathLibrary.Analysis.WhitneyHermiteGap
import MathLibrary.Analysis.WhitneyCompatibility
import MathLibrary.Analysis.WhitneyHermiteEndpointStability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Whitney's first-order extension on a compact subset of the line

The function and its candidate derivative are chosen together. The value
is prescribed on the compact set, Hermite on the bounded complementary
gaps, and affine on the two unbounded intervals.
-/

namespace MathLibrary.Analysis.Whitney

open Filter Set
open scoped Topology

variable {E : Set ℝ} {a b : ℝ}

private noncomputable def gapAt (hE : IsCompact E) (ha : IsLeast E a) (hb : IsGreatest E b)
    {x : ℝ} (hx : x ∉ E) (hl : ¬ x < a) (hr : ¬ b < x) : Gap E :=
  (exists_gap hE ha.1 hb.1
    (lt_of_le_of_ne (le_of_not_gt hl) fun he => hx (he ▸ ha.1))
    (lt_of_le_of_ne (le_of_not_gt hr) fun he => hx (he.symm ▸ hb.1)) hx).choose

private theorem mem_gapAt (hE : IsCompact E) (ha : IsLeast E a) (hb : IsGreatest E b)
    {x : ℝ} (hx : x ∉ E) (hl : ¬ x < a) (hr : ¬ b < x) :
    x ∈ Ioo (gapAt hE ha hb hx hl hr).left (gapAt hE ha hb hx hl hr).right :=
  (exists_gap hE ha.1 hb.1
    (lt_of_le_of_ne (le_of_not_gt hl) fun he => hx (he ▸ ha.1))
    (lt_of_le_of_ne (le_of_not_gt hr) fun he => hx (he.symm ▸ hb.1)) hx).choose_spec.1

private noncomputable def localHermiteJet (f g : ℝ → ℝ) (gap : Gap E) (x : ℝ) : ℝ × ℝ :=
  (hermiteGap gap.left gap.right (f gap.left) (f gap.right) (g gap.left) (g gap.right) x,
   hermiteGapDerivative gap.left gap.right (f gap.left) (f gap.right) (g gap.left) (g gap.right) x)

/-- The value and candidate derivative of the compact-set extension. -/
noncomputable def compactWhitneyJet (hE : IsCompact E) (ha : IsLeast E a) (hb : IsGreatest E b)
    (f g : ℝ → ℝ) (x : ℝ) : ℝ × ℝ := by
  classical
  exact if hx : x ∈ E then (f x, g x)
    else if hl : x < a then (f a + (x - a) * g a, g a)
    else if hr : b < x then (f b + (x - b) * g b, g b)
    else localHermiteJet f g (gapAt hE ha hb hx hl hr) x

variable (hE : IsCompact E) (ha : IsLeast E a) (hb : IsGreatest E b) (f g : ℝ → ℝ)

private theorem compactWhitneyJet_mem {x : ℝ} (hx : x ∈ E) :
    compactWhitneyJet hE ha hb f g x = (f x, g x) := by simp [compactWhitneyJet, hx]

private theorem compactWhitneyJet_left {x : ℝ} (hx : x < a) :
    compactWhitneyJet hE ha hb f g x = (f a + (x - a) * g a, g a) := by
  have hne : x ∉ E := fun hxE => hx.not_ge (ha.2 hxE)
  simp [compactWhitneyJet, hne, hx]

private theorem compactWhitneyJet_right {x : ℝ} (hx : b < x) :
    compactWhitneyJet hE ha hb f g x = (f b + (x - b) * g b, g b) := by
  have hne : x ∉ E := fun hxE => hx.not_ge (hb.2 hxE)
  have hax : ¬ x < a := not_lt_of_ge ((ha.2 hb.1).trans hx.le)
  simp [compactWhitneyJet, hne, hax, hx]

private theorem compactWhitneyJet_inside_gap (q : Gap E) {x : ℝ} (hx : x ∈ Ioo q.left q.right) :
    compactWhitneyJet hE ha hb f g x = localHermiteJet f g q x := by
  classical
  have hxE : x ∉ E := Set.disjoint_left.mp q.disjoint hx
  have hL : ¬x < a := not_lt_of_ge ((ha.2 q.left_mem).trans hx.1.le)
  have hR : ¬b < x := not_lt_of_ge (hx.2.le.trans (hb.2 q.right_mem))
  have hEq := Gap.eq_of_mem_inter (mem_gapAt hE ha hb hxE hL hR) hx
  simp only [compactWhitneyJet, dif_neg hxE, dif_neg hL, dif_neg hR, hEq]

private theorem compactWhitneyJet_closed_gap (q : Gap E) {x : ℝ} (hx : x ∈ Icc q.left q.right) :
    compactWhitneyJet hE ha hb f g x = localHermiteJet f g q x := by
  obtain ⟨hvL, hvR, hdL, hdR⟩ :=
    hermiteGap_endpoint_data (f₀ := f q.left) (f₁ := f q.right) (g₀ := g q.left) (g₁ := g q.right)
      q.left_lt_right
  rcases hx.1.eq_or_lt with hL | hL
  · subst x
    rw [compactWhitneyJet_mem hE ha hb f g q.left_mem]
    apply Prod.ext
    · exact hvL.symm
    · exact hdL.deriv.symm.trans (hasDerivAt_hermiteGap q.left_lt_right).deriv
  rcases hx.2.eq_or_lt with hR | hR
  · subst x
    rw [compactWhitneyJet_mem hE ha hb f g q.right_mem]
    apply Prod.ext
    · exact hvR.symm
    · exact hdR.deriv.symm.trans (hasDerivAt_hermiteGap q.left_lt_right).deriv
  exact compactWhitneyJet_inside_gap hE ha hb f g q ⟨hL,hR⟩

private theorem isAffineJet (x a : ℝ) (y d : ℝ) :
    HasDerivAt (fun t : ℝ => y + (t - a) * d) d x := by
  simpa using (((hasDerivAt_id x).sub_const a).mul_const d).const_add y

private theorem derivative_at_complement {x : ℝ} (hx : x ∉ E) :
    HasDerivAt (fun t => (compactWhitneyJet hE ha hb f g t).1) (compactWhitneyJet hE ha hb f g x).2 x ∧
      ContinuousAt (fun t => (compactWhitneyJet hE ha hb f g t).2) x := by
  by_cases hL : x < a
  · rw [compactWhitneyJet_left hE ha hb f g hL]
    have hSide : ∀ᶠ t in 𝓝 x, t ∈ Iio a := Iio_mem_nhds hL
    have hNear : ∀ᶠ t in 𝓝 x, compactWhitneyJet hE ha hb f g t = (f a + (t - a) * g a, g a) :=
      hSide.mono (fun _ ht => compactWhitneyJet_left hE ha hb f g ht)
    have hc : ContinuousAt (fun _ : ℝ => g a) x := continuousAt_const
    exact ⟨(isAffineJet x a (f a) (g a)).congr_of_eventuallyEq (hNear.mono fun _ h => congrArg Prod.fst h),
      hc.congr_of_eventuallyEq (hNear.mono fun _ h => congrArg Prod.snd h)⟩
  by_cases hR : b < x
  · rw [compactWhitneyJet_right hE ha hb f g hR]
    have hSide : ∀ᶠ t in 𝓝 x, t ∈ Ioi b := Ioi_mem_nhds hR
    have hNear : ∀ᶠ t in 𝓝 x, compactWhitneyJet hE ha hb f g t = (f b + (t - b) * g b, g b) :=
      hSide.mono (fun _ ht => compactWhitneyJet_right hE ha hb f g ht)
    have hc : ContinuousAt (fun _ : ℝ => g b) x := continuousAt_const
    exact ⟨(isAffineJet x b (f b) (g b)).congr_of_eventuallyEq (hNear.mono fun _ h => congrArg Prod.fst h),
      hc.congr_of_eventuallyEq (hNear.mono fun _ h => congrArg Prod.snd h)⟩
  let q := gapAt hE ha hb hx hL hR
  have hq : x ∈ Ioo q.left q.right := mem_gapAt hE ha hb hx hL hR
  rw [compactWhitneyJet_inside_gap hE ha hb f g q hq]
  have hInside : ∀ᶠ t in 𝓝 x, t ∈ Ioo q.left q.right := Ioo_mem_nhds hq.1 hq.2
  have hNear : ∀ᶠ t in 𝓝 x, compactWhitneyJet hE ha hb f g t = localHermiteJet f g q t :=
    hInside.mono (fun _ ht => compactWhitneyJet_inside_gap hE ha hb f g q ht)
  have hCont : Continuous (fun t => (localHermiteJet f g q t).2) := by
    dsimp [localHermiteJet, hermiteGapDerivative, hermiteGapCoordinate]
    fun_prop
  exact ⟨(hasDerivAt_hermiteGap q.left_lt_right).congr_of_eventuallyEq (hNear.mono fun _ h => congrArg Prod.fst h),
    hCont.continuousAt.congr_of_eventuallyEq (hNear.mono fun _ h => congrArg Prod.snd h)⟩

private theorem exists_patch_toward {x : ℝ} (hx : x ∈ E) (y : ℝ) :
    ∃ z ∈ E, z ∈ uIcc x y ∧ ∃ P D : ℝ → ℝ,
      EqOn (compactWhitneyJet hE ha hb f g) (fun t => (P t, D t)) (uIcc z y) ∧
        ∀ t, HasDerivAt P (D t) t := by
  by_cases hy : y ∈ E
  · refine ⟨y, hy, right_mem_uIcc, (fun t => f y + (t - y) * g y), (fun _ => g y), ?_,
      (fun t => isAffineJet t y (f y) (g y))⟩
    intro t ht
    have h : t = y := by simpa using ht
    subst t
    simp [compactWhitneyJet_mem hE ha hb f g hy]
  by_cases hl : y < a
  · have hax := ha.2 hx
    refine ⟨a, ha.1, mem_uIcc_of_ge hl.le hax, (fun t => f a + (t - a) * g a), (fun _ => g a), ?_,
      (fun t => isAffineJet t a (f a) (g a))⟩
    intro t ht
    rw [uIcc_of_ge hl.le] at ht
    rcases ht.2.eq_or_lt with h | h
    · subst t
      simp [compactWhitneyJet_mem hE ha hb f g ha.1]
    · exact compactWhitneyJet_left hE ha hb f g h
  by_cases hr : b < y
  · have hxb := hb.2 hx
    refine ⟨b, hb.1, mem_uIcc_of_le hxb hr.le, (fun t => f b + (t - b) * g b), (fun _ => g b), ?_,
      (fun t => isAffineJet t b (f b) (g b))⟩
    intro t ht
    rw [uIcc_of_le hr.le] at ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simp [compactWhitneyJet_mem hE ha hb f g hb.1]
    · exact compactWhitneyJet_right hE ha hb f g h
  let q := gapAt hE ha hb hy hl hr
  have hq : y ∈ Ioo q.left q.right := mem_gapAt hE ha hb hy hl hr
  have hSide : x ≤ q.left ∨ q.right ≤ x := by
    rcases le_or_gt x q.left with h | h
    · exact .inl h
    · exact .inr (le_of_not_gt fun hxR => Set.disjoint_left.mp q.disjoint ⟨h, hxR⟩ hx)
  obtain ⟨z, hz, hzxy, hzGap⟩ :
      ∃ z ∈ E, z ∈ uIcc x y ∧ uIcc z y ⊆ Icc q.left q.right := by
    rcases hSide with hxL | hxR
    · refine ⟨q.left, q.left_mem, mem_uIcc_of_le hxL hq.1.le, ?_⟩
      rw [uIcc_of_le hq.1.le]
      exact Icc_subset_Icc le_rfl hq.2.le
    · refine ⟨q.right, q.right_mem, mem_uIcc_of_ge hq.2.le hxR, ?_⟩
      rw [uIcc_of_ge hq.2.le]
      exact Icc_subset_Icc hq.1.le le_rfl
  refine ⟨z, hz, hzxy, (fun t => (localHermiteJet f g q t).1), (fun t => (localHermiteJet f g q t).2),
    fun t ht => compactWhitneyJet_closed_gap hE ha hb f g q (hzGap ht), ?_⟩
  intro t
  exact hasDerivAt_hermiteGap q.left_lt_right

private theorem abs_remainder_of_derivative_bound {P D : ℝ → ℝ} {y z c η : ℝ}
    (hD : ∀ t, HasDerivAt P (D t) t) (hη : ∀ t ∈ uIcc z y, |D t - c| ≤ η) :
    |P y - P z - c * (y - z)| ≤ η * |y - z| := by
  let R : ℝ → ℝ := fun t => P t - c * t
  have hR (t : ℝ) : HasDerivAt R (D t - c) t := by
    simpa only [R, mul_one] using (hD t).sub ((hasDerivAt_id t).const_mul c)
  have h := (convex_uIcc (𝕜 := ℝ) z y).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hR t).differentiableAt) (fun t ht => by rw [(hR t).deriv, Real.norm_eq_abs]; exact hη t ht)
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, R] at h
  convert h using 2
  ring

private theorem derivative_at_member {x : ℝ} (hx : x ∈ E)
    (hω : Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0))
    (hCont : ContinuousAt (fun t => (compactWhitneyJet hE ha hb f g t).2) x) :
    HasDerivAt (fun t => (compactWhitneyJet hE ha hb f g t).1) (g x) x := by
  apply hasDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)
  intro ε hε
  obtain ⟨δ, hδ, hSmall⟩ := tendsto_whitneyRemainderModulus_iff.mp hω (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hNear⟩ := Metric.continuousAt_iff.mp hCont (ε / 2) (half_pos hε)
  have hBall : Metric.ball x (min δ r) ∈ 𝓝 x := Metric.ball_mem_nhds x (lt_min hδ hr)
  filter_upwards [hBall] with y hy
  have hyDist : |y - x| < min δ r := by simpa [Metric.mem_ball, Real.dist_eq] using hy
  obtain ⟨z, hz, hzx, P, D, hPD, hD⟩ := exists_patch_toward hE ha hb f g hx y
  have hzxDist := abs_sub_left_of_mem_uIcc hzx
  have hyzDist := abs_sub_right_of_mem_uIcc hzx
  have hSmallD (t : ℝ) (ht : t ∈ uIcc z y) : |D t - g x| ≤ ε / 2 := by
    have htx : t ∈ uIcc x y := uIcc_subset_uIcc_right hzx ht
    have hDT : dist t x < r := by
      rw [Real.dist_eq]
      exact (abs_sub_left_of_mem_uIcc htx).trans_lt (hyDist.trans_le (min_le_right _ _))
    have h := hNear hDT
    rw [hPD ht, compactWhitneyJet_mem hE ha hb f g hx, Real.dist_eq] at h
    exact h.le
  have hPatch := abs_remainder_of_derivative_bound hD hSmallD
  have hzVal := congrArg Prod.fst (hPD (left_mem_uIcc (a := z) (b := y)))
  have hyVal := congrArg Prod.fst (hPD (right_mem_uIcc (a := z) (b := y)))
  rw [compactWhitneyJet_mem hE ha hb f g hz] at hzVal
  have hData : |f z - f x - g x * (z - x)| ≤ (ε / 2) * |z - x| := by
    by_cases he : z = x
    · simp [he]
    · have hPos : 0 < |z - x| := abs_pos.mpr (sub_ne_zero.mpr he)
      have h := hSmall x hx z hz hPos (hzxDist.trans (hyDist.le.trans (min_le_left _ _)))
      exact (div_le_iff₀ hPos).mp h
  simp only [Real.norm_eq_abs, compactWhitneyJet_mem hE ha hb f g hx, smul_eq_mul]
  rw [hyVal, mul_comm (y - x)]
  change |P y - f x - g x * (y - x)| ≤ ε * |y - x|
  change f z = P z at hzVal
  calc
    _ = |(f z - f x - g x * (z - x)) + (P y - P z - g x * (y - z))| := by rw [hzVal]; ring_nf
    _ ≤ |f z - f x - g x * (z - x)| + |P y - P z - g x * (y - z)| := abs_add_le _ _
    _ ≤ (ε / 2) * |z - x| + (ε / 2) * |y - z| := add_le_add hData hPatch
    _ ≤ (ε / 2) * |y - x| + (ε / 2) * |y - x| :=
      add_le_add (mul_le_mul_of_nonneg_left hzxDist (half_pos hε).le)
        (mul_le_mul_of_nonneg_left hyzDist (half_pos hε).le)
    _ = _ := by ring

private theorem abs_bound_on_compact {u : ℝ → ℝ} (hE : IsCompact E) (hu : ContinuousOn u E) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ E, |u x| ≤ K := by
  obtain ⟨C, hC⟩ := (hE.image_of_continuousOn (continuous_abs.comp_continuousOn hu)).bddAbove
  exact ⟨max 0 C, le_max_left _ _, fun x hx => (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

private theorem candidateDerivative_continuousAt_member {x : ℝ} (hx : x ∈ E)
    (hf : ContinuousOn f E) (hg : ContinuousOn g E)
    (hω : Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0)) :
    ContinuousAt (fun t => (compactWhitneyJet hE ha hb f g t).2) x := by
  obtain ⟨F, hF, hFBound⟩ := abs_bound_on_compact hE hf
  obtain ⟨G, hG, hGBound⟩ := abs_bound_on_compact hE hg
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨δ₀, hδ₀, hRem⟩ := tendsto_whitneyRemainderModulus_iff.mp hω (ε / 8) hε8
  obtain ⟨δ₁, hδ₁, hSlope⟩ := Metric.uniformContinuousOn_iff.mp
    (hE.uniformContinuousOn_of_continuous hg) (ε / 8) hε8
  let θ := min δ₀ δ₁ / 2
  have hθ : 0 < θ := half_pos (lt_min hδ₀ hδ₁)
  have hθ₀ : θ ≤ δ₀ := (half_le_self (lt_min hδ₀ hδ₁).le).trans (min_le_left _ _)
  have hθ₁ : θ ≤ δ₁ := (half_le_self (lt_min hδ₀ hδ₁).le).trans (min_le_right _ _)
  let C := (12 * F / θ + 14 * G) / θ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDen : 0 < 4 * (C + 1) := by positivity
  refine ⟨min δ₁ (ε / (4 * (C + 1))), lt_min hδ₁ (div_pos hε hDen), ?_⟩
  intro y hy
  have hyDist : |y - x| < min δ₁ (ε / (4 * (C + 1))) := by simpa only [Real.dist_eq] using hy
  have hSlopeNear (z : ℝ) (hz : z ∈ E) (hzy : z ∈ uIcc x y) : |g z - g x| < ε / 8 := by
    have hzx : dist z x < δ₁ := by
      rw [Real.dist_eq]
      exact (abs_sub_left_of_mem_uIcc hzy).trans_lt (hyDist.trans_le (min_le_left _ _))
    simpa only [Real.dist_eq] using hSlope z hz x hx hzx
  rw [Real.dist_eq, compactWhitneyJet_mem hE ha hb f g hx]
  by_cases hyE : y ∈ E
  · rw [compactWhitneyJet_mem hE ha hb f g hyE]
    exact (hSlopeNear y hyE right_mem_uIcc).trans (by linarith)
  by_cases hL : y < a
  · rw [compactWhitneyJet_left hE ha hb f g hL]
    exact (hSlopeNear a ha.1 (mem_uIcc_of_ge hL.le (ha.2 hx))).trans (by linarith)
  by_cases hR : b < y
  · rw [compactWhitneyJet_right hE ha hb f g hR]
    exact (hSlopeNear b hb.1 (mem_uIcc_of_le (hb.2 hx) hR.le)).trans (by linarith)
  let q := gapAt hE ha hb hyE hL hR
  have hq : y ∈ Ioo q.left q.right := mem_gapAt hE ha hb hyE hL hR
  have hyq : y ∈ Icc q.left q.right := Ioo_subset_Icc_self hq
  obtain ⟨z, hz, hzxy, hzEndpoint⟩ : ∃ z ∈ E, z ∈ uIcc x y ∧ (z = q.left ∨ z = q.right) := by
    rcases le_or_gt x q.left with h | h
    · exact ⟨q.left, q.left_mem, mem_uIcc_of_le h hq.1.le, .inl rfl⟩
    · have hxr : q.right ≤ x := le_of_not_gt fun hR => Set.disjoint_left.mp q.disjoint ⟨h, hR⟩ hx
      exact ⟨q.right, q.right_mem, mem_uIcc_of_ge hq.2.le hxr, .inr rfl⟩
  have hzq : z ∈ Icc q.left q.right := by
    rcases hzEndpoint with rfl | rfl
    · exact ⟨le_rfl,q.left_lt_right.le⟩
    · exact ⟨q.left_lt_right.le,le_rfl⟩
  let P := hermiteGap q.left q.right (f q.left) (f q.right) (g q.left) (g q.right)
  have hY : (compactWhitneyJet hE ha hb f g y).2 = deriv P y := by
    rw [compactWhitneyJet_inside_gap hE ha hb f g q hq]
    exact (hasDerivAt_hermiteGap q.left_lt_right).deriv.symm
  have hZ : deriv P z = g z := by
    rcases hzEndpoint with rfl | rfl
    · exact (hermiteGap_endpoint_data q.left_lt_right).2.2.1.deriv
    · exact (hermiteGap_endpoint_data q.left_lt_right).2.2.2.deriv
  have hzNear := hSlopeNear z hz hzxy
  rw [hY]
  change |deriv P y - g x| < ε
  by_cases hw : q.right - q.left < θ
  · have hp := sub_pos.mpr q.left_lt_right
    have hA : |hermiteGapA q.left q.right (f q.left) (f q.right) (g q.left)| /
        (q.right - q.left) ≤ ε / 8 := by
      have h := hRem q.left q.left_mem q.right q.right_mem
        (by rw [abs_of_pos hp]; exact hp) (by rw [abs_of_pos hp]; exact hw.le.trans hθ₀)
      simpa only [whitneyRemainderQuotient, hermiteGapA, abs_of_pos hp, mul_comm (g q.left)] using h
    have hB : |g q.right - g q.left| < ε / 8 := by
      have hNear : dist q.right q.left < δ₁ := by rw [Real.dist_eq, abs_of_pos hp]; exact hw.trans_le hθ₁
      simpa only [Real.dist_eq] using hSlope q.right q.right_mem q.left q.left_mem hNear
    have hGap := hermiteGap_deriv_bound (f₀ := f q.left) (f₁ := f q.right) (g₀ := g q.left)
      (g₁ := g q.right) q.left_lt_right hyq
    change |deriv P y - g q.left| ≤ _ at hGap
    rw [hermiteGapB] at hGap
    have hZgap : |g z - g q.left| ≤ ε / 8 := by
      rcases hzEndpoint with rfl | rfl
      · rw [sub_self, abs_zero]; exact hε8.le
      · exact hB.le
    have hZleft : |g q.left - g x| ≤ |g z - g q.left| + |g z - g x| := by
      rw [abs_sub_comm (g z) (g q.left)]
      calc
        _ = |(g q.left - g z) + (g z - g x)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    calc
      _ = |(deriv P y - g q.left) + (g q.left - g x)| := by congr 1; ring
      _ ≤ |deriv P y - g q.left| + |g q.left - g x| := abs_add_le _ _
      _ < ε := by linarith
  · have hLipschitz := hermiteGap_deriv_sub_bound_of_min_length hθ (le_of_not_gt hw)
      (hFBound _ q.left_mem) (hFBound _ q.right_mem) (hGBound _ q.left_mem) (hGBound _ q.right_mem) hyq hzq
    change |deriv P y - deriv P z| ≤ C * |y - z| at hLipschitz
    rw [hZ] at hLipschitz
    have hProd : C * |y - x| < ε / 4 := by
      have hR := (lt_div_iff₀ hDen).mp (hyDist.trans_le (min_le_right _ _))
      nlinarith [mul_nonneg (abs_nonneg (y - x)) hC, abs_nonneg (y - x)]
    have hProd' := (mul_le_mul_of_nonneg_left (abs_sub_right_of_mem_uIcc hzxy) hC).trans_lt hProd
    calc
      _ = |(deriv P y - g z) + (g z - g x)| := by congr 1; ring
      _ ≤ |deriv P y - g z| + |g z - g x| := abs_add_le _ _
      _ < ε := by linarith

/-- The concrete Hermite and exterior-affine construction for compact data. -/
theorem compactWhitneyJet_spec (hf : ContinuousOn f E) (hg : ContinuousOn g E)
    (hω : Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0)) :
    let F := fun t => (compactWhitneyJet hE ha hb f g t).1
    let G := fun t => (compactWhitneyJet hE ha hb f g t).2
    ContDiff ℝ 1 F ∧ EqOn F f E ∧ EqOn (deriv F) g E ∧ ∀ t, HasDerivAt F (G t) t := by
  intro F G
  have hD (x : ℝ) : HasDerivAt F (G x) x ∧ ContinuousAt G x := by
    by_cases hx : x ∈ E
    · have hC := candidateDerivative_continuousAt_member hE ha hb f g hx hf hg hω
      have h := derivative_at_member hE ha hb f g hx hω hC
      have he : G x = g x := congrArg Prod.snd (compactWhitneyJet_mem hE ha hb f g hx)
      exact ⟨he.symm ▸ h, hC⟩
    · exact derivative_at_complement hE ha hb f g hx
  have hDeriv : deriv F = G := funext fun t => (hD t).1.deriv
  have hF : ContDiff ℝ 1 F := contDiff_one_iff_deriv.mpr ⟨fun t => (hD t).1.differentiableAt,
    hDeriv ▸ (continuous_iff_continuousAt.mpr fun t => (hD t).2)⟩
  refine ⟨hF, fun t ht => congrArg Prod.fst (compactWhitneyJet_mem hE ha hb f g ht), ?_, fun t => (hD t).1⟩
  rw [hDeriv]
  exact fun t ht => congrArg Prod.snd (compactWhitneyJet_mem hE ha hb f g ht)

/-- Compact one-dimensional Whitney extension of a value field and a slope field. -/
theorem exists_c1_extension_of_whitney_compatibility (hE : IsCompact E) (hNonempty : E.Nonempty)
    (f g : ℝ → ℝ) (hf : ContinuousOn f E) (hg : ContinuousOn g E)
    (hω : Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ EqOn F f E ∧ EqOn (deriv F) g E := by
  obtain ⟨a, ha⟩ := hE.exists_isLeast hNonempty
  obtain ⟨b, hb⟩ := hE.exists_isGreatest hNonempty
  obtain ⟨hF, hVal, hDeriv, _⟩ := compactWhitneyJet_spec hE ha hb f g hf hg hω
  exact ⟨_, hF, hVal, hDeriv⟩

open scoped ENNReal

/-- The extension rule is additive in the value and slope data. -/
theorem compactWhitneyJet_add (f₁ f₂ g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    compactWhitneyJet hE ha hb (f₁ + f₂) (g₁ + g₂) x =
      compactWhitneyJet hE ha hb f₁ g₁ x + compactWhitneyJet hE ha hb f₂ g₂ x := by
  classical
  unfold compactWhitneyJet
  split_ifs
  all_goals
    apply Prod.ext
    · first | rfl | (simp only [localHermiteJet, hermiteGap, hermiteGapA, hermiteGapB, Prod.fst_add,
        Pi.add_apply]; ring)
    · first | rfl | (simp only [localHermiteJet, hermiteGapDerivative, hermiteGapA, hermiteGapB, Prod.snd_add,
        Pi.add_apply]; ring)

/-- Scaling the value and slope data scales the whole extension. -/
theorem compactWhitneyJet_smul (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    compactWhitneyJet hE ha hb (c • f) (c • g) x = c • compactWhitneyJet hE ha hb f g x := by
  classical
  unfold compactWhitneyJet
  split_ifs
  all_goals
    apply Prod.ext
    · first | rfl | (simp only [localHermiteJet, hermiteGap, hermiteGapA, hermiteGapB, Prod.smul_fst,
        Pi.smul_apply, smul_eq_mul]; ring)
    · first | rfl | (simp only [localHermiteJet, hermiteGapDerivative, hermiteGapA, hermiteGapB, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul]; ring)

private theorem uniform_whitney_modulus_bound {F₀ G₀ : ℝ}
    (hF₀ : 0 ≤ F₀) (hF : ∀ x ∈ E, |f x| ≤ F₀) (hG : ∀ x ∈ E, |g x| ≤ G₀)
    (hω : Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0)) :
    ∃ B : ℝ, ∀ δ : ℝ, whitneyRemainderModulus E f g δ ≤ ENNReal.ofReal B := by
  obtain ⟨d, hd, hSmall⟩ := tendsto_whitneyRemainderModulus_iff.mp hω 1 zero_lt_one
  let B := max 1 (2 * F₀ / d + G₀)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  refine ⟨B, fun δ => (whitney_modulus_le_ofReal_iff hB).mpr ?_⟩
  intro x hx y hy hDist _
  by_cases hxy : |y - x| ≤ d
  · exact (hSmall x hx y hy hDist hxy).trans (le_max_left _ _)
  · have hNear : d ≤ |y - x| := le_of_not_ge hxy
    have hNum : |f y - f x - g x * (y - x)| ≤ 2 * F₀ + G₀ * |y - x| := by
      calc
        _ ≤ |f y - f x| + |-(g x * (y - x))| := abs_add_le _ _
        _ ≤ |f y| + |f x| + |g x| * |y - x| := by
          rw [abs_neg, abs_mul]
          have hSub : |f y - f x| ≤ |f y| + |f x| := by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f y) (-f x)
          exact add_le_add hSub le_rfl
        _ ≤ _ := by linarith [hF x hx, hF y hy,
          mul_le_mul_of_nonneg_right (hG x hx) (abs_nonneg (y - x))]
    change |f y - f x - g x * (y - x)| / |y - x| ≤ B
    calc
      _ ≤ (2 * F₀ + G₀ * |y - x|) / |y - x| := div_le_div_of_nonneg_right hNum hDist.le
      _ = 2 * F₀ / |y - x| + G₀ := by rw [add_div, mul_div_cancel_right₀ _ hDist.ne']
      _ ≤ 2 * F₀ / d + G₀ :=
        add_le_add (div_le_div_of_nonneg_left (show 0 ≤ 2 * F₀ by positivity) hd hNear) le_rfl
      _ ≤ B := le_max_right _ _

/-- The derivative and value bounds for the same Whitney extension, using
actual data suprema and the actual supremum over positive scales. -/
theorem compactWhitneyJet_bounds (hf : ContinuousOn f E) (hg : ContinuousOn g E)
    (hω : Tendsto (whitneyRemainderModulus E f g) (𝓝[>] 0) (𝓝 0)) :
    let H := fun t => (compactWhitneyJet hE ha hb f g t).1
    let F₀ := sSup ((fun t => |f t|) '' E)
    let G₀ := sSup ((fun t => |g t|) '' E)
    let W₀ := ⨆ d : Ioi (0 : ℝ), whitneyRemainderModulus E f g d
    W₀ ≠ ∞ ∧
      sSup ((fun t => |deriv H t|) '' Icc a b) ≤ 3 * G₀ + (3 / 2) * W₀.toReal ∧
      sSup ((fun t => |H t|) '' Icc a b) ≤ F₀ + (b - a) * (3 * G₀ + (3 / 2) * W₀.toReal) := by
  intro H F₀ G₀ W₀
  have hab : a ≤ b := ha.2 hb.1
  have hA : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hFSet := (hE.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove
  have hGSet := (hE.image_of_continuousOn (continuous_abs.comp_continuousOn hg)).bddAbove
  have hF (x : ℝ) (hx : x ∈ E) : |f x| ≤ F₀ := le_csSup hFSet (mem_image_of_mem _ hx)
  have hG (x : ℝ) (hx : x ∈ E) : |g x| ≤ G₀ := le_csSup hGSet (mem_image_of_mem _ hx)
  have hF₀ := (abs_nonneg (f a)).trans (hF a ha.1)
  have hG₀ := (abs_nonneg (g a)).trans (hG a ha.1)
  obtain ⟨B, hUniform⟩ := uniform_whitney_modulus_bound f g hF₀ hF hG hω
  have hW : W₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun d => hUniform d)
  have hωW (d : ℝ) (hd : 0 < d) : whitneyRemainderModulus E f g d ≤ W₀ :=
    le_iSup (fun r : Ioi (0 : ℝ) => whitneyRemainderModulus E f g r) ⟨d, hd⟩
  have hωSlope (d : ℝ) : whitneySlopeModulus E g d ≤ ENNReal.ofReal (2 * G₀) := by
    refine sSup_le ?_
    rintro _ ⟨x, hx, y, hy, _, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    calc
      |g y - g x| ≤ |g y| + |g x| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (g y) (-g x)
      _ ≤ 2 * G₀ := by linarith [hG x hx, hG y hy]
  let K := 3 * G₀ + (3 / 2) * W₀.toReal
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hSpec := compactWhitneyJet_spec hE ha hb f g hf hg hω
  have hDeriv (x : ℝ) (hx : x ∈ Icc a b) : |deriv H x| ≤ K := by
    have h := (hSpec.2.2.2 x).deriv
    rw [h]
    change |(compactWhitneyJet hE ha hb f g x).2| ≤ K
    by_cases hxE : x ∈ E
    · rw [compactWhitneyJet_mem hE ha hb f g hxE]
      exact (hG x hxE).trans (by dsimp [K]; linarith [ENNReal.toReal_nonneg (a := W₀)])
    have hxL : ¬ x < a := not_lt_of_ge hx.1
    have hxR : ¬ b < x := not_lt_of_ge hx.2
    let q := gapAt hE ha hb hxE hxL hxR
    have hq : x ∈ Ioo q.left q.right := mem_gapAt hE ha hb hxE hxL hxR
    have hlen := sub_pos.mpr q.left_lt_right
    have hFinit : whitneyRemainderModulus E f g (q.right - q.left) ≠ ∞ :=
      ne_top_of_le_ne_top hW (hωW _ hlen)
    have hSlopeFin : whitneySlopeModulus E g (q.right - q.left) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hωSlope _)
    have hLocal := hermiteGap_deriv_bound_moduli_real q.left_lt_right q.left_mem q.right_mem
      (Ioo_subset_Icc_self hq) hFinit hSlopeFin
    rw [compactWhitneyJet_inside_gap hE ha hb f g q hq]
    let D := (localHermiteJet f g q x).2
    change |D| ≤ K
    have hD' : deriv (hermiteGap q.left q.right (f q.left) (f q.right) (g q.left) (g q.right)) x = D :=
      (hasDerivAt_hermiteGap q.left_lt_right).deriv
    rw [hD'] at hLocal
    have hR : (whitneyRemainderModulus E f g (q.right - q.left)).toReal ≤ W₀.toReal :=
      ENNReal.toReal_mono hW (hωW _ hlen)
    have hS : (whitneySlopeModulus E g (q.right - q.left)).toReal ≤ 2 * G₀ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hωSlope _)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc
      |D| = |(D - g q.left) + g q.left| := by rw [sub_add_cancel]
      _ ≤ |D - g q.left| + |g q.left| := abs_add_le _ _
      _ ≤ K := by dsimp [K]; linarith [hG q.left q.left_mem]
  refine ⟨hW, csSup_le ((nonempty_Icc.mpr hab).image _) ?_, csSup_le ((nonempty_Icc.mpr hab).image _) ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hDeriv x hx
  · rintro _ ⟨x, hx, rfl⟩
    have hMV := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
      (f := H) (fun t _ => (hSpec.2.2.2 t).differentiableAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hDeriv t ht) hA hx
    have hAt : H a = f a := hSpec.2.1 ha.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1), hAt] at hMV
    change |H x| ≤ F₀ + (b - a) * K
    calc
      _ = |(H x - f a) + f a| := by rw [sub_add_cancel]
      _ ≤ |H x - f a| + |f a| := abs_add_le _ _
      _ ≤ K * (x - a) + F₀ := add_le_add hMV (hF a ha.1)
      _ ≤ K * (b - a) + F₀ := add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hK) le_rfl
      _ = _ := by ring

end MathLibrary.Analysis.Whitney

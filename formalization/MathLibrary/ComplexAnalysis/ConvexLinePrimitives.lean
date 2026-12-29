import MathLibrary.ComplexAnalysis.CircleLineIntegral
import MathLibrary.ComplexAnalysis.TriangleLineIntegral

/-! # Primitives obtained by integrating along a segment -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Convex

@[simp] theorem complexSegmentIntegral_same (f : ℂ → ℂ) (p : ℂ) :
    complexSegmentIntegral f p p = 0 := by
  simp [complexSegmentIntegral_eq]

theorem complexClosedTriangle_subset_of_mem {U : Set ℂ} (hU : Convex ℝ U) {a b c : ℂ}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : complexClosedTriangle a b c ⊆ U := by
  rw [complexClosedTriangle_eq_convexHull]
  exact convexHull_min (by simp [insert_subset_iff, ha, hb, hc]) hU

theorem complexTriangleBoundaryIntegral_swap_last (f : ℂ → ℂ) (a b c : ℂ) :
    complexTriangleBoundaryIntegral f a c b = -complexTriangleBoundaryIntegral f a b c := by
  unfold complexTriangleBoundaryIntegral
  rw [complexSegmentIntegral_reverse f c a, complexSegmentIntegral_reverse f b c,
    complexSegmentIntegral_reverse f a b]
  abel

private theorem complexSegmentIntegral_affineReal (f : ℂ → ℂ) (x v : ℂ) (s t : ℝ) :
    complexSegmentIntegral f (x + (s : ℂ) * v) (x + (t : ℂ) * v) =
      ∫ u in s..t, f (x + (u : ℂ) * v) * v := by
  let H (u : ℝ) := f (x + (u : ℂ) * v) * v
  calc
    _ = ∫ u in (0 : ℝ)..1, (t - s) • H (s + (t - s) * u) := by
      rw [complexSegmentIntegral_eq]
      apply integral_congr
      intro u _
      have hline : complexSegment (x + (s : ℂ) * v) (x + (t : ℂ) * v) u =
          x + (↑(s + (t - s) * u) : ℂ) * v := by
        rw [complexSegment_apply]
        push_cast
        ring
      change f (complexSegment (x + (s : ℂ) * v) (x + (t : ℂ) * v) u) *
          (x + (t : ℂ) * v - (x + (s : ℂ) * v)) = (↑(t - s) : ℂ) * H (s + (t - s) * u)
      rw [hline]
      unfold H
      push_cast
      ring
    _ = (t - s) • (∫ u in (0 : ℝ)..1, H (s + (t - s) * u)) := intervalIntegral.integral_smul _ _
    _ = _ := by
      simpa only [mul_zero, mul_one, add_zero, show s + (t - s) = t by ring] using
        intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) H (t - s) s

/-- Math Workspace anchor: h-d7f772e5ba156817
For a continuous integrand, a collinear traversal contributes zero. -/
theorem complexTriangleBoundaryIntegral_eq_zero_of_collinear {a b c : ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : Convex ℝ U) (hf : ContinuousOn f U) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hcol : Collinear ℝ ({a, b, c} : Set ℂ)) : complexTriangleBoundaryIntegral f a b c = 0 := by
  obtain ⟨x, v, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd ({a, b, c} : Set ℂ)).mp hcol
  obtain ⟨s, hs⟩ := h a (by simp)
  obtain ⟨t, ht⟩ := h b (by simp)
  obtain ⟨u, hu⟩ := h c (by simp)
  let A : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap x (x + v)
  have hA (r : ℝ) : A r = x + (r : ℂ) * v := by
    change AffineMap.lineMap x (x + v) r = _
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left]
    exact add_comm _ _
  have hparams (r w : ℝ) (hr : x + (r : ℂ) * v ∈ U) (hw : x + (w : ℂ) * v ∈ U) :
      IntervalIntegrable (fun y : ℝ => f (x + (y : ℂ) * v) * v) volume r w := by
    have hmap : MapsTo A (uIcc r w) U := by
      intro y hy
      have hseg : A y ∈ [A r -[ℝ] A w] := by
        exact (image_segment ℝ A r w) ▸ mem_image_of_mem A (by simpa only [segment_eq_uIcc] using hy)
      exact hU.segment_subset (hA r ▸ hr) (hA w ▸ hw) hseg
    have hcont : ContinuousOn A (uIcc r w) := AffineMap.lineMap_continuous.continuousOn
    have hint : ContinuousOn (fun y => f (A y) * v) (uIcc r w) := (hf.comp hcont hmap).mul continuousOn_const
    simpa only [hA] using hint.intervalIntegrable
  have hs' : a = x + (s : ℂ) * v := by exact hs.trans (add_comm _ _)
  have ht' : b = x + (t : ℂ) * v := by exact ht.trans (add_comm _ _)
  have hu' : c = x + (u : ℂ) * v := by exact hu.trans (add_comm _ _)
  have hab := hparams s t (hs' ▸ ha) (ht' ▸ hb)
  have hbc := hparams t u (ht' ▸ hb) (hu' ▸ hc)
  rw [complexTriangleBoundaryIntegral, hs', ht', hu', complexSegmentIntegral_affineReal,
    complexSegmentIntegral_affineReal, complexSegmentIntegral_affineReal,
    intervalIntegral.integral_add_adjacent_intervals hab hbc, intervalIntegral.integral_symm s u, add_neg_cancel]

private noncomputable def complexLineForm (f : ℂ → ℂ) (z : ℂ) : ℂ →L[ℂ] ℂ :=
  f z • ContinuousLinearMap.id ℂ ℂ

private theorem complexLineForm_segment (f : ℂ → ℂ) (a b : ℂ) :
    curveIntegral (complexLineForm f) (.segment a b) = complexSegmentIntegral f a b := by
  rw [curveIntegral_segment, complexSegmentIntegral_eq]
  rfl

private theorem hasDerivAt_segment_source {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : ℂ → ℂ} (hf : ContinuousOn f U) {a : ℂ} (ha : a ∈ U) :
    HasDerivAt (complexSegmentIntegral f a) (f a) a := by
  have hω : ContinuousOn (complexLineForm f) U := hf.smul continuousOn_const
  have h := ((HasFDerivWithinAt.curveIntegral_segment_source hconv hω ha).hasFDerivAt (hU.mem_nhds ha)).hasDerivAt
  have he : (fun b : ℂ => curveIntegral (complexLineForm f) (.segment a b)) = complexSegmentIntegral f a :=
    funext (complexLineForm_segment f a)
  rw [he] at h
  simpa only [complexLineForm, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using h

/-- Math Workspace anchor: h-d7f772e5ba156817
The triangle criterion gives the specific primitive obtained from a straight segment. -/
theorem complexSegmentIntegral_hasDerivAt_of_triangle_criterion {D : Set ℂ} {g : ℂ → ℂ}
    (hD : IsOpen D) (hconv : Convex ℝ D) (hg : ContinuousOn g D)
    (hzero : ∀ p q r : ℂ, ¬ Collinear ℝ ({p, q, r} : Set ℂ) → complexClosedTriangle p q r ⊆ D →
      complexTriangleCCWIntegral g p q r = 0)
    {a : ℂ} (ha : a ∈ D) : (∀ z ∈ D, HasDerivAt (complexSegmentIntegral g a) (g z) z) ∧
      complexSegmentIntegral g a a = 0 := by
  refine ⟨?_, complexSegmentIntegral_same _ _⟩
  intro z hz
  have h := (hasDerivAt_segment_source hD hconv hg hz).const_add (complexSegmentIntegral g a z)
  apply h.congr_of_eventuallyEq
  filter_upwards [hD.mem_nhds hz] with y hy
  have htri : complexTriangleBoundaryIntegral g a z y = 0 := by
    by_cases hcol : Collinear ℝ ({a, z, y} : Set ℂ)
    · exact complexTriangleBoundaryIntegral_eq_zero_of_collinear hconv hg ha hz hy hcol
    · have hccw := hzero a z y hcol (complexClosedTriangle_subset_of_mem hconv ha hz hy)
      unfold complexTriangleCCWIntegral at hccw
      split at hccw
      · rw [complexTriangleBoundaryIntegral_swap_last, neg_eq_zero] at hccw
        exact hccw
      · exact hccw
  unfold complexTriangleBoundaryIntegral at htri
  rw [complexSegmentIntegral_reverse g a y] at htri
  linear_combination -htri

/-- Math Workspace anchor: h-894613b7c236d91f
The segment integral is a normalized primitive of a holomorphic function on an open convex set. -/
theorem complexSegmentIntegral_hasDerivAt_on_convex {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D)
    (hconv : Convex ℝ D) (hf : DifferentiableOn ℂ f D) {a : ℂ} (ha : a ∈ D) :
    (∀ z ∈ D, HasDerivAt (complexSegmentIntegral f a) (f z) z) ∧ complexSegmentIntegral f a a = 0 :=
  complexSegmentIntegral_hasDerivAt_of_triangle_criterion hD hconv hf.continuousOn
    (fun _ _ _ _ hsub => complexTriangleCCWIntegral_eq_zero hsub hf) ha

/-- Math Workspace anchor: h-894613b7c236d91f -/
theorem complexLineIntegral_eq_segment_of_convex {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D)
    (hconv : Convex ℝ D) (hf : DifferentiableOn ℂ f D) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPiecewiseC1CurveOn γ a b) (hγD : MapsTo γ (Icc a b) D) :
    complexLineIntegral f γ a b = complexSegmentIntegral f (γ a) (γ b) := by
  obtain ⟨hF, hFa⟩ := complexSegmentIntegral_hasDerivAt_on_convex hD hconv hf
    (hγD (left_mem_Icc.mpr hγ.1.le))
  rw [complexLineIntegral_eq_primitive_endpoints hγ hγD hf.continuousOn hF, hFa, sub_zero]

/-- Math Workspace anchor: h-894613b7c236d91f -/
theorem complexLineIntegral_eq_of_same_endpoints_on_convex {D : Set ℂ} {f : ℂ → ℂ} (hD : IsOpen D)
    (hconv : Convex ℝ D) (hf : DifferentiableOn ℂ f D) {γ δ : ℝ → ℂ} {a b c d : ℝ}
    (hγ : IsPiecewiseC1CurveOn γ a b) (hδ : IsPiecewiseC1CurveOn δ c d)
    (hγD : MapsTo γ (Icc a b) D) (hδD : MapsTo δ (Icc c d) D) (hstart : γ a = δ c) (hfinish : γ b = δ d) :
    complexLineIntegral f γ a b = complexLineIntegral f δ c d := by
  rw [complexLineIntegral_eq_segment_of_convex hD hconv hf hγ hγD,
    complexLineIntegral_eq_segment_of_convex hD hconv hf hδ hδD, hstart, hfinish]

/-- Math Workspace anchor: h-f7d4c27ad2178d95 -/
theorem complexLineIntegral_id_zero_to_one {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsPiecewiseC1CurveOn γ a b) (ha : γ a = 0) (hb : γ b = 1) : complexLineIntegral id γ a b = 1 / 2 := by
  rw [complexLineIntegral_eq_primitive_endpoints hγ (mapsTo_univ _ _) continuous_id.continuousOn
    (fun z _ => hasDerivAt_half_square z), ha, hb]
  norm_num

/-- Math Workspace anchor: h-f7d4c27ad2178d95 -/
theorem complexSegmentIntegral_id_example :
    complexSegmentIntegral id 0 1 = 1 / 2 ∧ complexSegmentIntegral id 0 I = -1 / 2 ∧
      complexSegmentIntegral id I 1 = 1 := by
  have hseg (x y : ℂ) : complexSegmentIntegral id x y = y ^ 2 / 2 - x ^ 2 / 2 :=
    complexSegmentIntegral_eq_relative_primitive (subset_univ _) continuous_id.continuousOn
      (fun z _ => (hasDerivAt_half_square z).hasDerivWithinAt)
  simp only [hseg, I_sq]
  norm_num

end MathLibrary.ComplexAnalysis

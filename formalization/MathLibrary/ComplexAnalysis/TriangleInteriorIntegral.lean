import MathLibrary.ComplexAnalysis.TriangleLineIntegral

/-! # Boundary continuity in the Cauchy triangle theorem -/

namespace MathLibrary.ComplexAnalysis

open Set intervalIntegral
open scoped Convex

private theorem homothety_mem_interior {S : Set ℂ} (hconv : Convex ℝ S) {p z : ℂ}
    (hp : p ∈ interior S) (hz : z ∈ S) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    AffineMap.homothety p r z ∈ interior S := by
  have h := hconv.combo_interior_self_mem_interior hp hz (sub_pos.mpr hr.2) hr.1.le
    (sub_add_cancel (1 : ℝ) r)
  have he : (1 - r) • p + r • z = AffineMap.homothety p r z := by
    rw [AffineMap.homothety_apply]
    change (↑(1 - r) : ℂ) * p + (r : ℂ) * z = (r : ℂ) * (z - p) + p
    push_cast
    ring
  exact he ▸ h

private theorem norm_real_smul (r : ℝ) (z : ℂ) : ‖r • z‖ = |r| * ‖z‖ := by
  change ‖(r : ℂ) * z‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Math Workspace anchor: h-36ec6153e95047c7
The scaled pullbacks in the shrinking-triangle argument converge uniformly on the closed triangle. -/
theorem complexTriangle_homothety_uniform_error {a b c p : ℂ} {f : ℂ → ℂ}
    (hp : p ∈ interior (complexClosedTriangle a b c)) (hf : ContinuousOn f (complexClosedTriangle a b c))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) 1, 1 - r < δ →
      ∀ z ∈ complexClosedTriangle a b c, ‖f z - r • f (AffineMap.homothety p r z)‖ ≤ ε := by
  let T := complexClosedTriangle a b c
  have hc : Convex ℝ T := convex_convexHull _ _
  have hcompact := isCompact_complexClosedTriangle a b c
  have hn : T.Nonempty := ⟨p, interior_subset hp⟩
  let g (z : ℂ) := max ‖z - p‖ ‖f z‖
  have hnorm : ContinuousOn (fun z : ℂ => ‖z - p‖) T := by fun_prop
  have hg : ContinuousOn g T := hnorm.sup hf.norm
  obtain ⟨z₀, _, hz₀⟩ := hcompact.exists_isMaxOn hn hg
  let B := max 1 (g z₀)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hb₁ (z : ℂ) (hz : z ∈ T) : ‖z - p‖ ≤ B :=
    (le_max_left _ _).trans ((hz₀ hz).trans (le_max_right _ _))
  have hb₂ (z : ℂ) (hz : z ∈ T) : ‖f z‖ ≤ B :=
    (le_max_right _ _).trans ((hz₀ hz).trans (le_max_right _ _))
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf) (ε / 2) (by positivity)
  refine ⟨min η (ε / 2) / B, by positivity, ?_⟩
  intro r hr hnear z hz
  let w := AffineMap.homothety p r z
  have hw : w ∈ T := interior_subset (homothety_mem_interior hc hp hz hr)
  have hsign : 0 ≤ 1 - r := sub_nonneg.mpr hr.2.le
  have hnear' := (lt_div_iff₀ hB).mp hnear
  have hdist : dist z w < η := by
    rw [Complex.dist_eq]
    have he : z - w = (1 - r) • (z - p) := by
      change z - ((r : ℂ) * (z - p) + p) = (↑(1 - r) : ℂ) * (z - p)
      push_cast
      ring
    rw [he, norm_real_smul, abs_of_nonneg hsign]
    exact ((mul_le_mul_of_nonneg_left (hb₁ z hz) hsign).trans_lt hnear').trans_le (min_le_left _ _)
  have hfun := huc z hz w hw hdist
  rw [Complex.dist_eq] at hfun
  have hmul : ‖(1 - r) • f w‖ ≤ ε / 2 := by
    rw [norm_real_smul, abs_of_nonneg hsign]
    exact ((mul_le_mul_of_nonneg_left (hb₂ w hw) hsign).trans_lt hnear').le.trans (min_le_right _ _)
  change ‖f z - r • f w‖ ≤ ε
  have he : f z - r • f w = (f z - f w) + (1 - r) • f w := by
    change f z - (r : ℂ) * f w = f z - f w + (↑(1 - r) : ℂ) * f w
    push_cast
    ring
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

theorem complexSegmentIntegral_homothety (p a b : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    complexSegmentIntegral f (AffineMap.homothety p r a) (AffineMap.homothety p r b) =
      complexSegmentIntegral (fun z => r • f (AffineMap.homothety p r z)) a b := by
  simp only [complexSegmentIntegral_eq]
  apply integral_congr
  intro t _
  change f (complexSegment (AffineMap.homothety p r a) (AffineMap.homothety p r b) t) *
      (AffineMap.homothety p r b - AffineMap.homothety p r a) =
      (r • f (AffineMap.homothety p r (complexSegment a b t))) * (b - a)
  rw [show complexSegment (AffineMap.homothety p r a) (AffineMap.homothety p r b) t =
    AffineMap.homothety p r (complexSegment a b t) from ((AffineMap.homothety p r).apply_lineMap _ _ _).symm]
  have hdiff : AffineMap.homothety p r b - AffineMap.homothety p r a = r • (b - a) := by
    change ((r : ℂ) * (b - p) + p) - ((r : ℂ) * (a - p) + p) = (r : ℂ) * (b - a)
    ring
  rw [hdiff]
  change _ * ((r : ℂ) * (b - a)) = ((r : ℂ) * _) * (b - a)
  ring

private theorem complexSegmentIntegral_sub {f g : ℂ → ℂ} {a b : ℂ}
    (hf : ContinuousOn f [a -[ℝ] b]) (hg : ContinuousOn g [a -[ℝ] b]) :
    complexSegmentIntegral (fun z => f z - g z) a b = complexSegmentIntegral f a b - complexSegmentIntegral g a b := by
  have hγ : ContinuousOn (complexSegment a b) (Icc 0 1) :=
    (contDiff_complexSegment a b).continuous.continuousOn
  have hconst : ContinuousOn (fun _ : ℝ => b - a) (Icc 0 1) := continuousOn_const
  have hfi : IntervalIntegrable (fun t => f (complexSegment a b t) * (b - a)) MeasureTheory.volume 0 1 :=
    ((hf.comp hγ (complexSegment_mapsTo a b)).mul hconst).intervalIntegrable_of_Icc zero_le_one
  have hgi : IntervalIntegrable (fun t => g (complexSegment a b t) * (b - a)) MeasureTheory.volume 0 1 :=
    ((hg.comp hγ (complexSegment_mapsTo a b)).mul hconst).intervalIntegrable_of_Icc zero_le_one
  simp only [complexSegmentIntegral_eq, sub_mul]
  exact integral_sub hfi hgi

private theorem norm_complexTriangleBoundaryIntegral_le {a b c : ℂ} {f : ℂ → ℂ} {M : ℝ}
    (hf : ContinuousOn f (complexClosedTriangle a b c)) (hM : ∀ z ∈ complexClosedTriangle a b c, ‖f z‖ ≤ M) :
    ‖complexTriangleBoundaryIntegral f a b c‖ ≤ M * complexTrianglePerimeter a b c := by
  have htrace := complexTriangleBoundaryTrace_subset a b c
  have hbound {x y : ℂ} (hsub : [x -[ℝ] y] ⊆ complexClosedTriangle a b c) :
      ‖complexSegmentIntegral f x y‖ ≤ M * ‖y - x‖ := by
    have hp := isPiecewiseC1CurveOn_of_contDiffOn zero_lt_one (contDiff_complexSegment x y).contDiffOn
    have ht : complexCurveTrace (complexSegment x y) 0 1 ⊆ complexClosedTriangle a b c :=
      fun _ ⟨_, hz, he⟩ => he ▸ hsub (complexSegment_mapsTo x y hz)
    rw [complexSegmentIntegral, ← complexCurveLength_complexSegment]
    exact norm_complexLineIntegral_le_mul_length hp (hf.mono ht) fun t ht' => hM _ (hsub (complexSegment_mapsTo x y ht'))
  have h₁ := hbound (subset_union_left.trans (subset_union_left.trans htrace))
  have h₂ := hbound (subset_union_right.trans (subset_union_left.trans htrace))
  have h₃ := hbound (subset_union_right.trans htrace)
  unfold complexTriangleBoundaryIntegral complexTrianglePerimeter
  apply (norm_add_le _ _).trans
  have hsum := norm_add_le (complexSegmentIntegral f a b) (complexSegmentIntegral f b c)
  rw [mul_add, mul_add]
  linarith

/-- Math Workspace anchor: h-36ec6153e95047c7
Continuous boundary values suffice when `f` is holomorphic on the open triangle. -/
theorem complexTriangleBoundaryIntegral_eq_zero_of_continuousOn_interior {a b c p : ℂ} {f : ℂ → ℂ}
    (hp : p ∈ interior (complexClosedTriangle a b c)) (hf : ContinuousOn f (complexClosedTriangle a b c))
    (hhol : DifferentiableOn ℂ f (interior (complexClosedTriangle a b c))) :
    complexTriangleBoundaryIntegral f a b c = 0 := by
  let T := complexClosedTriangle a b c
  have hc : Convex ℝ T := convex_convexHull _ _
  have htrace := complexTriangleBoundaryTrace_subset a b c
  have ha : a ∈ T := subset_convexHull ℝ _ (mem_range_self (0 : Fin 3))
  have hb : b ∈ T := subset_convexHull ℝ _ (mem_range_self (1 : Fin 3))
  have hcc : c ∈ T := subset_convexHull ℝ _ (mem_range_self (2 : Fin 3))
  have hP : 0 ≤ complexTrianglePerimeter a b c := by unfold complexTrianglePerimeter; positivity
  apply norm_eq_zero.mp
  apply le_antisymm ?_ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / (complexTrianglePerimeter a b c + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, herr⟩ := complexTriangle_homothety_uniform_error hp hf hη
  let r := 1 - min (δ / 2) (1 / 2)
  have hr : r ∈ Ioo (0 : ℝ) 1 := by
    have hm : 0 < min (δ / 2) (1 / 2) := by positivity
    have hmax : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hnear : 1 - r < δ := by
    have hm : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    dsimp [r]
    linarith
  let H := AffineMap.homothety p r
  let g (z : ℂ) := r • f (H z)
  have hH : MapsTo H T (interior T) := fun _ hz => homothety_mem_interior hc hp hz hr
  have hinner : complexClosedTriangle (H a) (H b) (H c) ⊆ interior T := by
    rw [complexClosedTriangle_eq_convexHull]
    refine convexHull_min ?_ hc.interior
    intro x hx
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hx : x = H a ∨ x = H b ∨ x = H c)
      with h | h | h
    · exact h.symm ▸ hH ha
    · exact h.symm ▸ hH hb
    · exact h.symm ▸ hH hcc
  have hzero := complexTriangleBoundaryIntegral_eq_zero hinner hhol
  simp only [complexTriangleBoundaryIntegral, H, complexSegmentIntegral_homothety] at hzero
  have hg : ContinuousOn g T := (hf.comp H.continuous_of_finiteDimensional.continuousOn
    (fun _ hz => interior_subset (hH hz))).const_smul r
  have hpq : [a -[ℝ] b] ⊆ T := subset_union_left.trans (subset_union_left.trans htrace)
  have hqr : [b -[ℝ] c] ⊆ T := subset_union_right.trans (subset_union_left.trans htrace)
  have hrp : [c -[ℝ] a] ⊆ T := subset_union_right.trans htrace
  have hsplit : complexTriangleBoundaryIntegral (fun z => f z - g z) a b c = complexTriangleBoundaryIntegral f a b c := by
    rw [complexTriangleBoundaryIntegral, complexTriangleBoundaryIntegral,
      complexSegmentIntegral_sub (hf.mono hpq) (hg.mono hpq),
      complexSegmentIntegral_sub (hf.mono hqr) (hg.mono hqr),
      complexSegmentIntegral_sub (hf.mono hrp) (hg.mono hrp)]
    change complexSegmentIntegral g a b + complexSegmentIntegral g b c + complexSegmentIntegral g c a = 0 at hzero
    linear_combination -hzero
  rw [← hsplit, zero_add]
  refine (norm_complexTriangleBoundaryIntegral_le (hf.sub hg) (herr r hr hnear)).trans ?_
  calc
    η * complexTrianglePerimeter a b c ≤ η * (complexTrianglePerimeter a b c + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ _ (by linarith)

/-- Math Workspace anchor: h-36ec6153e95047c7
The nondegenerate triangle supplies a center in its own interior. -/
theorem complexTriangleCCWIntegral_eq_zero_of_continuousOn_interior {a b c : ℂ} {f : ℂ → ℂ}
    (hnd : AffineIndependent ℝ (![a, b, c] : Fin 3 → ℂ))
    (hf : ContinuousOn f (complexClosedTriangle a b c))
    (hhol : DifferentiableOn ℂ f (interior (complexClosedTriangle a b c))) :
    complexTriangleCCWIntegral f a b c = 0 := by
  obtain ⟨B, hB, _, _, _⟩ := complexClosedTriangle_barycentric hnd
  have hp : Finset.univ.centroid ℝ (![a, b, c] : Fin 3 → ℂ) ∈ interior (complexClosedTriangle a b c) := by
    simpa only [hB, complexClosedTriangle] using B.centroid_mem_interior_convexHull
  have hz := complexTriangleBoundaryIntegral_eq_zero_of_continuousOn_interior hp hf hhol
  unfold complexTriangleCCWIntegral
  split
  · have hswap : complexClosedTriangle a c b = complexClosedTriangle a b c := by
      simp only [complexClosedTriangle_eq_convexHull, Set.pair_comm c b]
    exact complexTriangleBoundaryIntegral_eq_zero_of_continuousOn_interior
      (hswap.symm ▸ hp) (hswap.symm ▸ hf) (hswap.symm ▸ hhol)
  · exact hz

end MathLibrary.ComplexAnalysis

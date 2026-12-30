import MathLibrary.ComplexAnalysis.LineIntegralPaths
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # The Cauchy triangle theorem and cancellation along a diagonal -/

namespace MathLibrary.ComplexAnalysis

open Set intervalIntegral
open scoped BigOperators Convex

/-- The closed triangle, including all collinear and repeated-vertex cases. -/
def complexClosedTriangle (p q r : ℂ) : Set ℂ := convexHull ℝ (range ![p, q, r])

theorem complexClosedTriangle_eq_convexHull (p q r : ℂ) :
    complexClosedTriangle p q r = convexHull ℝ ({p, q, r} : Set ℂ) := by
  simp_rw [complexClosedTriangle, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]

theorem complexClosedTriangle_mem_iff (p q r z : ℂ) :
    z ∈ complexClosedTriangle p q r ↔ ∃ w : Fin 3 → ℝ,
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • (![p, q, r] : Fin 3 → ℂ) i) = z := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℂ := ∑ i, (LinearMap.proj i).smulRight ((![p, q, r] : Fin 3 → ℂ) i)
  have hL (w : Fin 3 → ℝ) : L w = ∑ i, w i • (![p, q, r] : Fin 3 → ℂ) i := by
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    rfl
  have hLsingle (i : Fin 3) : L (Pi.single i 1) = (![p, q, r] : Fin 3 → ℂ) i := by
    simp [hL, Pi.single_apply]
  have himage : complexClosedTriangle p q r = L '' stdSimplex ℝ (Fin 3) := by
    rw [complexClosedTriangle, ← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull,
      ← range_comp]
    congr 1
    simp only [Function.comp_def, hLsingle]
  rw [himage]
  simp only [mem_image, stdSimplex, mem_setOf_eq, hL, and_assoc]

theorem isCompact_complexClosedTriangle (p q r : ℂ) : IsCompact (complexClosedTriangle p q r) :=
  (finite_range _).isCompact_convexHull ℝ

private theorem closedTriangle_vertex (p q r : ℂ) (i : Fin 3) :
    (![p, q, r] : Fin 3 → ℂ) i ∈ complexClosedTriangle p q r :=
  subset_convexHull ℝ _ (mem_range_self i)

/-- For noncollinear vertices, the affine coordinates give the open interior by strict positivity. -/
theorem complexClosedTriangle_barycentric {p q r : ℂ}
    (hv : AffineIndependent ℝ (![p, q, r] : Fin 3 → ℂ)) :
    ∃ b : AffineBasis (Fin 3) ℝ ℂ, (⇑b : Fin 3 → ℂ) = ![p, q, r] ∧
      (∀ i, Continuous (b.coord i)) ∧
      complexClosedTriangle p q r = {z | ∀ i, 0 ≤ b.coord i z} ∧
      interior (complexClosedTriangle p q r) = {z | ∀ i, 0 < b.coord i z} := by
  let b : AffineBasis (Fin 3) ℝ ℂ := ⟨![p, q, r], hv,
    hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Complex.finrank_real_complex])⟩
  exact ⟨b, rfl, continuous_barycentric_coord b, b.convexHull_eq_nonneg_coord, b.interior_convexHull⟩

/-- The boundary trace is the union of the three closed segments. -/
def complexTriangleBoundaryTrace (p q r : ℂ) : Set ℂ :=
  [p -[ℝ] q] ∪ [q -[ℝ] r] ∪ [r -[ℝ] p]

theorem complexTriangleBoundaryTrace_subset (p q r : ℂ) :
    complexTriangleBoundaryTrace p q r ⊆ complexClosedTriangle p q r := by
  have hc := convex_convexHull ℝ (range (![p, q, r] : Fin 3 → ℂ))
  have hp : p ∈ complexClosedTriangle p q r := closedTriangle_vertex p q r 0
  have hq : q ∈ complexClosedTriangle p q r := closedTriangle_vertex p q r 1
  have hr : r ∈ complexClosedTriangle p q r := closedTriangle_vertex p q r 2
  exact union_subset (union_subset (hc.segment_subset hp hq) (hc.segment_subset hq hr)) (hc.segment_subset hr hp)

theorem complexClosedTriangle_eq_segment_of_collinear {p q r : ℂ}
    (h : Collinear ℝ (range (![p, q, r] : Fin 3 → ℂ))) :
    ∃ a b : ℂ, complexClosedTriangle p q r = [a -[ℝ] b] := by
  let vtx : Fin 3 → ℂ := ![p, q, r]
  obtain ⟨x, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (range vtx)).mp h
  choose t ht using fun i : Fin 3 => hv (vtx i) (mem_range_self i)
  let L : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap x (x + v)
  have hL (i : Fin 3) : L (t i) = vtx i := by
    rw [ht i]
    change L (t i) = (t i) • v + x
    rw [show L (t i) = (t i) • ((x + v) - x) + x from AffineMap.lineMap_apply_module' _ _ _]
    rw [add_sub_cancel_left]
  have him : L '' range t = range vtx := by
    rw [← range_comp]
    exact congrArg range (funext hL)
  have hK : IsCompact (range t) := (finite_range t).isCompact
  have hn : (range t).Nonempty := ⟨t 0, mem_range_self _⟩
  obtain ⟨lo, hlo, hlo'⟩ := hK.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨hi, hhi, hhi'⟩ := hK.exists_isMaxOn hn continuous_id.continuousOn
  have hh : lo ≤ hi := hlo' hhi
  have hinterval : convexHull ℝ (range t) = [lo -[ℝ] hi] := by
    have hconv : Convex ℝ [lo -[ℝ] hi] := by
      rw [segment_eq_Icc hh]
      exact convex_Icc _ _
    refine Subset.antisymm (convexHull_min ?_ hconv) ?_
    · rw [segment_eq_Icc hh]
      exact fun y hy => ⟨hlo' hy, hhi' hy⟩
    · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hlo) (subset_convexHull ℝ _ hhi)
  refine ⟨L lo, L hi, ?_⟩
  change convexHull ℝ (range vtx) = _
  rw [← him, ← L.image_convexHull, hinterval]
  exact image_segment ℝ L lo hi

theorem complexTriangleBoundaryTrace_eq_frontier {p q r : ℂ}
    (hv : AffineIndependent ℝ (![p, q, r] : Fin 3 → ℂ)) :
    complexTriangleBoundaryTrace p q r = frontier (complexClosedTriangle p q r) := by
  obtain ⟨b, hb, _, hclosed, hinterior⟩ := complexClosedTriangle_barycentric hv
  have hb₀ : b 0 = p := congrFun hb 0
  have hb₁ : b 1 = q := congrFun hb 1
  have hb₂ : b 2 = r := congrFun hb 2
  have hcoord {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) {z : ℂ} (hz : z ∈ [b i -[ℝ] b j]) :
      b.coord k z = 0 := by
    have hz' : z ∈ AffineMap.lineMap (b i) (b j) '' Icc (0 : ℝ) 1 :=
      (segment_eq_image_lineMap ℝ (b i) (b j)) ▸ hz
    obtain ⟨t, _, rfl⟩ := hz'
    rw [AffineMap.apply_lineMap]
    simp [hki, hkj]
  have hedge {x y z : ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsum : s + t = 1)
      (hz : s • x + t • y = z) : z ∈ [x -[ℝ] y] := by
    have hst : s = 1 - t := by linarith
    apply (segment_eq_image_lineMap ℝ x y).symm ▸ (show z ∈ AffineMap.lineMap x y '' Icc (0 : ℝ) 1 from ?_)
    refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
    change complexSegment x y t = z
    rw [complexSegment_apply, ← hz, hst]
    change x + (t : ℂ) * (y - x) = (↑(1 - t) : ℂ) * x + (t : ℂ) * y
    push_cast
    ring
  rw [frontier, (isCompact_complexClosedTriangle p q r).isClosed.closure_eq]
  ext z
  constructor
  · intro hz
    refine ⟨complexTriangleBoundaryTrace_subset p q r hz, ?_⟩
    rw [hinterior]
    intro hpos
    have hc : ∃ i : Fin 3, b.coord i z = 0 := by
      rcases hz with (h | h) | h
      · exact ⟨2, hcoord (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
          (by simpa only [hb₀, hb₁] using h)⟩
      · exact ⟨0, hcoord (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
          (by simpa only [hb₁, hb₂] using h)⟩
      · exact ⟨1, hcoord (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
          (by simpa only [hb₂, hb₀] using h)⟩
    obtain ⟨i, hi⟩ := hc
    exact (hpos i).ne' hi
  · rintro ⟨hz, hno⟩
    rw [hclosed] at hz
    rw [hinterior] at hno
    change ¬ ∀ i, 0 < b.coord i z at hno
    push Not at hno
    obtain ⟨i, hi⟩ := hno
    have hzero := hi.antisymm (hz i)
    have hsum := b.sum_coord_apply_eq_one z
    have hval := b.linear_combination_coord_eq_self z
    rw [Fin.sum_univ_three] at hsum hval
    rw [hb₀, hb₁, hb₂] at hval
    change (↑(b.coord 0 z) : ℂ) * p + (↑(b.coord 1 z) : ℂ) * q + (↑(b.coord 2 z) : ℂ) * r = z at hval
    fin_cases i
    · change b.coord 0 z = 0 at hzero
      exact Or.inl (Or.inr (hedge (hz 1) (hz 2) (by linarith only [hsum, hzero]) (by simpa [hzero] using hval)))
    · change b.coord 1 z = 0 at hzero
      exact Or.inr (hedge (hz 2) (hz 0) (by linarith only [hsum, hzero]) (by simpa [hzero, add_comm] using hval))
    · change b.coord 2 z = 0 at hzero
      exact Or.inl (Or.inl (hedge (hz 0) (hz 1) (by linarith only [hsum, hzero]) (by simpa [hzero] using hval)))

/-- Length of the three-edge boundary traversal. -/
noncomputable def complexTrianglePerimeter (p q r : ℂ) : ℝ := ‖q - p‖ + ‖r - q‖ + ‖p - r‖

/-- Length of the longest side. -/
noncomputable def complexTriangleLongestSide (p q r : ℂ) : ℝ := max ‖q - p‖ (max ‖r - q‖ ‖p - r‖)

theorem complexTrianglePerimeter_eq (p q r : ℂ) :
    complexTrianglePerimeter p q r = complexCurveLength (complexSegment p q) 0 1 +
      complexCurveLength (complexSegment q r) 0 1 + complexCurveLength (complexSegment r p) 0 1 := by
  simp only [complexTrianglePerimeter, complexCurveLength_complexSegment]

/-- The signed determinant of the two edge vectors is positive for counterclockwise order. -/
noncomputable def complexTriangleOrientation (p q r : ℂ) : ℝ :=
  (q - p).re * (r - p).im - (q - p).im * (r - p).re

theorem complexTriangleOrientation_swap (p q r : ℂ) :
    complexTriangleOrientation p r q = -complexTriangleOrientation p q r := by
  unfold complexTriangleOrientation
  ring

theorem complexTriangleOrientation_eq_zero_of_collinear {p q r : ℂ}
    (h : Collinear ℝ ({p, q, r} : Set ℂ)) : complexTriangleOrientation p q r = 0 := by
  obtain ⟨x, v, hx⟩ := (collinear_iff_exists_forall_eq_smul_vadd ({p, q, r} : Set ℂ)).mp h
  obtain ⟨s, hs⟩ := hx p (by simp)
  obtain ⟨t, ht⟩ := hx q (by simp)
  obtain ⟨u, hu⟩ := hx r (by simp)
  change p = (s : ℂ) * v + x at hs
  change q = (t : ℂ) * v + x at ht
  change r = (u : ℂ) * v + x at hu
  unfold complexTriangleOrientation
  rw [hs, ht, hu]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The boundary integral in the indicated cyclic order, also used for degenerate triangles. -/
noncomputable def complexTriangleBoundaryIntegral (f : ℂ → ℂ) (p q r : ℂ) : ℂ :=
  complexSegmentIntegral f p q + complexSegmentIntegral f q r + complexSegmentIntegral f r p

/-- Choose the counterclockwise order when the triangle is nondegenerate. -/
noncomputable def complexTriangleCCWIntegral (f : ℂ → ℂ) (p q r : ℂ) : ℂ :=
  if complexTriangleOrientation p q r < 0 then complexTriangleBoundaryIntegral f p r q
  else complexTriangleBoundaryIntegral f p q r

theorem complexSegmentIntegral_eq_relative_primitive {f F : ℂ → ℂ} {S : Set ℂ} {p q : ℂ}
    (hS : [p -[ℝ] q] ⊆ S) (hf : ContinuousOn f S) (hF : ∀ z ∈ S, HasDerivWithinAt F (f z) S z) :
    complexSegmentIntegral f p q = F q - F p := by
  have hmap : MapsTo (complexSegment p q) (Icc 0 1) S := fun _ ht => hS (complexSegment_mapsTo p q ht)
  have hcontF : ContinuousOn F S := fun z hz => (hF z hz).continuousWithinAt
  have hplain : ContinuousOn (complexSegment p q) (Icc 0 1) :=
    (contDiff_complexSegment p q).continuous.continuousOn
  have hint : ContinuousOn (fun t => f (complexSegment p q t) * (q - p)) (Icc (0 : ℝ) 1) :=
    (hf.comp hplain hmap).mul continuousOn_const
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt (F ∘ complexSegment p q) (f (complexSegment p q t) * (q - p)) t := by
    have h := (hF _ (hmap (Ioo_subset_Icc_self ht))).comp t (hasDerivAt_complexSegment p q t).hasDerivWithinAt hmap
    exact h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [complexSegmentIntegral_eq]
  simpa only [Function.comp_apply, complexSegment_zero, complexSegment_one] using
    integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hcontF.comp hplain hmap) hd
      (hint.intervalIntegrable_of_Icc zero_le_one)

/-- Math Workspace anchor: h-6960a5545e91d686
The Cauchy triangle theorem, in any cyclic order of the vertices. -/
theorem complexTriangleBoundaryIntegral_eq_zero {p q r : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hT : complexClosedTriangle p q r ⊆ U) (hf : DifferentiableOn ℂ f U) :
    complexTriangleBoundaryIntegral f p q r = 0 := by
  have hdiff := hf.mono hT
  have hconv := convex_convexHull ℝ (range (![p, q, r] : Fin 3 → ℂ))
  obtain ⟨F, hF⟩ := hconv.exists_forall_hasDerivWithinAt hdiff
  have htrace := complexTriangleBoundaryTrace_subset p q r
  have h₁ : [p -[ℝ] q] ⊆ complexClosedTriangle p q r := subset_union_left.trans (subset_union_left.trans htrace)
  have h₂ : [q -[ℝ] r] ⊆ complexClosedTriangle p q r := subset_union_right.trans (subset_union_left.trans htrace)
  have h₃ : [r -[ℝ] p] ⊆ complexClosedTriangle p q r := subset_union_right.trans htrace
  rw [complexTriangleBoundaryIntegral,
    complexSegmentIntegral_eq_relative_primitive h₁ hdiff.continuousOn hF,
    complexSegmentIntegral_eq_relative_primitive h₂ hdiff.continuousOn hF,
    complexSegmentIntegral_eq_relative_primitive h₃ hdiff.continuousOn hF]
  abel

/-- Math Workspace anchor: h-6960a5545e91d686 -/
theorem complexTriangleCCWIntegral_eq_zero {p q r : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hT : complexClosedTriangle p q r ⊆ U) (hf : DifferentiableOn ℂ f U) :
    complexTriangleCCWIntegral f p q r = 0 := by
  unfold complexTriangleCCWIntegral
  split
  · apply complexTriangleBoundaryIntegral_eq_zero _ hf
    simpa only [complexClosedTriangle_eq_convexHull, Set.pair_comm r q] using hT
  · exact complexTriangleBoundaryIntegral_eq_zero hT hf

/-- Math Workspace anchor: h-6a837243be5a53b6
The two triangular boundaries cancel on the common diagonal `A ↔ C`. -/
theorem complexSegmentIntegral_quadrilateral_paths {A B C D : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hQ : convexHull ℝ ({A, B, C, D} : Set ℂ) ⊆ U) (hf : DifferentiableOn ℂ f U) :
    complexSegmentIntegral f A B + complexSegmentIntegral f B C =
      complexSegmentIntegral f A D + complexSegmentIntegral f D C := by
  have h₁ : complexClosedTriangle A B C ⊆ U := by
    rw [complexClosedTriangle_eq_convexHull]
    refine (convexHull_mono ?_).trans hQ
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢
    exact hz.imp_right (Or.imp_right Or.inl)
  have h₂ : complexClosedTriangle A C D ⊆ U := by
    rw [complexClosedTriangle_eq_convexHull]
    refine (convexHull_mono ?_).trans hQ
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢
    exact hz.imp_right Or.inr
  have hABC := complexTriangleBoundaryIntegral_eq_zero h₁ hf
  have hACD := complexTriangleBoundaryIntegral_eq_zero h₂ hf
  unfold complexTriangleBoundaryIntegral at hABC hACD
  rw [complexSegmentIntegral_reverse f A C] at hABC
  rw [complexSegmentIntegral_reverse f D C, complexSegmentIntegral_reverse f A D] at hACD
  linear_combination hABC + hACD

end MathLibrary.ComplexAnalysis

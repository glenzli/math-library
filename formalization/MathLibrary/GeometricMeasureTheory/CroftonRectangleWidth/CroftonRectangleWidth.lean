import MathLibrary.GeometricMeasureTheory.CroftonCauchyPerimeter.CroftonCauchyPerimeter
import MathLibrary.GeometricMeasureTheory.Crofton.CroftonAngularAverage

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def corner (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] private theorem corner_zero (x y : ℝ) : corner x y 0 = x := rfl
@[simp] private theorem corner_one (x y : ℝ) : corner x y 1 = y := rfl

/-- The actual filled axis-aligned rectangle with corners `(0,0)` and `(a,b)`. -/
def crofton_rectangle (a b : ℝ) : Set Plane :=
  {x | x 0 ∈ Icc 0 a ∧ x 1 ∈ Icc 0 b}

private theorem crofton_rectangle_compact (a b : ℝ) : IsCompact (crofton_rectangle a b) := by
  have hContinuous : Continuous (fun p : ℝ × ℝ => corner p.1 p.2) := by
    unfold corner
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hEq :
      (fun p : ℝ × ℝ => corner p.1 p.2) '' (Icc 0 a ×ˢ Icc 0 b) = crofton_rectangle a b := by
    ext x
    constructor
    · rintro ⟨⟨r, s⟩, hs, rfl⟩
      exact hs
    · intro hx
      refine ⟨(x 0, x 1), hx, ?_⟩
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
  rw [← hEq]
  exact (isCompact_Icc.prod isCompact_Icc).image hContinuous

private theorem crofton_rectangle_convex (a b : ℝ) : Convex ℝ (crofton_rectangle a b) := by
  exact ((convex_Icc (0 : ℝ) a).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).inter
    ((convex_Icc (0 : ℝ) b).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)

private def openRectangle (a b : ℝ) : Set Plane :=
  {x | x 0 ∈ Ioo 0 a ∧ x 1 ∈ Ioo 0 b}

private theorem openRectangle_subset_interior (a b : ℝ) :
    openRectangle a b ⊆ interior (crofton_rectangle a b) := by
  have hOpen : IsOpen (openRectangle a b) :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  exact interior_maximal (fun _ hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩) hOpen

private theorem crofton_rectangle_interior_nonempty {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (interior (crofton_rectangle a b)).Nonempty := by
  refine ⟨corner (a / 2) (b / 2), openRectangle_subset_interior a b ?_⟩
  change a / 2 ∈ Ioo 0 a ∧ b / 2 ∈ Ioo 0 b
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem coordinate_bounds {a x : ℝ} (c : ℝ) (hx : x ∈ Icc 0 a) :
    c * (if c < 0 then a else 0) ≤ c * x ∧ c * x ≤ c * (if c < 0 then 0 else a) := by
  split_ifs with hc
  · exact ⟨mul_le_mul_of_nonpos_left hx.2 hc.le, mul_le_mul_of_nonpos_left hx.1 hc.le⟩
  · exact ⟨mul_le_mul_of_nonneg_left hx.1 (le_of_not_gt hc),
      mul_le_mul_of_nonneg_left hx.2 (le_of_not_gt hc)⟩

private theorem coordinate_span (c a : ℝ) :
    c * (if c < 0 then 0 else a) - c * (if c < 0 then a else 0) = a * |c| := by
  split_ifs with hc
  · rw [abs_of_neg hc]
    ring
  · rw [abs_of_nonneg (le_of_not_gt hc)]
    ring

/-- The extrema of the actual scalar projection are attained at the corners
chosen by the two coordinate signs. Their difference gives the true width.

Math Workspace anchor: h-d5f95baf59053c48
-/
theorem crofton_rectangle_width {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : ℝ) :
    crofton_width (crofton_rectangle a b) θ = a * |Real.cos θ| + b * |Real.sin θ| := by
  let K := crofton_rectangle a b
  let u := crofton_normal θ
  let lo := corner (if u 0 < 0 then a else 0) (if u 1 < 0 then b else 0)
  let hi := corner (if u 0 < 0 then 0 else a) (if u 1 < 0 then 0 else b)
  have hlo : lo ∈ K := by
    change (if u 0 < 0 then a else 0) ∈ Icc 0 a ∧ (if u 1 < 0 then b else 0) ∈ Icc 0 b
    constructor
    · split_ifs
      · exact ⟨ha, le_rfl⟩
      · exact ⟨le_rfl, ha⟩
    · split_ifs
      · exact ⟨hb, le_rfl⟩
      · exact ⟨le_rfl, hb⟩
  have hhi : hi ∈ K := by
    change (if u 0 < 0 then 0 else a) ∈ Icc 0 a ∧ (if u 1 < 0 then 0 else b) ∈ Icc 0 b
    constructor
    · split_ifs
      · exact ⟨le_rfl, ha⟩
      · exact ⟨ha, le_rfl⟩
    · split_ifs
      · exact ⟨le_rfl, hb⟩
      · exact ⟨hb, le_rfl⟩
  have hBound {x : Plane} (hx : x ∈ K) :
      crofton_projection u lo ≤ crofton_projection u x ∧
        crofton_projection u x ≤ crofton_projection u hi := by
    simp only [crofton_projection_coordinates, lo, hi, corner_zero, corner_one]
    exact ⟨add_le_add (coordinate_bounds (u 0) hx.1).1 (coordinate_bounds (u 1) hx.2).1,
      add_le_add (coordinate_bounds (u 0) hx.1).2 (coordinate_bounds (u 1) hx.2).2⟩
  have hK := crofton_rectangle_compact a b
  obtain ⟨⟨x, hx, hxmin⟩, y, hy, hymax⟩ :=
    crofton_projection_extreme_points hK ⟨lo, hlo⟩ u
  have hMin : crofton_min_projection K u = crofton_projection u lo :=
    le_antisymm (crofton_projection_bounds hK u hlo).1 (hxmin ▸ (hBound hx).1)
  have hMax : crofton_max_projection K u = crofton_projection u hi :=
    le_antisymm (hymax ▸ (hBound hy).2) (crofton_projection_bounds hK u hhi).2
  change crofton_max_projection K u - crofton_min_projection K u = _
  rw [hMax, hMin]
  simp only [crofton_projection_coordinates, lo, hi, corner_zero, corner_one]
  calc
    _ = (u 0 * (if u 0 < 0 then 0 else a) - u 0 * (if u 0 < 0 then a else 0)) +
        (u 1 * (if u 1 < 0 then 0 else b) - u 1 * (if u 1 < 0 then b else 0)) := by ring
    _ = _ := by
      rw [coordinate_span, coordinate_span]
      rfl

theorem crofton_rectangle_width_lintegral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ θ in Ico 0 π, ENNReal.ofReal (crofton_width (crofton_rectangle a b) θ)) =
      ENNReal.ofReal (2 * a + 2 * b) := by
  have hcos := Real.continuous_cos.abs.measurable.ennreal_ofReal
  have hsin := Real.continuous_sin.abs.measurable.ennreal_ofReal
  have hW (θ : ℝ) : ENNReal.ofReal (crofton_width (crofton_rectangle a b) θ) =
      ENNReal.ofReal a * ENNReal.ofReal |Real.cos θ| +
        ENNReal.ofReal b * ENNReal.ofReal |Real.sin θ| := by
    rw [crofton_rectangle_width ha hb, ENNReal.ofReal_add (mul_nonneg ha (abs_nonneg _))
      (mul_nonneg hb (abs_nonneg _)), ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  simp_rw [hW]
  rw [lintegral_add_left (measurable_const.mul hcos), lintegral_const_mul _ hcos,
    lintegral_const_mul _ hsin, crofton_lintegral_angles_abs_cos, crofton_lintegral_angles_abs_sin,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [mul_comm]

private def edgeCurve (a b : ℝ) (i : Fin 4) : ℝ → Plane :=
  ![fun t => corner t 0, fun t => corner t b, fun t => corner 0 t, fun t => corner a t] i

private def edgeEnd (a b : ℝ) (i : Fin 4) : ℝ := ![a, a, b, b] i

private def edge (a b : ℝ) (i : Fin 4) : Set Plane :=
  edgeCurve a b i '' Icc 0 (edgeEnd a b i)

private theorem edge_curve_isometry (a b : ℝ) (i : Fin 4) : Isometry (edgeCurve a b i) := by
  apply Isometry.of_dist_eq
  intro s t
  fin_cases i <;>
    simp [edgeCurve, PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.sqrt_sq dist_nonneg]

private theorem edge_end_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Fin 4) :
    0 ≤ edgeEnd a b i := by
  fin_cases i <;> first | exact ha | exact hb

private theorem frontier_rectangle_subset_edges (a b : ℝ) :
    frontier (crofton_rectangle a b) ⊆ ⋃ i : Fin 4, edge a b i := by
  intro x hx
  have hClosed := (crofton_rectangle_compact a b).isClosed
  have hxK : x ∈ crofton_rectangle a b := hClosed.closure_eq ▸ frontier_subset_closure hx
  have hEnds : x 0 = 0 ∨ x 0 = a ∨ x 1 = 0 ∨ x 1 = b := by
    by_contra! h
    obtain ⟨⟨hx0, hxa⟩, ⟨hx1, hxb⟩⟩ := hxK
    exact hx.2 (openRectangle_subset_interior a b
      ⟨⟨hx0.lt_of_ne h.1.symm, hxa.lt_of_ne h.2.1⟩,
       ⟨hx1.lt_of_ne h.2.2.1.symm, hxb.lt_of_ne h.2.2.2⟩⟩)
  rcases hEnds with h | h | h | h
  · apply mem_iUnion.2
    refine ⟨2, x 1, hxK.2, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [edgeCurve, h]
  · apply mem_iUnion.2
    refine ⟨3, x 1, hxK.2, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [edgeCurve, h]
  · apply mem_iUnion.2
    refine ⟨0, x 0, hxK.1, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [edgeCurve, h]
  · apply mem_iUnion.2
    refine ⟨1, x 0, hxK.1, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [edgeCurve, h]

private theorem frontier_rectangle_rectifiable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    countablyEuclideanRectifiable 1 (frontier (crofton_rectangle a b)) := by
  apply (countableIntervalCurveCover_iff_rectifiable _).mp
  let j (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨fun n => edgeCurve a b (j n), fun _ => 1, fun _ => 0, fun n => edgeEnd a b (j n),
    fun i => ⟨edge_end_nonneg ha hb (j i), (edge_curve_isometry a b (j i)).lipschitz⟩, ?_⟩
  have hSub : frontier (crofton_rectangle a b) ⊆ ⋃ n : ℕ, edge a b (j n) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (frontier_rectangle_subset_edges a b hx)
    have hj : j i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact mem_iUnion.2 ⟨i.val, by simpa only [hj] using hi⟩
  change (Measure.hausdorffMeasure 1 : Measure Plane)
    (frontier (crofton_rectangle a b) \ ⋃ n : ℕ, edge a b (j n)) = 0
  rw [diff_eq_empty.mpr hSub, measure_empty]

local notation "Length" => (normalizedHausdorffMeasure 1 : Measure Plane)

private theorem frontier_rectangle_locally_finite (a b : ℝ) (C : Set Plane) :
    Length (frontier (crofton_rectangle a b) ∩ C) < ∞ := by
  have hEach (i : Fin 4) : Length (edge a b i) < ∞ := by
    rw [edge, normalizedHausdorffMeasure_one_eq_hausdorffMeasure,
      (edge_curve_isometry a b i).hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1)),
      hausdorffMeasure_real, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  calc
    _ ≤ Length (⋃ i : Fin 4, edge a b i) :=
      measure_mono (inter_subset_left.trans (frontier_rectangle_subset_edges a b))
    _ ≤ ∑' i : Fin 4, Length (edge a b i) := measure_iUnion_le _
    _ < ∞ := by
      rw [tsum_fintype]
      exact ENNReal.sum_lt_top.2 fun i _ => hEach i

/-- The normalized Hausdorff perimeter obtained by integrating the true width
of the rectangle, with its actual four boundary segments.

Math Workspace anchor: h-d5f95baf59053c48
-/
theorem crofton_rectangle_perimeter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Length (frontier (crofton_rectangle a b)) = ENNReal.ofReal (2 * a + 2 * b) := by
  have hWidth := crofton_cauchy_perimeter_lintegral (crofton_rectangle_compact a b)
    (crofton_rectangle_convex a b) (crofton_rectangle_interior_nonempty ha hb)
    (frontier_rectangle_rectifiable ha.le hb.le) (fun C _ => frontier_rectangle_locally_finite a b C)
  exact hWidth.trans (crofton_rectangle_width_lintegral ha.le hb.le)

end MathLibrary.GeometricMeasureTheory

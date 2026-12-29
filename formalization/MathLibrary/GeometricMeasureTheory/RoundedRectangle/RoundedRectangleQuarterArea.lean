import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectangleGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Function MeasureTheory Metric Set WithLp
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A coordinate line has zero Euclidean Lebesgue area. -/
theorem volume_euclidean_coordinate_line (i : Fin 2) (a : ℝ) :
    (volume : Measure Plane) {x | x i = a} = 0 := by
  have hEval : Measure.QuasiMeasurePreserving (fun x : Plane => x i) volume volume :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure ℝ)) i).comp
      (PiLp.volume_preserving_ofLp (Fin 2)).quasiMeasurePreserving
  have hPreimage : {x : Plane | x i = a} = (fun x : Plane => x i) ⁻¹' ({a} : Set ℝ) := by
    ext x
    simp
  rw [hPreimage]
  exact hEval.preimage_null (measure_singleton a)

/-- Both coordinate axes through the given centre are null together. -/
theorem volume_euclidean_center_axes (c : Plane) :
    (volume : Measure Plane) ({x | x 0 = c 0} ∪ {x | x 1 = c 1}) = 0 :=
  measure_union_null (volume_euclidean_coordinate_line 0 (c 0)) (volume_euclidean_coordinate_line 1 (c 1))

theorem isOpen_open_ball_quarter (c : Plane) (right above : Bool) (ρ : ℝ) :
    IsOpen (open_ball_quarter c right above ρ) := by
  have hSide (b : Bool) (i : Fin 2) : IsOpen {x : Plane | if b then c i < x i else x i < c i} := by
    have hi : Continuous (fun x : Plane => x i) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
    cases b
    · exact isOpen_lt hi continuous_const
    · exact isOpen_lt continuous_const hi
  exact isOpen_ball.inter ((hSide right 0).inter (hSide above 1))

theorem measurableSet_open_ball_quarter (c : Plane) (right above : Bool) (ρ : ℝ) :
    MeasurableSet (open_ball_quarter c right above ρ) :=
  (isOpen_open_ball_quarter c right above ρ).measurableSet

private noncomputable def real_quarter_sign (keep : Bool) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if keep then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

private noncomputable def quarter_coordinate_signs (right above : Bool) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 => real_quarter_sign (if i = 0 then right else above))

/-- Reflect any selected coordinate about the corresponding coordinate axis through `c`. -/
noncomputable def quarter_disc_center_reflection (c : Plane) (right above : Bool) (x : Plane) : Plane :=
  c + quarter_coordinate_signs right above (x - c)

theorem quarter_disc_center_reflection_isometry (c : Plane) (right above : Bool) :
    Isometry (quarter_disc_center_reflection c right above) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [quarter_disc_center_reflection, dist_add_left, (quarter_coordinate_signs right above).isometry.dist_eq,
    dist_sub_right]

/-- The actual affine reflection preserves Euclidean Lebesgue measure. -/
theorem quarter_disc_center_reflection_measurePreserving (c : Plane) (right above : Bool) :
    MeasurePreserving (quarter_disc_center_reflection c right above) := by
  have hSub : MeasurePreserving (fun x : Plane => x - c) := by
    simpa only [sub_eq_add_neg, add_comm] using measurePreserving_add_left (volume : Measure Plane) (-c)
  exact (measurePreserving_add_left (volume : Measure Plane) c).comp
    ((quarter_coordinate_signs right above).measurePreserving.comp hSub)

private theorem quarter_disc_center_reflection_fix (c : Plane) (right above : Bool) :
    quarter_disc_center_reflection c right above c = c := by
  simp [quarter_disc_center_reflection]

private theorem real_quarter_sign_comparison (keep : Bool) (c x : ℝ) :
    (c < c + real_quarter_sign keep (x - c)) ↔ (if keep then c < x else x < c) := by
  cases keep
  · change c < c + -(x - c) ↔ x < c
    constructor <;> intro h <;> linarith
  · change c < c + (x - c) ↔ c < x
    constructor <;> intro h <;> linarith

private theorem quarter_disc_center_reflection_comparison (c x : Plane) (right above : Bool) (i : Fin 2) :
    c i < quarter_disc_center_reflection c right above x i ↔
      if (if i = 0 then right else above) then c i < x i else x i < c i :=
  real_quarter_sign_comparison (if i = 0 then right else above) (c i) (x i)

theorem quarter_disc_center_reflection_preimage (c : Plane) (right above : Bool) (ρ : ℝ) :
    quarter_disc_center_reflection c right above ⁻¹' open_ball_quarter c true true ρ =
      open_ball_quarter c right above ρ := by
  ext x
  have hDist : dist (quarter_disc_center_reflection c right above x) c = dist x c := by
    simpa only [quarter_disc_center_reflection_fix] using
      (quarter_disc_center_reflection_isometry c right above).dist_eq x c
  change (dist (quarter_disc_center_reflection c right above x) c < ρ ∧
      (c 0 < quarter_disc_center_reflection c right above x 0 ∧
        c 1 < quarter_disc_center_reflection c right above x 1)) ↔
    dist x c < ρ ∧ (if right then c 0 < x 0 else x 0 < c 0) ∧ (if above then c 1 < x 1 else x 1 < c 1)
  rw [hDist, quarter_disc_center_reflection_comparison, quarter_disc_center_reflection_comparison]
  simp

private theorem volume_quarter_eq_positive (c : Plane) (right above : Bool) (ρ : ℝ) :
    (volume : Measure Plane) (open_ball_quarter c right above ρ) = volume (open_ball_quarter c true true ρ) := by
  rw [← quarter_disc_center_reflection_preimage c right above ρ]
  exact (quarter_disc_center_reflection_measurePreserving c right above).measure_preimage
    (measurableSet_open_ball_quarter c true true ρ).nullMeasurableSet

private theorem quarter_side_unique {a x : ℝ} {b b' : Bool}
    (h : if b then a < x else x < a) (h' : if b' then a < x else x < a) : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact (lt_asymm h h').elim
  · exact (lt_asymm h h').elim
  · rfl

theorem open_ball_quarters_pairwise_disjoint (c : Plane) (ρ : ℝ) :
    Pairwise (Disjoint on fun p : Bool × Bool => open_ball_quarter c p.1 p.2 ρ) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hpq (Prod.ext (quarter_side_unique hx.2.1 hy.2.1) (quarter_side_unique hx.2.2 hy.2.2))

/-- The four open quarters fill the metric ball exactly after deleting the two axes. -/
theorem iUnion_open_ball_quarters (c : Plane) (ρ : ℝ) :
    (⋃ p : Bool × Bool, open_ball_quarter c p.1 p.2 ρ) =
      ball c ρ \ ({x | x 0 = c 0} ∪ {x | x 1 = c 1}) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨right, above⟩, hx⟩ := mem_iUnion.mp hx
    refine ⟨hx.1, ?_⟩
    rintro (heq | heq)
    · have hh := hx.2.1
      change (if right then c 0 < x 0 else x 0 < c 0) at hh
      rw [heq] at hh
      cases right <;> exact (lt_irrefl _ hh).elim
    · have hh := hx.2.2
      change (if above then c 1 < x 1 else x 1 < c 1) at hh
      rw [heq] at hh
      cases above <;> exact (lt_irrefl _ hh).elim
  · intro hx
    have hx₀ : x 0 ≠ c 0 := fun h => hx.2 (Or.inl h)
    have hx₁ : x 1 ≠ c 1 := fun h => hx.2 (Or.inr h)
    rcases lt_or_gt_of_ne hx₀ with hx₀ | hx₀ <;> rcases lt_or_gt_of_ne hx₁ with hx₁ | hx₁
    · exact mem_iUnion.mpr ⟨(false, false), hx.1, hx₀, hx₁⟩
    · exact mem_iUnion.mpr ⟨(false, true), hx.1, hx₀, hx₁⟩
    · exact mem_iUnion.mpr ⟨(true, false), hx.1, hx₀, hx₁⟩
    · exact mem_iUnion.mpr ⟨(true, true), hx.1, hx₀, hx₁⟩

/-- Each physical corner contributes exactly one fourth of the actual Euclidean disk area. -/
theorem volume_open_ball_quarter (c : Plane) (right above : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume : Measure Plane) (open_ball_quarter c right above ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2 / 4) := by
  have hSum := measure_iUnion (μ := (volume : Measure Plane)) (open_ball_quarters_pairwise_disjoint c ρ)
    (fun p : Bool × Bool => measurableSet_open_ball_quarter c p.1 p.2 ρ)
  rw [iUnion_open_ball_quarters, measure_diff_null (volume_euclidean_center_axes c)] at hSum
  have hFour : (4 : ℝ≥0∞) * volume (open_ball_quarter c true true ρ) = (volume : Measure Plane) (ball c ρ) := by
    rw [hSum]
    simp only [volume_quarter_eq_positive, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  rw [volume_quarter_eq_positive]
  apply (ENNReal.mul_right_inj (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).mp
  rw [hFour, EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hρ.le,
    ← ENNReal.ofReal_mul (sq_nonneg ρ)]
  calc
    _ = ENNReal.ofReal (4 * (Real.pi * ρ ^ 2 / 4)) := by congr 1; ring
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]

end MathLibrary.GeometricMeasureTheory

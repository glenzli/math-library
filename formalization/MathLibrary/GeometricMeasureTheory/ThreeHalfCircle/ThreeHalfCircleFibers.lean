import MathLibrary.Analysis.Banach.Examples.TwiceAroundCircle

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis Filter MeasureTheory Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "γ" => unit_circle_parametrization

/-- The actual closed domain for one full revolution followed by a half
revolution.

Math Workspace anchor: h-6993241eefc9a1bb
-/
def threeHalfCircleDomain : Set ℝ := Icc 0 (3 * Real.pi)

/-- The open upper unit semicircle in the Euclidean plane.

Math Workspace anchor: h-6993241eefc9a1bb
-/
def openUpperUnitSemicircle : Set 𝔼[2] := {z | ‖z‖ = 1 ∧ 0 < z 1}

/-- The open lower unit semicircle in the Euclidean plane.

Math Workspace anchor: h-6993241eefc9a1bb
-/
def openLowerUnitSemicircle : Set 𝔼[2] := {z | ‖z‖ = 1 ∧ z 1 < 0}

/-- The two actual endpoints of the two open semicircles.

Math Workspace anchor: h-6993241eefc9a1bb
-/
def unitSemicircleEndpoints : Set 𝔼[2] := {γ 0, γ Real.pi}

/-- The actual parameter fiber of the once-and-a-half-around curve.

Math Workspace anchor: h-6993241eefc9a1bb
-/
def threeHalfCircleFiber (z : 𝔼[2]) : Set ℝ := threeHalfCircleDomain ∩ γ ⁻¹' {z}

/-- The extended counting function of distinct parameters of this curve.

Math Workspace anchor: h-6993241eefc9a1bb
-/
noncomputable def threeHalfCircleMultiplicity (z : 𝔼[2]) : ℝ≥0∞ :=
  (threeHalfCircleFiber z).encard.toENNReal

/-- The existing Euclidean parametrization is exactly the one in the
exercise, with its two stated coordinates.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircle_coordinates (t : ℝ) :
    γ t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := rfl

theorem unitCircle_add_two_pi (t : ℝ) : γ (t + 2 * Real.pi) = γ t := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact Real.cos_add_two_pi t
  · exact Real.sin_add_two_pi t

theorem unitCircle_add_pi (t : ℝ) : γ (t + Real.pi) = -γ t := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact Real.cos_add_pi t
  · exact Real.sin_add_pi t

/-- The actual Euclidean vector derivative has the indicated tangent
coordinates.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircle_hasDerivAt (t : ℝ) :
    HasDerivAt γ (WithLp.toLp 2 ![-Real.sin t, Real.cos t]) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun s => (![Real.cos s, Real.sin s] : Fin 2 → ℝ))
      ![-Real.sin t, Real.cos t] t := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos t
    · exact Real.hasDerivAt_sin t
  exact e.hasFDerivAt.comp_hasDerivAt t h

/-- The speed means the true Euclidean norm of the vector derivative.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircle_speed (t : ℝ) : ‖deriv γ t‖ = 1 := by
  rw [(threeHalfCircle_hasDerivAt t).deriv]
  have hNorm := EuclideanSpace.real_norm_sq_eq
    (WithLp.toLp 2 ![-Real.sin t, Real.cos t] : 𝔼[2])
  rw [Fin.sum_univ_two] at hNorm
  change ‖(WithLp.toLp 2 ![-Real.sin t, Real.cos t] : 𝔼[2])‖ ^ 2 =
    (-Real.sin t) ^ 2 + Real.cos t ^ 2 at hNorm
  rw [neg_sq, Real.sin_sq_add_cos_sq] at hNorm
  nlinarith only [hNorm, norm_nonneg (WithLp.toLp 2 ![-Real.sin t, Real.cos t] : 𝔼[2])]

private theorem unitCircle_norm_eq_one_on_one_turn {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    ‖γ t‖ = 1 := by
  have hImage : γ t ∈ γ '' Icc 0 (2 * Real.pi) := mem_image_of_mem _ ht
  rwa [unit_circle_one_turn_image] at hImage

private theorem sin_nonpos_on_second_semicircle {t : ℝ}
    (ht : t ∈ Icc Real.pi (2 * Real.pi)) : Real.sin t ≤ 0 := by
  have hS := Real.sin_nonneg_of_mem_Icc (x := t - Real.pi)
    ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
  have hEq := Real.sin_add_pi (t - Real.pi)
  rw [sub_add_cancel] at hEq
  rw [hEq]
  exact neg_nonpos.2 hS

private theorem sin_neg_on_second_semicircle {t : ℝ}
    (ht : t ∈ Ioo Real.pi (2 * Real.pi)) : Real.sin t < 0 := by
  have hS := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht.1)
    (show t - Real.pi < Real.pi by linarith [ht.2])
  have hEq := Real.sin_add_pi (t - Real.pi)
  rw [sub_add_cancel] at hEq
  rw [hEq]
  exact neg_neg_of_pos hS

/-- The first open half-turn is precisely the upper semicircle as defined
by the sign of the genuine Cartesian coordinate.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem unitCircle_openUpper_image :
    γ '' Ioo 0 Real.pi = openUpperUnitSemicircle := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨unitCircle_norm_eq_one_on_one_turn ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩, ?_⟩
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  · rintro ⟨hz, hUpper⟩
    have hImage : z ∈ γ '' Icc 0 (2 * Real.pi) := by rw [unit_circle_one_turn_image]; exact hz
    obtain ⟨t, ht, rfl⟩ := hImage
    change 0 < Real.sin t at hUpper
    have ht₀ : 0 < t := ht.1.lt_of_ne (fun h => by subst t; simp at hUpper)
    have htπ : t < Real.pi := lt_of_not_ge (fun h =>
      (sin_nonpos_on_second_semicircle ⟨h, ht.2⟩).not_gt hUpper)
    exact ⟨t, ⟨ht₀, htπ⟩, rfl⟩

/-- The second open half-turn is precisely the lower semicircle.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem unitCircle_openLower_image :
    γ '' Ioo Real.pi (2 * Real.pi) = openLowerUnitSemicircle := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨unitCircle_norm_eq_one_on_one_turn ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩,
      sin_neg_on_second_semicircle ht⟩
  · rintro ⟨hz, hLower⟩
    have hImage : z ∈ γ '' Icc 0 (2 * Real.pi) := by rw [unit_circle_one_turn_image]; exact hz
    obtain ⟨t, ht, rfl⟩ := hImage
    change Real.sin t < 0 at hLower
    have htπ : Real.pi < t :=
      lt_of_not_ge fun h => (Real.sin_nonneg_of_mem_Icc ⟨ht.1, h⟩).not_gt hLower
    have ht₂π : t < 2 * Real.pi := ht.2.lt_of_ne fun h => by
      rw [h, Real.sin_two_pi] at hLower
      exact (lt_irrefl _) hLower
    exact ⟨t, ⟨htπ, ht₂π⟩, rfl⟩

/-- The full once-and-a-half image is the whole unit circle.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircle_image :
    γ '' threeHalfCircleDomain = {z : 𝔼[2] | ‖z‖ = 1} := by
  rw [← unit_circle_one_turn_image]
  refine subset_antisymm ?_ ?_
  · rw [← unit_circle_two_turns_image_eq_one_turn]
    exact image_mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))
  · exact image_mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))

/-- The whole image is the union of the two open semicircles and their
endpoints.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircle_image_decomposition :
    γ '' threeHalfCircleDomain =
      (openUpperUnitSemicircle ∪ openLowerUnitSemicircle) ∪ unitSemicircleEndpoints := by
  have hParts : Icc (0 : ℝ) (2 * Real.pi) =
      (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi)) ∪ ({0, Real.pi, 2 * Real.pi} : Set ℝ) := by
    rw [← Icc_union_Icc_eq_Icc Real.pi_pos.le (by linarith [Real.pi_pos]),
      ← Ioo_union_both Real.pi_pos.le, ← Ioo_union_both (show Real.pi ≤ 2 * Real.pi by linarith [Real.pi_pos])]
    ext t
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  have hEndImage : γ '' ({0, Real.pi, 2 * Real.pi} : Set ℝ) = unitSemicircleEndpoints := by
    have hPeriod : γ (2 * Real.pi) = γ 0 := by simpa only [zero_add] using unitCircle_add_two_pi 0
    rw [image_insert_eq, image_pair, hPeriod]
    ext z
    simp only [unitSemicircleEndpoints, mem_insert_iff, mem_singleton_iff]
    tauto
  rw [threeHalfCircle_image, ← unit_circle_one_turn_image, hParts, image_union, image_union,
    unitCircle_openUpper_image, unitCircle_openLower_image, hEndImage]

/-- Every fiber has its unique first-turn representative. A second
representative is present if and only if the first lies in the closed
initial half-turn.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircleFiber_firstTurn {t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) (s : ℝ) :
    s ∈ threeHalfCircleFiber (γ t) ↔ s = t ∨ (t ≤ Real.pi ∧ s = t + 2 * Real.pi) := by
  constructor
  · rintro ⟨hs, hγ⟩
    have hs' : s ∈ Icc (0 : ℝ) (3 * Real.pi) := hs
    by_cases hCut : s < 2 * Real.pi
    · exact Or.inl (unit_circle_one_turn_injOn ⟨hs'.1, hCut⟩ ht hγ)
    · have hShift : s - 2 * Real.pi ∈ Ico (0 : ℝ) (2 * Real.pi) :=
        ⟨sub_nonneg.2 (le_of_not_gt hCut), by linarith [hs'.2, Real.pi_pos]⟩
      have hSame : γ (s - 2 * Real.pi) = γ t := by
        have hPeriodic := unitCircle_add_two_pi (s - 2 * Real.pi)
        rw [sub_add_cancel] at hPeriodic
        exact hPeriodic.symm.trans hγ
      have hEq := unit_circle_one_turn_injOn hShift ht hSame
      exact Or.inr ⟨by linarith [hs'.2], by linarith⟩
  · rintro (rfl | ⟨h, rfl⟩)
    · exact ⟨⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩, rfl⟩
    · exact ⟨⟨by linarith [ht.1, Real.pi_pos], by linarith⟩, unitCircle_add_two_pi t⟩

private theorem threeHalfCircleMultiplicity_firstTurn {t : ℝ} (ht : t ∈ Ico 0 (2 * Real.pi)) :
    threeHalfCircleMultiplicity (γ t) = if t ≤ Real.pi then 2 else 1 := by
  by_cases hc : t ≤ Real.pi
  · have hFiber : threeHalfCircleFiber (γ t) = {t, t + 2 * Real.pi} := by
      ext s
      simp [threeHalfCircleFiber_firstTurn ht s, hc]
    have hDistinct : t ≠ t + 2 * Real.pi := by linarith [Real.pi_pos]
    rw [threeHalfCircleMultiplicity, hFiber, encard_pair hDistinct, if_pos hc]
    norm_num
  · have hFiber : threeHalfCircleFiber (γ t) = {t} := by
      ext s
      simp [threeHalfCircleFiber_firstTurn ht s, hc]
    rw [threeHalfCircleMultiplicity, hFiber, encard_singleton, if_neg hc]
    norm_num

/-- Each actual point of the open upper semicircle is visited twice.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircleMultiplicity_upper {z : 𝔼[2]} (hz : z ∈ openUpperUnitSemicircle) :
    threeHalfCircleMultiplicity z = 2 := by
  obtain ⟨t, ht, rfl⟩ := unitCircle_openUpper_image.symm ▸ hz
  rw [threeHalfCircleMultiplicity_firstTurn ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩, if_pos ht.2.le]

/-- Each actual point of the open lower semicircle is visited once.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircleMultiplicity_lower {z : 𝔼[2]} (hz : z ∈ openLowerUnitSemicircle) :
    threeHalfCircleMultiplicity z = 1 := by
  obtain ⟨t, ht, rfl⟩ := unitCircle_openLower_image.symm ▸ hz
  rw [threeHalfCircleMultiplicity_firstTurn ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩,
    if_neg ht.1.not_ge]

/-- Both geometric endpoints occur twice as parameter values; their
contribution to the area integral is determined by their measure.

Math Workspace anchor: h-6993241eefc9a1bb
-/
theorem threeHalfCircleMultiplicity_endpoints :
    threeHalfCircleMultiplicity (γ 0) = 2 ∧ threeHalfCircleMultiplicity (γ Real.pi) = 2 := by
  constructor
  · rw [threeHalfCircleMultiplicity_firstTurn ⟨le_rfl, by positivity⟩, if_pos Real.pi_pos.le]
  · rw [threeHalfCircleMultiplicity_firstTurn ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, if_pos le_rfl]

end MathLibrary.GeometricMeasureTheory

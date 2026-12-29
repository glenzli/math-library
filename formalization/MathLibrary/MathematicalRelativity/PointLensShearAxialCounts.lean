import MathLibrary.MathematicalRelativity.PointLensCausticRegions
import MathLibrary.MathematicalRelativity.PointLensShearImages
import Mathlib.Data.Set.Card

/-! Actual point-lens images on either side of the horizontal caustic cusp. -/

open Set

namespace MathLibrary.MathematicalRelativity

/-- The positive horizontal source cusp measured from the origin.
Math Workspace anchor: h-1c27974a36c6905a -/
noncomputable def pointLensShearAxisThreshold (γ : ℝ) : ℝ := 2 * γ / Real.sqrt (1 + γ)

/-- The positive horizontal image coordinate for a positive horizontal source.
Math Workspace anchor: h-1c27974a36c6905a -/
noncomputable def pointLensShearAxisPlus (γ u : ℝ) : ℝ :=
  (u + Real.sqrt (u ^ 2 + 4 * (1 - γ))) / (2 * (1 - γ))

/-- The negative horizontal image coordinate for a positive horizontal source.
Math Workspace anchor: h-1c27974a36c6905a -/
noncomputable def pointLensShearAxisMinus (γ u : ℝ) : ℝ :=
  (u - Real.sqrt (u ^ 2 + 4 * (1 - γ))) / (2 * (1 - γ))

private theorem plane_eta_axial (x : ThinLensScreen) : pointLensPlane (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

private theorem plane_axial_eq {t v q w : ℝ} :
    pointLensPlane t v = pointLensPlane q w ↔ t = q ∧ v = w := by
  constructor
  · intro h
    exact ⟨congrArg (fun x : ThinLensScreen => x 0) h, congrArg (fun x : ThinLensScreen => x 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem plane_axial_nonzero {t v : ℝ} (ht : t ≠ 0) : pointLensPlane t v ≠ 0 := by
  intro h
  exact ht (congrArg (fun x : ThinLensScreen => x 0) h)

private theorem plane_axial_map {γ t v u : ℝ} (hx : pointLensPlane t v ≠ 0) :
    pointLensShearMap γ (pointLensPlane t v) = pointLensPlane u 0 ↔
      (1 - γ - (t ^ 2 + v ^ 2)⁻¹) * t = u ∧ (1 + γ - (t ^ 2 + v ^ 2)⁻¹) * v = 0 := by
  rw [point_lens_shear_map_coordinates γ hx, point_lens_plane_norm_sq,
    (point_lens_plane_coordinates t v).1, (point_lens_plane_coordinates t v).2, plane_axial_eq]

private theorem axis_reciprocal {γ t : ℝ} (ht : t ≠ 0) :
    (1 - γ - (t ^ 2)⁻¹) * t = (1 - γ) * t - t⁻¹ := by
  field_simp

/-- On the horizontal image axis the actual fixed-source equation is quadratic and
has precisely the stated positive and negative roots.
Math Workspace anchor: h-1c27974a36c6905a -/
theorem point_lens_shear_axis_roots {γ u : ℝ} (hγ₁ : γ < 1) (hu : 0 < u) :
    0 < pointLensShearAxisPlus γ u ∧ pointLensShearAxisMinus γ u < 0 ∧
    ∀ t : ℝ, t ≠ 0 → ((1 - γ) * t - t⁻¹ = u ↔
      t = pointLensShearAxisPlus γ u ∨ t = pointLensShearAxisMinus γ u) := by
  let a := 1 - γ
  let d := Real.sqrt (u ^ 2 + 4 * a)
  have ha : 0 < a := sub_pos.mpr hγ₁
  have hdSq : d ^ 2 = u ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
  have hdu : u < d := (sq_lt_sq₀ hu.le (Real.sqrt_nonneg _)).mp (by linarith)
  have hp : 0 < (u + d) / (2 * a) := by positivity
  have hq : (u - d) / (2 * a) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hdu) (by positivity)
  refine ⟨hp, hq, fun t ht => ?_⟩
  change a * t - t⁻¹ = u ↔ t = (u + d) / (2 * a) ∨ t = (u - d) / (2 * a)
  have hfac : a * t ^ 2 - u * t - 1 =
      a * ((t - (u + d) / (2 * a)) * (t - (u - d) / (2 * a))) := by
    field_simp [ha.ne']
    linear_combination hdSq
  have heq : a * t - t⁻¹ = u ↔ a * t ^ 2 - u * t - 1 = 0 := by
    field_simp [ht]
    constructor <;> intro h <;> linarith
  rw [heq, hfac, mul_eq_zero, or_iff_right ha.ne', mul_eq_zero, sub_eq_zero, sub_eq_zero]

private theorem axis_offset_pos {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) :
    0 < (1 + γ)⁻¹ - (u / (2 * γ)) ^ 2 ↔ u < pointLensShearAxisThreshold γ := by
  have hb : 0 < 1 + γ := by positivity
  have hs : 0 < Real.sqrt (1 + γ) := Real.sqrt_pos.mpr hb
  have hsSq : ((Real.sqrt (1 + γ))⁻¹) ^ 2 = (1 + γ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hb.le]
  rw [sub_pos, ← hsSq, sq_lt_sq₀ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
  unfold pointLensShearAxisThreshold
  rw [div_eq_mul_inv, mul_comm]

/-- The exact fiber consists of the two axial roots and, below the cusp, the two
opposite transverse coordinates of radius squared (1/(1+γ)).
Math Workspace anchor: h-1c27974a36c6905a -/
theorem point_lens_shear_axial_images {γ u : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hu : 0 < u) (x : ThinLensScreen) :
    let w := -(u / (2 * γ))
    let v := Real.sqrt ((1 + γ)⁻¹ - w ^ 2)
    x ∈ pointLensShearPreimage γ {pointLensPlane u 0} ↔
      x = pointLensPlane (pointLensShearAxisPlus γ u) 0 ∨
      x = pointLensPlane (pointLensShearAxisMinus γ u) 0 ∨
      (u < pointLensShearAxisThreshold γ ∧
        (x = pointLensPlane w v ∨ x = pointLensPlane w (-v))) := by
  let w := -(u / (2 * γ))
  let v := Real.sqrt ((1 + γ)⁻¹ - w ^ 2)
  have hb : 0 < 1 + γ := by positivity
  have hw : w ≠ 0 := neg_ne_zero.mpr (div_ne_zero hu.ne' (by positivity))
  have hwEq : (-2 * γ) * w = u := by
    dsimp [w]
    field_simp [hγ.ne']
  have hOffset : 0 < (1 + γ)⁻¹ - w ^ 2 ↔ u < pointLensShearAxisThreshold γ := by
    simpa [w, neg_sq] using axis_offset_pos hγ hu
  obtain ⟨hp, hq, hRoots⟩ := point_lens_shear_axis_roots hγ₁ hu
  change (x ≠ 0 ∧ pointLensShearMap γ x = pointLensPlane u 0) ↔ _
  constructor
  · rintro ⟨hx, hMap⟩
    let t := x 0
    let z := x 1
    have hxEq : pointLensPlane t z = x := plane_eta_axial x
    rw [← hxEq] at hx hMap
    obtain ⟨h₀, h₁⟩ := plane_axial_map hx |>.mp hMap
    by_cases hz : z = 0
    · have ht : t ≠ 0 := by
        intro he
        exact hx (by rw [he, hz]; exact plane_eta_axial 0)
      rw [hz, zero_pow two_ne_zero, add_zero, axis_reciprocal ht] at h₀
      rcases (hRoots t ht).mp h₀ with hh | hh
      · exact Or.inl (hxEq.symm.trans (by rw [hh, hz]))
      · exact Or.inr (Or.inl (hxEq.symm.trans (by rw [hh, hz])))
    · have hS : (t ^ 2 + z ^ 2)⁻¹ = 1 + γ := by
        have h := (mul_eq_zero.mp h₁).resolve_right hz
        linarith
      have hSq : t ^ 2 + z ^ 2 = (1 + γ)⁻¹ := by
        simpa only [inv_inv] using congrArg Inv.inv hS
      rw [hS, show 1 - γ - (1 + γ) = -2 * γ by ring] at h₀
      have ht := mul_left_cancel₀ (by positivity : -2 * γ ≠ 0) (h₀.trans hwEq.symm)
      rw [ht] at hSq
      have hZSq : 0 < z ^ 2 := sq_pos_of_ne_zero hz
      have hD : 0 < (1 + γ)⁻¹ - w ^ 2 := by linarith
      have hzSq : z ^ 2 = v ^ 2 := by
        rw [Real.sq_sqrt hD.le]
        linarith
      refine Or.inr (Or.inr ⟨hOffset.mp hD, ?_⟩)
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hzSq with hZ | hZ
      · exact Or.inl (hxEq.symm.trans (by rw [ht, hZ]))
      · exact Or.inr (hxEq.symm.trans (by rw [ht, hZ]))
  · have hAxis (t : ℝ) (ht : t ≠ 0) (h : t = pointLensShearAxisPlus γ u ∨ t = pointLensShearAxisMinus γ u) :
        pointLensPlane t 0 ≠ 0 ∧ pointLensShearMap γ (pointLensPlane t 0) = pointLensPlane u 0 := by
      refine ⟨plane_axial_nonzero ht, (plane_axial_map (plane_axial_nonzero ht)).mpr ⟨?_, by ring⟩⟩
      rw [zero_pow two_ne_zero, add_zero, axis_reciprocal ht]
      exact (hRoots t ht).mpr h
    have hOff (z : ℝ) (hz : z ^ 2 = (1 + γ)⁻¹ - w ^ 2) :
        pointLensPlane w z ≠ 0 ∧ pointLensShearMap γ (pointLensPlane w z) = pointLensPlane u 0 := by
      refine ⟨plane_axial_nonzero hw, (plane_axial_map (plane_axial_nonzero hw)).mpr ?_⟩
      rw [hz, show w ^ 2 + ((1 + γ)⁻¹ - w ^ 2) = (1 + γ)⁻¹ by ring, inv_inv]
      refine ⟨?_, by ring⟩
      convert hwEq using 1; ring
    rintro (rfl | rfl | ⟨hU, rfl | rfl⟩)
    · exact hAxis _ hp.ne' (Or.inl rfl)
    · exact hAxis _ hq.ne (Or.inr rfl)
    · exact hOff v (Real.sq_sqrt (hOffset.mpr hU).le)
    · exact hOff (-v) (by rw [neg_sq, Real.sq_sqrt (hOffset.mpr hU).le])

private theorem axis_negative_lt {γ t r : ℝ} (hγ₁ : γ < 1) (ht : t < 0) (hr : r < 0) :
    (1 - γ) * t - t⁻¹ < (1 - γ) * r - r⁻¹ ↔ t < r := by
  have hDiff : (1 - γ) * r - r⁻¹ - ((1 - γ) * t - t⁻¹) =
      (r - t) * (1 - γ + (r * t)⁻¹) := by
    field_simp [hr.ne, ht.ne]
    ring
  have hCoeff : 0 < 1 - γ + (r * t)⁻¹ :=
    add_pos (sub_pos.mpr hγ₁) (inv_pos.mpr (mul_pos_of_neg_of_neg hr ht))
  rw [← sub_pos, hDiff, mul_pos_iff_of_pos_right hCoeff, sub_pos]

/-- The positive horizontal image always has positive determinant. The determinant
at the negative horizontal image changes sign at the exact caustic threshold.
Math Workspace anchor: h-1c27974a36c6905a -/
theorem point_lens_shear_horizontal_determinants {γ u : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hu : 0 < u) :
    let p := pointLensShearAxisPlus γ u
    let q := pointLensShearAxisMinus γ u
    0 < (pointLensShearJacobian γ (pointLensPlane p 0)).det ∧
      (0 < (pointLensShearJacobian γ (pointLensPlane q 0)).det ↔
        u < pointLensShearAxisThreshold γ) ∧
      ((pointLensShearJacobian γ (pointLensPlane q 0)).det < 0 ↔
        pointLensShearAxisThreshold γ < u) := by
  dsimp only
  obtain ⟨hp, hq, hRoots⟩ := point_lens_shear_axis_roots hγ₁ hu
  let p := pointLensShearAxisPlus γ u
  let q := pointLensShearAxisMinus γ u
  change 0 < (pointLensShearJacobian γ (pointLensPlane p 0)).det ∧
      (0 < (pointLensShearJacobian γ (pointLensPlane q 0)).det ↔ u < _) ∧
      ((pointLensShearJacobian γ (pointLensPlane q 0)).det < 0 ↔ _ < u)
  have ha : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hb : 0 < 1 + γ := by positivity
  have hpEq := (hRoots p hp.ne').mpr (Or.inl rfl)
  have hqEq := (hRoots q hq.ne).mpr (Or.inr rfl)
  have hPS : (p ^ 2)⁻¹ < 1 - γ := by
    rw [← sub_pos]
    apply (mul_pos_iff_of_pos_right hp).mp
    rw [axis_reciprocal hp.ne', hpEq]
    exact hu
  let R := Real.sqrt (1 + γ)
  have hR : 0 < R := Real.sqrt_pos.mpr hb
  have hRSq : R ^ 2 = 1 + γ := Real.sq_sqrt hb.le
  let q₀ := -R⁻¹
  have hq₀ : q₀ < 0 := neg_lt_zero.mpr (inv_pos.mpr hR)
  have hq₀sq : q₀ ^ 2 = (1 + γ)⁻¹ := by rw [show q₀ = -R⁻¹ from rfl, neg_sq, inv_pow, hRSq]
  have hq₀eq : (1 - γ) * q₀ - q₀⁻¹ = pointLensShearAxisThreshold γ := by
    change (1 - γ) * (-R⁻¹) - (-R⁻¹)⁻¹ = 2 * γ / R
    rw [inv_neg, inv_inv]
    field_simp [hR.ne']
    linarith
  have hqBelow : u < pointLensShearAxisThreshold γ ↔ q < q₀ := by
    rw [← hq₀eq, ← hqEq, axis_negative_lt hγ₁ hq hq₀]
  have hqAbove : pointLensShearAxisThreshold γ < u ↔ q₀ < q := by
    rw [← hq₀eq, ← hqEq, axis_negative_lt hγ₁ hq₀ hq]
  have hBelowSq : q₀ ^ 2 < q ^ 2 ↔ q < q₀ := by
    rw [← neg_sq q₀, ← neg_sq q, sq_lt_sq₀ (by linarith) (by linarith), neg_lt_neg_iff]
  have hAboveSq : q ^ 2 < q₀ ^ 2 ↔ q₀ < q := by
    rw [← neg_sq q₀, ← neg_sq q, sq_lt_sq₀ (by linarith) (by linarith), neg_lt_neg_iff]
  have hqSq : 0 < q ^ 2 := sq_pos_of_ne_zero hq.ne
  rw [point_lens_shear_det_horizontal γ hp.ne', point_lens_shear_det_horizontal γ hq.ne]
  have hQ : 0 < 1 - γ + (q ^ 2)⁻¹ := add_pos ha (by positivity)
  refine ⟨mul_pos (add_pos ha (by positivity)) (by linarith), ?_, ?_⟩
  · rw [mul_pos_iff_of_pos_left hQ, sub_pos, inv_lt_comm₀ hqSq hb, ← hq₀sq, hBelowSq, hqBelow]
  · have hProd : (1 - γ + (q ^ 2)⁻¹) * (1 + γ - (q ^ 2)⁻¹) < 0 ↔
        1 + γ - (q ^ 2)⁻¹ < 0 := by
      simpa only [mul_zero] using
        (mul_lt_mul_iff_right₀ (b := 1 + γ - (q ^ 2)⁻¹) (c := 0) hQ)
    rw [hProd, sub_neg, lt_inv_comm₀ hb hqSq, ← hq₀sq, hAboveSq, hqAbove]

/-- At every off-axis image of a positive horizontal source the negative Jacobian
determinant equals the actual transverse contribution from the textbook.
Math Workspace anchor: h-1c27974a36c6905a -/
theorem point_lens_shear_offaxis_determinant {γ u : ℝ} (hγ : 0 < γ)
    {x : ThinLensScreen} (hx : x ∈ pointLensShearPreimage γ {pointLensPlane u 0})
    (hx₁ : x 1 ≠ 0) :
    (pointLensShearJacobian γ x).det = -4 * γ * (1 + γ) * (x 1 / ‖x‖) ^ 2 ∧
      (pointLensShearJacobian γ x).det < 0 := by
  change x ≠ 0 ∧ pointLensShearMap γ x = pointLensPlane u 0 at hx
  obtain ⟨h0, hMap⟩ := hx
  have hCoord := congrArg (fun z : ThinLensScreen => z 1) ((point_lens_shear_map_coordinates γ h0).symm.trans hMap)
  change (1 + γ - (‖x‖ ^ 2)⁻¹) * x 1 = 0 at hCoord
  have hS : (‖x‖ ^ 2)⁻¹ = 1 + γ := by
    have h := (mul_eq_zero.mp hCoord).resolve_right hx₁
    linarith
  let e : ThinLensScreen := (‖x‖)⁻¹ • x
  have hE : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hESq : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← point_lens_plane_norm_sq, hE, one_pow]
  have he₁ : e 1 = x 1 / ‖x‖ := by
    change (‖x‖)⁻¹ * x 1 = _
    rw [div_eq_mul_inv, mul_comm]
  have hD := point_lens_shear_det γ h0
  change (pointLensShearJacobian γ x).det = (1 - γ) * (1 + γ) - ((‖x‖ ^ 2)⁻¹) ^ 2 +
    2 * γ * (‖x‖ ^ 2)⁻¹ * (e 0 ^ 2 - e 1 ^ 2) at hD
  rw [hS] at hD
  have heq : (pointLensShearJacobian γ x).det = -4 * γ * (1 + γ) * (x 1 / ‖x‖) ^ 2 := by
    rw [← he₁, hD]
    linear_combination (2 * γ * (1 + γ)) * hESq
  have hNeg : -4 * γ < 0 := by linarith
  have hSq : 0 < (x 1 / ‖x‖) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero hx₁ (norm_ne_zero_iff.mpr h0))
  exact ⟨heq, heq ▸ mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hNeg (by positivity)) hSq⟩

/-- Along the positive horizontal source axis there are four images and two with
positive determinant below the cusp, and two images and one with positive determinant above it.
Math Workspace anchor: h-1c27974a36c6905a -/
theorem point_lens_shear_axial_counts {γ u : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (hu : 0 < u) :
    let F := PointLensShearFiber γ (pointLensPlane u 0)
    let P := {p : F // 0 < (pointLensShearJacobian γ p.1).det}
    (u < pointLensShearAxisThreshold γ → Nat.card F = 4 ∧ Nat.card P = 2) ∧
      (pointLensShearAxisThreshold γ < u → Nat.card F = 2 ∧ Nat.card P = 1) := by
  let s := pointLensShearPreimage γ {pointLensPlane u 0}
  let det := fun x => (pointLensShearJacobian γ x).det
  let pos := {x ∈ s | 0 < det x}
  have hCard : Nat.card {p : ↥s // 0 < det p.1} = pos.ncard :=
    (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ s) (fun x => 0 < det x))).trans
      (Nat.card_coe_set_eq pos)
  change (_ → Nat.card s = 4 ∧ Nat.card {p : ↥s // 0 < det p.1} = 2) ∧
    (_ → Nat.card s = 2 ∧ Nat.card {p : ↥s // 0 < det p.1} = 1)
  rw [hCard, Nat.card_coe_set_eq]
  let p := pointLensShearAxisPlus γ u
  let q := pointLensShearAxisMinus γ u
  let w := -(u / (2 * γ))
  let v := Real.sqrt ((1 + γ)⁻¹ - w ^ 2)
  let A := pointLensPlane p 0
  let B := pointLensPlane q 0
  let C := pointLensPlane w v
  let D := pointLensPlane w (-v)
  obtain ⟨hp, hq, _⟩ := point_lens_shear_axis_roots hγ₁ hu
  have hAB : A ≠ B := fun h => (ne_of_gt (hq.trans hp)) (plane_axial_eq.mp h).1
  have hIm (x : ThinLensScreen) : x ∈ s ↔
      x = A ∨ x = B ∨ (u < pointLensShearAxisThreshold γ ∧ (x = C ∨ x = D)) :=
    point_lens_shear_axial_images hγ hγ₁ hu x
  obtain ⟨hA, hBbelow, hBabove⟩ := point_lens_shear_horizontal_determinants hγ hγ₁ hu
  change 0 < det A at hA
  change (0 < det B ↔ _) at hBbelow
  change (det B < 0 ↔ _) at hBabove
  constructor
  · intro hU
    have hv : 0 < v := Real.sqrt_pos.mpr (by simpa [w, neg_sq] using (axis_offset_pos hγ hu).mpr hU)
    have hC : det C < 0 := (point_lens_shear_offaxis_determinant hγ
      ((hIm C).mpr (Or.inr (Or.inr ⟨hU, Or.inl rfl⟩))) hv.ne').2
    have hD : det D < 0 := (point_lens_shear_offaxis_determinant hγ
      ((hIm D).mpr (Or.inr (Or.inr ⟨hU, Or.inr rfl⟩))) (neg_ne_zero.mpr hv.ne')).2
    have hs : s = {A, B, C, D} := by
      ext x
      simp only [hIm, mem_insert_iff, mem_singleton_iff, hU, true_and]
    have hPos : pos = {A, B} := by
      ext x
      change x ∈ s ∧ 0 < det x ↔ x ∈ ({A, B} : Set ThinLensScreen)
      simp only [hs, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hC.not_gt h).elim
        · exact (hD.not_gt h).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hA⟩
        · exact ⟨Or.inr (Or.inl rfl), hBbelow.mpr hU⟩
    refine ⟨ncard_eq_four.mpr ⟨A, B, C, D, hAB, ?_, ?_, ?_, ?_, ?_, hs⟩, ?_⟩
    · exact fun h => hv.ne (plane_axial_eq.mp h).2
    · exact fun h => (neg_ne_zero.mpr hv.ne') (plane_axial_eq.mp h).2.symm
    · exact fun h => hv.ne (plane_axial_eq.mp h).2
    · exact fun h => (neg_ne_zero.mpr hv.ne') (plane_axial_eq.mp h).2.symm
    · intro h
      have he : v = -v := (plane_axial_eq.mp h).2
      linarith
    · rw [hPos, ncard_pair hAB]
  · intro hU
    have hs : s = {A, B} := by
      ext x
      simp only [hIm, mem_insert_iff, mem_singleton_iff, hU.not_gt, false_and, or_false]
    have hPos : pos = {A} := by
      ext x
      change x ∈ s ∧ 0 < det x ↔ x ∈ ({A} : Set ThinLensScreen)
      simp only [hs, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact ((hBabove.mpr hU).not_gt h).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hA⟩
    rw [hs, hPos, ncard_pair hAB, ncard_singleton]
    exact ⟨rfl, rfl⟩

/-- The positive horizontal cusp is an actual caustic point. Smaller and larger
positive horizontal sources lie in the inner and outer source regions, respectively.
Math Workspace anchor: h-1c27974a36c6905a -/
theorem point_lens_shear_axial_regions {γ u : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (hu : 0 < u) :
    pointLensPlane (pointLensShearAxisThreshold γ) 0 ∈ pointLensCausticSet γ ∧
      (pointLensPlane u 0 ∈ pointLensCausticInside γ ↔ u < pointLensShearAxisThreshold γ) ∧
      (pointLensPlane u 0 ∈ pointLensCausticOutside γ ↔ pointLensShearAxisThreshold γ < u) := by
  let T := pointLensShearAxisThreshold γ
  have hT : 0 < T := by unfold T pointLensShearAxisThreshold; positivity
  have hPi := (point_lens_caustic_axis_reflections hγ hγ₁ 0).2
  rw [sub_zero, (point_lens_caustic_quarter_endpoints hγ hγ₁).1,
    (point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2, neg_neg] at hPi
  change pointLensCausticPoint γ Real.pi = pointLensPlane T 0 at hPi
  have hB : pointLensPlane T 0 ∈ pointLensCausticSet γ := by
    rw [← (point_lens_caustic_simple_closed hγ hγ₁).2]
    exact ⟨Circle.exp Real.pi, (point_lens_caustic_circle_exp hγ hγ₁ Real.pi).trans hPi⟩
  have hScale : (u / T) • pointLensPlane T 0 = pointLensPlane u 0 := by
    ext i
    fin_cases i
    · change (u / T) * T = u
      exact div_mul_cancel₀ u hT.ne'
    · change (u / T) * 0 = 0
      ring
  have hIn (h : u < T) : pointLensPlane u 0 ∈ pointLensCausticInside γ :=
    ⟨u / T, ⟨by positivity, (div_lt_one hT).mpr h⟩, _, hB, hScale⟩
  have hOut (h : T < u) : pointLensPlane u 0 ∈ pointLensCausticOutside γ :=
    ⟨u / T, (one_lt_div hT).mpr h, _, hB, hScale⟩
  obtain ⟨hUnion, hDisj⟩ := point_lens_caustic_regions_partition hγ hγ₁
  have hNeither : pointLensPlane T 0 ∉ pointLensCausticInside γ ∪ pointLensCausticOutside γ := by
    rw [hUnion]
    exact not_not_intro hB
  refine ⟨hB, ⟨fun h => ?_, hIn⟩, ⟨fun h => ?_, hOut⟩⟩
  · rcases lt_trichotomy u T with hi | he | ho
    · exact hi
    · exact (hNeither (Or.inl (he ▸ h))).elim
    · exact (disjoint_left.mp hDisj h (hOut ho)).elim
  · rcases lt_trichotomy u T with hi | he | ho
    · exact (disjoint_left.mp hDisj (hIn hi) h).elim
    · exact (hNeither (Or.inr (he ▸ h))).elim
    · exact ho

/-- Total and positive-determinant counts throughout the two complementary
source regions are the actual counts of the axial fibers on the corresponding sides of the cusp.
Math Workspace anchor: h-15a0bb3237e74395 -/
theorem point_lens_shear_region_counts {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (y : ThinLensScreen) :
    let F := PointLensShearFiber γ y
    let P := {p : F // 0 < (pointLensShearJacobian γ p.1).det}
    (y ∈ pointLensCausticInside γ → Nat.card F = 4 ∧ Nat.card P = 2) ∧
      (y ∈ pointLensCausticOutside γ → Nat.card F = 2 ∧ Nat.card P = 1) := by
  let T := pointLensShearAxisThreshold γ
  have hT : 0 < T := by unfold T pointLensShearAxisThreshold; positivity
  have hu : 0 < T / 2 := by positivity
  have hv : 0 < 2 * T := by positivity
  have hU : T / 2 < T := by linarith
  have hV : T < 2 * T := by linarith
  have hY := (point_lens_shear_axial_regions hγ hγ₁ hu).2.1.mpr hU
  have hZ := (point_lens_shear_axial_regions hγ hγ₁ hv).2.2.mpr hV
  have hUnion := (point_lens_caustic_regions_partition hγ hγ₁).1
  have hInner : pointLensCausticInside γ ⊆ (pointLensCausticSet γ)ᶜ :=
    hUnion ▸ subset_union_left
  have hOuter : pointLensCausticOutside γ ⊆ (pointLensCausticSet γ)ᶜ :=
    hUnion ▸ subset_union_right
  obtain ⟨hI, hO⟩ := point_lens_caustic_regions_path_connected hγ hγ₁
  constructor
  · intro hy
    obtain ⟨hc, hp⟩ :=
      point_lens_shear_constant_counts_on hγ hγ₁ (IsPathConnected.isConnected hI).isPreconnected hInner hy hY
    obtain ⟨hc', hp'⟩ := (point_lens_shear_axial_counts hγ hγ₁ hu).1 hU
    exact ⟨hc.trans hc', hp.trans hp'⟩
  · intro hy
    obtain ⟨hc, hp⟩ :=
      point_lens_shear_constant_counts_on hγ hγ₁ (IsPathConnected.isConnected hO).isPreconnected hOuter hy hZ
    obtain ⟨hc', hp'⟩ := (point_lens_shear_axial_counts hγ hγ₁ hv).2 hV
    exact ⟨hc.trans hc', hp.trans hp'⟩

end MathLibrary.MathematicalRelativity

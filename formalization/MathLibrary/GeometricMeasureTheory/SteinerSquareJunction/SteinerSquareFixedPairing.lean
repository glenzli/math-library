import MathLibrary.GeometricMeasureTheory.SteinerSquareJunction.SteinerSquareJunctionAngles

noncomputable section

open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory.SteinerSquare

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def symmetric_pairing_length (a b x y : Plane) : ℝ :=
  dist a x + dist b x + dist x y + dist (-a) y + dist (-b) y

private theorem symmetric_pairing_length_lower_bound (a b z x y u v : Plane)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u + v‖ = 1)
    (hA : ⟪u, a - z⟫_ℝ = ‖a - z‖) (hB : ⟪v, b - z⟫_ℝ = ‖b - z‖)
    (hMid : ⟪u + v, z - (-z)⟫_ℝ = ‖z - (-z)‖) :
    symmetric_pairing_length a b z (-z) ≤ symmetric_pairing_length a b x y := by
  have hA' := real_inner_le_norm u (a - x)
  have hB' := real_inner_le_norm v (b - x)
  have hMid' := real_inner_le_norm (u + v) (x - y)
  have hAneg := real_inner_le_norm (-u) (-a - y)
  have hBneg := real_inner_le_norm (-v) (-b - y)
  simp only [norm_neg, hu, hv, huv, one_mul] at hA' hB' hMid' hAneg hBneg
  simp only [inner_sub_right, inner_add_left, inner_neg_left, inner_neg_right]
    at hA hB hMid hA' hB' hMid' hAneg hBneg
  have hNorm (p : Plane) : ‖-p - (-z)‖ = ‖p - z‖ := by
    rw [show -p - (-z) = -(p - z) by abel, norm_neg]
  simp only [symmetric_pairing_length, dist_eq_norm, hNorm]
  linarith only [hA, hB, hMid, hA', hB', hMid', hAneg, hBneg]

private theorem inner_normalize_self_of_nonzero {x : Plane} (hx : x ≠ 0) :
    ⟪NormedSpace.normalize x, x⟫_ℝ = ‖x‖ := by
  rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul]

/-- The five-edge construction minimizes the length over the prescribed adjacent pairing,
with arbitrary locations of its two junctions. -/
theorem constructionLength_le_adjacent_pairing (x y : Plane) :
    constructionLength ≤ dist p₁ x + dist p₂ x + dist x y + dist p₃ y + dist p₄ y := by
  let u := NormedSpace.normalize (p₁ - q)
  let v := NormedSpace.normalize (p₂ - q)
  obtain ⟨_, hu, hv⟩ := junction_unit_directions
  obtain ⟨_, hn₁, hn₂⟩ := junction_displacements_ne_zero
  have hSum : u + v = d := by
    dsimp only [u, v]
    rw [hu, hv]
    calc
      _ = (1 / 2 : ℝ) • d + (1 / 2 : ℝ) • d := by abel
      _ = _ := by rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have hNorm : ‖u + v‖ = 1 := hSum.symm ▸ norm_d
  have hVector : q - (-q) = (2 * t) • d := by rw [q, two_mul, add_smul]; abel
  have hLink : ⟪u + v, q - (-q)⟫_ℝ = ‖q - (-q)‖ := by
    rw [hSum, hVector, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_d,
      Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) t_pos), one_pow]
  have hMin := symmetric_pairing_length_lower_bound p₁ p₂ q x y u v
    (NormedSpace.norm_normalize hn₁) (NormedSpace.norm_normalize hn₂) hNorm
    (inner_normalize_self_of_nonzero hn₁) (inner_normalize_self_of_nonzero hn₂) hLink
  simpa only [constructionLength, symmetric_pairing_length, p₃, p₄, s] using hMin

end MathLibrary.GeometricMeasureTheory.SteinerSquare

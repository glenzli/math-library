import MathLibrary.ComplexAnalysis.Chapter8Residue

/-! # Two concrete rational contour integrals -/

namespace MathLibrary.ComplexAnalysis

open Complex Metric Real Set
open scoped NNReal

private theorem circleIntegral_simple_kernel {c w : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hne : w ∉ sphere c r) :
    (∮ z in C(c, r), (z - w)⁻¹) = if dist w c < r then (2 * π * I : ℂ) else 0 := by
  by_cases h : dist w c < r
  · rw [if_pos h, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr h)]
  · rw [if_neg h]
    have hw : w ∉ closedBall c r := fun hmem =>
      hne (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hmem) (not_lt.mp h)))
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) (closedBall c r) :=
      (differentiable_id.sub_const w).differentiableOn.inv
        (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))
    exact (hd.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hr

private theorem circleIntegral_simple_fractions {ι : Type*} (s : Finset ι)
    (p q : ι → ℂ) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hoff : ∀ j ∈ s, p j ∉ sphere c r) :
    (∮ z in C(c, r), ∑ j ∈ s, q j * (z - p j)⁻¹) =
      ∑ j ∈ s, q j * (if dist (p j) c < r then (2 * π * I : ℂ) else 0) := by
  have hi (j : ι) (hj : j ∈ s) :
      CircleIntegrable (fun z : ℂ => q j * (z - p j)⁻¹) c r :=
    (continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (hoff j hj))))).circleIntegrable hr
  rw [circleIntegral.integral_fun_sum hi]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [circleIntegral.integral_const_mul, circleIntegral_simple_kernel hr (hoff j hj)]

private theorem sub_ne_zero_on_ball {a b z : ℂ} {r : ℝ}
    (h : r ≤ dist b a) (hz : z ∈ ball a r) :
    z - b ≠ 0 :=
  sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (fun hb => h.not_gt (mem_ball.mp hb)))

private theorem rational_simple_factor {f q g : ℂ → ℂ} {a : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hq : DifferentiableOn ℂ q (ball a R))
    (hg : DifferentiableOn ℂ g (ball a R)) (hne : ∀ z ∈ ball a R, g z ≠ 0)
    (he : EqOn f (fun z => q z / ((z - a) * g z)) (puncturedDisk a R)) :
    complexResidue f a = q a / g a ∧ (q a ≠ 0 → PoleOrderInDisk f a R 1) := by
  have he' : EqOn f (fun z => (q z / g z) / (z - a) ^ 1) (puncturedDisk a R) := by
    intro z hz
    rw [he hz]
    change q z / ((z - a) * g z) = (q z / g z) / (z - a) ^ 1
    rw [pow_one, div_div, mul_comm]
  have hr := complexResidue_div_center_pow hR Nat.one_pos (hq.div hg hne) he'
  exact ⟨by simpa using hr.1, fun h => hr.2 (div_ne_zero h (hne a (mem_ball_self (NNReal.coe_pos.mpr hR))))⟩

/-- The rational integrand of Example 8.7. -/
noncomputable def chapter8ThreePoleIntegrand (z : ℂ) : ℂ := 1 / (z * (z - 1) * (z - 3))

theorem chapter8ThreePole_analyticAt {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (h3 : z ≠ 3) :
    AnalyticAt ℂ chapter8ThreePoleIntegrand z :=
  analyticAt_const.div
    ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul (analyticAt_id.sub analyticAt_const))
    (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h3))

private theorem chapter8ThreePole_partialFractions {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (h3 : z ≠ 3) :
    chapter8ThreePoleIntegrand z =
      (1 / 3 : ℂ) * z⁻¹ + (-1 / 2 : ℂ) * (z - 1)⁻¹ + (1 / 6 : ℂ) * (z - 3)⁻¹ := by
  unfold chapter8ThreePoleIntegrand
  field_simp [h0, sub_ne_zero.mpr h1, sub_ne_zero.mpr h3]
  ring

/-- Math Workspace anchor: h-f942b7f257203c5d
The three poles of the example and their residues. -/
theorem chapter8ThreePole_residues :
    (complexResidue chapter8ThreePoleIntegrand 0 = 1 / 3 ∧
      PoleOrderInDisk chapter8ThreePoleIntegrand 0 1 1) ∧
    (complexResidue chapter8ThreePoleIntegrand 1 = -1 / 2 ∧
      PoleOrderInDisk chapter8ThreePoleIntegrand 1 1 1) ∧
    (complexResidue chapter8ThreePoleIntegrand 3 = 1 / 6 ∧
      PoleOrderInDisk chapter8ThreePoleIntegrand 3 1 1) := by
  have hd (w : ℂ) : DifferentiableOn ℂ (fun z : ℂ => z - w) (ball 0 1) :=
    (differentiable_id.sub_const w).differentiableOn
  have h0 := rational_simple_factor (a := 0) (R := 1)
    (q := fun _ => 1) (g := fun z => (z - 1) * (z - 3)) zero_lt_one
    (differentiableOn_const 1) ((hd 1).mul (hd 3))
    (fun z hz => mul_ne_zero
      (sub_ne_zero_on_ball (by norm_num [dist_eq_norm]) hz)
      (sub_ne_zero_on_ball (by norm_num [dist_eq_norm]) hz))
    (fun z _ => by
      change 1 / (z * (z - 1) * (z - 3)) = 1 / ((z - 0) * ((z - 1) * (z - 3)))
      rw [sub_zero, mul_assoc])
  have h1 := rational_simple_factor (a := 1) (R := 1)
    (q := fun _ => 1) (g := fun z => z * (z - 3)) zero_lt_one
    (differentiableOn_const 1) (differentiableOn_id.mul (differentiable_id.sub_const 3).differentiableOn)
    (fun z hz => mul_ne_zero
      (by simpa using sub_ne_zero_on_ball (b := 0) (by norm_num [dist_eq_norm]) hz)
      (sub_ne_zero_on_ball (by norm_num [dist_eq_norm, show (3 : ℂ) - 1 = 2 by norm_num]) hz))
    (fun z _ => by
      change 1 / (z * (z - 1) * (z - 3)) = 1 / ((z - 1) * (z * (z - 3)))
      rw [mul_left_comm (z - 1), ← mul_assoc])
  have h3 := rational_simple_factor (a := 3) (R := 1)
    (q := fun _ => 1) (g := fun z => z * (z - 1)) zero_lt_one
    (differentiableOn_const 1) (differentiableOn_id.mul (differentiable_id.sub_const 1).differentiableOn)
    (fun z hz => mul_ne_zero
      (by simpa using sub_ne_zero_on_ball (b := 0) (by norm_num [dist_eq_norm]) hz)
      (sub_ne_zero_on_ball (by norm_num [dist_eq_norm, show (1 : ℂ) - 3 = -2 by norm_num]) hz))
    (fun z _ => by
      change 1 / (z * (z - 1) * (z - 3)) = 1 / ((z - 3) * (z * (z - 1)))
      rw [mul_comm (z - 3)])
  refine ⟨⟨?_, h0.2 one_ne_zero⟩, ⟨?_, h1.2 one_ne_zero⟩, ⟨?_, h3.2 one_ne_zero⟩⟩
  · calc
      complexResidue chapter8ThreePoleIntegrand 0 = 1 / (((0 : ℂ) - 1) * (0 - 3)) := h0.1
      _ = _ := by norm_num
  · calc
      complexResidue chapter8ThreePoleIntegrand 1 = 1 / ((1 : ℂ) * (1 - 3)) := h1.1
      _ = _ := by ring_nf
  · calc
      complexResidue chapter8ThreePoleIntegrand 3 = 1 / ((3 : ℂ) * (3 - 1)) := h3.1
      _ = _ := by norm_num

/-- Math Workspace anchor: h-f942b7f257203c5d
On the radius-two circle the inner poles are zero and one. The pole at three is outside. -/
theorem chapter8ThreePole_circleIntegral :
    (∮ z in C((0 : ℂ), (2 : ℝ)), chapter8ThreePoleIntegrand z) = -(π : ℂ) * I / 3 := by
  let p : Fin 3 → ℂ := ![0, 1, 3]
  let q : Fin 3 → ℂ := ![1 / 3, -1 / 2, 1 / 6]
  have hoff (j : Fin 3) (_ : j ∈ Finset.univ) : p j ∉ sphere (0 : ℂ) 2 := by
    fin_cases j <;> norm_num [p, mem_sphere, dist_eq_norm]
  have he : EqOn chapter8ThreePoleIntegrand
      (fun z => ∑ j : Fin 3, q j * (z - p j)⁻¹) (sphere (0 : ℂ) 2) := by
    intro z hz
    have hne (j : Fin 3) : z ≠ p j := ne_of_mem_of_not_mem hz (hoff j (Finset.mem_univ j))
    simpa [Fin.sum_univ_three, p, q] using chapter8ThreePole_partialFractions
      (by simpa [p] using hne 0) (by simpa [p] using hne 1) (by simpa [p] using hne 2)
  rw [circleIntegral.integral_congr (by norm_num) he,
    circleIntegral_simple_fractions Finset.univ p q (by norm_num) hoff,
    Fin.sum_univ_three, show p 2 = (3 : ℂ) from rfl]
  norm_num [p, q, dist_eq_norm]
  ring

/-- The rational expression before filling in its removable singularity in Exercise 8.2. -/
noncomputable def chapter8CancellationOriginal (z : ℂ) : ℂ :=
  (z ^ 2 - 1) / (z * (z - 1) * (z - 2))

/-- The same function with its removable value at one supplied. -/
noncomputable def chapter8CancellationFilled : ℂ → ℂ :=
  Function.update chapter8CancellationOriginal 1 (-2)

theorem chapter8CancellationFilled_eq (z : ℂ) :
    chapter8CancellationFilled z = (z + 1) / (z * (z - 2)) := by
  by_cases h : z = 1
  · subst z
    norm_num [chapter8CancellationFilled]
  · rw [chapter8CancellationFilled, Function.update_of_ne h, chapter8CancellationOriginal,
      show z ^ 2 - 1 = (z + 1) * (z - 1) by ring,
      show z * (z - 1) * (z - 2) = (z * (z - 2)) * (z - 1) by ring,
      mul_div_mul_right _ _ (sub_ne_zero.mpr h)]

theorem chapter8CancellationFilled_analyticAt {z : ℂ} (h0 : z ≠ 0) (h2 : z ≠ 2) :
    AnalyticAt ℂ chapter8CancellationFilled z := by
  have he : chapter8CancellationFilled = (fun z : ℂ => (z + 1) / (z * (z - 2))) :=
    funext chapter8CancellationFilled_eq
  rw [he]
  exact (analyticAt_id.add analyticAt_const).div
    (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
    (mul_ne_zero h0 (sub_ne_zero.mpr h2))

/-- Math Workspace anchor: h-e608e2ad7d5d4ed4
The filled function is the holomorphic extension on the disk of radius one at one. -/
theorem chapter8CancellationFilled_extension :
    HolomorphicExtensionInDisk chapter8CancellationOriginal chapter8CancellationFilled 1 1 ∧
      chapter8CancellationFilled 1 = -2 := by
  refine ⟨⟨1, ⟨zero_lt_one, le_rfl⟩, ?_, fun z hz => Function.update_of_ne hz.2 _ _⟩, ?_⟩
  · intro z hz
    refine (chapter8CancellationFilled_analyticAt ?_ ?_).differentiableAt.differentiableWithinAt
    · simpa using sub_ne_zero_on_ball (b := 0) (by norm_num [dist_eq_norm]) hz
    · exact sub_ne_zero.mp
        (sub_ne_zero_on_ball (b := 2) (by norm_num [dist_eq_norm, show (2 : ℂ) - 1 = 1 by norm_num]) hz)
  · simp [chapter8CancellationFilled]

/-- Math Workspace anchor: h-e608e2ad7d5d4ed4
The two remaining poles are simple and have residues `-1/2` and `3/2`. -/
theorem chapter8CancellationFilled_residues :
    (complexResidue chapter8CancellationFilled 0 = -1 / 2 ∧
      PoleOrderInDisk chapter8CancellationFilled 0 1 1) ∧
    (complexResidue chapter8CancellationFilled 2 = 3 / 2 ∧
      PoleOrderInDisk chapter8CancellationFilled 2 1 1) := by
  have h0 := rational_simple_factor (f := chapter8CancellationFilled) (a := 0) (R := 1) (q := fun z => z + 1) (g := fun z => z - 2)
    zero_lt_one (differentiable_id.add_const 1).differentiableOn
    (differentiable_id.sub_const 2).differentiableOn
    (fun _ hz => sub_ne_zero_on_ball (b := 2) (by norm_num [dist_eq_norm]) hz)
    (fun z _ => by simp only [chapter8CancellationFilled_eq, sub_zero])
  have h2 := rational_simple_factor (f := chapter8CancellationFilled) (a := 2) (R := 1) (q := fun z => z + 1) (g := fun z => z)
    zero_lt_one (differentiable_id.add_const 1).differentiableOn differentiableOn_id
    (fun z hz => by simpa using sub_ne_zero_on_ball (b := 0) (by norm_num [dist_eq_norm]) hz)
    (fun z _ => by
      rw [chapter8CancellationFilled_eq]
      change (z + 1) / (z * (z - 2)) = (z + 1) / ((z - 2) * z)
      rw [mul_comm z])
  refine ⟨⟨?_, h0.2 (by norm_num)⟩, ⟨?_, h2.2 (by norm_num)⟩⟩
  · calc
      complexResidue chapter8CancellationFilled 0 = ((0 : ℂ) + 1) / (0 - 2) := h0.1
      _ = _ := by ring_nf
  · calc
      complexResidue chapter8CancellationFilled 2 = ((2 : ℂ) + 1) / 2 := h2.1
      _ = _ := by ring

private theorem chapter8Cancellation_partialFractions {z : ℂ} (h0 : z ≠ 0) (h2 : z ≠ 2) :
    chapter8CancellationFilled z = (-1 / 2 : ℂ) * z⁻¹ + (3 / 2 : ℂ) * (z - 2)⁻¹ := by
  rw [chapter8CancellationFilled_eq]
  field_simp [h0, sub_ne_zero.mpr h2]
  ring

/-- Math Workspace anchor: h-e608e2ad7d5d4ed4
The filled integrand can be integrated on every positive circle whose radius is not two. -/
theorem chapter8CancellationFilled_circleIntegral {r : ℝ} (hr : 0 < r) (hr2 : r ≠ 2) :
    (∮ z in C((0 : ℂ), r), chapter8CancellationFilled z) =
      if r < 2 then -(π : ℂ) * I else 2 * π * I := by
  let p : Fin 2 → ℂ := ![0, 2]
  let q : Fin 2 → ℂ := ![-1 / 2, 3 / 2]
  have hoff (j : Fin 2) (_ : j ∈ Finset.univ) : p j ∉ sphere (0 : ℂ) r := by
    fin_cases j
    · simpa [p, mem_sphere] using hr.ne
    · simpa [p, mem_sphere, dist_eq_norm] using hr2.symm
  have he : EqOn chapter8CancellationFilled
      (fun z => ∑ j : Fin 2, q j * (z - p j)⁻¹) (sphere (0 : ℂ) r) := by
    intro z hz
    have hne (j : Fin 2) : z ≠ p j := ne_of_mem_of_not_mem hz (hoff j (Finset.mem_univ j))
    simpa [Fin.sum_univ_two, p, q] using chapter8Cancellation_partialFractions
      (by simpa [p] using hne 0) (by simpa [p] using hne 1)
  rw [circleIntegral.integral_congr hr.le he,
    circleIntegral_simple_fractions Finset.univ p q hr.le hoff]
  by_cases h : r < 2
  · have h' : ¬ 2 < r := not_lt.mpr h.le
    simp [Fin.sum_univ_two, p, q, dist_eq_norm, hr, h, h']
    ring
  · have h' : 2 < r := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hr2)
    simp [Fin.sum_univ_two, p, q, dist_eq_norm, hr, h, h']
    ring

theorem chapter8CancellationFilled_circleIntegral_one :
    (∮ z in C((0 : ℂ), (1 : ℝ)), chapter8CancellationFilled z) = -(π : ℂ) * I := by
  rw [chapter8CancellationFilled_circleIntegral (by norm_num) (by norm_num), if_pos (by norm_num)]

end MathLibrary.ComplexAnalysis

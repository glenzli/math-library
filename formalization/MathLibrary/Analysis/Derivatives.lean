import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Set.Card

/-!
# Derivative exercises

These results use ordinary derivatives at interior points and derivatives
within the given interval at its endpoints.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- If the derivative has at most one zero in the open interval, each level
of the function has at most two preimages in the closed interval. -/
theorem level_set_encard_le_two_of_deriv_zeros_subsingleton {a b : ℝ}
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc a b))
    (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hzero : {x ∈ Ioo a b | deriv f x = 0}.Subsingleton) (k : ℝ) :
    (Icc a b ∩ f ⁻¹' {k}).encard ≤ 2 := by
  let S : Set ℝ := Icc a b ∩ f ⁻¹' {k}
  have exists_stationary_between {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) :
      ∃ c ∈ Ioo x y, c ∈ {t ∈ Ioo a b | deriv f t = 0} := by
    have hclosed : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1.1 hy.1.2
    have hopen : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1.1 hy.1.2
    have hlevel : f x = f y := hx.2.trans hy.2.symm
    obtain ⟨c, hc, hc_zero⟩ :=
      exists_hasDerivAt_eq_zero hxy (hcont.mono hclosed) hlevel
        (fun t ht => (hdiff.hasDerivAt (isOpen_Ioo.mem_nhds (hopen ht))))
    exact ⟨c, hc, hopen hc, hc_zero⟩
  have no_three_ordered {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : x < y) (hyz : y < z) : False := by
    obtain ⟨u, hu_order, hu⟩ := exists_stationary_between hx hy hxy
    obtain ⟨v, hv_order, hv⟩ := exists_stationary_between hy hz hyz
    exact (hu_order.2.trans hv_order.1).ne (hzero hu hv)
  change S.encard ≤ 2
  by_contra! h
  have hthree : 3 ≤ S.encard :=
    (ENat.add_one_le_iff (by decide : (2 : ℕ∞) ≠ ⊤)).2 h
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq hthree
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp hT
  have hx : x ∈ S := hTS (by simp)
  have hy : y ∈ S := hTS (by simp)
  have hz : z ∈ S := hTS (by simp)
  rcases lt_or_gt_of_ne hxy with hxy | hyx
  · rcases lt_or_gt_of_ne hxz with hxz | hzx
    · rcases lt_or_gt_of_ne hyz with hyz | hzy
      · exact no_three_ordered hx hy hz hxy hyz
      · exact no_three_ordered hx hz hy hxz hzy
    · exact no_three_ordered hz hx hy hzx hxy
  · rcases lt_or_gt_of_ne hyz with hyz | hzy
    · rcases lt_or_gt_of_ne hxz with hxz | hzx
      · exact no_three_ordered hy hx hz hyx hxz
      · exact no_three_ordered hy hz hx hyz hzx
    · exact no_three_ordered hz hy hx hzy hyx

/-- The quadratic on `[-1, 1]` satisfies the derivative hypothesis and takes
the value `1` at exactly two points. -/
theorem square_level_one_encard_eq_two :
    let f : ℝ → ℝ := fun x => x ^ 2
    ContinuousOn f (Icc (-1) 1) ∧ DifferentiableOn ℝ f (Ioo (-1) 1) ∧
      {x ∈ Ioo (-1) 1 | deriv f x = 0}.Subsingleton ∧
      (Icc (-1) 1 ∩ f ⁻¹' {1}).encard = 2 := by
  dsimp only
  have hderiv (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  refine ⟨fun x _ => (hderiv x).continuousAt.continuousWithinAt,
    fun x _ => (hderiv x).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro x hx y hy
    have hx' := hx.2
    have hy' := hy.2
    rw [(hderiv x).deriv] at hx'
    rw [(hderiv y).deriv] at hy'
    linarith
  · have hlevel : (Icc (-1) 1 ∩ (fun x : ℝ => x ^ 2) ⁻¹' {1}) = {-1, 1} := by
      ext x
      constructor
      · intro hx
        rcases sq_eq_one_iff.mp hx.2 with h | h <;> simp [h]
      · intro hx
        rcases (show x = -1 ∨ x = 1 by simpa using hx) with h | h <;> norm_num [h]
    rw [hlevel, Set.encard_pair (by norm_num)]

/-- From the bounds on the derivative and the two endpoint values, the
midpoint value belongs to `[2, 3]`. -/
theorem midpoint_mem_Icc_of_deriv_bounds {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 2)) (hdiff : DifferentiableOn ℝ f (Ioo 0 2))
    (hbound : ∀ x ∈ Ioo 0 2, deriv f x ∈ Icc 1 3)
    (h0 : f 0 = 0) (h2 : f 2 = 5) : f 1 ∈ Icc 2 3 := by
  obtain ⟨x, hx, hx_slope⟩ :=
    exists_deriv_eq_slope f (show (0 : ℝ) < 1 by norm_num)
      (hcont.mono (Icc_subset_Icc le_rfl (by norm_num : (1 : ℝ) ≤ 2)))
      (hdiff.mono (Ioo_subset_Ioo le_rfl (by norm_num : (1 : ℝ) ≤ 2)))
  obtain ⟨y, hy, hy_slope⟩ :=
    exists_deriv_eq_slope f (show (1 : ℝ) < 2 by norm_num)
      (hcont.mono (Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 1) le_rfl))
      (hdiff.mono (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1) le_rfl))
  have hx_bound := hbound x ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hy_bound := hbound y ⟨(by norm_num : (0 : ℝ) < 1).trans hy.1, hy.2⟩
  rw [hx_slope, h0] at hx_bound
  rw [hy_slope, h2] at hy_bound
  norm_num at hx_bound hy_bound
  exact ⟨by linarith [hy_bound.2], by linarith [hx_bound.2]⟩

private noncomputable def lower_midpoint_example (x : ℝ) : ℝ :=
  if x ≤ 1 then x + x ^ 2 else 3 * x - 1

private theorem lower_midpoint_example_hasDerivAt (x : ℝ) :
    HasDerivAt lower_midpoint_example (if x ≤ 1 then 1 + 2 * x else 3) x := by
  have left_deriv (t : ℝ) (ht : t ∈ Iic (1 : ℝ)) :
      HasDerivWithinAt lower_midpoint_example (1 + 2 * t) (Iic 1) t := by
    have hd : HasDerivAt (fun y : ℝ => y + y ^ 2) (1 + 2 * t) t :=
      (hasDerivAt_id t).add (by simpa using hasDerivAt_pow 2 t)
    apply hd.hasDerivWithinAt.congr_of_mem _ ht
    intro y hy
    simp [lower_midpoint_example, show y ≤ 1 from hy]
  have right_deriv (t : ℝ) (ht : t ∈ Ici (1 : ℝ)) :
      HasDerivWithinAt lower_midpoint_example 3 (Ici 1) t := by
    have hd : HasDerivAt (fun y : ℝ => 3 * y - 1) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).sub_const 1
    apply hd.hasDerivWithinAt.congr_of_mem _ ht
    intro y hy
    rcases lt_or_eq_of_le (show 1 ≤ y from hy) with hy | rfl
    · simp [lower_midpoint_example, not_le.mpr hy]
    · norm_num [lower_midpoint_example]
  rcases lt_trichotomy x 1 with h | rfl | h
  · exact (if_pos h.le).symm ▸
      (left_deriv x h.le).hasDerivAt (Iic_mem_nhds h)
  · have hl : HasDerivWithinAt lower_midpoint_example 3 (Iic 1) 1 := by
      convert left_deriv 1 (by simp) using 1
      norm_num
    have hr := right_deriv 1 (by simp)
    have h := hl.union hr
    rw [Iic_union_Ici] at h
    norm_num
    exact hasDerivWithinAt_univ.mp h
  · exact (if_neg h.not_ge).symm ▸
      (right_deriv x h.le).hasDerivAt (Ici_mem_nhds h)

private theorem lower_midpoint_example_deriv_bound {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    deriv lower_midpoint_example x ∈ Icc 1 3 := by
  rw [(lower_midpoint_example_hasDerivAt x).deriv]
  split_ifs with h
  · exact ⟨by linarith [hx.1], by linarith⟩
  · exact ⟨by norm_num, le_rfl⟩

/-- Each endpoint of the midpoint bound is attained, so the closed interval
`[2, 3]` is minimal. -/
theorem midpoint_deriv_bounds_attained (value : ℝ) (hvalue : value ∈ ({2, 3} : Set ℝ)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 2) ∧ DifferentiableOn ℝ f (Ioo 0 2) ∧
      (∀ x ∈ Ioo 0 2, deriv f x ∈ Icc 1 3) ∧ f 0 = 0 ∧ f 2 = 5 ∧ f 1 = value := by
  have hp : Differentiable ℝ lower_midpoint_example :=
    fun x => (lower_midpoint_example_hasDerivAt x).differentiableAt
  rcases (show value = 2 ∨ value = 3 by simpa using hvalue) with rfl | rfl
  · exact ⟨lower_midpoint_example, hp.continuous.continuousOn, hp.differentiableOn,
      fun _ hx => lower_midpoint_example_deriv_bound hx,
      by norm_num [lower_midpoint_example], by norm_num [lower_midpoint_example],
      by norm_num [lower_midpoint_example]⟩
  · let q : ℝ → ℝ := fun x => 5 - lower_midpoint_example (2 - x)
    have hq (x : ℝ) : HasDerivAt q (deriv lower_midpoint_example (2 - x)) x := by
      have hreflect : HasDerivAt (fun x : ℝ => 2 - x) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 2
      simpa [q] using
        (((hp (2 - x)).hasDerivAt.comp x hreflect).const_sub 5)
    have hqd : Differentiable ℝ q := fun x => (hq x).differentiableAt
    refine ⟨q, hqd.continuous.continuousOn, hqd.differentiableOn, ?_,
      by norm_num [q, lower_midpoint_example], by norm_num [q, lower_midpoint_example],
      by norm_num [q, lower_midpoint_example]⟩
    intro x hx
    rw [(hq x).deriv]
    exact lower_midpoint_example_deriv_bound ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The derivative can converge at the left endpoint while the right derivative
fails to exist when the function is discontinuous at that endpoint. -/
theorem endpoint_derivative_limit_counterexample :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioc 0 1) ∧ DifferentiableOn ℝ f (Ioo 0 1) ∧
      Tendsto (deriv f) (𝓝[Ioo 0 1] 0) (𝓝 0) ∧
      Tendsto (slope f 0) (𝓝[Ioo 0 1] 0) atBot ∧
      ¬ DifferentiableWithinAt ℝ f (Icc 0 1) 0 := by
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  have hright (x : ℝ) (hx : 0 < x) : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [f, ne_of_gt (show 0 < y from hy)]
  have hderiv (x : ℝ) (hx : 0 < x) : HasDerivAt f 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (hright x hx)
  refine ⟨f, fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt,
    fun x hx => (hderiv x hx.1).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact (hderiv x hx.1).deriv.symm
  · rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
    have hinv : Tendsto (fun x : ℝ => -(x⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp [f, slope_def_field, ne_of_gt (show 0 < x from hx), div_eq_mul_inv]
  · intro hd
    have hc := hd.continuousWithinAt.mono Ioo_subset_Icc_self
    have hzero : Tendsto f (𝓝[Ioo 0 1] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      simp [f, ne_of_gt hx.1]
    rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)] at hzero
    have hone : Tendsto f (𝓝[>] 0) (𝓝 1) := by
      simpa [ContinuousWithinAt, f, nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
        using hc
    exact one_ne_zero (tendsto_nhds_unique hone hzero)

end MathLibrary.Analysis

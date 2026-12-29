import MathLibrary.NumericalAnalysis.Quadrature.Filon.Error.Panel

/-! # The two source bounds for the composite Filon rule -/

open Complex Finset MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal

namespace MathLibrary.NumericalAnalysis.Quadrature.Filon

noncomputable section

/-- The exact maximum of the widths of a nonempty grid. -/
def meshWidth (nodes : ℕ → ℝ) (n : ℕ) (hn : 0 < n) : ℝ :=
  (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ (fun j => nodes (j + 1) - nodes j)

/-- The supremum of the absolute second derivative on the input interval. -/
def curvatureMax (second : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun t => |second t|) '' Set.Icc a b)

private theorem restrict_panel {f first second : ℝ → ℝ} {a b c d : ℝ}
    (sm : C2OnInterval f first second a b) (left : a ≤ c) (right : d ≤ b) :
    C2OnInterval f first second c d where
  continuous_f := sm.continuous_f.mono (Icc_subset_Icc left right)
  continuous_first := sm.continuous_first.mono (Icc_subset_Icc left right)
  continuous_second := sm.continuous_second.mono (Icc_subset_Icc left right)
  deriv_f := fun x hx => sm.deriv_f x ⟨left.trans_lt hx.1, hx.2.trans_le right⟩
  deriv_first := fun x hx => sm.deriv_first x ⟨left.trans_lt hx.1, hx.2.trans_le right⟩

/-- Math Workspace anchor: h-8fe2f2476cb529ec
Both composite estimates hold on any strictly ordered grid with the stated width bound. -/
theorem filon_error_bounds_of_mesh_bound {f first second : ℝ → ℝ} {nodes : ℕ → ℝ} {n : ℕ}
    (hn : 0 < n) (ordered : StrictMonoOn nodes (Set.Icc 0 n))
    (sm : C2OnInterval f first second (nodes 0) (nodes n)) {M h : ℝ}
    (curvature : ∀ t ∈ Set.Icc (nodes 0) (nodes n), |second t| ≤ M)
    (mesh : ∀ j < n, nodes (j + 1) - nodes j ≤ h) (ω : ℝ) :
    ‖oscillatoryIntegral f ω (nodes 0) (nodes n) - filonRule f ω nodes n‖ ≤
      M * (nodes n - nodes 0) * h ^ 2 / 12 ∧
      (ω ≠ 0 → ‖oscillatoryIntegral f ω (nodes 0) (nodes n) - filonRule f ω nodes n‖ ≤
        2 * M * (nodes n - nodes 0) / |ω| ^ 2) := by
  have mem_index (j : ℕ) (hj : j ≤ n) : j ∈ Set.Icc 0 n := ⟨Nat.zero_le _, hj⟩
  have panel_order (j : ℕ) (hj : j < n) : nodes j < nodes (j + 1) :=
    ordered (mem_index j hj.le) (mem_index _ (Nat.succ_le_of_lt hj)) (Nat.lt_succ_self j)
  have left (j : ℕ) (hj : j < n) : nodes 0 ≤ nodes j :=
    ordered.monotoneOn (mem_index 0 (Nat.zero_le _)) (mem_index j hj.le) (Nat.zero_le _)
  have right (j : ℕ) (hj : j < n) : nodes (j + 1) ≤ nodes n :=
    ordered.monotoneOn (mem_index _ (Nat.succ_le_of_lt hj)) (mem_index n le_rfl) (Nat.succ_le_of_lt hj)
  have panel_smooth (j : ℕ) (hj : j < n) : C2OnInterval f first second (nodes j) (nodes (j + 1)) :=
    restrict_panel sm (left j hj) (right j hj)
  have panel_curvature (j : ℕ) (hj : j < n) (x : ℝ) (hx : x ∈ Set.Icc (nodes j) (nodes (j + 1))) :
      |second x| ≤ M := curvature x (Icc_subset_Icc (left j hj) (right j hj) hx)
  have a_le_b : nodes 0 ≤ nodes n :=
    (ordered (mem_index 0 (Nat.zero_le _)) (mem_index n le_rfl) hn).le
  have M0 : 0 ≤ M := (abs_nonneg _).trans (curvature (nodes 0) (left_mem_Icc.mpr a_le_b))
  let E := fun j => oscillatoryIntegral f ω (nodes j) (nodes (j + 1)) -
    filonPanel f ω (nodes j) (nodes (j + 1))
  let d := fun j => nodes (j + 1) - nodes j
  have width_sum : ∑ j ∈ range n, d j = nodes n - nodes 0 := Finset.sum_range_sub nodes n
  have adjacent : ∑ j ∈ range n, oscillatoryIntegral f ω (nodes j) (nodes (j + 1)) =
      oscillatoryIntegral f ω (nodes 0) (nodes n) := by
    unfold oscillatoryIntegral
    exact sum_integral_adjacent_intervals (fun j hj =>
      oscillatory_integrable (panel_order j hj).le (panel_smooth j hj).continuous_f ω)
  have split : oscillatoryIntegral f ω (nodes 0) (nodes n) - filonRule f ω nodes n = ∑ j ∈ range n, E j := by
    simp only [E, filonRule, Finset.sum_sub_distrib, adjacent]
  rw [split]
  constructor
  · calc
      _ ≤ ∑ j ∈ range n, ‖E j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range n, (M * h ^ 2 / 12) * d j := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have dj : 0 ≤ d j := (sub_pos.mpr (panel_order j hj')).le
        have djh : d j ≤ h := mesh j hj'
        have square := pow_le_pow_left₀ dj djh 2
        have cube : d j ^ 3 ≤ d j * h ^ 2 := calc
          _ = d j * d j ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left square dj
        have local_error := filon_panel_low_error (panel_order j hj') (panel_smooth j hj')
          (panel_curvature j hj') ω
        have scaled := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cube M0) (by norm_num : (0 : ℝ) ≤ 12)
        exact local_error.trans (scaled.trans_eq (by ring))
      _ = _ := by rw [← Finset.mul_sum, width_sum]; ring
  · intro hω
    calc
      _ ≤ ∑ j ∈ range n, ‖E j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range n, (2 * M / |ω| ^ 2) * d j := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact (filon_panel_high_error (panel_order j hj') hω (panel_smooth j hj')
          (panel_curvature j hj')).trans_eq (by dsimp [d]; ring)
      _ = _ := by rw [← Finset.mul_sum, width_sum]; ring

/-- Math Workspace anchor: h-8fe2f2476cb529ec
The exact maxima in Theorem 15.3 give both errors for the textbook composite rule. -/
theorem filon_composite_error_bounds {f first second : ℝ → ℝ} {nodes : ℕ → ℝ} {n : ℕ}
    (hn : 0 < n) (ordered : StrictMonoOn nodes (Set.Icc 0 n))
    (sm : C2OnInterval f first second (nodes 0) (nodes n)) (ω : ℝ) :
    let M := curvatureMax second (nodes 0) (nodes n)
    let h := meshWidth nodes n hn
    ‖oscillatoryIntegral f ω (nodes 0) (nodes n) - filonRule f ω nodes n‖ ≤ M * (nodes n - nodes 0) * h ^ 2 / 12 ∧
      (ω ≠ 0 → ‖oscillatoryIntegral f ω (nodes 0) (nodes n) - filonRule f ω nodes n‖ ≤
        2 * M * (nodes n - nodes 0) / |ω| ^ 2) := by
  have compact : IsCompact ((fun t => |second t|) '' Set.Icc (nodes 0) (nodes n)) :=
    isCompact_Icc.image_of_continuousOn sm.continuous_second.abs
  have curvature (t : ℝ) (ht : t ∈ Set.Icc (nodes 0) (nodes n)) :
      |second t| ≤ curvatureMax second (nodes 0) (nodes n) :=
    le_csSup compact.bddAbove ⟨t, ht, rfl⟩
  have width (j : ℕ) (hj : j < n) : nodes (j + 1) - nodes j ≤ meshWidth nodes n hn :=
    Finset.le_sup' (f := fun k => nodes (k + 1) - nodes k) (Finset.mem_range.mpr hj)
  exact filon_error_bounds_of_mesh_bound hn ordered sm curvature width ω

private theorem quadratic_smooth {a b : ℝ} :
    C2OnInterval (fun x => x ^ 2) (fun x => 2 * x) (fun _ => 2) a b where
  continuous_f := (continuous_id.pow 2).continuousOn
  continuous_first := (continuous_const.mul continuous_id).continuousOn
  continuous_second := continuousOn_const
  deriv_f := fun x _ => by simpa using (hasDerivAt_id x).pow 2
  deriv_first := fun x _ => by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)

/-- Math Workspace anchor: h-db864a9b67644993
At positive panel counts, the low-frequency budget is sufficient exactly from 41 onward. -/
theorem quadratic_error_budget_minimum {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / (6 * (n : ℝ) ^ 2) ≤ 1 / 10000 ↔ 41 ≤ n := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have den : 0 < 6 * (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ den]
  constructor
  · intro bound
    by_contra! below
    have n_le : (n : ℝ) ≤ 40 := by exact_mod_cast (show n ≤ 40 by omega)
    have sq := pow_le_pow_left₀ np.le n_le 2
    nlinarith
  · intro bound
    have n_ge : (41 : ℝ) ≤ n := by exact_mod_cast bound
    have sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 41) n_ge 2
    nlinarith

/-- Math Workspace anchor: h-f631547756df59c7
The exact uniform-grid error estimates for the quadratic data in Exercise 15.3. -/
theorem quadratic_uniform_filon {n : ℕ} (hn : 0 < n) (ω : ℝ) :
    let nodes := fun j : ℕ => (j : ℝ) / (n : ℝ)
    ‖oscillatoryIntegral (fun x => x ^ 2) ω 0 1 - filonRule (fun x => x ^ 2) ω nodes n‖ ≤
      1 / (6 * (n : ℝ) ^ 2) ∧
    (200 ≤ |ω| → ‖oscillatoryIntegral (fun x => x ^ 2) ω 0 1 - filonRule (fun x => x ^ 2) ω nodes n‖ ≤
      1 / 10000) := by
  dsimp
  let nodes := fun j : ℕ => (j : ℝ) / (n : ℝ)
  have pn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have first : nodes 0 = 0 := by simp [nodes]
  have last : nodes n = 1 := by simp [nodes, pn.ne']
  have ordered : StrictMonoOn nodes (Set.Icc 0 n) := by
    intro j _ k _ hj
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hj) pn
  have mesh (j : ℕ) (_ : j < n) : nodes (j + 1) - nodes j ≤ 1 / (n : ℝ) := by
    dsimp [nodes]
    push_cast
    rw [← sub_div]
    ring_nf
    exact le_rfl
  have ⟨low, high⟩ := filon_error_bounds_of_mesh_bound (M := 2) hn ordered quadratic_smooth
    (fun _ _ => by norm_num) mesh ω
  rw [first, last] at low high
  change ‖oscillatoryIntegral (fun x => x ^ 2) ω 0 1 - filonRule (fun x => x ^ 2) ω nodes n‖ ≤ _ ∧ _
  constructor
  · refine low.trans_eq ?_
    field_simp
    ring
  · intro freq
    have ωpos : 0 < |ω| := (by norm_num : (0 : ℝ) < 200).trans_le freq
    have nonzero : ω ≠ 0 := abs_pos.mp ωpos
    refine (high nonzero).trans ?_
    have square := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) freq 2
    apply (div_le_iff₀ (pow_pos ωpos 2)).mpr
    nlinarith

/-- Math Workspace anchor: h-28f50cc27a14be0a
The true integral and the one-panel Filon value in Exercise 15.4. -/
theorem quadratic_one_panel_values :
    let ω := 2 * Real.pi
    let c := (ω : ℂ) * I
    let f := fun x : ℝ => x ^ 2
    oscillatoryIntegral f ω 0 1 = 1 / c - 2 / c ^ 2 ∧
      filonPanel f ω 0 1 = 1 / c := by
  let ω := 2 * Real.pi
  let c := (ω : ℂ) * I
  let f := fun x : ℝ => x ^ 2
  have ωpos : 0 < ω := by dsimp [ω]; positivity
  have cne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ωpos.ne') I_ne_zero
  have left : wave ω 0 = 1 := by simp [wave_eq_exp]
  have right : wave ω 1 = 1 := by simp [wave_eq_exp, ω, Complex.exp_two_pi_mul_I]
  have const_int : (∫ x in (0 : ℝ)..1, wave ω x) = 0 := by
    rw [integral_wave ωpos.ne', left, right, sub_self, zero_div]
  have linear_int : (∫ x in (0 : ℝ)..1, (x : ℂ) * wave ω x) = 1 / c := by
    have derivative (x : ℝ) (_ : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
      ofRealCLM.hasDerivAt
    have parts := integrate_wave_by_parts (ω := ω) (a := 0) (b := 1) (by norm_num) ωpos.ne'
      Complex.continuous_ofReal.continuousOn continuousOn_const derivative
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, left, right, mul_one, zero_mul, sub_zero,
      one_mul, const_int, c] using parts
  have parabola_integral : oscillatoryIntegral f ω 0 1 = 1 / c - 2 / c ^ 2 := by
    have derivative (x : ℝ) (_ : x ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ => (f t : ℂ)) ((2 : ℂ) * (x : ℂ)) x := by
      simpa [f] using ((hasDerivAt_id x).pow 2).ofReal_comp
    have continuous_f : Continuous (fun t : ℝ => (f t : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_id.pow 2)
    have parts := integrate_wave_by_parts (ω := ω) (a := 0) (b := 1) (by norm_num) ωpos.ne'
      continuous_f.continuousOn ((continuous_const.mul Complex.continuous_ofReal).continuousOn) derivative
    have moment : (∫ x in (0 : ℝ)..1, (2 : ℂ) * (x : ℂ) * wave ω x) = 2 * (1 / c) := by
      simp_rw [mul_assoc]
      exact (intervalIntegral.integral_const_mul (2 : ℂ) (fun x : ℝ => (x : ℂ) * wave ω x)).trans
        (congrArg (fun y : ℂ => 2 * y) linear_int)
    change (∫ x in (0 : ℝ)..1, (f x : ℂ) * wave ω x) = _
    simp only [Pi.mul_apply] at parts
    rw [parts, moment, left, right]
    change ((f 1 : ℂ) * 1 - (f 0 : ℂ) * 1 - 2 * (1 / c)) / c = _
    norm_num [f]
    field_simp
  have rule : filonPanel f ω 0 1 = 1 / c := by
    have line : secant f 0 1 = fun x : ℝ => x := by
      funext x
      have exact_line := secant_eq_affine_of_endpoints f (a := 0) (b := 1) (m := 1) (q := 0)
        (by norm_num) (by norm_num [f]) (by norm_num [f]) x
      simpa using exact_line
    rw [filonPanel, line]
    exact linear_int
  exact ⟨parabola_integral, rule⟩

/-- Math Workspace anchor: h-aed1e2fbbeaec0a0
The signed error is positive real, and its norm is exactly half the general high-frequency bound. -/
theorem quadratic_one_panel_error :
    let ω := 2 * Real.pi
    let f := fun x : ℝ => x ^ 2
    oscillatoryIntegral f ω 0 1 - filonPanel f ω 0 1 = Complex.ofReal (2 / ω ^ 2) ∧
      2 * ‖oscillatoryIntegral f ω 0 1 - filonPanel f ω 0 1‖ = 4 / |ω| ^ 2 := by
  let ω := 2 * Real.pi
  let c := (ω : ℂ) * I
  let f := fun x : ℝ => x ^ 2
  have ωpos : 0 < ω := by dsimp [ω]; positivity
  have ⟨parabola_integral, rule⟩ := quadratic_one_panel_values
  change oscillatoryIntegral f ω 0 1 = 1 / c - 2 / c ^ 2 at parabola_integral
  change filonPanel f ω 0 1 = 1 / c at rule
  have signed : oscillatoryIntegral f ω 0 1 - filonPanel f ω 0 1 = Complex.ofReal (2 / ω ^ 2) := by
    rw [parabola_integral, rule]
    have c2 : c ^ 2 = -((ω : ℂ) ^ 2) := by
      change ((ω : ℂ) * I) ^ 2 = _
      rw [mul_pow, pow_two I, Complex.I_mul_I, mul_neg_one]
    rw [c2, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  refine ⟨signed, ?_⟩
  rw [signed, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 / ω ^ 2),
    abs_of_pos ωpos]
  ring

end
end MathLibrary.NumericalAnalysis.Quadrature.Filon

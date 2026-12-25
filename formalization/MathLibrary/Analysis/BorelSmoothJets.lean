import MathLibrary.Analysis.SmoothFlatCutoff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Borel's theorem for one-dimensional smooth jets

Each Taylor monomial has its own cutoff radius. Shrinking the radius controls
all lower derivatives while leaving the monomial unchanged near zero.
-/

namespace MathLibrary.Analysis

open Filter Function Set
open scoped Topology

/-- The cutoff monomial used to realize the `n`-th derivative of value `a`. -/
noncomputable def borelJetTerm (a : ℝ) (n : ℕ) (ε : ℝ) (x : ℝ) : ℝ :=
  (a / (n.factorial : ℝ)) * x ^ n * smoothFlatCutoff (x / ε)

private theorem contDiff_borelJetTerm (a : ℝ) (n : ℕ) (ε : ℝ) {m : ℕ∞} :
    ContDiff ℝ m (borelJetTerm a n ε) := by
  have hArg : ContDiff ℝ m (fun x : ℝ => x / ε) := contDiff_id.div_const _
  exact (contDiff_const.mul (contDiff_id.pow n)).mul (smoothFlatCutoff_contDiff.comp hArg)

private theorem tsupport_borelJetTerm_subset (a : ℝ) (n : ℕ) {ε r : ℝ}
    (hε : 0 < ε) (hr : ε ≤ r) : tsupport (borelJetTerm a n ε) ⊆ Icc (-r) r := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hxOut
  have hxAbs : r < |x| := lt_of_not_ge (fun hxLe => hxOut (abs_le.mp hxLe))
  have hRatio : 1 ≤ |x / ε| := by
    rw [abs_div, abs_of_pos hε, le_div_iff₀ hε, one_mul]
    exact hr.trans hxAbs.le
  exact hx (by simp [borelJetTerm, (smoothFlatCutoff_eq_zero_iff _).mpr hRatio])

private theorem hasCompactSupport_borelJetTerm (a : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (borelJetTerm a n ε) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_borelJetTerm_subset a n hε le_rfl)

private theorem exists_iteratedDeriv_abs_bound {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t, |iteratedDeriv j f t| ≤ C := by
  have hCont : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).norm
  obtain ⟨x₀, hx₀⟩ := hCont.exists_forall_ge_of_hasCompactSupport ((hSupport.iteratedFDeriv j).norm)
  refine ⟨‖iteratedFDeriv ℝ j f x₀‖, norm_nonneg _, fun t => ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using hx₀ t

/-- Exact scaling of every derivative in the cutoff-monomial estimate. -/
theorem iteratedDeriv_borelJetTerm (a : ℝ) (n j : ℕ) {ε x : ℝ}
    (hε : 0 < ε) :
    iteratedDeriv j (borelJetTerm a n ε) x =
      (a / (n.factorial : ℝ)) * ε ^ ((n : ℤ) - j) *
        iteratedDeriv j (fun t : ℝ => t ^ n * smoothFlatCutoff t) (x / ε) := by
  let g : ℝ → ℝ := fun t => t ^ n * smoothFlatCutoff t
  have hg : ContDiff ℝ j g := (contDiff_id.pow n).mul smoothFlatCutoff_contDiff
  have hTerm : borelJetTerm a n ε = fun t => ((a / (n.factorial : ℝ)) * ε ^ n) * g (ε⁻¹ * t) := by
    funext t
    have hArg : ε⁻¹ * t = t / ε := by rw [div_eq_mul_inv, mul_comm]
    have hPower : ε ^ n * (ε⁻¹ * t) ^ n = t ^ n := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
    unfold borelJetTerm g
    rw [← hArg, ← hPower]
    ring
  have hPow : ε ^ n * (ε⁻¹) ^ j = ε ^ ((n : ℤ) - j) := by
    rw [zpow_natCast_sub_natCast₀ hε.ne', inv_pow, div_eq_mul_inv]
  rw [hTerm, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hg]
  change (a / (n.factorial : ℝ) * ε ^ n) * ((ε⁻¹) ^ j * iteratedDeriv j g (ε⁻¹ * x)) = _
  rw [← mul_assoc, mul_assoc (a / (n.factorial : ℝ)), hPow,
    show ε⁻¹ * x = x / ε from by rw [div_eq_mul_inv, mul_comm]]

/-- At or below the monomial degree, the scaling factor is a natural power. -/
theorem iteratedDeriv_borelJetTerm_of_le (a : ℝ) {n j : ℕ} (hj : j ≤ n) {ε x : ℝ}
    (hε : 0 < ε) :
    iteratedDeriv j (borelJetTerm a n ε) x =
      (a / (n.factorial : ℝ)) * ε ^ (n - j) *
        iteratedDeriv j (fun t : ℝ => t ^ n * smoothFlatCutoff t) (x / ε) := by
  rw [iteratedDeriv_borelJetTerm a n j hε, ← Int.ofNat_sub hj, zpow_natCast]

private theorem exists_borel_radius (a : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ε ≤ r ∧ ∀ j < n, ∀ x, |iteratedDeriv j (borelJetTerm a n ε) x| ≤ (1 / 2 : ℝ) ^ n := by
  let g : ℝ → ℝ := fun t => t ^ n * smoothFlatCutoff t
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := (contDiff_id.pow n).mul smoothFlatCutoff_contDiff
  have hgTerm : g = borelJetTerm (n.factorial : ℝ) n 1 := by
    have hFact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    funext t
    simp [g, borelJetTerm, hFact]
  have hSupp : HasCompactSupport g := hgTerm ▸ hasCompactSupport_borelJetTerm _ _ zero_lt_one
  choose B hB0 hB using fun j => exists_iteratedDeriv_abs_bound hg hSupp j
  let M := ∑ j ∈ Finset.range n, B j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => hB0 j
  let C := |a / (n.factorial : ℝ)| * M
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) hM
  let δ := (1 / 2 : ℝ) ^ n / (C + 1)
  have hDen : 0 < C + 1 := by linarith
  have hδ : 0 < δ := div_pos (pow_pos (by norm_num) _) hDen
  let ε := min r (min 1 δ)
  have hε : 0 < ε := lt_min hr (lt_min zero_lt_one hδ)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεδα : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hBudget : C * ε ≤ (1 / 2 : ℝ) ^ n := by
    calc
      _ ≤ (C + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_left hεδα hDen.le
      _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hDen.ne']
  refine ⟨ε, hε, min_le_left _ _, fun j hj x => ?_⟩
  have hBM : |iteratedDeriv j g (x / ε)| ≤ M :=
    (hB j _).trans (Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_range.mpr hj))
  have hPower : ε ^ (n - j) ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε1 (show 1 ≤ n - j by omega)
  rw [iteratedDeriv_borelJetTerm_of_le a hj.le hε, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε.le _)]
  calc
    _ ≤ |a / (n.factorial : ℝ)| * ε ^ (n - j) * M :=
      mul_le_mul_of_nonneg_left hBM (mul_nonneg (abs_nonneg _) (pow_nonneg hε.le _))
    _ = C * ε ^ (n - j) := by dsimp [C]; ring
    _ ≤ C * ε := mul_le_mul_of_nonneg_left hPower hC
    _ ≤ (1 / 2 : ℝ) ^ n := hBudget

/-- Near zero the cutoff is one, so this term contributes only to its
prescribed derivative order. -/
theorem iteratedDeriv_borelJetTerm_zero (a : ℝ) (n j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    iteratedDeriv j (borelJetTerm a n ε) 0 = if j = n then a else 0 := by
  have hEq : borelJetTerm a n ε =ᶠ[𝓝 0] fun t => (a / (n.factorial : ℝ)) * t ^ n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)] with t ht
    have ht' := Metric.mem_ball.mp ht
    rw [Real.dist_0_eq_abs] at ht'
    have hPlateau : |t / ε| ≤ (1 / 2 : ℝ) := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
      linarith
    simp [borelJetTerm, (smoothFlatCutoff_eq_one_iff _).mpr hPlateau]
  rw [hEq.iteratedDeriv_eq j, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  split_ifs
  · exact div_mul_cancel₀ a (by exact_mod_cast Nat.factorial_ne_zero n)
  · simp

/-- Every sequence of real numbers is the sequence of derivatives at zero of
a smooth compactly supported real function. Its topological support can be
contained in any prescribed neighborhood of zero. -/
theorem exists_borelSmoothJet (a : ℕ → ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ s ∧
      ∀ j, iteratedDeriv j F 0 = a j := by
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp hs
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hInterval : Icc (-r) r ⊆ s := by
    intro x hx
    apply hBall
    rw [Metric.mem_ball, Real.dist_0_eq_abs]
    exact (abs_le.mpr hx).trans_lt (half_lt_self hR)
  choose ε hε hRadius hLow using fun n => exists_borel_radius (a n) n hr
  let f (n : ℕ) : ℝ → ℝ := borelJetTerm (a n) n (ε n)
  let F (t : ℝ) : ℝ := ∑' n, f n t
  have hSmooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n) := contDiff_borelJetTerm _ _ _
  have hSupport (n : ℕ) : HasCompactSupport (f n) := hasCompactSupport_borelJetTerm _ _ (hε n)
  choose C _ hC using fun j n => exists_iteratedDeriv_abs_bound (hSmooth n) (hSupport n) j
  let v (j n : ℕ) : ℝ := if j < n then (1 / 2 : ℝ) ^ n else C j n
  have hGeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hSummable (j : ℕ) : Summable (v j) := by
    refine hGeo.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    change ∀ᶠ n in atTop, (1 / 2 : ℝ) ^ n = v j n
    rw [eventually_atTop]
    exact ⟨j + 1, fun n hn => by simp only [v, if_pos (by omega : j < n)]⟩
  have hBound (j n : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ j (f n) x‖ ≤ v j n := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    by_cases hj : j < n
    · simpa only [v, if_pos hj] using hLow n j hj x
    · simpa only [v, if_neg hj] using hC j n x
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_tsum hSmooth (fun j _ => hSummable j) (fun j n t _ => hBound j n t)
  have hFSupport : tsupport F ⊆ Icc (-r) r := by
    refine closure_minimal ?_ isClosed_Icc
    intro x hx
    by_contra hxOut
    have hZero (n : ℕ) : f n x = 0 := by
      by_contra hn
      exact hxOut (tsupport_borelJetTerm_subset (a n) n (hε n) (hRadius n) (subset_closure hn))
    exact hx (by simp only [F, hZero, tsum_zero])
  refine ⟨F, hF, isCompact_Icc.of_isClosed_subset isClosed_closure hFSupport, hFSupport.trans hInterval, ?_⟩
  intro j
  have hIterated (x : ℝ) : iteratedDeriv j F x = ∑' n, iteratedDeriv j (f n) x := by
    have hFDeriv := iteratedFDeriv_tsum_apply hSmooth (fun i _ => hSummable i)
      (fun i n t _ => hBound i n t) (k := j) (show (j : ℕ∞) ≤ ⊤ from le_top) x
    simp only [iteratedDeriv_eq_equiv_comp, comp_apply, F, hFDeriv]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm.toContinuousLinearEquiv.map_tsum
  rw [hIterated 0]
  calc
    _ = ∑' n, if j = n then a n else 0 :=
      tsum_congr fun n => iteratedDeriv_borelJetTerm_zero (a n) n j (hε n)
    _ = a j := by rw [tsum_eq_single j (fun n hne => if_neg hne.symm), if_pos rfl]

end MathLibrary.Analysis

import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.Parameters.StepAndSymmetry
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The truncation tail for the infinite trapezoidal rule -/

open Filter MeasureTheory Set intervalIntegral
open scoped Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

noncomputable section

/-- The positive double-exponential envelope on the right half-axis. -/
def doubleExponentialTail (B s : ℝ) : ℝ := Real.exp (-B * Real.exp s)

private theorem envelope_antitone {B : ℝ} (hb : 0 ≤ B) : Antitone (doubleExponentialTail B) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr h) (neg_nonpos.mpr hb))

/-- Math Workspace anchor: h-7a0b921eca2a6487
The exact change of variable and upper bound for the real tail integral in the source. -/
theorem double_exponential_tail_integral {B : ℝ} (hb : 0 < B) (L : ℝ) :
    IntegrableOn (doubleExponentialTail B) (Ioi L) ∧
      (∫ s in Ioi L, doubleExponentialTail B s) = (∫ u in Ioi (B * Real.exp L), Real.exp (-u) / u) ∧
      (∫ s in Ioi L, doubleExponentialTail B s) ≤ Real.exp (-(B * Real.exp L)) / (B * Real.exp L) := by
  let U := B * Real.exp L
  let changeOfVariable := fun s : ℝ => B * Real.exp s
  let kernel := fun u : ℝ => Real.exp (-u) / u
  have Upos : 0 < U := by dsimp [U]; positivity
  have image : changeOfVariable '' Ioi L = Ioi U := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hx) hb
    · intro u hu
      have h'u : U < u := hu
      have divided : Real.exp L < u / B := (lt_div_iff₀ hb).mpr (by simpa [U, mul_comm] using h'u)
      have upos : 0 < u / B := (Real.exp_pos L).trans divided
      refine ⟨Real.log (u / B), (Real.lt_log_iff_exp_lt upos).mpr divided, ?_⟩
      dsimp [changeOfVariable]
      rw [Real.exp_log upos, mul_comm, div_mul_cancel₀ _ hb.ne']
  have monotone : MonotoneOn changeOfVariable (Ioi L) :=
    fun _ _ _ _ ordered => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ordered) hb.le
  have derivative : ∀ x ∈ Ioi L, HasDerivWithinAt changeOfVariable (B * Real.exp x) (Ioi L) x :=
    fun x _ => ((Real.hasDerivAt_exp x).const_mul B).hasDerivWithinAt
  have pointwise (x : ℝ) : (B * Real.exp x) • kernel (changeOfVariable x) = doubleExponentialTail B x := by
    have nonzero : B * Real.exp x ≠ 0 := mul_ne_zero hb.ne' (Real.exp_pos x).ne'
    simp only [kernel, changeOfVariable, smul_eq_mul, doubleExponentialTail]
    field_simp [nonzero]
  have dominates : IntegrableOn (fun u : ℝ => Real.exp (-u) / U) (Ioi U) :=
    (integrableOn_exp_neg_Ioi U).div_const U
  have kernel_measurable : Measurable kernel := by unfold kernel; fun_prop
  have kernel_bound {u : ℝ} (hu : u ∈ Ioi U) : ‖kernel u‖ ≤ Real.exp (-u) / U := by
    have upos : 0 < u := Upos.trans hu
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) upos)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le Upos (le_of_lt hu)
  have kernel_int : IntegrableOn kernel (Ioi U) := dominates.mono' kernel_measurable.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hu => kernel_bound hu))
  have int_envelope : IntegrableOn (doubleExponentialTail B) (Ioi L) := by
    have h := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi derivative monotone kernel).mp (image ▸ kernel_int)
    convert h using 1
    exact funext fun x => (pointwise x).symm
  have substitute := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi derivative monotone kernel
  rw [image] at substitute
  simp_rw [pointwise] at substitute
  refine ⟨int_envelope, substitute.symm, ?_⟩
  change (∫ s in Ioi L, doubleExponentialTail B s) ≤ Real.exp (-U) / U
  rw [← substitute]
  calc
    _ ≤ ∫ u in Ioi U, Real.exp (-u) / U :=
      setIntegral_mono_on kernel_int dominates measurableSet_Ioi
        (fun u hu => (show kernel u ≤ ‖kernel u‖ from by rw [Real.norm_eq_abs]; exact le_abs_self _).trans (kernel_bound hu))
    _ = _ := by rw [MeasureTheory.integral_div, integral_exp_neg_Ioi]

/-- Math Workspace anchor: h-7a0b921eca2a6487
Each positive half-grid tail is summable and is bounded by the matching tail integral. -/
theorem double_exponential_tail_sum {B h : ℝ} (hb : 0 < B) (hh : 0 < h) (N : ℕ) :
    Summable (fun n : ℕ => doubleExponentialTail B ((N + (n + 1 : ℕ) : ℝ) * h)) ∧
      h * (∑' n : ℕ, doubleExponentialTail B ((N + (n + 1 : ℕ) : ℝ) * h)) ≤
        Real.exp (-(B * Real.exp ((N : ℝ) * h))) / (B * Real.exp ((N : ℝ) * h)) := by
  let a := fun n : ℕ => doubleExponentialTail B ((N + (n + 1 : ℕ) : ℝ) * h)
  let J := ∫ s in Ioi ((N : ℝ) * h), doubleExponentialTail B s
  obtain ⟨h_integrable, _, bound⟩ := double_exponential_tail_integral hb ((N : ℝ) * h)
  have a_pos (n : ℕ) : 0 ≤ a n := (Real.exp_pos _).le
  have finite_bound (m : ℕ) : ∑ n ∈ Finset.range m, a n ≤ J / h := by
    apply (le_div_iff₀ hh).mpr
    rw [mul_comm (∑ n ∈ Finset.range m, a n)]
    have decreasing : Antitone (fun t : ℝ => doubleExponentialTail B (t * h)) :=
      fun _ _ hxy => envelope_antitone hb.le (mul_le_mul_of_nonneg_right hxy hh.le)
    have sum_le := AntitoneOn.sum_le_integral (x₀ := (N : ℝ)) (a := m) (decreasing.antitoneOn _)
    have scaled := mul_le_mul_of_nonneg_left sum_le hh.le
    have subst :
        h * (∫ t in (N : ℝ)..(N : ℝ) + (m : ℝ), doubleExponentialTail B (t * h)) =
          ∫ s in ((N : ℝ) * h)..((N : ℝ) + (m : ℝ)) * h, doubleExponentialTail B s :=
      intervalIntegral.smul_integral_comp_mul_right (doubleExponentialTail B) h
    rw [subst] at scaled
    refine scaled.trans ?_
    rw [intervalIntegral.integral_of_le (by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg m)) hh.le)]
    exact setIntegral_mono_set h_integrable (Eventually.of_forall (fun _ => (Real.exp_pos _).le))
      (Eventually.of_forall fun _ hx => hx.1)
  have total := summable_of_sum_range_le a_pos finite_bound
  have total_bound := total.tsum_le_of_sum_range_le finite_bound
  have product := (le_div_iff₀ hh).mp total_bound
  rw [mul_comm] at product
  exact ⟨total, product.trans bound⟩

/-- The full trapezoidal sum prior to truncating the integer index. -/
def infiniteSum (g : ℝ → ℂ) (h : ℝ) : ℂ := h • ∑' j : ℤ, g ((j : ℝ) * h)

private def outsideIndex (N : ℕ) (side : ℕ ⊕ ℕ) : ℤ :=
  side.elim (fun n : ℕ => (N : ℤ) + (n : ℤ) + 1) (fun n : ℕ => -((N : ℤ) + (n : ℤ) + 1))

private def outsideEquiv (N : ℕ) : (ℕ ⊕ ℕ) ≃ {i : ℤ // i ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)} :=
  Equiv.ofBijective
    (fun side => ⟨outsideIndex N side, by cases side <;> simp only [outsideIndex, Sum.elim_inl, Sum.elim_inr,
      Finset.mem_Icc] <;> omega⟩)
    ⟨by
      intro x y same
      have hin := congrArg Subtype.val same
      cases x <;> cases y <;> simp only [outsideIndex, Sum.elim_inl, Sum.elim_inr] at hin <;> congr <;> omega,
     by
      rintro ⟨k, hk⟩
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with left | right
      · refine ⟨Sum.inr (-k - N - 1).toNat, Subtype.ext ?_⟩
        simp only [outsideIndex, Sum.elim_inr]
        omega
      · refine ⟨Sum.inl (k - N - 1).toNat, Subtype.ext ?_⟩
        simp only [outsideIndex, Sum.elim_inl]
        omega⟩

set_option maxHeartbeats 450000 in
/-- Math Workspace anchor: h-7a0b921eca2a6487
All omitted nodes are bounded in absolute value by the precise second term in (14.3). -/
theorem infinite_trapezoid_tail {g : ℝ → ℂ} {A B h : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hh : 0 < h)
    (absolute : Summable (fun j : ℤ => ‖g ((j : ℝ) * h)‖))
    (bound : ∀ t : ℝ, ‖g t‖ ≤ A * Real.exp (-B * Real.exp |t|)) (N : ℕ) :
    ‖infiniteSum g h - truncatedSum g h N‖ ≤ tailBound A B h N := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let seq := fun j : ℤ => g ((j : ℝ) * h)
  let side := fun n : ℕ => doubleExponentialTail B (((N : ℝ) + ((n + 1 : ℕ) : ℝ)) * h)
  have comp_summable : Summable (fun j : {j : ℤ // j ∉ S} => ‖seq j.val‖) :=
    absolute.comp_injective Subtype.val_injective
  have p (n : ℕ) :
      ‖seq ((outsideEquiv N (Sum.inl n)).val)‖ ≤ A * side n := by
    have nonneg : 0 ≤ ((N : ℝ) + (n : ℝ) + 1) * h := by positivity
    simpa only [outsideEquiv, outsideIndex, Equiv.ofBijective_apply, Sum.elim_inl, seq, side, doubleExponentialTail,
      Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one, ← add_assoc, abs_of_nonneg nonneg]
      using bound (((N : ℝ) + (n : ℝ) + 1) * h)
  have m (n : ℕ) :
      ‖seq ((outsideEquiv N (Sum.inr n)).val)‖ ≤ A * side n := by
    have nonneg : 0 ≤ ((N : ℝ) + (n : ℝ) + 1) * h := by positivity
    simpa only [outsideEquiv, outsideIndex, Equiv.ofBijective_apply, Sum.elim_inr, seq, side, doubleExponentialTail,
      Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one, ← add_assoc,
      neg_mul, abs_neg, abs_of_nonneg nonneg] using bound (-(((N : ℝ) + (n : ℝ) + 1) * h))
  obtain ⟨side_sum, side_bound⟩ := double_exponential_tail_sum hb hh N
  have side_scaled : Summable (fun n : ℕ => A * side n) := side_sum.mul_left _
  have on_sum : Summable (fun i : ℕ ⊕ ℕ => ‖seq ((outsideEquiv N i).val)‖) :=
    comp_summable.comp_injective (outsideEquiv N).injective
  have add_parts := Summable.tsum_sum (on_sum.comp_injective Sum.inl_injective)
    (on_sum.comp_injective Sum.inr_injective)
  have majorized :
      (∑' j : {j : ℤ // j ∉ S}, ‖seq j.val‖) ≤ 2 * A * (∑' n : ℕ, side n) := by
    rw [← (outsideEquiv N).tsum_eq (fun j => ‖seq j.val‖), add_parts]
    have h₁ := (on_sum.comp_injective Sum.inl_injective).tsum_le_tsum p side_scaled
    have h₂ := (on_sum.comp_injective Sum.inr_injective).tsum_le_tsum m side_scaled
    rw [tsum_mul_left] at h₁ h₂
    linarith
  have split := absolute.of_norm.sum_add_tsum_subtype_compl S
  have difference :
      infiniteSum g h - truncatedSum g h N = h • ∑' j : {j : ℤ // j ∉ S}, seq j.val := by
    change h • (∑' j : ℤ, seq j) - h • (∑ j ∈ S, seq j) = _
    rw [← split]
    simp only [Complex.real_smul, mul_add]
    change (h : ℂ) * (∑ j ∈ S, seq j) + (h : ℂ) * (∑' j : {j : ℤ // j ∉ S}, seq j.val) -
      (h : ℂ) * (∑ j ∈ S, seq j) = _
    abel
  rw [difference, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ ≤ h * (∑' j : {j : ℤ // j ∉ S}, ‖seq j.val‖) :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm comp_summable) hh.le
    _ ≤ h * (2 * A * (∑' n : ℕ, side n)) := mul_le_mul_of_nonneg_left majorized hh.le
    _ = 2 * A * (h * (∑' n : ℕ, side n)) := by ring
    _ ≤ _ := by
      have hbound := mul_le_mul_of_nonneg_left side_bound (show 0 ≤ 2 * A by positivity)
      convert hbound using 1
      unfold tailBound
      ring

end
end MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

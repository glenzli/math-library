import MathLibrary.ComplexAnalysis.Chapter8Residue
import MathLibrary.ComplexAnalysis.Chapter6Counterexamples

/-! # The two exponential residues in Exercise 8.1 -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped ENNReal NNReal Topology

noncomputable def expInverseShift (z : ℂ) : ℂ :=
  (Complex.exp (1 / z) - 1) / z

noncomputable def expInverseLaurentCoefficients : ℤ → ℂ
  | Int.ofNat 0 => 1
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc n => ((n + 1).factorial : ℂ)⁻¹

noncomputable def expInverseShiftLaurentCoefficients : ℤ → ℂ
  | Int.ofNat _ => 0
  | Int.negSucc 0 => 0
  | Int.negSucc (n + 1) => ((n + 1).factorial : ℂ)⁻¹

/-- The exponential series after substituting the reciprocal. -/
theorem expInverse_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (-(n : ℤ)) / (n.factorial : ℂ)) (Complex.exp (1 / z)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp z⁻¹
  rw [← Complex.exp_eq_exp_ℂ] at h
  simpa only [one_div, zpow_neg, zpow_natCast, inv_pow] using h

private theorem expInverse_tail_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (-((n + 1 : ℕ) : ℤ)) / ((n + 1).factorial : ℂ))
      (Complex.exp (1 / z) - 1) := by
  refine (hasSum_nat_add_iff (f := fun n : ℕ => z ^ (-(n : ℤ)) / (n.factorial : ℂ)) 1).mpr ?_
  simpa [Finset.sum_range_one] using expInverse_hasSum z

/-- The constant term is removed before dividing by `z`, so the first exponent is `-2`. -/
theorem expInverseShift_hasSum {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℕ => z ^ (-(n : ℤ) - 2) / ((n + 1).factorial : ℂ)) (expInverseShift z) := by
  unfold expInverseShift
  rw [div_eq_mul_inv]
  refine ((expInverse_tail_hasSum z).mul_right z⁻¹).congr_fun fun n => ?_
  rw [show -(n : ℤ) - 2 = -((n + 1 : ℕ) : ℤ) + (-1 : ℤ) by omega,
    zpow_add₀ hz, zpow_neg_one, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem expInverse_laurent {R : ℝ≥0∞} :
    LaurentRepresents (fun z : ℂ => Complex.exp (1 / z)) 0
      (centeredAnnulus 0 0 R) expInverseLaurentCoefficients := by
  intro z _
  have hp₀ := hasSum_single (f := fun k : ℕ => laurentTerm 0 expInverseLaurentCoefficients z k) 0
    (fun k hk => by
      cases k with
      | zero => contradiction
      | succ j =>
        change 0 * (z - 0) ^ (Nat.succ j : ℤ) = 0
        exact zero_mul _)
  have hp : HasSum (fun k : ℕ => laurentTerm 0 expInverseLaurentCoefficients z k) 1 := by
    simpa [laurentTerm, expInverseLaurentCoefficients] using hp₀
  have hn : HasSum (fun k : ℕ => laurentTerm 0 expInverseLaurentCoefficients z (Int.negSucc k))
      (Complex.exp (1 / z) - 1) := by
    refine (expInverse_tail_hasSum z).congr_fun fun k => ?_
    change ((k + 1).factorial : ℂ)⁻¹ * (z - 0) ^ (Int.negSucc k) =
      z ^ (-((k + 1 : ℕ) : ℤ)) / ((k + 1).factorial : ℂ)
    rw [sub_zero, show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega, div_eq_inv_mul]
  have hc := hp.of_nat_of_neg_add_one hn
  rw [add_comm 1, sub_add_cancel] at hc
  exact LaurentSumsAt.of_hasSum hc

theorem expInverseShift_laurent {R : ℝ≥0∞} :
    LaurentRepresents expInverseShift 0 (centeredAnnulus 0 0 R) expInverseShiftLaurentCoefficients := by
  intro z hz
  have hz₀ : z ≠ 0 := by
    have h : 0 < ‖z‖ := by simpa using (mem_centeredAnnulus.mp hz).1
    exact norm_pos_iff.mp h
  let u (k : ℕ) := laurentTerm 0 expInverseShiftLaurentCoefficients z (Int.negSucc k)
  have hs : HasSum (fun k : ℕ => u (k + 1)) (expInverseShift z) := by
    refine (expInverseShift_hasSum hz₀).congr_fun fun n => ?_
    change ((n + 1).factorial : ℂ)⁻¹ * (z - 0) ^ (Int.negSucc (n + 1)) =
      z ^ (-(n : ℤ) - 2) / ((n + 1).factorial : ℂ)
    rw [sub_zero, show Int.negSucc (n + 1) = -(n : ℤ) - 2 by omega, div_eq_inv_mul]
  have hn : HasSum (fun k : ℕ => laurentTerm 0 expInverseShiftLaurentCoefficients z (Int.negSucc k))
      (expInverseShift z) := by
    simpa [Finset.sum_range_one, u, laurentTerm, expInverseShiftLaurentCoefficients] using hs.sum_range_add
  have hp : HasSum (fun k : ℕ => laurentTerm 0 expInverseShiftLaurentCoefficients z k) 0 := by
    have he (k : ℕ) : expInverseShiftLaurentCoefficients k = 0 := by cases k <;> rfl
    simp [laurentTerm, he]
  have hc := hp.of_nat_of_neg_add_one hn
  rw [zero_add] at hc
  exact LaurentSumsAt.of_hasSum hc

/-- Math Workspace anchor: h-fd1aa69e9ec5f708
On any closed subannulus away from zero, the two displayed exponential series converge
uniformly. The majorant comes from the reciprocal of the inner radius. -/
theorem expInverse_series_uniformlyOn_closedAnnulus {s t : ℝ} (hs : 0 < s) :
    TendstoUniformlyOn
      (fun N z => ∑ n ∈ Finset.range N, z ^ (-(n : ℤ)) / (n.factorial : ℂ))
      (fun z : ℂ => Complex.exp (1 / z)) atTop (closedBall 0 t \ ball 0 s) ∧
    TendstoUniformlyOn
      (fun N z => ∑ n ∈ Finset.range N, z ^ (-(n : ℤ) - 2) / ((n + 1).factorial : ℂ))
      expInverseShift atTop (closedBall 0 t \ ball 0 s) := by
  let M := s⁻¹
  have hnorm (z : ℂ) (hz : z ∈ closedBall 0 t \ ball 0 s) : s ≤ ‖z‖ :=
    not_lt.mp fun h => hz.2 (mem_ball_iff_norm.mpr (by simpa using h))
  have hbound (z : ℂ) (hz : z ∈ closedBall 0 t \ ball 0 s) : ‖z⁻¹‖ ≤ M := by
    rw [norm_inv]
    exact inv_anti₀ hs (hnorm z hz)
  have hg : Summable (fun n : ℕ => M ^ (n + 2) / ((n + 1).factorial : ℝ)) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => M ^ n / (n.factorial : ℝ)) 1).2
      (Real.summable_pow_div_factorial M)
    refine (h.mul_right M).congr fun n => ?_
    rw [pow_succ]
    ring
  constructor
  · refine (tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial M) ?_).congr_right ?_
    · intro n z hz
      rw [zpow_neg, zpow_natCast, ← inv_pow, norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound z hz) _) (Nat.cast_nonneg _)
    · intro z _
      exact (expInverse_hasSum z).tsum_eq
  · refine (tendstoUniformlyOn_tsum_nat hg ?_).congr_right ?_
    · intro n z hz
      rw [show -(n : ℤ) - 2 = -((n + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
        ← inv_pow, norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound z hz) _) (Nat.cast_nonneg _)
    · intro z hz
      exact (expInverseShift_hasSum (norm_pos_iff.mp (hs.trans_le (hnorm z hz)))).tsum_eq

/-- The first series has all its negative coefficients nonzero. For the second this holds
from exponent `-2` downwards. -/
theorem expInverseLaurent_negative_coefficients (n : ℕ) :
    expInverseLaurentCoefficients (Int.negSucc n) ≠ 0 ∧
    expInverseShiftLaurentCoefficients (Int.negSucc (n + 1)) ≠ 0 := by
  have h : ((n + 1).factorial : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact ⟨h, h⟩

theorem expInverseShift_essential {R : ℝ≥0} (hR : 0 < R) :
    EssentialInDisk expInverseShift 0 R := by
  have hR' := NNReal.coe_pos.mpr hR
  have hd := (expReciprocal_essential hR').2.1
  have hc : LaurentRepresents expInverseShift 0 (centeredAnnulus 0 0 (R : ℝ≥0∞))
      expInverseShiftLaurentCoefficients := expInverseShift_laurent
  refine ⟨hR', (hd.sub_const 1).div differentiableOn_id (fun _ hz => hz.2), ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have he := (holomorphicExtensionInDisk_iff_eventuallyEq hR').mp hg
    exact (expInverseLaurent_negative_coefficients 0).2
      ((laurent_removable_iff (ENNReal.coe_pos.mpr hR) hc).mp ⟨g, he⟩ (Int.negSucc (0 + 1)) (by decide))
  · rintro ⟨m, hm⟩
    have hlow := ((laurent_poleOrderInDisk_iff hR hc hm.1).mp hm).2
    exact (expInverseLaurent_negative_coefficients m).2 (hlow _ (by omega))

theorem expInverse_residues :
    complexResidue (fun z : ℂ => Complex.exp (1 / z)) 0 = 1 ∧
    complexResidue expInverseShift 0 = 0 := by
  have hf := complexResidue_eq_laurentCoefficient
    (by simp : (0 : ℝ≥0∞) < ∞) (expInverse_laurent (R := ∞))
  have hg := complexResidue_eq_laurentCoefficient
    (by simp : (0 : ℝ≥0∞) < ∞) (expInverseShift_laurent (R := ∞))
  refine ⟨hf.trans ?_, hg.trans rfl⟩
  change ((1 : ℕ).factorial : ℂ)⁻¹ = 1
  simp

/-- Math Workspace anchor: h-fd1aa69e9ec5f708
Both singularities are essential, and the positively oriented circle integrals are `2 * π * I`
and zero, respectively. -/
theorem expInverse_essential_and_circleIntegrals {r : ℝ≥0} (hr : 0 < r) :
    (∀ R : ℝ≥0, 0 < R →
      EssentialInDisk (fun z : ℂ => Complex.exp (1 / z)) 0 R ∧
        EssentialInDisk expInverseShift 0 R) ∧
    (∮ z in C(0, (r : ℝ)), Complex.exp (1 / z)) = (2 * π * I : ℂ) ∧
    (∮ z in C(0, (r : ℝ)), expInverseShift z) = 0 := by
  have hall (R : ℝ≥0) (hR : 0 < R) :
      EssentialInDisk (fun z : ℂ => Complex.exp (1 / z)) 0 R ∧ EssentialInDisk expInverseShift 0 R :=
    ⟨expReciprocal_essential (NNReal.coe_pos.mpr hR), expInverseShift_essential hR⟩
  have hr' : r < r + 1 := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨hf, hg⟩ := hall (r + 1) (hr.trans hr')
  refine ⟨hall, ?_, ?_⟩
  · rw [circleIntegral_puncturedDisk_eq_residue hr hr' hf.2.1, expInverse_residues.1, smul_eq_mul, mul_one]
  · rw [circleIntegral_puncturedDisk_eq_residue hr hr' hg.2.1, expInverse_residues.2, smul_zero]

end MathLibrary.ComplexAnalysis

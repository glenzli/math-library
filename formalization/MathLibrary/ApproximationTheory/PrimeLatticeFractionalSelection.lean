import MathLibrary.ApproximationTheory.PrimeLatticeFractionalMean

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalSelection
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMean
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
noncomputable section

/-- Math Workspace anchor: h-1ee7840c38542594 -/
theorem l_frac_exists_below_mean {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    (s : Fin d → ℝ) (lam : ℝ) :
    ∃ z : lPrimeGenerator p d,(lPrimeDetError s z)^(2*lam)≤
      lFracMoment (p:=p) hd s lam := by
  letI : Nonempty (lPrimeGenerator p d) := l_prime_generator_nonempty hd
  letI := l_prime_generator_probability (p:=p) hd
  have hne : (Finset.univ : Finset (lPrimeGenerator p d)).Nonempty :=
    Finset.univ_nonempty
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ
    (fun u : lPrimeGenerator p d=>(lPrimeDetError s u)^(2*lam)) hne
  refine ⟨z,?_⟩
  have H := integral_mono (μ:=lPrimeGeneratorLaw (p:=p) hd)
    (integrable_const ((lPrimeDetError s z)^(2*lam)))
    (l_frac_moment_integrable (p:=p) hd s lam).1
    (fun u=>hz u (Finset.mem_univ u))
  rw [integral_const,probReal_univ,one_smul] at H
  exact H

/-- Math Workspace anchor: h-1ee7840c38542594 -/
theorem l_prime_det_error_nonneg {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (z : lPrimeGenerator p d) :
    0≤lPrimeDetError s z := by
  unfold lPrimeDetError
  rw [(l_det_exact_square hd hs hp.out.pos (lPrimeLift z.val) 0).1]
  exact Real.sqrt_nonneg _

/-- Math Workspace anchor: h-1ee7840c38542594 -/
theorem l_frac_threshold_eq {d p : ℕ} (s : Fin d → ℝ) (lam : ℝ) :
    (2*lFracS s lam*(p:ℝ)⁻¹)^((2*lam)⁻¹)=
      (2*lFracS s lam)^(1/(2*lam))*(p:ℝ)^(-(1/(2*lam))) := by
  simp only [one_div]
  have hS : 0≤2*lFracS s lam := mul_nonneg (by norm_num) (l_frac_S_nonneg s lam)
  have hp : 0≤(p:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  rw [Real.mul_rpow hS hp,Real.rpow_neg_eq_inv_rpow]

/-- Math Workspace anchor: h-1ee7840c38542594 -/
theorem l_frac_exists_fixed_generator {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ}
    (hl : 1/(2*lPrimeMinSmooth hd s)<lam) (h1 : lam≤1) :
    ∃ z : lPrimeGenerator p d,
      (lPrimeDetError s z)^(2*lam)≤lFracMoment (p:=p) hd s lam ∧
      lPrimeDetError s z≤(2*lFracS s lam)^(1/(2*lam))*(p:ℝ)^(-(1/(2*lam))) := by
  obtain ⟨z,hz⟩ := l_frac_exists_below_mean (p:=p) hd s lam
  refine ⟨z,hz,?_⟩
  have he := hz.trans (l_frac_expected_le (p:=p) hd hs hl h1)
  have h2 : 0<2*lam := mul_pos (by norm_num) (l_frac_smooth_pos hd hs hl).1
  have hc : 0≤2*lFracS s lam*(p:ℝ)⁻¹ := mul_nonneg
    (mul_nonneg (by norm_num) (l_frac_S_nonneg s lam))
    (inv_nonneg.mpr (Nat.cast_nonneg p))
  have H := (Real.le_rpow_inv_iff_of_pos (l_prime_det_error_nonneg hd hs z) hc h2).2 he
  exact H.trans_eq (l_frac_threshold_eq (p:=p) s lam)

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalSelection

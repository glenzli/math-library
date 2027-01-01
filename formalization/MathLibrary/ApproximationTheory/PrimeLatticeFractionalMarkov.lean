import MathLibrary.ApproximationTheory.PrimeLatticeFractionalRate

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalMarkov
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMean
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalSelection
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
noncomputable section

/-- Math Workspace anchor: h-26bf4d599fb5960e -/
theorem l_frac_S_pos {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    0<lFracS s lam := by
  let i : Fin d := ⟨0,hd⟩
  let k : {k : lFrequency d // k≠0} :=
    ⟨Pi.single i (1:ℤ),l_prime_axis_nonzero i (by norm_num)⟩
  unfold lFracS
  exact (l_frac_S_summable hd hs hl).tsum_pos
    (fun j=>Real.rpow_nonneg (l_weight_pos s j.val).le _) k
    (Real.rpow_pos_of_pos (l_weight_pos s k.val) _)

/-- Math Workspace anchor: h-26bf4d599fb5960e -/
def lFracTailThreshold {d : ℕ} (p : ℕ) (s : Fin d → ℝ) (lam eta : ℝ) : ℝ :=
  (2*lFracS s lam/(eta*(p:ℝ)))^(1/(2*lam))

/-- Math Workspace anchor: h-26bf4d599fb5960e -/
def lFracBadEvent {d p : ℕ} (s : Fin d → ℝ) (lam eta : ℝ) :
    Set (lPrimeGenerator p d) :=
  {z | lFracTailThreshold p s lam eta < lPrimeDetError s z}

/-- Math Workspace anchor: h-26bf4d599fb5960e -/
theorem l_frac_bad_event_measurable {d p : ℕ} (s : Fin d → ℝ) (lam eta : ℝ) :
    MeasurableSet (lFracBadEvent (p:=p) s lam eta) := by
  trivial

/-- Math Workspace anchor: h-26bf4d599fb5960e -/
theorem l_frac_markov_any_positive {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ}
    (hl : 1/(2*lPrimeMinSmooth hd s)<lam) (h1 : lam≤1)
    {eta : ℝ} (he : 0<eta) :
    (lPrimeGeneratorLaw (p:=p) hd).real (lFracBadEvent s lam eta)≤eta := by
  letI := l_prime_generator_probability (p:=p) hd
  let T := 2*lFracS s lam/(eta*(p:ℝ))
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp.out.pos
  have hT : 0<T := div_pos (mul_pos (by norm_num) (l_frac_S_pos hd hs hl)) (mul_pos he hp0)
  have hl2 : 0<2*lam := mul_pos (by norm_num) (l_frac_smooth_pos hd hs hl).1
  let f := fun z : lPrimeGenerator p d=>(lPrimeDetError s z)^(2*lam)
  have hf : Integrable f (lPrimeGeneratorLaw hd) := (l_frac_moment_integrable (p:=p) hd s lam).1
  have hn : 0≤ᵐ[lPrimeGeneratorLaw (p:=p) hd] f :=
    ae_of_all _ (fun z=>Real.rpow_nonneg (l_prime_det_error_nonneg hd hs z) _)
  have H := mul_meas_ge_le_integral_of_nonneg hn hf T
  have hsub : lFracBadEvent (p:=p) s lam eta ⊆ {z | T≤f z} := by
    intro z hz
    change T^(1/(2*lam)) < lPrimeDetError s z at hz
    have hroot : (T^(1/(2*lam)))^(2*lam)=T := by
      rw [one_div,Real.rpow_inv_rpow hT.le hl2.ne']
    change T≤(lPrimeDetError s z)^(2*lam)
    rw [←hroot]
    exact (Real.rpow_lt_rpow (Real.rpow_nonneg hT.le _) hz hl2).le
  have hsubR : (lPrimeGeneratorLaw (p:=p) hd).real (lFracBadEvent s lam eta)≤
      (lPrimeGeneratorLaw hd).real {z | T≤f z} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hcap : T*(lPrimeGeneratorLaw (p:=p) hd).real (lFracBadEvent s lam eta)≤
      2*lFracS s lam*(p:ℝ)⁻¹ :=
    (mul_le_mul_of_nonneg_left hsubR hT.le).trans
      (H.trans (l_frac_expected_le (p:=p) hd hs hl h1))
  have hTe : T*eta=2*lFracS s lam*(p:ℝ)⁻¹ := by
    change (2*lFracS s lam/(eta*(p:ℝ)))*eta=_
    rw [div_eq_mul_inv,mul_inv_rev]
    calc
      _=(2*lFracS s lam*(p:ℝ)⁻¹)*(eta⁻¹*eta) := by ring
      _=_ := by rw [inv_mul_cancel₀ he.ne',mul_one]
  exact le_of_mul_le_mul_left (hcap.trans_eq hTe.symm) hT

/-- Math Workspace anchor: h-26bf4d599fb5960e -/
theorem l_frac_markov_selection {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ}
    (hl : 1/(2*lPrimeMinSmooth hd s)<lam) (h1 : lam≤1)
    {eta : ℝ} (he : 0<eta ∧ eta<1) :
    (lPrimeGeneratorLaw (p:=p) hd).real
      {z : lPrimeGenerator p d |
        (2*lFracS s lam/(eta*(p:ℝ)))^(1/(2*lam))<lPrimeDetError s z}≤eta :=
  l_frac_markov_any_positive hd hs hl h1 he.1

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalMarkov

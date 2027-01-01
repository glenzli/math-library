import MathLibrary.ApproximationTheory.PrimeLatticeFractionalMarkov
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalRepeat
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMarkov
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
noncomputable section

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
abbrev lFracRepeatLaw {d p : ℕ} [Fact p.Prime] (hd : 0<d) (R : ℕ) :
    Measure (Fin R → lPrimeGenerator p d) :=
  Measure.pi (fun _ : Fin R => lPrimeGeneratorLaw hd)

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_repeat_probability {d p : ℕ} [Fact p.Prime] (hd : 0<d) (R : ℕ) :
    IsProbabilityMeasure (lFracRepeatLaw (p:=p) hd R) := by
  letI := l_prime_generator_probability (p:=p) hd
  exact inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _ : Fin R => lPrimeGeneratorLaw (p:=p) hd))

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_repeat_independent {d p R : ℕ} [Fact p.Prime] (hd : 0<d) :
    iIndepFun (fun (i : Fin R) (zs : Fin R → lPrimeGenerator p d)=>zs i)
      (lFracRepeatLaw hd R) := by
  letI := l_prime_generator_probability (p:=p) hd
  exact iIndepFun_pi (X:=fun _ : Fin R=>id) (fun _=>aemeasurable_id)

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
def lFracRepeatBad {d p R : ℕ} (s : Fin d → ℝ) (lam eta : ℝ) :
    Set (Fin R → lPrimeGenerator p d) :=
  Set.univ.pi (fun _ : Fin R=>lFracBadEvent s lam eta)

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_repeat_bad_iff {d p R : ℕ} (s : Fin d → ℝ) (lam eta : ℝ)
    (zs : Fin R → lPrimeGenerator p d) :
    zs∈lFracRepeatBad s lam eta ↔
    ∀ i,lFracTailThreshold p s lam eta<lPrimeDetError s (zs i) := by
  constructor
  · intro h i
    exact h i (Set.mem_univ i)
  · intro h i _
    exact h i

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_repeat_bad_measurable {d p R : ℕ} (s : Fin d → ℝ) (lam eta : ℝ) :
    MeasurableSet (lFracRepeatBad (p:=p) (R:=R) s lam eta) :=
  MeasurableSet.univ_pi (fun _=>l_frac_bad_event_measurable s lam eta)

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_repeat_bad_exact {d p R : ℕ} [Fact p.Prime] (hd : 0<d)
    (s : Fin d → ℝ) (lam eta : ℝ) :
    (lFracRepeatLaw (p:=p) hd R).real (lFracRepeatBad s lam eta)=
      ((lPrimeGeneratorLaw (p:=p) hd).real (lFracBadEvent s lam eta))^R := by
  letI := l_prime_generator_probability (p:=p) hd
  change (Measure.pi (fun _ : Fin R=>lPrimeGeneratorLaw (p:=p) hd)
    (Set.univ.pi (fun _ : Fin R=>lFracBadEvent s lam eta))).toReal=_
  rw [Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,measureReal_def]

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_repeat_bad_bound {d p R : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ}
    (hl : 1/(2*lPrimeMinSmooth hd s)<lam) (h1 : lam≤1)
    {eta : ℝ} (he : 0<eta ∧ eta<1) :
    (lFracRepeatLaw (p:=p) hd R).real (lFracRepeatBad s lam eta)≤eta^R := by
  rw [l_frac_repeat_bad_exact]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (l_frac_markov_any_positive (p:=p) hd hs hl h1 he.1) R

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_repeat_fixed_choice_exact {d p R : ℕ} [Fact p.Prime] (hd : 0<d)
    (s : Fin d → ℝ) (lam eta : ℝ) (i : Fin R) :
    (lFracRepeatLaw (p:=p) hd R).real
      {zs : Fin R → lPrimeGenerator p d |
        lFracTailThreshold p s lam eta < lPrimeDetError s (zs i)} =
    (lPrimeGeneratorLaw (p:=p) hd).real (lFracBadEvent s lam eta) := by
  letI := l_prime_generator_probability (p:=p) hd
  change (Measure.pi (fun _ : Fin R=>lPrimeGeneratorLaw (p:=p) hd)).real
    (Function.eval i ⁻¹' lFracBadEvent s lam eta)=_
  exact (measurePreserving_eval (fun _ : Fin R=>lPrimeGeneratorLaw (p:=p) hd) i).measureReal_preimage
    (l_frac_bad_event_measurable (p:=p) s lam eta).nullMeasurableSet

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_repeat_min_selection {d p R : ℕ} (hR : 0<R)
    (s : Fin d → ℝ) (lam eta : ℝ) (zs : Fin R → lPrimeGenerator p d) :
    ∃ i : Fin R,(∀ j,lPrimeDetError s (zs i)≤lPrimeDetError s (zs j)) ∧
      (lFracTailThreshold p s lam eta<lPrimeDetError s (zs i) ↔
        zs∈lFracRepeatBad s lam eta) := by
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := ⟨⟨0,hR⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin R=>lPrimeDetError s (zs j)) hne
  have H : ∀ j,lPrimeDetError s (zs i)≤lPrimeDetError s (zs j) :=
    fun j=>hi j (Finset.mem_univ _)
  refine ⟨i,H,?_⟩
  rw [l_frac_repeat_bad_iff]
  exact ⟨fun h j=>h.trans_le (H j),fun h=>h i⟩

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
def lFracOutsideBox (d K : ℕ) : Set (lFrequency d) :=
  {k | ∃ i,K<(k i).natAbs}

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
def lFracKeptMass {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (K : ℕ) : ℝ :=
  ∑' k : ↥(lDualNonzero N z ∩ (lFracOutsideBox d K)ᶜ),(lWeight s k)⁻¹

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
def lFracOmittedMass {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (K : ℕ) : ℝ :=
  ∑' k : ↥(lDualNonzero N z ∩ lFracOutsideBox d K),(lWeight s k)⁻¹

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
def lFracFullTail {d : ℕ} (s : Fin d → ℝ) (K : ℕ) : ℝ :=
  ∑' k : ↥(lFracOutsideBox d K),(lWeight s k)⁻¹

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_inverse_mask_summable {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (U : Set (lFrequency d)) : Summable (U.indicator (fun k=>(lWeight s k)⁻¹)) := by
  apply (l_inv_weight_sum s hs).1.of_nonneg_of_le
  · intro k
    by_cases h : k∈U
    · rw [Set.indicator_of_mem h]
      exact inv_nonneg.mpr (l_weight_pos s k).le
    · rw [Set.indicator_of_notMem h]
  · intro k
    by_cases h : k∈U
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact inv_nonneg.mpr (l_weight_pos s k).le

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_dual_tail_decomposition {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (N : ℕ) (z : lFrequency d) (K : ℕ) :
    lDetMass s N z=lFracKeptMass s N z K+lFracOmittedMass s N z K := by
  unfold lDetMass lFracKeptMass lFracOmittedMass
  rw [tsum_subtype (lDualNonzero N z) (fun k=>(lWeight s k)⁻¹),
    tsum_subtype (lDualNonzero N z ∩ (lFracOutsideBox d K)ᶜ) (fun k=>(lWeight s k)⁻¹),
    tsum_subtype (lDualNonzero N z ∩ lFracOutsideBox d K) (fun k=>(lWeight s k)⁻¹)]
  rw [←(l_frac_inverse_mask_summable hs (lDualNonzero N z ∩ (lFracOutsideBox d K)ᶜ)).tsum_add
    (l_frac_inverse_mask_summable hs (lDualNonzero N z ∩ lFracOutsideBox d K))]
  apply tsum_congr
  intro k
  by_cases hD : k∈lDualNonzero N z <;> by_cases hB : k∈lFracOutsideBox d K <;>
    simp [Set.indicator,hD,hB]

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_omitted_mass_le_tail {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (N : ℕ) (z : lFrequency d) (K : ℕ) :
    lFracOmittedMass s N z K≤lFracFullTail s K := by
  unfold lFracOmittedMass lFracFullTail
  rw [tsum_subtype (lDualNonzero N z ∩ lFracOutsideBox d K) (fun k=>(lWeight s k)⁻¹),
    tsum_subtype (lFracOutsideBox d K) (fun k=>(lWeight s k)⁻¹)]
  apply (l_frac_inverse_mask_summable hs (lDualNonzero N z ∩ lFracOutsideBox d K)).tsum_le_tsum _
    (l_frac_inverse_mask_summable hs (lFracOutsideBox d K))
  intro k
  by_cases h : k∈lDualNonzero N z ∩ lFracOutsideBox d K
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h.2]
  · rw [Set.indicator_of_notMem h]
    by_cases hB : k∈lFracOutsideBox d K
    · rw [Set.indicator_of_mem hB]
      exact inv_nonneg.mpr (l_weight_pos s k).le
    · rw [Set.indicator_of_notMem hB]

/-- Math Workspace anchor: h-ecde6403f0af4227 -/
theorem l_frac_truncation_interval {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (N : ℕ) (z : lFrequency d) (K : ℕ) :
    lFracKeptMass s N z K≤lDetMass s N z ∧
      lDetMass s N z≤lFracKeptMass s N z K+lFracFullTail s K := by
  rw [l_frac_dual_tail_decomposition hs N z K]
  have hn : 0≤lFracOmittedMass s N z K := by
    unfold lFracOmittedMass
    exact tsum_nonneg (fun k=>inv_nonneg.mpr (l_weight_pos s k.val).le)
  exact ⟨le_add_of_nonneg_right hn,add_le_add le_rfl (l_frac_omitted_mass_le_tail hs N z K)⟩

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalRepeat

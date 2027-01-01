import MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass

namespace MathLibrary.ApproximationTheory.PrimeLatticeExerciseTwo
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_two_terms {a b lam : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hl : 0<lam) (h1 : lam≤1) : (a+b)^lam≤a^lam+b^lam :=
  Real.rpow_add_le_add_rpow ha hb hl.le h1

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_finite {ι : Type*} (a : ι → ℝ) (hn : ∀ i,0≤a i)
    {lam : ℝ} (hl : 0<lam) (h1 : lam≤1) (J : Finset ι) :
    (∑ i∈J,a i)^lam≤∑ i∈J,(a i)^lam :=
  l_frac_finset_real a hn hl h1 J

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_infinite {ι : Type*} (a : ι → ℝ≥0∞)
    {lam : ℝ} (hl : 0<lam) (h1 : lam≤1) :
    (∑' i,a i)^lam≤∑' i,(a i)^lam :=
  l_frac_tsum_ennreal a hl h1

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_lambda_one {ι : Type*} (a : ι → ℝ≥0∞) :
    (∑' i,a i)^(1:ℝ)=∑' i,(a i)^(1:ℝ) := by
  simp only [ENNReal.rpow_one]

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
def lEx80NonemptySubsets (d : ℕ) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Fin d)).powerset.erase ∅

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_product_expansion {ι : Type*} (J : Finset ι) (f : ι → ℝ) :
    (∏ i∈J, (1+f i))-1 = ∑ I∈J.powerset.erase ∅, ∏ i∈I,f i := by
  classical
  rw [Finset.prod_one_add]
  have H := Finset.sum_erase_add J.powerset (fun I : Finset ι=>∏ i∈I,f i)
    (by simp : (∅ : Finset ι)∈J.powerset)
  simp only [Finset.prod_empty] at H
  linarith

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_A_nonneg {r : ℝ} (hr : 1/2<r) : 0≤lFracA r := by
  have H := l_frac_tsum_nonzero (fun m : ℤ=>lFactorInv r m) (l_factorInv_summable hr)
  rw [l_factorInv_tsum hr] at H
  simp only [l_factorInv_zero] at H
  have hn : 0≤∑' m : {m : ℤ // m≠0},lFactorInv r m :=
    tsum_nonneg (fun m=>inv_nonneg.mpr (l_factor_nonneg _ _))
  unfold lFracA
  linarith

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_S_subsets {d : ℕ} (hd : 0<d) {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    lFracS s lam=∑ J∈lEx80NonemptySubsets d, ∏ j∈J,lFracA (s j*lam) := by
  rw [l_frac_S_exact hd hs hl]
  have hset : @Finset.erase (Finset (Fin d))
      (@Finset.decidableEq (Fin d) (fun a b=>Classical.propDecidable (a=b)))
      ((Finset.univ : Finset (Fin d)).powerset) ∅ = lEx80NonemptySubsets d := by
    apply Finset.ext
    intro J
    simp only [lEx80NonemptySubsets,Finset.mem_erase]
  have H := l_ex80_2_product_expansion Finset.univ (fun j=>lFracA (s j*lam))
  rw [hset] at H
  exact H

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_subset_power {d p : ℕ} (hp : 0<p) (s : Fin d → ℝ)
    (lam : ℝ) (J : Finset (Fin d)) :
    (∏ j∈J,lFracA (s j*lam)*(p:ℝ)^(-(2*(s j*lam)))) =
      (∏ j∈J,lFracA (s j*lam))*(p:ℝ)^(-(2*lam*(∑ j∈J,s j))) := by
  rw [Finset.prod_mul_distrib,←Real.rpow_sum_of_pos (Nat.cast_pos.mpr hp)]
  have H : (∑ j∈J, -(2*(s j*lam)))= -(2*lam*(∑ j∈J,s j)) := by
    calc
      _ = ∑ j∈J, (-(2*lam))*s j := Finset.sum_congr rfl (fun j _=>by ring)
      _ = (-(2*lam))*(∑ j∈J,s j) := (Finset.mul_sum J s (-(2*lam))).symm
      _ = _ := by ring
  rw [H]

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_T_subsets {d p : ℕ} (hp : 0<p) (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    lFracT p s lam=∑ J∈lEx80NonemptySubsets d,
      (∏ j∈J,lFracA (s j*lam))*(p:ℝ)^(-(2*lam*(∑ j∈J,s j))) := by
  rw [l_frac_T_exact hp hd hs hl,l_ex80_2_product_expansion]
  have hset : @Finset.erase (Finset (Fin d))
      (@Finset.decidableEq (Fin d) (fun a b=>Classical.propDecidable (a=b)))
      ((Finset.univ : Finset (Fin d)).powerset) ∅ = lEx80NonemptySubsets d := by
    apply Finset.ext
    intro J
    simp only [lEx80NonemptySubsets,Finset.mem_erase]
  rw [hset]
  apply Finset.sum_congr rfl
  intro J _
  exact l_ex80_2_subset_power hp s lam J

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_subset_smoothness {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {J : Finset (Fin d)}
    (hJ : J∈lEx80NonemptySubsets d) : lPrimeMinSmooth hd s≤∑ j∈J,s j := by
  have hne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
  obtain ⟨j,hj⟩:=hne
  exact ((l_prime_min_spec hd s).2 j).trans
    (Finset.single_le_sum (fun i _=>by linarith [hs i]) hj)

/-- Math Workspace anchor: h-82f83ffd30a38cdd -/
theorem l_ex80_2_tail_bound {d p : ℕ} (hp : 0<p) (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    lFracT p s lam≤(p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))*lFracS s lam := by
  obtain ⟨hl0,hsm⟩:=l_frac_smooth_pos hd hs hl
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  rw [l_ex80_2_T_subsets hp hd hs hl,l_ex80_2_S_subsets hd hs hl,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro J hJ
  have H := l_ex80_2_subset_smoothness hd hs hJ
  have he : -(2*lam*(∑ j∈J,s j))≤-(2*lPrimeMinSmooth hd s*lam) := by
    nlinarith [mul_le_mul_of_nonneg_left H hl0.le]
  have Hpow := Real.rpow_le_rpow_of_exponent_le hp1 he
  have hn : 0≤∏ j∈J,lFracA (s j*lam) :=
    Finset.prod_nonneg (fun j _=>l_ex80_2_A_nonneg (hsm j))
  calc
    _ ≤ (∏ j∈J,lFracA (s j*lam))*(p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam)) :=
      mul_le_mul_of_nonneg_left Hpow hn
    _ = _ := mul_comm _ _

end
end MathLibrary.ApproximationTheory.PrimeLatticeExerciseTwo

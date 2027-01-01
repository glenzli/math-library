import MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalMean
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeJointRisk
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal
noncomputable section

/-- Math Workspace anchor: h-b413d8d987194ead -/
def lFracDualMass {d p : ℕ} (s : Fin d → ℝ) (lam : ℝ)
    (z : lPrimeGenerator p d) : ℝ :=
  ∑' k : ↥(lDualNonzero p (lPrimeLift z.val)),(lWeight s k)^(-lam)

/-- Math Workspace anchor: h-b413d8d987194ead -/
def lFracDualTerm {d p : ℕ} (s : Fin d → ℝ) (lam : ℝ)
    (z : lPrimeGenerator p d) (k : lFrequency d) : ℝ :=
  (lDualNonzero p (lPrimeLift z.val)).indicator (fun k=>(lWeight s k)^(-lam)) k

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_dual_mass_eq_tsum {d p : ℕ} (s : Fin d → ℝ) (lam : ℝ)
    (z : lPrimeGenerator p d) :
    lFracDualMass s lam z=∑' k,lFracDualTerm s lam z k :=
  tsum_subtype (lDualNonzero p (lPrimeLift z.val)) (fun k=>(lWeight s k)^(-lam))

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_mask_summable {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (D : Set (lFrequency d)) :
    Summable (D.indicator (fun k=>(lWeight s k)^(-lam))) := by
  apply (l_frac_weight_summable hd hs hl).of_nonneg_of_le
  · intro k
    by_cases hk : k∈D
    · rw [Set.indicator_of_mem hk]
      exact Real.rpow_nonneg (l_weight_pos s k).le _
    · rw [Set.indicator_of_notMem hk]
  · intro k
    by_cases hk : k∈D
    · rw [Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk]
      exact Real.rpow_nonneg (l_weight_pos s k).le _

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_dual_term_summable {d p : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (z : lPrimeGenerator p d) :
    Summable (lFracDualTerm s lam z) :=
  l_frac_mask_summable hd hs hl (lDualNonzero p (lPrimeLift z.val))

/-- Math Workspace anchor: h-b413d8d987194ead -/
def lFracMoment {d p : ℕ} [Fact p.Prime] (hd : 0<d) (s : Fin d → ℝ) (lam : ℝ) : ℝ :=
  ∫ z : lPrimeGenerator p d,(lPrimeDetError s z)^(2*lam) ∂lPrimeGeneratorLaw (p:=p) hd

/-- Math Workspace anchor: h-b413d8d987194ead -/
def lFracExpectedDualMass {d p : ℕ} [Fact p.Prime] (hd : 0<d) (s : Fin d → ℝ) (lam : ℝ) : ℝ :=
  ∫ z : lPrimeGenerator p d,lFracDualMass s lam z ∂lPrimeGeneratorLaw (p:=p) hd

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_moment_integrable {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    (s : Fin d → ℝ) (lam : ℝ) :
    Integrable (fun z : lPrimeGenerator p d=>(lPrimeDetError s z)^(2*lam)) (lPrimeGeneratorLaw hd) ∧
    Integrable (lFracDualMass (p:=p) s lam) (lPrimeGeneratorLaw hd) := by
  letI := l_prime_generator_probability (p:=p) hd
  exact ⟨Integrable.of_finite,Integrable.of_finite⟩

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_moment_le_dual {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) :
    lFracMoment (p:=p) hd s lam≤lFracExpectedDualMass (p:=p) hd s lam := by
  obtain ⟨ha,hb⟩:=l_frac_moment_integrable (p:=p) hd s lam
  unfold lFracMoment lFracExpectedDualMass
  exact integral_mono ha hb (fun z=>l_prime_det_frac_bound hd hs hl h1 z)

/-- Math Workspace anchor: h-b413d8d987194ead -/
def lFracCollisionTerm {d p : ℕ} [Fact p.Prime] (hd : 0<d) (s : Fin d → ℝ) (lam : ℝ)
    (k : lFrequency d) : ℝ :=
  if k=0 then 0 else lPrimeCollisionProbability (p:=p) hd k*(lWeight s k)^(-lam)

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_expected_dual_collision {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    lFracExpectedDualMass (p:=p) hd s lam=∑' k,lFracCollisionTerm (p:=p) hd s lam k := by
  unfold lFracExpectedDualMass lPrimeGeneratorLaw
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul,l_frac_dual_mass_eq_tsum]
  simp_rw [←tsum_mul_left]
  rw [←Summable.tsum_finsetSum (fun (z : lPrimeGenerator p d) _=>
    (l_frac_dual_term_summable hd hs hl z).mul_left (((lPrimeGeneratorPMF hd) z).toReal))]
  apply tsum_congr
  intro k
  by_cases hk : k=0
  · subst k
    simp [lFracDualTerm,lFracCollisionTerm,lDualNonzero,Set.indicator]
  · have H (z : lPrimeGenerator p d) :
        ((lPrimeGeneratorPMF hd) z).toReal*lFracDualTerm s lam z k =
        (if k∈lDual p (lPrimeLift z.val) then ((lPrimeGeneratorPMF hd) z).toReal else 0)*
          (lWeight s k)^(-lam) := by
      by_cases hz : k∈lDual p (lPrimeLift z.val) <;> simp [lFracDualTerm,lDualNonzero,Set.indicator,hk,hz]
    simp_rw [H]
    rw [←Finset.sum_mul,l_prime_collision_mass]
    simp [lFracCollisionTerm,hk]

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_collision_split_term {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    (s : Fin d → ℝ) (lam : ℝ) (k : lFrequency d) :
    lFracCollisionTerm (p:=p) hd s lam k=
      lPrimeQ p d*({k : lFrequency d | k≠0} : Set (lFrequency d)).indicator
        (fun k=>(lWeight s k)^(-lam)) k+
      (1-lPrimeQ p d)*({k : lFrequency d | k≠0 ∧ ∀ i,(p:ℤ)∣k i} : Set (lFrequency d)).indicator
        (fun k=>(lWeight s k)^(-lam)) k := by
  by_cases hk : k=0
  · subst k
    simp [lFracCollisionTerm,Set.indicator]
  · rw [lFracCollisionTerm,if_neg hk,l_prime_collision_probability]
    by_cases hdiv : ∀ i,(p:ℤ)∣k i <;> simp [Set.indicator,hk,hdiv,←add_mul]

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_collision_sum_exact {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    (∑' k,lFracCollisionTerm (p:=p) hd s lam k)=
      lFracT p s lam+lPrimeQ p d*(lFracS s lam-lFracT p s lam) := by
  let N : Set (lFrequency d) := {k | k≠0}
  let D : Set (lFrequency d) := {k | k≠0 ∧ ∀ i,(p:ℤ)∣k i}
  let w := fun k : lFrequency d=>(lWeight s k)^(-lam)
  let q := lPrimeQ p d
  have hN := l_frac_mask_summable hd hs hl N
  have hD := l_frac_mask_summable hd hs hl D
  have eN : (∑' k,N.indicator w k)=lFracS s lam := (tsum_subtype N w).symm
  have eD : (∑' k,D.indicator w k)=lFracT p s lam := (tsum_subtype D w).symm
  calc
    _ = ∑' k,(q*N.indicator w k+(1-q)*D.indicator w k) :=
      tsum_congr (l_frac_collision_split_term hd s lam)
    _ = (∑' k,q*N.indicator w k)+(∑' k,(1-q)*D.indicator w k) :=
      (hN.mul_left q).tsum_add (hD.mul_left (1-q))
    _ = q*lFracS s lam+(1-q)*lFracT p s lam := by rw [tsum_mul_left,tsum_mul_left,eN,eD]
    _ = _ := by unfold q; ring

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_expected_dual_exact {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    lFracExpectedDualMass (p:=p) hd s lam=
      lFracT p s lam+lPrimeQ p d*(lFracS s lam-lFracT p s lam) :=
  (l_frac_expected_dual_collision (p:=p) hd hs hl).trans (l_frac_collision_sum_exact (p:=p) hd hs hl)

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_S_nonneg {d : ℕ} (s : Fin d → ℝ) (lam : ℝ) : 0≤lFracS s lam := by
  unfold lFracS
  exact tsum_nonneg (fun k : {k : lFrequency d // k≠0}=>Real.rpow_nonneg (l_weight_pos s k.val).le _)

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_T_nonneg {d p : ℕ} (s : Fin d → ℝ) (lam : ℝ) : 0≤lFracT p s lam := by
  unfold lFracT
  exact tsum_nonneg (fun k : lFracDivisible p d=>Real.rpow_nonneg (l_weight_pos s k.val).le _)

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_q_nonneg {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d) : 0≤lPrimeQ p d := by
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp.out.one_lt.le
  unfold lPrimeQ
  exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hp1)) (l_prime_q_den_pos (p:=p) hd).le

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_cap_le_inv {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    (p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))≤1/(p:ℝ) := by
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp.out.one_lt.le
  have hs0 := l_prime_min_gt_half hd hs
  have H := (div_lt_iff₀ (by linarith : 0<2*lPrimeMinSmooth hd s)).mp hl
  rw [one_div,←Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith)

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_expected_chain {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) :
    lFracMoment (p:=p) hd s lam≤lFracT p s lam+lPrimeQ p d*(lFracS s lam-lFracT p s lam) ∧
    lFracT p s lam+lPrimeQ p d*(lFracS s lam-lFracT p s lam)≤
      lFracS s lam*((p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))+1/(p:ℝ)) ∧
    lFracS s lam*((p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))+1/(p:ℝ))≤
      2*lFracS s lam*(p:ℝ)⁻¹ := by
  have hS := l_frac_S_nonneg s lam
  have hT := l_frac_T_nonneg (p:=p) s lam
  have hq := l_frac_q_nonneg (p:=p) hd
  have hTbound := l_frac_T_bound hp.out.pos hd hs hl
  have hqbound := (l_prime_q_lt_inv (p:=p) hd).le
  have hcap := l_frac_cap_le_inv (p:=p) hd hs hl
  refine ⟨(l_frac_moment_le_dual (p:=p) hd hs hl h1).trans_eq (l_frac_expected_dual_exact (p:=p) hd hs hl),?_,?_⟩
  · calc
      _ ≤ lFracT p s lam+lPrimeQ p d*lFracS s lam := by
        nlinarith [mul_nonneg hq hT]
      _ ≤ (p:ℝ)^(-(2*lPrimeMinSmooth hd s*lam))*lFracS s lam+(1/(p:ℝ))*lFracS s lam :=
        add_le_add hTbound (mul_le_mul_of_nonneg_right hqbound hS)
      _ = _ := by ring
  · calc
      _ ≤ lFracS s lam*(1/(p:ℝ)+1/(p:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hcap le_rfl) hS
      _ = _ := by rw [one_div]; ring

/-- Math Workspace anchor: h-b413d8d987194ead -/
theorem l_frac_expected_le {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) :
    lFracMoment (p:=p) hd s lam≤2*lFracS s lam*(p:ℝ)⁻¹ := by
  obtain ⟨H1,H2,H3⟩:=l_frac_expected_chain (p:=p) hd hs hl h1
  exact H1.trans (H2.trans H3)

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalMean

import MathLibrary.ApproximationTheory.PrimeLatticeFractionalTail

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalCertificate
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalRepeat
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalTail
open scoped Classical BigOperators
noncomputable section

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
theorem l_frac_kept_set_finite {d : ℕ} (N : ℕ) (z : lFrequency d) (K : ℕ) :
    (lDualNonzero N z ∩ (lFracOutsideBox d K)ᶜ).Finite := by
  have HF : {k : lFrequency d | ∀ i,k i∈Set.Icc (-(K:ℤ)) (K:ℤ)}.Finite :=
    Set.Finite.pi' (fun _ : Fin d=>Set.finite_Icc (-(K:ℤ)) (K:ℤ))
  apply HF.subset
  intro k hk i
  have hn : (k i).natAbs≤K := le_of_not_gt (fun h=>hk.2 ⟨i,h⟩)
  have hab : |k i|≤(K:ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hn
  exact abs_le.mp hab

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
def lFracFiniteKept {d : ℕ} (N : ℕ) (z : lFrequency d) (K : ℕ) :
    Finset (lFrequency d) :=
  (l_frac_kept_set_finite N z K).toFinset

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
theorem l_frac_finite_kept_mem {d : ℕ} (N : ℕ) (z k : lFrequency d) (K : ℕ) :
    k∈lFracFiniteKept N z K ↔ k∈lDualNonzero N z ∧ ∀ i,(k i).natAbs≤K := by
  rw [lFracFiniteKept,Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h.1,fun i=>le_of_not_gt (fun hi=>h.2 ⟨i,hi⟩)⟩
  · rintro ⟨hD,hK⟩
    refine ⟨hD,?_⟩
    rintro ⟨i,hi⟩
    exact (not_lt_of_ge (hK i)) hi

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
def lFracFiniteMass {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d) (K : ℕ) : ℝ :=
  ∑ k∈lFracFiniteKept N z K,(lWeight s k)⁻¹

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
theorem l_frac_finite_mass_eq_kept {d : ℕ} (s : Fin d → ℝ)
    (N : ℕ) (z : lFrequency d) (K : ℕ) :
    lFracFiniteMass s N z K=lFracKeptMass s N z K := by
  let U := lDualNonzero N z ∩ (lFracOutsideBox d K)ᶜ
  have hm (k : lFrequency d) : k∈lFracFiniteKept N z K ↔ k∈U :=
    (l_frac_kept_set_finite N z K).mem_toFinset
  unfold lFracKeptMass lFracFiniteMass
  rw [tsum_subtype U (fun k=>(lWeight s k)⁻¹)]
  rw [tsum_eq_sum (s:=lFracFiniteKept N z K)
    (fun k hk=>Set.indicator_of_notMem (fun hU=>hk ((hm k).2 hU)) _)]
  apply Finset.sum_congr rfl
  intro k hk
  exact (Set.indicator_of_mem ((hm k).1 hk) (fun x : lFrequency d => (lWeight s x)⁻¹)).symm

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
def lFracCertificateBound {d : ℕ} (s : Fin d → ℝ) (K : ℕ) : ℝ :=
  ∑ j, (2*(K:ℝ)^(1-2*s j)/(2*s j-1))*
    ∏ i∈Finset.univ \ {j},(1+2*(riemannZeta ((2*s i:ℝ):ℂ)).re)

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
theorem l_frac_finite_mass_nonneg {d : ℕ} (s : Fin d → ℝ)
    (N : ℕ) (z : lFrequency d) (K : ℕ) :
    0≤lFracFiniteMass s N z K :=
  Finset.sum_nonneg (fun k _=>inv_nonneg.mpr (l_weight_pos s k).le)

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
theorem l_frac_certificate_mass_interval {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (N : ℕ) (z : lFrequency d) {K : ℕ} (hK : 1≤K) :
    lFracFiniteMass s N z K≤lDetMass s N z ∧
      lDetMass s N z≤lFracFiniteMass s N z K+lFracCertificateBound s K := by
  rw [l_frac_finite_mass_eq_kept]
  obtain ⟨ha,hb⟩ := l_frac_truncation_interval hs N z K
  exact ⟨ha,hb.trans (add_le_add le_rfl (l_frac_full_zeta_tail_bound hs hK))⟩

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
theorem l_frac_certificate_squared_error {d N : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (hN : 0<N)
    (z : lFrequency d) (th : lTorus d) {K : ℕ} (hK : 1≤K) :
    lFracFiniteMass s N z K≤lEDet s N z th^2 ∧
      lEDet s N z th^2≤lFracFiniteMass s N z K+lFracCertificateBound s K := by
  rw [(l_det_exact_square hd hs hN z th).1,
    Real.sq_sqrt (l_det_mass_pos hd hs hN z).le]
  exact l_frac_certificate_mass_interval hs N z hK

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
theorem l_frac_certificate_squared_residual {d N : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (hN : 0<N)
    (z : lFrequency d) (th : lTorus d) {K : ℕ} (hK : 1≤K) :
    0≤lEDet s N z th^2-lFracFiniteMass s N z K ∧
      lEDet s N z th^2-lFracFiniteMass s N z K≤lFracCertificateBound s K := by
  obtain ⟨ha,hb⟩:=l_frac_certificate_squared_error hd hs hN z th hK
  exact ⟨by linarith,by linarith⟩

/-- Math Workspace anchor: h-9cbb2e14b1cf9ff2 -/
theorem l_frac_certificate_error_interval {d N : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (hN : 0<N)
    (z : lFrequency d) (th : lTorus d) {K : ℕ} (hK : 1≤K) :
    Real.sqrt (lFracFiniteMass s N z K)≤lEDet s N z th ∧
      lEDet s N z th≤Real.sqrt (lFracFiniteMass s N z K+lFracCertificateBound s K) := by
  rw [(l_det_exact_square hd hs hN z th).1]
  obtain ⟨ha,hb⟩:=l_frac_certificate_mass_interval hs N z hK
  exact ⟨Real.sqrt_le_sqrt ha,Real.sqrt_le_sqrt hb⟩

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalCertificate

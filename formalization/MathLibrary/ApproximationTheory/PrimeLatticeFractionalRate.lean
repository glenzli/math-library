import MathLibrary.ApproximationTheory.PrimeLatticeFractionalSelection

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalRate
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MathLibrary.ApproximationTheory.RankOneLatticeDeterministic
open MathLibrary.ApproximationTheory.RankOneLatticeRMS
open MathLibrary.ApproximationTheory.PrimeLatticeCollision
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMean
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalSelection
open scoped Classical BigOperators
noncomputable section

/-- Math Workspace anchor: h-09e7f790ea1d8a9b -/
theorem l_frac_choose_lambda {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (eps : ℝ) (heps : 0<eps) :
    ∃ lam : ℝ,1/(2*lPrimeMinSmooth hd s)<lam ∧ lam≤1 ∧
      lPrimeMinSmooth hd s-eps<1/(2*lam) := by
  let m := lPrimeMinSmooth hd s
  have hm : 1/2<m := l_prime_min_gt_half hd hs
  let b := max (1/2:ℝ) (m-eps)
  have hb : b<m := max_lt hm (sub_lt_self _ heps)
  have hb1 : 1/2≤b := le_max_left _ _
  have hbe : m-eps≤b := le_max_right _ _
  let a := (m+b)/2
  have ha1 : 1/2<a := by dsimp [a]; linarith
  have ha : a<m := by dsimp [a]; linarith
  have hae : m-eps<a := by dsimp [a]; linarith
  have ha2 : 0<2*a := by linarith
  let lam := 1/(2*a)
  have hla : 0<lam := one_div_pos.mpr ha2
  have hrecip : 1/(2*lam)=a := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) hla.ne')).2
    calc
      1=(2*a)*lam := (mul_one_div_cancel ha2.ne').symm
      _=a*(2*lam) := by ring
  have hlam : lam≤1 := by
    change 1/(2*a)≤1
    exact (div_le_iff₀ ha2).2 (by linarith)
  refine ⟨lam,?_,hlam,?_⟩
  · exact one_div_lt_one_div_of_lt ha2 (by linarith : 2*a<2*m)
  · rw [hrecip]
    exact hae

/-- Math Workspace anchor: h-09e7f790ea1d8a9b -/
theorem l_frac_fixed_near_optimal {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (eps : ℝ) (heps : 0<eps) :
    ∃ lam : ℝ,1/(2*lPrimeMinSmooth hd s)<lam ∧ lam≤1 ∧
      lPrimeMinSmooth hd s-eps<1/(2*lam) ∧
      0≤(2*lFracS s lam)^(1/(2*lam)) ∧
      ∀ p : ℕ,p.Prime → ∃ z : lPrimeGenerator p d,
      lPrimeDetError s z≤(2*lFracS s lam)^(1/(2*lam))*
        (p:ℝ)^(-lPrimeMinSmooth hd s+eps) := by
  obtain ⟨lam,hl,h1,hexp⟩ := l_frac_choose_lambda hd hs eps heps
  have hC : 0≤(2*lFracS s lam)^(1/(2*lam)) :=
    Real.rpow_nonneg (mul_nonneg (by norm_num) (l_frac_S_nonneg s lam)) _
  refine ⟨lam,hl,h1,hexp,hC,?_⟩
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,_,hz⟩ := l_frac_exists_fixed_generator (p:=p) hd hs hl h1
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp.one_lt.le
  have hpw : (p:ℝ)^(-(1/(2*lam)))≤(p:ℝ)^(-lPrimeMinSmooth hd s+eps) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  exact ⟨z,hz.trans (mul_le_mul_of_nonneg_left hpw hC)⟩

/-- Math Workspace anchor: h-09e7f790ea1d8a9b -/
theorem l_frac_fixed_prime_family {d : ℕ} (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (eps : ℝ) (heps : 0<eps) :
    ∃ lam : ℝ,1/(2*lPrimeMinSmooth hd s)<lam ∧ lam≤1 ∧
      lPrimeMinSmooth hd s-eps<1/(2*lam) ∧
      0≤(2*lFracS s lam)^(1/(2*lam)) ∧
      ∃ Z : (p : {p : ℕ // p.Prime}) → lPrimeGenerator p.val d,
      ∀ p, lPrimeDetError s (Z p)≤(2*lFracS s lam)^(1/(2*lam))*
        (p.val:ℝ)^(-lPrimeMinSmooth hd s+eps) := by
  obtain ⟨lam,hl,h1,hexp,hC,H⟩ := l_frac_fixed_near_optimal hd hs eps heps
  exact ⟨lam,hl,h1,hexp,hC,fun p=>Classical.choose (H p.val p.property),
    fun p=>Classical.choose_spec (H p.val p.property)⟩

/-- Math Workspace anchor: h-09e7f790ea1d8a9b -/
theorem l_frac_axis_power_square (p : ℕ) (a : ℝ) :
    ((p:ℝ)^(-a))^2=(p:ℝ)^(-(2*a)) := by
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  congr 1
  ring

/-- Math Workspace anchor: h-09e7f790ea1d8a9b -/
theorem l_prime_fixed_axis_lower {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (i : Fin d)
    (z : lFrequency d) (th : lTorus d) :
    (p:ℝ)^(-s i)≤lEDet s p z th ∧ (p:ℝ)^(-s i)≤lERms s p z := by
  have haxis : (Pi.single i (p:ℤ) : lFrequency d)∈lDualNonzero p z :=
    l_det_axis_mem hp.out.pos z i
  let k : ↥(lDualNonzero p z) := ⟨Pi.single i (p:ℤ),haxis⟩
  have hsum := (l_det_mass_summable hs p z).sum_le_tsum {k}
    (fun j _=>inv_nonneg.mpr (l_weight_pos s j.val).le)
  rw [Finset.sum_singleton] at hsum
  have hinv : (lWeight s k.val)⁻¹=(p:ℝ)^(-(2*s i)) :=
    l_prime_scaled_axis_inv (p:=p) s i
  rw [hinv] at hsum
  have hdnon : 0≤lEDet s p z th := by
    rw [(l_det_exact_square hd hs hp.out.pos z th).1]
    exact Real.sqrt_nonneg _
  have hrnon : 0≤lERms s p z := by
    unfold lERms
    apply Real.sSup_nonneg
    rintro x ⟨f,_,_,rfl⟩
    exact Real.sqrt_nonneg _
  have hpow : 0≤(p:ℝ)^(-s i) := Real.rpow_nonneg (Nat.cast_nonneg p) _
  constructor
  · apply (sq_le_sq₀ hpow hdnon).1
    rw [l_frac_axis_power_square,(l_det_exact_square hd hs hp.out.pos z th).2.1]
    exact hsum
  · obtain ⟨j,_,hmax,hj,_⟩ := l_rms_exact hd hs hp.out.pos z
    have hmem : (lWeight s (Pi.single i (p:ℤ)))⁻¹ ∈
        (fun j : lFrequency d => (lWeight s j)⁻¹) '' lDualNonzero p z :=
      ⟨_,haxis,rfl⟩
    have hle := hmax.2 hmem
    rw [l_prime_scaled_axis_inv (p:=p) s i] at hle
    apply (sq_le_sq₀ hpow hrnon).1
    rw [l_frac_axis_power_square,hj]
    exact hle

/-- Math Workspace anchor: h-09e7f790ea1d8a9b -/
theorem l_prime_fixed_min_lower {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (z : lFrequency d) (th : lTorus d) :
    (p:ℝ)^(-lPrimeMinSmooth hd s)≤lEDet s p z th ∧
      (p:ℝ)^(-lPrimeMinSmooth hd s)≤lERms s p z := by
  obtain ⟨i,hi⟩ := (l_prime_min_spec hd s).1
  rw [←hi]
  exact l_prime_fixed_axis_lower hd hs i z th

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalRate

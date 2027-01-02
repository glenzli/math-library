import MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseFour

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseFive
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeTelescoping
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDimensionBound
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeApproximateChoice
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseThree
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseFour
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-76084f466d5384f3 -/
def lCBCEx5Tolerance (C : ℝ) (p : ℕ) (lam : ℝ) (j : ℕ) : ℝ :=
  C*(p:ℝ)^(-(1/lam))*((j:ℝ)+1)^(-(2/lam))

/-- Math Workspace anchor: h-76084f466d5384f3 -/
def lCBCEx5Zeta : ℝ := (riemannZeta (Complex.ofReal (2:ℝ))).re

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_tolerance_nonneg {C : ℝ} (hC : 0≤C) (p : ℕ) (lam : ℝ) (j : ℕ) :
    0≤lCBCEx5Tolerance C p lam j :=
  mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg p) _)) (Real.rpow_nonneg (by positivity) _)

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_tolerance_power {C lam : ℝ} (hC : 0<C) (hl : 0<lam) (p j : ℕ) :
    (lCBCEx5Tolerance C p lam j)^lam=C^lam*(p:ℝ)⁻¹*((j:ℝ)+1)^(-(2:ℝ)) := by
  have hp : (0:ℝ)≤p := Nat.cast_nonneg p
  have hj : (0:ℝ)≤(j:ℝ)+1 := by positivity
  have h1 : -(1/lam)*lam= -1 := by rw [neg_mul,div_mul_cancel₀ _ hl.ne']
  have h2 : -(2/lam)*lam= -2 := by rw [neg_mul,div_mul_cancel₀ _ hl.ne']
  unfold lCBCEx5Tolerance
  rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg hp _)) (Real.rpow_nonneg hj _),
    Real.mul_rpow hC.le (Real.rpow_nonneg hp _),←Real.rpow_mul hp,←Real.rpow_mul hj,h1,h2,Real.rpow_neg_one]

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_zeta_series : Summable (fun j : ℕ=>((j:ℝ)+1)^(-(2:ℝ))) ∧
    (∑' j : ℕ,((j:ℝ)+1)^(-(2:ℝ)))=lCBCEx5Zeta :=
  l_cbc_ex4_shifted_zeta 2 (by norm_num)

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_zeta_nonneg : 0≤lCBCEx5Zeta := by
  rw [←l_cbc_ex5_zeta_series.2]
  exact tsum_nonneg (fun j=>Real.rpow_nonneg (by positivity) _)

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_prefix_bound (d : ℕ) :
    (∑ i : Fin d,((i.val:ℝ)+1)^(-(2:ℝ)))≤lCBCEx5Zeta := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>((j:ℝ)+1)^(-(2:ℝ))),←l_cbc_ex5_zeta_series.2]
  exact l_cbc_ex5_zeta_series.1.sum_le_tsum (Finset.range d) (fun j _=>Real.rpow_nonneg (by positivity) _)

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_budget {d p : ℕ} {C lam : ℝ} (hC : 0<C) (hl : 0<lam)
    (η : Fin d → ℝ) (hη : ∀ i,0≤η i) (hcap : ∀ i,η i≤lCBCEx5Tolerance C p lam i.val) :
    lCBCApproxBudget η lam≤C^lam*lCBCEx5Zeta*(p:ℝ)⁻¹ := by
  have hcoeff : 0≤C^lam*(p:ℝ)⁻¹ := mul_nonneg (Real.rpow_nonneg hC.le _) (inv_nonneg.mpr (Nat.cast_nonneg p))
  calc
    _ ≤ ∑ i : Fin d,(lCBCEx5Tolerance C p lam i.val)^lam :=
      Finset.sum_le_sum (fun i _=>Real.rpow_le_rpow (hη i) (hcap i) hl.le)
    _ = (C^lam*(p:ℝ)⁻¹)*(∑ i : Fin d,((i.val:ℝ)+1)^(-(2:ℝ))) := by
      simp_rw [l_cbc_ex5_tolerance_power hC hl]
      exact (Finset.mul_sum _ _ _).symm
    _ ≤ (C^lam*(p:ℝ)⁻¹)*lCBCEx5Zeta := mul_le_mul_of_nonneg_left (l_cbc_ex5_prefix_bound d) hcoeff
    _ = _ := by ring

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_error_power {d p : ℕ} [Fact p.Prime] (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam C : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) (hC : 0<C) (a : Fin d → lCBCChoice p) (η : Fin d → ℝ) (hv : lCBCApproxValid p d s γ a η)
    (hcap : ∀ i,η i≤lCBCEx5Tolerance C p lam i.val) (θ : lTorus d) :
    (lWeightedEDet s γ p (lCBCApproxVector a) θ)^(2*lam)≤
      (2/((p:ℝ)-1))*((∏ i,(1+lCBCA (s i) (γ i) lam))-1)+C^lam*lCBCEx5Zeta*(p:ℝ)⁻¹ := by
  have h0 := (l_cbc_fractional_smooth hd hs hl).1
  have hb := l_cbc_ex5_budget hC h0 η (l_cbc_approx_valid_nonneg d s γ a η hv) hcap
  exact (l_cbc_approx_original hd hs hg hl h1 a η hv θ).trans (add_le_add le_rfl hb)

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_error_rate {d p : ℕ} [Fact p.Prime] (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam C : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) (hC : 0<C) (a : Fin d → lCBCChoice p) (η : Fin d → ℝ) (hv : lCBCApproxValid p d s γ a η)
    (hcap : ∀ i,η i≤lCBCEx5Tolerance C p lam i.val) (θ : lTorus d) :
    lWeightedEDet s γ p (lCBCApproxVector a) θ≤
      (4*(lCBCProd s γ lam-1)+C^lam*lCBCEx5Zeta)^(1/(2*lam))*(p:ℝ)^(-(1/(2*lam))) := by
  have h0 := (l_cbc_fractional_smooth hd hs hl).1
  have hb := l_cbc_ex5_budget hC h0 η (l_cbc_approx_valid_nonneg d s γ a η hv) hcap
  exact l_cbc_approx_rate hd hs hg hl h1 a η hv (mul_nonneg (Real.rpow_nonneg hC.le _) l_cbc_ex5_zeta_nonneg)
    (by simpa only [div_eq_mul_inv] using hb) θ

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_dimension_rate {s0 : ℝ} {s γ : ℕ → ℝ} {lam C : ℝ}
    (hs0 : 1/2<s0) (hss : ∀ j,s0≤s j) (hg : ∀ j,0<γ j)
    (hl : 1/(2*s0)<lam) (h1 : lam≤1) (hS : Summable (fun j=>(γ j)^lam)) (hC : 0<C)
    {p d : ℕ} [Fact p.Prime] (hd : 0<d) (a : Fin d → lCBCChoice p) (η : Fin d → ℝ)
    (hv : lCBCApproxValid p d (lCBCSeqPrefix s d) (lCBCSeqPrefix γ d) a η)
    (hcap : ∀ i,η i≤lCBCEx5Tolerance C p lam i.val) (θ : lTorus d) :
    lWeightedEDet (lCBCSeqPrefix s d) (lCBCSeqPrefix γ d) p (lCBCApproxVector a) θ≤
      (4*(lCBCDimensionExp s0 γ lam-1)+C^lam*lCBCEx5Zeta)^(1/(2*lam))*(p:ℝ)^(-(1/(2*lam))) := by
  obtain ⟨h0,hsm0⟩:=l_cbc_frac_smooth_lower hs0 hl
  let sv := lCBCSeqPrefix s d
  let gv := lCBCSeqPrefix γ d
  have hs : ∀ i,1/2<sv i := fun i=>hs0.trans_le (hss i.val)
  have hgv : ∀ i,0<gv i := fun i=>hg i.val
  have hsm : ∀ i,1/2<sv i*lam := fun i=>hsm0.trans_le (mul_le_mul_of_nonneg_right (hss i.val) h0.le)
  obtain ⟨i,hi⟩:=(l_prime_min_spec hd sv).1
  have hmin : s0≤lPrimeMinSmooth hd sv := (show s0≤sv i from hss i.val).trans_eq hi
  have hml : 1/(2*lPrimeMinSmooth hd sv)<lam :=
    (one_div_le_one_div_of_le (by linarith : 0<2*s0) (by linarith : 2*s0≤2*lPrimeMinSmooth hd sv)).trans_lt hl
  have H := l_cbc_ex5_error_rate hd hs hgv hml h1 hC a η hv hcap θ
  have hB : lCBCProd sv gv lam≤lCBCDimensionExp s0 γ lam := l_cbc_dimension_exp_bound hss hg h0 hsm0 hS d
  have hP : 0≤lCBCProd sv gv lam-1 := sub_nonneg.mpr (l_cbc_prod_ge_one hgv hsm)
  have hb0 : 0≤4*(lCBCProd sv gv lam-1)+C^lam*lCBCEx5Zeta :=
    add_nonneg (mul_nonneg (by norm_num) hP) (mul_nonneg (Real.rpow_nonneg hC.le _) l_cbc_ex5_zeta_nonneg)
  refine H.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg p) _))
  exact Real.rpow_le_rpow hb0 (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hB 1) (by norm_num)) le_rfl)
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) h0.le))

/-- Math Workspace anchor: h-76084f466d5384f3 -/
theorem l_cbc_ex5_tolerance_not_uniform [Fact (Nat.Prime 2)] {s0 lam C : ℝ} (hs0 : 1/2<s0) (hC : 0<C) (K : ℝ) :
    ∃ d : ℕ,0<d ∧ ∃ a : Fin d → lCBCChoice 2,
      lCBCApproxValid 2 d (fun _=>s0) (fun _=>1) a (fun _=>0) ∧
      (∀ i : Fin d, (0:ℝ)≤lCBCEx5Tolerance C 2 lam i.val) ∧
      ∀ θ : lTorus d,K*(2:ℝ)^(-(1/(2*lam)))<lWeightedEDet (fun _=>s0) (fun _=>1) 2 (lCBCApproxVector a) θ := by
  obtain ⟨d,hd,hlarge⟩:=l_cbc_unweighted_no_uniform_bound hs0 (K*(2:ℝ)^(-(1/(2*lam))))
  obtain ⟨a,ha⟩:=l_cbc_ex3_greedy_exists (p:=2) d (fun _=>s0) (fun _=>1)
  exact ⟨d,hd,a,(l_cbc_ex3_greedy_iff_zero_budget d (fun _=>s0) (fun _=>1) a).mp ha,
    fun i=>l_cbc_ex5_tolerance_nonneg hC.le 2 lam i.val,fun θ=>hlarge (lCBCApproxVector a) θ⟩

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseFive

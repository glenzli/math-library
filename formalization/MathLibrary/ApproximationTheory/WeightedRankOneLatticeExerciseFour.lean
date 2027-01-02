import MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseThree

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseFour
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeRisk
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeMean
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeTelescoping
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDimensionBound
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeApproximateChoice
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseThree
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
def lCBCEx4Weight (j : ℕ) : ℝ := ((j:ℝ)+1)^(-(4:ℝ))

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
def lCBCEx4Zeta : ℝ := (riemannZeta (Complex.ofReal ((4:ℝ)/3))).re

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_weight_pos (j : ℕ) : 0<lCBCEx4Weight j := Real.rpow_pos_of_pos (by positivity) _

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_shifted_zeta (t : ℝ) (ht : 1<t) :
    Summable (fun n : ℕ=>((n:ℝ)+1)^(-t)) ∧
    (∑' n : ℕ,((n:ℝ)+1)^(-t))=(riemannZeta (t:ℂ)).re := by
  have hn : Summable (fun n : ℕ=>(n:ℝ)^(-t)) := Real.summable_nat_rpow.mpr (by linarith)
  have hS : Summable (fun n : ℕ=>((n:ℝ)+1)^(-t)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hn
  refine ⟨hS,?_⟩
  have H : Complex.ofReal (∑' n : ℕ,((n:ℝ)+1)^(-t))=riemannZeta (t:ℂ) := by
    rw [Complex.ofReal_tsum,zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using ht)]
    apply tsum_congr
    intro n
    have hn0 : (0:ℝ)≤(n:ℝ)+1 := by positivity
    rw [Real.rpow_neg hn0,Complex.ofReal_inv,Complex.ofReal_cpow hn0,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,one_div]
  simpa only [Complex.ofReal_re] using congrArg Complex.re H

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_frac_weight (j : ℕ) : (lCBCEx4Weight j)^((1:ℝ)/3)=((j:ℝ)+1)^(-(4/3:ℝ)) := by
  unfold lCBCEx4Weight
  rw [←Real.rpow_mul (by positivity : (0:ℝ)≤(j:ℝ)+1)]
  norm_num

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_weight_sum :
    Summable (fun j : ℕ=>(lCBCEx4Weight j)^((1:ℝ)/3)) ∧
    (∑' j : ℕ,(lCBCEx4Weight j)^((1:ℝ)/3))=lCBCEx4Zeta := by
  obtain ⟨h,H⟩:=l_cbc_ex4_shifted_zeta (4/3) (by norm_num)
  exact ⟨h.congr (fun j=>(l_cbc_ex4_frac_weight j).symm),(tsum_congr l_cbc_ex4_frac_weight).trans H⟩

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_coeff : lCBCZetaCoeff 2 (1/3)=2*lCBCEx4Zeta := by
  unfold lCBCZetaCoeff lCBCEx4Zeta
  have h : (2:ℝ)*(2*(1/3))=4/3 := by norm_num
  rw [h]

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_A_row (j : ℕ) :
    lCBCA 2 (lCBCEx4Weight j) (1/3)=(2*lCBCEx4Zeta)*((j:ℝ)+1)^(-(4/3:ℝ)) := by
  rw [l_cbc_A_factor,l_cbc_ex4_coeff,l_cbc_ex4_frac_weight]

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_A_sum : (∑' j : ℕ,lCBCA 2 (lCBCEx4Weight j) (1/3))=2*lCBCEx4Zeta^2 := by
  calc
    _ = ∑' j : ℕ,(2*lCBCEx4Zeta)*((j:ℝ)+1)^(-(4/3:ℝ)) := tsum_congr l_cbc_ex4_A_row
    _ = _ := by
      rw [tsum_mul_left,(l_cbc_ex4_shifted_zeta (4/3) (by norm_num)).2]
      change (2*lCBCEx4Zeta)*lCBCEx4Zeta=2*lCBCEx4Zeta^2
      ring

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
def lCBCEx4Exp : ℝ := Real.exp (2*lCBCEx4Zeta^2)

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_exp_exact : lCBCDimensionExp 2 lCBCEx4Weight (1/3)=lCBCEx4Exp := by
  unfold lCBCDimensionExp lCBCEx4Exp
  rw [l_cbc_ex4_coeff,l_cbc_ex4_weight_sum.2]
  exact congrArg Real.exp (by ring)

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_exp_ge_one : 1≤lCBCEx4Exp := by
  unfold lCBCEx4Exp
  rw [←Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_prod_bound (d : ℕ) :
    lCBCProd (fun _ : Fin d=>2) (lCBCSeqPrefix lCBCEx4Weight d) (1/3)≤lCBCEx4Exp := by
  have H := l_cbc_dimension_exp_bound (s0:=2) (s:=fun _ : ℕ=>2) (γ:=lCBCEx4Weight) (lam:=1/3)
    (fun _=>le_rfl) l_cbc_ex4_weight_pos (by norm_num) (by norm_num) l_cbc_ex4_weight_sum.1 d
  exact H.trans_eq l_cbc_ex4_exp_exact

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_lambda (d : ℕ) (hd : 0<d) :
    1/(2*lPrimeMinSmooth hd (fun _ : Fin d=>2))<(1:ℝ)/3 ∧ (1:ℝ)/3≤1 ∧ 1/(2*((1:ℝ)/3))=3/2 := by
  obtain ⟨i,hi⟩:=(l_prime_min_spec hd (fun _ : Fin d=>2)).1
  have h : lPrimeMinSmooth hd (fun _ : Fin d=>2)=2 := hi.symm
  rw [h]
  norm_num

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
def lCBCEx4Constant : ℝ := (2*(lCBCEx4Exp-1))^((3:ℝ)/2)

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_constant_nonneg : 0≤lCBCEx4Constant :=
  Real.rpow_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr l_cbc_ex4_exp_ge_one)) _

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_minus1_rate {d p : ℕ} [hp : Fact p.Prime] (hd : 0<d)
    (a : Fin d → lCBCChoice p) (ha : lCBCEx3Greedy p d (fun _=>2) (lCBCSeqPrefix lCBCEx4Weight d) a)
    (θ : lTorus d) :
    lWeightedEDet (fun _=>2) (lCBCSeqPrefix lCBCEx4Weight d) p (lCBCApproxVector a) θ≤
      lCBCEx4Constant*((p:ℝ)-1)^(-(3/2:ℝ)) := by
  let s : Fin d → ℝ := fun _=>2
  let γ := lCBCSeqPrefix lCBCEx4Weight d
  have hs : ∀ i,1/2<s i := fun _=>by norm_num [s]
  have hg : ∀ i,0<γ i := fun i=>l_cbc_ex4_weight_pos i.val
  have hsm : ∀ i,1/2<s i*(1/3:ℝ) := fun _=>by norm_num [s]
  have hl := l_cbc_ex4_lambda d hd
  have hB := l_cbc_prod_ge_one (lam:=(1/3:ℝ)) hg hsm
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  have hp0 : 0<(p:ℝ)-1 := by linarith
  have hq : 0≤2/((p:ℝ)-1) := div_nonneg (by norm_num) hp0.le
  change lWeightedEDet s γ p (lCBCApproxVector a) θ≤_
  have H : lWeightedEDet s γ p (lCBCApproxVector a) θ≤
      ((2/((p:ℝ)-1))*(lCBCProd s γ (1/3)-1))^((3:ℝ)/2) := by
    simpa only [lCBCProd,hl.2.2] using (l_cbc_ex3_box hd hs hg (lam:=1/3) hl.1 hl.2.1 a ha θ)
  have hprod : lCBCProd s γ (1/3)≤lCBCEx4Exp := l_cbc_ex4_prod_bound d
  have he : (2/((p:ℝ)-1))*(lCBCEx4Exp-1)=(2*(lCBCEx4Exp-1))*((p:ℝ)-1)⁻¹ := by
    rw [div_eq_mul_inv]; ring
  calc
    _ ≤ ((2/((p:ℝ)-1))*(lCBCProd s γ (1/3)-1))^((3:ℝ)/2) := H
    _ ≤ ((2/((p:ℝ)-1))*(lCBCEx4Exp-1))^((3:ℝ)/2) :=
      Real.rpow_le_rpow (mul_nonneg hq (sub_nonneg.mpr hB))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hprod 1) hq) (by norm_num)
    _ = _ := by
      rw [he,lCBCEx4Constant,Real.mul_rpow (mul_nonneg (by norm_num) (sub_nonneg.mpr l_cbc_ex4_exp_ge_one))
        (inv_nonneg.mpr hp0.le),Real.rpow_neg_eq_inv_rpow]

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_p_compare {p : ℕ} [hp : Fact p.Prime] :
    ((p:ℝ)-1)^(-(3/2:ℝ))≤(2:ℝ)^((3:ℝ)/2)*(p:ℝ)^(-(3/2:ℝ)) := by
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.out.two_le
  calc
    _ ≤ ((p:ℝ)/2)^(-(3/2:ℝ)) := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    _ = ((2:ℝ)⁻¹*(p:ℝ))^(-(3/2:ℝ)) := by congr 1; ring
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)⁻¹) (Nat.cast_nonneg p),←Real.rpow_neg_eq_inv_rpow,neg_neg]

/-- Math Workspace anchor: h-b8f30319e72ef12e -/
theorem l_cbc_ex4_uniform_rate {d p : ℕ} [Fact p.Prime] (hd : 0<d)
    (a : Fin d → lCBCChoice p) (ha : lCBCEx3Greedy p d (fun _=>2) (lCBCSeqPrefix lCBCEx4Weight d) a)
    (θ : lTorus d) :
    lWeightedEDet (fun _=>2) (lCBCSeqPrefix lCBCEx4Weight d) p (lCBCApproxVector a) θ≤
      (lCBCEx4Constant*(2:ℝ)^((3:ℝ)/2))*(p:ℝ)^(-(3/2:ℝ)) := by
  calc
    _ ≤ lCBCEx4Constant*((p:ℝ)-1)^(-(3/2:ℝ)) := l_cbc_ex4_minus1_rate hd a ha θ
    _ ≤ lCBCEx4Constant*((2:ℝ)^((3:ℝ)/2)*(p:ℝ)^(-(3/2:ℝ))) :=
      mul_le_mul_of_nonneg_left (l_cbc_ex4_p_compare (p:=p)) l_cbc_ex4_constant_nonneg
    _ = _ := by ring

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeExerciseFour

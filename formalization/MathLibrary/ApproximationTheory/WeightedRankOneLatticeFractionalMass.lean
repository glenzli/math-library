import MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
import MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass

namespace MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeSpace
open MathLibrary.ApproximationTheory.PrimeLatticeWorstRisk
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalPower
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalMass
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
def lCBCA (s γ lam : ℝ) : ℝ := 2*γ^lam*(riemannZeta ((2*(s*lam):ℝ):ℂ)).re

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
theorem l_cbc_fractional_smooth {d : ℕ} (hd : 0<d) {s : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam) :
    0<lam ∧ ∀ i,1/2<s i*lam := l_frac_smooth_pos hd hs hl

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
theorem l_cbc_factor_fractional (s : ℝ) {γ : ℝ} (hg : 0<γ) (lam : ℝ) (k : ℤ) :
    (lWeightedInvFactor s γ k)^lam=lWeightedInvFactor (s*lam) (γ^lam) k := by
  by_cases hk : k=0
  · subst k
    rw [l_weighted_inv_zero,Real.one_rpow,l_weighted_inv_zero]
  · have he : -(2*s)*lam=-(2*(s*lam)) := by ring
    rw [l_weighted_inv_nonzero s γ hk,l_weighted_inv_nonzero (s*lam) (γ^lam) hk,
      Real.mul_rpow hg.le (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_mul (abs_nonneg _),he]

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
theorem l_cbc_weight_fractional {d : ℕ} (s : Fin d → ℝ) {γ : Fin d → ℝ}
    (hg : ∀ i,0<γ i) (lam : ℝ) (k : lFrequency d) :
    (lWeightedInvWeight s γ k)^lam=
      lWeightedInvWeight (fun i=>s i*lam) (fun i=>(γ i)^lam) k := by
  unfold lWeightedInvWeight
  rw [←Real.finset_prod_rpow Finset.univ (fun i=>lWeightedInvFactor (s i) (γ i) (k i))
    (fun i _=>(l_weighted_inv_pos (s i) (hg i) (k i)).le) lam]
  apply Finset.prod_congr rfl
  intro i _
  exact l_cbc_factor_fractional (s i) (hg i) lam (k i)

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
theorem l_cbc_frac_row_sum {s γ lam : ℝ} (hg : 0<γ) (hs : 1/2<s*lam) :
    Summable (fun k : ℤ=>(lWeightedInvFactor s γ k)^lam) ∧
      (∑' k : ℤ,(lWeightedInvFactor s γ k)^lam)=1+lCBCA s γ lam := by
  obtain ⟨h,H⟩:=l_weighted_inv_factor_sum hs (γ^lam)
  refine ⟨h.congr (fun k=>(l_cbc_factor_fractional s hg lam k).symm),?_⟩
  calc
    _ = ∑' k : ℤ,lWeightedInvFactor (s*lam) (γ^lam) k := tsum_congr (l_cbc_factor_fractional s hg lam)
    _ = _ := H

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
theorem l_cbc_frac_row_punctured {s γ lam : ℝ} (hg : 0<γ) (hs : 1/2<s*lam) :
    Summable (fun k : {k : ℤ // k≠0}=>(lWeightedInvFactor s γ k.val)^lam) ∧
      (∑' k : {k : ℤ // k≠0},(lWeightedInvFactor s γ k.val)^lam)=lCBCA s γ lam := by
  obtain ⟨h,H⟩:=l_cbc_frac_row_sum hg hs
  refine ⟨h.subtype _,?_⟩
  calc
    _ = (∑' k : ℤ,(lWeightedInvFactor s γ k)^lam)-(lWeightedInvFactor s γ 0)^lam :=
      l_frac_tsum_nonzero (fun k : ℤ=>(lWeightedInvFactor s γ k)^lam) h
    _ = _ := by rw [H,l_weighted_inv_zero,Real.one_rpow,add_sub_cancel_left]

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
theorem l_cbc_A_nonneg {s γ lam : ℝ} (hg : 0<γ) (hs : 1/2<s*lam) : 0≤lCBCA s γ lam := by
  rw [←(l_cbc_frac_row_punctured hg hs).2]
  exact tsum_nonneg (fun k=>Real.rpow_nonneg (l_weighted_inv_pos s hg k.val).le lam)

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
theorem l_cbc_frac_full_sum {d : ℕ} {s γ : Fin d → ℝ} {lam : ℝ}
    (hg : ∀ i,0<γ i) (hs : ∀ i,1/2<s i*lam) :
    Summable (fun k : lFrequency d=>(lWeightedInvWeight s γ k)^lam) ∧
      (∑' k : lFrequency d,(lWeightedInvWeight s γ k)^lam)=∏ i,(1+lCBCA (s i) (γ i) lam) := by
  obtain ⟨h,H⟩:=l_weighted_product_sum (s:=fun i=>s i*lam) (γ:=fun i=>(γ i)^lam)
    hs (fun i=>Real.rpow_pos_of_pos (hg i) _)
  refine ⟨h.congr (fun k=>(l_cbc_weight_fractional s hg lam k).symm),?_⟩
  calc
    _ = ∑' k : lFrequency d,lWeightedInvWeight (fun i=>s i*lam) (fun i=>(γ i)^lam) k :=
      tsum_congr (l_cbc_weight_fractional s hg lam)
    _ = _ := H

/-- Math Workspace anchor: h-24321ee40fc44a67 -/
theorem l_cbc_frac_original_parameter {d : ℕ} (hd : 0<d) {s γ : Fin d → ℝ}
    (hs : ∀ i,1/2<s i) (hg : ∀ i,0<γ i) {lam : ℝ} (hl : 1/(2*lPrimeMinSmooth hd s)<lam)
    (h1 : lam≤1) :
    0<lam ∧ lam≤1 ∧
    (∀ i, Summable (fun k : {k : ℤ // k≠0}=>(lWeightedInvFactor (s i) (γ i) k.val)^lam) ∧
      (∑' k : {k : ℤ // k≠0},(lWeightedInvFactor (s i) (γ i) k.val)^lam)=lCBCA (s i) (γ i) lam) ∧
    Summable (fun k : lFrequency d=>(lWeightedInvWeight s γ k)^lam) ∧
    (∑' k : lFrequency d,(lWeightedInvWeight s γ k)^lam)=∏ i,(1+lCBCA (s i) (γ i) lam) := by
  obtain ⟨hl0,hsm⟩:=l_cbc_fractional_smooth hd hs hl
  exact ⟨hl0,h1,fun i=>l_cbc_frac_row_punctured (hg i) (hsm i),l_cbc_frac_full_sum hg hsm⟩

end
end MathLibrary.ApproximationTheory.WeightedRankOneLatticeFractionalMass

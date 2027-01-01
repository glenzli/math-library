import MathLibrary.ApproximationTheory.PrimeLatticeFractionalRepeat
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace MathLibrary.ApproximationTheory.PrimeLatticeFractionalTail
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.PrimeLatticeFractionalRepeat
open MeasureTheory Set
open scoped Classical BigOperators Topology
noncomputable section

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_pos_tail_integral {s : ℝ} (hs : 1/2<s) {K : ℕ} (hK : 1≤K) :
    (∫ x : ℝ in Ioi (K:ℝ),x^(-(2*s)))=(K:ℝ)^(1-2*s)/(2*s-1) := by
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  rw [integral_Ioi_rpow_of_lt (by linarith : -(2*s)< -1) hK0]
  rw [show -(2*s)+1=1-2*s by ring]
  rw [show 1-2*s=-(2*s-1) by ring]
  simp only [div_neg,neg_div,neg_neg]

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_pos_tail_series {s : ℝ} (hs : 1/2<s) {K : ℕ} (hK : 1≤K) :
    (∑' n : ℕ,((K:ℝ)+(n+1:ℕ))^(-(2*s)))≤(K:ℝ)^(1-2*s)/(2*s-1) := by
  have hK0 : (0:ℝ)<K := by exact_mod_cast (show 0<K by omega)
  apply Real.tsum_le_of_sum_range_le (fun n=>Real.rpow_nonneg (by positivity) _)
  intro m
  have hanti : AntitoneOn (fun x : ℝ=>x^(-(2*s))) (Icc (K:ℝ) ((K:ℝ)+(m:ℝ))) :=
    fun x hx y _ hxy=>Real.rpow_le_rpow_of_nonpos (hK0.trans_le hx.1) hxy (by linarith)
  refine (AntitoneOn.sum_le_integral (x₀:=(K:ℝ)) (a:=m) hanti).trans ?_
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right (Nat.cast_nonneg m)),
    ←l_frac_pos_tail_integral hs hK]
  have hn : 0≤ᵐ[volume.restrict (Ioi (K:ℝ))] (fun x : ℝ=>x^(-(2*s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (hK0.trans hx).le _
  exact setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt (by linarith : -(2*s)< -1) hK0)
    hn (Filter.Eventually.of_forall fun _ hx=>hx.1)

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
def lFracCoordMask (s : ℝ) (K : ℕ) (k : ℤ) : ℝ :=
  if K<k.natAbs then lFactorInv s k else 0

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_coord_mask_nonneg (s : ℝ) (K : ℕ) (k : ℤ) :
    0≤lFracCoordMask s K k := by
  unfold lFracCoordMask
  split
  · exact inv_nonneg.mpr (l_factor_nonneg s k)
  · exact le_rfl

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_coord_mask_summable {s : ℝ} (hs : 1/2<s) (K : ℕ) :
    Summable (lFracCoordMask s K) := by
  apply (l_factorInv_summable hs).of_nonneg_of_le (l_frac_coord_mask_nonneg s K)
  intro k
  unfold lFracCoordMask
  split
  · exact le_rfl
  · exact inv_nonneg.mpr (l_factor_nonneg s k)

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_coord_mask_even (s : ℝ) (K : ℕ) : Function.Even (lFracCoordMask s K) := by
  intro k
  simp only [lFracCoordMask,Int.natAbs_neg,l_factorInv_even s k]

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_coord_mask_tsum {s : ℝ} (hs : 1/2<s) {K : ℕ} (hK : 1≤K) :
    (∑' k : ℤ,lFracCoordMask s K k)≤2*(K:ℝ)^(1-2*s)/(2*s-1) := by
  let F := lFracCoordMask s K
  let g := fun n : ℕ=>F ((n+1 : ℕ):ℤ)
  have hF : Summable F := l_frac_coord_mask_summable hs K
  have hF0 : F 0=0 := by simp [F,lFracCoordMask]
  have hg : Summable g := hF.comp_injective (i:=fun n : ℕ=>((n+1:ℕ):ℤ))
    (by
      intro x y h
      change ((x+1:ℕ):ℤ)=((y+1:ℕ):ℤ) at h
      exact Nat.succ.inj (Int.ofNat.inj h))
  have hhead : ∑ n∈Finset.range K,g n=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnot : ¬K<n+1 := by have := Finset.mem_range.mp hn; omega
    change lFracCoordMask s K ((n+1:ℕ):ℤ)=0
    rw [lFracCoordMask,Int.natAbs_natCast,if_neg hnot]
  have hshift (n : ℕ) : g (n+K)=((K:ℝ)+(n+1:ℕ))^(-(2*s)) := by
    have hn : (((n+K+1:ℕ):ℤ))≠0 := by omega
    change lFracCoordMask s K ((n+K+1:ℕ):ℤ)=_
    rw [lFracCoordMask,Int.natAbs_natCast,if_pos (by omega : K<n+K+1),
      l_factorInv_nonzero s hn,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  have he := hg.sum_add_tsum_nat_add K
  rw [hhead,zero_add] at he
  have heq : (∑' n,g n)=∑' n : ℕ,((K:ℝ)+(n+1:ℕ))^(-(2*s)) :=
    he.symm.trans (tsum_congr hshift)
  change (∑' k : ℤ,F k)≤_
  have hEven : Function.Even F := l_frac_coord_mask_even s K
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (f:=F) hEven hF,hF0,zero_add,
    tsum_pnat_eq_tsum_succ (f:=fun n : ℕ=>F (n:ℤ)),nsmul_eq_mul]
  change 2*(∑' n,g n)≤_
  rw [heq,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (l_frac_pos_tail_series hs hK) (by norm_num)

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
def lFracCoordinateOutside {d : ℕ} (j : Fin d) (K : ℕ) : Set (lFrequency d) :=
  {k | K<(k j).natAbs}

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_coord_weight_product {d : ℕ} (s : Fin d → ℝ) (j : Fin d) (K : ℕ)
    (k : lFrequency d) :
    (lFracCoordinateOutside j K).indicator (fun u=>(lWeight s u)⁻¹) k =
      ∏ i,if i=j then lFracCoordMask (s i) K (k i) else lFactorInv (s i) (k i) := by
  by_cases hk : K<(k j).natAbs
  · rw [Set.indicator_of_mem (show k∈lFracCoordinateOutside j K from hk),l_inv_product]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hij : i=j
    · subst i
      simp [lFracCoordMask,hk]
    · simp [hij]
  · rw [Set.indicator_of_notMem (show k∉lFracCoordinateOutside j K from hk)]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [lFracCoordMask,hk])

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_coord_weight_sum {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    (j : Fin d) (K : ℕ) :
    (∑' k : lFrequency d,(lFracCoordinateOutside j K).indicator (fun u=>(lWeight s u)⁻¹) k)=
      (∑' x : ℤ,lFracCoordMask (s j) K x)*
       ∏ i∈Finset.univ \ {j},(1+2*(riemannZeta ((2*s i:ℝ):ℂ)).re) := by
  let f := fun (i : Fin d) (x : ℤ)=>if i=j then lFracCoordMask (s i) K x else lFactorInv (s i) x
  have hn (i : Fin d) (x : ℤ) : 0≤f i x := by
    by_cases h : i=j
    · simp only [f,if_pos h]
      exact l_frac_coord_mask_nonneg (s i) K x
    · simp only [f,if_neg h]
      exact inv_nonneg.mpr (l_factor_nonneg (s i) x)
  have hf (i : Fin d) : Summable (f i) := by
    by_cases h : i=j
    · simpa only [f,if_pos h] using l_frac_coord_mask_summable (hs i) K
    · simpa only [f,if_neg h] using l_factorInv_summable (hs i)
  have H := (l_finite_product_sum d f hn hf).2
  have hj : (∑' x : ℤ,f j x)=∑' x : ℤ,lFracCoordMask (s j) K x := by simp [f]
  have hprod : (∏ i∈Finset.univ \ {j},∑' x : ℤ,f i x)=
      ∏ i∈Finset.univ \ {j},(1+2*(riemannZeta ((2*s i:ℝ):ℂ)).re) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i≠j := by simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hi).2
    simpa only [f,if_neg hij] using l_factorInv_tsum (hs i)
  calc
    _ = ∑' k : lFrequency d,∏ i,f i (k i) := tsum_congr (l_frac_coord_weight_product s j K)
    _ = ∏ i,∑' x : ℤ,f i x := H
    _ = _ := by
      rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem (Finset.mem_univ j),hj,hprod]

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_coord_indicator_nonneg {d : ℕ} (s : Fin d → ℝ) (j : Fin d) (K : ℕ)
    (k : lFrequency d) :
    0≤(lFracCoordinateOutside j K).indicator (fun u=>(lWeight s u)⁻¹) k := by
  by_cases hk : k∈lFracCoordinateOutside j K
  · rw [Set.indicator_of_mem hk]
    exact inv_nonneg.mpr (l_weight_pos s k).le
  · rw [Set.indicator_of_notMem hk]

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_outside_union_indicator {d : ℕ} (s : Fin d → ℝ) (K : ℕ)
    (k : lFrequency d) :
    (lFracOutsideBox d K).indicator (fun u=>(lWeight s u)⁻¹) k≤
      ∑ j,(lFracCoordinateOutside j K).indicator (fun u=>(lWeight s u)⁻¹) k := by
  by_cases hk : k∈lFracOutsideBox d K
  · rw [Set.indicator_of_mem hk]
    obtain ⟨j,hj⟩:=hk
    have H := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i : Fin d=>(lFracCoordinateOutside i K).indicator (fun u=>(lWeight s u)⁻¹) k)
      (fun i _=>l_frac_coord_indicator_nonneg s i K k) (Finset.mem_univ j)
    change (lFracCoordinateOutside j K).indicator (fun u=>(lWeight s u)⁻¹) k≤
      ∑ i,(lFracCoordinateOutside i K).indicator (fun u=>(lWeight s u)⁻¹) k at H
    rw [Set.indicator_of_mem (show k∈lFracCoordinateOutside j K from hj)] at H
    exact H
  · rw [Set.indicator_of_notMem hk]
    exact Finset.sum_nonneg (fun j _=>l_frac_coord_indicator_nonneg s j K k)

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_tail_union_sum {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i) (K : ℕ) :
    lFracFullTail s K≤
      ∑ j,∑' k : lFrequency d,(lFracCoordinateOutside j K).indicator (fun u=>(lWeight s u)⁻¹) k := by
  have hs1 (j : Fin d) := l_frac_inverse_mask_summable hs (lFracCoordinateOutside j K)
  have hs2 : Summable (fun k : lFrequency d=>
      ∑ j,(lFracCoordinateOutside j K).indicator (fun u=>(lWeight s u)⁻¹) k) :=
    summable_sum (fun j (_ : j∈Finset.univ)=>hs1 j)
  unfold lFracFullTail
  rw [tsum_subtype (lFracOutsideBox d K) (fun u=>(lWeight s u)⁻¹)]
  calc
    _ ≤ ∑' k : lFrequency d,∑ j,(lFracCoordinateOutside j K).indicator (fun u=>(lWeight s u)⁻¹) k :=
      (l_frac_inverse_mask_summable hs (lFracOutsideBox d K)).tsum_le_tsum
        (l_frac_outside_union_indicator s K) hs2
    _ = _ := Summable.tsum_finsetSum (fun j _=>hs1 j)

/-- Math Workspace anchor: h-4dae9be63c4d7480 -/
theorem l_frac_full_zeta_tail_bound {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2<s i)
    {K : ℕ} (hK : 1≤K) :
    lFracFullTail s K≤∑ j, (2*(K:ℝ)^(1-2*s j)/(2*s j-1))*
      ∏ i∈Finset.univ \ {j},(1+2*(riemannZeta ((2*s i:ℝ):ℂ)).re) := by
  refine (l_frac_tail_union_sum hs K).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [l_frac_coord_weight_sum hs j K]
  have hp : 0≤∏ i∈Finset.univ \ {j},(1+2*(riemannZeta ((2*s i:ℝ):ℂ)).re) := by
    apply Finset.prod_nonneg
    intro i _
    rw [←l_factorInv_tsum (hs i)]
    exact tsum_nonneg (fun x=>inv_nonneg.mpr (l_factor_nonneg (s i) x))
  exact mul_le_mul_of_nonneg_right (l_frac_coord_mask_tsum (hs j) hK) hp

end
end MathLibrary.ApproximationTheory.PrimeLatticeFractionalTail

import MathLibrary.AnalyticCombinatorics.UnrootedForestCount
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace MathLibrary.AnalyticCombinatorics

open Filter Asymptotics Finset ProbabilityTheory
open scoped Topology BigOperators ENNReal NNReal
noncomputable section

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestCriticalConvolution_bounds :
    ∃ C : ℝ, 0<C ∧
      (∀ k n : ℕ, 1≤k → 1≤n →
        powerTailConvPow criticalUnrootedTreeWeight k n ≤ C^(k-1)*criticalUnrootedTreeWeight n) ∧
      (∀ k : ℕ, 1≤k →
        Tendsto (fun n => powerTailConvPow criticalUnrootedTreeWeight k n / criticalUnrootedTreeWeight n)
          atTop (𝓝 ((k:ℝ)*(1/2:ℝ)^(k-1)))) := by
  have h := powerTail_convolution_lemma (u := criticalUnrootedTreeWeight)
    (c := 1/Real.sqrt (2*Real.pi)) (γ := 5/2)
    (by positivity) (by norm_num) criticalUnrootedTreeWeight_zero criticalUnrootedTreeWeight_pos
    (by
      have he : (fun n : ℕ => 1/Real.sqrt (2*Real.pi)*(n:ℝ)^(-(5/2):ℝ)) =
          unrootedTreeStirlingMain := by
        funext n
        unfold unrootedTreeStirlingMain
        rw [show (-(5/2):ℝ)=(-5/2:ℝ) by ring]
      rw [he]
      exact criticalUnrootedTreeWeight_stirling)
  simpa only [criticalUnrootedTreeWeight_mass] using h.2

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem unrootedForest_count_zero_positive (n : ℕ) (hn : 0<n) :
    unrootedForestByKCount n 0 = 0 := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : IsEmpty (UnrootedForestWithK (Fin n) 0) := ⟨fun A => by
    letI : Nonempty A.val.val.ConnectedComponent := ⟨A.val.val.connectedComponentMk (Classical.choice inferInstance)⟩
    have h : 0 < Nat.card A.val.val.ConnectedComponent := Nat.card_pos
    rw [A.property] at h
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem unrootedForestScaledCount_zero_positive (n : ℕ) (hn : 0<n) :
    unrootedForestScaledCount n 0=0 := by
  simp [unrootedForestScaledCount,unrootedForest_count_zero_positive n hn]

/-- The actual contribution (with k+1 components), divided by the critical u_n. Math Workspace anchor: h-460f0d7430e59093 -/
def forestNormalizedTerm (y : ℝ) (n k : ℕ) : ℝ :=
  y^(k+1)*unrootedForestScaledCount n (k+1)/criticalUnrootedTreeWeight n

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestNormalizedTerm_formula (y : ℝ) (n k : ℕ) :
    forestNormalizedTerm y n k =
      y^(k+1)/((k+1).factorial:ℝ) *
        (powerTailConvPow criticalUnrootedTreeWeight (k+1) n/criticalUnrootedTreeWeight n) := by
  rw [forestNormalizedTerm,unrootedForestScaledCount_convolution]
  ring

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestNormalizedTerm_zero (y : ℝ) (n k : ℕ) (h : n≤k) :
    forestNormalizedTerm y n k=0 := by
  simp [forestNormalizedTerm,unrootedForestScaledCount_of_gt n (k+1) (by omega)]

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestNormalizedTerm_limit (y : ℝ) (k : ℕ) :
    Tendsto (fun n => forestNormalizedTerm y n k) atTop
      (𝓝 (y*(y/2)^k/(k.factorial:ℝ))) := by
  obtain ⟨C,hC,hb,hl⟩ := forestCriticalConvolution_bounds
  have ht := (hl (k+1) (by omega)).const_mul (y^(k+1)/((k+1).factorial:ℝ))
  simp only [Nat.add_sub_cancel] at ht
  simp_rw [forestNormalizedTerm_formula]
  convert ht using 2
  rw [Nat.factorial_succ,Nat.cast_mul,show y/2=y*(1/2) by ring,mul_pow,pow_succ]
  have h1 : (((k+1):ℕ):ℝ) ≠ 0 := by positivity
  have h2 : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

/-- The same factorial summable majorant bounds both the contribution and its component-weighted version. Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestNormalizedTerm_bound (y : ℝ) {C : ℝ} (hC : 0<C)
    (hb : ∀ k n : ℕ, 1≤k → 1≤n →
      powerTailConvPow criticalUnrootedTreeWeight k n ≤ C^(k-1)*criticalUnrootedTreeWeight n)
    (n k : ℕ) (hn : 0<n) :
    |forestNormalizedTerm y n k| ≤ |y| * (|y| * C)^k/(k.factorial:ℝ) ∧
    |((k+1:ℕ):ℝ)*forestNormalizedTerm y n k| ≤ |y| * (|y| * C)^k/(k.factorial:ℝ) := by
  have hu := criticalUnrootedTreeWeight_pos n hn
  have hpos := powerTailConvPow_nonneg criticalUnrootedTreeWeight
    criticalUnrootedTreeWeight_nonneg (k+1) n
  have hl : powerTailConvPow criticalUnrootedTreeWeight (k+1) n/criticalUnrootedTreeWeight n ≤ C^k :=
    (div_le_iff₀ hu).mpr (by simpa only [Nat.add_sub_cancel] using hb (k+1) n (by omega) hn)
  have hr : 0 ≤ powerTailConvPow criticalUnrootedTreeWeight (k+1) n / criticalUnrootedTreeWeight n :=
    div_nonneg hpos hu.le
  have hf : 0<((k+1).factorial:ℝ) := by positivity
  have hfk : 0<(k.factorial:ℝ) := by positivity
  have hk : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (show 1≤k+1 by omega)
  simp only [forestNormalizedTerm_formula,abs_mul,abs_div,abs_pow,abs_of_pos hf,
    abs_of_nonneg (by positivity : 0≤((k+1:ℕ):ℝ)),abs_of_nonneg hpos,abs_of_pos hu]
  have hU : |y| ^ (k+1)/((k+1).factorial:ℝ) *
      (powerTailConvPow criticalUnrootedTreeWeight (k+1) n/criticalUnrootedTreeWeight n)
      ≤ |y| ^ (k+1)/((k+1).factorial:ℝ) * C^k :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have he : (((k+1:ℕ):ℝ)) * (|y| ^ (k+1)/((k+1).factorial:ℝ) * C^k)
      = |y| * (|y| * C)^k/(k.factorial:ℝ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,mul_pow,pow_succ]
    have hkne : (((k+1:ℕ):ℝ)) ≠ 0 := by positivity
    field_simp
  have hW := mul_le_mul_of_nonneg_left hU (by positivity : 0≤((k+1:ℕ):ℝ))
  rw [he] at hW
  constructor
  · exact (le_mul_of_one_le_left (by positivity : 0≤|y| ^ (k+1)/((k+1).factorial:ℝ) *
      (powerTailConvPow criticalUnrootedTreeWeight (k+1) n/criticalUnrootedTreeWeight n)) hk).trans hW
  · exact hW

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestNormalizedTerm_tsum (y : ℝ) (n : ℕ) (hn : 0<n) :
    (∑' k,forestNormalizedTerm y n k) =
      unrootedForestMarkedCoeff n y/criticalUnrootedTreeWeight n := by
  rw [tsum_eq_sum (s:=range n) (by
    intro k hk
    exact forestNormalizedTerm_zero y n k (by simpa only [Finset.mem_range,not_lt] using hk))]
  rw [unrootedForestMarkedCoeff_by_components,div_eq_mul_inv,Finset.sum_mul,Finset.sum_range_succ']
  simp only [unrootedForestScaledCount_zero_positive n hn,mul_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [forestNormalizedTerm,div_eq_mul_inv]

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestExpSeries (x : ℝ) : (∑' k : ℕ, x^k/(k.factorial:ℝ))=Real.exp x := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestMarkedCoeff_limit (y : ℝ) :
    Tendsto (fun n => unrootedForestMarkedCoeff n y/criticalUnrootedTreeWeight n)
      atTop (𝓝 (y*Real.exp (y/2))) := by
  obtain ⟨C,hC,hb,hl⟩ := forestCriticalConvolution_bounds
  have ht : Tendsto (fun n => ∑' k,forestNormalizedTerm y n k) atTop
      (𝓝 (∑' k : ℕ, y*(y/2)^k/(k.factorial:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun k => |y| * (|y| * C)^k/(k.factorial:ℝ))
    · simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (|y| * C)).mul_left |y|
    · exact forestNormalizedTerm_limit y
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      intro k
      simpa only [Real.norm_eq_abs] using (forestNormalizedTerm_bound y hC hb n k hn).1
  simp_rw [mul_div_assoc] at ht
  rw [tsum_mul_left,forestExpSeries] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact forestNormalizedTerm_tsum y n hn


/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestExpSeries_first (x : ℝ) :
    Summable (fun k : ℕ => (k:ℝ)*(x^k/(k.factorial:ℝ))) ∧
      (∑' k : ℕ, (k:ℝ)*(x^k/(k.factorial:ℝ))) = x*Real.exp x := by
  have he (k : ℕ) : ((k+1:ℕ):ℝ)*(x^(k+1)/((k+1).factorial:ℝ)) =
      x*(x^k/(k.factorial:ℝ)) := by
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have hk : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
    have hf : (k.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  have hs₁ : Summable (fun k : ℕ => ((k+1:ℕ):ℝ)*(x^(k+1)/((k+1).factorial:ℝ))) := by
    simp_rw [he]
    exact (Real.summable_pow_div_factorial x).mul_left x
  have hs := (summable_nat_add_iff (f:=fun k : ℕ => (k:ℝ)*(x^k/(k.factorial:ℝ))) 1).1 hs₁
  refine ⟨hs,?_⟩
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero,zero_mul,zero_add]
  simp_rw [he]
  rw [tsum_mul_left,forestExpSeries]

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestExpSeries_shifted_first (y : ℝ) :
    (∑' k : ℕ, ((k+1:ℕ):ℝ)*(y*(y/2)^k/(k.factorial:ℝ))) =
      y*(1+y/2)*Real.exp (y/2) := by
  let x := y/2
  let f := fun k : ℕ => x^k/(k.factorial:ℝ)
  have hs : Summable f := Real.summable_pow_div_factorial x
  have hs₁ : Summable (fun k : ℕ => (k:ℝ)*f k) := (forestExpSeries_first x).1
  have he (k : ℕ) : ((k+1:ℕ):ℝ)*(y*(y/2)^k/(k.factorial:ℝ)) =
      y*((k:ℝ)*f k+f k) := by simp only [Nat.cast_add,Nat.cast_one,f,x]; ring
  simp_rw [he]
  rw [tsum_mul_left,hs₁.tsum_add hs]
  rw [show (∑' k : ℕ,(k:ℝ)*f k) = x*Real.exp x from (forestExpSeries_first x).2,
    show (∑' k,f k)=Real.exp x from forestExpSeries x]
  dsimp [x]
  ring

/-- Math Workspace anchor: h-460f0d7430e59093 -/
def weightedForestMomentSum (n : ℕ) (y : ℝ) : ℝ :=
  ∑ A : UnrootedLabelledForest (Fin n), (Nat.card A.val.ConnectedComponent:ℝ) *
    y^Nat.card A.val.ConnectedComponent

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestMomentSum_by_components (n : ℕ) (y : ℝ) :
    weightedForestMomentSum n y =
      ∑ k ∈ range (n+1), (k:ℝ)*(unrootedForestByKCount n k:ℝ)*y^k := by
  classical
  rw [weightedForestMomentSum,← (unrootedForestEnumerate n).sum_comp
    (fun A : UnrootedLabelledForest (Fin n) => (Nat.card A.val.ConnectedComponent:ℝ)*y^Nat.card A.val.ConnectedComponent),
    Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [unrootedForestEnumerate,Equiv.coe_fn_mk]
  have he : (∑ A : UnrootedForestWithK (Fin n) k.val, (Nat.card A.val.val.ConnectedComponent:ℝ)*
      y^Nat.card A.val.val.ConnectedComponent) =
      ∑ _A : UnrootedForestWithK (Fin n) k.val, (k.val:ℝ)*y^k.val := by
    apply Finset.sum_congr rfl
    intro A _
    rw [A.property]
  rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,unrootedForestByKCount,Nat.card_eq_fintype_card]
  ring

/-- Math Workspace anchor: h-460f0d7430e59093 -/
def weightedForestMomentCoeff (n : ℕ) (y : ℝ) : ℝ :=
  weightedForestMomentSum n y * treeRho^n/(n.factorial:ℝ)

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestMomentCoeff_tsum (y : ℝ) (n : ℕ) :
    (∑' k, ((k+1:ℕ):ℝ)*forestNormalizedTerm y n k) =
      weightedForestMomentCoeff n y/criticalUnrootedTreeWeight n := by
  rw [tsum_eq_sum (s:=range n) (by
    intro k hk
    rw [forestNormalizedTerm_zero y n k (by simpa only [mem_range,not_lt] using hk),mul_zero])]
  rw [weightedForestMomentCoeff,weightedForestMomentSum_by_components,
    Finset.sum_mul,Finset.sum_div,Finset.sum_div,Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,zero_div,add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  unfold forestNormalizedTerm unrootedForestScaledCount
  ring

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestMomentCoeff_limit (y : ℝ) :
    Tendsto (fun n => weightedForestMomentCoeff n y/criticalUnrootedTreeWeight n) atTop
      (𝓝 (y*(1+y/2)*Real.exp (y/2))) := by
  obtain ⟨C,hC,hb,_⟩ := forestCriticalConvolution_bounds
  have ht : Tendsto (fun n => ∑' k, ((k+1:ℕ):ℝ)*forestNormalizedTerm y n k) atTop
      (𝓝 (∑' k, ((k+1:ℕ):ℝ)*(y*(y/2)^k/(k.factorial:ℝ)))) := by
    apply tendsto_tsum_of_dominated_convergence (bound:=fun k => |y| * (|y| * C)^k/(k.factorial:ℝ))
    · simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (|y| * C)).mul_left |y|
    · intro k
      exact (forestNormalizedTerm_limit y k).const_mul _
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      intro k
      simpa only [Real.norm_eq_abs] using (forestNormalizedTerm_bound y hC hb n k hn).2
  rw [forestExpSeries_shifted_first] at ht
  exact ht.congr (weightedForestMomentCoeff_tsum y)

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem unrootedForestWeightSum_pos (n : ℕ) {y : ℝ} (hy : 0<y) :
    0<unrootedForestWeightSum n y := by
  classical
  let A : UnrootedLabelledForest (Fin n) := ⟨⊥, SimpleGraph.isAcyclic_bot⟩
  unfold unrootedForestWeightSum
  exact Finset.sum_pos' (fun i _ => pow_nonneg hy.le _) ⟨A,mem_univ _,pow_pos hy _⟩

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem unrootedForestMarkedCoeff_pos (n : ℕ) {y : ℝ} (hy : 0<y) :
    0<unrootedForestMarkedCoeff n y := by
  unfold unrootedForestMarkedCoeff
  exact div_pos (mul_pos (unrootedForestWeightSum_pos n hy) (pow_pos treeRho_pos _)) (by positivity)

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestTotal_ratio (y : ℝ) (n : ℕ) (hn : 0<n) :
    unrootedForestWeightSum n y / (n:ℝ)^(n-2) =
      unrootedForestMarkedCoeff n y/criticalUnrootedTreeWeight n := by
  rw [unrootedForestMarkedCoeff,criticalUnrootedTreeWeight_formula n hn]
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  have hr : treeRho^n ≠ 0 := (pow_pos treeRho_pos _).ne'
  field_simp

/-- Exact total weight asymptotic for theta>0, using the actual graph sum. Math Workspace anchor: h-9bad6c3df01acc91 -/
theorem weightedForestTotal_limit (y : ℝ) :
    Tendsto (fun n => unrootedForestWeightSum n y/(n:ℝ)^(n-2))
      atTop (𝓝 (y*Real.exp (y/2))) := by
  apply (forestMarkedCoeff_limit y).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (weightedForestTotal_ratio y n hn).symm

/-- Math Workspace anchor: h-9bad6c3df01acc91 -/
theorem weightedForestTotal_asymptotic (y : ℝ) (hy : 0<y) :
    (fun n => unrootedForestWeightSum n y) ~[atTop]
      (fun n => (y*Real.exp (y/2))*(n:ℝ)^(n-2)) := by
  have hy0 : y*Real.exp (y/2) ≠ 0 := (mul_pos hy (Real.exp_pos _)).ne'
  apply (isEquivalent_iff_tendsto_one ?_).2
  · have ht := (weightedForestTotal_limit y).div_const (y*Real.exp (y/2))
    rw [div_self hy0] at ht
    apply ht.congr'
    filter_upwards with n
    simp only [Pi.div_apply]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_ne_zero hy0 (pow_ne_zero _ (by exact_mod_cast (show n≠0 by omega)))

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem uniformForestTotal_count (n : ℕ) :
    unrootedForestWeightSum n 1 = (Nat.card (UnrootedLabelledForest (Fin n)):ℝ) := by
  simp [unrootedForestWeightSum,Nat.card_eq_fintype_card]

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem uniformForestTotal_asymptotic :
    (fun n => (Nat.card (UnrootedLabelledForest (Fin n)):ℝ)) ~[atTop]
      (fun n => Real.exp (1/2)*(n:ℝ)^(n-2)) := by
  simpa only [uniformForestTotal_count,one_mul] using weightedForestTotal_asymptotic 1 (by norm_num)


/-- Actual finite graph probability: a forest receives weight theta to its actual
number of components, divided by the actual graph weight total. Math Workspace anchor: h-9bad6c3df01acc91 -/
def weightedForestGraphPMF (n : ℕ) (y : ℝ) (hy : 0<y) :
    PMF (UnrootedLabelledForest (Fin n)) :=
  PMF.ofFintype
    (fun A => ENNReal.ofReal (y^Nat.card A.val.ConnectedComponent/unrootedForestWeightSum n y))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ => div_nonneg (pow_nonneg hy.le _)
        (unrootedForestWeightSum_pos n hy).le),← Finset.sum_div,← unrootedForestWeightSum,
        div_self (unrootedForestWeightSum_pos n hy).ne']
      simp)

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestGraphPMF_real (n : ℕ) (y : ℝ) (hy : 0<y)
    (A : UnrootedLabelledForest (Fin n)) :
    (weightedForestGraphPMF n y hy A).toReal =
      y^Nat.card A.val.ConnectedComponent/unrootedForestWeightSum n y := by
  rw [weightedForestGraphPMF,PMF.ofFintype_apply,ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg hy.le _) (unrootedForestWeightSum_pos n hy).le)]

/-- Actual number-of-components law obtained by pushing forward the graph measure. Math Workspace anchor: h-9bad6c3df01acc91 -/
def weightedForestKPMF (n : ℕ) (y : ℝ) (hy : 0<y) : PMF ℕ :=
  (weightedForestGraphPMF n y hy).map (fun A => Nat.card A.val.ConnectedComponent)

/-- Math Workspace anchor: h-9bad6c3df01acc91 -/
theorem weightedForestKPMF_real (n : ℕ) (y : ℝ) (hy : 0<y) (k : ℕ) :
    (weightedForestKPMF n y hy k).toReal =
      (unrootedForestByKCount n k:ℝ)*y^k/unrootedForestWeightSum n y := by
  classical
  rw [weightedForestKPMF,PMF.map_apply,tsum_fintype,ENNReal.toReal_sum (by
    intro A hA
    split
    · exact PMF.apply_ne_top _ _
    · simp)]
  simp_rw [apply_ite ENNReal.toReal,ENNReal.toReal_zero,weightedForestGraphPMF_real]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun A : UnrootedLabelledForest (Fin n) => Nat.card A.val.ConnectedComponent = k)
    (F:=unrootedForestWithK_fintype (Fin n) k) _
    (fun A => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact eq_comm)]
  change (∑ A : UnrootedForestWithK (Fin n) k,
      y^Nat.card A.val.val.ConnectedComponent/unrootedForestWeightSum n y) = _
  have he : (∑ A : UnrootedForestWithK (Fin n) k,
      y^Nat.card A.val.val.ConnectedComponent/unrootedForestWeightSum n y) =
      ∑ _A : UnrootedForestWithK (Fin n) k,y^k/unrootedForestWeightSum n y := by
    apply Finset.sum_congr rfl
    intro A hA
    rw [A.property]
  rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,unrootedForestByKCount,Nat.card_eq_fintype_card]
  ring

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestKPMF_zero (n : ℕ) (hn : 0<n) (y : ℝ) (hy : 0<y) :
    (weightedForestKPMF n y hy 0).toReal=0 := by
  rw [weightedForestKPMF_real,unrootedForest_count_zero_positive n hn]
  simp

/-- Math Workspace anchor: h-9bad6c3df01acc91 -/
theorem weightedForestKPMF_normalized (n k : ℕ) (hn : 0<n) (y : ℝ) (hy : 0<y) :
    (weightedForestKPMF n y hy (k+1)).toReal =
      forestNormalizedTerm y n k / (unrootedForestMarkedCoeff n y / criticalUnrootedTreeWeight n) := by
  rw [weightedForestKPMF_real,forestNormalizedTerm,unrootedForestScaledCount,unrootedForestMarkedCoeff]
  have hw := (unrootedForestWeightSum_pos n hy).ne'
  have hu := (criticalUnrootedTreeWeight_pos n hn).ne'
  have hr := (pow_pos treeRho_pos n).ne'
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

/-- The true limiting law is a Poisson(y/2) count shifted by one. Math Workspace anchor: h-9bad6c3df01acc91 -/
def weightedForestShiftedPoisson (y : ℝ) (hy : 0<y) : PMF ℕ :=
  (poissonPMF ⟨y/2,by positivity⟩).map (fun k => k+1)

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestShiftedPoisson_zero (y : ℝ) (hy : 0<y) :
    weightedForestShiftedPoisson y hy 0 = 0 := by
  rw [weightedForestShiftedPoisson,PMF.map_apply]
  simp

/-- Math Workspace anchor: h-9bad6c3df01acc91 -/
theorem weightedForestShiftedPoisson_succ (y : ℝ) (hy : 0<y) (k : ℕ) :
    (weightedForestShiftedPoisson y hy (k+1)).toReal =
      Real.exp (-y/2)*(y/2)^k/(k.factorial:ℝ) := by
  rw [weightedForestShiftedPoisson,PMF.map_apply,tsum_eq_single k (by intro b hb; simp [Ne.symm hb])]
  simp only [if_true]
  rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  simp [poissonPMFReal,show -(y/2)= -y/2 by ring]

/-- Math Workspace anchor: h-9bad6c3df01acc91 -/
theorem weightedForestKPMF_pointwise (y : ℝ) (hy : 0<y) (k : ℕ) :
    Tendsto (fun n => (weightedForestKPMF n y hy k).toReal) atTop
      (𝓝 (weightedForestShiftedPoisson y hy k).toReal) := by
  cases k with
  | zero =>
      rw [weightedForestShiftedPoisson_zero,ENNReal.toReal_zero]
      apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (weightedForestKPMF_zero n hn y hy).symm
  | succ k =>
      rw [weightedForestShiftedPoisson_succ]
      have h := (forestNormalizedTerm_limit y k).div (forestMarkedCoeff_limit y)
        (mul_pos hy (Real.exp_pos _)).ne'
      have he : y*(y/2)^k/(k.factorial:ℝ)/(y*Real.exp (y/2)) =
          Real.exp (-y/2)*(y/2)^k/(k.factorial:ℝ) := by
        rw [show -y/2=-(y/2) by ring,Real.exp_neg]
        field_simp [hy.ne',Real.exp_ne_zero]
      rw [he] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (weightedForestKPMF_normalized n k hn y hy).symm


/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestPMF_real_hasSum {α : Type} (p : PMF α) :
    HasSum (fun k => (p k).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (f:=p) (by rw [p.tsum_coe]; simp)
  rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a),p.tsum_coe,ENNReal.toReal_one] at h
  exact h

/-- Math Workspace anchor: h-460f0d7430e59093 -/
def weightedForestMass (n : ℕ) (y : ℝ) (hy : 0<y) (k : ℕ) : ℝ :=
  (weightedForestKPMF n y hy k).toReal

/-- Math Workspace anchor: h-460f0d7430e59093 -/
def weightedForestLimitMass (y : ℝ) (hy : 0<y) (k : ℕ) : ℝ :=
  (weightedForestShiftedPoisson y hy k).toReal

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestMass_hasSum (n : ℕ) (y : ℝ) (hy : 0<y) :
    HasSum (weightedForestMass n y hy) 1 :=
  forestPMF_real_hasSum _

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestLimitMass_hasSum (y : ℝ) (hy : 0<y) :
    HasSum (weightedForestLimitMass y hy) 1 :=
  forestPMF_real_hasSum _

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForest_min_summable (n : ℕ) (y : ℝ) (hy : 0<y) :
    Summable (fun k => min (weightedForestMass n y hy k) (weightedForestLimitMass y hy k)) := by
  apply Summable.of_nonneg_of_le
    (fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ => min_le_right _ _) (weightedForestLimitMass_hasSum y hy).summable

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForest_min_limit (y : ℝ) (hy : 0<y) :
    Tendsto (fun n => ∑' k, min (weightedForestMass n y hy k) (weightedForestLimitMass y hy k))
      atTop (𝓝 1) := by
  rw [←(weightedForestLimitMass_hasSum y hy).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (bound:=weightedForestLimitMass y hy)
    (weightedForestLimitMass_hasSum y hy).summable
  · intro k
    simpa only [weightedForestMass,weightedForestLimitMass,min_self] using (weightedForestKPMF_pointwise y hy k).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => weightedForestLimitMass y hy k)
        atTop (𝓝 (weightedForestLimitMass y hy k)))
  · filter_upwards with n k
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (show 0≤weightedForestMass n y hy k from ENNReal.toReal_nonneg)
      (show 0≤weightedForestLimitMass y hy k from ENNReal.toReal_nonneg))]
    exact min_le_right _ _

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForest_abs_summable (n : ℕ) (y : ℝ) (hy : 0<y) :
    Summable (fun k => |weightedForestMass n y hy k-weightedForestLimitMass y hy k|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
    ((weightedForestMass_hasSum n y hy).summable.add (weightedForestLimitMass_hasSum y hy).summable)
  change |weightedForestMass n y hy k-weightedForestLimitMass y hy k| ≤
    weightedForestMass n y hy k+weightedForestLimitMass y hy k
  simpa only [abs_of_nonneg (show 0≤weightedForestMass n y hy k from ENNReal.toReal_nonneg),
    abs_of_nonneg (show 0≤weightedForestLimitMass y hy k from ENNReal.toReal_nonneg)]
    using abs_sub (weightedForestMass n y hy k) (weightedForestLimitMass y hy k)

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForest_abs_identity (n : ℕ) (y : ℝ) (hy : 0<y) :
    (∑' k, |weightedForestMass n y hy k-weightedForestLimitMass y hy k|) =
      2-2*(∑' k, min (weightedForestMass n y hy k) (weightedForestLimitMass y hy k)) := by
  have hp := weightedForestMass_hasSum n y hy
  have hq := weightedForestLimitMass_hasSum y hy
  have hm := weightedForest_min_summable n y hy
  have he (k : ℕ) : |weightedForestMass n y hy k-weightedForestLimitMass y hy k| =
      weightedForestMass n y hy k+weightedForestLimitMass y hy k-
        2*min (weightedForestMass n y hy k) (weightedForestLimitMass y hy k) := by
    rcases le_total (weightedForestMass n y hy k) (weightedForestLimitMass y hy k) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  rw [(hp.summable.add hq.summable).tsum_sub (hm.mul_left 2),
    hp.summable.tsum_add hq.summable,tsum_mul_left,hp.tsum_eq,hq.tsum_eq]
  ring

/-- Full countable distribution convergence in l1, stronger than convergence in distribution. Math Workspace anchor: h-9bad6c3df01acc91 -/
theorem weightedForest_distribution_L1 (y : ℝ) (hy : 0<y) :
    Tendsto (fun n => ∑' k, |weightedForestMass n y hy k-weightedForestLimitMass y hy k|)
      atTop (𝓝 0) := by
  simp_rw [weightedForest_abs_identity]
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).sub
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul (weightedForest_min_limit y hy))
  norm_num at h
  exact h

/-- The real expectation on the true weighted finite graph probability space. Math Workspace anchor: h-460f0d7430e59093 -/
def weightedForestMean (n : ℕ) (y : ℝ) (hy : 0<y) : ℝ :=
  ∑ A : UnrootedLabelledForest (Fin n), (Nat.card A.val.ConnectedComponent:ℝ) *
    (weightedForestGraphPMF n y hy A).toReal

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestMean_formula (n : ℕ) (y : ℝ) (hy : 0<y) :
    weightedForestMean n y hy = weightedForestMomentSum n y / unrootedForestWeightSum n y := by
  simp only [weightedForestMean,weightedForestGraphPMF_real,weightedForestMomentSum,Finset.sum_div,mul_div_assoc]

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestMean_ratio (n : ℕ) (hn : 0<n) (y : ℝ) (hy : 0<y) :
    weightedForestMean n y hy =
      (weightedForestMomentCoeff n y/criticalUnrootedTreeWeight n) /
        (unrootedForestMarkedCoeff n y/criticalUnrootedTreeWeight n) := by
  rw [weightedForestMean_formula,weightedForestMomentCoeff,unrootedForestMarkedCoeff]
  have hw := (unrootedForestWeightSum_pos n hy).ne'
  have hu := (criticalUnrootedTreeWeight_pos n hn).ne'
  have hr := (pow_pos treeRho_pos n).ne'
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestMean_limit (y : ℝ) (hy : 0<y) :
    Tendsto (fun n => weightedForestMean n y hy) atTop (𝓝 (1+y/2)) := by
  have h := (weightedForestMomentCoeff_limit y).div (forestMarkedCoeff_limit y)
    (mul_pos hy (Real.exp_pos _)).ne'
  have he : y*(1+y/2)*Real.exp (y/2)/(y*Real.exp (y/2))=1+y/2 := by
    field_simp [hy.ne',Real.exp_ne_zero]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (weightedForestMean_ratio n hn y hy).symm

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem uniformForestGraphPMF_real (n : ℕ) (A : UnrootedLabelledForest (Fin n)) :
    (weightedForestGraphPMF n 1 (by norm_num) A).toReal =
      1/(Nat.card (UnrootedLabelledForest (Fin n)):ℝ) := by
  rw [weightedForestGraphPMF_real,uniformForestTotal_count,one_pow]

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem uniformForestMean_limit :
    Tendsto (fun n => weightedForestMean n 1 (by norm_num)) atTop (𝓝 (3/2)) := by
  convert weightedForestMean_limit 1 (by norm_num) using 2; norm_num

/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem uniformForest_distribution_L1 :
    Tendsto (fun n => ∑' k, |weightedForestMass n 1 (by norm_num) k-
      weightedForestLimitMass 1 (by norm_num) k|) atTop (𝓝 0) :=
  weightedForest_distribution_L1 1 (by norm_num)


/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem forestPMF_event_real (p : PMF ℕ) (S : Set ℕ) :
    (p.toMeasure S).toReal = ∑' k, S.indicator (fun k => (p k).toReal) k := by
  classical
  rw [PMF.toMeasure_apply_eq_tsum,ENNReal.tsum_toReal_eq (by
    intro k
    by_cases hk : k∈S <;> simp [Set.indicator,hk,PMF.apply_ne_top])]
  apply tsum_congr
  intro k
  by_cases hk : k∈S <;> simp [Set.indicator,hk]

/-- Uniform error estimate for every event of the actual integer-valued probability laws. Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForest_event_error (n : ℕ) (y : ℝ) (hy : 0<y) (S : Set ℕ) :
    |((weightedForestKPMF n y hy).toMeasure S).toReal-
     ((weightedForestShiftedPoisson y hy).toMeasure S).toReal| ≤
      ∑' k, |weightedForestMass n y hy k-weightedForestLimitMass y hy k| := by
  classical
  rw [forestPMF_event_real,forestPMF_event_real]
  simp only [Set.indicator]
  have hs : Summable (fun k => if k∈S then weightedForestMass n y hy k else 0) := by
    apply Summable.of_nonneg_of_le _ _ (weightedForestMass_hasSum n y hy).summable
    · intro k; split
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · intro k; split
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
  have ht : Summable (fun k => if k∈S then weightedForestLimitMass y hy k else 0) := by
    apply Summable.of_nonneg_of_le _ _ (weightedForestLimitMass_hasSum y hy).summable
    · intro k; split
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · intro k; split
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
  change |(∑' k, if k∈S then weightedForestMass n y hy k else 0) -
    (∑' k, if k∈S then weightedForestLimitMass y hy k else 0)| ≤ _
  have hnorm := (hs.sub ht).norm
  rw [←hs.tsum_sub ht,←Real.norm_eq_abs]
  calc
    _ ≤ ∑' k, ‖(if k∈S then weightedForestMass n y hy k else 0)-
      (if k∈S then weightedForestLimitMass y hy k else 0)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := by
      apply Summable.tsum_le_tsum _ hnorm (weightedForest_abs_summable n y hy)
      intro k
      by_cases hk : k∈S <;> simp [hk,Real.norm_eq_abs]

/-- Math Workspace anchor: h-9bad6c3df01acc91 -/
theorem weightedForest_event_limit (y : ℝ) (hy : 0<y) (S : Set ℕ) :
    Tendsto (fun n => ((weightedForestKPMF n y hy).toMeasure S).toReal)
      atTop (𝓝 (((weightedForestShiftedPoisson y hy).toMeasure S).toReal)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (weightedForest_distribution_L1 y hy)
  simpa only [Real.norm_eq_abs] using weightedForest_event_error n y hy S

open MeasureTheory in
/-- Math Workspace anchor: h-460f0d7430e59093 -/
theorem weightedForestMean_integral (n : ℕ) (y : ℝ) (hy : 0<y) :
    letI : MeasurableSpace (UnrootedLabelledForest (Fin n)) := ⊤
    (∫ A : UnrootedLabelledForest (Fin n), (Nat.card A.val.ConnectedComponent:ℝ)
      ∂(weightedForestGraphPMF n y hy).toMeasure) = weightedForestMean n y hy := by
  letI : MeasurableSpace (UnrootedLabelledForest (Fin n)) := ⊤
  letI : MeasurableSingletonClass (UnrootedLabelledForest (Fin n)) := ⟨fun _ => trivial⟩
  rw [PMF.integral_eq_sum,weightedForestMean]
  apply Finset.sum_congr rfl
  intro A hA
  rw [smul_eq_mul,mul_comm]

end
end MathLibrary.AnalyticCombinatorics

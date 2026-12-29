import MathLibrary.AnalyticCombinatorics.RootedTreeTransfer
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.AnalyticCombinatorics
open Set Filter Asymptotics MeasureTheory Finset
open scoped Topology
noncomputable section

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
def treeProbability (n : ℕ) : ℝ := treeCoeff n*treeRho^n

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_nonneg (n : ℕ) : 0≤treeProbability n :=
  mul_nonneg (treeCoeff_nonneg n) (pow_nonneg treeRho_pos.le _)

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_zero : treeProbability 0=0 := by simp [treeProbability,treeCoeff]

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_summable : Summable treeProbability := treeCoeff_boundary_summable

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_sum : (∑' n, treeProbability n)=1 := by
  have h := rootedTree_rho
  unfold rootedTreeAnalytic at h
  have h' : ((∑' n,treeProbability n):ℝ) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum,Complex.ofReal_one]
    simpa only [treeProbability,Complex.ofReal_mul,Complex.ofReal_pow] using h
  exact h'

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_positive_index_sum : (∑' n : ℕ, treeProbability (n+1))=1 := by
  have hs := (summable_nat_add_iff 1).2 treeProbability_summable
  have h := hs.sum_add_tsum_nat_add'
  simpa [treeProbability_zero,treeProbability_sum] using h

/- Power-series tail with actual starting index n. -/
/-- Math Workspace anchor: h-a6552bd18319ff8d -/
def treePowerTail (beta : ℝ) (n : ℕ) : ℝ := ∑' j : ℕ, ((n+j:ℕ):ℝ)^beta

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treePowerTail_summable {beta : ℝ} (hb : beta < -1) (n : ℕ) :
    Summable (fun j : ℕ => ((n+j:ℕ):ℝ)^beta) := by
  simpa [Nat.add_comm n] using (summable_nat_add_iff n).2 (Real.summable_nat_rpow.mpr hb)

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treePowerTail_integral_bounds {beta : ℝ} (hb : beta < -1) {n : ℕ} (hn : 1≤n) :
    -(n:ℝ)^(beta+1)/(beta+1) ≤ treePowerTail beta n ∧
      treePowerTail beta n ≤ -(n:ℝ)^(beta+1)/(beta+1)+(n:ℝ)^beta := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hbeta : beta+1<0 := by linarith
  have hanti (N : ℕ) : AntitoneOn (fun x : ℝ => x^beta) (Icc (n:ℝ) ((n:ℝ)+N)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (hn'.trans_le hx.1) hxy (by linarith)
  have hIntegral (N : ℕ) :
      ∫ x in (n:ℝ)..(n:ℝ)+N, x^beta =
        (((n:ℝ)+N)^(beta+1)-(n:ℝ)^(beta+1))/(beta+1) := by
    apply integral_rpow
    right
    refine ⟨by linarith,?_⟩
    rw [uIcc_of_le (by exact le_add_of_nonneg_right (Nat.cast_nonneg N) : (n:ℝ)≤(n:ℝ)+N)]
    intro h
    exact not_le_of_gt hn' h.1
  have hlim : Tendsto (fun N : ℕ => ∫ x in (n:ℝ)..(n:ℝ)+N, x^beta)
      atTop (𝓝 (-(n:ℝ)^(beta+1)/(beta+1))) := by
    have hat : Tendsto (fun N : ℕ => (n:ℝ)+N) atTop atTop :=
      tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop
    have hl := (tendsto_rpow_neg_atTop (show 0< -(beta+1) by linarith)).comp hat
    have hl' : Tendsto (fun N : ℕ => ((n:ℝ)+N)^(beta+1)) atTop (𝓝 0) := by
      simpa [neg_neg,Function.comp_def] using hl
    have hlim' := ((hl'.sub_const ((n:ℝ)^(beta+1))).div_const (beta+1)).congr'
        (Eventually.of_forall fun N => (hIntegral N).symm)
    simpa using hlim' 
  have hs := (treePowerTail_summable hb n).hasSum.tendsto_sum_nat
  have hss := (treePowerTail_summable hb (n+1)).hasSum.tendsto_sum_nat
  have hlower : -(n:ℝ)^(beta+1)/(beta+1) ≤ treePowerTail beta n := by
    apply le_of_tendsto_of_tendsto hlim hs
    exact Eventually.of_forall fun N => by
      simpa [Nat.cast_add] using (hanti N).integral_le_sum
  have hupper : treePowerTail beta (n+1) ≤ -(n:ℝ)^(beta+1)/(beta+1) := by
    apply le_of_tendsto_of_tendsto hss hlim
    exact Eventually.of_forall fun N => by
      have he : (∑ j∈range N, ((n+1+j:ℕ):ℝ)^beta) =
          ∑ j∈range N, ((n:ℝ)+(j+1:ℕ))^beta := by
        apply sum_congr rfl
        intro j _
        push_cast
        congr 1
        ring
      change (∑ j∈range N, ((n+1+j:ℕ):ℝ)^beta) ≤ _
      rw [he]
      exact (hanti N).sum_le_integral
  have he : treePowerTail beta (n+1)+(n:ℝ)^beta=treePowerTail beta n := by
    have hsh : Summable (fun j : ℕ => ((n+(j+1):ℕ):ℝ)^beta) :=
      (summable_nat_add_iff (f:=fun j : ℕ => ((n+j:ℕ):ℝ)^beta) 1).2 (treePowerTail_summable hb n)
    have h := tsum_eq_zero_add' (f:=fun j : ℕ => ((n+j:ℕ):ℝ)^beta) hsh
    simp only [Nat.add_zero] at h
    have ht : (∑' j : ℕ, ((n+(j+1):ℕ):ℝ)^beta) = treePowerTail beta (n+1) := by
      unfold treePowerTail
      congr 1
      ext j
      congr 2
      omega
    rw [ht] at h
    change treePowerTail beta n = _ at h
    linarith
  exact ⟨hlower,by linarith⟩

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treePowerTail_error :
    (fun n : ℕ => treePowerTail (-3/2) n-2*(n:ℝ)^(-1/2:ℝ))
      =O[atTop] (fun n : ℕ => (n:ℝ)^(-3/2:ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  obtain ⟨hl,hu⟩ := treePowerTail_integral_bounds (beta:=(-3/2)) (by norm_num) hn
  norm_num at hl hu
  have h0 : 0≤ treePowerTail (-3/2) n-2*(n:ℝ)^(-1/2:ℝ) := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg h0,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul]
  linarith

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treePowerTail_remainder_bound {n : ℕ} (hn : 1≤n) :
    treePowerTail (-5/2) n ≤ 2*(n:ℝ)^(-3/2:ℝ) := by
  have h := (treePowerTail_integral_bounds (beta:=(-5/2)) (by norm_num) hn).2
  norm_num at h
  have hn' : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have h' := Real.rpow_le_rpow_of_exponent_le hn' (show (-5/2:ℝ)≤(-3/2:ℝ) by norm_num)
  have h0 := Real.rpow_nonneg (Nat.cast_nonneg n) (-3/2:ℝ)
  linarith

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
def treeTail (n : ℕ) : ℝ := ∑' j : ℕ, treeProbability (n+j)

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
def treeLeading : ℝ := 1/Real.sqrt (2*Real.pi)

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeLeading_pos : 0<treeLeading := by unfold treeLeading; positivity

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_error :
    (fun n : ℕ => treeProbability n-treeLeading*(n:ℝ)^(-3/2:ℝ))
      =O[atTop] (fun n : ℕ => (n:ℝ)^(-5/2:ℝ)) := rootedTree_normalized_transfer

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeTail_residual :
    (fun n : ℕ => treeTail n-treeLeading*treePowerTail (-3/2) n)
      =O[atTop] (fun n : ℕ => (n:ℝ)^(-3/2:ℝ)) := by
  let e := fun n : ℕ => treeProbability n-treeLeading*(n:ℝ)^(-3/2:ℝ)
  have he : Summable e := treeProbability_summable.sub
    ((Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ)< -1)).mul_left _)
  obtain ⟨C,hC⟩ := isBigO_iff.mp treeProbability_error
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  refine IsBigO.of_bound (2*|C|) ?_
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hes : Summable (fun j : ℕ => e (n+j)) := by
    simpa [Nat.add_comm n] using (summable_nat_add_iff n).2 he
  have hps : Summable (fun j : ℕ => treeProbability (n+j)) := by
    simpa [Nat.add_comm n] using (summable_nat_add_iff n).2 treeProbability_summable
  have hrs := (treePowerTail_summable (beta:=(-3/2)) (by norm_num) n).mul_left treeLeading
  have heq : treeTail n-treeLeading*treePowerTail (-3/2) n = ∑' j : ℕ, e (n+j) := by
    unfold e treeTail treePowerTail
    rw [hps.tsum_sub hrs,tsum_mul_left]
  change ‖treeTail n-treeLeading*treePowerTail (-3/2) n‖ ≤ 2*|C| *‖(n:ℝ)^(-3/2:ℝ)‖
  rw [heq,Real.norm_eq_abs ((n:ℝ)^(-3/2:ℝ)),abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  calc
    ‖∑' j : ℕ, e (n+j)‖ ≤ ∑' j : ℕ, ‖e (n+j)‖ := norm_tsum_le_tsum_norm hes.norm
    _ ≤ ∑' j : ℕ, |C| *((n+j:ℕ):ℝ)^(-5/2:ℝ) := by
      apply Summable.tsum_le_tsum _ hes.norm ((treePowerTail_summable (beta:=(-5/2)) (by norm_num) n).mul_left _)
      intro j
      have hh := hN (n+j) (hn.trans (Nat.le_add_right _ _))
      change ‖e (n+j)‖ ≤ C*‖((n+j:ℕ):ℝ)^(-5/2:ℝ)‖ at hh
      rw [Real.norm_eq_abs (((n+j:ℕ):ℝ)^(-5/2:ℝ)),abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = |C| *treePowerTail (-5/2) n := tsum_mul_left
    _ ≤ |C| *(2*(n:ℝ)^(-3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (treePowerTail_remainder_bound hn1) (abs_nonneg _)
    _ = 2*|C| *(n:ℝ)^(-3/2:ℝ) := by ring

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeTail_constant : 2*treeLeading=Real.sqrt (2/Real.pi) := by
  unfold treeLeading
  rw [Real.sqrt_div (by norm_num : 0≤(2:ℝ)),Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
  have h2 := Real.sqrt_pos.mpr (by norm_num : 0<(2:ℝ))
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeTail_error :
    (fun n : ℕ => treeTail n-Real.sqrt (2/Real.pi)*(n:ℝ)^(-1/2:ℝ))
      =O[atTop] (fun n : ℕ => (n:ℝ)^(-3/2:ℝ)) := by
  refine (treeTail_residual.add (treePowerTail_error.const_mul_left treeLeading)).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun n => by
    change treeTail n-treeLeading*treePowerTail (-3/2) n+
      treeLeading*(treePowerTail (-3/2) n-2*(n:ℝ)^(-1/2:ℝ)) =
      treeTail n-Real.sqrt (2/Real.pi)*(n:ℝ)^(-1/2:ℝ)
    rw [←treeTail_constant]
    ring

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treePower_littleO {a b : ℝ} (hab : a<b) :
    (fun n : ℕ => (n:ℝ)^a) =o[atTop] (fun n : ℕ => (n:ℝ)^b) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact fun h => False.elim ((Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) b).ne' h)
  · have h := (tendsto_rpow_neg_atTop (show 0< b-a by linarith)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    change (n:ℝ)^(-(b-a))=(n:ℝ)^a/(n:ℝ)^b
    rw [←Real.rpow_sub (by exact_mod_cast (show 0<n by omega)),show -(b-a)=a-b by ring]

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeTail_asymptotic :
    treeTail ~[atTop] (fun n : ℕ => Real.sqrt (2/Real.pi)*(n:ℝ)^(-1/2:ℝ)) := by
  apply IsLittleO.isEquivalent
  exact (treeTail_error.trans_isLittleO (treePower_littleO (by norm_num : (-3/2:ℝ)< -1/2))).const_mul_right
    (Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)).ne'

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_weighted_error :
    (fun n : ℕ => (n:ℝ)*treeProbability n-treeLeading*(n:ℝ)^(-1/2:ℝ))
      =O[atTop] (fun n : ℕ => (n:ℝ)^(-3/2:ℝ)) := by
  refine ((isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).mul treeProbability_error).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have he : (n:ℝ)*(n:ℝ)^(-3/2:ℝ)=(n:ℝ)^(-1/2:ℝ) := by
      nth_rw 1 [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_add hn']
      norm_num
    change (n:ℝ)*(treeProbability n-treeLeading*(n:ℝ)^(-3/2:ℝ)) =
      (n:ℝ)*treeProbability n-treeLeading*(n:ℝ)^(-1/2:ℝ)
    rw [mul_sub,mul_left_comm (n:ℝ),he]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change (n:ℝ)*(n:ℝ)^(-5/2:ℝ)=(n:ℝ)^(-3/2:ℝ)
    nth_rw 1 [←Real.rpow_one (n:ℝ)]
    rw [←Real.rpow_add hn']
    norm_num

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_weighted_asymptotic :
    (fun n : ℕ => (n:ℝ)*treeProbability n) ~[atTop]
      (fun n : ℕ => treeLeading*(n:ℝ)^(-1/2:ℝ)) := by
  apply IsLittleO.isEquivalent
  exact (treeProbability_weighted_error.trans_isLittleO
    (treePower_littleO (by norm_num : (-3/2:ℝ)< -1/2))).const_mul_right treeLeading_pos.ne'

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_mean_diverges :
    ¬ Summable (fun n : ℕ => (n:ℝ)*treeProbability n) := by
  intro h
  have h' := (treeProbability_weighted_asymptotic.summable_iff_nat).mp h
  have h'' := h'.mul_left treeLeading⁻¹
  have hC : treeLeading⁻¹*treeLeading=1 := inv_mul_cancel₀ treeLeading_pos.ne'
  simp only [←mul_assoc,hC,one_mul] at h''
  exact (not_lt_of_ge (by norm_num : (-1:ℝ)≤ -1/2)) (Real.summable_nat_rpow.mp h'')

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_mean_infinite :
    (∑' n : ℕ, ENNReal.ofReal ((n:ℝ)*treeProbability n))=⊤ := by
  let f : ℕ → NNReal := fun n => ⟨(n:ℝ)*treeProbability n,
    mul_nonneg (Nat.cast_nonneg _) (treeProbability_nonneg _)⟩
  have h : ¬ Summable f := by
    intro hf
    exact treeProbability_mean_diverges (NNReal.summable_coe.mpr hf)
  by_contra hne
  apply h
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  intro ht
  apply hne
  calc
    (∑' n : ℕ, ENNReal.ofReal ((n:ℝ)*treeProbability n)) =
        ∑' n : ℕ, (f n:ENNReal) := by
      congr 1
      ext n
      exact ENNReal.ofReal_eq_coe_nnreal (mul_nonneg (Nat.cast_nonneg _) (treeProbability_nonneg _))
    _ = ⊤ := ht

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_actual (n : ℕ) :
    (treeProbability n:ℂ)=(treeRho:ℂ)^n*deltaCoeff rootedTreeAnalytic n := by
  rw [rootedTree_actual_coeff,treeProbability,Complex.ofReal_mul,Complex.ofReal_pow,mul_comm]

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
def treeTailIndexEquiv (n : ℕ) : ℕ ≃ {k : ℕ // n≤k} where
  toFun j := ⟨n+j,Nat.le_add_right _ _⟩
  invFun k := (k:ℕ)-n
  left_inv j := by simp
  right_inv k := by
    apply Subtype.ext
    simp only [Nat.add_sub_of_le k.2]

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeTail_actual (n : ℕ) :
    treeTail n=∑' k : {k : ℕ // n≤k}, treeProbability k := by
  exact (treeTailIndexEquiv n).tsum_eq (fun k => treeProbability k)

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_sum_actual :
    (∑' k : {k : ℕ // 1≤k}, treeProbability k)=1 := by
  rw [←treeTail_actual]
  unfold treeTail
  simpa [Nat.add_comm 1] using treeProbability_positive_index_sum

/-- Math Workspace anchor: h-a6552bd18319ff8d -/
theorem treeProbability_mean_positive_infinite :
    (∑' k : {k : ℕ // 1≤k}, ENNReal.ofReal (((k:ℕ):ℝ)*treeProbability k))=⊤ := by
  have h := tsum_eq_zero_add' (f:=fun n : ℕ => ENNReal.ofReal ((n:ℝ)*treeProbability n))
    ENNReal.summable
  have h' : (∑' j : ℕ, ENNReal.ofReal (((j+1:ℕ):ℝ)*treeProbability (j+1)))=⊤ := by
    simpa using h.symm.trans treeProbability_mean_infinite
  rw [←(treeTailIndexEquiv 1).tsum_eq (fun k => ENNReal.ofReal (((k:ℕ):ℝ)*treeProbability k))]
  simpa [treeTailIndexEquiv,Nat.add_comm 1] using h'

end
end MathLibrary.AnalyticCombinatorics

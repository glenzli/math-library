import MathLibrary.AnalyticCombinatorics.EwensTwoMoments
import MathLibrary.AnalyticCombinatorics.FixedPointLaw
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter
open scoped Classical Topology
noncomputable section

/-- Tilted actual cycle-profile expectation, before Ewens normalization.
Math Workspace anchor: h-9a40550c889af300 -/
def ewensTiltedMoment (n : ℕ) (θ : ℝ) (k : ℕ →₀ ℕ) : ℝ :=
  ∑ m∈feasibleCycleProfiles n, (normalizedCycleProfile n m:ℝ) *
    θ^(m.sum (fun _ a => a)) * (cycleFactorialProduct m k:ℝ)

/-- Grouping by actual full cycle-profile fibers, retaining the exact weights.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensTiltedMoment_actual (n : ℕ) (θ : ℝ) (k : ℕ →₀ ℕ) :
    ewensTiltedMoment n θ k =
      (∑ σ : Equiv.Perm (Fin n), θ^(permutationComponentCount n σ)*
        (cycleFactorialProduct (cycleProfile σ) k:ℝ))/(n.factorial:ℝ) := by
  have hg := Finset.sum_fiberwise_of_maps_to'
    (s := (univ : Finset (Equiv.Perm (Fin n)))) (t := feasibleCycleProfiles n)
    (g := cycleProfile) (fun σ hσ => mem_image_of_mem _ hσ)
    (fun m => θ^(m.sum (fun _ a => a)) * (cycleFactorialProduct m k:ℝ))
  simp_rw [permutationComponentCount_total,totalCycleCount]
  rw [← hg,sum_div]
  unfold ewensTiltedMoment
  apply sum_congr rfl
  intro m hm
  rw [sum_const,nsmul_eq_mul]
  unfold normalizedCycleProfile cycleProfileCard
  push_cast
  ring

/-- Normalization for the tilt is the true total Ewens weight.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensTiltedMoment_zero (n : ℕ) (θ : ℝ) :
    ewensTiltedMoment n θ 0=ewensTotalWeight n θ/(n.factorial:ℝ) := by
  rw [ewensTiltedMoment_actual,ewensTotalWeight]
  simp_rw [cycleFactorialProduct_zero_orders,Nat.cast_one,mul_one]

/-- Full weighted marked-cycle recurrence with true profile reindexing.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensTiltedMoment_remove (n j : ℕ) (θ : ℝ) (hj0 : 0<j) (hjn : j≤n)
    (k : ℕ →₀ ℕ) :
    ewensTiltedMoment n θ (k+Finsupp.single j 1) =
      θ/(j:ℝ) * ewensTiltedMoment (n-j) θ k := by
  unfold ewensTiltedMoment
  have hf : (∑ m∈feasibleCycleProfiles n, (normalizedCycleProfile n m:ℝ) *
      θ^(m.sum (fun _ a => a)) * (cycleFactorialProduct m (k+Finsupp.single j 1):ℝ)) =
      ∑ m∈(feasibleCycleProfiles n).filter (fun m => 0<m j),
       (normalizedCycleProfile n m:ℝ)*θ^(m.sum (fun _ a => a))*(cycleFactorialProduct m (k+Finsupp.single j 1):ℝ) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hnot
    have hz : m j=0 := by
      by_contra hh
      exact hnot (mem_filter.mpr ⟨hm,Nat.pos_of_ne_zero hh⟩)
    rw [cycleFactorialProduct_add_order,hz,zero_mul,Nat.cast_zero,mul_zero]
  rw [hf,←feasibleCycleProfiles_add_single n j hj0 hjn,sum_image (fun a _ b _ h => add_right_cancel h),mul_sum]
  apply sum_congr rfl
  intro a ha
  have hmj : 0<((a+Finsupp.single j 1 : ℕ →₀ ℕ) j) := by simp [Finsupp.add_apply]
  have hs : a+Finsupp.single j 1-Finsupp.single j 1=a := add_tsub_cancel_right _ _
  have hc := normalizedCycleProfile_remove n j hjn hj0 (a+Finsupp.single j 1) hmj
  rw [hs] at hc
  have hcr := congrArg (fun x : ℚ => (x:ℝ)) hc
  push_cast at hcr
  have hsum : (a+Finsupp.single j 1 : ℕ →₀ ℕ).sum (fun _ a => a)=a.sum (fun _ a => a)+1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index]
    rfl
  rw [cycleFactorialProduct_add_order,hs,hsum,pow_succ,Nat.cast_mul,hcr]
  have hj : (j:ℝ)≠0 := by positivity
  field_simp
  simp only [Finsupp.add_apply,Pi.add_apply]
  ring

/-- Actual factorial moment specialized to marked fixed points.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensTilted_fixed (n k : ℕ) (θ : ℝ) (hk : k≤n) :
    ewensTiltedMoment n θ (Finsupp.single 1 k) =
      θ^k*ewensTotalWeight (n-k) θ/((n-k).factorial:ℝ) := by
  induction k generalizing n with
  | zero => simp [ewensTiltedMoment_zero]
  | succ k ih =>
    have he : Finsupp.single (1:ℕ) (k+1) = Finsupp.single 1 k+Finsupp.single 1 1 := by rw [Finsupp.single_add]
    rw [he,ewensTiltedMoment_remove n 1 θ (by decide) (by omega),
      ih (n-1) (by omega),show n-1-k=n-(k+1) by omega,pow_succ]
    ring

/-- Actual normalized marked fixed-point factorial moment.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensFixedFactorialMoment (n k : ℕ) (θ : ℝ) (hθ : 0<θ) (hk : k≤n) :
    (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal *
      ((cycleProfile σ 1).descFactorial k:ℝ)) =
      θ^k*(n.descFactorial k:ℝ)*ewensTotalWeight (n-k) θ/ewensTotalWeight n θ := by
  have hf (m : ℕ →₀ ℕ) : cycleFactorialProduct m (Finsupp.single 1 k) = (m 1).descFactorial k := by
    change (Finsupp.single 1 k).prod (fun j l => (m j).descFactorial l)=_
    rw [Finsupp.prod_single_index]
    exact Nat.descFactorial_zero _
  have hh := ewensTilted_fixed n k θ hk
  rw [ewensTiltedMoment_actual] at hh
  simp_rw [hf] at hh
  have hn : (n.factorial:ℝ)≠0 := by positivity
  have hn' : ((n-k).factorial:ℝ)≠0 := by positivity
  have hz := (ewensTotalWeight_pos n θ hθ).ne'
  have hfac := congrArg (fun a : ℕ => (a:ℝ)) (Nat.factorial_mul_descFactorial hk)
  push_cast at hfac
  simp_rw [ewensPermutationPMF_real]
  calc
    _ = (∑ σ : Equiv.Perm (Fin n), θ^(permutationComponentCount n σ)*
      ((cycleProfile σ 1).descFactorial k:ℝ))/ewensTotalWeight n θ := by
      rw [sum_div]
      apply sum_congr rfl
      intro σ _
      ring
    _ = _ := by
      apply (div_left_inj' hz).2
      rw [(div_eq_iff hn).mp hh,←hfac]
      field_simp

/-- Genuine event of no fixed points of the actual Ewens permutation.
Math Workspace anchor: h-9a40550c889af300 -/
def ewensNoFixedProbability (n : ℕ) (θ : ℝ) (hθ : 0<θ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal *
    (if cycleProfile σ 1=0 then 1 else 0)

/-- Exact finite alternating identity, with arbitrary cutoff n≥c.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensFixed_inclusion (n c : ℕ) (hc : c≤n) :
    (∑ k∈range (n+1), (-1:ℝ)^k*((c.descFactorial k:ℝ)/(k.factorial:ℝ))) =
      if c=0 then 1 else 0 := by
  have hchoose (k : ℕ) : (c.descFactorial k:ℝ)/(k.factorial:ℝ)=(c.choose k:ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    have h : (k.factorial:ℝ)≠0 := by positivity
    field_simp
  simp_rw [hchoose]
  have hs : (∑ k∈range (n+1), (-1:ℝ)^k*(c.choose k:ℝ)) =
      ∑ k∈range (c+1), (-1:ℝ)^k*(c.choose k:ℝ) := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k hk hnot
    have hck : c<k := by
      by_contra hn
      exact hnot (mem_range.mpr (by omega))
    rw [Nat.choose_eq_zero_of_lt hck,Nat.cast_zero,mul_zero]
  rw [hs]
  have hp := add_pow (-1:ℝ) 1 c
  simp only [one_pow,mul_one,neg_add_cancel] at hp
  rw [←hp]
  by_cases hz : c=0 <;> simp [hz]

/-- Exact finite inclusion-exclusion formula over the true weighted model.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensNoFixed_exact (n : ℕ) (θ : ℝ) (hθ : 0<θ) :
    ewensNoFixedProbability n θ hθ =
      ∑ k∈range (n+1), (-θ)^k/(k.factorial:ℝ)*
        ((n.descFactorial k:ℝ)*ewensTotalWeight (n-k) θ/ewensTotalWeight n θ) := by
  unfold ewensNoFixedProbability
  have hb (σ : Equiv.Perm (Fin n)) : cycleProfile σ 1≤n := by
    have h := cycleProfileWeight_mono (Finsupp.single_le_iff.mpr (le_refl (cycleProfile σ 1)) :
      Finsupp.single 1 (cycleProfile σ 1)≤cycleProfile σ)
    rw [cycleProfileWeight_single_general,one_mul,cycleProfileWeight_actual,Fintype.card_fin] at h
    exact h
  have hh (σ : Equiv.Perm (Fin n)) := (ewensFixed_inclusion n (cycleProfile σ 1) (hb σ)).symm
  simp_rw [hh,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have hkn : k≤n := mem_range_succ_iff.mp hk
  calc
    _ = ((-1:ℝ)^k/(k.factorial:ℝ))*
      (∑ σ : Equiv.Perm (Fin n), (ewensPermutationPMF n θ hθ σ).toReal*
        ((cycleProfile σ 1).descFactorial k:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro σ _
      ring
    _ = _ := by rw [ewensFixedFactorialMoment n k θ hθ hkn,neg_pow]; ring

/-- Ratio in the source, represented with zero outside its finite support.
Math Workspace anchor: h-9a40550c889af300 -/
def ewensFixedRatio (n k : ℕ) (θ : ℝ) : ℝ :=
  if k≤n then (n.descFactorial k:ℝ)*ewensTotalWeight (n-k) θ/ewensTotalWeight n θ else 0

/-- Ratio product formula on the feasible range, term by term.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensFixedRatio_product (n k : ℕ) (θ : ℝ) (hθ : 0<θ) (hk : k≤n) :
    ewensFixedRatio n k θ=
      ∏ i∈range k, ((n-i:ℕ):ℝ)/(θ+((n-i-1:ℕ):ℝ)) := by
  induction k with
  | zero => simp [ewensFixedRatio,(ewensTotalWeight_pos n θ hθ).ne']
  | succ k ih =>
    have hkn : k≤n := by omega
    have hnext : n-k=(n-(k+1))+1 := by omega
    have hZ : ewensTotalWeight (n-k) θ =
      ewensTotalWeight (n-(k+1)) θ*(θ+((n-k-1:ℕ):ℝ)) := by
      rw [ewensTotalWeight_rising,ewensTotalWeight_rising,hnext,prod_range_succ]
      congr 1
    rw [prod_range_succ,←ih hkn,ewensFixedRatio,if_pos hk,ewensFixedRatio,if_pos hkn,
      Nat.descFactorial_succ,Nat.cast_mul,hZ]
    have hz := (ewensTotalWeight_pos n θ hθ).ne'
    have hp : θ+((n-k-1:ℕ):ℝ)≠0 := by positivity
    field_simp

/-- Each feasible fixed-ratio factor is bounded by max(1,1/θ).
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensFixedRatio_bound (n k : ℕ) (θ : ℝ) (hθ : 0<θ) :
    0≤ewensFixedRatio n k θ ∧ ewensFixedRatio n k θ≤(max 1 θ⁻¹)^k := by
  by_cases hk : k≤n
  · rw [ewensFixedRatio_product n k θ hθ hk]
    have hnon (i : ℕ) : 0≤((n-i:ℕ):ℝ)/(θ+((n-i-1:ℕ):ℝ)) := by positivity
    refine ⟨prod_nonneg (fun i _ => hnon i),?_⟩
    calc
      _ ≤ ∏ _i∈range k, max 1 θ⁻¹ := by
        apply prod_le_prod (fun i _ => hnon i)
        intro i hi
        have hx : 1≤n-i := by have := mem_range.mp hi; omega
        have hcast : ((n-i:ℕ):ℝ)=((n-i-1:ℕ):ℝ)+1 := by exact_mod_cast (show n-i=(n-i-1)+1 by omega)
        have hp : 0<θ+((n-i-1:ℕ):ℝ) := by positivity
        rw [hcast]
        by_cases h : 1≤θ
        · apply (div_le_iff₀ hp).2
          have hmax := le_max_left (1:ℝ) θ⁻¹
          nlinarith [mul_le_mul_of_nonneg_right hmax hp.le]
        · have hmax := le_max_right (1:ℝ) θ⁻¹
          have hθ' : θ≤1 := le_of_not_ge h
          have hinv : 1≤θ⁻¹ := (one_le_inv₀ hθ).2 hθ'
          apply (div_le_iff₀ hp).2
          have hh := mul_le_mul_of_nonneg_right hmax hp.le
          have hx' := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (n-i-1))
          have hprod := inv_mul_cancel₀ hθ.ne'
          nlinarith
      _ = _ := by simp
  · rw [ewensFixedRatio,if_neg hk]
    exact ⟨le_rfl,pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _⟩

/-- For fixed k the genuine ratio tends to one.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensFixedRatio_limit (k : ℕ) (θ : ℝ) (hθ : 0<θ) :
    Tendsto (fun n => ewensFixedRatio n k θ) atTop (𝓝 1) := by
  have hfac (i : ℕ) :
      Tendsto (fun n : ℕ => ((n-i:ℕ):ℝ)/(θ+((n-i-1:ℕ):ℝ))) atTop (𝓝 1) := by
    have hs : Tendsto (fun n : ℕ => ((n-i-1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat 1).comp (tendsto_sub_atTop_nat i))
    have ht : Tendsto (fun n : ℕ => (θ-1)/(θ+((n-i-1:ℕ):ℝ))) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ θ hs).const_div_atTop _
    have hu : Tendsto (fun n : ℕ => 1-(θ-1)/(θ+((n-i-1:ℕ):ℝ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub ht
    apply hu.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    have hcast : ((n-i:ℕ):ℝ)=((n-i-1:ℕ):ℝ)+1 := by exact_mod_cast (show n-i=(n-i-1)+1 by omega)
    rw [hcast]
    have hp : θ+((n-i-1:ℕ):ℝ)≠0 := by positivity
    field_simp
    ring
  have hp : Tendsto (fun n : ℕ => ∏ i∈range k, ((n-i:ℕ):ℝ)/(θ+((n-i-1:ℕ):ℝ))) atTop (𝓝 1) := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [prod_range_succ,mul_one] using ih.mul (hfac k)
  apply hp.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (ewensFixedRatio_product n k θ hθ hn).symm

/-- Actual no-fixed-point probability tends to the stated exp(-θ),
via exact finite inclusion-exclusion and a common summable majorant.
Math Workspace anchor: h-9a40550c889af300 -/
theorem ewensNoFixed_limit (θ : ℝ) (hθ : 0<θ) :
    Tendsto (fun n => ewensNoFixedProbability n θ hθ) atTop (𝓝 (Real.exp (-θ))) := by
  let b : ℝ := θ*max 1 θ⁻¹
  let a := fun n k : ℕ => (-θ)^k/(k.factorial:ℝ)*ewensFixedRatio n k θ
  have hs : Summable (fun k => b^k/(k.factorial:ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp b).summable
  have ht : Tendsto (fun n => ∑' k, a n k) atTop (𝓝 (∑' k, (-θ)^k/(k.factorial:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro k
      simpa [a] using (ewensFixedRatio_limit k θ hθ).const_mul ((-θ)^k/(k.factorial:ℝ))
    · exact Eventually.of_forall fun n k => by
        have h := ewensFixedRatio_bound n k θ hθ
        rw [Real.norm_eq_abs,show a n k=(-θ)^k/(k.factorial:ℝ)*ewensFixedRatio n k θ by rfl,
          abs_mul,abs_div,abs_pow,abs_neg,abs_of_pos hθ,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg h.1]
        calc
          _ ≤ θ^k/(k.factorial:ℝ)*(max 1 θ⁻¹)^k := mul_le_mul_of_nonneg_left h.2 (by positivity)
          _ = _ := by dsimp [b]; rw [mul_pow]; ring
  have he : (∑' k : ℕ, (-θ)^k/(k.factorial:ℝ))=Real.exp (-θ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-θ)).tsum_eq
  rw [he] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n => by
    change (∑' k, a n k)=ewensNoFixedProbability n θ hθ
    rw [ewensNoFixed_exact n θ hθ,tsum_eq_sum (s := range (n+1))]
    · apply sum_congr rfl
      intro k hk
      simp [a,ewensFixedRatio,mem_range_succ_iff.mp hk]
    · intro k hk
      have hkn : ¬ k≤n := fun h => hk (mem_range_succ_iff.mpr h)
      simp [a,ewensFixedRatio,hkn]
end
end MathLibrary.AnalyticCombinatorics

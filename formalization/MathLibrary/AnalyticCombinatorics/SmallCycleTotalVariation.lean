import MathLibrary.AnalyticCombinatorics.SmallCyclePointwise
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Normed.Group.Tannery

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Equiv Filter ProbabilityTheory
open scoped Classical Topology ENNReal NNReal

/-- The actual fixed finite vector of positive-length counts. 
Math Workspace anchor: h-5532d5de36774960
-/
noncomputable def smallCycleVector (n r : ℕ) (σ : Equiv.Perm (Fin n)) : Fin r → ℕ :=
  fun i => cycleProfile σ (i.val+1)

/-- A vector of counts indexed by 1,...,r as a true finitely supported profile. 
Math Workspace anchor: h-5532d5de36774960
-/
noncomputable def vectorCycleProfile (r : ℕ) (v : Fin r → ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Icc 1 r)
    (fun j => if h : j∈Icc 1 r then v ⟨j-1,by have := mem_Icc.mp h; omega⟩ else 0)
    (by intro j hj; by_contra hn; exact hj (dif_neg hn))

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem vectorCycleProfile_support (r : ℕ) (v : Fin r → ℕ) :
    (vectorCycleProfile r v).support⊆Icc 1 r :=
  Finsupp.support_onFinset_subset

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem vectorCycleProfile_apply_fin (r : ℕ) (v : Fin r → ℕ) (i : Fin r) :
    vectorCycleProfile r v (i.val+1)=v i := by
  have hi : i.val+1∈Icc 1 r := mem_Icc.mpr ⟨by omega,by have := i.isLt; omega⟩
  unfold vectorCycleProfile
  rw [Finsupp.onFinset_apply,dif_pos hi]
  congr 1

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycleVector_event_iff (n r : ℕ) (v : Fin r → ℕ) (σ : Equiv.Perm (Fin n)) :
    smallCycleMatches r (vectorCycleProfile r v) (cycleProfile σ) ↔
      smallCycleVector n r σ=v := by
  constructor
  · intro h
    funext i
    have hi : i.val+1∈Icc 1 r := mem_Icc.mpr ⟨by omega,by have := i.isLt; omega⟩
    simpa [smallCycleVector,vectorCycleProfile_apply_fin] using h (i.val+1) hi
  · intro he j hj
    let i : Fin r := ⟨j-1,by have := mem_Icc.mp hj; omega⟩
    have hi : i.val+1=j := by dsimp [i]; have := mem_Icc.mp hj; omega
    have h := congrFun he i
    rw [smallCycleVector,hi] at h
    rw [← hi,vectorCycleProfile_apply_fin,hi,h]

/-- The actual law on the full count-vector space, using genuine uniform permutations. 
Math Workspace anchor: h-5532d5de36774960
-/
noncomputable def smallCycleVectorMass (n r : ℕ) (v : Fin r → ℕ) : ℝ :=
  smallCycleProbability n r (vectorCycleProfile r v)

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycleVectorMass_finite_average (n r : ℕ) (v : Fin r → ℕ) :
    smallCycleVectorMass n r v =
      ∑ σ : Equiv.Perm (Fin n), if v=smallCycleVector n r σ then 1/(n.factorial:ℝ) else 0 := by
  unfold smallCycleVectorMass smallCycleProbability cycleProfileExpectation
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [smallCycleVector_event_iff]
  by_cases h : smallCycleVector n r σ=v
  · simp [h]
  · have h' : v≠smallCycleVector n r σ := Ne.symm h
    simp [h,h']

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycleVectorMass_nonneg (n r : ℕ) (v : Fin r → ℕ) : 0≤smallCycleVectorMass n r v := by
  rw [smallCycleVectorMass_finite_average]
  apply Finset.sum_nonneg
  intro σ _
  split_ifs <;> positivity

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycleVectorMass_hasSum (n r : ℕ) :
    HasSum (smallCycleVectorMass n r) 1 := by
  have h := hasSum_sum (s := (univ : Finset (Equiv.Perm (Fin n))))
    (f := fun (σ : Equiv.Perm (Fin n)) (v : Fin r → ℕ) => if v=smallCycleVector n r σ then (1/(n.factorial:ℝ)) else 0)
    (fun σ _ => hasSum_ite_eq (smallCycleVector n r σ) (1/(n.factorial:ℝ)))
  have hs : (∑ _σ : Equiv.Perm (Fin n), (1/(n.factorial:ℝ)))=1 := by
    simp [Fintype.card_perm,Nat.factorial_ne_zero]
  rw [hs] at h
  convert h using 1
  funext v
  exact smallCycleVectorMass_finite_average n r v

/-- Math Workspace anchor: h-5532d5de36774960 -/
noncomputable def smallCycleVectorPMF (n r : ℕ) : PMF (Fin r → ℕ) :=
  ⟨fun v => ENNReal.ofReal (smallCycleVectorMass n r v),by
    have h := smallCycleVectorMass_hasSum n r
    have hs : (∑' v, ENNReal.ofReal (smallCycleVectorMass n r v))=1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (smallCycleVectorMass_nonneg n r) h.summable,h.tsum_eq]
      norm_num
    rw [← hs]
    exact ENNReal.summable.hasSum⟩

/-- Iterated actual product sum on finite vectors of natural numbers.
The unrestricted count space is countable, not an artificially bounded truncation. 
Math Workspace anchor: h-5532d5de36774960
-/
theorem ennreal_tsum_fin_vector_product (r : ℕ) (f : Fin r → ℕ → ℝ≥0∞) :
    (∑' v : Fin r → ℕ, ∏ i, f i (v i))=∏ i, ∑' k, f i k := by
  induction r with
  | zero =>
    letI : Unique (Fin 0 → ℕ) := ⟨⟨fun i => Fin.elim0 i⟩,fun v => funext fun i => Fin.elim0 i⟩
    simp
  | succ r ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (r+1) => ℕ)).tsum_eq,
      Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ]
    change (∑' p : ℕ × (Fin r → ℕ),
      f 0 p.1 * ∏ i : Fin r, f i.succ (p.2 i)) =_
    rw [@ENNReal.tsum_prod ℕ (Fin r → ℕ) (fun k v => f 0 k * ∏ i : Fin r, f i.succ (v i))]
    simp_rw [ENNReal.tsum_mul_left,ih]
    rw [ENNReal.tsum_mul_right]

/-- Math Workspace anchor: h-5532d5de36774960 -/
noncomputable def cyclePoissonRate {r : ℕ} (i : Fin r) : ℝ≥0 :=
  ((i.val+1:ℕ):ℝ≥0)⁻¹

/-- Math Workspace anchor: h-5532d5de36774960 -/
noncomputable def cyclePoissonWeight (r : ℕ) (v : Fin r → ℕ) : ℝ≥0∞ :=
  ∏ i, poissonPMF (cyclePoissonRate i) (v i)

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem cyclePoissonWeight_total (r : ℕ) :
    (∑' v : Fin r → ℕ, cyclePoissonWeight r v)=1 := by
  unfold cyclePoissonWeight
  rw [ennreal_tsum_fin_vector_product]
  simp only [PMF.tsum_coe,Finset.prod_const_one]

/-- Actual normalized joint law of the independent Poisson vector. 
Math Workspace anchor: h-5532d5de36774960
-/
noncomputable def cyclePoissonPMF (r : ℕ) : PMF (Fin r → ℕ) :=
  ⟨cyclePoissonWeight r,by
    rw [← cyclePoissonWeight_total r]
    exact ENNReal.summable.hasSum⟩

/-- Math Workspace anchor: h-5532d5de36774960 -/
noncomputable def cyclePoissonRealMass (r : ℕ) (v : Fin r → ℕ) : ℝ :=
  (cyclePoissonWeight r v).toReal

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem cyclePoissonRealMass_product (r : ℕ) (v : Fin r → ℕ) :
    cyclePoissonRealMass r v =
      ∏ i : Fin r, Real.exp (-((i.val+1:ℕ):ℝ)⁻¹)*
        (((i.val+1:ℕ):ℝ)⁻¹)^(v i)/((v i).factorial:ℝ) := by
  rw [cyclePoissonRealMass,cyclePoissonWeight,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  simp [poissonPMFReal,cyclePoissonRate]

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem cyclePoissonRealMass_hasSum (r : ℕ) :
    HasSum (cyclePoissonRealMass r) 1 := by
  have hN : (∑' v : Fin r→ℕ,cyclePoissonWeight r v)≠⊤ := by
    rw [cyclePoissonWeight_total]
    simp
  have h := ENNReal.hasSum_toReal hN
  rw [← ENNReal.tsum_toReal_eq (fun v =>
      ENNReal.ne_top_of_tsum_ne_top hN v),cyclePoissonWeight_total] at h
  simpa [cyclePoissonRealMass] using h

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem cyclePoissonRealMass_nonneg (r : ℕ) (v : Fin r → ℕ) :
    0≤cyclePoissonRealMass r v := ENNReal.toReal_nonneg

/-- True joint event fixing any subset of coordinates factors exactly into
the corresponding Poisson marginal point masses. 
Math Workspace anchor: h-5532d5de36774960
-/
theorem cyclePoisson_independent (r : ℕ) (S : Finset (Fin r)) (a : Fin r → ℕ) :
    (∑' v : Fin r → ℕ, if ∀ i ∈ S, v i=a i then cyclePoissonWeight r v else 0) =
      ∏ i ∈ S, poissonPMF (cyclePoissonRate i) (a i) := by
  let f : Fin r → ℕ → ℝ≥0∞ := fun i k =>
    if i∈S then (if k=a i then poissonPMF (cyclePoissonRate i) k else 0)
    else poissonPMF (cyclePoissonRate i) k
  have he (v : Fin r → ℕ) :
      (if ∀ i ∈ S, v i=a i then cyclePoissonWeight r v else 0)=∏ i, f i (v i) := by
    by_cases h : ∀ i ∈ S, v i=a i
    · rw [if_pos h,cyclePoissonWeight]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈S <;> simp [f,hi,h]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,hne⟩ := h
      symm
      apply Finset.prod_eq_zero (mem_univ i)
      simp [f,hi,hne]
  simp_rw [he]
  rw [ennreal_tsum_fin_vector_product]
  have hf (i : Fin r) : (∑' k, f i k) =
      if i∈S then poissonPMF (cyclePoissonRate i) (a i) else 1 := by
    by_cases hi : i∈S
    · simp only [f,hi,if_true,tsum_ite_eq]
    · simp [f,hi,PMF.tsum_coe]
  rw [show (∏ i : Fin r, ∑' k, f i k) =
      ∏ i : Fin r, if i∈S then poissonPMF (cyclePoissonRate i) (a i) else 1 by
      exact Finset.prod_congr rfl (fun i _ => hf i),Finset.prod_ite_mem,univ_inter]

/-- Independence for arbitrary coordinate sets, not merely singleton
events; each unrestricted coordinate has total mass one. 
Math Workspace anchor: h-5532d5de36774960
-/
theorem cyclePoisson_independent_sets (r : ℕ) (S : Finset (Fin r)) (A : Fin r → Set ℕ) :
    (∑' v : Fin r → ℕ, if ∀ i ∈ S, v i∈A i then cyclePoissonWeight r v else 0) =
      ∏ i ∈ S, ∑' k, if k∈A i then poissonPMF (cyclePoissonRate i) k else 0 := by
  let f : Fin r → ℕ → ℝ≥0∞ := fun i k =>
    if i∈S then (if k∈A i then poissonPMF (cyclePoissonRate i) k else 0)
    else poissonPMF (cyclePoissonRate i) k
  have he (v : Fin r → ℕ) :
      (if ∀ i ∈ S, v i∈A i then cyclePoissonWeight r v else 0)=∏ i, f i (v i) := by
    by_cases h : ∀ i ∈ S, v i∈A i
    · rw [if_pos h,cyclePoissonWeight]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈S <;> simp [f,hi,h]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i,hi,hne⟩ := h
      symm
      apply Finset.prod_eq_zero (mem_univ i)
      simp [f,hi,hne]
  simp_rw [he]
  rw [ennreal_tsum_fin_vector_product]
  have hf (i : Fin r) : (∑' k, f i k) =
      if i∈S then (∑' k, if k∈A i then poissonPMF (cyclePoissonRate i) k else 0) else 1 := by
    by_cases hi : i∈S
    · simp only [f,hi,if_true]
    · simp [f,hi,PMF.tsum_coe]
  rw [show (∏ i : Fin r, ∑' k, f i k) =
      ∏ i : Fin r, if i∈S then (∑' k, if k∈A i then poissonPMF (cyclePoissonRate i) k else 0) else 1 by
      exact Finset.prod_congr rfl (fun i _ => hf i),Finset.prod_ite_mem,univ_inter]

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem cyclePoisson_marginal (r : ℕ) (i : Fin r) (k : ℕ) :
    (∑' v : Fin r → ℕ, if v i=k then cyclePoissonWeight r v else 0) =
      poissonPMF (cyclePoissonRate i) k := by
  simpa using cyclePoisson_independent r {i} (fun _ => k)

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem vectorPoisson_product_alignment (r : ℕ) (v : Fin r → ℕ) :
    (∏ j ∈ Icc 1 r, Real.exp (-(j:ℝ)⁻¹)*
      ((j:ℝ)⁻¹)^(vectorCycleProfile r v j)/(((vectorCycleProfile r v j).factorial):ℝ)) =
      cyclePoissonRealMass r v := by
  rw [cyclePoissonRealMass_product]
  symm
  apply Finset.prod_bij (fun i _ => i.val+1)
  · intro i _
    exact mem_Icc.mpr ⟨by omega,by have := i.isLt; omega⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro j hj
    refine ⟨⟨j-1,by have := mem_Icc.mp hj; omega⟩,mem_univ _,?_⟩
    have := mem_Icc.mp hj
    simp only
    omega
  · intro i _
    rw [vectorCycleProfile_apply_fin]

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycleVector_pointwise (r : ℕ) (v : Fin r → ℕ) :
    Tendsto (fun n => smallCycleVectorMass n r v) atTop
      (𝓝 (cyclePoissonRealMass r v)) := by
  have h := smallCycleProbability_pointwise_poisson r (vectorCycleProfile r v)
    (vectorCycleProfile_support r v)
  rw [vectorPoisson_product_alignment] at h
  exact h


/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycleVectorPMF_toReal (n r : ℕ) (v : Fin r → ℕ) :
    (smallCycleVectorPMF n r v).toReal=smallCycleVectorMass n r v :=
  ENNReal.toReal_ofReal (smallCycleVectorMass_nonneg n r v)

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem cyclePoissonPMF_toReal (r : ℕ) (v : Fin r → ℕ) :
    (cyclePoissonPMF r v).toReal=cyclePoissonRealMass r v := rfl

/-- Exactly the half-l1 distance on the full count-vector space, as in the text. 
Math Workspace anchor: h-5532d5de36774960
-/
noncomputable def smallCycleTotalVariation (n r : ℕ) : ℝ :=
  (1/2:ℝ)*∑' v : Fin r → ℕ,
    |(smallCycleVectorPMF n r v).toReal-(cyclePoissonPMF r v).toReal|

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycle_min_summable (n r : ℕ) :
    Summable (fun v : Fin r → ℕ => min (smallCycleVectorMass n r v) (cyclePoissonRealMass r v)) := by
  apply Summable.of_nonneg_of_le
    (fun v => le_min (smallCycleVectorMass_nonneg n r v) (cyclePoissonRealMass_nonneg r v))
    (fun v => min_le_right _ _)
    (cyclePoissonRealMass_hasSum r).summable

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycle_min_tendsto (r : ℕ) :
    Tendsto (fun n => ∑' v : Fin r → ℕ, min (smallCycleVectorMass n r v)
      (cyclePoissonRealMass r v)) atTop (𝓝 1) := by
  rw [← (cyclePoissonRealMass_hasSum r).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence (bound := cyclePoissonRealMass r)
    (cyclePoissonRealMass_hasSum r).summable
  · intro v
    simpa only [min_self] using (smallCycleVector_pointwise r v).min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => cyclePoissonRealMass r v) atTop
        (𝓝 (cyclePoissonRealMass r v)))
  · filter_upwards with n v
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (smallCycleVectorMass_nonneg n r v)
      (cyclePoissonRealMass_nonneg r v))]
    exact min_le_right _ _

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycle_abs_sum_identity (n r : ℕ) :
    (∑' v : Fin r → ℕ, |smallCycleVectorMass n r v-cyclePoissonRealMass r v|)=
      2-2*(∑' v : Fin r → ℕ, min (smallCycleVectorMass n r v) (cyclePoissonRealMass r v)) := by
  have hp := smallCycleVectorMass_hasSum n r
  have hq := cyclePoissonRealMass_hasSum r
  have hm := smallCycle_min_summable n r
  have he (v : Fin r → ℕ) :
      |smallCycleVectorMass n r v-cyclePoissonRealMass r v|=
        smallCycleVectorMass n r v+cyclePoissonRealMass r v-
          2*min (smallCycleVectorMass n r v) (cyclePoissonRealMass r v) := by
    rcases le_total (smallCycleVectorMass n r v) (cyclePoissonRealMass r v) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [he]
  rw [(hp.summable.add hq.summable).tsum_sub (hm.mul_left 2),
    hp.summable.tsum_add hq.summable,tsum_mul_left,hp.tsum_eq,hq.tsum_eq]
  ring

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycleTV_abs_summable (n r : ℕ) :
    Summable (fun v : Fin r → ℕ =>
      |(smallCycleVectorPMF n r v).toReal-(cyclePoissonPMF r v).toReal|) := by
  simp_rw [smallCycleVectorPMF_toReal,cyclePoissonPMF_toReal]
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => ?_)
    ((smallCycleVectorMass_hasSum n r).summable.add (cyclePoissonRealMass_hasSum r).summable)
  calc
    _ ≤ |smallCycleVectorMass n r v|+|cyclePoissonRealMass r v| := abs_sub _ _
    _ = _ := by rw [abs_of_nonneg (smallCycleVectorMass_nonneg n r v),
      abs_of_nonneg (cyclePoissonRealMass_nonneg r v)]

/-- Math Workspace anchor: h-5532d5de36774960 -/
theorem smallCycleTV_eq_one_sub_min (n r : ℕ) :
    smallCycleTotalVariation n r =
      1-∑' v : Fin r → ℕ, min (smallCycleVectorMass n r v) (cyclePoissonRealMass r v) := by
  unfold smallCycleTotalVariation
  simp_rw [smallCycleVectorPMF_toReal,cyclePoissonPMF_toReal]
  rw [smallCycle_abs_sum_identity]
  ring

/-- Full original theorem 7.5: actual fixed-dimensional finite-permutation
law converges in total variation to the actual independent Poisson product law.
All count vectors, including arbitrarily large entries, occur in the ambient space. 
Math Workspace anchor: h-5532d5de36774960
-/
theorem smallCycle_totalVariation_tendsto (r : ℕ) :
    Tendsto (fun n => smallCycleTotalVariation n r) atTop (𝓝 0) := by
  simp_rw [smallCycleTV_eq_one_sub_min]
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub
    (smallCycle_min_tendsto r)
  simpa using h

end MathLibrary.AnalyticCombinatorics

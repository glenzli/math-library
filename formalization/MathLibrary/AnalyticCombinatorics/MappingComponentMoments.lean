import MathLibrary.AnalyticCombinatorics.MappingConditionalPermutation
import MathLibrary.AnalyticCombinatorics.MappingThreePointLaw
import MathLibrary.AnalyticCombinatorics.CycleTypeSizeBiased
import MathLibrary.AnalyticCombinatorics.TotalCycleBernoulli

namespace MathLibrary.AnalyticCombinatorics
open Function Finset SimpleGraph Set Equiv
open scoped Classical ENNReal
noncomputable section

/-- Actual permutation graph connectivity equals the genuine orbit relation.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem permutationReachable_sameCycle (m : ℕ) (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    (mappingGraph (σ : Fin m → Fin m)).Reachable i j ↔ σ.SameCycle i j := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Perm.SameCycle.refl _ _
    | tail _ hadj ih =>
      apply ih.trans
      rcases hadj.2 with h|h
      · rw [←h]
        exact Perm.SameCycle.rfl.apply_right
      · rw [←h]
        exact Perm.SameCycle.rfl.apply_left
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    have hk' : (σ : Fin m → Fin m)^[k] i=j := by
      simpa only [Perm.coe_pow] using hk
    rw [←hk']
    exact mappingGraph_iterate _ _ _

/-- Distinguish actual singleton cycles and nontrivial cycle factors.
Math Workspace anchor: h-c5dea809ce231bb8 -/
def permutationCycleAt (m : ℕ) (σ : Equiv.Perm (Fin m)) (i : Fin m) : ActualCycles σ :=
  if h : σ i=i then Sum.inl ⟨i,h⟩
  else Sum.inr ⟨σ.cycleOf i, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr h)⟩

/-- Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem permutationCycleAt_eq (m : ℕ) (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    permutationCycleAt m σ i=permutationCycleAt m σ j ↔ σ.SameCycle i j := by
  by_cases hi : σ i=i <;> by_cases hj : σ j=j
  · simp only [permutationCycleAt,dif_pos hi,dif_pos hj,Sum.inl.injEq,Subtype.mk.injEq]
    exact ⟨fun h => h.sameCycle σ, fun h => h.eq_of_left hi⟩
  · simp only [permutationCycleAt,dif_pos hi,dif_neg hj,Sum.inl_ne_inr,false_iff]
    intro h
    have he := h.eq_of_left hi
    subst j
    exact hj hi
  · simp only [permutationCycleAt,dif_neg hi,dif_pos hj,Sum.inr_ne_inl,false_iff]
    intro h
    have he := h.symm.eq_of_left hj
    subst j
    exact hi hj
  · simp only [permutationCycleAt,dif_neg hi,dif_neg hj,Sum.inr.injEq,Subtype.mk.injEq]
    exact (Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Perm.mem_support.mpr hi) (Perm.mem_support.mpr hj)).symm

/-- Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem permutationCycleAt_surjective (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    Surjective (permutationCycleAt m σ) := by
  intro c
  cases c with
  | inl x =>
      have hx : σ x.val=x.val := x.property
      exact ⟨x.val, by simp [permutationCycleAt,hx]⟩
  | inr c =>
      have hc := (Perm.mem_cycleFactorsFinset_iff.mp c.property).1
      obtain ⟨a,ha⟩ : c.val.support.Nonempty := Finset.card_pos.mp
        (by have := hc.two_le_card_support; omega)
      have hna : σ a≠a := Perm.mem_support.mp (Perm.mem_cycleFactorsFinset_support_le c.property ha)
      have he : c.val=σ.cycleOf a := (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.property _).mpr ha
      refine ⟨a,?_⟩
      simp only [permutationCycleAt,dif_neg hna,Sum.inr.injEq]
      exact Subtype.ext he.symm

/-- Actual connected components correspond to actual individual cycles.
Math Workspace anchor: h-c5dea809ce231bb8 -/
def permutationComponentCycleEquiv (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (mappingGraph (σ : Fin m → Fin m)).ConnectedComponent ≃ ActualCycles σ :=
  Equiv.ofBijective (Quot.lift (permutationCycleAt m σ)
    (fun i j h => (permutationCycleAt_eq m σ i j).2 ((permutationReachable_sameCycle m σ i j).1 h)))
    (by
      constructor
      · intro a b h
        induction a using Quot.inductionOn with
        | _ i =>
          induction b using Quot.inductionOn with
          | _ j =>
            exact Quot.sound ((permutationReachable_sameCycle m σ i j).2 ((permutationCycleAt_eq m σ i j).1 h))
      · intro c
        obtain ⟨i,hi⟩ := permutationCycleAt_surjective m σ c
        exact ⟨(mappingGraph (σ : Fin m → Fin m)).connectedComponentMk i,hi⟩)

/-- The previously formalized cycle-count statistic is the same actual
random variable as the graph component count of the permutation.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem permutationComponentCount_total (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    permutationComponentCount m σ=totalCycleCount σ := by
  rw [permutationComponentCount,Nat.card_congr (permutationComponentCycleEquiv m σ),
    Nat.card_eq_fintype_card,actualCycle_card,totalCycleCount_complete_type]

/-- Finite conditional average on the actual event of m cyclic vertices.
Math Workspace anchor: h-c5dea809ce231bb8 -/
def mappingComponentConditionalAverage (n m : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ f : MappingCyclicEvent n m, g (mappingComponentCount n f.val)) /
    (mappingCyclicEventCount n m:ℝ)

/-- Unnormalized fibre sum, preserving all actual permutations.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingComponent_fiber_sum (n m : ℕ) (g : ℕ → ℝ) :
    (∑ f : MappingCyclicEvent n m, g (mappingComponentCount n f.val)) =
      (rootedForestCount n m:ℝ) * ∑ σ : Equiv.Perm (Fin m), g (totalCycleCount σ) := by
  letI : Finite (RootedForestWithK (Fin n) m) := Finite.of_injective
    (fun A : RootedForestWithK (Fin n) m => (mappingCyclicEventEquiv n m).symm (A,1))
    (fun a b h => congrArg Prod.fst ((mappingCyclicEventEquiv n m).symm.injective h))
  letI := Fintype.ofFinite (RootedForestWithK (Fin n) m)
  calc
    _ = ∑ q : RootedForestWithK (Fin n) m × Equiv.Perm (Fin m), g (totalCycleCount q.2) := by
      apply Fintype.sum_equiv (mappingCyclicEventEquiv n m)
      intro f
      rw [mappingComponentCount_core,permutationComponentCount_total]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const,nsmul_eq_mul,card_univ,rootedForestCount,Nat.card_eq_fintype_card]

/-- Actual conditional averages equal the uniform permutation averages.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingComponentConditionalAverage_eq (n m : ℕ) (hm : 0<m) (hmn : m≤n) (g : ℕ → ℝ) :
    mappingComponentConditionalAverage n m g =
      (∑ σ : Equiv.Perm (Fin m), g (totalCycleCount σ))/(m.factorial:ℝ) := by
  have hp := mappingCyclicProbability_pos n m hm hmn
  rw [mappingCyclicProbability_card,mappingCyclicEventCount_forest] at hp
  have hf : (rootedForestCount n m:ℝ)≠0 := by
    intro h
    push_cast at hp
    rw [h,zero_mul,zero_div] at hp
    exact (lt_irrefl _) hp
  have hm' : (m.factorial:ℝ)≠0 := by positivity
  rw [mappingComponentConditionalAverage,mappingComponent_fiber_sum,mappingCyclicEventCount_forest,Nat.cast_mul]
  field_simp

/-- Real-valued PGF of the genuine uniform permutation, including m=0.
Math Workspace anchor: h-c5dea809ce231bb8 -/
def mappingPermutationPGF (m : ℕ) (s : ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin m), s^(totalCycleCount σ))/(m.factorial:ℝ)

/-- Equality with the prior exact rational-coefficient polynomial at real s.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingPermutationPGF_eval (m : ℕ) (s : ℝ) :
    mappingPermutationPGF m s = (totalCyclePGF m).eval₂ (algebraMap ℚ ℝ) s := by
  change _ = (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) s) _
  rw [totalCyclePGF,map_sum,mappingPermutationPGF]
  simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,map_div₀,map_one,map_natCast]
  rw [←mul_sum]
  ring

/-- Real PGF product for the independent Bernoulli parameters 1/(i+1).
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingPermutationPGF_product (m : ℕ) (s : ℝ) :
    mappingPermutationPGF m s=∏ j∈range m, (1+(s-1)/((j:ℝ)+1)) := by
  rw [mappingPermutationPGF_eval,totalCyclePGF_product]
  change (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) s) _=_
  rw [map_prod]
  apply prod_congr rfl
  intro j hj
  rw [cycleBernoulliFactor,map_add,map_mul]
  simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,map_sub,map_one,map_inv₀,map_add,map_natCast,Nat.cast_add,Nat.cast_one]
  ring

/-- Real rising-factorial version, factor by factor.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingPermutationPGF_rising (m : ℕ) (s : ℝ) :
    mappingPermutationPGF m s=∏ j∈range m, (s+(j:ℝ))/((j:ℝ)+1) := by
  rw [mappingPermutationPGF_product]
  apply prod_congr rfl
  intro j hj
  have hn : (j:ℝ)+1≠0 := by positivity
  field_simp
  ring

/-- The genuine permutation component-count distribution equals the
actual independent Bernoulli product-space count, not just its moments.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingPermutationBernoulli_law (m k : ℕ) :
    (∑ σ : Equiv.Perm (Fin m), if permutationComponentCount m σ=k then 1/(m.factorial:ℚ) else 0) =
      ∑ b : Fin m → Bool, if cycleBernoulliSum b=k then cycleBernoulliProductWeight b else 0 := by
  simp_rw [permutationComponentCount_total]
  exact totalCycle_bernoulli_distribution m k

/-- Actual conditional mean is the harmonic sum.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingComponentConditionalMean (n m : ℕ) (hm : 0<m) (hmn : m≤n) :
    mappingComponentConditionalAverage n m (fun k => (k:ℝ)) = (cycleHarmonic m:ℝ) := by
  rw [mappingComponentConditionalAverage_eq n m hm hmn]
  have h := congrArg (fun q : ℚ => (q:ℝ)) (totalCycleMean_eq m)
  unfold totalCycleMean at h
  push_cast at h
  exact h

/-- Actual conditional variance, defined from its genuine first two moments.
Math Workspace anchor: h-c5dea809ce231bb8 -/
def mappingComponentConditionalVariance (n m : ℕ) : ℝ :=
  mappingComponentConditionalAverage n m (fun k => (k:ℝ)^2) -
    (mappingComponentConditionalAverage n m (fun k => (k:ℝ)))^2

/-- Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingComponentConditionalVar (n m : ℕ) (hm : 0<m) (hmn : m≤n) :
    mappingComponentConditionalVariance n m=(cycleHarmonic m:ℝ)-(cycleHarmonicSquare m:ℝ) := by
  rw [mappingComponentConditionalVariance,mappingComponentConditionalAverage_eq n m hm hmn,
    mappingComponentConditionalAverage_eq n m hm hmn]
  have h := congrArg (fun q : ℚ => (q:ℝ)) (totalCycleVariance_eq m)
  unfold totalCycleVariance totalCycleMean at h
  push_cast at h
  exact h

/-- The actual unconditional PGF under the uniform function law.
Math Workspace anchor: h-c5dea809ce231bb8 -/
def mappingComponentPGF (n : ℕ) (s : ℝ) : ℝ :=
  ∑ f : Fin n → Fin n, s^(mappingComponentCount n f)*(mappingUniformPMF n f).toReal

/-- Nonempty sample space decomposed into its positive cyclic-count fibres.
Math Workspace anchor: h-c5dea809ce231bb8 -/
def mappingPositiveFiberEquiv (n : ℕ) (hn : 0<n) :
    (Fin n → Fin n) ≃ Σ m : Fin n, MappingCyclicEvent n (m.val+1) where
  toFun f :=
    ⟨⟨mappingCyclicCount n f-1,by have := mappingCyclicCount_le n f; omega⟩,
      ⟨f,by
        change mappingCyclicCount n f = mappingCyclicCount n f - 1 + 1
        have := mappingCyclicCount_pos n hn f
        omega⟩⟩
  invFun q := q.2.val
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨m,f⟩
    have h : mappingCyclicCount n f.val=m.val+1 := f.property
    apply Sigma.ext
    · apply Fin.ext
      change mappingCyclicCount n f.val - 1 = m.val
      omega
    · apply (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr
      · rfl
      · simp [h]

/-- Actual unconditional generating function is the conditional mixture with
the exact law of cyclic points, not a product of independent original variables.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingComponentPGF_mixture (n : ℕ) (hn : 0<n) (s : ℝ) :
    mappingComponentPGF n s=
      ∑ j : Fin n, ((j.val+1:ℕ):ℝ)/(n:ℝ) *
        mappingDescendingRatio n (j.val+1) * mappingPermutationPGF (j.val+1) s := by
  rw [mappingComponentPGF,←(mappingPositiveFiberEquiv n hn).symm.sum_comp]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro j hj
  let m := j.val+1
  have hm : 0<m := by omega
  have hmn : m≤n := by have := j.isLt; omega
  change (∑ f : MappingCyclicEvent n m, s^(mappingComponentCount n f.val)*(mappingUniformPMF n f.val).toReal) = _
  simp_rw [mappingUniformPMF_real]
  rw [←sum_mul,mappingComponent_fiber_sum n m (fun k => s^k)]
  have h := mappingCyclicProbability_formula n m hm hmn
  rw [mappingCyclicProbability_card,mappingCyclicEventCount_forest,Nat.cast_mul] at h
  change (rootedForestCount n m:ℝ)*(∑ σ : Equiv.Perm (Fin m),s^totalCycleCount σ)*((n:ℝ)^n)⁻¹ =
    (m:ℝ)/(n:ℝ)*mappingDescendingRatio n m*mappingPermutationPGF m s
  change ((rootedForestCount n m:ℝ)*(m.factorial:ℝ))/(n:ℝ)^n = (m:ℝ)/n*mappingDescendingRatio n m at h
  rw [←h,mappingPermutationPGF]
  have hf : (m.factorial:ℝ)≠0 := by positivity
  field_simp

/-- Source product formula for the unconditional PGF.
Math Workspace anchor: h-c5dea809ce231bb8 -/
theorem mappingComponentPGF_formula (n : ℕ) (hn : 0<n) (s : ℝ) :
    mappingComponentPGF n s=
      ∑ j : Fin n, ((j.val+1:ℕ):ℝ)/(n:ℝ) *
        mappingDescendingRatio n (j.val+1) *
          ∏ i∈range (j.val+1), (1+(s-1)/((i:ℝ)+1)) := by
  simp_rw [mappingComponentPGF_mixture n hn s,mappingPermutationPGF_product]

end
end MathLibrary.AnalyticCombinatorics

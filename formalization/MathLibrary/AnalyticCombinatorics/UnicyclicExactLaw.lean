import MathLibrary.AnalyticCombinatorics.UnicyclicGraphCounts
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Uniform

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries SimpleGraph ProbabilityTheory
open scoped Classical ENNReal NNReal
noncomputable section

/-- The actual simple connected n-edge graph count at each circle length.
This is Lagrange inversion applied to the exact dihedral EGF. Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicCount_formula (n k : ℕ) (hk : 3≤k) (hkn : k≤n) :
    (unicyclicCount n k:ℚ)=(n.factorial:ℚ)/(2*(n:ℚ))*(n:ℚ)^(n-k)/((n-k).factorial:ℚ) := by
  have he := congrArg (PowerSeries.coeff n) (unicyclic_fixed_length_egf k hk)
  rw [countEGF_coeff,coeff_C_mul,rootedPathPower_coeff n k (by omega) (by omega) hkn] at he
  have hnq : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hkq : (k:ℚ)≠0 := by exact_mod_cast (by omega : k≠0)
  have hnf : (n.factorial:ℚ)≠0 := by positivity
  have hmf : ((n-k).factorial:ℚ)≠0 := by positivity
  calc
    _ = ((unicyclicCount n k:ℚ)/(n.factorial:ℚ))*(n.factorial:ℚ) := (div_mul_cancel₀ _ hnf).symm
    _ = _ := by rw [he]; field_simp

/-- The exact falling-product weight of the circle in the actual count. Math Workspace anchor: h-2f527887dae95777 -/
def unicyclicWeight (n k : ℕ) : ℚ :=
  ∏ j∈range k, (1-(j:ℚ)/(n:ℚ))

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicWeight_descFactorial (n k : ℕ) (hn : 0<n) (hkn : k≤n) :
    unicyclicWeight n k=(n.descFactorial k:ℚ)/(n:ℚ)^k := by
  rw [unicyclicWeight,Nat.descFactorial_eq_prod_range,Nat.cast_prod,
    show (n:ℚ)^k=(∏ _j∈range k,(n:ℚ)) by simp,←Finset.prod_div_distrib]
  apply prod_congr rfl
  intro j hj
  have hjn : j≤n := by have := mem_range.mp hj; omega
  rw [Nat.cast_sub hjn]
  have hnq : (n:ℚ)≠0 := by positivity
  field_simp

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicWeight_factorial_ratio (n k : ℕ) (hn : 0<n) (hkn : k≤n) :
    unicyclicWeight n k=(n.factorial:ℚ)/((n-k).factorial:ℚ)/(n:ℚ)^k := by
  rw [unicyclicWeight_descFactorial n k hn hkn]
  have he : ((n-k).factorial:ℚ)*(n.descFactorial k:ℚ)=(n.factorial:ℚ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hkn
  have hmf : ((n-k).factorial:ℚ)≠0 := by positivity
  rw [←he,mul_div_cancel_left₀ _ hmf]

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicCount_weight (n k : ℕ) (hk : 3≤k) (hkn : k≤n) :
    (unicyclicCount n k:ℚ)=(n:ℚ)^(n-1)/2*unicyclicWeight n k := by
  rw [unicyclicCount_formula n k hk hkn,unicyclicWeight_factorial_ratio n k (by omega) hkn]
  have hn : (n:ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hmf : ((n-k).factorial:ℚ)≠0 := by positivity
  have hpow : (n:ℚ)^k=(n:ℚ)^(k-1)*(n:ℚ) := by
    conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
  rw [show n-1=n-k+(k-1) by omega,pow_add,hpow]
  field_simp

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicCount_positive (n k : ℕ) (hk : 3≤k) (hkn : k≤n) :
    0<unicyclicCount n k := by
  have hn : 0<n := by omega
  have he : (0:ℚ)<unicyclicCount n k := by
    rw [unicyclicCount_formula n k hk hkn]
    positivity
  exact_mod_cast he

/-- Math Workspace anchor: h-2f527887dae95777 -/
@[implicit_reducible] def unicyclicGraphFintype (n : ℕ) : Fintype (UnicyclicGraph (Fin n)) := by
  classical
  unfold UnicyclicGraph
  infer_instance

attribute [local instance] unicyclicGraphFintype

/-- Math Workspace anchor: h-2f527887dae95777 -/
@[implicit_reducible] def unicyclicLengthFintype (n k : ℕ) : Fintype (UnicyclicGraphLength (Fin n) k) := by
  classical
  unfold UnicyclicGraphLength
  infer_instance

attribute [local instance] unicyclicLengthFintype

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicGraph_nonempty (n : ℕ) (hn : 3≤n) : Nonempty (UnicyclicGraph (Fin n)) := by
  have h : 0<Nat.card (UnicyclicGraphLength (Fin n) 3) := unicyclicCount_positive n 3 le_rfl hn
  obtain ⟨G⟩ := Finite.card_pos_iff.mp h
  exact ⟨G.val⟩

/-- Truly uniform distribution over the finite actual graph type. Math Workspace anchor: h-2f527887dae95777 -/
def uniformUnicyclicGraphPMF (n : ℕ) (hn : 3≤n) : PMF (UnicyclicGraph (Fin n)) :=
  letI := unicyclicGraph_nonempty n hn
  PMF.uniformOfFintype _

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem uniformUnicyclicGraphPMF_real (n : ℕ) (hn : 3≤n) (G : UnicyclicGraph (Fin n)) :
    (uniformUnicyclicGraphPMF n hn G).toReal =
      1/(Nat.card (UnicyclicGraph (Fin n)):ℝ) := by
  letI := unicyclicGraph_nonempty n hn
  rw [uniformUnicyclicGraphPMF,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,←Nat.card_eq_fintype_card,one_div]

/-- For any actual statistic of the uniform graph, probability is the exact
cardinality of its genuine fiber divided by the number of graphs. Math Workspace anchor: h-2f527887dae95777 -/
theorem uniformUnicyclicStatistic_real {α : Type} (n : ℕ) (hn : 3≤n)
    (f : UnicyclicGraph (Fin n)→α) (x : α) :
    ((uniformUnicyclicGraphPMF n hn).map f x).toReal =
      (Nat.card {G : UnicyclicGraph (Fin n) // f G=x}:ℝ)/
        (Nat.card (UnicyclicGraph (Fin n)):ℝ) := by
  classical
  letI F : Fintype {G : UnicyclicGraph (Fin n) // f G=x} := Fintype.ofFinite _
  rw [PMF.map_apply,tsum_fintype,ENNReal.toReal_sum (by
    intro G hG
    split
    · exact PMF.apply_ne_top _ _
    · simp)]
  simp_rw [apply_ite ENNReal.toReal,ENNReal.toReal_zero,uniformUnicyclicGraphPMF_real]
  rw [←Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun G : UnicyclicGraph (Fin n) => f G=x)
    (F:=F) _ (fun G => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact eq_comm)]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
  ring

/-- Math Workspace anchor: h-2f527887dae95777 -/
def unicyclicLengthPMF (n : ℕ) (hn : 3≤n) : PMF ℕ :=
  (uniformUnicyclicGraphPMF n hn).map fun G => cycleLength G.val

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicLengthPMF_real (n : ℕ) (hn : 3≤n) (k : ℕ) :
    (unicyclicLengthPMF n hn k).toReal =
      (unicyclicCount n k:ℝ)/(Nat.card (UnicyclicGraph (Fin n)):ℝ) :=
  uniformUnicyclicStatistic_real n hn _ k

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicLengthPMF_weight (n : ℕ) (hn : 3≤n) (k : ℕ)
    (hk : 3≤k) (hkn : k≤n) :
    (unicyclicLengthPMF n hn k).toReal =
      ((n:ℝ)^(n-1)/2/(Nat.card (UnicyclicGraph (Fin n)):ℝ))*
        (unicyclicWeight n k:ℝ) := by
  rw [unicyclicLengthPMF_real]
  have h : (unicyclicCount n k:ℝ)=(n:ℝ)^(n-1)/2*(unicyclicWeight n k:ℝ) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (unicyclicCount_weight n k hk hkn)
    push_cast at h
    exact h
  rw [h]
  ring

/-- The actual number of noncycle vertices. Math Workspace anchor: h-2f527887dae95777 -/
def unicyclicRemainder (n : ℕ) (G : UnicyclicGraph (Fin n)) : ℕ :=
  n-cycleLength G.val

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicRemainder_le (n : ℕ) (G : UnicyclicGraph (Fin n)) :
    unicyclicRemainder n G≤n-3 := by
  have h := unicyclic_cycle_min G
  unfold unicyclicRemainder
  omega

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicRemainder_eq_iff (n m : ℕ) (G : UnicyclicGraph (Fin n))
    (hm : m≤n-3) : unicyclicRemainder n G=m ↔ cycleLength G.val=n-m := by
  have h := unicyclic_cycle_max G
  rw [Fintype.card_fin] at h
  unfold unicyclicRemainder
  omega

/-- Math Workspace anchor: h-2f527887dae95777 -/
def UnicyclicRemainderFiber (n m : ℕ) :=
  {G : UnicyclicGraph (Fin n) // unicyclicRemainder n G=m}

/-- Math Workspace anchor: h-2f527887dae95777 -/
def unicyclicRemainderFiberEquiv (n m : ℕ) (hm : m≤n-3) :
    UnicyclicRemainderFiber n m ≃ UnicyclicGraphLength (Fin n) (n-m) :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun G => unicyclicRemainder_eq_iff n m G hm)

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicRemainderFiber_card (n m : ℕ) (hm : m≤n-3) :
    Nat.card (UnicyclicRemainderFiber n m)=unicyclicCount n (n-m) :=
  Nat.card_congr (unicyclicRemainderFiberEquiv n m hm)

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicRemainderFiber_countFormula (n m : ℕ) (hn : 3≤n) (hm : m≤n-3) :
    (Nat.card (UnicyclicRemainderFiber n m):ℝ)=
      (n.factorial:ℝ)/(2*(n:ℝ))*((n:ℝ)^m/(m.factorial:ℝ)) := by
  rw [unicyclicRemainderFiber_card n m hm]
  have h := unicyclicCount_formula n (n-m) (by omega) (by omega)
  rw [show n-(n-m)=m by omega] at h
  have he : (unicyclicCount n (n-m):ℝ)=(n.factorial:ℝ)/(2*(n:ℝ))*
      (n:ℝ)^m/(m.factorial:ℝ) := by
    have hh := congrArg (fun x : ℚ => (x:ℝ)) h
    push_cast at hh
    exact hh
  rw [he]
  ring

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicRemainderFiber_card_large (n m : ℕ) (hm : n-3<m) :
    Nat.card (UnicyclicRemainderFiber n m)=0 := by
  letI : IsEmpty (UnicyclicRemainderFiber n m) := ⟨fun t => by
    have h := unicyclicRemainder_le n t.val
    rw [t.property] at h
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclic_total_remainder_partition (n : ℕ) (hn : 3≤n) :
    Nat.card (UnicyclicGraph (Fin n)) =
      ∑ m∈range (n-2), Nat.card (UnicyclicRemainderFiber n m) := by
  classical
  have he := Finset.card_eq_sum_card_fiberwise (f:=unicyclicRemainder n)
    (s:=(univ : Finset (UnicyclicGraph (Fin n)))) (t:=range (n-2))
    (fun G _ => mem_range.mpr (by have := unicyclicRemainder_le n G; omega))
  rw [Finset.card_univ,←Nat.card_eq_fintype_card] at he
  rw [he]
  apply sum_congr rfl
  intro m hm
  unfold UnicyclicRemainderFiber
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun G : UnicyclicGraph (Fin n) => unicyclicRemainder n G=m)).symm

/-- Math Workspace anchor: h-2f527887dae95777 -/
def unicyclicRemainderNormalizer (n : ℕ) : ℝ :=
  ∑ m∈range (n-2), (n:ℝ)^m/(m.factorial:ℝ)

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicRemainderNormalizer_pos (n : ℕ) (hn : 3≤n) :
    0<unicyclicRemainderNormalizer n := by
  unfold unicyclicRemainderNormalizer
  apply Finset.sum_pos' (fun i _ => by positivity)
  exact ⟨0,mem_range.mpr (by omega),by simp⟩

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclic_total_remainder_formula (n : ℕ) (hn : 3≤n) :
    (Nat.card (UnicyclicGraph (Fin n)):ℝ)=
      (n.factorial:ℝ)/(2*(n:ℝ))*unicyclicRemainderNormalizer n := by
  rw [unicyclic_total_remainder_partition n hn,Nat.cast_sum,unicyclicRemainderNormalizer,mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [unicyclicRemainderFiber_countFormula n m hn (by have := mem_range.mp hm; omega)]

/-- Math Workspace anchor: h-2f527887dae95777 -/
def unicyclicRemainderPMF (n : ℕ) (hn : 3≤n) : PMF ℕ :=
  (uniformUnicyclicGraphPMF n hn).map (unicyclicRemainder n)

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicRemainderPMF_real (n : ℕ) (hn : 3≤n) (m : ℕ) :
    (unicyclicRemainderPMF n hn m).toReal =
      (Nat.card (UnicyclicRemainderFiber n m):ℝ)/(Nat.card (UnicyclicGraph (Fin n)):ℝ) :=
  uniformUnicyclicStatistic_real n hn _ m

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicRemainderPMF_formula (n : ℕ) (hn : 3≤n) (m : ℕ) :
    (unicyclicRemainderPMF n hn m).toReal =
      if m≤n-3 then ((n:ℝ)^m/(m.factorial:ℝ))/unicyclicRemainderNormalizer n else 0 := by
  rw [unicyclicRemainderPMF_real]
  split
  · rw [unicyclicRemainderFiber_countFormula n m hn (by assumption),unicyclic_total_remainder_formula n hn]
    have hn' : 0<n := by omega
    exact mul_div_mul_left _ _ (by positivity : (n.factorial:ℝ)/(2*(n:ℝ))≠0)
  · rw [unicyclicRemainderFiber_card_large n m (by omega),Nat.cast_zero,zero_div]

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicPoisson_support (n : ℕ) (hn : 3≤n) :
    ∃ m ∈ ({m : ℕ | m≤n-3} : Set ℕ), m∈(poissonPMF (n:ℝ≥0)).support := by
  refine ⟨0,by simp,?_⟩
  rw [PMF.mem_support_iff,←poissonPMFReal_ofReal_eq_poissonPMF]
  have hp : (0:ℝ≥0)<(n:ℝ≥0) := by exact_mod_cast (by omega : 0<n)
  exact ENNReal.ofReal_ne_zero_iff.mpr (poissonPMFReal_pos hp)

/-- Actual Mathlib Poisson conditioned on precisely the truncated support,
not a new or unnormalised substitute probability. Math Workspace anchor: h-2f527887dae95777 -/
def unicyclicConditionedPoisson (n : ℕ) (hn : 3≤n) : PMF ℕ :=
  (poissonPMF (n:ℝ≥0)).filter {m | m≤n-3} (unicyclicPoisson_support n hn)

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicPoisson_real (n m : ℕ) :
    (poissonPMF (n:ℝ≥0) m).toReal =
      Real.exp (-(n:ℝ))*((n:ℝ)^m/(m.factorial:ℝ)) := by
  rw [←poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  simp [poissonPMFReal,mul_div_assoc]

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicPoisson_normalizer (n : ℕ) (hn : 3≤n) :
    (∑' m, Set.indicator ({m : ℕ | m≤n-3} : Set ℕ)
      (poissonPMF (n:ℝ≥0)) m).toReal =
      Real.exp (-(n:ℝ))*unicyclicRemainderNormalizer n := by
  rw [tsum_eq_sum (s:=range (n-2)) (fun m hm => by
    apply Set.indicator_of_notMem
    have h := not_lt.mp (fun h => hm (mem_range.mpr h))
    exact fun hl => by change m≤n-3 at hl; omega)]
  rw [ENNReal.toReal_sum (by
    intro m hm
    by_cases h : m∈({m : ℕ | m≤n-3} : Set ℕ)
    · rw [Set.indicator_of_mem h]; exact PMF.apply_ne_top _ _
    · simp [Set.indicator_of_notMem h])]
  rw [unicyclicRemainderNormalizer,mul_sum]
  apply sum_congr rfl
  intro m hm
  have h : m∈({m : ℕ | m≤n-3} : Set ℕ) := by
    change m≤n-3
    have := mem_range.mp hm
    omega
  rw [Set.indicator_of_mem h,unicyclicPoisson_real]

/-- Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclicConditionedPoisson_formula (n : ℕ) (hn : 3≤n) (m : ℕ) :
    (unicyclicConditionedPoisson n hn m).toReal =
      if m≤n-3 then ((n:ℝ)^m/(m.factorial:ℝ))/unicyclicRemainderNormalizer n else 0 := by
  rw [unicyclicConditionedPoisson,PMF.filter_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,
    unicyclicPoisson_normalizer n hn]
  split
  · rw [Set.indicator_of_mem (show m∈({m : ℕ | m≤n-3} : Set ℕ) from by assumption),
      unicyclicPoisson_real,←div_eq_mul_inv,mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  · rw [Set.indicator_of_notMem (show m∉({m : ℕ | m≤n-3} : Set ℕ) from by assumption),
      ENNReal.toReal_zero,zero_mul]

/-- The original exact conditional-Poisson statement for the genuine
uniform random graph remainder, including all zero masses. Math Workspace anchor: h-2f527887dae95777 -/
theorem unicyclic_remainder_eq_conditioned_poisson (n : ℕ) (hn : 3≤n) :
    unicyclicRemainderPMF n hn=unicyclicConditionedPoisson n hn := by
  ext m
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [unicyclicRemainderPMF_formula,unicyclicConditionedPoisson_formula]

end
end MathLibrary.AnalyticCombinatorics

import MathLibrary.AnalyticCombinatorics.DihedralCircleOrders
import Mathlib.RingTheory.PowerSeries.Derivative

namespace MathLibrary.AnalyticCombinatorics
open Finset PowerSeries SimpleGraph ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
attribute [local instance] unicyclicGraphFintype unicyclicLengthFintype

/-- The genuinely marked bivariate EGF: the outer variable is v and inner
variable z, so this is literally formal partial differentiation in v. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
def unicyclicMarkDerivative : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.derivative (PowerSeries ℚ) unicyclicMarkedEGF

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicMarkDerivative_coeff (n d : ℕ) :
    coeff n (coeff d unicyclicMarkDerivative)=
      ((d+1:ℕ):ℚ)*(unicyclicCount n (d+1):ℚ)/(n.factorial:ℚ) := by
  rw [unicyclicMarkDerivative,PowerSeries.coeff_derivative]
  have he : ((d:PowerSeries ℚ)+1)=PowerSeries.C ((d+1:ℕ):ℚ) := by
    push_cast
    simp
  rw [he,coeff_mul_C,unicyclic_marked_coeff]
  ring

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicMarkDerivative_support (n d : ℕ) (h : n≤d) :
    coeff n (coeff d unicyclicMarkDerivative)=0 := by
  rw [unicyclicMarkDerivative_coeff,unicyclicCount_large n (d+1) (by omega)]
  simp

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicMarkDerivative_power (n d : ℕ) :
    coeff n (coeff d unicyclicMarkDerivative) =
      if 3≤d+1 then (1/2:ℚ)*coeff n (rootedTreeEGF^(d+1)) else 0 := by
  rw [unicyclicMarkDerivative_coeff]
  split
  · have h := congrArg (PowerSeries.coeff n) (unicyclic_fixed_length_egf (d+1) (by assumption))
    rw [countEGF_coeff,coeff_C_mul] at h
    rw [mul_div_assoc,h]
    have he : ((d+1:ℕ):ℚ)≠0 := by positivity
    field_simp
  · rw [unicyclicCount_small n (d+1) (by omega)]
    simp

/-- Since every z^n coefficient is supported on v-degrees at most n, the
formal substitution v=1 is defined coefficientwise by a finite sum. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
def unicyclicAtOne : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ k∈range (n+1), coeff n (coeff k unicyclicMarkedEGF)

/-- The derivative coefficient has v-degree ≤n−1 in each z^n coefficient,
so the value v=1 is the following exact finite sum. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
def unicyclicDerivativeAtOne : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ d∈range n, coeff n (coeff d unicyclicMarkDerivative)

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicDerivativeAtOne_sum_powers (n : ℕ) :
    coeff n unicyclicDerivativeAtOne =
      ∑ k∈range (n+1), if 3≤k then (1/2:ℚ)*coeff n (rootedTreeEGF^k) else 0 := by
  rw [unicyclicDerivativeAtOne,coeff_mk,sum_range_succ']
  simp only [show ¬3≤(0:ℕ) by omega,if_false,add_zero]
  apply sum_congr rfl
  intro d hd
  exact unicyclicMarkDerivative_power n d

/-- The formal outer series 1/2*(x^3+x^4+...) accounts for cancellation
of the cycle length in the marked derivative. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
def unicyclicLengthOuter : PowerSeries ℚ :=
  PowerSeries.C (1/2:ℚ)*(PowerSeries.X^3*geometricOuter)

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicLengthOuter_coeff (k : ℕ) :
    coeff k unicyclicLengthOuter=if 3≤k then (1/2:ℚ) else 0 := by
  rw [unicyclicLengthOuter,coeff_C_mul,coeff_X_pow_mul']
  split <;> simp [geometricOuter]

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicDerivativeAtOne_subst :
    unicyclicDerivativeAtOne=unicyclicLengthOuter.subst rootedTreeEGF := by
  have hs : PowerSeries.HasSubst rootedTreeEGF :=
    PowerSeries.HasSubst.of_constantCoeff_zero rootedTreeEGF_constant
  apply PowerSeries.ext
  intro n
  rw [unicyclicDerivativeAtOne_sum_powers,PowerSeries.coeff_subst' hs]
  simp_rw [unicyclicLengthOuter_coeff,smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset (s:=range (n+1)) _ (by
    intro k hk
    simp only [Finset.mem_coe,Finset.mem_range]
    by_contra h
    have hz : coeff n (rootedTreeEGF^k)=0 :=
      egf_pow_coeff_zero rootedTreeClass rootedTreeClass_zero (by omega)
    exact hk (by simp [hz]))]
  apply sum_congr rfl
  intro k hk
  split <;> simp [*]

/-- The exact rational formal power-series formula ∂_v U(z,v)|_{v=1}.
1−T is invertible since its constant term is one. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicDerivativeAtOne_rational :
    unicyclicDerivativeAtOne =
      PowerSeries.C (1/2:ℚ)*rootedTreeEGF^3*(1-rootedTreeEGF)⁻¹ := by
  have hs : PowerSeries.HasSubst rootedTreeEGF :=
    PowerSeries.HasSubst.of_constantCoeff_zero rootedTreeEGF_constant
  rw [unicyclicDerivativeAtOne_subst,unicyclicLengthOuter,PowerSeries.subst_mul hs,
    PowerSeries.subst_mul hs,PowerSeries.subst_C,
    PowerSeries.subst_pow hs,PowerSeries.subst_X hs,rootedTree_geometric_inverse]
  change PowerSeries.C (1/2:ℚ)*(rootedTreeEGF^3*(1-rootedTreeEGF)⁻¹)=_
  ring

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicDegree_mem_range (n : ℕ) (G : UnicyclicGraph (Fin n)) :
    cycleLength G.val∈range (n+1) := by
  have h := unicyclic_cycle_max G
  rw [Fintype.card_fin] at h
  exact mem_range.mpr (by omega)

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicLengthFiber_card (n k : ℕ) :
    (univ.filter (fun G : UnicyclicGraph (Fin n) => cycleLength G.val=k)).card =
      unicyclicCount n k := by
  classical
  unfold unicyclicCount UnicyclicGraphLength
  exact (Fintype.card_subtype (fun G : UnicyclicGraph (Fin n) => cycleLength G.val=k)).symm.trans
    Nat.card_eq_fintype_card.symm

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicLength_partition (n : ℕ) :
    Nat.card (UnicyclicGraph (Fin n))=∑ k∈range (n+1),unicyclicCount n k := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (f:=fun G : UnicyclicGraph (Fin n) => cycleLength G.val)
    (s:=(univ : Finset (UnicyclicGraph (Fin n)))) (t:=range (n+1))
    (fun G _ => unicyclicDegree_mem_range n G)
  simpa only [card_univ,←Nat.card_eq_fintype_card,unicyclicLengthFiber_card] using h

/-- Actual integer total length summed over every graph, not a formal
statistic with an invented distribution. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
def unicyclicLengthTotal (n : ℕ) : ℕ :=
  ∑ G : UnicyclicGraph (Fin n), cycleLength G.val

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicLengthTotal_partition (n : ℕ) :
    unicyclicLengthTotal n=∑ k∈range (n+1), k*unicyclicCount n k := by
  classical
  unfold unicyclicLengthTotal
  rw [←sum_fiberwise_of_maps_to' (fun G _ => unicyclicDegree_mem_range n G) (fun k : ℕ => k)]
  apply sum_congr rfl
  intro k hk
  rw [sum_const,unicyclicLengthFiber_card,nsmul_eq_mul,mul_comm]
  rfl

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicAtOne_coeff_actual (n : ℕ) :
    coeff n unicyclicAtOne =
      (Nat.card (UnicyclicGraph (Fin n)):ℚ)/(n.factorial:ℚ) := by
  rw [unicyclicAtOne,coeff_mk,unicyclicLength_partition,Nat.cast_sum,Finset.sum_div]
  simp_rw [unicyclic_marked_coeff]

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicDerivativeAtOne_coeff_partition (n : ℕ) :
    coeff n unicyclicDerivativeAtOne =
      ∑ k∈range (n+1), (k:ℚ)*(unicyclicCount n k:ℚ)/(n.factorial:ℚ) := by
  rw [unicyclicDerivativeAtOne,coeff_mk,sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,zero_div,add_zero]
  apply sum_congr rfl
  intro d hd
  exact unicyclicMarkDerivative_coeff n d

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicDerivativeAtOne_coeff_actual (n : ℕ) :
    coeff n unicyclicDerivativeAtOne=(unicyclicLengthTotal n:ℚ)/(n.factorial:ℚ) := by
  rw [unicyclicDerivativeAtOne_coeff_partition,unicyclicLengthTotal_partition,
    Nat.cast_sum,Finset.sum_div]
  simp_rw [Nat.cast_mul]

/-- Exact uniform mean of the actual circle length on the finite graph type. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
def unicyclicExpectedLength (n : ℕ) : ℚ :=
  (unicyclicLengthTotal n:ℚ)/(Nat.card (UnicyclicGraph (Fin n)):ℚ)

/-- Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicAtOne_coeff_pos (n : ℕ) (hn : 3≤n) : 0<coeff n unicyclicAtOne := by
  rw [unicyclicAtOne_coeff_actual]
  haveI := unicyclicGraph_nonempty n hn
  have h : 0<Nat.card (UnicyclicGraph (Fin n)) := Finite.card_pos
  positivity

/-- Both EGF factorials cancel, recovering the actual uniform mean. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicExpectedLength_EGF_ratio (n : ℕ) (hn : 3≤n) :
    unicyclicExpectedLength n=coeff n unicyclicDerivativeAtOne/coeff n unicyclicAtOne := by
  rw [unicyclicExpectedLength,unicyclicDerivativeAtOne_coeff_actual,unicyclicAtOne_coeff_actual]
  haveI := unicyclicGraph_nonempty n hn
  have h : 0<Nat.card (UnicyclicGraph (Fin n)) := Finite.card_pos
  have hnq : (Nat.card (UnicyclicGraph (Fin n)):ℚ)≠0 := by positivity
  have hnf : (n.factorial:ℚ)≠0 := by positivity
  field_simp

/-- The same mean is the expectation of the true graph-law PMF, summing
over every possible circle length with the verified finite support. Math Workspace anchor: h-b0aa4b07e9d7bdd0 -/
theorem unicyclicExpectedLength_PMF (n : ℕ) (hn : 3≤n) :
    (unicyclicExpectedLength n:ℝ)=
      ∑' k : ℕ, (k:ℝ)*(unicyclicLengthPMF n hn k).toReal := by
  rw [tsum_eq_sum (s:=range (n+1)) (fun k hk => by
    have h : n<k := by simpa only [mem_range,not_lt] using hk
    rw [unicyclicLengthPMF_real,unicyclicCount_large n k h,Nat.cast_zero,zero_div,mul_zero])]
  simp_rw [unicyclicLengthPMF_real,←mul_div_assoc,←Nat.cast_mul]
  rw [←Finset.sum_div,←Nat.cast_sum,←unicyclicLengthTotal_partition,unicyclicExpectedLength]
  push_cast
  rfl

end
end MathLibrary.AnalyticCombinatorics

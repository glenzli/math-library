import MathLibrary.AnalyticCombinatorics.CycleFactorialMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators Equiv
open scoped Classical

/-- The actual total number of cycles, including singleton cycles. 
Math Workspace anchor: h-b8d40641f5580d71
-/
noncomputable def totalCycleCount {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : ℕ := (cycleProfile σ).sum (fun _ k => k)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycleCount_complete_type {α : Type} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : totalCycleCount σ = (fullCycleType σ).card := by
  change (fullCycleType σ).toFinsupp.sum (fun _ => id) = _
  exact Multiset.toFinsupp_sum_eq _

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycleCount_sum (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    totalCycleCount σ = ∑ j ∈ Icc 1 n, cycleProfile σ j := by
  unfold totalCycleCount
  exact Finsupp.sum_of_support_subset _ (cycleProfile_support_range n σ) _ (fun _ _ => rfl)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycleCount_le (n : ℕ) (σ : Equiv.Perm (Fin n)) : totalCycleCount σ≤n := by
  calc
    totalCycleCount σ ≤ cycleProfileWeight (cycleProfile σ) := by
      unfold totalCycleCount cycleProfileWeight
      change (cycleProfile σ).sum (fun _ k => k) ≤ (cycleProfile σ).sum (fun j k => j*k)
      apply Finsupp.sum_le_sum
      intro j hj
      have hp := mem_Icc.mp (cycleProfile_support_range n σ hj) |>.1
      exact Nat.le_mul_of_pos_left (cycleProfile σ j) hp
    _ = n := by rw [cycleProfileWeight_actual,Fintype.card_fin]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycleCount_empty (σ : Equiv.Perm (Fin 0)) : totalCycleCount σ = 0 := by
  simp [totalCycleCount,cycleProfile_empty]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
noncomputable def totalCyclePGF (n : ℕ) : Polynomial ℚ :=
  ∑ σ : Equiv.Perm (Fin n), Polynomial.monomial (totalCycleCount σ) (1/(n.factorial:ℚ))

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
noncomputable def totalCycleEval : MvPolynomial ℕ ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycleEval_monomial (m : ℕ →₀ ℕ) (a : ℚ) :
    totalCycleEval (MvPolynomial.monomial m a) =
      Polynomial.monomial (m.sum (fun _ k => k)) a := by
  rw [totalCycleEval,MvPolynomial.eval₂Hom_monomial,Finsupp.prod,Finsupp.sum,
    Finset.prod_pow_eq_pow_sum,Polynomial.C_mul_X_pow_eq_monomial]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycle_eval_marked (n : ℕ) :
    totalCycleEval (cycleMarkedPolynomial n) = totalCyclePGF n := by
  unfold cycleMarkedPolynomial totalCyclePGF
  rw [map_sum]
  simp_rw [totalCycleEval_monomial,totalCycleCount]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycle_eval_series_coeff (n : ℕ) :
    totalCycleEval (PowerSeries.coeff n cycleMarkedSeries) = totalCyclePGF n := by
  rw [cycleMarkedSeries,PowerSeries.coeff_mk,totalCycle_eval_marked]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycleEval_X (j : ℕ) : totalCycleEval (MvPolynomial.X j) = Polynomial.X := by
  simp [totalCycleEval,MvPolynomial.eval₂Hom_X']

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCyclePGF_zero : totalCyclePGF 0=1 := by
  unfold totalCyclePGF
  simp [totalCycleCount,cycleProfile_empty,Polynomial.monomial_zero_left]

/-- Set all actual cycle markers to the same variable in the previously
verified full multivariate differential identity. 
Math Workspace anchor: h-b8d40641f5580d71
-/
theorem totalCyclePGF_sumRec (n : ℕ) :
    (totalCyclePGF (n+1)) * (Polynomial.C ((n+1:ℕ):ℚ)) =
      Polynomial.X * ∑ i ∈ range (n+1), totalCyclePGF i := by
  have h := congrArg totalCycleEval (cycleMarkedSeries_ode n)
  rw [PowerSeries.coeff_derivative,← Nat.cast_succ,map_mul,map_natCast,
    totalCycle_eval_series_coeff,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum] at h
  simp_rw [map_mul,cycleMarkedArgument_derivative,totalCycleEval_X,totalCycle_eval_series_coeff] at h
  rw [← Finset.mul_sum] at h
  have hrev := Finset.sum_range_reflect totalCyclePGF (n+1)
  simp only [Nat.add_sub_cancel] at hrev
  rw [hrev,← map_natCast Polynomial.C] at h
  exact h

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCyclePGF_rising_step (n : ℕ) :
    totalCyclePGF (n+1) * Polynomial.C ((n+1:ℕ):ℚ) =
      (Polynomial.X + Polynomial.C (n:ℚ))*totalCyclePGF n := by
  cases n with
  | zero =>
    rw [totalCyclePGF_sumRec,Finset.sum_range_one,Nat.cast_zero,map_zero,add_zero]
  | succ n =>
    have h := totalCyclePGF_sumRec (n+1)
    rw [Finset.sum_range_succ, mul_add, ← totalCyclePGF_sumRec n] at h
    rw [h]
    ring

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
noncomputable def cycleBernoulliFactor (i : ℕ) : Polynomial ℚ :=
  Polynomial.C (1-((i+1:ℕ):ℚ)⁻¹) +
    Polynomial.C (((i+1:ℕ):ℚ)⁻¹) * Polynomial.X

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliFactor_ratio (i : ℕ) :
    cycleBernoulliFactor i =
      Polynomial.C (((i+1:ℕ):ℚ)⁻¹) * (Polynomial.X + Polynomial.C (i:ℚ)) := by
  unfold cycleBernoulliFactor
  have hi : ((i+1:ℕ):ℚ) ≠ 0 := by positivity
  have h : 1-((i+1:ℕ):ℚ)⁻¹ = ((i+1:ℕ):ℚ)⁻¹ * (i:ℚ) := by
    field_simp
    push_cast
    ring
  rw [mul_add,← map_mul,← h,add_comm]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCyclePGF_step (n : ℕ) :
    totalCyclePGF (n+1) = totalCyclePGF n * cycleBernoulliFactor n := by
  have hn : ((n+1:ℕ):ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ (Polynomial.C_ne_zero.mpr hn)
  rw [totalCyclePGF_rising_step,cycleBernoulliFactor_ratio]
  symm
  calc
    _ = totalCyclePGF n * (Polynomial.X+Polynomial.C (n:ℚ)) *
      (Polynomial.C (((n+1:ℕ):ℚ)⁻¹)*Polynomial.C ((n+1:ℕ):ℚ)) := by ring
    _ = _ := by rw [← map_mul,inv_mul_cancel₀ hn,map_one,mul_one,mul_comm]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCyclePGF_product (n : ℕ) :
    totalCyclePGF n = ∏ i ∈ range n, cycleBernoulliFactor i := by
  induction n with
  | zero => rw [totalCyclePGF_zero,prod_range_zero]
  | succ n ih => rw [totalCyclePGF_step,ih,prod_range_succ]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCyclePGF_rising_factorial (n : ℕ) :
    totalCyclePGF n =
      Polynomial.C ((n.factorial:ℚ)⁻¹) * ∏ i ∈ range n,
        (Polynomial.X+Polynomial.C (i:ℚ)) := by
  induction n with
  | zero => simp [totalCyclePGF_zero]
  | succ n ih =>
    rw [totalCyclePGF_step,ih,cycleBernoulliFactor_ratio,prod_range_succ]
    have h : Polynomial.C (((n+1).factorial:ℚ)⁻¹) =
        Polynomial.C ((n.factorial:ℚ)⁻¹)*Polynomial.C (((n+1:ℕ):ℚ)⁻¹) := by
      rw [← map_mul,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev]
    rw [h]
    ring

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCyclePGF_eval (n : ℕ) (u : ℚ) :
    (totalCyclePGF n).eval u = (∑ σ : Equiv.Perm (Fin n),u^(totalCycleCount σ))/(n.factorial:ℚ) := by
  change (Polynomial.evalRingHom u) (totalCyclePGF n) = _
  rw [totalCyclePGF,map_sum]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_monomial]
  rw [← Finset.mul_sum]
  ring

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycle_scalarPGF_rising (n : ℕ) (u : ℚ) :
    (∑ σ : Equiv.Perm (Fin n),u^(totalCycleCount σ))/(n.factorial:ℚ) =
      (∏ i ∈ range n, (u+(i:ℚ)))/(n.factorial:ℚ) := by
  rw [← totalCyclePGF_eval,totalCyclePGF_rising_factorial]
  change (Polynomial.evalRingHom u) _ = _
  rw [map_mul,map_prod]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_X,div_eq_mul_inv]
  ring

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycle_scalarPGF_product (n : ℕ) (u : ℚ) :
    (∑ σ : Equiv.Perm (Fin n),u^(totalCycleCount σ))/(n.factorial:ℚ) =
      ∏ i ∈ range n, (1-((i+1:ℕ):ℚ)⁻¹+u/((i+1:ℕ):ℚ)) := by
  rw [← totalCyclePGF_eval,totalCyclePGF_product]
  change (Polynomial.evalRingHom u) _ = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [cycleBernoulliFactor,map_add,map_mul]
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X,div_eq_mul_inv]
  ring

/-- Genuine Bernoulli probability masses on the two Boolean outcomes of
each actual coordinate in the finite independent product space. 
Math Workspace anchor: h-b8d40641f5580d71
-/
noncomputable def cycleBernoulliP {n : ℕ} (i : Fin n) : ℚ :=
  ((i.val+1:ℕ):ℚ)⁻¹

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
noncomputable def cycleBernoulliMass {n : ℕ} (i : Fin n) (b : Bool) : ℚ :=
  if b then cycleBernoulliP i else 1-cycleBernoulliP i

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliP_range {n : ℕ} (i : Fin n) :
    0≤cycleBernoulliP i ∧ cycleBernoulliP i≤1 := by
  unfold cycleBernoulliP
  have hi : (1:ℚ) ≤ ((i.val+1:ℕ):ℚ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.val)
  exact ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ hi⟩

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliMass_nonneg {n : ℕ} (i : Fin n) (b : Bool) :
    0≤cycleBernoulliMass i b := by
  cases b
  · exact sub_nonneg.mpr (cycleBernoulliP_range i).2
  · exact (cycleBernoulliP_range i).1

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliMass_sum {n : ℕ} (i : Fin n) :
    ∑ b : Bool, cycleBernoulliMass i b=1 := by
  rw [Fintype.sum_bool]
  simp [cycleBernoulliMass]

/-- The actual finite sample space is Fin n → Bool, with the product law. 
Math Workspace anchor: h-b8d40641f5580d71
-/
noncomputable def cycleBernoulliProductWeight {n : ℕ} (b : Fin n → Bool) : ℚ :=
  ∏ i : Fin n, cycleBernoulliMass i (b i)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliProductWeight_nonneg {n : ℕ} (b : Fin n → Bool) :
    0≤cycleBernoulliProductWeight b :=
  Finset.prod_nonneg (fun i _ => cycleBernoulliMass_nonneg i _)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliProductWeight_total (n : ℕ) :
    ∑ b : Fin n → Bool, cycleBernoulliProductWeight b=1 := by
  unfold cycleBernoulliProductWeight
  rw [← Fintype.prod_sum]
  simp_rw [cycleBernoulliMass_sum]
  exact prod_const_one

/-- Exact finite-dimensional independence: every prescribed configuration
on any subset of distinct coordinates has its genuine product probability. 
Math Workspace anchor: h-b8d40641f5580d71
-/
theorem cycleBernoulli_joint {n : ℕ} (S : Finset (Fin n)) (v : Fin n → Bool) :
    (∑ b : Fin n → Bool, if ∀ i ∈ S, b i=v i then cycleBernoulliProductWeight b else 0) =
      ∏ i ∈ S, cycleBernoulliMass i (v i) := by
  let f : Fin n → Bool → ℚ := fun i x =>
    if i ∈ S then if x=v i then cycleBernoulliMass i x else 0 else cycleBernoulliMass i x
  have hf (b : Fin n → Bool) :
      (if ∀ i ∈ S, b i=v i then cycleBernoulliProductWeight b else 0) =
        ∏ i : Fin n, f i (b i) := by
    by_cases hb : ∀ i ∈ S, b i=v i
    · rw [if_pos hb]
      unfold cycleBernoulliProductWeight
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈S
      · change _ = (if i ∈ S then if b i=v i then cycleBernoulliMass i (b i) else 0 else _)
        rw [if_pos hi,if_pos (hb i hi)]
      · change _ = (if i ∈ S then if b i=v i then cycleBernoulliMass i (b i) else 0 else _)
        rw [if_neg hi]
    · rw [if_neg hb]
      push Not at hb
      obtain ⟨i,hi,hne⟩ := hb
      symm
      apply Finset.prod_eq_zero (mem_univ i)
      change (if i ∈ S then if b i=v i then cycleBernoulliMass i (b i) else 0 else _) = 0
      rw [if_pos hi,if_neg hne]
  calc
    _ = ∑ b : Fin n → Bool, ∏ i : Fin n, f i (b i) := Finset.sum_congr rfl (fun b _ => hf b)
    _ = ∏ i : Fin n, ∑ b : Bool, f i b := (Fintype.prod_sum f).symm
    _ = _ := by
      have hterm (i : Fin n) : ∑ b : Bool, f i b =
          if i∈S then cycleBernoulliMass i (v i) else 1 := by
        by_cases hi : i∈S
        · rw [if_pos hi]
          simp only [f,if_pos hi,Finset.sum_ite_eq',mem_univ,if_true]
        · rw [if_neg hi]
          simp only [f,if_neg hi,cycleBernoulliMass_sum]
      simp_rw [hterm]
      rw [← Finset.prod_filter]
      congr 1
      ext i
      simp

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulli_marginal {n : ℕ} (i : Fin n) (v : Bool) :
    (∑ b : Fin n → Bool, if b i=v then cycleBernoulliProductWeight b else 0) =
      cycleBernoulliMass i v := by
  simpa only [mem_singleton,forall_eq,prod_singleton] using
    cycleBernoulli_joint {i} (fun _ => v)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
def cycleBernoulliValue (b : Bool) : ℕ := if b then 1 else 0
/-- Math Workspace anchor: h-b8d40641f5580d71 -/
def cycleBernoulliSum {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, cycleBernoulliValue (b i)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
noncomputable def cycleBernoulliPGF (n : ℕ) : Polynomial ℚ :=
  ∑ b : Fin n → Bool, Polynomial.monomial (cycleBernoulliSum b) (cycleBernoulliProductWeight b)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliPGF_product (n : ℕ) :
    cycleBernoulliPGF n = ∏ i ∈ range n, cycleBernoulliFactor i := by
  unfold cycleBernoulliPGF
  have hm (b : Fin n → Bool) :
      Polynomial.monomial (cycleBernoulliSum b) (cycleBernoulliProductWeight b) =
        ∏ i : Fin n, Polynomial.C (cycleBernoulliMass i (b i)) *
          Polynomial.X^(cycleBernoulliValue (b i)) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial,cycleBernoulliProductWeight,cycleBernoulliSum,
      map_prod,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  simp_rw [hm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    Polynomial.C (cycleBernoulliMass i b)*Polynomial.X^(cycleBernoulliValue b))]
  have hp (i : Fin n) : (∑ b : Bool,
    Polynomial.C (cycleBernoulliMass i b)*Polynomial.X^(cycleBernoulliValue b)) = cycleBernoulliFactor i.val := by
    rw [Fintype.sum_bool]
    simp [cycleBernoulliMass,cycleBernoulliValue,cycleBernoulliP,cycleBernoulliFactor,add_comm]
  simp_rw [hp]
  exact Fin.prod_univ_eq_prod_range _ _

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCyclePGF_eq_bernoulli (n : ℕ) :
    totalCyclePGF n = cycleBernoulliPGF n := by
  rw [totalCyclePGF_product,cycleBernoulliPGF_product]

/-- Equality of actual masses at every possible sum, including the empty
sample space convention n=0 and all out-of-range values. 
Math Workspace anchor: h-b8d40641f5580d71
-/
theorem totalCycle_bernoulli_distribution (n k : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), if totalCycleCount σ=k then 1/(n.factorial:ℚ) else 0) =
      ∑ b : Fin n → Bool, if cycleBernoulliSum b=k then cycleBernoulliProductWeight b else 0 := by
  have h := congrArg (fun p : Polynomial ℚ => p.coeff k) (totalCyclePGF_eq_bernoulli n)
  simp only [totalCyclePGF,cycleBernoulliPGF,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial] at h
  exact h


/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliSum_le {n : ℕ} (b : Fin n → Bool) : cycleBernoulliSum b≤n := by
  unfold cycleBernoulliSum
  calc
    _ ≤ ∑ i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      cases b i <;> decide
    _ = _ := by simp

/-- Genuine finite expectation recovered from the PGF by summing over
all possible integer values, using the actual finite fibers. 
Math Workspace anchor: h-b8d40641f5580d71
-/
theorem finiteNaturalPGF_expectation {α : Type} [Fintype α]
    (value : α → ℕ) (w : α → ℚ) (N : ℕ) (hN : ∀ a, value a≤N) (g : ℕ → ℚ) :
    (∑ a : α, w a*g (value a)) =
      ∑ k ∈ range (N+1), (∑ a : α, Polynomial.monomial (value a) (w a)).coeff k * g k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset α))
    (t := range (N+1)) (g := value) (fun a _ => mem_range.mpr (Nat.lt_succ_of_le (hN a))) (fun a => w a*g (value a))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [← Finset.sum_filter,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

/-- Transfer any actual finite expectation along the proven equality of the
two genuine probability generating polynomials. 
Math Workspace anchor: h-b8d40641f5580d71
-/
theorem totalCycle_expectation_eq_bernoulli (n : ℕ) (g : ℕ → ℚ) :
    (∑ σ : Equiv.Perm (Fin n), g (totalCycleCount σ))/(n.factorial:ℚ) =
      ∑ b : Fin n → Bool, cycleBernoulliProductWeight b*g (cycleBernoulliSum b) := by
  have h1 := finiteNaturalPGF_expectation (fun σ : Equiv.Perm (Fin n) => totalCycleCount σ)
    (fun _ => 1/(n.factorial:ℚ)) n (totalCycleCount_le n) g
  have h2 := finiteNaturalPGF_expectation (@cycleBernoulliSum n)
    (@cycleBernoulliProductWeight n) n cycleBernoulliSum_le g
  change (∑ σ : Equiv.Perm (Fin n), (1/(n.factorial:ℚ))*g (totalCycleCount σ)) =
    ∑ k ∈ range (n+1), (totalCyclePGF n).coeff k * g k at h1
  change (∑ b : Fin n → Bool, cycleBernoulliProductWeight b*g (cycleBernoulliSum b)) =
    ∑ k ∈ range (n+1), (cycleBernoulliPGF n).coeff k * g k at h2
  rw [← totalCyclePGF_eq_bernoulli n] at h2
  rw [← h2] at h1
  rw [← Finset.mul_sum] at h1
  convert h1 using 1
  ring

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulli_mean_individual {n : ℕ} (i : Fin n) :
    (∑ b : Fin n → Bool, cycleBernoulliProductWeight b * (cycleBernoulliValue (b i):ℚ)) =
      cycleBernoulliP i := by
  have h := cycleBernoulli_marginal i true
  change (∑ b : Fin n → Bool, if b i=true then cycleBernoulliProductWeight b else 0) = cycleBernoulliP i at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro b _
  cases b i <;> simp [cycleBernoulliValue]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulli_mean_pair {n : ℕ} (i j : Fin n) :
    (∑ b : Fin n → Bool, cycleBernoulliProductWeight b *
      (cycleBernoulliValue (b i):ℚ) * (cycleBernoulliValue (b j):ℚ)) =
      if i=j then cycleBernoulliP i else cycleBernoulliP i*cycleBernoulliP j := by
  have h := cycleBernoulli_joint ({i,j}:Finset (Fin n)) (fun _=>true)
  have hleft : (∑ b : Fin n → Bool, cycleBernoulliProductWeight b *
      (cycleBernoulliValue (b i):ℚ) * (cycleBernoulliValue (b j):ℚ)) =
      ∑ b : Fin n → Bool, if ∀ t ∈ ({i,j}:Finset (Fin n)), b t=true then cycleBernoulliProductWeight b else 0 := by
    apply Finset.sum_congr rfl
    intro b _
    cases hi : b i <;> cases hj : b j <;> simp [cycleBernoulliValue,hi,hj]
  rw [hleft,h]
  by_cases he : i=j
  · subst j
    simp [cycleBernoulliMass]
  · simp [Finset.prod_insert,he,cycleBernoulliMass]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliSum_mean (n : ℕ) :
    (∑ b : Fin n → Bool, cycleBernoulliProductWeight b*(cycleBernoulliSum b:ℚ)) =
      ∑ i : Fin n, cycleBernoulliP i := by
  simp_rw [cycleBernoulliSum,Nat.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [cycleBernoulli_mean_individual]

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliSum_second (n : ℕ) :
    (∑ b : Fin n → Bool, cycleBernoulliProductWeight b*(cycleBernoulliSum b:ℚ)^2) =
      (∑ i : Fin n, cycleBernoulliP i)^2 +
        ∑ i : Fin n, (cycleBernoulliP i-(cycleBernoulliP i)^2) := by
  calc
    _ = ∑ b : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, cycleBernoulliProductWeight b *
      (cycleBernoulliValue (b i):ℚ) * (cycleBernoulliValue (b j):ℚ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [cycleBernoulliSum,Nat.cast_sum,pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc,Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ b : Fin n → Bool, ∑ j : Fin n, cycleBernoulliProductWeight b *
      (cycleBernoulliValue (b i):ℚ) * (cycleBernoulliValue (b j):ℚ) := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n → Bool, cycleBernoulliProductWeight b *
      (cycleBernoulliValue (b i):ℚ) * (cycleBernoulliValue (b j):ℚ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, if i=j then cycleBernoulliP i else cycleBernoulliP i*cycleBernoulliP j := by
      simp_rw [cycleBernoulli_mean_pair]
    _ = _ := by
      have ht (i j : Fin n) : (if i=j then cycleBernoulliP i else cycleBernoulliP i*cycleBernoulliP j) =
          cycleBernoulliP i*cycleBernoulliP j +
            (if j=i then cycleBernoulliP i-(cycleBernoulliP i)^2 else 0) := by
        by_cases h : i=j
        · subst j
          simp only [if_true]
          ring
        · simp [h,Ne.symm h]
      simp_rw [ht,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',mem_univ,if_true]
      rw [← Finset.sum_mul,pow_two]

/-- The arithmetic of the two harmonic sums appearing in the source. 
Math Workspace anchor: h-b8d40641f5580d71
-/
noncomputable def cycleHarmonic (n : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 n, (j:ℚ)⁻¹
/-- Math Workspace anchor: h-b8d40641f5580d71 -/
noncomputable def cycleHarmonicSquare (n : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 n, ((j:ℚ)⁻¹)^2

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleHarmonic_shift {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∑ i ∈ range n, f (i+1)) = ∑ j ∈ Icc 1 n, f j := by
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi
    exact mem_Icc.mpr (by have := mem_range.mp hi; omega)
  · intro a _ b _ he
    omega
  · intro j hj
    have h := mem_Icc.mp hj
    exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
  · intro i _
    rfl

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliP_sum (n : ℕ) :
    (∑ i : Fin n, cycleBernoulliP i)=cycleHarmonic n := by
  unfold cycleBernoulliP cycleHarmonic
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i+1:ℕ):ℚ)⁻¹)]
  exact cycleHarmonic_shift n (fun j : ℕ => (j:ℚ)⁻¹)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem cycleBernoulliP_square_sum (n : ℕ) :
    (∑ i : Fin n, (cycleBernoulliP i)^2)=cycleHarmonicSquare n := by
  unfold cycleBernoulliP cycleHarmonicSquare
  rw [Fin.sum_univ_eq_sum_range (fun i => (((i+1:ℕ):ℚ)⁻¹)^2)]
  exact cycleHarmonic_shift n (fun j : ℕ => ((j:ℚ)⁻¹)^2)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
noncomputable def totalCycleMean (n : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), (totalCycleCount σ:ℚ))/(n.factorial:ℚ)

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
noncomputable def totalCycleVariance (n : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), (totalCycleCount σ:ℚ)^2)/(n.factorial:ℚ) -
    (totalCycleMean n)^2

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycleMean_eq (n : ℕ) : totalCycleMean n=cycleHarmonic n := by
  unfold totalCycleMean
  rw [totalCycle_expectation_eq_bernoulli n (fun k => (k:ℚ)),
    cycleBernoulliSum_mean,cycleBernoulliP_sum]

/-- The second-moment expression really is the finite centered variance. 
Math Workspace anchor: h-b8d40641f5580d71
-/
theorem totalCycleVariance_centered (n : ℕ) :
    totalCycleVariance n =
      (∑ σ : Equiv.Perm (Fin n), ((totalCycleCount σ:ℚ)-totalCycleMean n)^2)/(n.factorial:ℚ) := by
  have hs : (∑ σ : Equiv.Perm (Fin n), 2*(totalCycleCount σ:ℚ)*totalCycleMean n) =
      2*totalCycleMean n * ∑ σ : Equiv.Perm (Fin n), (totalCycleCount σ:ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    ring
  have hc : (∑ _σ : Equiv.Perm (Fin n), (totalCycleMean n)^2) =
      (n.factorial:ℚ)*(totalCycleMean n)^2 := by
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
  simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hs,hc]
  unfold totalCycleVariance totalCycleMean
  have hf : (n.factorial:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp; ring

/-- Math Workspace anchor: h-b8d40641f5580d71 -/
theorem totalCycleVariance_eq (n : ℕ) : totalCycleVariance n=cycleHarmonic n-cycleHarmonicSquare n := by
  unfold totalCycleVariance
  rw [totalCycle_expectation_eq_bernoulli n (fun k => (k:ℚ)^2),
    cycleBernoulliSum_second,totalCycleMean_eq,cycleBernoulliP_sum,
    Finset.sum_sub_distrib,cycleBernoulliP_sum,cycleBernoulliP_square_sum]
  ring

end MathLibrary.AnalyticCombinatorics

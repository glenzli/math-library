import MathLibrary.ApproximationTheory.RationalBest
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter
open scoped BigOperators Topology
noncomputable section
local notation "J" => Set.Icc (0:ℝ) 1

/-- Math Workspace anchor: h-ddc224230863464e
实际给定误差下，多项式系数线性约束为网格 q≥0、两边约束、采样分母归一化。 -/
def GridRationalFeasible {ι : Type*} [Fintype ι] (x : ι → J) (f : C(J,ℝ))
    (ε : ℝ) (m n : ℕ) (p q : ℝ[X]) : Prop :=
  p.natDegree≤m ∧ q.natDegree≤n ∧
  (∀ i, 0≤q.eval (x i).val ∧
    (f (x i)-ε)*q.eval (x i).val ≤ p.eval (x i).val ∧
    p.eval (x i).val ≤ (f (x i)+ε)*q.eval (x i).val) ∧
  ∑ i, q.eval (x i).val = 1

def gridEvalLinear {ι : Type*} (x : ι → J) : ℝ[X] →ₗ[ℝ] (ι → ℝ) where
  toFun p i := p.eval (x i).val
  map_add' := by intro p q; ext i; simp
  map_smul' := by intro c p; ext i; simp [Polynomial.smul_eq_C_mul]

def gridResidualLinear {ι : Type*} (x : ι → J) (f : C(J,ℝ)) (ε : ℝ) :
    (ℝ[X] × ℝ[X]) →ₗ[ℝ] (ι → ℝ × ℝ) where
  toFun z i := (z.1.eval (x i).val-(f (x i)-ε)*z.2.eval (x i).val,
    (f (x i)+ε)*z.2.eval (x i).val-z.1.eval (x i).val)
  map_add' := by
    intro p q
    ext i <;> simp [eval_add] <;> ring
  map_smul' := by
    intro c p
    ext i <;> simp [Polynomial.smul_eq_C_mul] <;> ring

theorem grid_feasible_linear_constraints {ι : Type*} [Fintype ι] (x : ι → J)
    (f : C(J,ℝ)) (ε : ℝ) (m n : ℕ) (p q : ℝ[X]) :
    GridRationalFeasible x f ε m n p q ↔
      p.natDegree≤m ∧ q.natDegree≤n ∧
      (∀ i, 0≤gridEvalLinear x q i ∧ 0≤(gridResidualLinear x f ε (p,q) i).1 ∧
        0≤(gridResidualLinear x f ε (p,q) i).2) ∧
      ∑ i, gridEvalLinear x q i = 1 := by
  simp [GridRationalFeasible,gridEvalLinear,gridResidualLinear,sub_nonneg]

/-- Legitimate whole-interval approximants induce the normalized grid relaxation. -/
theorem rational_global_implies_grid {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → J)
    (f : C(J,ℝ)) {ε : ℝ} {m n : ℕ} (p q : ℝ[X])
    (hpq : PositiveRationalPair 0 1 m n p q)
    (herr : rationalError f (rationalMap p q hpq.2.2)≤ε) :
    ∃ P Q : ℝ[X], GridRationalFeasible x f ε m n P Q := by
  classical
  let c := ∑ i, q.eval (x i).val
  have hc : 0<c := Finset.sum_pos (fun i _ => hpq.2.2 (x i).val (x i).property) Finset.univ_nonempty
  let P := C c⁻¹*p
  let Q := C c⁻¹*q
  refine ⟨P,Q, (natDegree_C_mul_le _ _).trans hpq.1, (natDegree_C_mul_le _ _).trans hpq.2.1, ?_,?_⟩
  · intro i
    have hq := hpq.2.2 (x i).val (x i).property
    have hh := ContinuousMap.norm_coe_le_norm (f-rationalMap p q hpq.2.2) (x i)
    have h := abs_le.mp (hh.trans herr)
    change -ε ≤ f (x i)-p.eval (x i).val/q.eval (x i).val ∧ f (x i)-p.eval (x i).val/q.eval (x i).val≤ε at h
    have hlo : f (x i)-ε ≤ p.eval (x i).val/q.eval (x i).val := by linarith [h.2]
    have hhi : p.eval (x i).val/q.eval (x i).val ≤ f (x i)+ε := by linarith [h.1]
    have hl := (le_div_iff₀ hq).mp hlo
    have hu := (div_le_iff₀ hq).mp hhi
    simp only [P,Q,eval_mul,eval_C]
    refine ⟨mul_nonneg (inv_nonneg.mpr hc.le) hq.le,?_,?_⟩
    · simpa only [mul_left_comm (f (x i)-ε) _] using mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hc.le)
    · simpa only [mul_left_comm (f (x i)+ε) _] using mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hc.le)
  · simp only [Q,eval_mul,eval_C,← Finset.mul_sum]
    exact inv_mul_cancel₀ hc.ne'

/-- Math Workspace anchor: h-8e7711ccdcb2d0ce
网格无解严格排除全一致误差≤ε；反向不成立。 -/
theorem rational_grid_infeasible_strict_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → J) (f : C(J,ℝ)) {ε : ℝ} (m n : ℕ)
    (h : ¬ ∃ p q, GridRationalFeasible x f ε m n p q) :
    ε < Metric.infDist f (RationalClass 0 1 m n) := by
  obtain ⟨r,hr,herr⟩ := rational_best_attains_infimum (by norm_num : (0:ℝ)<1) m n f
  by_contra! hle
  rw [← herr] at hle
  obtain ⟨p,q,hPQ,rfl⟩ := hr
  exact h (rational_global_implies_grid x f p q hPQ hle)

def bernsteinMonomialCoeff (N k j : ℕ) : ℝ :=
  (k.choose j : ℝ)/(N.choose j : ℝ)

def rationalBernsteinCoeff (q : ℝ[X]) (N k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (q.natDegree+1), q.coeff j * bernsteinMonomialCoeff N k j

private theorem bernstein_monomial_term {N j k : ℕ} (hj : j≤k) (hk : k≤N) :
    C (bernsteinMonomialCoeff N k j)*bernsteinPolynomial ℝ N k =
      X^j * bernsteinPolynomial ℝ (N-j) (k-j) := by
  have hNj : (0:ℝ)<N.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hk)
  have he : (N.choose k : ℝ)*(k.choose j : ℝ) =
      (N.choose j : ℝ)*((N-j).choose (k-j) : ℝ) := by exact_mod_cast Nat.choose_mul hj
  have he' : bernsteinMonomialCoeff N k j*(N.choose k : ℝ)=((N-j).choose (k-j) : ℝ) := by
    unfold bernsteinMonomialCoeff
    apply (div_mul_eq_mul_div _ _ _).trans
    apply (div_eq_iff hNj.ne').mpr
    linarith [he]
  have hpow : (X:ℝ[X])^k = X^j*X^(k-j) := by rw [← pow_add]; congr 1; omega
  have hsub : N-j-(k-j)=N-k := by omega
  have hcast (a : ℕ) : (a : ℝ[X]) = C (a : ℝ) := by simp
  simp only [bernsteinPolynomial, hcast, hpow, hsub]
  calc
    _ = C (bernsteinMonomialCoeff N k j*(N.choose k : ℝ))*X^j*X^(k-j)*(1-X)^(N-k) := by rw [C_mul]; ring
    _ = _ := by rw [he']; ring

theorem bernstein_monomial_exact {N j : ℕ} (hj : j≤N) :
    (X:ℝ[X])^j = ∑ k ∈ Finset.range (N+1), C (bernsteinMonomialCoeff N k j)*bernsteinPolynomial ℝ N k := by
  let F (k : ℕ) := C (bernsteinMonomialCoeff N k j)*bernsteinPolynomial ℝ N k
  change X^j=∑ k ∈ Finset.range (N+1), F k
  have hsplit : N+1=j+(N-j+1) := by omega
  rw [hsplit,Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range j, F k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [F,bernsteinMonomialCoeff,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  rw [hz,zero_add]
  calc
    _ = X^j * (∑ k ∈ Finset.range (N-j+1), bernsteinPolynomial ℝ (N-j) k) := by rw [bernsteinPolynomial.sum,mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : k+j≤N := by have hh := Finset.mem_range.mp hk; omega
      have ht := bernstein_monomial_term (N:=N) (j:=j) (k:=j+k) (by omega) (by omega)
      simpa [F] using ht.symm

theorem rational_bernstein_expansion (q : ℝ[X]) {N : ℕ} (hN : q.natDegree≤N) :
    q = ∑ k ∈ Finset.range (N+1), C (rationalBernsteinCoeff q N k)*bernsteinPolynomial ℝ N k := by
  calc
    q = ∑ j ∈ Finset.range (q.natDegree+1), C (q.coeff j)*X^j := q.as_sum_range_C_mul_X_pow
    _ = ∑ j ∈ Finset.range (q.natDegree+1),
        ∑ k ∈ Finset.range (N+1), C (q.coeff j * bernsteinMonomialCoeff N k j)*bernsteinPolynomial ℝ N k := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j≤N := by have hh := Finset.mem_range.mp hj; omega
      rw [bernstein_monomial_exact hjN,Finset.mul_sum]
      simp only [C_mul,mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [rationalBernsteinCoeff,map_sum,Finset.sum_mul]

private theorem bernstein_eval_nonneg (N k : ℕ) (x : J) :
    0≤(bernsteinPolynomial ℝ N k).eval x.val := by
  simp [bernsteinPolynomial]
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg x.property.1 _))
    (pow_nonneg (sub_nonneg.mpr x.property.2) _)

private theorem bernstein_eval_sum (N : ℕ) (x : J) :
    ∑ k ∈ Finset.range (N+1), (bernsteinPolynomial ℝ N k).eval x.val=1 := by
  rw [← Polynomial.eval_finset_sum,bernsteinPolynomial.sum,eval_one]

/-- Math Workspace anchor: h-58c332721c935165
实际 Bernstein 基展开、非负单位分配、系数共同下界给全区间分母下界；高阶表示不改变多项式。 -/
theorem bernstein_coeff_lower_certificate (q : ℝ[X]) {N : ℕ} (hN : q.natDegree≤N)
    (δ : ℝ) (hδ : ∀ k≤N, δ≤rationalBernsteinCoeff q N k) :
    ∀ x : J, δ≤q.eval x.val := by
  intro x
  nth_rw 1 [rational_bernstein_expansion q hN]
  rw [eval_finset_sum]
  calc
    δ = ∑ k ∈ Finset.range (N+1), δ*(bernsteinPolynomial ℝ N k).eval x.val := by
      rw [← Finset.mul_sum,bernstein_eval_sum,mul_one]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k hk
      simp only [eval_mul,eval_C]
      exact mul_le_mul_of_nonneg_right (hδ k (by have h := Finset.mem_range.mp hk; omega)) (bernstein_eval_nonneg N k x)

private theorem bmc_nonneg (N k j : ℕ) : 0≤bernsteinMonomialCoeff N k j := by
  unfold bernsteinMonomialCoeff
  positivity

private theorem bmc_le_one {N k j : ℕ} (hk : k≤N) (hj : j≤N) :
    bernsteinMonomialCoeff N k j≤1 := by
  have hNj : (0:ℝ)<N.choose j := by exact_mod_cast Nat.choose_pos hj
  exact (div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose j hk) hNj.le)

private theorem bmc_desc_ratio {N k j : ℕ} (hj : j≤N) :
    bernsteinMonomialCoeff N k j = (k.descFactorial j:ℝ)/(N.descFactorial j:ℝ) := by
  unfold bernsteinMonomialCoeff
  have hf : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hNj : (0:ℝ)<N.choose j := by exact_mod_cast Nat.choose_pos hj
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

theorem bernstein_monomial_product {N k j : ℕ} (hj : j≤N) :
    bernsteinMonomialCoeff N k j =
      ∏ l ∈ Finset.range j, ((k-l:ℕ):ℝ)/((N-l:ℕ):ℝ) := by
  rw [bmc_desc_ratio hj,Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range,
    Nat.cast_prod,Nat.cast_prod,Finset.prod_div_distrib]

private theorem bmc_succ {N k j : ℕ} (hj : j+1≤N) :
    bernsteinMonomialCoeff N k (j+1) =
      bernsteinMonomialCoeff N k j * (((k-j:ℕ):ℝ)/((N-j:ℕ):ℝ)) := by
  rw [bernstein_monomial_product hj,Finset.prod_range_succ,← bernstein_monomial_product (by omega : j≤N)]

theorem bernstein_monomial_uniform_bound {N k j : ℕ} (hN : 0<N) (hk : k≤N) (hsize : 2*j≤N) :
    |bernsteinMonomialCoeff N k j-((k:ℝ)/N)^j| ≤ (j:ℝ)^2/N := by
  induction j with
  | zero => simp [bernsteinMonomialCoeff]
  | succ j ih =>
    have hjN : j+1≤N := by omega
    have hj : j≤N := by omega
    have hN' : (0:ℝ)<N := by exact_mod_cast hN
    have hkN : (k:ℝ)≤N := by exact_mod_cast hk
    have hNfj : (0:ℝ)<((N-j:ℕ):ℝ) := by exact_mod_cast (show 0<N-j by omega)
    let t := (k:ℝ)/N
    let A := bernsteinMonomialCoeff N k j
    let b := ((k-j:ℕ):ℝ)/((N-j:ℕ):ℝ)
    have ht0 : 0≤t := by dsimp [t]; positivity
    have ht1 : t≤1 := div_le_one_of_le₀ hkN hN'.le
    have hb0 : 0≤b := by dsimp [b]; positivity
    have hb1 : b≤1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le_sub_right hk j) hNfj.le
    have hdiff : |b-t|≤2*(j:ℝ)/N := by
      by_cases hkj : j≤k
      · dsimp [b,t]
        rw [Nat.cast_sub hkj,Nat.cast_sub hj]
        have hNj : 0<(N:ℝ)-(j:ℝ) := by
          have h : (j:ℝ)<N := by exact_mod_cast (show j<N by omega)
          linarith
        have hj2 : 2*(j:ℝ)≤N := by exact_mod_cast (show 2*j≤N by omega)
        have he : ((k:ℝ)-(j:ℝ))/((N:ℝ)-(j:ℝ))-(k:ℝ)/N =
            -((j:ℝ)*((N:ℝ)-(k:ℝ))/((N:ℝ)*((N:ℝ)-(j:ℝ)))) := by field_simp; ring
        have hnon : 0≤(j:ℝ)*((N:ℝ)-(k:ℝ))/((N:ℝ)*((N:ℝ)-(j:ℝ))) :=
          div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hkN)) (by positivity)
        rw [he,abs_neg,abs_of_nonneg hnon]
        have hh : (j:ℝ)*((N:ℝ)-(k:ℝ))≤(2*(j:ℝ))*((N:ℝ)-(j:ℝ)) := by
          have h := mul_le_mul_of_nonneg_left (show (N:ℝ)-(k:ℝ)≤2*((N:ℝ)-(j:ℝ)) by linarith) (by positivity : 0≤(j:ℝ))
          nlinarith
        have heq : 2*(j:ℝ)/N = (2*(j:ℝ)*((N:ℝ)-(j:ℝ)))/((N:ℝ)*((N:ℝ)-(j:ℝ))) := by field_simp
        rw [heq]
        exact div_le_div_of_nonneg_right hh (by positivity)
      · dsimp [b,t]
        rw [Nat.sub_eq_zero_of_le (by omega : k≤j),Nat.cast_zero,zero_div,zero_sub,abs_neg,abs_of_nonneg ht0]
        exact (div_le_div_of_nonneg_right (by exact_mod_cast (show k≤2*j by omega)) hN'.le)
    have hA : |A-t^j|≤(j:ℝ)^2/N := ih (by omega)
    have heq : A*b-t^(j+1) = (A-t^j)*b+t^j*(b-t) := by rw [pow_succ]; ring
    rw [bmc_succ hjN]
    change |A*b-t^(j+1)|≤_
    rw [heq]
    calc
      _ ≤ |(A-t^j)*b|+|t^j*(b-t)| := abs_add_le _ _
      _ ≤ (j:ℝ)^2/N+2*(j:ℝ)/N := by
        rw [abs_mul,abs_mul,abs_of_nonneg hb0,abs_of_nonneg (pow_nonneg ht0 _)]
        have htp : t^j≤1 := pow_le_one₀ ht0 ht1
        have h1 := mul_le_mul hA hb1 hb0 (by positivity : 0≤(j:ℝ)^2/N)
        have h2 := mul_le_mul htp hdiff (abs_nonneg _) zero_le_one
        linarith
      _ ≤ _ := by rw [Nat.cast_succ]; apply (le_div_iff₀ hN').mpr; field_simp; nlinarith


def bernsteinCoeffErrorConstant (q : ℝ[X]) : ℝ :=
  ∑ j ∈ Finset.range (q.natDegree+1), |q.coeff j| *(j:ℝ)^2

theorem rational_bernstein_uniform_bound (q : ℝ[X]) {N k : ℕ} (hN : 0<N)
    (hk : k≤N) (hsize : 2*q.natDegree≤N) :
    |rationalBernsteinCoeff q N k-q.eval ((k:ℝ)/N)|≤bernsteinCoeffErrorConstant q/N := by
  rw [rationalBernsteinCoeff,Polynomial.eval_eq_sum_range,← Finset.sum_sub_distrib]
  calc
    _ = |∑ j ∈ Finset.range (q.natDegree+1), q.coeff j*(bernsteinMonomialCoeff N k j-((k:ℝ)/N)^j)| := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ j ∈ Finset.range (q.natDegree+1), |q.coeff j*(bernsteinMonomialCoeff N k j-((k:ℝ)/N)^j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [bernsteinCoeffErrorConstant,Finset.sum_div]
      apply Finset.sum_le_sum
      intro j hj
      have hjN : 2*j≤N := by have h := Finset.mem_range.mp hj; omega
      rw [abs_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (bernstein_monomial_uniform_bound hN hk hjN) (abs_nonneg _)

/-- Math Workspace anchor: h-471f60e2fde1216f
正多项式的高阶 Bernstein 系数终于统一严格正；完整单项式变换、积公式、统一 O(1/N) 界。 -/
theorem rational_bernstein_eventually_positive (q : ℝ[X])
    (hq : ∀ x ∈ J, 0<q.eval x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ N₀ : ℕ, ∀ N≥N₀, q.natDegree≤N ∧
      ∀ k≤N, δ≤rationalBernsteinCoeff q N k := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1))
    q.continuous.continuousOn
  let η := q.eval x
  have hη : 0<η := hq x hx
  let K := bernsteinCoeffErrorConstant q
  have hK : 0≤K := by unfold K bernsteinCoeffErrorConstant; positivity
  obtain ⟨B,hB⟩ := exists_nat_gt (2*K/η)
  let N₀ := max (max 1 (2*q.natDegree)) B
  refine ⟨η/2,by positivity,N₀,?_⟩
  intro N hN
  have hsize : 2*q.natDegree≤N := (le_max_right 1 _).trans ((le_max_left _ _).trans hN)
  have hpos : 0<N := by have hh := (le_max_left 1 (2*q.natDegree)).trans ((le_max_left _ B).trans hN); omega
  have hBN : B≤N := (le_max_right _ B).trans hN
  refine ⟨by omega,?_⟩
  intro k hk
  have hNp : (0:ℝ)<N := by exact_mod_cast hpos
  have hkN : (k:ℝ)≤N := by exact_mod_cast hk
  have ht : (k:ℝ)/N ∈ J := ⟨by positivity,div_le_one_of_le₀ hkN hNp.le⟩
  have hqmin : η≤q.eval ((k:ℝ)/N) := hmin ht
  have hbound := rational_bernstein_uniform_bound q hpos hk hsize
  have hsmall : K/(N:ℝ) < η/2 := by
    apply (div_lt_iff₀ hNp).mpr
    have hh := (div_lt_iff₀ hη).mp hB
    have hb : (B:ℝ)≤N := by exact_mod_cast hBN
    nlinarith [mul_le_mul_of_nonneg_right hb hη.le]
  have habs := (abs_le.mp hbound).1
  change - (K/(N:ℝ)) ≤ rationalBernsteinCoeff q N k-q.eval ((k:ℝ)/N) at habs
  linarith

/-- The coefficient inequalities are linear in the original coefficients at a fixed
ambient degree, not extra candidate degrees. -/
def rationalBernsteinCoeffLinear (n N : ℕ) : ℝ[X] →ₗ[ℝ] (ℕ → ℝ) where
  toFun p k := ∑ j ∈ Finset.range (n+1), p.coeff j*bernsteinMonomialCoeff N k j
  map_add' := by
    intro p q
    ext k
    simp [coeff_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c p
    ext k
    simp [coeff_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem rationalBernsteinCoeffLinear_apply {q : ℝ[X]} {n N k : ℕ} (hn : q.natDegree≤n) :
    rationalBernsteinCoeffLinear n N q k = rationalBernsteinCoeff q N k := by
  change (∑ j ∈ Finset.range (n+1), q.coeff j*bernsteinMonomialCoeff N k j) = _
  unfold rationalBernsteinCoeff
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hj'
  have h : q.natDegree<j := by simp only [Finset.mem_range,not_lt] at hj'; omega
  simp [coeff_eq_zero_of_natDegree_lt h]

def rationalGridMaximum {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → J) (f r : C(J,ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |f (x i)-r (x i)|)

private theorem rationalGridMaximum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → J) (f r : C(J,ℝ)) (M : ℝ) :
    rationalGridMaximum x f r≤M ↔ ∀ i, |f (x i)-r (x i)|≤M := by
  constructor
  · intro h i
    exact (Finset.le_sup' _ (Finset.mem_univ i)).trans h
  · intro h
    exact Finset.sup'_le _ _ (fun i _ => h i)

private theorem rationalGridMaximum_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → J) (f r : C(J,ℝ)) : 0≤rationalGridMaximum x f r := by
  let i : ι := Classical.choice inferInstance
  exact (abs_nonneg (f (x i)-r (x i))).trans (Finset.le_sup' (fun i => |f (x i)-r (x i)|) (Finset.mem_univ i))

def polyUniformNorm (p : ℝ[X]) : ℝ := ‖p.toContinuousMapOn J‖

private theorem poly_eval_bound (p : ℝ[X]) (x : J) : |p.eval x.val|≤polyUniformNorm p :=
  ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn J) x

theorem rational_derivative_bound (p q : ℝ[X]) {δ : ℝ} (hδ : 0<δ)
    (hq : ∀ x ∈ J, δ≤q.eval x) (x : ℝ) (hx : x∈J) :
    |deriv (fun y : ℝ => p.eval y/q.eval y) x| ≤
      polyUniformNorm p.derivative/δ+
      polyUniformNorm p*polyUniformNorm q.derivative/δ^2 := by
  have hqpos : 0<q.eval x := hδ.trans_le (hq x hx)
  have hd := ((p.hasDerivAt x).div (q.hasDerivAt x) hqpos.ne').deriv
  change deriv (fun y : ℝ => p.eval y/q.eval y) x = _ at hd
  rw [hd]
  have he : (p.derivative.eval x*q.eval x-p.eval x*q.derivative.eval x)/(q.eval x)^2 =
      p.derivative.eval x/q.eval x-p.eval x*q.derivative.eval x/(q.eval x)^2 := by field_simp
  rw [he]
  calc
    _ ≤ |p.derivative.eval x/q.eval x|+|p.eval x*q.derivative.eval x/(q.eval x)^2| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_div,abs_of_pos hqpos,abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hqpos)]
      apply add_le_add
      · exact div_le_div₀ (norm_nonneg _) (poly_eval_bound p.derivative ⟨x,hx⟩) hδ (hq x hx)
      · have hp := poly_eval_bound p ⟨x,hx⟩
        have hqd := poly_eval_bound q.derivative ⟨x,hx⟩
        have hn : |p.eval x| *|q.derivative.eval x|≤polyUniformNorm p*polyUniformNorm q.derivative :=
          mul_le_mul hp hqd (abs_nonneg _) (norm_nonneg _)
        have hden : δ^2≤(q.eval x)^2 := by nlinarith [hq x hx]
        exact div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn (by positivity) hden

/-- Math Workspace anchor: h-2b4797278f4d2a34
实际商导数界和最近网格 Lipschitz 全域上界，精确常数。 -/
theorem rational_grid_error_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → J) (f : C(J,ℝ)) (p q : ℝ[X]) {δ L η : ℝ}
    (hδ : 0<δ) (hq : ∀ x ∈ J, δ≤q.eval x)
    (hL : 0≤L) (hlip : ∀ x y : J, |f x-f y|≤L*|x.val-y.val|)
    (hη : 0≤η) (hcover : ∀ y : J, ∃ i, |y.val-(x i).val|≤η) :
    rationalError f (rationalMap p q (fun y hy => hδ.trans_le (hq y hy))) ≤
      rationalGridMaximum x f (rationalMap p q (fun y hy => hδ.trans_le (hq y hy))) +
      η*(L+polyUniformNorm p.derivative/δ+polyUniformNorm p*polyUniformNorm q.derivative/δ^2) := by
  let r := rationalMap p q (fun y hy => hδ.trans_le (hq y hy))
  let K := polyUniformNorm p.derivative/δ+polyUniformNorm p*polyUniformNorm q.derivative/δ^2
  have hK : 0≤K := by dsimp [K,polyUniformNorm]; positivity
  have hr (y z : J) : |r y-r z|≤K*|y.val-z.val| := by
    have hd (x : ℝ) (hx : x∈J) : DifferentiableAt ℝ (fun t : ℝ => p.eval t/q.eval t) x :=
      ((p.hasDerivAt x).div (q.hasDerivAt x) (hδ.trans_le (hq x hx)).ne').differentiableAt
    have hb (x : ℝ) (hx : x∈J) : ‖deriv (fun t : ℝ => p.eval t/q.eval t) x‖≤K :=
      rational_derivative_bound p q hδ hq x hx
    exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le hd hb z.property y.property
  change ‖f-r‖≤rationalGridMaximum x f r+η*(L+polyUniformNorm p.derivative/δ+polyUniformNorm p*polyUniformNorm q.derivative/δ^2)
  have hnonneg : 0≤rationalGridMaximum x f r+η*(L+polyUniformNorm p.derivative/δ+polyUniformNorm p*polyUniformNorm q.derivative/δ^2) := by
    have h := rationalGridMaximum_nonneg x f r
    dsimp [polyUniformNorm] at *
    positivity
  apply (ContinuousMap.norm_le _ hnonneg).mpr
  intro y
  obtain ⟨i,hi⟩ := hcover y
  let z := x i
  have hz : |f z-r z|≤rationalGridMaximum x f r := Finset.le_sup' (fun i => |f (x i)-r (x i)|) (Finset.mem_univ i)
  have hF := hlip y z
  have hR := hr y z
  change |f y-r y|≤_
  have he : f y-r y=(f z-r z)+(f y-f z)-(r y-r z) := by ring
  rw [he]
  calc
    _ ≤ |f z-r z|+|f y-f z|+|r y-r z| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ rationalGridMaximum x f r+L*|y.val-z.val|+K*|y.val-z.val| := by linarith
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hi (add_nonneg hL hK)
      change (L+K)*|y.val-z.val|≤(L+K)*η at h
      dsimp [K] at *
      nlinarith


local instance : Nonempty J := ⟨⟨0,by norm_num⟩⟩

def endpointGrid (i : Fin 2) : J :=
  ⟨(i.val:ℝ),by
    exact ⟨by positivity,by exact_mod_cast (show i.val≤1 by omega)⟩⟩

def gridCounterexampleDenominator : ℝ[X] := (X-C (1/2:ℝ))^2-C (1/16:ℝ)

/-- Math Workspace anchor: h-480bde9ae7853b9f
原 q=(x−1/2)^2−1/16 两端3/16，乘8/3后各1/2，网格零误差；中间负且1/4、3/4真实根。 -/
theorem grid_counterexample :
    let q := gridCounterexampleDenominator
    let Q := C (8/3:ℝ)*q
    q.eval 0=3/16 ∧ q.eval 1=3/16 ∧ q.eval (1/2) = -1/16 ∧
    q.eval (1/4)=0 ∧ q.eval (3/4)=0 ∧
    GridRationalFeasible endpointGrid (0:C(J,ℝ)) 0 0 2 0 Q ∧
    ¬ (∀ x∈J, 0<Q.eval x) := by
  dsimp
  have hq : gridCounterexampleDenominator.natDegree≤2 := by
    unfold gridCounterexampleDenominator
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow]
    have h := natDegree_sub_le (X:ℝ[X]) (C (1/2:ℝ))
    simp at h
    simp
  have h0 : gridCounterexampleDenominator.eval 0=3/16 := by norm_num [gridCounterexampleDenominator]
  have h1 : gridCounterexampleDenominator.eval 1=3/16 := by norm_num [gridCounterexampleDenominator]
  have hmid : gridCounterexampleDenominator.eval (1/2) = -1/16 := by norm_num [gridCounterexampleDenominator]
  refine ⟨h0,h1,hmid,by norm_num [gridCounterexampleDenominator],by norm_num [gridCounterexampleDenominator],?_,?_⟩
  · refine ⟨by simp,(natDegree_C_mul_le _ _).trans hq,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [endpointGrid, Fin.val_zero, Fin.val_one, eval_mul,h0,h1]
    · rw [Fin.sum_univ_two]
      norm_num [endpointGrid,eval_mul,h0,h1]
  · intro h
    have hh := h (1/2) (by norm_num)
    norm_num [eval_mul,hmid] at hh

theorem grid_feasible_not_global_upper :
    ∃ f : C(J,ℝ), (∃ p q : ℝ[X], GridRationalFeasible endpointGrid f 0 0 0 p q) ∧
      0<Metric.infDist f (RationalClass 0 1 0 0) := by
  let f := (X*(1-X):ℝ[X]).toContinuousMapOn J
  refine ⟨f,⟨0,C (1/2:ℝ),by simp,by simp,?_ ,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [endpointGrid,f,Polynomial.eval_mul,Polynomial.eval_sub]
  · rw [Fin.sum_univ_two]
    norm_num
  · obtain ⟨r,hr,hErr⟩ := rational_best_attains_infimum (by norm_num : (0:ℝ)<1) 0 0 f
    rw [← hErr]
    by_contra! h
    have heq : f=r := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    obtain ⟨p,q,hpq,rfl⟩ := hr
    have hp : p=C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by have h := hpq.1; omega)
    have hq : q=C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by have h := hpq.2.1; omega)
    have h0 := congrArg (fun g : C(J,ℝ) => g ⟨0,by norm_num⟩) heq
    have hmid := congrArg (fun g : C(J,ℝ) => g ⟨1/2,by norm_num⟩) heq
    have he0 : p.eval 0= p.coeff 0 := by nth_rw 1 [hp]; simp
    have he1 : p.eval (1/2)=p.coeff 0 := by nth_rw 1 [hp]; simp
    have hq0 : q.eval 0=q.coeff 0 := by nth_rw 1 [hq]; simp
    have hq1 : q.eval (1/2)=q.coeff 0 := by nth_rw 1 [hq]; simp
    change f ⟨0,by norm_num⟩=p.eval 0/q.eval 0 at h0
    change f ⟨1/2,by norm_num⟩=p.eval (1/2)/q.eval (1/2) at hmid
    rw [he0,hq0] at h0
    rw [he1,hq1] at hmid
    norm_num [f,Polynomial.eval_mul,Polynomial.eval_sub] at h0 hmid
    linarith

def positiveQuadratic : ℝ[X] := X^2-X+C (1/3:ℝ)

private theorem positiveQuadratic_degree : positiveQuadratic.natDegree=2 := by
  unfold positiveQuadratic
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (by simp)) (by simp))
  · norm_num [coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_C]

private theorem quadratic_coeff_formula {N k : ℕ} (hN : 2≤N) :
    rationalBernsteinCoeff positiveQuadratic N k =
      1/3-(k:ℝ)/N+(k:ℝ)*((k:ℝ)-1)/((N:ℝ)*((N:ℝ)-1)) := by
  have hN0 : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hN1 : (N:ℝ) - 1 ≠ 0 := by
    have h : (2:ℝ)≤N := by exact_mod_cast hN
    linarith
  rw [rationalBernsteinCoeff,positiveQuadratic_degree]
  simp [Finset.sum_range_succ,positiveQuadratic,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_C,
    bernsteinMonomialCoeff,Nat.cast_choose_two]
  field_simp
  ring

/-- Math Workspace anchor: h-761cf822b1b10c66
二阶系数 (1/3,−1/6,1/3)、全域最小1/12；五阶六项精确、正下界1/30。 -/
theorem quadratic_bernstein_positive_example :
    (∀ x : ℝ, positiveQuadratic.eval x≥1/12) ∧
    rationalBernsteinCoeff positiveQuadratic 2 0=1/3 ∧
    rationalBernsteinCoeff positiveQuadratic 2 1= -1/6 ∧
    rationalBernsteinCoeff positiveQuadratic 2 2=1/3 ∧
    rationalBernsteinCoeff positiveQuadratic 5 0=1/3 ∧
    rationalBernsteinCoeff positiveQuadratic 5 1=2/15 ∧
    rationalBernsteinCoeff positiveQuadratic 5 2=1/30 ∧
    rationalBernsteinCoeff positiveQuadratic 5 3=1/30 ∧
    rationalBernsteinCoeff positiveQuadratic 5 4=2/15 ∧
    rationalBernsteinCoeff positiveQuadratic 5 5=1/3 ∧
    (∀ x : J, 1/30≤positiveQuadratic.eval x.val) := by
  have h2 (k : ℕ) := quadratic_coeff_formula (N:=2) (k:=k) (by norm_num)
  have h5 (k : ℕ) := quadratic_coeff_formula (N:=5) (k:=k) (by norm_num)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    norm_num [positiveQuadratic,eval_add,eval_sub,eval_pow]
    nlinarith [sq_nonneg (x-1/2)]
  · rw [h2]; norm_num
  · rw [h2]; norm_num
  · rw [h2]; norm_num
  · rw [h5]; norm_num
  · rw [h5]; norm_num
  · rw [h5]; norm_num
  · rw [h5]; norm_num
  · rw [h5]; norm_num
  · rw [h5]; norm_num
  · apply bernstein_coeff_lower_certificate positiveQuadratic (N:=5) (by rw [positiveQuadratic_degree]; norm_num) _
    intro k hk
    interval_cases k <;> rw [h5] <;> norm_num

theorem endpoint_grid_infeasible_constant (f : C(J,ℝ))
    (h0 : f ⟨0,by norm_num⟩ = -1) (h1 : f ⟨1,by norm_num⟩=1)
    (ε : ℝ) (he : ε<1) (n : ℕ) :
    ¬ ∃ p q, GridRationalFeasible endpointGrid f ε 0 n p q := by
  rintro ⟨p,q,hp,_,hgrid,hnorm⟩
  have hp' : p=C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have ha := hgrid (0:Fin 2)
  have hb := hgrid (1:Fin 2)
  have H0 : endpointGrid 0 = (⟨0,by norm_num⟩:J) := by apply Subtype.ext; norm_num [endpointGrid]
  have H1 : endpointGrid 1 = (⟨1,by norm_num⟩:J) := by apply Subtype.ext; norm_num [endpointGrid]
  rw [H0] at ha
  rw [H1] at hb
  change 0≤q.eval 0 ∧ (f ⟨0,by norm_num⟩-ε)*q.eval 0≤p.eval 0 ∧ p.eval 0≤(f ⟨0,by norm_num⟩+ε)*q.eval 0 at ha
  change 0≤q.eval 1 ∧ (f ⟨1,by norm_num⟩-ε)*q.eval 1≤p.eval 1 ∧ p.eval 1≤(f ⟨1,by norm_num⟩+ε)*q.eval 1 at hb
  rw [h0,hp',eval_C] at ha
  rw [h1,hp',eval_C] at hb
  have hp0 : p.coeff 0≤0 := ha.2.2.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.1)
  have hp1 : 0≤p.coeff 0 := (mul_nonneg (by linarith) hb.1).trans hb.2.1
  have hpc := le_antisymm hp0 hp1
  have hq0 : q.eval 0=0 := by nlinarith [ha.2.2, mul_nonneg (show 0≤1-ε by linarith) ha.1]
  have hq1 : q.eval 1=0 := by nlinarith [hb.2.1, mul_nonneg (show 0≤1-ε by linarith) hb.1]
  rw [Fin.sum_univ_two,H0,H1] at hnorm
  change q.eval 0+q.eval 1=1 at hnorm
  rw [hq0,hq1] at hnorm
  norm_num at hnorm

/-- Math Workspace anchor: h-bef39570d7114a76
端点目标−1,1及常分子，ε<1 任意分母次数均无网格解；若全域 |f|≤1，严格最佳误差1。 -/
theorem endpoint_constant_best_error (f : C(J,ℝ))
    (h0 : f ⟨0,by norm_num⟩ = -1) (h1 : f ⟨1,by norm_num⟩=1)
    (h : ∀ x : J, |f x|≤1) (n : ℕ) :
    Metric.infDist f (RationalClass 0 1 0 n) = 1 := by
  apply le_antisymm
  · have hPair : PositiveRationalPair 0 1 0 n 0 1 := ⟨by simp,by simp,by simp⟩
    have heq : rationalMap 0 1 hPair.2.2 = (0:C(J,ℝ)) := by ext x; simp
    have hzero : (0:C(J,ℝ))∈RationalClass 0 1 0 n := ⟨0,1,hPair,heq.symm⟩
    exact (Metric.infDist_le_dist_of_mem hzero).trans (by rw [dist_zero_right]; exact (ContinuousMap.norm_le _ (by norm_num)).mpr h)
  · by_contra! hh
    have hbad := endpoint_grid_infeasible_constant f h0 h1 (Metric.infDist f (RationalClass 0 1 0 n)) hh n
    exact lt_irrefl _ (rational_grid_infeasible_strict_lower endpointGrid f 0 n hbad)

def positiveHump : ℝ[X] := 1+X-X^2

private theorem positiveHump_degree : positiveHump.natDegree=2 := by
  unfold positiveHump
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (by simp)) (by simp))
  · norm_num [coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one]

theorem positiveHump_bernstein_formula {N k : ℕ} (hN : 2≤N) (hk : k≤N) :
    positiveHump.natDegree=2 ∧
    rationalBernsteinCoeff positiveHump N k=1+(k:ℝ)*((N:ℝ)-(k:ℝ))/((N:ℝ)*((N:ℝ)-1)) ∧
    1≤rationalBernsteinCoeff positiveHump N k := by
  have hN0 : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hN1 : (N:ℝ)-1>0 := by
    have h : (2:ℝ)≤N := by exact_mod_cast hN
    linarith
  have hNk : (k:ℝ)≤N := by exact_mod_cast hk
  have heq : rationalBernsteinCoeff positiveHump N k=1+(k:ℝ)*((N:ℝ)-(k:ℝ))/((N:ℝ)*((N:ℝ)-1)) := by
    rw [rationalBernsteinCoeff,positiveHump_degree]
    simp [Finset.sum_range_succ,positiveHump,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one,
      bernsteinMonomialCoeff,Nat.cast_choose_two]
    field_simp
    ring
  exact ⟨positiveHump_degree,heq,by rw [heq]; have h := div_nonneg (mul_nonneg (by positivity : 0≤(k:ℝ)) (sub_nonneg.mpr hNk)) (by positivity : 0≤(N:ℝ)*((N:ℝ)-1)); linarith⟩

/-- Math Workspace anchor: h-cea4594da6db851f
q=1+X−X² 任意 N≥2 的系数1+k/N−k(k−1)/(N(N−1))=1+k(N−k)/(N(N−1))≥1；仍实际二次。 -/
theorem positiveHump_bernstein_certificate {N : ℕ} (hN : 2≤N) :
    positiveHump.natDegree=2 ∧
    (∀ k≤N, 1≤rationalBernsteinCoeffLinear 2 N positiveHump k) ∧
    (∀ x : J, 1≤positiveHump.eval x.val) := by
  have hcoeff : ∀ k≤N, 1≤rationalBernsteinCoeff positiveHump N k := fun k hk => (positiveHump_bernstein_formula hN hk).2.2
  refine ⟨positiveHump_degree,?_,bernstein_coeff_lower_certificate positiveHump (positiveHump_degree ▸ hN) _ hcoeff⟩
  intro k hk
  rw [rationalBernsteinCoeffLinear_apply positiveHump_degree.le]
  exact hcoeff k hk


def threePointGrid (i : Fin 3) : J :=
  ⟨(i.val:ℝ)/2,by
    have hi : (i.val:ℝ)≤2 := by exact_mod_cast (show i.val≤2 by omega)
    exact ⟨by positivity,by linarith⟩⟩

theorem threePointGrid_cover (x : J) : ∃ i : Fin 3, |x.val-(threePointGrid i).val|≤1/4 := by
  by_cases h₁ : x.val≤1/4
  · refine ⟨0,?_⟩
    norm_num [threePointGrid]
    rw [abs_of_nonneg x.property.1]
    exact h₁
  · by_cases h₂ : x.val≤3/4
    · refine ⟨1,?_⟩
      norm_num [threePointGrid]
      apply abs_le.mpr
      constructor <;> linarith
    · refine ⟨2,?_⟩
      norm_num [threePointGrid]
      apply abs_le.mpr
      constructor <;> linarith [x.property.2]

def unitLinearTarget : C(J,ℝ) := X.toContinuousMapOn J

theorem unitLinearTarget_apply (x : J) : unitLinearTarget x=x.val := by simp [unitLinearTarget]

theorem onePlusX_pos (x : ℝ) (hx : x∈J) : 0 < (1+X:ℝ[X]).eval x := by
  simp; linarith [hx.1]

def unitRationalFit : C(J,ℝ) := rationalMap X (1+X) onePlusX_pos

theorem unitRationalFit_residual (x : J) :
    unitLinearTarget x-unitRationalFit x=x.val^2/(1+x.val) := by
  rw [unitLinearTarget_apply]
  simp [unitRationalFit,Polynomial.eval_add]
  have hx : (1:ℝ)+x.val≠0 := by linarith [x.property.1]
  field_simp
  ring

theorem unitRationalFit_derivative (x : ℝ) (hx : x∈J) :
    HasDerivAt (fun y : ℝ => y^2/(1+y)) (1-(1+x)⁻¹^2) x := by
  have hx' : (1:ℝ)+x≠0 := by linarith [hx.1]
  have h := ((hasDerivAt_id x).pow 2).div ((hasDerivAt_id x).const_add 1) hx'
  convert h using 1
  simp
  field_simp
  ring

theorem residual_derivative_range (x : ℝ) (hx : x∈J) :
    0≤1-(1+x)⁻¹^2 ∧ 1-(1+x)⁻¹^2≤3/4 := by
  have h₀ : 0<1+x := by linarith [hx.1]
  have hl : (1/2:ℝ) ≤ (1+x)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ h₀).mpr (by linarith [hx.2])
  have hu : (1+x)⁻¹≤1 := by
    rw [← one_div]
    exact (div_le_one_of_le₀ (by linarith [hx.1]) h₀.le)
  constructor <;> nlinarith

private theorem unitLinear_norm : polyUniformNorm (X:ℝ[X])=1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    simp only [Real.norm_eq_abs,Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,eval_X]
    simpa [abs_of_nonneg x.property.1] using x.property.2
  · have h := ContinuousMap.norm_coe_le_norm ((X:ℝ[X]).toContinuousMapOn J) (⟨1,by norm_num⟩ : J)
    simpa [polyUniformNorm] using h

private theorem unitPoly_norm : polyUniformNorm (1:ℝ[X])=1 := by
  unfold polyUniformNorm
  have he : (1:ℝ[X]).toContinuousMapOn J=(1:C(J,ℝ)) := by ext x; simp
  rw [he,norm_one]

/-- Math Workspace anchor: h-f83f143b2b5f59c9
f=x,r=x/(1+x)，实际网格值0,1/6,1/2，最大1/2；分项界5/4、直接导数界11/16、真实误差1/2。 -/
theorem rational_grid_example_exact :
    (unitLinearTarget (threePointGrid 0)-unitRationalFit (threePointGrid 0)=0) ∧
    (unitLinearTarget (threePointGrid 1)-unitRationalFit (threePointGrid 1)=1/6) ∧
    (unitLinearTarget (threePointGrid 2)-unitRationalFit (threePointGrid 2)=1/2) ∧
    rationalGridMaximum threePointGrid unitLinearTarget unitRationalFit=1/2 ∧
    rationalError unitLinearTarget unitRationalFit≤5/4 ∧
    rationalError unitLinearTarget unitRationalFit≤11/16 ∧
    rationalError unitLinearTarget unitRationalFit=1/2 := by
  have he0 : unitLinearTarget (threePointGrid 0)-unitRationalFit (threePointGrid 0)=0 := by
    rw [unitRationalFit_residual]; norm_num [threePointGrid]
  have he1 : unitLinearTarget (threePointGrid 1)-unitRationalFit (threePointGrid 1)=1/6 := by
    rw [unitRationalFit_residual]; norm_num [threePointGrid]
  have he2 : unitLinearTarget (threePointGrid 2)-unitRationalFit (threePointGrid 2)=1/2 := by
    rw [unitRationalFit_residual]; norm_num [threePointGrid]
  have hmax : rationalGridMaximum threePointGrid unitLinearTarget unitRationalFit=1/2 := by
    apply le_antisymm
    · apply (rationalGridMaximum_le _ _ _ _).mpr
      intro i
      fin_cases i <;> rw [unitRationalFit_residual] <;> norm_num [threePointGrid]
    · have h := Finset.le_sup' (fun i : Fin 3 => |unitLinearTarget (threePointGrid i)-unitRationalFit (threePointGrid i)|) (Finset.mem_univ 2)
      simpa [rationalGridMaximum,he2] using h
  have hsep : rationalError unitLinearTarget unitRationalFit≤5/4 := by
    have hq : ∀ x∈J, (1:ℝ)≤(1+X:ℝ[X]).eval x := by intro x hx; simp; linarith [hx.1]
    have hf : ∀ x y : J, |unitLinearTarget x-unitLinearTarget y|≤1*|x.val-y.val| := by
      intro x y
      simp [unitLinearTarget_apply]
    have h := rational_grid_error_bound threePointGrid unitLinearTarget X (1+X) (δ:=1) (L:=1) (η:=1/4)
      (by norm_num) hq (by norm_num) hf (by norm_num) threePointGrid_cover
    change rationalError unitLinearTarget unitRationalFit≤rationalGridMaximum _ _ unitRationalFit+_ at h
    have hp' : (X:ℝ[X]).derivative=1 := by simp
    have hq' : (1+X:ℝ[X]).derivative=1 := by simp
    rw [hmax,hp',hq',unitLinear_norm,unitPoly_norm] at h
    norm_num at h
    exact h
  have hdir : rationalError unitLinearTarget unitRationalFit≤11/16 := by
    apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    obtain ⟨i,hi⟩ := threePointGrid_cover x
    let y := threePointGrid i
    have hder (t : ℝ) (ht : t∈J) : DifferentiableAt ℝ (fun z : ℝ => z^2/(1+z)) t :=
      (unitRationalFit_derivative t ht).differentiableAt
    have hdb (t : ℝ) (ht : t∈J) : ‖deriv (fun z : ℝ => z^2/(1+z)) t‖≤3/4 := by
      rw [(unitRationalFit_derivative t ht).deriv,Real.norm_eq_abs,abs_of_nonneg (residual_derivative_range t ht).1]
      exact (residual_derivative_range t ht).2
    have hd := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le hder hdb y.property x.property
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hd
    have hb : |unitLinearTarget y-unitRationalFit y|≤1/2 := by
      rw [← hmax]
      exact Finset.le_sup' (fun i : Fin 3 => |unitLinearTarget (threePointGrid i)-unitRationalFit (threePointGrid i)|) (Finset.mem_univ i)
    rw [unitRationalFit_residual] at hb
    change |unitLinearTarget x-unitRationalFit x|≤_
    rw [unitRationalFit_residual]
    calc
      _ = |(x.val^2/(1+x.val)-y.val^2/(1+y.val))+y.val^2/(1+y.val)| := by ring_nf
      _ ≤ |x.val^2/(1+x.val)-y.val^2/(1+y.val)|+|y.val^2/(1+y.val)| := abs_add_le _ _
      _ ≤ 11/16 := by linarith
  have hexact : rationalError unitLinearTarget unitRationalFit=1/2 := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
      intro x
      change |unitLinearTarget x-unitRationalFit x|≤_
      rw [unitRationalFit_residual,abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [x.property.1]))]
      apply (div_le_iff₀ (by linarith [x.property.1] : 0<1+x.val)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr x.property.2) x.property.1]
    · have h := ContinuousMap.norm_coe_le_norm (unitLinearTarget-unitRationalFit) (threePointGrid 2)
      change |unitLinearTarget (threePointGrid 2)-unitRationalFit (threePointGrid 2)|≤_ at h
      rw [he2,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at h
      exact h
  exact ⟨he0,he1,he2,hmax,hsep,hdir,hexact⟩


theorem gridCounterexample_normalization :
    (C (8/3:ℝ)*gridCounterexampleDenominator).eval 0 = 1/2 ∧
    (C (8/3:ℝ)*gridCounterexampleDenominator).eval 1 = 1/2 ∧
    (C (8/3:ℝ)*gridCounterexampleDenominator).eval (1/2) < 0 := by
  norm_num [gridCounterexampleDenominator,eval_mul]

theorem positiveQuadratic_square_identity (x : ℝ) :
    positiveQuadratic.eval x=(x-1/2)^2+1/12 := by
  simp [positiveQuadratic,eval_add,eval_sub,eval_pow]
  ring

theorem positiveQuadratic_sharp_minimum : positiveQuadratic.eval (1/2)=1/12 := by
  rw [positiveQuadratic_square_identity]
  norm_num

theorem rational_residual_monotone :
    MonotoneOn (fun x : ℝ => x^2/(1+x)) J := by
  intro x hx y hy hxy
  have hp : 0<(1:ℝ)+x := by linarith [hx.1]
  have hq : 0<(1:ℝ)+y := by linarith [hy.1]
  apply (div_le_div_iff₀ hp hq).mpr
  have h : 0≤(y-x)*(x+y+x*y) := mul_nonneg (sub_nonneg.mpr hxy)
    (add_nonneg (add_nonneg hx.1 hy.1) (mul_nonneg hx.1 hy.1))
  nlinarith

theorem positiveHump_bernstein_expanded {N k : ℕ} (hN : 2≤N) (hk : k≤N) :
    rationalBernsteinCoeff positiveHump N k =
      1+(k:ℝ)/N-(k:ℝ)*((k:ℝ)-1)/((N:ℝ)*((N:ℝ)-1)) := by
  rw [(positiveHump_bernstein_formula hN hk).2.1]
  have hN0 : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hN1 : (N:ℝ)-1≠0 := by
    have h : (2:ℝ)≤N := by exact_mod_cast hN
    linarith
  field_simp
  ring

end
end MathLibrary.ApproximationTheory

import MathLibrary.ApproximationTheory.RationalCertificates
import MathLibrary.ApproximationTheory.DefectSensitiveRational

namespace MathLibrary.ApproximationTheory
open Polynomial Set Filter ContinuousMap
open scoped BigOperators Topology
noncomputable section
local notation "J" => Set.Icc (0:ℝ) 1

theorem rg_monomial_desc {N k j : ℕ} (hj : j≤N) :
    bernsteinMonomialCoeff N k j=(k.descFactorial j:ℝ)/(N.descFactorial j:ℝ) := by
  unfold bernsteinMonomialCoeff
  have hf : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hNj : (0:ℝ)<N.choose j := by exact_mod_cast Nat.choose_pos hj
  simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp

theorem rg_factor_diff {N k j : ℕ} (hN : 0<N) (hk : k≤N) (hj : j<N) :
    |((k-j:ℕ):ℝ)/((N-j:ℕ):ℝ)-(k:ℝ)/N|≤(j:ℝ)/N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hkN : (k:ℝ)≤N := by exact_mod_cast hk
  have hjN : (j:ℝ)<N := by exact_mod_cast hj
  by_cases hkj : j≤k
  · have hkj' : (j:ℝ)≤k := by exact_mod_cast hkj
    have hNj : 0<(N:ℝ)-(j:ℝ) := sub_pos.mpr hjN
    rw [Nat.cast_sub hkj,Nat.cast_sub hj.le]
    have he : ((k:ℝ)-(j:ℝ))/((N:ℝ)-(j:ℝ))-(k:ℝ)/N =
        -((j:ℝ)*((N:ℝ)-(k:ℝ))/((N:ℝ)*((N:ℝ)-(j:ℝ)))) := by field_simp; ring
    rw [he,abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hkN)) (mul_nonneg hn.le hNj.le))]
    apply (div_le_iff₀ (mul_pos hn hNj)).mpr
    rw [show (j:ℝ)/N*((N:ℝ)*((N:ℝ)-(j:ℝ)))=(j:ℝ)*((N:ℝ)-(j:ℝ)) by field_simp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hkj' _) (Nat.cast_nonneg _)
  · rw [Nat.sub_eq_zero_of_le (by omega : k≤j),Nat.cast_zero,zero_div,zero_sub,abs_neg,abs_of_nonneg (by positivity : 0≤(k:ℝ)/N)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show k≤j by omega)) hn.le

theorem rg_monomial_sharp {N k j : ℕ} (hN : 0<N) (hk : k≤N) (hj : j≤N) :
    |bernsteinMonomialCoeff N k j-((k:ℝ)/N)^j|≤(j:ℝ)*((j:ℝ)-1)/(2*N) := by
  induction j with
  | zero => simp [bernsteinMonomialCoeff]
  | succ j ih =>
    have hj0 : j≤N := by omega
    have hjs : j<N := by omega
    have hn : 0<(N:ℝ) := by exact_mod_cast hN
    let t := (k:ℝ)/N
    let A := bernsteinMonomialCoeff N k j
    let b := ((k-j:ℕ):ℝ)/((N-j:ℕ):ℝ)
    have ht0 : 0≤t := by dsimp [t]; positivity
    have ht1 : t≤1 := div_le_one_of_le₀ (by exact_mod_cast hk) hn.le
    have hb0 : 0≤b := by dsimp [b]; positivity
    have hb1 : b≤1 := div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le_sub_right hk j) (by positivity)
    have hdiff : |b-t|≤(j:ℝ)/N := rg_factor_diff hN hk hjs
    have hA : |A-t^j|≤(j:ℝ)*((j:ℝ)-1)/(2*N) := ih hj0
    have hpos : 0≤(j:ℝ)*((j:ℝ)-1)/(2*N) := (abs_nonneg _).trans hA
    have htp : t^j≤1 := pow_le_one₀ ht0 ht1
    have hbmc : bernsteinMonomialCoeff N k (j+1)=A*b := by
      rw [bernstein_monomial_product hj,Finset.prod_range_succ,←bernstein_monomial_product hj0]
    rw [hbmc]
    change |A*b-t^(j+1)|≤_
    rw [show A*b-t^(j+1)=(A-t^j)*b+t^j*(b-t) by rw [pow_succ]; ring]
    calc
      _ ≤ |(A-t^j)*b|+|t^j*(b-t)| := abs_add_le _ _
      _ ≤ (j:ℝ)*((j:ℝ)-1)/(2*N)+(j:ℝ)/N := by
        rw [abs_mul,abs_mul,abs_of_nonneg hb0,abs_of_nonneg (pow_nonneg ht0 _)]
        have h1 := mul_le_mul hA hb1 hb0 hpos
        have h2 := mul_le_mul htp hdiff (abs_nonneg _) zero_le_one
        linarith
      _ = _ := by rw [Nat.cast_succ]; field_simp; ring

def rgSharpC (q : ℝ[X]) (n : ℕ) : ℝ :=
  (1/2)*∑ j ∈ Finset.range (n+1), |q.coeff j| * (j:ℝ)*((j:ℝ)-1)

theorem rg_coeff_exact_desc (q : ℝ[X]) {n N k : ℕ} (hn : q.natDegree≤n) (hN : n≤N) :
    rationalBernsteinCoeff q N k =
      ∑ j ∈ Finset.range (n+1), q.coeff j*((k.descFactorial j:ℝ)/(N.descFactorial j:ℝ)) := by
  rw [←rationalBernsteinCoeffLinear_apply (n:=n) hn]
  change (∑ j ∈ Finset.range (n+1), q.coeff j*bernsteinMonomialCoeff N k j)=_
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤N := by have hh := Finset.mem_range.mp hj; omega
  rw [rg_monomial_desc h]

theorem rg_sharp_bound (q : ℝ[X]) {n N k : ℕ} (hn : q.natDegree≤n) (hN : 0<N)
    (hsize : n≤N) (hk : k≤N) :
    |rationalBernsteinCoeff q N k-q.eval ((k:ℝ)/N)|≤rgSharpC q n/N := by
  have hb := rationalBernsteinCoeffLinear_apply (N:=N) (k:=k) hn
  rw [←hb]
  change |(∑ j ∈ Finset.range (n+1), q.coeff j*bernsteinMonomialCoeff N k j)-q.eval ((k:ℝ)/N)|≤_
  have he : q.eval ((k:ℝ)/N)=∑ j ∈ Finset.range (n+1), q.coeff j*((k:ℝ)/N)^j := by
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj'
    have h : q.natDegree<j := by simp only [Finset.mem_range,not_lt] at hj'; omega
    simp [coeff_eq_zero_of_natDegree_lt h]
  rw [he,←Finset.sum_sub_distrib]
  calc
    _ = |∑ j ∈ Finset.range (n+1), q.coeff j*(bernsteinMonomialCoeff N k j-((k:ℝ)/N)^j)| := by
      congr 1
      apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ ∑ j ∈ Finset.range (n+1), |q.coeff j*(bernsteinMonomialCoeff N k j-((k:ℝ)/N)^j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [rgSharpC,Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j≤N := by have h := Finset.mem_range.mp hj; omega
      rw [abs_mul]
      calc
        _ ≤ |q.coeff j| * ((j:ℝ)*((j:ℝ)-1)/(2*N)) := mul_le_mul_of_nonneg_left (rg_monomial_sharp hN hk hj') (abs_nonneg _)
        _ = _ := by ring

def rgAffine (a b : ℝ) : ℝ[X] := Polynomial.C a+Polynomial.C (b-a)*X
def rgInverse (a b : ℝ) : ℝ[X] := Polynomial.C ((b-a)⁻¹)*(X-Polynomial.C a)

theorem rg_affine_eval (a b x : ℝ) : (rgAffine a b).eval x=a+(b-a)*x := by simp [rgAffine]
theorem rg_inverse_eval (a b x : ℝ) : (rgInverse a b).eval x=(x-a)/(b-a) := by simp [rgInverse,div_eq_mul_inv,mul_comm]
theorem rg_affine_degree (a b : ℝ) : (rgAffine a b).natDegree≤1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
theorem rg_inverse_degree (a b : ℝ) : (rgInverse a b).natDegree≤1 :=
  (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))

theorem rg_compose_inverse {a b : ℝ} (hab : a<b) (p : ℝ[X]) :
    (p.comp (rgAffine a b)).comp (rgInverse a b)=p := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_comp,rg_inverse_eval,rg_affine_eval]
  congr 1
  have h : b-a≠0 := sub_ne_zero.mpr hab.ne'
  field_simp [h]
  ring

/-- Math Workspace anchor: h-51909d2c795c69ac
任意非退化实闭区间仿射变换及任意实际次数≤n、N≥max(1,n) 的多项式，精确 Bernstein 系数下降阶乘式，统一误差常数 C_Q=½∑|c_k|k(k−1)，包括 k<j、零次、一次和 N=n。 -/
theorem rg_sharp_affine (a b : ℝ) (q : ℝ[X]) {n N k : ℕ} (hn : q.natDegree≤n)
    (hN : 0<N) (hsize : n≤N) (hk : k≤N) :
    let Q := q.comp (rgAffine a b)
    |rationalBernsteinCoeff Q N k-q.eval (a+(b-a)*((k:ℝ)/N))|≤rgSharpC Q n/N ∧
    Q=∑ j ∈ Finset.range (N+1), Polynomial.C (rationalBernsteinCoeff Q N j)*bernsteinPolynomial ℝ N j := by
  dsimp
  have hd : (q.comp (rgAffine a b)).natDegree≤n :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hn (rg_affine_degree a b)).trans (by simp))
  refine ⟨?_,rational_bernstein_expansion _ (hd.trans hsize)⟩
  have h := rg_sharp_bound (q.comp (rgAffine a b)) hd hN hsize hk
  rwa [eval_comp,rg_affine_eval] at h

theorem rg_positivity_sharp {a b : ℝ} (hab : a<b) (q : ℝ[X]) {n N : ℕ} (hn : q.natDegree≤n)
    (hN : 0<N) (hsize : n≤N) (δ : ℝ) (_hδ : 0<δ) (hq : ∀ x∈Icc a b,δ≤q.eval x)
    (hsmall : rgSharpC (q.comp (rgAffine a b)) n/N≤δ/2) :
    ∀ k≤N,δ/2≤rationalBernsteinCoeff (q.comp (rgAffine a b)) N k := by
  intro k hk
  have hnpos : (0:ℝ)<N := by exact_mod_cast hN
  have ht : (k:ℝ)/N∈J := ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hk) hnpos.le⟩
  have hx : a+(b-a)*((k:ℝ)/N)∈Icc a b := by
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) ht.1,mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab.le)]
  have h := (rg_sharp_affine a b q hn hN hsize hk).1
  linarith [(abs_le.mp h).1,hq _ hx,hsmall]


def rgBPoly (N : ℕ) (c : Fin (N+1)→ℝ) : ℝ[X] :=
  ∑ i, Polynomial.C (c i)*bernsteinPolynomial ℝ N i.val

theorem rg_bern_eval (N : ℕ) (i : Fin (N+1)) (t : J) :
    0≤(bernsteinPolynomial ℝ N i.val).eval t.val := by
  simp [bernsteinPolynomial]
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg t.property.1 _))
    (pow_nonneg (sub_nonneg.mpr t.property.2) _)

theorem rg_bern_sum (N : ℕ) (t : J) :
    ∑ i : Fin (N+1), (bernsteinPolynomial ℝ N i.val).eval t.val=1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (bernsteinPolynomial ℝ N j).eval t.val),←Polynomial.eval_finset_sum,bernsteinPolynomial.sum,eval_one]

theorem rg_bpoly_eval (N : ℕ) (c : Fin (N+1)→ℝ) (t : ℝ) :
    (rgBPoly N c).eval t=∑ i, c i*(bernsteinPolynomial ℝ N i.val).eval t := by
  simp [rgBPoly,Polynomial.eval_finset_sum]

theorem rg_bpoly_coeff (N : ℕ) (c : Fin (N+1)→ℝ) (j : ℕ) :
    (rgBPoly N c).coeff j=∑ i,c i*(bernsteinPolynomial ℝ N i.val).coeff j := by
  simp [rgBPoly,finset_sum_coeff,coeff_C_mul]

theorem rg_bpoly_bounds (N : ℕ) (c : Fin (N+1)→ℝ) (a b : ℝ)
    (hc : ∀ i,a≤c i ∧ c i≤b) (t : J) :
    a≤(rgBPoly N c).eval t.val ∧ (rgBPoly N c).eval t.val≤b := by
  rw [rg_bpoly_eval]
  constructor
  · calc
      a=∑ i : Fin (N+1), a*(bernsteinPolynomial ℝ N i.val).eval t.val := by rw [←Finset.mul_sum,rg_bern_sum,mul_one]
      _≤_ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i).1 (rg_bern_eval N i t))
  · calc
      _≤∑ i : Fin (N+1), b*(bernsteinPolynomial ℝ N i.val).eval t.val :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i).2 (rg_bern_eval N i t))
      _=b := by rw [←Finset.mul_sum,rg_bern_sum,mul_one]

theorem rg_bern_degree (N : ℕ) (i : Fin (N+1)) :
    (bernsteinPolynomial ℝ N i.val).natDegree≤N := by
  unfold bernsteinPolynomial
  have h : ((1:ℝ[X])-X).natDegree≤1 := (natDegree_sub_le _ _).trans (by simp)
  have hi : i.val≤N := by omega
  have h1 : ((X:ℝ[X])^i.val).natDegree ≤ i.val := by simp
  have h2 : (((1:ℝ[X])-X)^(N-i.val)).natDegree≤N-i.val := by
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left _ h).trans (by simp)
  have h3 : (((↑(N.choose i.val):ℝ[X]))*(X:ℝ[X])^i.val).natDegree ≤ i.val := by
    exact (natDegree_mul_le_of_le (show (↑(N.choose i.val):ℝ[X]).natDegree≤0 by simp) h1).trans (by simp)
  exact (natDegree_mul_le_of_le h3 h2).trans (by omega)

theorem rg_bpoly_degree (N : ℕ) (c : Fin (N+1)→ℝ) : (rgBPoly N c).natDegree≤N := by
  unfold rgBPoly
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (rg_bern_degree N i)

theorem rg_bpoly_expansion (q : ℝ[X]) {N : ℕ} (hN : q.natDegree≤N) :
    q=rgBPoly N (fun i => rationalBernsteinCoeff q N i.val) := by
  rw [rgBPoly,Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (rationalBernsteinCoeff q N j)*bernsteinPolynomial ℝ N j)]
  exact rational_bernstein_expansion q hN

theorem rg_bpoly_constant (N : ℕ) (c : ℝ) : rgBPoly N (fun _ => c)=Polynomial.C c := by
  rw [rgBPoly,Fin.sum_univ_eq_sum_range (fun j => Polynomial.C c*bernsteinPolynomial ℝ N j),←Finset.mul_sum,bernsteinPolynomial.sum,mul_one]

theorem rg_bpoly_zero_eval (N : ℕ) (c : Fin (N+1)→ℝ) : (rgBPoly N c).eval 0=c 0 := by
  rw [rg_bpoly_eval]
  simp [bernsteinPolynomial.eval_at_0]

theorem rg_bern_linearIndependent_aux (N k : ℕ) (hk : k≤N+1) :
    LinearIndependent ℝ fun i : Fin k => bernsteinPolynomial ℝ N i.val := by
  induction k with
  | zero => exact linearIndependent_empty_type
  | succ k ih =>
    apply linearIndependent_fin_succ'.mpr
    constructor
    · exact ih (le_of_lt hk)
    · clear ih
      simp only [add_le_add_iff_right] at hk
      simp only [Fin.val_last,Fin.init_def]
      dsimp
      apply Submodule.notMem_span_of_apply_notMem_span_image (@Polynomial.derivative ℝ _ ^ (N-k))
      simp only [not_exists,not_and,Submodule.mem_map,Submodule.span_image _]
      intro p m
      apply_fun Polynomial.eval (1:ℝ)
      simp only [Module.End.pow_apply]
      suffices (Polynomial.derivative^[N-k] p).eval 1=0 by
        rw [this]
        exact (bernsteinPolynomial.iterate_derivative_at_1_ne_zero ℝ N k hk).symm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ m
      · simp only [Set.mem_range,forall_exists_index,forall_apply_eq_imp_iff]
        rintro ⟨i,hi⟩
        simp only
        rw [bernsteinPolynomial.iterate_derivative_at_1_eq_zero_of_lt ℝ N ((tsub_lt_tsub_iff_left_of_le hk).mpr hi)]
      · simp
      · intro x y _ _ hx hy; simp [hx,hy]
      · intro a x _ hx; simp [hx]


theorem rg_bpoly_inj (N : ℕ) : Function.Injective (rgBPoly N) := by
  intro c d h
  have hlin := rg_bern_linearIndependent_aux N (N+1) le_rfl
  have hz : ∑ i : Fin (N+1), (c i-d i) • bernsteinPolynomial ℝ N i.val =0 := by
    simp only [Polynomial.smul_eq_C_mul,map_sub,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hh := (Fintype.linearIndependent_iff.mp hlin) (fun i => c i-d i) hz
  funext i
  exact sub_eq_zero.mp (hh i)

theorem rg_bpoly_canonical (N : ℕ) (c : Fin (N+1)→ℝ) (i : Fin (N+1)) :
    rationalBernsteinCoeff (rgBPoly N c) N i.val=c i := by
  have h := rg_bpoly_expansion _ (rg_bpoly_degree N c)
  exact (congrFun (rg_bpoly_inj N h) i).symm

theorem rg_bpoly_derivative_succ (N : ℕ) (c : Fin (N+2)→ℝ) :
    (rgBPoly (N+1) c).derivative =
      Polynomial.C (N+1:ℝ)*rgBPoly N (fun i => c i.succ-c i.castSucc) := by
  -- Separate the initial term and the terminal vanishing basis.
  simp only [rgBPoly,Polynomial.derivative_sum,Polynomial.derivative_C_mul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,bernsteinPolynomial.derivative_zero,bernsteinPolynomial.derivative_succ_aux]
  rw [show (↑(N+1):ℝ[X]) = Polynomial.C (N+1:ℝ) by simp]
  have hlast : bernsteinPolynomial ℝ N (N+1)=0 :=
    bernsteinPolynomial.eq_zero_of_lt ℝ (by simp)
  have hsum : ∑ i : Fin (N+1), Polynomial.C (c i.succ)*bernsteinPolynomial ℝ N (i.val+1) =
      ∑ i : Fin N, Polynomial.C (c i.castSucc.succ)*bernsteinPolynomial ℝ N (i.val+1) := by
    rw [Fin.sum_univ_castSucc]; simp [hlast]
  have hsum2 : ∑ i : Fin (N+1), Polynomial.C (c i.castSucc)*bernsteinPolynomial ℝ N i.val =
      Polynomial.C (c 0)*bernsteinPolynomial ℝ N 0+
        ∑ i : Fin N, Polynomial.C (c i.castSucc.succ)*bernsteinPolynomial ℝ N (i.val+1) := by
    rw [Fin.sum_univ_succ]
    rfl
  simp only [Nat.add_sub_cancel]
  have hcast : (↑N+1:ℝ[X])=Polynomial.C (N+1:ℝ) := by simp
  -- express left hand side as factor times difference of sums
  calc
    _ = Polynomial.C (N+1:ℝ)*
      ((∑ i : Fin (N+1), Polynomial.C (c i.succ)*bernsteinPolynomial ℝ N i.val)-
       (Polynomial.C (c 0)*bernsteinPolynomial ℝ N 0+
        ∑ i : Fin (N+1), Polynomial.C (c i.succ)*bernsteinPolynomial ℝ N (i.val+1))) := by
      rw [mul_sub,mul_add]
      rw [Finset.mul_sum,Finset.mul_sum]
      have hsum3 : (∑ i : Fin (N+1), Polynomial.C (c i.succ)*((↑N+1:ℝ[X])*(bernsteinPolynomial ℝ N i.val-bernsteinPolynomial ℝ N (i.val+1)))) =
          (∑ i : Fin (N+1), Polynomial.C (N+1:ℝ)*(Polynomial.C (c i.succ)*bernsteinPolynomial ℝ N i.val))-
          ∑ i : Fin (N+1), Polynomial.C (N+1:ℝ)*(Polynomial.C (c i.succ)*bernsteinPolynomial ℝ N (i.val+1)) := by
        rw [←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [hcast]
        ring
      rw [hsum3]
      ring
    _ = _ := by
      rw [hsum,←hsum2]
      congr 1
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sub,sub_mul]

theorem rg_bpoly_derivative_bound (N : ℕ) (c : Fin (N+1)→ℝ) (η B : ℝ)
    (hc : ∀ i,η≤c i ∧ c i≤B) (t : J) :
    |(rgBPoly N c).derivative.eval t.val|≤(N:ℝ)*(B-η) := by
  cases N with
  | zero =>
    simp [rgBPoly,bernsteinPolynomial]
  | succ N =>
    rw [rg_bpoly_derivative_succ,eval_mul,eval_C,abs_mul,abs_of_nonneg (by positivity : 0≤(N+1:ℝ)),Nat.cast_succ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := rg_bpoly_bounds N (fun i => c i.succ-c i.castSucc) (-(B-η)) (B-η)
      (fun i => ⟨by linarith [(hc i.succ).1,(hc i.castSucc).2],by linarith [(hc i.succ).2,(hc i.castSucc).1]⟩) t
    exact abs_le.mpr h


theorem rg_inverse_affine {a b : ℝ} (hab : a<b) (p : ℝ[X]) :
    (p.comp (rgInverse a b)).comp (rgAffine a b)=p := by
  apply Polynomial.funext
  intro x
  rw [eval_comp,eval_comp,rg_affine_eval,rg_inverse_eval]
  congr 1
  have h : b-a≠0 := sub_ne_zero.mpr hab.ne'
  field_simp [h]
  ring

def rgCoord {a b : ℝ} (hab : a<b) (x : Icc a b) : J :=
  ⟨(x.val-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr x.property.1) (sub_nonneg.mpr hab.le),
    div_le_one_of_le₀ (sub_le_sub_right x.property.2 a) (sub_nonneg.mpr hab.le)⟩⟩

def rgPhys (a b : ℝ) (N : ℕ) (c : Fin (N+1)→ℝ) : ℝ[X] :=
  (rgBPoly N c).comp (rgInverse a b)

theorem rg_phys_degree (a b : ℝ) (N : ℕ) (c : Fin (N+1)→ℝ) :
    (rgPhys a b N c).natDegree≤(rgBPoly N c).natDegree :=
  natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (rg_inverse_degree a b)).trans (by simp))

theorem rg_phys_eval {a b : ℝ} (hab : a<b) (N : ℕ) (c : Fin (N+1)→ℝ) (x : Icc a b) :
    (rgPhys a b N c).eval x.val=(rgBPoly N c).eval (rgCoord hab x).val := by
  simp [rgPhys,eval_comp,rg_inverse_eval,rgCoord]

theorem rg_phys_derivative {a b : ℝ} (hab : a<b) (N : ℕ) (c : Fin (N+1)→ℝ) (x : Icc a b) :
    (rgPhys a b N c).derivative.eval x.val=(rgBPoly N c).derivative.eval (rgCoord hab x).val/(b-a) := by
  have hL : b-a≠0 := sub_ne_zero.mpr hab.ne'
  simp [rgPhys,Polynomial.derivative_comp,rgInverse,rgCoord,div_eq_mul_inv,eval_comp]
  ring_nf

theorem rg_phys_bounds {a b : ℝ} (hab : a<b) (N : ℕ) (c : Fin (N+1)→ℝ) (η B : ℝ)
    (hc : ∀ i,η≤c i ∧ c i≤B) (x : Icc a b) :
    η≤(rgPhys a b N c).eval x.val ∧ (rgPhys a b N c).eval x.val≤B ∧
    |(rgPhys a b N c).derivative.eval x.val|≤(N:ℝ)*(B-η)/(b-a) := by
  have hh := rg_bpoly_bounds N c η B hc (rgCoord hab x)
  have hder := rg_bpoly_derivative_bound N c η B hc (rgCoord hab x)
  rw [rg_phys_eval hab,rg_phys_derivative hab,abs_div,abs_of_pos (sub_pos.mpr hab)]
  exact ⟨hh.1,hh.2,div_le_div_of_nonneg_right hder (sub_nonneg.mpr hab.le)⟩

abbrev rgParam (m N : ℕ) := (Fin (m+1)→ℝ) × (Fin (N+1)→ℝ)

def rgK (m n N : ℕ) (A η B : ℝ) : Set (rgParam m N) :=
  {z | (∀ i,-A≤z.1 i ∧ z.1 i≤A) ∧ (∀ j,η≤z.2 j ∧ z.2 j≤B) ∧
    (rgBPoly N z.2).natDegree≤n ∧ z.2 0=1}

theorem rg_k_nonempty {m n N : ℕ} {A η B : ℝ} (hA : 0<A) (hη1 : η≤1) (hB : 1≤B) :
    (rgK m n N A η B).Nonempty := by
  refine ⟨(fun _ => 0,fun _ => 1),?_,?_,?_,rfl⟩
  · intro i
    exact ⟨by linarith,hA.le⟩
  · exact fun _ => ⟨hη1,hB⟩
  · rw [rg_bpoly_constant]; simp

theorem rg_bpoly_coeff_cont (N j : ℕ) : Continuous (fun c : Fin (N+1)→ℝ => (rgBPoly N c).coeff j) := by
  simp_rw [rg_bpoly_coeff]
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)

def rgCoeffLinear (N j : ℕ) : (Fin (N+1)→ℝ) →ₗ[ℝ] ℝ where
  toFun c := (rgBPoly N c).coeff j
  map_add' := by
    intro u v
    simp only [rg_bpoly_coeff,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro t c
    simp only [rg_bpoly_coeff,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem rg_k_finite_linear (m n N : ℕ) (A η B : ℝ) (z : rgParam m N) :
    z∈rgK m n N A η B ↔
      (∀ i,-A≤z.1 i ∧ z.1 i≤A) ∧ (∀ j,η≤z.2 j ∧ z.2 j≤B) ∧
        (∀ j : Fin (N+1), n<j.val → rgCoeffLinear N j.val z.2=0) ∧ z.2 0=1 := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun j hj => (Polynomial.natDegree_le_iff_coeff_eq_zero.mp h.2.2.1) j.val hj,h.2.2.2⟩
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨h1,h2,Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_,h4⟩
    intro j hj
    by_cases h : j≤N
    · exact h3 ⟨j,by omega⟩ hj
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((rg_bpoly_degree N z.2).trans_lt (lt_of_not_ge h))

theorem rg_k_compact (m n N : ℕ) (A η B : ℝ) : IsCompact (rgK m n N A η B) := by
  let P : Set (Fin (m+1)→ℝ) := Set.pi univ (fun _ => Icc (-A) A)
  let Q : Set (Fin (N+1)→ℝ) := Set.pi univ (fun _ => Icc η B)
  have hp : IsCompact P := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hq : IsCompact Q := isCompact_univ_pi (fun _ => isCompact_Icc)
  let D : Set (rgParam m N) := {z | (rgBPoly N z.2).natDegree≤n}
  have hD : IsClosed D := by
    have hset : D=⋂ j : {j : ℕ // n<j}, {z : rgParam m N | (rgBPoly N z.2).coeff j.val=0} := by
      ext z
      simp only [D,Set.mem_setOf_eq,Set.mem_iInter,Polynomial.natDegree_le_iff_coeff_eq_zero,Subtype.forall]
    rw [hset]
    exact isClosed_iInter (fun j => isClosed_eq ((rg_bpoly_coeff_cont N j.val).comp continuous_snd) continuous_const)
  let F : Set (rgParam m N) := {z | z.2 0=1}
  have hF : IsClosed F := isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_const
  have hset : rgK m n N A η B=(P×ˢQ)∩(D∩F) := by
    ext z
    change ((∀ i,-A≤z.1 i ∧ z.1 i≤A) ∧ (∀ j,η≤z.2 j ∧ z.2 j≤B) ∧
      (rgBPoly N z.2).natDegree≤n ∧ z.2 0=1) ↔
      ((∀ i∈(Set.univ : Set (Fin (m+1))), z.1 i∈Icc (-A) A) ∧
       (∀ j∈(Set.univ : Set (Fin (N+1))), z.2 j∈Icc η B)) ∧
      ((rgBPoly N z.2).natDegree≤n ∧ z.2 0=1)
    simp only [Set.mem_univ,true_implies,Set.mem_Icc,and_assoc]
  rw [hset]
  exact (hp.prod hq).inter_right (hD.inter hF)

theorem rg_pair_legal {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (z : rgParam m N) (hz : z∈rgK m n N A η B) :
    PositiveRationalPair a b m n (rgPhys a b m z.1) (rgPhys a b N z.2) := by
  refine ⟨(rg_phys_degree _ _ _ _).trans (rg_bpoly_degree _ _),(rg_phys_degree _ _ _ _).trans hz.2.2.1,?_⟩
  intro x hx
  exact hη.trans_le ((rg_phys_bounds hab N z.2 η B hz.2.1 ⟨x,hx⟩).1)

def rgR {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (z : rgK m n N A η B) : C(Icc a b,ℝ) :=
  rationalMap (rgPhys a b m z.val.1) (rgPhys a b N z.val.2) (rg_pair_legal hab hη z.val z.property).2.2

theorem rg_k_correspond {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ}
    (hnN : n≤N) (p q : ℝ[X]) :
    (∃ z∈rgK m n N A η B, p=rgPhys a b m z.1 ∧ q=rgPhys a b N z.2) ↔
    p.natDegree≤m ∧ q.natDegree≤n ∧ q.eval a=1 ∧
      (∀ i : Fin (m+1), -A≤rationalBernsteinCoeff (p.comp (rgAffine a b)) m i.val ∧
        rationalBernsteinCoeff (p.comp (rgAffine a b)) m i.val≤A) ∧
      (∀ j : Fin (N+1), η≤rationalBernsteinCoeff (q.comp (rgAffine a b)) N j.val ∧
        rationalBernsteinCoeff (q.comp (rgAffine a b)) N j.val≤B) := by
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    have hP := rg_phys_degree a b m z.1
    have hQ := rg_phys_degree a b N z.2
    refine ⟨hP.trans (rg_bpoly_degree _ _),hQ.trans hz.2.2.1,?_,?_,?_⟩
    · rw [rgPhys,eval_comp,rg_inverse_eval,sub_self,zero_div,rg_bpoly_zero_eval]
      exact hz.2.2.2
    · intro i; rw [rgPhys,rg_inverse_affine hab,rg_bpoly_canonical]; exact hz.1 i
    · intro j; rw [rgPhys,rg_inverse_affine hab,rg_bpoly_canonical]; exact hz.2.1 j
  · rintro ⟨hp,hq,hqa,hcp,hcq⟩
    have hp' : (p.comp (rgAffine a b)).natDegree≤m :=
      natDegree_comp_le.trans ((Nat.mul_le_mul hp (rg_affine_degree a b)).trans (by simp))
    have hq' : (q.comp (rgAffine a b)).natDegree≤n :=
      natDegree_comp_le.trans ((Nat.mul_le_mul hq (rg_affine_degree a b)).trans (by simp))
    let z : rgParam m N := (fun i => rationalBernsteinCoeff (p.comp (rgAffine a b)) m i.val,
      fun j => rationalBernsteinCoeff (q.comp (rgAffine a b)) N j.val)
    have hP : p.comp (rgAffine a b)=rgBPoly m z.1 := rg_bpoly_expansion _ hp'
    have hQ : q.comp (rgAffine a b)=rgBPoly N z.2 := rg_bpoly_expansion _ (hq'.trans hnN)
    refine ⟨z,⟨hcp,hcq,by rw [←hQ]; exact hq',?_⟩,?_,?_⟩
    · rw [←rg_bpoly_zero_eval N z.2,←hQ,eval_comp,rg_affine_eval,mul_zero,add_zero]
      exact hqa
    · rw [rgPhys,←hP,rg_compose_inverse hab]
    · rw [rgPhys,←hQ,rg_compose_inverse hab]


theorem rg_bpoly_eval_cont (N : ℕ) :
    Continuous (fun ct : (Fin (N+1)→ℝ)×ℝ => (rgBPoly N ct.1).eval ct.2) := by
  simp_rw [rg_bpoly_eval]
  exact continuous_finset_sum _ (fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((bernsteinPolynomial ℝ N i.val).continuous.comp continuous_snd))

theorem rg_phys_eval_cont (a b : ℝ) (N : ℕ) :
    Continuous (fun ct : (Fin (N+1)→ℝ)×ℝ => (rgPhys a b N ct.1).eval ct.2) := by
  simp_rw [rgPhys,eval_comp]
  exact (rg_bpoly_eval_cont N).comp (continuous_fst.prodMk ((rgInverse a b).continuous.comp continuous_snd))

theorem rg_r_cont {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η) :
    Continuous (rgR hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : rgK m n N A η B × Icc a b =>
    (rgPhys a b m z.1.val.1).eval z.2.val/(rgPhys a b N z.1.val.2).eval z.2.val)
  have hz : Continuous (fun z : rgK m n N A η B × Icc a b => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun z : rgK m n N A η B × Icc a b => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hp := (rg_phys_eval_cont a b m).comp ((continuous_fst.comp hz).prodMk hx)
  have hq := (rg_phys_eval_cont a b N).comp ((continuous_snd.comp hz).prodMk hx)
  exact hp.div hq (fun z => ((rg_pair_legal hab hη z.1.val z.1.property).2.2 z.2.val z.2.property).ne')

def rgGridError {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι→Icc a b) (f r : C(Icc a b,ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |f (x i)-r (x i)|)

theorem rg_grid_error_le {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι→Icc a b) (f r : C(Icc a b,ℝ)) (M : ℝ) :
    rgGridError x f r≤M ↔ ∀ i, |f (x i)-r (x i)|≤M := by
  constructor
  · intro h i
    exact (Finset.le_sup' _ (Finset.mem_univ i)).trans h
  · intro h
    exact Finset.sup'_le _ _ (fun i _ => h i)

theorem rg_grid_error_nonneg {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι→Icc a b) (f r : C(Icc a b,ℝ)) : 0≤rgGridError x f r := by
  let i : ι := Classical.choice inferInstance
  exact (abs_nonneg (f (x i)-r (x i))).trans (Finset.le_sup' (fun i => |f (x i)-r (x i)|) (Finset.mem_univ i))

theorem rg_grid_error_cont {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι→Icc a b) (f : C(Icc a b,ℝ)) : Continuous (rgGridError x f) := by
  apply Continuous.finset_sup'_apply Finset.univ_nonempty
  intro i _
  exact (continuous_const.sub (continuous_eval_const (x i))).abs

theorem rg_r_zero {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (hA : 0<A) (hη1 : η≤1) (hB : 1≤B) :
    ∃ z : rgK m n N A η B, rgR hab hη z=0 := by
  let z : rgParam m N := (fun _ => 0,fun _ => 1)
  have hz : z∈rgK m n N A η B := by
    refine ⟨fun _ => ⟨by linarith, hA.le⟩,fun _ => ⟨hη1,hB⟩,?_,rfl⟩
    change (rgBPoly N (fun _ => 1)).natDegree≤n
    rw [rg_bpoly_constant]; simp
  refine ⟨⟨z,hz⟩,?_⟩
  ext x
  simp [rgR,z,rgPhys,rg_bpoly_constant]

def rgGridOpt {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι→Icc a b) (f : C(Icc a b,ℝ)) : ℝ :=
  sInf (Set.range (fun z : rgK m n N A η B => rgGridError x f (rgR hab hη z)))

def rgContOpt {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (f : C(Icc a b,ℝ)) : ℝ :=
  sInf (Set.range (fun z : rgK m n N A η B => rationalError f (rgR hab hη z)))

theorem rg_grid_min_exists {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (hA : 0<A) (hη1 : η≤1) (hB : 1≤B)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι→Icc a b) (f : C(Icc a b,ℝ)) :
    ∃ z : rgK m n N A η B, rgGridError x f (rgR hab hη z)=rgGridOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη x f ∧
      ∀ z' : rgK m n N A η B, rgGridError x f (rgR hab hη z)≤rgGridError x f (rgR hab hη z') := by
  letI : CompactSpace (rgK m n N A η B) := isCompact_iff_compactSpace.mp (rg_k_compact m n N A η B)
  obtain ⟨z0,hz0⟩ := rg_k_nonempty (m:=m) (n:=n) (N:=N) hA hη1 hB
  letI : Nonempty (rgK m n N A η B) := ⟨⟨z0,hz0⟩⟩
  let F := fun z : rgK m n N A η B => rgGridError x f (rgR hab hη z)
  have hcont : Continuous F := (rg_grid_error_cont x f).comp (rg_r_cont hab hη)
  obtain ⟨z,hz,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set (rgK m n N A η B)).Nonempty) hcont.continuousOn
  refine ⟨z,le_antisymm ?_ ?_,fun z' => hmin (Set.mem_univ z')⟩
  · apply le_csInf (Set.range_nonempty F)
    rintro _ ⟨z',rfl⟩
    exact hmin (Set.mem_univ z')
  · exact csInf_le ⟨0,by rintro _ ⟨z',rfl⟩; exact rg_grid_error_nonneg _ _ _⟩ ⟨z,rfl⟩

theorem rg_cont_min_exists {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (hA : 0<A) (hη1 : η≤1) (hB : 1≤B) (f : C(Icc a b,ℝ)) :
    ∃ z : rgK m n N A η B, rationalError f (rgR hab hη z)=rgContOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη f ∧
      ∀ z' : rgK m n N A η B, rationalError f (rgR hab hη z)≤rationalError f (rgR hab hη z') := by
  letI : CompactSpace (rgK m n N A η B) := isCompact_iff_compactSpace.mp (rg_k_compact m n N A η B)
  obtain ⟨z0,hz0⟩ := rg_k_nonempty (m:=m) (n:=n) (N:=N) hA hη1 hB
  letI : Nonempty (rgK m n N A η B) := ⟨⟨z0,hz0⟩⟩
  let F := fun z : rgK m n N A η B => rationalError f (rgR hab hη z)
  have hcont : Continuous F := (continuous_const.sub (rg_r_cont hab hη)).norm
  obtain ⟨z,hz,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set (rgK m n N A η B)).Nonempty) hcont.continuousOn
  refine ⟨z,le_antisymm ?_ ?_,fun z' => hmin (Set.mem_univ z')⟩
  · apply le_csInf (Set.range_nonempty F)
    rintro _ ⟨z',rfl⟩
    exact hmin (Set.mem_univ z')
  · exact csInf_le ⟨0,by rintro _ ⟨z',rfl⟩; exact norm_nonneg _⟩ ⟨z,rfl⟩


def rgEvalLinear (a b : ℝ) (N : ℕ) (x : ℝ) : (Fin (N+1)→ℝ) →ₗ[ℝ] ℝ where
  toFun c := (rgPhys a b N c).eval x
  map_add' := by
    intro u v
    simp only [rgPhys,eval_comp,rg_bpoly_eval,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro t c
    simp only [rgPhys,eval_comp,rg_bpoly_eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def rgResidualLinear {a b : ℝ} {m N : ℕ} (x : Icc a b) (fx ε : ℝ) :
    rgParam m N →ₗ[ℝ] ℝ × ℝ where
  toFun z := (ε*rgEvalLinear a b N x.val z.2-(fx*rgEvalLinear a b N x.val z.2-rgEvalLinear a b m x.val z.1),
    ε*rgEvalLinear a b N x.val z.2+(fx*rgEvalLinear a b N x.val z.2-rgEvalLinear a b m x.val z.1))
  map_add' := by intro z z'; ext <;> simp [map_add] <;> ring
  map_smul' := by intro t z; ext <;> simp [map_smul,smul_eq_mul] <;> ring

theorem rg_grid_linear_iff {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι→Icc a b) (f : C(Icc a b,ℝ)) (ε : ℝ)
    (z : rgK m n N A η B) :
    rgGridError x f (rgR hab hη z)≤ε ↔
      ∀ i,0≤(rgResidualLinear (x i) (f (x i)) ε z.val).1 ∧
        0≤(rgResidualLinear (x i) (f (x i)) ε z.val).2 := by
  rw [rg_grid_error_le]
  apply forall_congr'
  intro i
  let p := rgPhys a b m z.val.1
  let q := rgPhys a b N z.val.2
  have hq : 0<q.eval (x i).val := (rg_pair_legal hab hη z.val z.property).2.2 (x i).val (x i).property
  change |f (x i)-p.eval (x i).val/q.eval (x i).val|≤ε ↔
    0≤ε*q.eval (x i).val-(f (x i)*q.eval (x i).val-p.eval (x i).val) ∧
    0≤ε*q.eval (x i).val+(f (x i)*q.eval (x i).val-p.eval (x i).val)
  rw [show f (x i)-p.eval (x i).val/q.eval (x i).val =
    (f (x i)*q.eval (x i).val-p.eval (x i).val)/q.eval (x i).val by field_simp [hq.ne'],
    abs_div,abs_of_pos hq,div_le_iff₀ hq,abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem rg_weighted_linear_iff {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (w f : C(Icc a b,ℝ)) (hw : ∀ x,0<w x) (ε : ℝ) (z : rgK m n N A η B) (x : Icc a b) :
    |w x*(f x-rgR hab hη z x)|≤ε ↔
      0≤(rgResidualLinear x (f x) (ε/w x) z.val).1 ∧
      0≤(rgResidualLinear x (f x) (ε/w x) z.val).2 := by
  rw [abs_mul,abs_of_pos (hw x)]
  have he : w x*|f x-rgR hab hη z x|≤ε ↔ |f x-rgR hab hη z x|≤ε/w x := by
    rw [le_div_iff₀ (hw x),mul_comm]
  rw [he]
  have hh := rg_grid_linear_iff hab hη (fun _ : Unit => x) f (ε/w x) z
  simpa [rgGridError] using hh

/-- Math Workspace anchor: h-f9b3397f30993333
任意实际有限非空网格、严格正有界分母、归一化 Q(a)=1 的真实参数盒 K，网格最小误差达到；固定 ε 可行当且仅当 ε≥最小值，零候选给起始上界；带权固定 ε/w(xi) 仍线性。 -/
theorem rg_grid_threshold {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (hA : 0<A) (hη1 : η≤1) (hB : 1≤B)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι→Icc a b) (f : C(Icc a b,ℝ)) (ε : ℝ) :
    (∃ z : rgK m n N A η B, ∀ i, 0≤(rgResidualLinear (x i) (f (x i)) ε z.val).1 ∧
        0≤(rgResidualLinear (x i) (f (x i)) ε z.val).2) ↔
      rgGridOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη x f≤ε := by
  obtain ⟨z,hz,hmin⟩ := rg_grid_min_exists (m:=m) (n:=n) (N:=N) hab hη hA hη1 hB x f
  constructor
  · rintro ⟨z',hz'⟩
    rw [←hz]
    exact (hmin z').trans ((rg_grid_linear_iff hab hη x f ε z').mpr hz')
  · intro h
    exact ⟨z,(rg_grid_linear_iff hab hη x f ε z).mp (hz.trans_le h)⟩

theorem rg_grid_initial_bounds {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ} (hη : 0<η)
    (hA : 0<A) (hη1 : η≤1) (hB : 1≤B)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι→Icc a b) (f : C(Icc a b,ℝ)) :
    0≤rgGridOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη x f ∧
      rgGridOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη x f≤rgGridError x f 0 := by
  obtain ⟨z,hz,hmin⟩ := rg_grid_min_exists (m:=m) (n:=n) (N:=N) hab hη hA hη1 hB x f
  obtain ⟨z0,hz0⟩ := rg_r_zero (m:=m) (n:=n) (N:=N) hab hη hA hη1 hB
  rw [←hz]
  exact ⟨rg_grid_error_nonneg _ _ _,(hmin z0).trans_eq (by rw [hz0])⟩


def rgNearest {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : ι→Icc a b) (x : Icc a b) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => |x.val-(G i).val|)

def rgRadius {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι] (G : ι→Icc a b) : ℝ :=
  sSup (Set.range (rgNearest G))

theorem rg_nearest_attained {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : ι→Icc a b) (x : Icc a b) :
    ∃ i,rgNearest G x=|x.val-(G i).val| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => |x.val-(G i).val|)
  exact ⟨i,hi⟩

theorem rg_nearest_nonneg {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : ι→Icc a b) (x : Icc a b) : 0≤rgNearest G x := by
  obtain ⟨i,hi⟩ := rg_nearest_attained G x
  rw [hi]; positivity

theorem rg_nearest_le {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : ι→Icc a b) (x : Icc a b) (i : ι) : rgNearest G x≤|x.val-(G i).val| :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem rg_radius_attained {a b : ℝ} (hab : a<b) {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : ι→Icc a b) : (∃ x, rgNearest G x=rgRadius G) ∧
      0≤rgRadius G ∧ ∀ x : Icc a b, ∃ i,|x.val-(G i).val|≤rgRadius G := by
  letI : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab.le⟩⟩
  have hcont : Continuous (rgNearest G) := by
    apply Continuous.finset_inf'_apply Finset.univ_nonempty
    intro i _
    exact (continuous_subtype_val.sub continuous_const).abs
  obtain ⟨x,hx,hmax⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set (Icc a b)).Nonempty) hcont.continuousOn
  have hm : rgNearest G x=rgRadius G := by
    apply le_antisymm
    · exact le_csSup ⟨rgNearest G x,by rintro _ ⟨y,rfl⟩; exact hmax (Set.mem_univ y)⟩ ⟨x,rfl⟩
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨y,rfl⟩
      exact hmax (Set.mem_univ y)
  refine ⟨⟨x,hm⟩,hm ▸ rg_nearest_nonneg G x,fun y => ?_⟩
  obtain ⟨i,hi⟩ := rg_nearest_attained G y
  exact ⟨i,hi.symm.trans_le ((hmax (Set.mem_univ y)).trans_eq hm)⟩

def rgModSet {a b : ℝ} (f : C(Icc a b,ℝ)) (s : ℝ) : Set ℝ :=
  {v | ∃ x y : Icc a b, |x.val-y.val|≤s ∧ v=|f x-f y|}

def rgModulus {a b : ℝ} (f : C(Icc a b,ℝ)) (s : ℝ) : ℝ := sSup (rgModSet f s)

theorem rg_mod_bdd {a b : ℝ} (f : C(Icc a b,ℝ)) (s : ℝ) : BddAbove (rgModSet f s) := by
  refine ⟨2*‖f‖,?_⟩
  rintro _ ⟨x,y,_,rfl⟩
  have h := (abs_sub (f x) (f y)).trans (add_le_add (f.norm_coe_le_norm x) (f.norm_coe_le_norm y))
  linarith

theorem rg_mod_nonempty {a b : ℝ} (hab : a<b) (f : C(Icc a b,ℝ)) {s : ℝ} (hs : 0≤s) :
    (rgModSet f s).Nonempty := by
  let x : Icc a b := ⟨a,le_rfl,hab.le⟩
  exact ⟨0,x,x,by simpa using hs,by simp⟩

theorem rg_mod_bound {a b : ℝ} (f : C(Icc a b,ℝ)) {s : ℝ} (x y : Icc a b)
    (h : |x.val-y.val|≤s) : |f x-f y|≤rgModulus f s :=
  le_csSup (rg_mod_bdd f s) ⟨x,y,h,rfl⟩

theorem rg_mod_nonneg {a b : ℝ} (hab : a<b) (f : C(Icc a b,ℝ)) {s : ℝ} (hs : 0≤s) :
    0≤rgModulus f s := by
  let x : Icc a b := ⟨a,le_rfl,hab.le⟩
  have h := rg_mod_bound f x x (by simpa using hs)
  simpa using h

theorem rg_mod_lip {a b : ℝ} (hab : a<b) (f : C(Icc a b,ℝ)) {s K : ℝ}
    (hs : 0≤s) (hK : 0≤K) (hlip : ∀ x y : Icc a b, |f x-f y|≤K*|x.val-y.val|) :
    rgModulus f s≤K*s := by
  apply csSup_le (rg_mod_nonempty hab f hs)
  rintro _ ⟨x,y,hxy,rfl⟩
  exact (hlip x y).trans (mul_le_mul_of_nonneg_left hxy hK)

theorem rg_mod_tendsto {a b : ℝ} (hab : a<b) (f : C(Icc a b,ℝ)) :
    Tendsto (rgModulus f) (𝓝[≥] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin (s:=Ici (0:ℝ)),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with s hs hsδ
  have hpos : 0≤s := hs
  have hlt : s<δ := hsδ
  have hmod : rgModulus f s≤ε/2 := by
    apply csSup_le (rg_mod_nonempty hab f hpos)
    rintro _ ⟨x,y,hxy,rfl⟩
    have h := huniform (a:=x) (b:=y) (show dist x y<δ by exact hxy.trans_lt hlt)
    exact h.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (rg_mod_nonneg hab f hpos)]
  linarith

def rgKappa (a b A η B : ℝ) (m N : ℕ) : ℝ :=
  2*m*A/((b-a)*η)+A*N*(B-η)/((b-a)*η^2)

theorem rg_kappa_nonneg {a b A η B : ℝ} (hab : a<b) (hA : 0≤A) (hη : 0<η) (hB : η≤B) (m N : ℕ) :
    0≤rgKappa a b A η B m N := by
  have hh := sub_nonneg.mpr hB
  have hL := sub_pos.mpr hab
  unfold rgKappa; positivity

theorem rg_derivative_bound {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ}
    (hA : 0<A) (hη : 0<η) (z : rgK m n N A η B) (x : Icc a b) :
    |deriv (fun y : ℝ => (rgPhys a b m z.val.1).eval y/(rgPhys a b N z.val.2).eval y) x.val|≤
      rgKappa a b A η B m N := by
  let p := rgPhys a b m z.val.1
  let q := rgPhys a b N z.val.2
  have hp := rg_phys_bounds hab m z.val.1 (-A) A z.property.1 x
  have hq := rg_phys_bounds hab N z.val.2 η B z.property.2.1 x
  have hqpos : 0<q.eval x.val := hη.trans_le hq.1
  have hd := ((p.hasDerivAt x.val).div (q.hasDerivAt x.val) hqpos.ne').deriv
  change |deriv (fun y : ℝ => p.eval y/q.eval y) x.val|≤_
  change deriv (fun y : ℝ => p.eval y/q.eval y) x.val = _ at hd
  rw [hd]
  have he : (p.derivative.eval x.val*q.eval x.val-p.eval x.val*q.derivative.eval x.val)/(q.eval x.val)^2 =
      p.derivative.eval x.val/q.eval x.val-p.eval x.val*q.derivative.eval x.val/(q.eval x.val)^2 := by field_simp
  rw [he]
  calc
    _ ≤ |p.derivative.eval x.val/q.eval x.val| + |p.eval x.val*q.derivative.eval x.val/(q.eval x.val)^2| := abs_sub _ _
    _ ≤ (m:ℝ)*(A-(-A))/(b-a)/η + A*((N:ℝ)*(B-η)/(b-a))/η^2 := by
      rw [abs_div,abs_of_pos hqpos,abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hqpos)]
      apply add_le_add
      · exact div_le_div₀ ((abs_nonneg _).trans hp.2.2) hp.2.2 hη hq.1
      · have hp' : |p.eval x.val|≤A := abs_le.mpr ⟨hp.1,hp.2.1⟩
        have hprod := mul_le_mul hp' hq.2.2 (abs_nonneg _) hA.le
        have hden : η^2≤(q.eval x.val)^2 := by nlinarith [hq.1]
        exact div_le_div₀ (mul_nonneg hA.le ((abs_nonneg _).trans hq.2.2)) hprod (by positivity) hden
    _ = _ := by
      unfold rgKappa
      have hL : b-a≠0 := sub_ne_zero.mpr hab.ne'
      field_simp [hL,hη.ne']
      ring

theorem rg_r_lip {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ}
    (hA : 0<A) (hη : 0<η) (z : rgK m n N A η B) (x y : Icc a b) :
    |rgR hab hη z x-rgR hab hη z y|≤rgKappa a b A η B m N*|x.val-y.val| := by
  let p := rgPhys a b m z.val.1
  let q := rgPhys a b N z.val.2
  have hpair := rg_pair_legal hab hη z.val z.property
  have hd (x : ℝ) (hx : x∈Icc a b) : DifferentiableAt ℝ (fun t : ℝ => p.eval t/q.eval t) x :=
    ((p.hasDerivAt x).div (q.hasDerivAt x) (hpair.2.2 x hx).ne').differentiableAt
  have hb (x : ℝ) (hx : x∈Icc a b) : ‖deriv (fun t : ℝ => p.eval t/q.eval t) x‖≤rgKappa a b A η B m N :=
    rg_derivative_bound hab hA hη z ⟨x,hx⟩
  exact (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hd hb y.property x.property


theorem rg_grid_cont_le {a b : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : ι→Icc a b) (f r : C(Icc a b,ℝ)) :
    rgGridError G f r≤rationalError f r := (rg_grid_error_le _ _ _ _).mpr (fun i => f.sub_apply r (G i) ▸
      ContinuousMap.norm_coe_le_norm (f-r) (G i))

/-- Math Workspace anchor: h-42d495d9b3cdeb1c
实际有限非空网格覆盖半径 h_G 与真实目标模连续 ω，任意盒内有理候选的全区间误差≤网格误差+ω(h_G)+K_K h_G，其中 K_K=2mA/(Lη)+AN(B−η)/(Lη²)，Lipschitz 特例；盒限制连续最优值达到，网格夹界与网格趋密收敛。 -/
theorem rg_cont_error_certificate {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ}
    (hA : 0<A) (hη : 0<η) (hηB : η≤B) (z : rgK m n N A η B)
    {ι : Type*} [Fintype ι] [Nonempty ι] (G : ι→Icc a b) (f : C(Icc a b,ℝ)) :
    rationalError f (rgR hab hη z)≤rgGridError G f (rgR hab hη z)+
      rgModulus f (rgRadius G)+rgKappa a b A η B m N*rgRadius G := by
  let r := rgR hab hη z
  let K := rgKappa a b A η B m N
  have hh := rg_radius_attained hab G
  have hK := rg_kappa_nonneg hab hA.le hη hηB m N
  have hM := rg_mod_nonneg hab f hh.2.1
  have hs := add_nonneg (add_nonneg (rg_grid_error_nonneg G f r) hM) (mul_nonneg hK hh.2.1)
  apply (ContinuousMap.norm_le _ hs).mpr
  intro x
  obtain ⟨i,hi⟩ := hh.2.2 x
  let y := G i
  have hxy : |x.val-y.val|≤rgRadius G := hi
  have hF := rg_mod_bound f x y hxy
  have hR := (rg_r_lip hab hA hη z x y).trans (mul_le_mul_of_nonneg_left hxy hK)
  have hG := (rg_grid_error_le G f r _).mp le_rfl i
  change |f x-r x|≤_
  rw [show f x-r x=(f y-r y)+(f x-f y)-(r x-r y) by ring]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hG hF) hR)

theorem rg_cont_lip_certificate {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ}
    (hA : 0<A) (hη : 0<η) (hηB : η≤B) (z : rgK m n N A η B)
    {ι : Type*} [Fintype ι] [Nonempty ι] (G : ι→Icc a b) (f : C(Icc a b,ℝ))
    (Kf : ℝ) (hKf : 0≤Kf) (hlip : ∀ x y : Icc a b, |f x-f y|≤Kf*|x.val-y.val|) :
    rationalError f (rgR hab hη z)≤rgGridError G f (rgR hab hη z)+
      (Kf+rgKappa a b A η B m N)*rgRadius G := by
  have h := rg_cont_error_certificate hab hA hη hηB z G f
  have hm := rg_mod_lip hab f (rg_radius_attained hab G).2.1 hKf hlip
  linarith

theorem rg_restricted_bracket {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ}
    (hA : 0<A) (hη : 0<η) (hη1 : η≤1) (hB : 1≤B)
    {ι : Type*} [Fintype ι] [Nonempty ι] (G : ι→Icc a b) (f : C(Icc a b,ℝ)) :
    let g := rgGridOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη G f
    let e := rgContOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη f
    g≤e ∧ e≤g+rgModulus f (rgRadius G)+rgKappa a b A η B m N*rgRadius G := by
  obtain ⟨z,hz,hmin⟩ := rg_grid_min_exists (m:=m) (n:=n) (N:=N) hab hη hA hη1 hB G f
  obtain ⟨y,hy,hmin'⟩ := rg_cont_min_exists (m:=m) (n:=n) (N:=N) hab hη hA hη1 hB f
  dsimp
  rw [←hz,←hy]
  exact ⟨(hmin y).trans (rg_grid_cont_le G f (rgR hab hη y)),
    (hmin' z).trans (rg_cont_error_certificate hab hA hη (hη1.trans hB) z G f)⟩

theorem rg_restricted_converges {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ}
    (hA : 0<A) (hη : 0<η) (hη1 : η≤1) (hB : 1≤B)
    (s : ℕ→ℕ) (G : ∀ j : ℕ, Fin (s j+1)→Icc a b) (f : C(Icc a b,ℝ))
    (hlim : Tendsto (fun j => rgRadius (G j)) atTop (𝓝 0)) :
    Tendsto (fun j => rgGridOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη (G j) f)
      atTop (𝓝 (rgContOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη f)) := by
  let h := fun j => rgRadius (G j)
  let E := rgContOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη f
  let K := rgKappa a b A η B m N
  have hh : Tendsto h atTop (𝓝[≥] (0:ℝ)) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
    (Eventually.of_forall (fun j => (rg_radius_attained hab (G j)).2.1))
  have hm : Tendsto (fun j => rgModulus f (h j)) atTop (𝓝 0) := (rg_mod_tendsto hab f).comp hh
  have hk : Tendsto (fun j => K*h j) atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hlim
  have hlow : Tendsto (fun j => E-(rgModulus f (h j)+K*h j)) atTop (𝓝 E) := by
    simpa using tendsto_const_nhds.sub (hm.add hk)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro j
    have hbr := rg_restricted_bracket (m:=m) (n:=n) (N:=N) hab hA hη hη1 hB (G j) f
    dsimp at hbr ⊢
    linarith [hbr.2]
  · intro j
    exact (rg_restricted_bracket (m:=m) (n:=n) (N:=N) hab hA hη hη1 hB (G j) f).1


/-- Math Workspace anchor: h-6787521fa6bb3cb3
任意严格正真实多项式于非退化区间，按精确新常数给充分升阶正证书，有限级终能做到；反向全区间正下界，真实 Bernstein 导数及上下界，N=0 导数为零。 -/
theorem rg_eventually_sharp {a b : ℝ} (hab : a<b) (q : ℝ[X]) {n : ℕ} (hn : q.natDegree≤n)
    (hq : ∀ x∈Icc a b,0<q.eval x) :
    ∃ δ : ℝ,0<δ ∧ (∃ x∈Icc a b, q.eval x=δ) ∧
      (∀ x∈Icc a b,δ≤q.eval x) ∧ ∃ N₀ : ℕ, ∀ N≥N₀,
        0<N ∧ n≤N ∧ rgSharpC (q.comp (rgAffine a b)) n/N≤δ/2 ∧
          ∀ k≤N,δ/2≤rationalBernsteinCoeff (q.comp (rgAffine a b)) N k := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) q.continuous.continuousOn
  let δ := q.eval x
  have hδ := hq x hx
  let C := rgSharpC (q.comp (rgAffine a b)) n
  obtain ⟨M,hM⟩ := exists_nat_gt (2*C/δ)
  refine ⟨δ,hδ,⟨x,hx,rfl⟩,fun y hy => hmin hy,max (max 1 n) M,?_⟩
  intro N hN
  have hN0 : 0<N := by omega
  have hnN : n≤N := by omega
  have hMN : M≤N := by omega
  have hnpos : 0<(N:ℝ) := by exact_mod_cast hN0
  have hMN' : (M:ℝ)≤N := by exact_mod_cast hMN
  have hsmall : C/N≤δ/2 := by
    apply (div_le_iff₀ hnpos).mpr
    have hh := (div_lt_iff₀ hδ).mp hM
    have hle := mul_le_mul_of_nonneg_right hMN' hδ.le
    nlinarith
  exact ⟨hN0,hnN,hsmall,rg_positivity_sharp hab q hn hN0 hnN δ hδ (fun y hy => hmin hy) hsmall⟩

theorem rg_positive_certificate_converse {a b : ℝ} (hab : a<b) (q : ℝ[X]) {n N : ℕ}
    (hn : q.natDegree≤n) (hnN : n≤N) (δ : ℝ)
    (hδ : ∀ k≤N,δ≤rationalBernsteinCoeff (q.comp (rgAffine a b)) N k) :
    ∀ x∈Icc a b,δ≤q.eval x := by
  have hdeg : (q.comp (rgAffine a b)).natDegree≤N :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hn (rg_affine_degree a b)).trans (by simpa using hnN))
  intro x hx
  let t := rgCoord hab ⟨x,hx⟩
  have h := bernstein_coeff_lower_certificate _ hdeg δ hδ t
  rw [eval_comp,rg_affine_eval] at h
  have ht : a+(b-a)*t.val=x := by
    dsimp [t,rgCoord]
    have hL : b-a≠0 := sub_ne_zero.mpr hab.ne'
    field_simp [hL]
    ring
  rwa [ht] at h

theorem rg_box_contains_optimum {a b : ℝ} (hab : a<b) (m n : ℕ) (f : C(Icc a b,ℝ)) :
    ∃ (N : ℕ) (A η B : ℝ) (_hN : max 1 n≤N) (_hA : 0<A) (hη : 0<η) (_hη1 : η≤1) (_hB : 1≤B),
      rgContOpt hab (m:=m) (n:=n) (N:=N) (A:=A) (B:=B) hη f=rdInf m n 1 f := by
  obtain ⟨r,hr⟩ := rational_best_exists hab m n f
  obtain ⟨p,q,hpq,rfl⟩ := hr.1
  let c := q.eval a
  have hc : 0<c := hpq.2.2 a ⟨le_rfl,hab.le⟩
  let P := Polynomial.C c⁻¹*p
  let Q := Polynomial.C c⁻¹*q
  have hP : P.natDegree≤m := (natDegree_C_mul_le _ _).trans hpq.1
  have hQ : Q.natDegree≤n := (natDegree_C_mul_le _ _).trans hpq.2.1
  have hQpos (x : ℝ) (hx : x∈Icc a b) : 0<Q.eval x := by
    simp only [Q,eval_mul,eval_C]
    exact mul_pos (inv_pos.mpr hc) (hpq.2.2 x hx)
  have ha : Q.eval a=1 := by
    simp only [Q,eval_mul,eval_C]
    exact inv_mul_cancel₀ hc.ne'
  obtain ⟨δ,hδ,_,_,N₀,hN₀⟩ := rg_eventually_sharp hab Q hQ hQpos
  let N := max N₀ (max 1 n)
  have hNN : max 1 n≤N := le_max_right _ _
  have hNn : n≤N := (le_max_right 1 n).trans hNN
  have hcoef := (hN₀ N (le_max_left _ _)).2.2.2
  let η := min 1 (δ/2)
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη1 : η≤1 := min_le_left _ _
  let cP (i : Fin (m+1)) := rationalBernsteinCoeff (P.comp (rgAffine a b)) m i.val
  let cQ (j : Fin (N+1)) := rationalBernsteinCoeff (Q.comp (rgAffine a b)) N j.val
  let A := 1+∑ i,|cP i|
  have hA : 0<A := by dsimp [A]; positivity
  let B := 1+∑ j,|cQ j|
  have hB : 1≤B := by dsimp [B]; linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (cQ j))]
  have hcp (i : Fin (m+1)) : -A≤cP i ∧ cP i≤A := by
    have hs : |cP i|≤∑ j, |cP j| := Finset.single_le_sum (f:=fun j => |cP j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    apply abs_le.mp
    dsimp [A]; linarith
  have hcq (j : Fin (N+1)) : η≤cQ j ∧ cQ j≤B := by
    have hs : |cQ j|≤∑ i, |cQ i| := Finset.single_le_sum (f:=fun i => |cQ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    exact ⟨(min_le_right _ _).trans (hcoef j.val (by omega)),(le_abs_self _).trans (by dsimp [B]; linarith)⟩
  obtain ⟨z,hz,hPz,hQz⟩ := (rg_k_correspond hab hNn P Q).mpr ⟨hP,hQ,ha,hcp,hcq⟩
  let Z : rgK m n N A η B := ⟨z,hz⟩
  have hmap : rgR hab hη Z=rationalMap p q hpq.2.2 := by
    ext x
    change (rgPhys a b m z.1).eval x.val/(rgPhys a b N z.2).eval x.val=p.eval x.val/q.eval x.val
    rw [←hPz,←hQz]
    simp only [P,Q,eval_mul,eval_C]
    field_simp
  have hbest : rdBest m n 1 f (rationalMap p q hpq.2.2) := by simpa [rdBest,rdWeightError,rationalError] using hr
  obtain ⟨z',hz',hmin⟩ := rg_cont_min_exists (m:=m) (n:=n) (N:=N) hab hη hA hη1 hB f
  refine ⟨N,A,η,B,hNN,hA,hη,hη1,hB,?_⟩
  rw [←hz',←rd_best_inf _ _ _ _ _ hbest]
  simp only [rdWeightError,one_mul]
  apply le_antisymm
  · have h := hmin Z
    rw [hmap] at h
    exact h
  · exact hr.2 _ ⟨_,_,rg_pair_legal hab hη z'.val z'.property,rfl⟩

/-- Math Workspace anchor: h-be36a32d56a2ae62
存在有限参数界使真实原始有理最优表示落入盒并使连续盒最优等于无盒最优；任意已验证候选的实际缺陷交错下界与盒导数上界夹住无盒最优。 -/
theorem rg_unrestricted_certificate {a b : ℝ} (hab : a<b) {m n N : ℕ} {A η B : ℝ}
    (hA : 0<A) (hη : 0<η) (hηB : η≤B) (z : rgK m n N A η B)
    {ι : Type*} [Fintype ι] [Nonempty ι] (G : ι→Icc a b) (f : C(Icc a b,ℝ))
    (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q) (hred : ReducedRationalPair p q)
    (hmap : rationalMap p q hpq.2.2=rgR hab hη z)
    (nodes : Fin (rationalEffectiveDegree m n p q+2)→Icc a b)
    (hmono : StrictMono (fun i => (nodes i).val)) (σ ℓ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hℓ : 0<ℓ) (hs : ∀ i,ℓ≤snSign σ i*(f (nodes i)-rgR hab hη z (nodes i))) :
    ℓ≤rdInf m n 1 f ∧ rdInf m n 1 f≤rgGridError G f (rgR hab hη z)+
      rgModulus f (rgRadius G)+rgKappa a b A η B m N*rgRadius G := by
  have h := rd_lower_certificate 1 f (by intro x; simp) p q hpq hred nodes hmono σ ℓ hσ hℓ
    (fun i => by simpa [hmap] using hs i)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [hmap,rdWeightError,one_mul]
  exact rg_cont_error_certificate hab hA hη hηB z G f


def rgQExample : ℝ[X] := X^2-X+Polynomial.C (3/10)

theorem rg_qexample_degree : rgQExample.natDegree≤2 := by
  unfold rgQExample
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (by simp)) (by simp))

theorem rg_qexample_coeff (j : ℕ) :
    rgQExample.coeff j=(if j=2 then 1 else 0)-(if j=1 then 1 else 0)+(if j=0 then 3/10 else 0) := by
  simp [rgQExample,coeff_X_pow,coeff_X,coeff_C,eq_comm]

theorem rg_qexample_eval (t : ℝ) : rgQExample.eval t=(t-1/2)^2+1/20 := by
  simp [rgQExample]
  ring

theorem rg_qexample_two (i : Fin 3) :
    rationalBernsteinCoeff rgQExample 2 i.val=(![(3/10:ℝ),-1/5,3/10] : Fin 3→ℝ) i := by
  rw [←rationalBernsteinCoeffLinear_apply (n:=2) rg_qexample_degree]
  change (∑ j ∈ Finset.range 3,rgQExample.coeff j*bernsteinMonomialCoeff 2 i.val j)=_
  fin_cases i <;> norm_num [Finset.sum_range_succ,rg_qexample_coeff,bernsteinMonomialCoeff,Nat.choose]

theorem rg_qexample_ten (i : Fin 11) :
    rationalBernsteinCoeff rgQExample 10 i.val=((i.val:ℝ)-5)^2/90+2/90 := by
  rw [←rationalBernsteinCoeffLinear_apply (n:=2) rg_qexample_degree]
  change (∑ j ∈ Finset.range 3,rgQExample.coeff j*bernsteinMonomialCoeff 10 i.val j)=_
  fin_cases i <;> norm_num [Finset.sum_range_succ,rg_qexample_coeff,bernsteinMonomialCoeff,Nat.choose]

/-- Math Workspace anchor: h-5cacd7bb457d0acd
真实 Q=t²−t+3/10 的全区间最小1/20，二次系数(3/10,−1/5,3/10)，十次系数((j−5)²+2)/90、最小1/45，精确统一误差常数1。 -/
theorem rg_ex01 :
    (∀ t : J, (1/20:ℝ)≤rgQExample.eval t.val) ∧ rgQExample.eval (1/2)=1/20 ∧
    (∀ i : Fin 3, rationalBernsteinCoeff rgQExample 2 i.val=(![(3/10:ℝ),-1/5,3/10] : Fin 3→ℝ) i) ∧
    (∀ i : Fin 11, rationalBernsteinCoeff rgQExample 10 i.val=((i.val:ℝ)-5)^2/90+2/90) ∧
    (∀ i : Fin 11, 1/45≤rationalBernsteinCoeff rgQExample 10 i.val) ∧
    rationalBernsteinCoeff rgQExample 10 5=1/45 ∧ rgSharpC rgQExample 2=1 := by
  refine ⟨fun t => by rw [rg_qexample_eval]; nlinarith [sq_nonneg (t.val-1/2)],by rw [rg_qexample_eval]; norm_num,
    rg_qexample_two,rg_qexample_ten,fun i => by rw [rg_qexample_ten]; nlinarith [sq_nonneg ((i.val:ℝ)-5)],?_,?_⟩
  · have h := rg_qexample_ten (5:Fin 11)
    norm_num at h; exact h
  · norm_num [rgSharpC,Finset.sum_range_succ,rg_qexample_coeff]

theorem rg_three_radius : rgRadius snThreeNodes=1/2 := by
  letI : Nonempty (Icc (-1:ℝ) 1) := ⟨⟨0,by norm_num⟩⟩
  have hb := rg_radius_attained (by norm_num : (-1:ℝ)<1) snThreeNodes
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty (rgNearest snThreeNodes))
    rintro _ ⟨x,rfl⟩
    rcases le_or_gt x.val (-(1/2:ℝ)) with h1|h1
    · have h := rg_nearest_le snThreeNodes x 0
      have hz : (snThreeNodes 0).val= -1 := by norm_num [snThreeNodes,snThree]
      rw [hz] at h
      exact h.trans (abs_le.mpr ⟨by linarith [x.property.1],by linarith⟩)
    · rcases le_or_gt x.val (1/2) with h2|h2
      · have h := rg_nearest_le snThreeNodes x 1
        have h' : (snThreeNodes 1).val=0 := by norm_num [snThreeNodes,snThree]
        rw [h',sub_zero] at h
        exact h.trans (abs_le.mpr ⟨h1.le,h2⟩)
      · have h := rg_nearest_le snThreeNodes x 2
        have h' : (snThreeNodes 2).val=1 := by norm_num [snThreeNodes,snThree]
        rw [h'] at h
        exact h.trans (abs_le.mpr ⟨by linarith,by linarith [x.property.2]⟩)
  · let x : Icc (-1:ℝ) 1 := ⟨1/2,by norm_num⟩
    obtain ⟨i,hi⟩ := hb.2.2 x
    fin_cases i <;> norm_num [x,snThreeNodes,snThree] at hi <;> linarith

/-- Math Workspace anchor: h-1ef8b7eb62ad602d
真实 |x|，类型(1,1)，候选9/20，三点误差11/20,−9/20,11/20，9/20≤E*≤11/20，候选全区间误差11/20，三点网格覆盖半径1/2。 -/
theorem rg_ex02 :
    (9/20:ℝ)≤rdInf 1 1 1 rdAbs ∧ rdInf 1 1 1 rdAbs≤11/20 ∧
    rdWeightError 1 rdAbs (rdConst (9/20))=11/20 ∧ rgRadius snThreeNodes=1/2 ∧
    (∀ i : Fin 3,rdAbs (snThreeNodes i)-rdConst (a:=(-1)) (b:=1) (9/20) (snThreeNodes i)=
      (![11/20,-9/20,11/20] : Fin 3→ℝ) i) := by
  let hpq := rd_const_pair (a:=(-1)) (b:=1) (m:=1) (n:=1) (9/20)
  have hr : rationalMap (Polynomial.C (9/20:ℝ)) 1 hpq.2.2=rdConst (a:=(-1)) (b:=1) (9/20) := rd_const_map (m:=1) (n:=1) _
  have hred : ReducedRationalPair (Polynomial.C (9/20:ℝ)) 1 := Or.inr ⟨C_ne_zero.mpr (by norm_num),isCoprime_one_right⟩
  have hD : rationalEffectiveDegree 1 1 (Polynomial.C (9/20:ℝ)) 1=1 := by simp [rationalDefect,rationalEffectiveDegree]
  have herr := (rd_abs_const_error (9/20) (by norm_num)).1
  norm_num at herr
  have hnodes (i : Fin 3) : rdAbs (snThreeNodes i)-rdConst (a:=(-1)) (b:=1) (9/20) (snThreeNodes i)=
      (![11/20,-9/20,11/20] : Fin 3→ℝ) i := by
    fin_cases i <;> norm_num [rdAbs,rdConst,snThreeNodes,snThree]
  -- Instantiate the exact effective count by rewriting rather than introducing extra nodes.
  have h' : (9/20:ℝ)≤rdInf 1 1 1 rdAbs ∧ rdInf 1 1 1 rdAbs≤rdWeightError 1 rdAbs (rationalMap (Polynomial.C (9/20)) 1 hpq.2.2) := by
    have hh := rd_lower_certificate (m:=1) (n:=1) 1 rdAbs (by intro x; simp) (Polynomial.C (9/20)) 1 hpq hred
    rw [hD] at hh
    apply hh snThreeNodes rd_three_mono 1 (9/20) (Or.inl rfl) (by norm_num)
    intro i
    rw [hr]
    simp only [ContinuousMap.one_apply,one_mul,hnodes]
    fin_cases i <;> norm_num [snSign]
  rw [hr,herr] at h'
  exact ⟨h'.1,h'.2,herr,rg_three_radius,hnodes⟩


def rgLineParam (c d : ℝ) : rgParam 0 1 := (fun _ => c,![1,1+d])

theorem rg_line_phys (c d : ℝ) :
    rgPhys 0 1 0 (rgLineParam c d).1=Polynomial.C c ∧
    rgPhys 0 1 1 (rgLineParam c d).2=1+Polynomial.C d*X := by
  constructor
  · simp [rgPhys,rgLineParam,rg_bpoly_constant]
  · apply Polynomial.funext
    intro x
    rw [rgPhys,eval_comp,rg_inverse_eval]
    norm_num
    rw [rg_bpoly_eval,Fin.sum_univ_two]
    norm_num [rgLineParam,bernsteinPolynomial]
    ring

theorem rg_line_k_iff (c d B : ℝ) (hB : 1≤B) :
    rgLineParam c d∈rgK 0 1 1 2 (1/2) B ↔ -2≤c ∧ c≤2 ∧ -(1/2)≤d ∧ d≤B-1 := by
  constructor
  · intro h
    have hp := h.1 0
    have hq := h.2.1 1
    change -2≤c ∧ c≤2 at hp
    change 1/2≤1+d ∧ 1+d≤B at hq
    exact ⟨hp.1,hp.2,by linarith [hq.1],by linarith [hq.2]⟩
  · rintro ⟨hc0,hc1,hd0,hd1⟩
    refine ⟨fun i => ?_,fun j => ?_,rg_bpoly_degree _ _,?_⟩
    · exact ⟨hc0,hc1⟩
    · fin_cases j
      · change 1/2≤(1:ℝ) ∧ 1≤B; exact ⟨by norm_num,hB⟩
      · change 1/2≤1+d ∧ 1+d≤B
        exact ⟨by linarith,by linarith⟩
    · rfl

theorem rg_line_all {B : ℝ} (z : rgK 0 1 1 2 (1/2) B) :
    ∃ c d : ℝ,z.val=rgLineParam c d := by
  refine ⟨z.val.1 0,z.val.2 1-1,Prod.ext ?_ ?_⟩
  · funext i; fin_cases i; rfl
  · funext j; fin_cases j
    · exact z.property.2.2.2
    · simp [rgLineParam]

def rgReciprocal : C(J,ℝ) := rationalMap 1 (1+X) rd_grid_w_pos

theorem rg_reciprocal_eval (x : J) : rgReciprocal x=1/(1+x.val) := by simp [rgReciprocal,rationalMap_apply]

theorem rg_line_error_iff (c d B ε : ℝ) (hB : 1≤B) (hz : rgLineParam c d∈rgK 0 1 1 2 (1/2) B) :
    rgGridError endpointGrid rgReciprocal (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam c d,hz⟩)≤ε ↔
    -ε≤1-c ∧ 1-c≤ε ∧ -ε*(1+d)≤(1+d)/2-c ∧ (1+d)/2-c≤ε*(1+d) := by
  have hd := (rg_line_k_iff c d B hB).mp hz
  have hq : 0<1+d := by linarith [hd.2.2.1]
  have h := rg_grid_linear_iff (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) endpointGrid rgReciprocal ε ⟨rgLineParam c d,hz⟩
  rw [h]
  have hphys := rg_line_phys c d
  have hval (i : Fin 2) : (rgResidualLinear (endpointGrid i) (rgReciprocal (endpointGrid i)) ε (rgLineParam c d)).1 =
        ε*(1+d*(i.val:ℝ))-(1/(1+(i.val:ℝ))*(1+d*(i.val:ℝ))-c) ∧
      (rgResidualLinear (endpointGrid i) (rgReciprocal (endpointGrid i)) ε (rgLineParam c d)).2 =
        ε*(1+d*(i.val:ℝ))+(1/(1+(i.val:ℝ))*(1+d*(i.val:ℝ))-c) := by
    let x := (endpointGrid i).val
    change ε*(rgPhys 0 1 1 (rgLineParam c d).2).eval x-
      (rgReciprocal (endpointGrid i)*(rgPhys 0 1 1 (rgLineParam c d).2).eval x-(rgPhys 0 1 0 (rgLineParam c d).1).eval x)=_ ∧
      ε*(rgPhys 0 1 1 (rgLineParam c d).2).eval x+
      (rgReciprocal (endpointGrid i)*(rgPhys 0 1 1 (rgLineParam c d).2).eval x-(rgPhys 0 1 0 (rgLineParam c d).1).eval x)=_
    rw [hphys.1,hphys.2,rg_reciprocal_eval]
    simp [x,endpointGrid]
  constructor
  · intro hh
    have h0 := hh 0
    have h1 := hh 1
    rw [(hval 0).1,(hval 0).2] at h0
    rw [(hval 1).1,(hval 1).2] at h1
    norm_num at h0 h1
    exact ⟨by linarith [h0.2],by linarith [h0.1],by linarith [h1.2],by linarith [h1.1]⟩
  · rintro ⟨h0a,h0b,h1a,h1b⟩ i
    rw [(hval i).1,(hval i).2]
    fin_cases i <;> norm_num <;> constructor <;> linarith

theorem rg_line_exact (c d B : ℝ) (hz : rgLineParam c d∈rgK 0 1 1 2 (1/2) B) (x : J) :
    rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam c d,hz⟩ x =
      c/(1+d*x.val) := by
  have hphys := rg_line_phys c d
  change (rgPhys 0 1 0 (rgLineParam c d).1).eval x.val/(rgPhys 0 1 1 (rgLineParam c d).2).eval x.val=_
  rw [hphys.1,hphys.2]
  simp

/-- Math Workspace anchor: h-b9e9bd66e8f6c888
真实 f=1/(1+x)，类型(0,1)、P=c,Q=1+dx，真实盒及端点网格的固定ε约束精确等价，ε=0 唯一 c=d=1，网格和全区间误差均0。 -/
theorem rg_ex03 :
    (∀ c d ε : ℝ, (∃ hz : rgLineParam c d∈rgK 0 1 1 2 (1/2) 2,
      rgGridError endpointGrid rgReciprocal
        (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam c d,hz⟩)≤ε) ↔
      -2≤c ∧ c≤2 ∧ -(1/2)≤d ∧ d≤1 ∧
      -ε≤1-c ∧ 1-c≤ε ∧ -ε*(1+d)≤(1+d)/2-c ∧ (1+d)/2-c≤ε*(1+d)) ∧
    (∀ c d : ℝ,(∃ hz : rgLineParam c d∈rgK 0 1 1 2 (1/2) 2,
      rgGridError endpointGrid rgReciprocal
        (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam c d,hz⟩)≤0) ↔ c=1 ∧ d=1) ∧
    rgGridOpt (m:=0) (n:=1) (N:=1) (A:=2) (B:=2) (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) endpointGrid rgReciprocal=0 := by
  have hbox (c d : ℝ) : rgLineParam c d∈rgK 0 1 1 2 (1/2) 2 ↔ -2≤c ∧ c≤2 ∧ -(1/2)≤d ∧ d≤1 := by
    have h := rg_line_k_iff c d 2 (by norm_num)
    norm_num at h
    exact h
  have hiff (c d ε : ℝ) : (∃ hz : rgLineParam c d∈rgK 0 1 1 2 (1/2) 2,
      rgGridError endpointGrid rgReciprocal
        (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam c d,hz⟩)≤ε) ↔
      -2≤c ∧ c≤2 ∧ -(1/2)≤d ∧ d≤1 ∧
      -ε≤1-c ∧ 1-c≤ε ∧ -ε*(1+d)≤(1+d)/2-c ∧ (1+d)/2-c≤ε*(1+d) := by
    constructor
    · rintro ⟨hz,he⟩
      obtain ⟨h1,h2,h3,h4⟩ := (hbox c d).mp hz
      exact ⟨h1,h2,h3,h4,(rg_line_error_iff c d 2 ε (by norm_num) hz).mp he⟩
    · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
      have hz := (hbox c d).mpr ⟨h1,h2,h3,h4⟩
      exact ⟨hz,(rg_line_error_iff c d 2 ε (by norm_num) hz).mpr ⟨h5,h6,h7,h8⟩⟩
  refine ⟨hiff,?_,?_⟩
  · intro c d
    rw [hiff]
    constructor
    · intro h
      rcases h with ⟨_,_,_,_,ha,hb,hc,hd⟩
      norm_num at ha hb hc hd
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨rfl,rfl⟩
      norm_num
  · obtain ⟨z,hz,hmin⟩ := rg_grid_min_exists (m:=0) (n:=1) (N:=1) (A:=2) (B:=2)
      (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num) (by norm_num) endpointGrid rgReciprocal
    have hZ := (hbox 1 1).mpr (by norm_num)
    have h0 : rgGridError endpointGrid rgReciprocal
        (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam 1 1,hZ⟩)≤0 :=
      (rg_line_error_iff 1 1 2 0 (by norm_num) hZ).mpr (by norm_num)
    rw [←hz]
    exact le_antisymm ((hmin ⟨rgLineParam 1 1,hZ⟩).trans h0) (rg_grid_error_nonneg _ _ _)

theorem rg_ex03_global_exact :
    ∃ hz : rgLineParam 1 1∈rgK 0 1 1 2 (1/2) 2,
      rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam 1 1,hz⟩=rgReciprocal ∧
      rationalError rgReciprocal (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam 1 1,hz⟩)=0 := by
  have hz := (rg_line_k_iff 1 1 2 (by norm_num)).mpr (by norm_num)
  have he : rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam 1 1,hz⟩=rgReciprocal := by
    ext x
    rw [rg_line_exact,rg_reciprocal_eval,one_mul]
  exact ⟨hz,he,by simp [he,rationalError]⟩

/-- Math Workspace anchor: h-27f7a6e55e1cea45
原给定 L=2,m=2,N=4,A=3,η=1/2,B=2 及任意实际允许分母次数、任意满足给定盒与目标条件的候选，分子导数≤6、分母导数≤3、商导数界48，连续误差≤3/20。 -/
theorem rg_ex04 {a b : ℝ} (hab : a<b) (hL : b-a=2) {n : ℕ} (z : rgK 2 n 4 3 (1/2) 2)
    {ι : Type*} [Fintype ι] [Nonempty ι] (G : ι→Icc a b) (f : C(Icc a b,ℝ))
    (hG : rgRadius G=1/1000) (hE : rgGridError G f (rgR hab (by norm_num : (0:ℝ)<1/2) z)≤1/10)
    (hlip : ∀ x y : Icc a b, |f x-f y|≤2*|x.val-y.val|) :
    rgKappa a b 3 (1/2) 2 2 4=48 ∧
    (∀ x : Icc a b, |(rgPhys a b 2 z.val.1).derivative.eval x.val|≤6 ∧
      |(rgPhys a b 4 z.val.2).derivative.eval x.val|≤3) ∧
    rationalError f (rgR hab (by norm_num : (0:ℝ)<1/2) z)≤3/20 := by
  have hK : rgKappa a b 3 (1/2) 2 2 4=48 := by unfold rgKappa; rw [hL]; norm_num
  refine ⟨hK,fun x => ?_,?_⟩
  · have hP := (rg_phys_bounds hab 2 z.val.1 (-3) 3 z.property.1 x).2.2
    have hQ := (rg_phys_bounds hab 4 z.val.2 (1/2) 2 z.property.2.1 x).2.2
    rw [hL] at hP hQ
    norm_num at hP hQ
    exact ⟨hP,hQ⟩
  · have h := rg_cont_lip_certificate hab (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)<1/2) (by norm_num) z G f 2 (by norm_num) hlip
    rw [hK,hG] at h
    linarith

/-- Math Workspace anchor: h-74b908f2ec5413d5
把分母盒上界缩为3/2，原端点网格真实最优值1/10，c=9/10,d=1/2 于两节点误差1/10,−1/10，但原始连续问题实际最优值0。 -/
theorem rg_ex05 :
    rgGridOpt (m:=0) (n:=1) (N:=1) (A:=2) (B:=3/2) (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) endpointGrid rgReciprocal=1/10 ∧
    rdInf 0 1 1 rgReciprocal=0 ∧
    (∃ hz : rgLineParam (9/10) (1/2)∈rgK 0 1 1 2 (1/2) (3/2),
      (∀ i : Fin 2,rgReciprocal (endpointGrid i)-
        rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam (9/10) (1/2),hz⟩ (endpointGrid i)=
          (![1/10,-1/10] : Fin 2→ℝ) i)) := by
  have hZ : rgLineParam (9/10) (1/2)∈rgK 0 1 1 2 (1/2) (3/2) :=
    (rg_line_k_iff (9/10) (1/2) (3/2) (by norm_num)).mpr (by norm_num)
  have hupper : rgGridError endpointGrid rgReciprocal
      (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam (9/10) (1/2),hZ⟩)≤1/10 :=
    (rg_line_error_iff (9/10) (1/2) (3/2) (1/10) (by norm_num) hZ).mpr (by norm_num)
  obtain ⟨z,hz,hmin⟩ := rg_grid_min_exists (m:=0) (n:=1) (N:=1) (A:=2) (B:=3/2)
    (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num) (by norm_num) endpointGrid rgReciprocal
  obtain ⟨c,d,hcd⟩ := rg_line_all z
  have hK : rgLineParam c d∈rgK 0 1 1 2 (1/2) (3/2) := hcd ▸ z.property
  let ε := rgGridError endpointGrid rgReciprocal (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) z)
  have hε : 0≤ε := rg_grid_error_nonneg _ _ _
  have heq : z=⟨rgLineParam c d,hK⟩ := Subtype.ext hcd
  have hconstraints := (rg_line_error_iff c d (3/2) ε (by norm_num) hK).mp
    (show rgGridError endpointGrid rgReciprocal
      (rgR (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) ⟨rgLineParam c d,hK⟩)≤ε by rw [←heq])
  have hd := (rg_line_k_iff c d (3/2) (by norm_num)).mp hK
  have hlower : 1/10≤ε := by
    have hw : 1-c≤ε := hconstraints.2.1
    have hu : -ε*(1+d)≤(1+d)/2-c := hconstraints.2.2.1
    have hmul := mul_le_mul_of_nonneg_right (show 1+d≤3/2 by linarith [hd.2.2.2]) (show 0≤1/2+ε by linarith)
    nlinarith
  have hopt : rgGridOpt (m:=0) (n:=1) (N:=1) (A:=2) (B:=3/2) (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1/2) endpointGrid rgReciprocal=1/10 := by
    rw [←hz]
    exact le_antisymm ((hmin ⟨rgLineParam (9/10) (1/2),hZ⟩).trans hupper) hlower
  have hpq : PositiveRationalPair 0 1 0 1 1 (1+X) := ⟨by simp,by exact (natDegree_add_le _ _).trans (by simp),rd_grid_w_pos⟩
  have hf : rgReciprocal∈RationalClass 0 1 0 1 := ⟨1,1+X,hpq,rfl⟩
  have hbest := rd_exact_best (m:=0) (n:=1) 1 rgReciprocal hf
  refine ⟨hopt,(rd_best_inf _ _ _ _ _ hbest).symm.trans (by simp [rdWeightError]),hZ,?_⟩
  intro i
  rw [rg_reciprocal_eval,rg_line_exact]
  fin_cases i <;> norm_num [endpointGrid]

end
end MathLibrary.ApproximationTheory

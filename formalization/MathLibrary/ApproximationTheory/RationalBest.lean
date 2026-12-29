import MathLibrary.ApproximationTheory.Alternation
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

namespace MathLibrary.ApproximationTheory
open Polynomial ContinuousMap Filter Set
open scoped BigOperators Topology
noncomputable section

/-- Math Workspace anchor: h-7d23897eb7d0c8d5
实际分子分母次数受限、全闭区间正分母、有理函数作为连续映射与函数成员，不以表示作身份。 -/
def PositiveRationalPair (a b : ℝ) (m n : ℕ) (p q : ℝ[X]) : Prop :=
  p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ ∀ x ∈ Icc a b, 0 < q.eval x

def rationalMap {a b : ℝ} (p q : ℝ[X]) (hq : ∀ x ∈ Icc a b, 0 < q.eval x) :
    C(Icc a b, ℝ) :=
  ⟨fun x => p.eval x.val / q.eval x.val,
    (p.toContinuousMapOn (Icc a b)).continuous.div
      (q.toContinuousMapOn (Icc a b)).continuous (fun x => (hq x.val x.property).ne')⟩

@[simp] theorem rationalMap_apply {a b : ℝ} (p q : ℝ[X])
    (hq : ∀ x ∈ Icc a b, 0 < q.eval x) (x : Icc a b) :
    rationalMap p q hq x = p.eval x.val / q.eval x.val := rfl

def RationalClass (a b : ℝ) (m n : ℕ) : Set C(Icc a b, ℝ) :=
  {g | ∃ p q : ℝ[X], ∃ h : PositiveRationalPair a b m n p q, g = rationalMap p q h.2.2}

def rationalError {a b : ℝ} (f r : C(Icc a b, ℝ)) : ℝ := ‖f-r‖

def IsBestRational {a b : ℝ} (m n : ℕ) (f r : C(Icc a b, ℝ)) : Prop :=
  r ∈ RationalClass a b m n ∧ ∀ g ∈ RationalClass a b m n, rationalError f r ≤ rationalError f g

/-- Math Workspace anchor: h-91c2e02291094018
确切缺陷次数 d、有效差分子次数 D，包括零函数 p=0,q=1 特殊值。 -/
def rationalDefect (m n : ℕ) (p q : ℝ[X]) : ℕ :=
  if p=0 then n else min (m-p.natDegree) (n-q.natDegree)

def rationalEffectiveDegree (m n : ℕ) (p q : ℝ[X]) : ℕ :=
  m+n-rationalDefect m n p q

theorem rational_effective_degree_nonzero {m n : ℕ} {p q : ℝ[X]}
    (hp : p ≠ 0) (hm : p.natDegree ≤ m) (hn : q.natDegree ≤ n) :
    rationalEffectiveDegree m n p q = max (m+q.natDegree) (n+p.natDegree) := by
  unfold rationalEffectiveDegree rationalDefect
  rw [if_neg hp]
  omega

theorem rational_effective_degree_zero (m n : ℕ) :
    rationalEffectiveDegree m n 0 1 = m := by
  simp [rationalEffectiveDegree,rationalDefect]

def ReducedRationalPair (p q : ℝ[X]) : Prop :=
  (p=0 ∧ q=1) ∨ (p≠0 ∧ IsCoprime p q)

theorem rational_cross_degree {m n : ℕ} {p q u v : ℝ[X]}
    (hp : p.natDegree≤m) (hq : q.natDegree≤n)
    (hred : ReducedRationalPair p q)
    (hu : u.natDegree≤m) (hv : v.natDegree≤n) :
    (u*q-v*p).natDegree ≤ rationalEffectiveDegree m n p q := by
  rcases hred with ⟨rfl,rfl⟩|⟨hp0,_⟩
  · simpa [rational_effective_degree_zero] using hu
  · rw [rational_effective_degree_nonzero hp0 hp hq]
    exact (natDegree_sub_le _ _).trans (max_le
      (le_trans (natDegree_mul_le_of_le hu le_rfl) (le_max_left _ _))
      (le_trans (natDegree_mul_le_of_le hv le_rfl) (le_max_right _ _)))

private theorem mod_degree_le (p q : ℝ[X]) (hq : q ≠ 0) :
    (p%q).natDegree ≤ q.natDegree := by
  by_cases h : p%q=0
  · simp [h]
  · have hd := degree_mod_lt p hq
    rw [degree_eq_natDegree h,degree_eq_natDegree hq] at hd
    exact_mod_cast hd.le

/-- The actual difference numerator map has the exact image of the effective degree space. -/
theorem rational_cross_surjective {m n : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree≤m) (hq : q.natDegree≤n) (hq0 : q ≠ 0)
    (hred : ReducedRationalPair p q) (h : ℝ[X])
    (hh : h.natDegree ≤ rationalEffectiveDegree m n p q) :
    ∃ u v : ℝ[X], u.natDegree≤m ∧ v.natDegree≤n ∧ u*q-v*p=h := by
  rcases hred with ⟨rfl,rfl⟩|⟨hp0,hcop⟩
  · exact ⟨h,0,by simpa [rational_effective_degree_zero] using hh,by simp,by simp⟩
  obtain ⟨A,B,hAB⟩ := hcop
  let u₀ := h*B
  let v₀ := -(h*A)
  have heq : u₀*q-v₀*p=h := by
    calc
      _ = h*(A*p+B*q) := by dsimp [u₀,v₀]; ring
      _ = h := by rw [hAB,mul_one]
  rw [rational_effective_degree_nonzero hp0 hp hq] at hh
  rcases le_total (m+q.natDegree) (n+p.natDegree) with hle|hle
  · rw [max_eq_right hle] at hh
    let u := u₀%p
    let v := v₀-(u₀/p)*q
    have hu : u.natDegree≤m := (mod_degree_le _ _ hp0).trans hp
    have huv : u*q-v*p=h := by
      have hd := EuclideanDomain.mod_add_div u₀ p
      dsimp [u,v]
      calc
        _ = (u₀%p+p*(u₀/p))*q-v₀*p := by ring
        _ = h := by rw [hd,heq]
    refine ⟨u,v,hu,?_,huv⟩
    by_cases hv0 : v=0
    · simp [hv0]
    have hrel : v*p=u*q-h := by rw [← huv]; ring
    have hdeg := natDegree_sub_le (u*q) h
    rw [← hrel,natDegree_mul hv0 hp0] at hdeg
    have huq : (u*q).natDegree≤n+p.natDegree := by
      exact (natDegree_mul_le_of_le (mod_degree_le _ _ hp0) hq).trans (by omega)
    omega
  · rw [max_eq_left hle] at hh
    let v := v₀%q
    let u := u₀-(v₀/q)*p
    have hv : v.natDegree≤n := (mod_degree_le _ _ hq0).trans hq
    have huv : u*q-v*p=h := by
      have hd := EuclideanDomain.mod_add_div v₀ q
      dsimp [u,v]
      calc
        _ = u₀*q-(v₀%q+q*(v₀/q))*p := by ring
        _ = h := by rw [hd,heq]
    refine ⟨u,v,?_,hv,huv⟩
    by_cases hu0 : u=0
    · simp [hu0]
    have hrel : u*q=h+v*p := by rw [← huv]; ring
    have hdeg := natDegree_add_le h (v*p)
    rw [← hrel,natDegree_mul hu0 hq0] at hdeg
    have hvp : (v*p).natDegree≤m+q.natDegree :=
      (natDegree_mul_le_of_le (mod_degree_le _ _ hq0) hp).trans (by omega)
    omega

/-- Kernel consists precisely of a common degree-defect multiplier. -/
theorem rational_cross_kernel {m n : ℕ} {p q u v : ℝ[X]}
    (hp : p.natDegree≤m) (hq : q.natDegree≤n) (hq0 : q ≠ 0)
    (hr : ReducedRationalPair p q)
    (hu : u.natDegree≤m) (hv : v.natDegree≤n) :
    u*q-v*p=0 ↔
      ∃ w : ℝ[X], w.natDegree ≤ rationalDefect m n p q ∧ u=w*p ∧ v=w*q := by
  constructor
  · intro he
    have heq := sub_eq_zero.mp he
    rcases hr with ⟨rfl,rfl⟩|⟨hp0,hcop⟩
    · simp at heq
      exact ⟨v,by simpa [rationalDefect] using hv,by simpa using heq,by simp⟩
    have hdiv : p ∣ u := hcop.dvd_of_dvd_mul_right ⟨v,by simpa [mul_comm] using heq⟩
    obtain ⟨w,hw⟩ := hdiv
    have hvw : v=w*q := by
      rw [hw] at heq
      apply (mul_left_cancel₀ hp0)
      linear_combination -heq
    refine ⟨w,?_,by simpa [mul_comm] using hw,hvw⟩
    rw [rationalDefect,if_neg hp0]
    by_cases hw0 : w=0
    · simp [hw0]
    rw [hw,natDegree_mul hp0 hw0] at hu
    rw [hvw,natDegree_mul hw0 hq0] at hv
    omega
  · rintro ⟨w,_,rfl,rfl⟩
    ring

private theorem alternation_denom {n : ℕ} (v : Fin (n+2) → ℝ) (hv : StrictMono v)
    (i : Fin (n+2)) :
    (∏ j ∈ Finset.univ.erase i, (v i-v j)) =
      (-1:ℝ)^(n+1-i.val) * (∏ j ∈ Finset.univ.erase i, |v i-v j|) := by
  classical
  calc
    _ = ∏ j ∈ Finset.univ.erase i, ((if i<j then (-1:ℝ) else 1) * |v i-v j|) := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases h : i < j
      · rw [if_pos h,abs_of_neg (sub_neg.mpr (hv h))]
        ring
      · have h' : j < i := lt_of_le_of_ne (le_of_not_gt h) (Finset.mem_erase.mp hj).1
        rw [if_neg h,abs_of_pos (sub_pos.mpr (hv h')),one_mul]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite]
      simp only [Finset.prod_const_one,mul_one,Finset.prod_const]
      have hs : ((Finset.univ.erase i).filter (fun j => i<j)) = Finset.Ioi i := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_Ioi]
        exact ⟨fun h => h.2,fun h => ⟨ne_of_gt h,h⟩⟩
      rw [hs,Fin.card_Ioi]
      congr 2

private theorem alternation_abs_denom_pos {n : ℕ} (v : Fin (n+2) → ℝ) (hv : StrictMono v)
    (i : Fin (n+2)) :
    0 < ∏ j ∈ Finset.univ.erase i, |v i-v j| := by
  apply Finset.prod_pos
  intro j hj
  exact abs_pos.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 ((hv.injective h).symm)))

private theorem weak_alternating_zero {n : ℕ} (v : Fin (n+2) → ℝ) (hv : StrictMono v)
    (P : ℝ[X]) (hP : P.natDegree ≤ n)
    (hs : ∀ i, 0 ≤ (-1:ℝ)^i.val * P.eval (v i)) : P = 0 := by
  classical
  let w (i : Fin (n+2)) := ∏ j ∈ Finset.univ.erase i, |v i-v j|
  have hw (i) : 0 < w i := alternation_abs_denom_pos v hv i
  have hcard : P.degree < (Finset.univ : Finset (Fin (n+2))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hP) (by exact_mod_cast (show n<n+2 by omega))
  have hc := Lagrange.coeff_eq_sum (s:=Finset.univ) (v:=v) hv.injective.injOn hcard
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  have hzero : P.coeff (n+2-1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hzero] at hc
  have eqTerm (i : Fin (n+2)) :
      (-1:ℝ)^(n+1) * (P.eval (v i) / (∏ j ∈ Finset.univ.erase i, (v i-v j))) =
        ((-1:ℝ)^i.val * P.eval (v i)) / w i := by
    rw [alternation_denom v hv i]
    change (-1:ℝ)^(n+1) * (P.eval (v i) / ((-1:ℝ)^(n+1-i.val)*w i)) = _
    have hone : (-1:ℝ)^(n+1) = (-1:ℝ)^i.val * (-1:ℝ)^(n+1-i.val) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hone]
    field_simp
  have hsum : ∑ i : Fin (n+2), ((-1:ℝ)^i.val * P.eval (v i)) / w i = 0 := by
    calc
      _ = ∑ i : Fin (n+2), (-1:ℝ)^(n+1) * (P.eval (v i) / (∏ j ∈ Finset.univ.erase i, (v i-v j))) := by simp only [eqTerm]
      _ = 0 := by rw [← Finset.mul_sum,← hc,mul_zero]
  have hi (i : Fin (n+2)) : ((-1:ℝ)^i.val * P.eval (v i)) / w i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (hs i) (hw i).le)).mp hsum i (Finset.mem_univ _)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hv.injective
  · intro i
    rcases (div_eq_zero_iff.mp (hi i)) with hnum|hd
    · exact (mul_eq_zero.mp hnum).resolve_left (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0))
    · exact ((hw i).ne' hd).elim
  · simpa using show P.natDegree<n+2 by omega

private theorem rational_sign_sq (σ : ℝ) (hσ : σ=1 ∨ σ = -1) (k : ℕ) :
    (σ*(-1:ℝ)^k)^2=1 := by
  rcases hσ with rfl|rfl <;> rw [mul_pow,← pow_mul] <;> norm_num [mul_comm k 2,pow_mul]

theorem rational_alternation_sufficient_unique {a b : ℝ} {m n : ℕ}
    (f : C(Icc a b,ℝ)) (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q)
    (hred : ReducedRationalPair p q)
    (halt : ResidualAlternation (rationalEffectiveDegree m n p q) (f-rationalMap p q hpq.2.2)) :
    IsBestRational m n f (rationalMap p q hpq.2.2) ∧
    ∀ g ∈ RationalClass a b m n, rationalError f g ≤ rationalError f (rationalMap p q hpq.2.2) →
      g = rationalMap p q hpq.2.2 := by
  let r := rationalMap p q hpq.2.2
  let E := ‖f-r‖
  obtain ⟨hE,nodes,hnodes,σ,hσ,heq⟩ := halt
  have uniqueness : ∀ g ∈ RationalClass a b m n, rationalError f g ≤ E → g=r := by
    intro g hg hge
    obtain ⟨u,v,huv,rfl⟩ := hg
    let P := C σ*(u*q-v*p)
    have hdeg : P.natDegree ≤ rationalEffectiveDegree m n p q :=
      (natDegree_C_mul_le _ _).trans (rational_cross_degree hpq.1 hpq.2.1 hred huv.1 huv.2.1)
    have hs (i) : 0 ≤ (-1:ℝ)^i.val * P.eval (nodes i).val := by
      let x := nodes i
      let t := σ*(-1:ℝ)^i.val
      have ht : t^2=1 := rational_sign_sq σ hσ i.val
      have habs : |t|=1 := by nlinarith [sq_abs t,abs_nonneg t]
      have hb := ContinuousMap.norm_coe_le_norm (f-rationalMap u v huv.2.2) x
      have hb' : |f x - rationalMap u v huv.2.2 x| ≤ E := hb.trans hge
      have hprod : |t*(f x-rationalMap u v huv.2.2 x)|≤E := by rw [abs_mul,habs,one_mul]; exact hb'
      have herr : f x-r x=t*E := heq i
      have hmul : t*(f x-r x)=E := by rw [herr,← mul_assoc,← pow_two,ht,one_mul]
      have hbound := (le_abs_self (t*(f x-rationalMap u v huv.2.2 x))).trans hprod
      have hs' : 0≤t*(rationalMap u v huv.2.2 x-r x) := by rw [mul_sub] at *; linarith
      have hq := hpq.2.2 x.val x.property
      have hv := huv.2.2 x.val x.property
      have hdiff : rationalMap u v huv.2.2 x-r x =
          (u.eval x.val*q.eval x.val-v.eval x.val*p.eval x.val)/(v.eval x.val*q.eval x.val) := by
        dsimp [r]
        field_simp
      rw [hdiff,← mul_div_assoc,le_div_iff₀ (mul_pos hv hq),zero_mul] at hs'
      simpa only [P,t,eval_mul,eval_C,eval_sub,mul_assoc,mul_left_comm σ _] using hs'
    have hzero : P=0 := weak_alternating_zero (fun i => (nodes i).val) hnodes P hdeg hs
    have hσnz : σ≠0 := by rcases hσ with h|h <;> rw [h] <;> norm_num
    have hz := (mul_eq_zero.mp hzero).resolve_left (C_ne_zero.mpr hσnz)
    ext x
    simp only [r,rationalMap_apply]
    have h := congrArg (Polynomial.eval x.val) hz
    simp only [eval_sub,eval_mul,eval_zero,sub_eq_zero] at h
    exact (div_eq_div_iff (huv.2.2 x.val x.property).ne' (hpq.2.2 x.val x.property).ne').mpr
      (by simpa [mul_comm] using h)
  refine ⟨⟨⟨p,q,hpq,rfl⟩,?_⟩,uniqueness⟩
  intro g hg
  by_contra! hlt
  have h := uniqueness g hg hlt.le
  rw [h] at hlt
  exact lt_irrefl _ hlt


private theorem rational_uniform_small_descent {a b : ℝ} (hab : a<b) (r h : C(Set.Icc a b,ℝ))
    (hE : 0<‖r‖) (hs : ∀ x, |r x|=‖r‖ → 0<r x*h x) :
    ∃ η : ℝ, 0<η ∧ ∀ (x : Set.Icc a b) (t : ℝ), 0<t → t≤η → |r x-t*h x|<‖r‖ := by
  letI : Nonempty (Set.Icc a b) := ⟨⟨a,le_rfl,hab.le⟩⟩
  let E := ‖r‖
  let M := ‖h‖
  have hM : 0≤M := norm_nonneg _
  have hr (x : Set.Icc a b) : |r x|≤E := by
    simpa [E,Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r x
  have hh (x : Set.Icc a b) : |h x|≤M := by
    simpa [M,Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h x
  let g (x : Set.Icc a b) := max (E^2-(r x)^2) (r x*h x)
  have gpos (x : Set.Icc a b) : 0<g x := by
    by_cases hlt : |r x|<E
    · have habs : (r x)^2<E^2 := by
        nlinarith [sq_abs (r x),abs_nonneg (r x)]
      exact lt_of_lt_of_le (sub_pos.mpr habs) (le_max_left _ _)
    · have hEq : |r x|=E := le_antisymm (hr x) (le_of_not_gt hlt)
      exact lt_of_lt_of_le (hs x hEq) (le_max_right _ _)
  obtain ⟨x0,hx0,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set (Set.Icc a b)).Nonempty)
    (f:=g) (by
      apply Continuous.continuousOn
      dsimp [g]
      fun_prop)
  let δ := g x0
  have hδ : 0<δ := gpos x0
  have hδle (x : Set.Icc a b) : δ≤g x := hmin (Set.mem_univ x)
  let A := 2*E*M+M^2+1
  have hA : 0<A := by dsimp [A]; positivity
  let η := min 1 (δ/(2*A))
  have hη : 0<η := lt_min (by norm_num) (div_pos hδ (by positivity))
  refine ⟨η,hη,?_⟩
  intro x t ht htle
  have ht1 : t≤1 := htle.trans (min_le_left _ _)
  have htA : t*A ≤ δ/2 := by
    have hle := mul_le_mul_of_nonneg_right (htle.trans (min_le_right (1:ℝ) (δ/(2*A)))) hA.le
    change t*A≤_ at hle
    have hhA : δ/(2*A)*A=δ/2 := by field_simp
    rwa [hhA] at hle
  change |r x-t*h x| < E
  have hrsq : (r x)^2≤E^2 := by nlinarith [hr x,sq_abs (r x),abs_nonneg (r x)]
  have hhsq : (h x)^2≤M^2 := by nlinarith [hh x,sq_abs (h x),abs_nonneg (h x)]
  have hprd : -(E*M) ≤ r x*h x := by
    have habs : |r x*h x|≤E*M := by
      rw [abs_mul]
      exact mul_le_mul (hr x) (hh x) (abs_nonneg _) hE.le
    exact neg_le_of_abs_le habs
  have hMul : -2*(t*(r x*h x)) ≤ 2*(t*(E*M)) := by
    have hb := mul_le_mul_of_nonneg_left hprd ht.le
    linarith
  have hSq : t^2*(h x)^2 ≤ t*M^2 := by
    calc
      _ ≤ t^2*M^2 := mul_le_mul_of_nonneg_left hhsq (sq_nonneg t)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith : t^2≤t) (sq_nonneg M)
  have hAM : M^2≤A := by
    dsimp [A]
    have hh : 0≤E*M := mul_nonneg hE.le hM
    linarith
  have htMs : t*M^2≤δ/2 := (mul_le_mul_of_nonneg_left hAM ht.le).trans htA
  have hsq : (r x-t*h x)^2<E^2 := by
    have hcase := hδle x
    change δ≤max (E^2-(r x)^2) (r x*h x) at hcase
    rcases le_max_iff.mp hcase with hslack|hprod
    · have hpert : 2*(t*(E*M))+t*M^2 ≤ t*A := by
        dsimp [A]
        nlinarith
      nlinarith [hMul,hSq,hpert,htA,hslack]
    · have hhprod := mul_le_mul_of_nonneg_left hprod ht.le
      have his : 0<t*δ := mul_pos ht hδ
      have hts : t^2*(h x)^2≤t*(δ/2) := by
        calc
          _ ≤ t^2*M^2 := mul_le_mul_of_nonneg_left hhsq (sq_nonneg t)
          _ = t*(t*M^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htMs ht.le
      nlinarith [hhprod,hrsq,hts,his]
  have hsabs := sq_abs (r x-t*h x)
  have hnonneg := abs_nonneg (r x-t*h x)
  nlinarith



private theorem rational_lower_denominator {a b : ℝ} (hab : a<b) (q : ℝ[X]) (hq : ∀ x ∈ Icc a b, 0 < q.eval x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x ∈ Icc a b, δ≤q.eval x := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) q.continuous.continuousOn
  exact ⟨q.eval x,hq x hx,fun y hy => hmin hy⟩

theorem rational_alternation_necessary {a b : ℝ} (hab : a<b) {m n : ℕ}
    (f : C(Icc a b,ℝ)) (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q)
    (hred : ReducedRationalPair p q)
    (hb : IsBestRational m n f (rationalMap p q hpq.2.2))
    (hE : 0<rationalError f (rationalMap p q hpq.2.2)) :
    ResidualAlternation (rationalEffectiveDegree m n p q) (f-rationalMap p q hpq.2.2) := by
  by_contra hn
  let r := f-rationalMap p q hpq.2.2
  obtain ⟨h,hd,hpos,hneg⟩ := residual_extrema_sign_separator hab r hE hn
  have hs (x : Icc a b) (hx : |r x|=‖r‖) :
      0<r x * (h.toContinuousMapOn (Icc a b)) x := by
    change 0<r x*h.eval x.val
    by_cases hsg : 0≤r x
    · rw [abs_of_nonneg hsg] at hx
      exact mul_pos (hx ▸ hE) (hpos x hx)
    · rw [abs_of_neg (lt_of_not_ge hsg)] at hx
      have hneg' : r x= -‖r‖ := by linarith
      exact mul_pos_of_neg_of_neg (lt_of_not_ge hsg) (hneg x hneg')
  obtain ⟨η,hη,hdes⟩ := rational_uniform_small_descent hab r (h.toContinuousMapOn _) hE hs
  have hq0 : q ≠ 0 := by
    intro hz
    have h := hpq.2.2 a ⟨le_rfl,hab.le⟩
    simp [hz] at h
  obtain ⟨u,v,hu,hv,heq⟩ := rational_cross_surjective hpq.1 hpq.2.1 hq0 hred h hd
  obtain ⟨δ,hδ,hdq⟩ := rational_lower_denominator hab q hpq.2.2
  let M := ‖v.toContinuousMapOn (Icc a b)‖+1
  have hM : 0<M := by dsimp [M]; positivity
  let ε := min (δ/(2*M)) (η*(δ^2/2))
  have hε : 0<ε := lt_min (div_pos hδ (by positivity)) (by positivity)
  have hεM : ε*M≤δ/2 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (δ/(2*M)) (η*(δ^2/2))) hM.le
    dsimp [ε]
    calc
      _ ≤ δ/(2*M)*M := hh
      _ = δ/2 := by field_simp
  have hεη : ε≤η*(δ^2/2) := min_le_right _ _
  let P := p+C ε*u
  let Q := q+C ε*v
  have hQ (x : Icc a b) : δ/2 ≤ Q.eval x.val := by
    have hvb : |v.eval x.val|≤M := by
      have hh := ContinuousMap.norm_coe_le_norm (v.toContinuousMapOn (Icc a b)) x
      change |v.eval x.val|≤‖v.toContinuousMapOn (Icc a b)‖ at hh
      linarith
    have hn := (neg_le_of_abs_le hvb)
    have hh := mul_le_mul_of_nonneg_left hn hε.le
    have hq := hdq x.val x.property
    simp [Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    linarith
  have hqp : ∀ x ∈ Icc a b, 0<Q.eval x := fun x hx => (by
    have h := hQ ⟨x,hx⟩; linarith)
  have hpair : PositiveRationalPair a b m n P Q :=
    ⟨(natDegree_add_le _ _).trans (max_le hpq.1 ((natDegree_C_mul_le _ _).trans hu)),
      (natDegree_add_le _ _).trans (max_le hpq.2.1 ((natDegree_C_mul_le _ _).trans hv)),hqp⟩
  have himpr : rationalError f (rationalMap P Q hqp) < rationalError f (rationalMap p q hpq.2.2) := by
    apply (ContinuousMap.norm_lt_iff _ hE).mpr
    intro x
    change |f x-rationalMap P Q hqp x|<‖r‖
    let t := ε/(q.eval x.val*Q.eval x.val)
    have hden : δ^2/2 ≤ q.eval x.val*Q.eval x.val := by
      have h := mul_le_mul (hdq x.val x.property) (hQ x) (by positivity) (hpq.2.2 x.val x.property).le
      nlinarith
    have hdenp := mul_pos (hpq.2.2 x.val x.property) (hqp x.val x.property)
    have ht : 0<t := div_pos hε hdenp
    have htle : t≤η := (div_le_iff₀ hdenp).mpr (hεη.trans (mul_le_mul_of_nonneg_left hden hη.le))
    have hdif : rationalMap P Q hqp x-rationalMap p q hpq.2.2 x=t*h.eval x.val := by
      have he := congrArg (Polynomial.eval x.val) heq
      simp only [Polynomial.eval_sub,Polynomial.eval_mul] at he
      simp only [rationalMap_apply,P,Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,t]
      have hq := (hpq.2.2 x.val x.property).ne'
      have hQ' := (hqp x.val x.property).ne'
      simp only [Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hQ'
      field_simp
      linear_combination ε * he
    have hd' := hdes x t ht htle
    change |r x-t*h.eval x.val|<‖r‖ at hd'
    have hrw : f x-rationalMap P Q hqp x=r x-t*h.eval x.val := by
      change _ = f x-rationalMap p q hpq.2.2 x-_
      linarith
    rwa [hrw]
  exact not_lt_of_ge (hb.2 _ ⟨P,Q,hpair,rfl⟩) himpr

/-- Math Workspace anchor: h-b9678ed25136db3a
正误差时，D+2 严格递增极值交错当且仅当最佳；所有最佳函数唯一。 -/
theorem rational_alternation_iff {a b : ℝ} (hab : a<b) {m n : ℕ}
    (f : C(Icc a b,ℝ)) (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q)
    (hred : ReducedRationalPair p q)
    (hE : 0<rationalError f (rationalMap p q hpq.2.2)) :
    (IsBestRational m n f (rationalMap p q hpq.2.2) ↔
      ResidualAlternation (rationalEffectiveDegree m n p q) (f-rationalMap p q hpq.2.2)) ∧
    (IsBestRational m n f (rationalMap p q hpq.2.2) →
      ∀ g, IsBestRational m n f g → g=rationalMap p q hpq.2.2) := by
  have hiff : IsBestRational m n f (rationalMap p q hpq.2.2) ↔
      ResidualAlternation (rationalEffectiveDegree m n p q) (f-rationalMap p q hpq.2.2) :=
    ⟨fun hb => rational_alternation_necessary hab f p q hpq hred hb hE,
      fun ha => (rational_alternation_sufficient_unique f p q hpq hred ha).1⟩
  exact ⟨hiff,fun hb g hg =>
    (rational_alternation_sufficient_unique f p q hpq hred (hiff.mp hb)).2
      g hg.1 (hg.2 _ hb.1)⟩


private theorem dense_nonroot_interval {a b : ℝ} (hab : a<b) {g : ℝ[X]} (hg : g≠0) :
    Dense {x : Icc a b | g.eval x.val ≠ 0} := by
  let T : Set ℝ := {x | g.IsRoot x}
  have ht : T.Finite := finite_setOf_isRoot hg
  have hd : Dense (Tᶜ : Set ℝ) := by
    simpa [Set.compl_eq_univ_diff] using (dense_univ.diff_finite ht)
  have hi : Ioo a b ⊆ closure (Ioo a b ∩ Tᶜ) := by
    intro x hx
    exact (isOpen_Ioo.inter_closure (s:=Ioo a b) (t:=Tᶜ)) ⟨hx,by rw [hd.closure_eq]; trivial⟩
  have hcl : Icc a b ⊆ closure (Ioo a b ∩ Tᶜ) := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal hi isClosed_closure
  intro x
  rw [closure_subtype]
  apply closure_mono (s:=Ioo a b ∩ Tᶜ) _ (hcl x.property)
  rintro y ⟨hy,hyr⟩
  exact ⟨⟨y,Ioo_subset_Icc_self hy⟩,hyr,rfl⟩

private theorem coprime_no_common_root {p q : ℝ[X]} (h : IsCoprime p q) (x : ℝ) :
    p.eval x=0 → q.eval x≠0 := by
  obtain ⟨A,B,hAB⟩ := h
  intro hp hq
  have he := congrArg (Polynomial.eval x) hAB
  simp [Polynomial.eval_add,Polynomial.eval_mul,hp,hq] at he

private theorem nonvanishing_fixed_sign {a b : ℝ} (hab : a<b) (q : ℝ[X])
    (hq : ∀ x ∈ Icc a b, q.eval x≠0) :
    (∀ x ∈ Icc a b, 0<q.eval x) ∨ (∀ x ∈ Icc a b, q.eval x<0) := by
  have ha : a∈Icc a b := ⟨le_rfl,hab.le⟩
  rcases lt_or_gt_of_ne (hq a ha) with hneg|hpos
  · right
    intro x hx
    by_contra! h
    have hz : (0:ℝ)∈Icc (q.eval a) (q.eval x) := ⟨hneg.le,h⟩
    obtain ⟨y,hy,hey⟩ := isPreconnected_Icc.intermediate_value ha hx q.continuous.continuousOn hz
    exact hq y hy hey
  · left
    intro x hx
    by_contra! h
    have hz : (0:ℝ)∈Icc (q.eval x) (q.eval a) := ⟨h,hpos.le⟩
    obtain ⟨y,hy,hey⟩ := isPreconnected_Icc.intermediate_value hx ha q.continuous.continuousOn hz
    exact hq y hy hey

private theorem rational_norm_cross_iff {a b : ℝ} (f : C(Icc a b,ℝ)) (p q : ℝ[X])
    (hq : ∀ x ∈ Icc a b, 0<q.eval x) (E : ℝ) (hE : 0≤E) :
    rationalError f (rationalMap p q hq)≤E ↔
      ∀ x : Icc a b, |p.eval x.val-f x*q.eval x.val| ≤ E*q.eval x.val := by
  rw [rationalError,ContinuousMap.norm_le _ hE]
  apply forall_congr'
  intro x
  have hx := hq x.val x.property
  change |f x-p.eval x.val/q.eval x.val|≤E ↔ _
  rw [← abs_neg,neg_sub]
  have he : p.eval x.val/q.eval x.val-f x=
    (p.eval x.val-f x*q.eval x.val)/q.eval x.val := by field_simp
  rw [he,abs_div,abs_of_pos hx,div_le_iff₀ hx]

/-- Cancellation at all limiting zeros, with exact real polynomial gcd;
the closed inequality extends at the old zeros by density and continuity. -/
theorem rational_cancel_limit {a b : ℝ} (hab : a<b) {m n : ℕ}
    (f : C(Icc a b,ℝ)) (p q : ℝ[X]) (hp : p.natDegree≤m) (hq : q.natDegree≤n)
    (hq0 : q≠0) (E : ℝ) (hE : 0≤E)
    (h : ∀ x : Icc a b, |p.eval x.val-f x*q.eval x.val|≤E*|q.eval x.val|) :
    ∃ P Q : ℝ[X], ∃ hpq : PositiveRationalPair a b m n P Q,
      ReducedRationalPair P Q ∧ rationalError f (rationalMap P Q hpq.2.2) ≤ E := by
  let g := gcd p q
  have hg : g≠0 := gcd_ne_zero_of_right hq0
  let P := p/g
  let Q := q/g
  have hpEq : g*P=p := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q)
  have hqEq : g*Q=q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)
  have hP : P.natDegree≤m := by
    by_cases hp0 : p=0
    · simp [P,hp0]
    exact (natDegree_le_of_dvd ⟨g,by rw [mul_comm,hpEq]⟩ hp0).trans hp
  have hQ : Q.natDegree≤n := (natDegree_le_of_dvd ⟨g,by rw [mul_comm,hqEq]⟩ hq0).trans hq
  have hcop : IsCoprime P Q := isCoprime_div_gcd_div_gcd hq0
  let S : Set (Icc a b) := {x | |P.eval x.val-f x*Q.eval x.val|≤E*|Q.eval x.val|}
  have hS : IsClosed S := by
    apply isClosed_le <;> dsimp <;> fun_prop
  have hineq : ∀ x : Icc a b, |P.eval x.val-f x*Q.eval x.val|≤E*|Q.eval x.val| := by
    have hd := dense_nonroot_interval hab hg
    have hsub : {x : Icc a b | g.eval x.val≠0} ⊆ S := by
      intro x hx
      have hh := h x
      have hevalp := congrArg (Polynomial.eval x.val) hpEq
      have hevalq := congrArg (Polynomial.eval x.val) hqEq
      simp only [Polynomial.eval_mul] at hevalp hevalq
      rw [← hevalp,← hevalq] at hh
      have he : g.eval x.val*P.eval x.val-f x*(g.eval x.val*Q.eval x.val)=
          g.eval x.val*(P.eval x.val-f x*Q.eval x.val) := by ring
      rw [he,abs_mul,abs_mul,mul_left_comm E _] at hh
      exact (mul_le_mul_iff_of_pos_left (abs_pos.mpr hx)).mp hh
    have hall := closure_minimal hsub hS
    rw [hd.closure_eq] at hall
    exact fun x => hall (Set.mem_univ x)
  have hQnz (x : ℝ) (hx : x∈Icc a b) : Q.eval x≠0 := by
    intro hz
    have hi := hineq ⟨x,hx⟩
    simp only [hz,mul_zero,sub_zero,abs_zero,abs_nonpos_iff] at hi
    exact coprime_no_common_root hcop x hi hz
  by_cases hP0 : P=0
  · have hz : ∀ x : Icc a b, |f x|≤E := by
      intro x
      have hh := hineq x
      rw [hP0,eval_zero,zero_sub,abs_neg,abs_mul] at hh
      exact (mul_le_mul_iff_of_pos_right (abs_pos.mpr (hQnz x.val x.property))).mp hh
    have hpq : PositiveRationalPair a b m n 0 1 := ⟨by simp,by simp,by simp⟩
    refine ⟨0,1,hpq,Or.inl ⟨rfl,rfl⟩,?_⟩
    apply (rational_norm_cross_iff f 0 1 hpq.2.2 E hE).mpr
    intro x
    simpa using hz x
  rcases nonvanishing_fixed_sign hab Q hQnz with hpos|hneg
  · have hpq : PositiveRationalPair a b m n P Q := ⟨hP,hQ,hpos⟩
    refine ⟨P,Q,hpq,Or.inr ⟨hP0,hcop⟩,(rational_norm_cross_iff f P Q hpos E hE).mpr (fun x => ?_)⟩
    simpa [abs_of_pos (hpos x.val x.property)] using hineq x
  · have hpq : PositiveRationalPair a b m n (-P) (-Q) := ⟨by simpa using hP, by simpa using hQ,
      fun x hx => by simpa using neg_pos.mpr (hneg x hx)⟩
    refine ⟨-P,-Q,hpq,Or.inr ⟨neg_ne_zero.mpr hP0,hcop.neg_left.neg_right⟩,
      (rational_norm_cross_iff f (-P) (-Q) hpq.2.2 E hE).mpr (fun x => ?_)⟩
    have he : -P.eval x.val-f x* -Q.eval x.val=-(P.eval x.val-f x*Q.eval x.val) := by ring
    simpa only [eval_neg,he,abs_neg,abs_of_neg (hneg x.val x.property)] using hineq x

theorem rational_reduce_representation {a b : ℝ} (hab : a<b) {m n : ℕ}
    (p q : ℝ[X]) (hpq : PositiveRationalPair a b m n p q) :
    ∃ P Q : ℝ[X], ∃ h : PositiveRationalPair a b m n P Q,
      ReducedRationalPair P Q ∧ rationalMap P Q h.2.2 = rationalMap p q hpq.2.2 := by
  let f := rationalMap p q hpq.2.2
  have hq0 : q≠0 := by
    intro h
    have hh := hpq.2.2 a ⟨le_rfl,hab.le⟩
    simp [h] at hh
  have hc : ∀ x : Icc a b, |p.eval x.val-f x*q.eval x.val|≤0*|q.eval x.val| := by
    intro x
    simp only [f,rationalMap_apply,div_mul_cancel₀ _ (hpq.2.2 x.val x.property).ne',sub_self,abs_zero,zero_mul,le_refl]
  obtain ⟨P,Q,hpqr,hred,hE⟩ := rational_cancel_limit hab f p q hpq.1 hpq.2.1 hq0 0 le_rfl hc
  have hh : ‖f-rationalMap P Q hpqr.2.2‖=0 := le_antisymm hE (norm_nonneg _)
  exact ⟨P,Q,hpqr,hred,(sub_eq_zero.mp (norm_eq_zero.mp hh)).symm⟩


private theorem rational_polyspace_finite (a b : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (poly_space a b n) := by
  haveI : FiniteDimensional ℝ (degreeLE ℝ n) := by
    rw [degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  unfold poly_space
  infer_instance

/-- The rational minimax error is genuinely attained. Compactness is used for
the normalized denominator and cross-multiplied inequality, not the quotients. -/
theorem rational_best_exists {a b : ℝ} (hab : a<b) (m n : ℕ) (f : C(Icc a b,ℝ)) :
    ∃ r : C(Icc a b,ℝ), IsBestRational m n f r := by
  letI : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab.le⟩⟩
  let Y := poly_space a b m
  let Z := poly_space a b n
  haveI : FiniteDimensional ℝ Y := rational_polyspace_finite a b m
  haveI : FiniteDimensional ℝ Z := rational_polyspace_finite a b n
  let F := ‖f‖
  let T := ℝ × Y × Z
  let B : Set T := Icc 0 F ×ˢ (Metric.closedBall (0:Y) (2*F) ×ˢ Metric.closedBall (0:Z) 1)
  let N : Set T := {z | ‖z.2.2‖=1}
  let A (x : Icc a b) : Set T := {z | 0≤ (z.2.2 : C(Icc a b,ℝ)) x ∧
    |(z.2.1 : C(Icc a b,ℝ)) x-f x*(z.2.2 : C(Icc a b,ℝ)) x| ≤
      z.1*(z.2.2 : C(Icc a b,ℝ)) x}
  let S := B ∩ (N ∩ ⋂ x, A x)
  have hN : IsClosed N := isClosed_eq (continuous_snd.snd.norm) continuous_const
  have hA (x : Icc a b) : IsClosed (A x) := by
    have hP : Continuous (fun z : T => (z.2.1 : C(Icc a b,ℝ)) x) :=
      (continuous_eval_const x).comp (continuous_subtype_val.comp continuous_snd.fst)
    have hQ : Continuous (fun z : T => (z.2.2 : C(Icc a b,ℝ)) x) :=
      (continuous_eval_const x).comp (continuous_subtype_val.comp continuous_snd.snd)
    exact (isClosed_le continuous_const hQ).inter
      (isClosed_le ((hP.sub (continuous_const.mul hQ)).abs) (continuous_fst.mul hQ))
  have hSc : IsCompact S :=
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).inter_right
      (hN.inter (isClosed_iInter hA))
  have hF : 0≤F := norm_nonneg _
  have hOne : (1:C(Icc a b,ℝ)) ∈ Z := by
    apply mem_poly_space.mpr
    exact ⟨1,by simp,by ext x; simp⟩
  let z0 : T := (F,0,⟨1,hOne⟩)
  have hz0 : z0∈S := by
    refine ⟨⟨⟨hF,le_rfl⟩,?_,?_⟩,?_,?_⟩
    · simp [z0,Metric.mem_closedBall]
      positivity
    · change dist (1:C(Icc a b,ℝ)) 0 ≤ 1
      rw [dist_zero_right,norm_one]
    · simp [N,z0,Submodule.coe_norm]
    · apply Set.mem_iInter.mpr
      intro x
      change 0≤(1:ℝ) ∧ |0-f x*1|≤F*1
      refine ⟨by norm_num,?_⟩
      simpa [F] using ContinuousMap.norm_coe_le_norm f x
  obtain ⟨z,hz,hmin⟩ := hSc.exists_isMinOn ⟨z0,hz0⟩ (f:=Prod.fst) continuous_fst.continuousOn
  have hE : 0≤z.1 := hz.1.1.1
  have hEF : z.1≤F := hz.1.1.2
  obtain ⟨p,hp,hpc⟩ := mem_poly_space.mp z.2.1.property
  obtain ⟨q,hq,hqc⟩ := mem_poly_space.mp z.2.2.property
  have hnorm : ‖q.toContinuousMapOn (Icc a b)‖=1 := by
    rw [hqc,← Submodule.coe_norm]
    exact hz.2.1
  have hq0 : q≠0 := by
    intro h
    rw [h,show (0:ℝ[X]).toContinuousMapOn (Icc a b) = 0 by ext x; simp, norm_zero] at hnorm
    norm_num at hnorm
  have hCross (x : Icc a b) : |p.eval x.val-f x*q.eval x.val|≤z.1*|q.eval x.val| := by
    have hx := Set.mem_iInter.mp hz.2.2 x
    change 0≤ (z.2.2:C(Icc a b,ℝ)) x ∧ |(z.2.1:C(Icc a b,ℝ)) x-f x*(z.2.2:C(Icc a b,ℝ)) x|≤z.1*(z.2.2:C(Icc a b,ℝ)) x at hx
    rw [← hpc,← hqc] at hx
    change 0≤q.eval x.val ∧ |p.eval x.val-f x*q.eval x.val|≤z.1*q.eval x.val at hx
    simpa [abs_of_nonneg hx.1] using hx.2
  obtain ⟨P,Q,hPQ,_,hEr⟩ := rational_cancel_limit hab f p q hp hq hq0 z.1 hE hCross
  let r := rationalMap P Q hPQ.2.2
  refine ⟨r,⟨P,Q,hPQ,rfl⟩,?_⟩
  intro g hg
  by_cases hgF : rationalError f g ≤ F
  · obtain ⟨u,v,huv,rfl⟩ := hg
    let e := rationalError f (rationalMap u v huv.2.2)
    let U : Y := ⟨u.toContinuousMapOn (Icc a b), mem_poly_space.mpr ⟨u,huv.1,rfl⟩⟩
    let V : Z := ⟨v.toContinuousMapOn (Icc a b), mem_poly_space.mpr ⟨v,huv.2.1,rfl⟩⟩
    let c := ‖V‖
    have hc : 0<c := by
      have hv := huv.2.2 a ⟨le_rfl,hab.le⟩
      have hvn := ContinuousMap.norm_coe_le_norm (V:C(Icc a b,ℝ)) ⟨a,le_rfl,hab.le⟩
      change |v.eval a|≤‖(V:C(Icc a b,ℝ))‖ at hvn
      rw [abs_of_pos hv,← Submodule.coe_norm] at hvn
      exact hv.trans_le hvn
    let w : T := (e,c⁻¹•U,c⁻¹•V)
    have hwV : ‖w.2.2‖=1 := by
      change ‖c⁻¹•V‖=1
      rw [Submodule.coe_norm,Submodule.coe_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),← Submodule.coe_norm]
      exact inv_mul_cancel₀ hc.ne'
    have hwQ (x : Icc a b) : (w.2.2:C(Icc a b,ℝ)) x = c⁻¹*v.eval x.val := rfl
    have hwP (x : Icc a b) : (w.2.1:C(Icc a b,ℝ)) x = c⁻¹*u.eval x.val := rfl
    have hwqpos (x : Icc a b) : 0<(w.2.2:C(Icc a b,ℝ)) x := by
      rw [hwQ]
      exact mul_pos (inv_pos.mpr hc) (huv.2.2 x.val x.property)
    have hwqbound (x : Icc a b) : (w.2.2:C(Icc a b,ℝ)) x ≤ 1 := by
      have hh := ContinuousMap.norm_coe_le_norm (w.2.2:C(Icc a b,ℝ)) x
      rw [Real.norm_eq_abs,abs_of_pos (hwqpos x),← Submodule.coe_norm,hwV] at hh
      exact hh
    have he : 0≤e := norm_nonneg _
    have hcw (x : Icc a b) :
        |(w.2.1:C(Icc a b,ℝ)) x-f x*(w.2.2:C(Icc a b,ℝ)) x| ≤ e*(w.2.2:C(Icc a b,ℝ)) x := by
      have hh := (rational_norm_cross_iff f u v huv.2.2 e he).mp le_rfl x
      rw [hwP,hwQ,show c⁻¹*u.eval x.val-f x*(c⁻¹*v.eval x.val)=c⁻¹*(u.eval x.val-f x*v.eval x.val) by ring,
        abs_mul,abs_of_pos (inv_pos.mpr hc),mul_left_comm e _]
      exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hc.le)
    have hwb (x : Icc a b) : |(w.2.1:C(Icc a b,ℝ)) x|≤2*F := by
      let y := (w.2.2:C(Icc a b,ℝ)) x
      let x' := (w.2.1:C(Icc a b,ℝ)) x
      have hfy : |f x*y|≤F := by
        rw [abs_mul,abs_of_pos (hwqpos x)]
        exact (mul_le_mul (ContinuousMap.norm_coe_le_norm f x) (hwqbound x) (hwqpos x).le hF).trans (by simp [F])
      have heq : x'= x'-f x*y + f x*y := by ring
      calc
        |x'| = |x'-f x*y+f x*y| := congrArg abs heq
        _ ≤ |x'-f x*y|+|f x*y| := abs_add_le _ _
        _ ≤ e*y+F := add_le_add (hcw x) hfy
        _ ≤ 2*F := by
          have hh := mul_le_mul hgF (hwqbound x) (hwqpos x).le hF
          change e*y ≤ F*1 at hh
          linarith
    have hw : w∈S := by
      refine ⟨⟨⟨he,hgF⟩,?_,?_⟩,hwV,?_⟩
      · change dist (w.2.1:C(Icc a b,ℝ)) 0 ≤ 2*F
        rw [dist_zero_right]
        exact (ContinuousMap.norm_le _ (by positivity)).mpr (fun x => hwb x)
      · change dist (w.2.2:C(Icc a b,ℝ)) 0 ≤ 1
        rw [dist_zero_right,← Submodule.coe_norm,hwV]
      · exact Set.mem_iInter.mpr (fun x => ⟨(hwqpos x).le,hcw x⟩)
    exact hEr.trans (hmin hw)
  · exact hEr.trans (hEF.trans (le_of_not_ge hgF))

/-- Attainment and uniqueness for all continuous targets, including error zero. -/
theorem rational_best_exists_unique {a b : ℝ} (hab : a<b) (m n : ℕ)
    (f : C(Icc a b,ℝ)) : ∃! r : C(Icc a b,ℝ), IsBestRational m n f r := by
  obtain ⟨r,hr⟩ := rational_best_exists hab m n f
  refine ⟨r,hr,?_⟩
  intro g hg
  have heq : rationalError f g = rationalError f r := le_antisymm (hg.2 r hr.1) (hr.2 g hg.1)
  by_cases h : rationalError f r=0
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (heq.trans h))).symm.trans (sub_eq_zero.mp (norm_eq_zero.mp h))
  · obtain ⟨p,q,hpq,rfl⟩ := hr.1
    obtain ⟨P,Q,hPQ,hred,hmap⟩ := rational_reduce_representation hab p q hpq
    rw [← hmap] at hr h ⊢
    exact (rational_alternation_iff hab f P Q hPQ hred (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).2 hr g hg


open Polynomial.Chebyshev

private theorem rat_unit_nonempty : Nonempty (Icc (0:ℝ) 1) := ⟨⟨0,by norm_num⟩⟩
local instance : Nonempty (Icc (0:ℝ) 1) := rat_unit_nonempty

def movingDenominator (j : ℕ) : ℝ[X] := X^2+Polynomial.C (1/((j:ℝ)+1))

theorem movingDenominator_pos (j : ℕ) (x : ℝ) (_ : x∈Icc (0:ℝ) 1) :
    0<(movingDenominator j).eval x := by
  simp only [movingDenominator,eval_add,eval_pow,eval_X,eval_C]
  positivity

/-- Math Workspace anchor: h-68f0b86b3f09d460
实际 p_j=x²、q_j=x²+1/j，取 j 从1开始，两者在全区间一致收敛；极限约分得常函数1，原比值误差至少1而不一致收敛。 -/
theorem rational_moving_limit :
    Tendsto (fun _ : ℕ => (X^2 : ℝ[X]).toContinuousMapOn (Icc (0:ℝ) 1)) atTop
      (nhds ((X^2 : ℝ[X]).toContinuousMapOn (Icc (0:ℝ) 1))) ∧
    Tendsto (fun j : ℕ => (movingDenominator j).toContinuousMapOn (Icc (0:ℝ) 1)) atTop
      (nhds ((X^2 : ℝ[X]).toContinuousMapOn (Icc (0:ℝ) 1))) ∧
    (∀ j : ℕ, ‖(movingDenominator j).toContinuousMapOn (Icc (0:ℝ) 1)-
      (X^2 : ℝ[X]).toContinuousMapOn (Icc (0:ℝ) 1)‖=1/((j:ℝ)+1)) ∧
    (∀ x : Icc (0:ℝ) 1, (x.val≠0) → x.val^2/x.val^2=1) ∧
    (∀ j : ℕ, 1≤‖rationalMap (X^2) (movingDenominator j) (movingDenominator_pos j) -
        (1 : C(Icc (0:ℝ) 1,ℝ))‖) ∧
    ¬ Tendsto (fun j : ℕ => rationalMap (X^2) (movingDenominator j) (movingDenominator_pos j)) atTop
      (nhds (1 : C(Icc (0:ℝ) 1,ℝ))) := by
  have hn (j : ℕ) : ‖(movingDenominator j).toContinuousMapOn (Icc (0:ℝ) 1)-
      (X^2 : ℝ[X]).toContinuousMapOn (Icc (0:ℝ) 1)‖=1/((j:ℝ)+1) := by
    have he : (movingDenominator j).toContinuousMapOn (Icc (0:ℝ) 1)-
      (X^2 : ℝ[X]).toContinuousMapOn (Icc (0:ℝ) 1) =
        (1/((j:ℝ)+1)) • (1:C(Icc (0:ℝ) 1,ℝ)) := by
      ext x
      simp [movingDenominator,Polynomial.eval_add,Polynomial.eval_pow]
    rw [he,norm_smul,Real.norm_eq_abs,norm_one,mul_one,abs_of_pos (by positivity)]
  have herr (j : ℕ) : 1≤‖rationalMap (X^2) (movingDenominator j) (movingDenominator_pos j)-
      (1:C(Icc (0:ℝ) 1,ℝ))‖ := by
    let x : Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
    have hh := ContinuousMap.norm_coe_le_norm (rationalMap (X^2) (movingDenominator j)
      (movingDenominator_pos j)-(1:C(Icc (0:ℝ) 1,ℝ))) x
    simpa [x,Polynomial.eval_pow] using hh
  refine ⟨tendsto_const_nhds,?_,hn,fun x hx => div_self (pow_ne_zero 2 hx),herr,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hn] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  · intro h
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp h
    have hbad := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=(1:ℝ))) ht (Eventually.of_forall herr)
    norm_num at hbad

def shiftedRationalCheb (k : ℕ) : C(Icc (0:ℝ) 1,ℝ) :=
  ((T ℝ k).comp (C 2*X-1)).toContinuousMapOn _

theorem shiftedRationalCheb_apply (k : ℕ) (x : Icc (0:ℝ) 1) :
    shiftedRationalCheb k x = (T ℝ k).eval (2*x.val-1) := by
  simp [shiftedRationalCheb,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_mul]

private theorem shiftedRationalCheb_norm (k : ℕ) : ‖shiftedRationalCheb k‖=1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    rw [Real.norm_eq_abs,shiftedRationalCheb_apply]
    exact abs_eval_T_real_le_one _ (abs_le.mpr (by have hx := x.property; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩))
  · have h := ContinuousMap.norm_coe_le_norm (shiftedRationalCheb k) (⟨1,by norm_num⟩ : Icc (0:ℝ) 1)
    rw [Real.norm_eq_abs,shiftedRationalCheb_apply] at h
    norm_num [T_eval_one] at h
    exact h

private theorem shiftedRationalCheb_alt (k : ℕ) (hk : 0<k) (he : Even k) :
    ResidualAlternation (k-1) (shiftedRationalCheb k) := by
  have hcount : k-1+2=k+1 := by omega
  have hneg : ((k:ℤ).negOnePow : ℝ) = 1 := by
    rw [Int.negOnePow_even _ ((Int.even_coe_nat _).mpr he)]
    norm_num
  let v (i : Fin (k-1+2)) : Icc (0:ℝ) 1 :=
    ⟨(1-node k i.val)/2,by have h := @node_mem_Icc k i.val; exact ⟨by linarith [h.2],by linarith [h.1]⟩⟩
  refine ⟨by rw [shiftedRationalCheb_norm]; norm_num,v,?_,1,Or.inl rfl,?_⟩
  · intro i j hij
    have hj : j.val≤k := by have h := j.isLt; omega
    have h := node_lt hj (show i.val<j.val from hij)
    change (1-node k i.val)/2 < (1-node k j.val)/2
    linarith
  · intro i
    have hi : i.val≤k := by have h := i.isLt; omega
    rw [shiftedRationalCheb_norm,one_mul,mul_one,shiftedRationalCheb_apply]
    change (T ℝ k).eval (2*((1-node k i.val)/2)-1)=_
    rw [show 2*((1-node k i.val)/2)-1= -node k i.val by ring,T_eval_neg,hneg,one_mul]
    exact eval_T_real_node (Finset.mem_Iic.mpr hi)

def rationalOneOverTwoPlusX : ℝ[X] := C 2+X

theorem rationalTwoPlusX_pos (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    0<rationalOneOverTwoPlusX.eval x := by
  simp [rationalOneOverTwoPlusX]; linarith [hx.1]

/-- Math Workspace anchor: h-925470a2983a1b0c
r=1/(2+x) 的 d=1、D=3，f=r+T₄(2x−1) 真正五点交错，误差1，唯一最佳。 -/
theorem rational_defect_example :
    rationalDefect 2 2 1 rationalOneOverTwoPlusX=1 ∧
    rationalEffectiveDegree 2 2 1 rationalOneOverTwoPlusX=3 ∧
    let r := rationalMap 1 rationalOneOverTwoPlusX rationalTwoPlusX_pos
    let f := r+shiftedRationalCheb 4
    rationalError f r=1 ∧ ResidualAlternation 3 (f-r) ∧
    IsBestRational 2 2 f r ∧ ∀ g, IsBestRational 2 2 f g → g=r := by
  have hq : rationalOneOverTwoPlusX.natDegree=1 := by
    unfold rationalOneOverTwoPlusX
    rw [add_comm,natDegree_X_add_C]
  have hd : rationalDefect 2 2 1 rationalOneOverTwoPlusX=1 := by simp [rationalDefect,hq]
  have hD : rationalEffectiveDegree 2 2 1 rationalOneOverTwoPlusX=3 := by simp [rationalEffectiveDegree,hd]
  refine ⟨hd,hD,?_⟩
  dsimp
  let r := rationalMap 1 rationalOneOverTwoPlusX rationalTwoPlusX_pos
  let f := r+shiftedRationalCheb 4
  have herr : f-r=shiftedRationalCheb 4 := by dsimp [f]; abel
  have hE : rationalError f r=1 := by rw [rationalError,herr,shiftedRationalCheb_norm]
  have halt : ResidualAlternation 3 (f-r) := by
    rw [herr]
    exact shiftedRationalCheb_alt 4 (by norm_num) (by decide)
  have hpq : PositiveRationalPair 0 1 2 2 1 rationalOneOverTwoPlusX := ⟨by simp,by omega,rationalTwoPlusX_pos⟩
  have hred : ReducedRationalPair 1 rationalOneOverTwoPlusX := Or.inr ⟨one_ne_zero,isCoprime_one_left⟩
  have ha := rational_alternation_sufficient_unique f 1 rationalOneOverTwoPlusX hpq hred (by rw [hD]; exact halt)
  exact ⟨hE,halt,ha.1,fun g hg => ha.2 g hg.1 (hg.2 _ ha.1.1)⟩

/-- Math Workspace anchor: h-9185b1d2b34411ac
(m,n)=(1,3) 的零候选 d=3、D=1；三个交错点0、1/2、1极值1,−1,1，唯一最佳误差1。 -/
theorem rational_zero_defect_example :
    rationalDefect 1 3 0 1=3 ∧ rationalEffectiveDegree 1 3 0 1=1 ∧
    IsBestRational 1 3 (shiftedRationalCheb 2) 0 ∧
    (∀ g, IsBestRational 1 3 (shiftedRationalCheb 2) g → g=0) ∧
    ‖shiftedRationalCheb 2‖=1 ∧
    shiftedRationalCheb 2 (⟨0,by norm_num⟩) = 1 ∧
    shiftedRationalCheb 2 (⟨1/2,by norm_num⟩) = -1 ∧
    shiftedRationalCheb 2 (⟨1,by norm_num⟩) = 1 := by
  have hpq : PositiveRationalPair 0 1 1 3 0 1 := ⟨by simp,by simp,by simp⟩
  have hz : rationalMap 0 1 hpq.2.2 = (0 : C(Icc (0:ℝ) 1,ℝ)) := by ext x; simp
  have halt : ResidualAlternation (rationalEffectiveDegree 1 3 0 1)
      (shiftedRationalCheb 2-rationalMap 0 1 hpq.2.2) := by
    rw [hz,sub_zero,rational_effective_degree_zero]
    exact shiftedRationalCheb_alt 2 (by norm_num) (by decide)
  have hh := rational_alternation_sufficient_unique (shiftedRationalCheb 2) 0 1 hpq (Or.inl ⟨rfl,rfl⟩) halt
  rw [hz] at hh
  refine ⟨by simp [rationalDefect],rational_effective_degree_zero _ _,hh.1,
    fun g hg => hh.2 g hg.1 (hg.2 _ hh.1.1),shiftedRationalCheb_norm 2,?_,?_,?_⟩
  all_goals rw [shiftedRationalCheb_apply]; norm_num [T_two, Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow]

theorem rationalPerturbationError_derivative (ε x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    HasDerivAt (fun y : ℝ => y-ε/(2+y)) (1+ε/(2+x)^2) x := by
  have h := (hasDerivAt_id x).sub ((hasDerivAt_const x ε).div ((hasDerivAt_id x).const_add 2)
    (by linarith [hx.1] : 2+x≠0))
  convert h using 1
  simp
  ring

/-- Math Workspace anchor: h-38abf29b92124661
r=x/(2+x), f=r+x，u=1,v=0 的新误差精确 x−ε/(2+x)，导数及 0<ε<1 时最大绝对值1−ε/3，严格小于1。 -/
theorem rational_perturbation_example (ε : ℝ) (hε : 0<ε) (hε1 : ε<1) :
    let p := (X:ℝ[X])
    let q := rationalOneOverTwoPlusX
    let P := X+Polynomial.C ε
    let r := rationalMap p q rationalTwoPlusX_pos
    let f := r+X.toContinuousMapOn (Icc (0:ℝ) 1)
    let g := rationalMap P q rationalTwoPlusX_pos
    PositiveRationalPair 0 1 1 1 p q ∧ PositiveRationalPair 0 1 1 1 P q ∧
    (∀ x : Icc (0:ℝ) 1, f x-g x=x.val-ε/(2+x.val)) ∧
    rationalError f r=1 ∧ rationalError f g=1-ε/3 ∧ rationalError f g<rationalError f r := by
  dsimp
  let p := (X:ℝ[X])
  let q := rationalOneOverTwoPlusX
  let P := X+Polynomial.C ε
  let r := rationalMap p q rationalTwoPlusX_pos
  let f := r+X.toContinuousMapOn (Icc (0:ℝ) 1)
  let g := rationalMap P q rationalTwoPlusX_pos
  have hq : q.natDegree=1 := by dsimp [q,rationalOneOverTwoPlusX]; rw [add_comm,natDegree_X_add_C]
  have hP : P.natDegree=1 := natDegree_X_add_C ε
  have hdiff (x : Icc (0:ℝ) 1) : f x-g x=x.val-ε/(2+x.val) := by
    dsimp [f,g,r,p,q,P,rationalOneOverTwoPlusX]
    simp [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    ring
  have hE : rationalError f r=1 := by
    rw [rationalError,show f-r=X.toContinuousMapOn (Icc (0:ℝ) 1) by dsimp [f]; abel]
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by norm_num)).mpr
      intro x
      rw [Real.norm_eq_abs]
      simp only [Polynomial.toContinuousMapOn_apply,Polynomial.toContinuousMap_apply,Polynomial.eval_X]
      rw [abs_of_nonneg x.property.1]
      exact x.property.2
    · have h := ContinuousMap.norm_coe_le_norm (X.toContinuousMapOn (Icc (0:ℝ) 1)) (⟨1,by norm_num⟩)
      simpa using h
  have hmon (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hxy : x≤y) :
      x-ε/(2+x)≤y-ε/(2+y) := by
    have hdiv := div_le_div_of_nonneg_left hε.le (by linarith [hx.1] : 0<2+x) (by linarith : 2+x≤2+y)
    linarith
  have heq : rationalError f g=1-ε/3 := by
    have hp : 0≤1-ε/3 := by linarith
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ hp).mpr
      intro x
      rw [Real.norm_eq_abs,ContinuousMap.sub_apply,hdiff,abs_le]
      have hl := hmon 0 x.val (by norm_num) x.property x.property.1
      have hu := hmon x.val 1 x.property (by norm_num) x.property.2
      norm_num at hl hu
      exact ⟨by linarith,by linarith⟩
    · have h := ContinuousMap.norm_coe_le_norm (f-g) (⟨1,by norm_num⟩ : Icc (0:ℝ) 1)
      rw [Real.norm_eq_abs,ContinuousMap.sub_apply,hdiff] at h
      change |1-ε/(2+1)|≤‖f-g‖ at h
      norm_num at h
      rw [abs_of_nonneg hp] at h
      exact h
  exact ⟨⟨by simp,hq.le,rationalTwoPlusX_pos⟩,⟨hP.le,hq.le,rationalTwoPlusX_pos⟩,
    hdiff,hE,heq,by rw [hE,heq]; linarith⟩

/-- Math Workspace anchor: h-119b6a7ca1b1ba81
实际 u=X,v=X+1 差分子 X²−1；扰动后分式及两个精确等价差值、|ε|<1/2 正分母。 -/
theorem rational_explicit_perturbation :
    ∃ u v : ℝ[X], u=X ∧ v=X+1 ∧ u.natDegree≤1 ∧ v.natDegree≤1 ∧
      u*(1+X)-v=X^2-1 ∧
      ∀ (ε : ℝ), |ε|<1/2 →
        (∀ x∈Icc (0:ℝ) 1, 0<(1+ε)*(1+x)) ∧
        ∀ x∈Icc (0:ℝ) 1,
        (1+Polynomial.C ε*u).eval x/((1+X)+Polynomial.C ε*v).eval x = (1+ε*x)/((1+ε)*(1+x)) ∧
        (1+Polynomial.C ε*u).eval x/((1+X)+Polynomial.C ε*v).eval x - 1/(1+x) =
          ε*(x^2-1)/((1+ε)*(1+x)^2) ∧
        (1+Polynomial.C ε*u).eval x/((1+X)+Polynomial.C ε*v).eval x - 1/(1+x) =
          ε*(x-1)/((1+ε)*(1+x)) := by
  refine ⟨X,X+1,rfl,rfl,by simp,?_,by ring,?_⟩
  · exact (natDegree_add_le _ _).trans (by simp)
  intro ε hε
  have hεp : 0<1+ε := by have h := (abs_lt.mp hε).1; linarith
  have hpos (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : 0<(1+ε)*(1+x) :=
    mul_pos hεp (by linarith [hx.1])
  refine ⟨hpos,?_⟩
  intro x hx
  have hx' : 1+x≠0 := by linarith [hx.1]
  have hp' := hεp.ne'
  have hd : (1:ℝ)+x+ε*(x+1)=(1+ε)*(1+x) := by ring
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,hd]
  refine ⟨trivial,?_,?_⟩ <;> field_simp <;> ring


/-- Math Workspace anchor: h-4c9be0462c057b16
实际最佳有理逼近达到下确界，包含零误差和端点分母趋零。 -/
theorem rational_best_attains_infimum {a b : ℝ} (hab : a<b) (m n : ℕ) (f : C(Icc a b,ℝ)) :
    ∃ r ∈ RationalClass a b m n, rationalError f r = Metric.infDist f (RationalClass a b m n) := by
  obtain ⟨r,hr⟩ := rational_best_exists hab m n f
  refine ⟨r,hr.1,le_antisymm ?_ ?_⟩
  · apply (Metric.le_infDist ⟨r,hr.1⟩).mpr
    intro g hg
    simpa only [dist_eq_norm] using hr.2 g hg
  · rw [rationalError,← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hr.1

def rationalCrossLinear (p q : ℝ[X]) : (ℝ[X] × ℝ[X]) →ₗ[ℝ] ℝ[X] where
  toFun w := w.1*q-w.2*p
  map_add' := by
    intro u v
    change (u.1+v.1)*q-(u.2+v.2)*p = _
    ring
  map_smul' := by
    intro c w
    change (c • w.1)*q-(c • w.2)*p = c • (w.1*q-w.2*p)
    simp [Polynomial.smul_eq_C_mul]
    ring

/-- Math Workspace anchor: h-37bff3934c34e8c7
真实线性差分子映射像恰为次数≤D 的空间，核为次数≤d 的同乘多项式。 -/
theorem rational_cross_image {m n : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree≤m) (hq : q.natDegree≤n) (hq0 : q≠0)
    (hred : ReducedRationalPair p q) :
    Set.image (rationalCrossLinear p q) {w | w.1.natDegree≤m ∧ w.2.natDegree≤n} =
      {h | h.natDegree≤rationalEffectiveDegree m n p q} := by
  ext h
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact rational_cross_degree hp hq hred hw.1 hw.2
  · intro hh
    obtain ⟨u,v,hu,hv,heq⟩ := rational_cross_surjective hp hq hq0 hred h hh
    exact ⟨(u,v),⟨hu,hv⟩,heq⟩

end
end MathLibrary.ApproximationTheory

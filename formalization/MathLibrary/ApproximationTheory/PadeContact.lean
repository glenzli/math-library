import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Polynomial

/-! # Padé approximation and contact
Actual polynomials, formal Taylor series, contact order as divisibility,
and actual rational functions. Algebraic arguments are independent of
analytic convergence. -/
namespace MathLibrary.ApproximationTheory
open Polynomial

open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

/-- Exact order of contact at zero in the actual formal power series ring. -/
def padeContact (d : ℕ) (f : PowerSeries K) : Prop :=
  (PowerSeries.X : PowerSeries K)^d ∣ f

/-- A normalized Padé pair, with genuine polynomial degree bounds,
normalization and formal Taylor contact. -/
structure PadePair (f : PowerSeries K) (m n : ℕ) (P Q : K[X]) : Prop where
  numerator_degree : P.natDegree≤m
  denominator_degree : Q.natDegree≤n
  normalized : Q.coeff 0=1
  contact : padeContact (m+n+1) ((Q:PowerSeries K)*f-(P:PowerSeries K))

theorem padeContact_iff_coeff (d : ℕ) (f : PowerSeries K) :
    padeContact d f ↔ ∀ k<d, PowerSeries.coeff k f=0 :=
  PowerSeries.X_pow_dvd_iff

theorem padeContact_mul_left {d : ℕ} {g : PowerSeries K} (h : padeContact d g)
    (f : PowerSeries K) : padeContact d (f*g) := by
  rcases h with ⟨a,ha⟩
  refine ⟨f*a,?_⟩
  rw [ha]
  ring

theorem padeContact_sub {d : ℕ} {g h : PowerSeries K}
    (hg : padeContact d g) (hh : padeContact d h) : padeContact d (g-h) :=
  dvd_sub hg hh

theorem pade_normalized_ne_zero {Q : K[X]} (h : Q.coeff 0=1) : Q≠0 := by
  intro he
  rw [he,Polynomial.coeff_zero] at h
  exact zero_ne_one h

/-- Normalization makes the true formal power-series denominator a unit.
The residual and actual quotient error have precisely the same contact. -/
theorem pade_quotient_contact (f : PowerSeries K) (P Q : K[X]) (hQ : Q.coeff 0=1) (d : ℕ) :
    padeContact d ((Q:PowerSeries K)*f-(P:PowerSeries K)) ↔
      padeContact d (f-(Q:PowerSeries K)⁻¹*(P:PowerSeries K)) := by
  have hq : PowerSeries.constantCoeff (Q:PowerSeries K)≠0 := by
    rw [Polynomial.constantCoeff_coe,hQ]
    exact one_ne_zero
  have hi := PowerSeries.mul_inv_cancel (Q:PowerSeries K) hq
  have he : (Q:PowerSeries K)*(f-(Q:PowerSeries K)⁻¹*(P:PowerSeries K))=
      (Q:PowerSeries K)*f-(P:PowerSeries K) := by
    rw [mul_sub,← mul_assoc,hi,one_mul]
  constructor
  · intro h
    have hh := padeContact_mul_left h ((Q:PowerSeries K)⁻¹)
    rw [← he,← mul_assoc,mul_comm _ (Q:PowerSeries K),hi,one_mul] at hh
    exact hh
  · intro h
    simpa only [he] using padeContact_mul_left h (Q:PowerSeries K)

private theorem polynomial_coeff_contact_zero (p : K[X]) (d : ℕ) (hp : p.natDegree<d)
    (h : padeContact d (p:PowerSeries K)) : p=0 := by
  ext k
  by_cases hk : k<d
  · simpa only [Polynomial.coeff_coe,Polynomial.coeff_zero] using (padeContact_iff_coeff d _).mp h k hk
  · rw [Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_le (Nat.le_of_not_gt hk))

/-- A genuine degree-bounded normalized denominator, indexed by the
n unknown coefficients of degrees 1,...,n. -/
def padeDenominator {n : ℕ} (q : Fin n → K) : K[X] :=
  1+∑ j : Fin n, Polynomial.C (q j)*Polynomial.X^(j.val+1)

private theorem padeDenominator_degree {n : ℕ} (q : Fin n → K) :
    (padeDenominator q).natDegree≤n := by
  unfold padeDenominator
  have h : (∑ j : Fin n,Polynomial.C (q j)*Polynomial.X^(j.val+1)).natDegree≤n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_pow]; omega)
  exact (Polynomial.natDegree_add_le_of_le (by simp : (1:K[X]).natDegree≤0) h).trans (by simp)

private theorem padeDenominator_normalized {n : ℕ} (q : Fin n → K) :
    (padeDenominator q).coeff 0=1 := by
  unfold padeDenominator
  rw [Polynomial.coeff_add,Polynomial.finset_sum_coeff]
  simp [Polynomial.coeff_X_pow]

private theorem padeDenominator_coeff {n : ℕ} (q : Fin n → K) (j : Fin n) :
    (padeDenominator q).coeff (j.val+1)=q j := by
  unfold padeDenominator
  rw [Polynomial.coeff_add,Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_one,show j.val+1≠0 by omega,if_false,zero_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hh : j.val+1≠i.val+1 := by
      intro he
      exact hij (Fin.ext (by omega))
    rw [if_neg hh,mul_zero]
  · simp

private theorem padeDenominator_reconstruct {n : ℕ} (Q : K[X]) (hd : Q.natDegree≤n)
    (hQ : Q.coeff 0=1) :
    padeDenominator (fun j : Fin n => Q.coeff (j.val+1))=Q := by
  unfold padeDenominator
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd),Finset.sum_range_succ']
  rw [Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (Q.coeff (j+1))*Polynomial.X^(j+1)) n]
  simp [hQ,add_comm]

/-- Taylor coefficient with the source convention for negative subscripts:
if the shift j exceeds k, the coefficient is zero. -/
def padeShiftCoeff (f : PowerSeries K) (k j : ℕ) : K :=
  if j≤k then PowerSeries.coeff (k-j) f else 0

private theorem padeDenominator_mul_coeff {n : ℕ} (f : PowerSeries K) (q : Fin n → K) (k : ℕ) :
    PowerSeries.coeff k ((padeDenominator q:PowerSeries K)*f)=
      PowerSeries.coeff k f+∑ j : Fin n,padeShiftCoeff f k (j.val+1)*q j := by
  unfold padeDenominator
  change PowerSeries.coeff k (Polynomial.coeToPowerSeries.ringHom
    (1+∑ j : Fin n,Polynomial.C (q j)*Polynomial.X^(j.val+1))*f)=_
  simp only [map_add,map_one,map_sum,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C,Polynomial.coe_X,add_mul,one_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  unfold padeShiftCoeff
  ring

/-- The actual square coefficient matrix from (11.2). Row l and column j
correspond to one-based indices l+1 and j+1. -/
def padeMatrix (f : PowerSeries K) (m n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun l j => padeShiftCoeff f (m+l.val+1) (j.val+1)

def padeRHS (f : PowerSeries K) (m n : ℕ) : Fin n → K :=
  fun l => -PowerSeries.coeff (m+l.val+1) f

theorem pade_numerator_eq {f : PowerSeries K} {m n : ℕ} {P Q : K[X]}
    (h : PadePair f m n P Q) :
    P=PowerSeries.trunc (m+1) ((Q:PowerSeries K)*f) := by
  ext k
  rw [PowerSeries.coeff_trunc]
  by_cases hk : k<m+1
  · rw [if_pos hk]
    have hh := (padeContact_iff_coeff _ _).mp h.contact k (by omega)
    rw [map_sub,Polynomial.coeff_coe,sub_eq_zero] at hh
    exact hh.symm
  · rw [if_neg hk]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have hp := h.numerator_degree; omega)

/-- Math Workspace anchor: h-90cd5fb8c15742ae
Normalized Padé existence is exactly the actual coefficient system;
the numerator is the true truncated product. -/
theorem padePair_iff_system (f : PowerSeries K) (m n : ℕ) :
    (∃ P Q : K[X], PadePair f m n P Q) ↔
      ∃ q : Fin n → K,(padeMatrix f m n).mulVec q=padeRHS f m n := by
  constructor
  · rintro ⟨P,Q,h⟩
    let q : Fin n → K := fun j => Q.coeff (j.val+1)
    refine ⟨q,?_⟩
    funext l
    have hh := (padeContact_iff_coeff _ _).mp h.contact (m+l.val+1) (by omega)
    rw [map_sub,Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by have hp := h.numerator_degree; omega),sub_zero] at hh
    rw [← padeDenominator_reconstruct Q h.denominator_degree h.normalized,padeDenominator_mul_coeff] at hh
    change ∑ j,padeShiftCoeff f (m+l.val+1) (j.val+1)*q j= -PowerSeries.coeff (m+l.val+1) f
    exact eq_neg_of_add_eq_zero_right hh
  · rintro ⟨q,hq⟩
    let Q := padeDenominator q
    let P := PowerSeries.trunc (m+1) ((Q:PowerSeries K)*f)
    refine ⟨P,Q,⟨Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _),
      padeDenominator_degree q,padeDenominator_normalized q,?_⟩⟩
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    rw [map_sub,Polynomial.coeff_coe]
    unfold P
    rw [PowerSeries.coeff_trunc]
    by_cases hkm : k<m+1
    · rw [if_pos hkm,sub_self]
    · rw [if_neg hkm,sub_zero]
      let l : Fin n := ⟨k-(m+1),by omega⟩
      have hl : m+l.val+1=k := by dsimp [l]; omega
      have he := congrArg (fun r : Fin n → K => r l) hq
      change ∑ j,padeShiftCoeff f (m+l.val+1) (j.val+1)*q j= -PowerSeries.coeff (m+l.val+1) f at he
      rw [hl] at he
      unfold Q
      rw [padeDenominator_mul_coeff,he,add_neg_cancel]

theorem padePair_invertible_unique (f : PowerSeries K) (m n : ℕ)
    (hA : IsUnit (padeMatrix f m n)) :
    ∃! pq : K[X] × K[X],PadePair f m n pq.1 pq.2 := by
  obtain ⟨q,hq⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hA (padeRHS f m n)
  obtain ⟨P,Q,h⟩ := (padePair_iff_system f m n).mpr ⟨q,hq⟩
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr hA
  have hsys (P Q : K[X]) (hpq : PadePair f m n P Q) :
      (padeMatrix f m n).mulVec (fun j => Q.coeff (j.val+1))=padeRHS f m n := by
    funext l
    have hh := (padeContact_iff_coeff _ _).mp hpq.contact (m+l.val+1) (by omega)
    rw [map_sub,Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by have hp := hpq.numerator_degree; omega),sub_zero,
      ← padeDenominator_reconstruct Q hpq.denominator_degree hpq.normalized,padeDenominator_mul_coeff] at hh
    exact eq_neg_of_add_eq_zero_right hh
  refine ⟨(P,Q),h,?_⟩
  rintro ⟨P',Q'⟩ h'
  change PadePair f m n P' Q' at h'
  have heq := inj ((hsys P Q h).trans (hsys P' Q' h').symm)
  have hQ : Q=Q' := by
    rw [← padeDenominator_reconstruct Q h.denominator_degree h.normalized,
      ← padeDenominator_reconstruct Q' h'.denominator_degree h'.normalized,heq]
  have hP : P=P' := by rw [pade_numerator_eq h,pade_numerator_eq h',hQ]
  exact Prod.ext hP.symm hQ.symm

/-- Math Workspace anchor: h-05ceb76e48a5cde0
The genuine rational function is unique even with defective pairs. -/
theorem pade_rational_unique {f : PowerSeries K} {m n : ℕ} {P₁ Q₁ P₂ Q₂ : K[X]}
    (h₁ : PadePair f m n P₁ Q₁) (h₂ : PadePair f m n P₂ Q₂) :
    P₁*Q₂=P₂*Q₁ ∧ RatFunc.mk P₁ Q₁=RatFunc.mk P₂ Q₂ := by
  have hh := padeContact_sub (padeContact_mul_left h₂.contact (Q₁:PowerSeries K))
    (padeContact_mul_left h₁.contact (Q₂:PowerSeries K))
  have he : (Q₁:PowerSeries K)*((Q₂:PowerSeries K)*f-(P₂:PowerSeries K))-
      (Q₂:PowerSeries K)*((Q₁:PowerSeries K)*f-(P₁:PowerSeries K))=
      ((P₁*Q₂-P₂*Q₁:K[X]):PowerSeries K) := by push_cast; ring
  rw [he] at hh
  have hd : (P₁*Q₂-P₂*Q₁).natDegree<m+n+1 := by
    have h1 : (P₁*Q₂).natDegree≤m+n := natDegree_mul_le.trans (Nat.add_le_add h₁.numerator_degree h₂.denominator_degree)
    have h2 : (P₂*Q₁).natDegree≤m+n := natDegree_mul_le.trans (Nat.add_le_add h₂.numerator_degree h₁.denominator_degree)
    exact Nat.lt_succ_of_le ((natDegree_sub_le_of_le h1 h2).trans (by simp))
  have hcross := sub_eq_zero.mp (polynomial_coeff_contact_zero _ _ hd hh)
  refine ⟨hcross,?_⟩
  rw [RatFunc.mk_eq_div,RatFunc.mk_eq_div]
  apply (div_eq_div_iff (RatFunc.algebraMap_ne_zero (pade_normalized_ne_zero h₁.normalized))
      (RatFunc.algebraMap_ne_zero (pade_normalized_ne_zero h₂.normalized))).mpr
  exact_mod_cast congrArg (algebraMap K[X] (RatFunc K)) hcross


/-- The actual quotient error power series, defined because the normalized
denominator is a unit. -/
def padeError (f : PowerSeries K) (P Q : K[X]) : PowerSeries K :=
  f-(Q:PowerSeries K)⁻¹*(P:PowerSeries K)

theorem padeError_coeff_eq {f : PowerSeries K} {P Q : K[X]} (d : ℕ)
    (hQ : Q.coeff 0=1) (h : padeContact d ((Q:PowerSeries K)*f-(P:PowerSeries K))) :
    PowerSeries.coeff d (padeError f P Q)=PowerSeries.coeff d ((Q:PowerSeries K)*f-(P:PowerSeries K)) := by
  have hq : PowerSeries.constantCoeff (Q:PowerSeries K)≠0 := by
    rw [Polynomial.constantCoeff_coe,hQ]
    exact one_ne_zero
  have hi := PowerSeries.inv_mul_cancel (Q:PowerSeries K) hq
  have he : padeError f P Q=(Q:PowerSeries K)⁻¹*((Q:PowerSeries K)*f-(P:PowerSeries K)) := by
    unfold padeError
    rw [mul_sub,← mul_assoc,hi,one_mul]
  obtain ⟨a,ha⟩ := h
  rw [he,ha,show (Q:PowerSeries K)⁻¹*(PowerSeries.X^d*a)=
      PowerSeries.X^d*((Q:PowerSeries K)⁻¹*a) by ring,
    PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow_mul',
    if_pos le_rfl,Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
    PowerSeries.constantCoeff_inv,Polynomial.constantCoeff_coe,hQ,inv_one,one_mul]
  simp

private theorem padeError_order {f : PowerSeries K} {P Q : K[X]} (d : ℕ)
    (hQ : Q.coeff 0=1) (h : padeContact d ((Q:PowerSeries K)*f-(P:PowerSeries K))) :
    padeContact d (padeError f P Q) := (pade_quotient_contact _ _ _ hQ d).mp h

/-- The n=0 boundary is actual Taylor truncation with denominator 1. -/
theorem pade_taylor_boundary (f : PowerSeries K) (m : ℕ) (P Q : K[X]) :
    PadePair f m 0 P Q ↔ Q=1 ∧ P=PowerSeries.trunc (m+1) f := by
  constructor
  · intro h
    have hq : Q=1 := by
      ext k
      by_cases hk : k=0
      · subst k
        simpa using h.normalized
      · have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (p:=Q) (n:=k)
          (by have hp := h.denominator_degree; omega)
        simp [Polynomial.coeff_one,hk,hz]
    refine ⟨hq,?_⟩
    simpa [hq] using pade_numerator_eq h
  · rintro ⟨rfl,rfl⟩
    refine ⟨Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _),by simp,by simp,?_⟩
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    simp only [Nat.add_zero] at hk
    simp [PowerSeries.coeff_trunc,hk]

/-- The actual formal logarithm Taylor series at one. Its zeroth
coefficient is zero because the field inverse at zero is zero. -/
def logOnePlusSeries : PowerSeries ℂ :=
  PowerSeries.mk fun k => (-1:ℂ)^(k+1)/(k:ℂ)

private theorem logOnePlus_coeff (k : ℕ) : PowerSeries.coeff k logOnePlusSeries=(-1:ℂ)^(k+1)/(k:ℂ) :=
  PowerSeries.coeff_mk _ _

/-- The actual formal Taylor series of cosh, obtained by the actual
even part of the exponential power series. -/
def coshSeries : PowerSeries ℂ :=
  PowerSeries.C (1/2:ℂ)*(PowerSeries.exp ℂ+PowerSeries.rescale (-1) (PowerSeries.exp ℂ))

private theorem coshSeries_coeff (k : ℕ) :
    PowerSeries.coeff k coshSeries=(1/2:ℂ)*
      (algebraMap ℚ ℂ (1/k.factorial:ℚ)+(-1:ℂ)^k*algebraMap ℚ ℂ (1/k.factorial:ℚ)) := by
  simp [coshSeries,PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale]

private theorem coeff_one_sub_linear_mul (f : PowerSeries ℂ) (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (((1-Polynomial.C a*Polynomial.X:ℂ[X]):PowerSeries ℂ)*f)=
      PowerSeries.coeff k f-a*padeShiftCoeff f k 1 := by
  simp only [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
    sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul]
  rw [← pow_one (PowerSeries.X:PowerSeries ℂ),PowerSeries.coeff_X_pow_mul']
  rfl

private theorem coeff_one_sub_quadratic_mul (f : PowerSeries ℂ) (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (((1-Polynomial.C a*Polynomial.X^2:ℂ[X]):PowerSeries ℂ)*f)=
      PowerSeries.coeff k f-a*padeShiftCoeff f k 2 := by
  simp only [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
    Polynomial.coe_pow,sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul]
  rw [PowerSeries.coeff_X_pow_mul']
  rfl

private theorem coeff_one_add_linear_mul (f : PowerSeries ℂ) (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (((1+Polynomial.C a*Polynomial.X:ℂ[X]):PowerSeries ℂ)*f)=
      PowerSeries.coeff k f+a*padeShiftCoeff f k 1 := by
  simp only [Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
    add_mul,one_mul,map_add,mul_assoc,PowerSeries.coeff_C_mul]
  rw [← pow_one (PowerSeries.X:PowerSeries ℂ),PowerSeries.coeff_X_pow_mul']
  rfl

private theorem pade_linear_degree (a : ℂ) :
    (1-Polynomial.C a*Polynomial.X).natDegree≤1 := by
  exact (natDegree_sub_le_of_le (by simp : (1:ℂ[X]).natDegree≤0)
    ((natDegree_C_mul_le _ _).trans_eq natDegree_X)).trans (by decide)

private theorem pade_linear_add_degree (a : ℂ) :
    (1+Polynomial.C a*Polynomial.X).natDegree≤1 := by
  exact (natDegree_add_le_of_le (by simp : (1:ℂ[X]).natDegree≤0)
    ((natDegree_C_mul_le _ _).trans_eq natDegree_X)).trans (by decide)

private theorem pade_quadratic_degree (a : ℂ) :
    (1-Polynomial.C a*Polynomial.X^2).natDegree≤2 := by
  exact (natDegree_sub_le_of_le (by simp : (1:ℂ[X]).natDegree≤0)
    ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow 2))).trans (by decide)

private theorem pade_quadratic_add_degree (a : ℂ) :
    (1+Polynomial.C a*Polynomial.X^2).natDegree≤2 := by
  exact (natDegree_add_le_of_le (by simp : (1:ℂ[X]).natDegree≤0)
    ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow 2))).trans (by decide)

/-- Math Workspace anchor: h-145f80e6c934095a
Actual exponential [1/1] pair and exact first nonzero error coefficient. -/
theorem exp_pade_11 :
    let P : ℂ[X] := 1+Polynomial.C (1/2:ℂ)*Polynomial.X
    let Q : ℂ[X] := 1-Polynomial.C (1/2:ℂ)*Polynomial.X
    PadePair (PowerSeries.exp ℂ) 1 1 P Q ∧
      padeContact 3 (padeError (PowerSeries.exp ℂ) P Q) ∧
      PowerSeries.coeff 3 (padeError (PowerSeries.exp ℂ) P Q)= -1/12 := by
  dsimp only
  let P : ℂ[X] := 1+Polynomial.C (1/2:ℂ)*Polynomial.X
  let Q : ℂ[X] := 1-Polynomial.C (1/2:ℂ)*Polynomial.X
  have hQ : Q.coeff 0=1 := by simp [Q]
  have hh : padeContact 3 ((Q:PowerSeries ℂ)*PowerSeries.exp ℂ-(P:PowerSeries ℂ)) := by
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    rw [map_sub,Polynomial.coeff_coe]
    unfold Q
    rw [coeff_one_sub_linear_mul]
    interval_cases k <;> norm_num [P,padeShiftCoeff,PowerSeries.coeff_exp,Nat.factorial,
      Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_one]
  refine ⟨⟨pade_linear_add_degree _,pade_linear_degree _,hQ,hh⟩,
    padeError_order _ hQ hh,?_⟩
  rw [padeError_coeff_eq _ hQ hh,map_sub,Polynomial.coeff_coe]
  unfold Q
  rw [coeff_one_sub_linear_mul]
  norm_num [P,padeShiftCoeff,PowerSeries.coeff_exp,Nat.factorial,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_one]

/-- Math Workspace anchor: h-01cd0f5690cfb907
Actual exponential [2/1] pair and first error term. -/
theorem exp_pade_21 :
    let P : ℂ[X] := 1+Polynomial.C (2/3:ℂ)*Polynomial.X+Polynomial.C (1/6:ℂ)*Polynomial.X^2
    let Q : ℂ[X] := 1-Polynomial.C (1/3:ℂ)*Polynomial.X
    PadePair (PowerSeries.exp ℂ) 2 1 P Q ∧
      padeContact 4 (padeError (PowerSeries.exp ℂ) P Q) ∧
      PowerSeries.coeff 4 (padeError (PowerSeries.exp ℂ) P Q)= -1/72 := by
  dsimp only
  let P : ℂ[X] := 1+Polynomial.C (2/3:ℂ)*Polynomial.X+Polynomial.C (1/6:ℂ)*Polynomial.X^2
  let Q : ℂ[X] := 1-Polynomial.C (1/3:ℂ)*Polynomial.X
  have hQ : Q.coeff 0=1 := by simp [Q]
  have hP : P.natDegree≤2 := by
    unfold P
    exact (natDegree_add_le_of_le (pade_linear_add_degree _)
      ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow 2))).trans (by decide)
  have hh : padeContact 4 ((Q:PowerSeries ℂ)*PowerSeries.exp ℂ-(P:PowerSeries ℂ)) := by
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    rw [map_sub,Polynomial.coeff_coe]
    unfold Q
    rw [coeff_one_sub_linear_mul]
    interval_cases k <;> norm_num [P,padeShiftCoeff,PowerSeries.coeff_exp,Nat.factorial,
      Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_X_pow,Polynomial.coeff_one]
  refine ⟨⟨hP,pade_linear_degree _,hQ,hh⟩,padeError_order _ hQ hh,?_⟩
  rw [padeError_coeff_eq _ hQ hh,map_sub,Polynomial.coeff_coe]
  unfold Q
  rw [coeff_one_sub_linear_mul]
  norm_num [P,padeShiftCoeff,PowerSeries.coeff_exp,Nat.factorial,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_X_pow,Polynomial.coeff_one]

/-- Math Workspace anchor: h-f0b67aacf5bb9b39
Actual log(1+z) [1/1] pair, third coefficient 1/4 for the fraction
versus 1/3 for the target, and the exact first error 1/12. -/
theorem log_pade_11 :
    let P : ℂ[X] := Polynomial.X
    let Q : ℂ[X] := 1+Polynomial.C (1/2:ℂ)*Polynomial.X
    PadePair logOnePlusSeries 1 1 P Q ∧
      padeContact 3 (padeError logOnePlusSeries P Q) ∧
      PowerSeries.coeff 3 (padeError logOnePlusSeries P Q)=1/12 ∧
      PowerSeries.coeff 3 ((Q:PowerSeries ℂ)⁻¹*(P:PowerSeries ℂ))=1/4 := by
  dsimp only
  let P : ℂ[X] := Polynomial.X
  let Q : ℂ[X] := 1+Polynomial.C (1/2:ℂ)*Polynomial.X
  have hQ : Q.coeff 0=1 := by simp [Q]
  have hh : padeContact 3 ((Q:PowerSeries ℂ)*logOnePlusSeries-(P:PowerSeries ℂ)) := by
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    rw [map_sub,Polynomial.coeff_coe]
    unfold Q
    rw [coeff_one_add_linear_mul]
    interval_cases k <;> norm_num [P,padeShiftCoeff,logOnePlus_coeff,Polynomial.coeff_X]
  have he : PowerSeries.coeff 3 (padeError logOnePlusSeries P Q)=1/12 := by
    rw [padeError_coeff_eq _ hQ hh,map_sub,Polynomial.coeff_coe]
    unfold Q
    rw [coeff_one_add_linear_mul]
    norm_num [P,padeShiftCoeff,logOnePlus_coeff,Polynomial.coeff_X]
  refine ⟨⟨by simp,pade_linear_add_degree _,hQ,hh⟩,padeError_order _ hQ hh,he,?_⟩
  unfold padeError at he
  rw [map_sub,logOnePlus_coeff] at he
  norm_num at he
  linear_combination -he


/-- Math Workspace anchor: h-3849ca426db5c5f1
Defective normalization is genuine: the cubic target has no [2/1]
pair, but an unnormalized contact-four pair can be divided by X only
at the cost of dropping contact to three. -/
theorem pade_defective_cubic :
    let f : PowerSeries ℂ := 1+PowerSeries.X^3
    (¬ ∃ P Q : ℂ[X],PadePair f 2 1 P Q) ∧
      padeContact 4 (PowerSeries.X*f-PowerSeries.X) ∧
      ¬ padeContact 4 (f-1) := by
  dsimp only
  constructor
  · rintro ⟨P,Q,h⟩
    have he := (padeContact_iff_coeff _ _).mp h.contact 3 (by decide)
    rw [map_sub,Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by have hp := h.numerator_degree; omega),
      sub_zero,mul_add,mul_one,map_add,mul_comm (Q:PowerSeries ℂ) (PowerSeries.X^3),
      PowerSeries.coeff_X_pow_mul',if_pos (by decide : 3≤3),Nat.sub_self,
      Polynomial.coeff_coe,Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by have hp := h.denominator_degree; omega),
      h.normalized,zero_add] at he
    exact one_ne_zero he
  constructor
  · refine ⟨1,?_⟩
    ring
  · intro h
    have he := (padeContact_iff_coeff _ _).mp h 3 (by decide)
    simp at he

/-- Actual Taylor series of (1+z)/(1-z), as a quotient in K⟦X⟧. -/
def padeGeometric : PowerSeries ℂ :=
  ((1-PowerSeries.X):PowerSeries ℂ)⁻¹*(1+PowerSeries.X)

private theorem padeGeometric_mul : (1-PowerSeries.X)*padeGeometric=1+PowerSeries.X := by
  unfold padeGeometric
  rw [← mul_assoc,PowerSeries.mul_inv_cancel _ (by simp),one_mul]

private theorem one_sub_X_ne_zero : (1-Polynomial.X:ℂ[X])≠0 := by
  intro h
  have he := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp at he

private theorem padeGeometric_pair (t : ℂ) :
    PadePair padeGeometric 2 2
      ((1+Polynomial.X)*(1+Polynomial.C t*Polynomial.X))
      ((1-Polynomial.X)*(1+Polynomial.C t*Polynomial.X)) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add ?_ (pade_linear_add_degree t)),
    natDegree_mul_le.trans (Nat.add_le_add ?_ (pade_linear_add_degree t)),?_,?_⟩
  · simpa using pade_linear_add_degree 1
  · simpa using pade_linear_degree 1
  · simp
  · refine ⟨0,?_⟩
    push_cast
    rw [mul_comm (1-PowerSeries.X) _,mul_assoc,padeGeometric_mul]
    ring

/-- Math Workspace anchor: h-b6cdda39fbdf0c52
Exhaustive normalized pair classification, not merely examples of
defective representations. The equality of genuine fractions is preserved. -/
theorem pade_geometric_all_pairs (P Q : ℂ[X]) :
    PadePair padeGeometric 2 2 P Q ↔ ∃ t : ℂ,
      P=(1+Polynomial.X)*(1+Polynomial.C t*Polynomial.X) ∧
      Q=(1-Polynomial.X)*(1+Polynomial.C t*Polynomial.X) := by
  constructor
  · intro h
    have h0 : PadePair padeGeometric 2 2 (1+Polynomial.X) (1-Polynomial.X) := by
      simpa using padeGeometric_pair 0
    have hc := (pade_rational_unique h h0).1
    have hroot : Q.IsRoot 1 := by
      have he := congrArg (fun p : ℂ[X] => p.eval 1) hc
      simp only [eval_mul,eval_add,eval_sub,eval_one,eval_X,sub_self,mul_zero] at he
      unfold Polynomial.IsRoot
      linear_combination -he/2
    obtain ⟨R,hR⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    rw [map_one] at hR
    let S := -R
    have hqs : Q=(1-Polynomial.X)*S := by rw [hR]; unfold S; ring
    have hs : S≠0 := by
      intro hz
      exact pade_normalized_ne_zero h.normalized (by rw [hqs,hz,mul_zero])
    have hdq := h.denominator_degree
    rw [hqs,natDegree_mul one_sub_X_ne_zero hs,
      show (1-Polynomial.X:ℂ[X]).natDegree=1 by
        apply le_antisymm
        · simpa using pade_linear_degree 1
        · exact Polynomial.le_natDegree_of_ne_zero (by norm_num [Polynomial.coeff_sub,Polynomial.coeff_one] : (1-Polynomial.X:ℂ[X]).coeff 1≠0)] at hdq
    have hd : S.natDegree≤1 := by omega
    have hn : S.coeff 0=1 := by
      have he := h.normalized
      rw [hqs,Polynomial.coeff_zero_eq_eval_zero,eval_mul,eval_sub,eval_one,eval_X,sub_zero,one_mul] at he
      simpa only [Polynomial.coeff_zero_eq_eval_zero] using he
    have hS : S=1+Polynomial.C (S.coeff 1)*Polynomial.X := by
      rw [← padeDenominator_reconstruct S hd hn]
      simp [padeDenominator,Polynomial.coeff_one]
    have hps : P=(1+Polynomial.X)*S := by
      apply mul_right_cancel₀ one_sub_X_ne_zero
      rw [hc,hqs]
      ring
    exact ⟨S.coeff 1,hps.trans (congrArg ((1+Polynomial.X)*·) hS),hqs.trans (congrArg ((1-Polynomial.X)*·) hS)⟩
  · rintro ⟨t,rfl,rfl⟩
    exact padeGeometric_pair t

theorem pade_geometric_rational (P Q : ℂ[X]) (h : PadePair padeGeometric 2 2 P Q) :
    RatFunc.mk P Q=RatFunc.mk (1+Polynomial.X) (1-Polynomial.X) := by
  exact (pade_rational_unique h (by simpa using padeGeometric_pair 0)).2

/-- Negating the variable of a polynomial agrees with rescaling its
actual formal series. -/
private theorem pade_comp_neg_X_coe (p : K[X]) :
    ((p.comp (-Polynomial.X):K[X]):PowerSeries K)=PowerSeries.rescale (-1) (p:PowerSeries K) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
    push_cast
    rw [map_mul,map_pow,PowerSeries.rescale_neg_one_X]
    congr 1
    ext k
    by_cases hk : k=0
    · subst k; simp
    · simp [PowerSeries.coeff_rescale,PowerSeries.coeff_C,hk]

/-- A genuinely even series forces its rational Padé approximant to
be even wherever evaluated without a pole, by polynomial identity. -/
theorem pade_even {f : PowerSeries K} {m n : ℕ} {P Q : K[X]}
    (hf : PowerSeries.rescale (-1) f=f) (h : PadePair f m n P Q) :
    P*(Q.comp (-Polynomial.X))=(P.comp (-Polynomial.X))*Q ∧
    ∀ z : K, Q.eval z≠0 → Q.eval (-z)≠0 →
      P.eval (-z)/Q.eval (-z)=P.eval z/Q.eval z := by
  have hc : PadePair f m n (P.comp (-Polynomial.X)) (Q.comp (-Polynomial.X)) := by
    refine ⟨natDegree_comp_le.trans (by simpa using h.numerator_degree),
      natDegree_comp_le.trans (by simpa using h.denominator_degree),?_,?_⟩
    · rw [Polynomial.coeff_zero_eq_eval_zero,eval_comp,eval_neg,eval_X,neg_zero,← Polynomial.coeff_zero_eq_eval_zero,h.normalized]
    · apply (padeContact_iff_coeff _ _).mpr
      intro k hk
      rw [pade_comp_neg_X_coe,pade_comp_neg_X_coe,← hf,← map_mul,← map_sub,
        PowerSeries.coeff_rescale,(padeContact_iff_coeff _ _).mp h.contact k hk,mul_zero]
  have he := (pade_rational_unique h hc).1
  refine ⟨he,?_⟩
  intro z hz hn
  have hx := congrArg (fun p : K[X] => p.eval z) he
  simp only [eval_mul,eval_comp,eval_neg,eval_X] at hx
  exact (div_eq_div_iff hn hz).mpr hx.symm

/-- Math Workspace anchor: h-994d42fd72ba812f
cosh [2/2], with actual even Taylor series and first error term. -/
theorem cosh_pade_22 :
    let P : ℂ[X] := 1+Polynomial.C (5/12:ℂ)*Polynomial.X^2
    let Q : ℂ[X] := 1-Polynomial.C (1/12:ℂ)*Polynomial.X^2
    PadePair coshSeries 2 2 P Q ∧
      padeContact 6 (padeError coshSeries P Q) ∧
      PowerSeries.coeff 6 (padeError coshSeries P Q)= -1/480 := by
  dsimp only
  let P : ℂ[X] := 1+Polynomial.C (5/12:ℂ)*Polynomial.X^2
  let Q : ℂ[X] := 1-Polynomial.C (1/12:ℂ)*Polynomial.X^2
  have hQ : Q.coeff 0=1 := by simp [Q]
  have hh : padeContact 6 ((Q:PowerSeries ℂ)*coshSeries-(P:PowerSeries ℂ)) := by
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    rw [map_sub,Polynomial.coeff_coe]
    unfold Q
    rw [coeff_one_sub_quadratic_mul]
    interval_cases k <;> norm_num [P,padeShiftCoeff,coshSeries_coeff,Nat.factorial,
      Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one]
  have h5 : padeContact 5 ((Q:PowerSeries ℂ)*coshSeries-(P:PowerSeries ℂ)) :=
    (padeContact_iff_coeff _ _).mpr (fun k hk => (padeContact_iff_coeff _ _).mp hh k (by omega))
  refine ⟨⟨pade_quadratic_add_degree _,pade_quadratic_degree _,hQ,h5⟩,padeError_order _ hQ hh,?_⟩
  rw [padeError_coeff_eq _ hQ hh,map_sub,Polynomial.coeff_coe]
  unfold Q
  rw [coeff_one_sub_quadratic_mul]
  norm_num [P,padeShiftCoeff,coshSeries_coeff,Nat.factorial,
    Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one]


open Filter Asymptotics
open scoped Topology NNReal ENNReal

/-- The actual analytic Taylor expansion of a complex-valued function
at zero, represented by a genuine formal power series. -/
def ComplexTaylor (F : ℂ → ℂ) (f : PowerSeries ℂ) : Prop :=
  HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k f)) 0

/-- Vanishing of the first d Taylor coefficients is exactly the analytic
big-O contact estimate, at the actual complex neighborhood filter. -/
theorem complexTaylor_contact_iff {F : ℂ → ℂ} {f : PowerSeries ℂ}
    (hF : ComplexTaylor F f) (d : ℕ) :
    padeContact d f ↔ F =O[𝓝 0] (fun z : ℂ => ‖z‖^d) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k f)
  have h : HasFPowerSeriesAt F p 0 := hF
  constructor
  · intro hc
    have hh := h.isBigO_sub_partialSum_pow d
    have hs : ∀ z : ℂ, p.partialSum d z=0 := by
      intro z
      apply Finset.sum_eq_zero
      intro k hk
      have he := (padeContact_iff_coeff _ _).mp hc k (Finset.mem_range.mp hk)
      simp [p,he]
    simpa only [zero_add,hs,sub_zero] using hh
  · intro hc
    apply (padeContact_iff_coeff _ _).mpr
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hsmall : F =O[𝓝 0] (fun z : ℂ => ‖z‖^(k+1)) := by
        apply hc.trans
        apply IsBigO.of_bound'
        have hn : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖≤1 :=
          Filter.Eventually.mono (Metric.ball_mem_nhds (0:ℂ) zero_lt_one) (fun z hz => by
            simpa [dist_zero_right] using (Metric.mem_ball.mp hz).le)
        filter_upwards [hn] with z hz
        simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_of_le_one (norm_nonneg _) hz (by omega)
      have hs : p.partialSum (k+1) = fun z => p k (fun _ => z) := by
        funext z
        apply Finset.sum_eq_single k
        · intro j hj hne
          have hlt := (Finset.mem_range.mp hj)
          have he := ih j (by omega) (by omega)
          simp [p,he]
        · intro hn
          exact False.elim (hn (Finset.mem_range.mpr (by omega)))
      have he := h.isBigO_sub_partialSum_pow (k+1)
      simp only [zero_add,hs] at he
      have hh : (fun z : ℂ => p k (fun _ => z)) =O[𝓝 0] (fun z : ℂ => ‖z‖^(k+1)) :=
        (hsmall.sub he).congr_left (fun z => by ring)
      have hz := hh.continuousMultilinearMap_apply_eq_zero (1:ℂ)
      simpa [p,FormalMultilinearSeries.ofScalars_apply_eq] using hz

private theorem complexTaylor_polynomial (P : ℂ[X]) : ComplexTaylor P.eval (P:PowerSeries ℂ) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k (P:PowerSeries ℂ))
  have hp : HasFiniteFPowerSeriesOnBall P.eval p 0 (P.natDegree+1) 1 := by
    refine HasFiniteFPowerSeriesOnBall.mk' ?_ (by norm_num) ?_
    · intro k hk
      apply FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro z _
      simp only [p,FormalMultilinearSeries.ofScalars_apply_eq,Polynomial.coeff_coe,smul_eq_mul,zero_add]
      conv_rhs => rw [P.as_sum_range_C_mul_X_pow,Polynomial.eval_finset_sum]
      simp
  exact hp.toHasFPowerSeriesOnBall.hasFPowerSeriesAt

private theorem complexTaylor_trunc_remainder {F : ℂ → ℂ} {f : PowerSeries ℂ}
    (hF : ComplexTaylor F f) (d : ℕ) :
    (fun z => F z-(PowerSeries.trunc d f).eval z) =O[𝓝 0] (fun z : ℂ => ‖z‖^d) := by
  have h := (show HasFPowerSeriesAt F _ 0 from hF).isBigO_sub_partialSum_pow d
  convert h using 1 with z
  simp [FormalMultilinearSeries.partialSum,
    PowerSeries.trunc_apply,Nat.Ico_zero_eq_range,Polynomial.eval_finset_sum,Polynomial.eval_monomial,smul_eq_mul,mul_comm]

/-- The original analytic residual condition, with no substitute finite
coefficient model, is equivalent to formal Taylor contact. -/
theorem pade_analytic_residual_iff {F : ℂ → ℂ} {f : PowerSeries ℂ}
    (hF : ComplexTaylor F f) (P Q : ℂ[X]) (d : ℕ) :
    padeContact d ((Q:PowerSeries ℂ)*f-(P:PowerSeries ℂ)) ↔
      (fun z => Q.eval z*F z-P.eval z) =O[𝓝 0] (fun z : ℂ => ‖z‖^d) := by
  let T := PowerSeries.trunc d f
  let R := Q*T-P
  have ht : padeContact d (f-(T:PowerSeries ℂ)) := by
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    simp [T,PowerSeries.coeff_trunc,hk]
  have hmul := padeContact_mul_left ht (Q:PowerSeries ℂ)
  have he : ((Q:PowerSeries ℂ)*f-(P:PowerSeries ℂ))-(R:PowerSeries ℂ)=
      (Q:PowerSeries ℂ)*(f-(T:PowerSeries ℂ)) := by unfold R; push_cast; ring
  rw [← he] at hmul
  have hformal : padeContact d ((Q:PowerSeries ℂ)*f-(P:PowerSeries ℂ)) ↔ padeContact d (R:PowerSeries ℂ) := by
    constructor
    · intro h
      convert padeContact_sub h hmul using 1
      ring
    · intro h
      have hh : padeContact d (((Q:PowerSeries ℂ)*f-(P:PowerSeries ℂ))-(R:PowerSeries ℂ)+(R:PowerSeries ℂ)) :=
        dvd_add hmul h
      simpa using hh
  have hQ : Q.eval =O[𝓝 0] (fun _ : ℂ => (1:ℝ)) := (Q.continuous.continuousAt.tendsto).isBigO_one ℝ
  have hrem := hQ.mul (complexTaylor_trunc_remainder hF d)
  have hdiff : (fun z => (Q.eval z*F z-P.eval z)-R.eval z) =O[𝓝 0] (fun z : ℂ => ‖z‖^d) := by
    refine hrem.congr (fun z => ?_) (fun z => by simp)
    simp [R,T]
    ring
  exact hformal.trans ((complexTaylor_contact_iff (complexTaylor_polynomial R) d).trans hdiff.congr_of_sub.symm)

/-- A normalized denominator is nonzero near 0; division preserves
analytic contact, exactly as in the formal series ring. -/
theorem pade_analytic_quotient_iff {F : ℂ → ℂ} {f : PowerSeries ℂ}
    (hF : ComplexTaylor F f) (P Q : ℂ[X]) (hQ : Q.coeff 0=1) (d : ℕ) :
    padeContact d (padeError f P Q) ↔
      (fun z => F z-P.eval z/Q.eval z) =O[𝓝 0] (fun z : ℂ => ‖z‖^d) := by
  have hq0 : Q.eval 0≠0 := by rw [← Polynomial.coeff_zero_eq_eval_zero,hQ]; exact one_ne_zero
  have hQc : ContinuousAt Q.eval 0 := Q.continuous.continuousAt
  have hn : ∀ᶠ z : ℂ in 𝓝 0,Q.eval z≠0 := hQc.tendsto.eventually_ne hq0
  have hqb : Q.eval =O[𝓝 0] (fun _ : ℂ => (1:ℝ)) := hQc.tendsto.isBigO_one ℝ
  have hib : (fun z : ℂ => (Q.eval z)⁻¹) =O[𝓝 0] (fun _ : ℂ => (1:ℝ)) :=
    (hQc.inv₀ hq0).tendsto.isBigO_one ℝ
  rw [padeError,← pade_quotient_contact _ _ _ hQ,pade_analytic_residual_iff hF]
  constructor
  · intro h
    apply (hib.mul h).congr' _ (Filter.Eventually.of_forall fun z => by simp)
    filter_upwards [hn] with z hz
    field_simp
  · intro h
    apply (hqb.mul h).congr' _ (Filter.Eventually.of_forall fun z => by simp)
    filter_upwards [hn] with z hz
    field_simp


private theorem complexTaylor_exp : ComplexTaylor Complex.exp (PowerSeries.exp ℂ) := by
  unfold ComplexTaylor
  rw [Complex.exp_eq_exp_ℂ]
  convert NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂:=ℂ) (𝔸:=ℂ) using 1
  rw [NormedSpace.expSeries_eq_ofScalars]
  congr 1
  funext k
  simp [PowerSeries.coeff_exp,one_div]

private theorem complexTaylor_log : ComplexTaylor (fun z => Complex.log (1+z)) logOnePlusSeries := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k logOnePlusSeries)
  have hr : (1:ℝ≥0∞)≤p.radius := by
    apply p.le_radius_of_bound 1 (r:=1)
    intro n
    simp only [NNReal.coe_one,one_pow,mul_one,p,FormalMultilinearSeries.ofScalars_norm,logOnePlus_coeff,
      norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]
    rcases n.eq_zero_or_pos with rfl | hn
    · norm_num
    · apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
      simpa using (show (1:ℝ)≤n by exact_mod_cast hn)
  refine ⟨1,hr,by norm_num,?_⟩
  intro z hz
  have hzn : ‖z‖<1 := by
    have hzz : ‖z‖ₑ<1 := by simpa [Metric.mem_eball,edist_zero_right] using hz
    rwa [← ofReal_norm_eq_enorm,← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hzz
  convert Complex.hasSum_taylorSeries_log hzn using 1
  · funext n
    rw [show p n (fun _ => z) = PowerSeries.coeff n logOnePlusSeries*z^n by
        simp [p,smul_eq_mul,mul_comm],logOnePlus_coeff]
    ring
  · simp

private theorem complexTaylor_cosh : ComplexTaylor Complex.cosh coshSeries := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k coshSeries)
  have hr : (1:ℝ≥0∞)≤p.radius := by
    apply p.le_radius_of_bound 1 (r:=1)
    intro n
    simp only [NNReal.coe_one,one_pow,mul_one,p,FormalMultilinearSeries.ofScalars_norm,coshSeries_coeff,
      norm_mul]
    have hb : ‖algebraMap ℚ ℂ (1/n.factorial:ℚ)‖≤1 := by
      simp [one_div]
      exact (inv_le_one₀ (by exact_mod_cast Nat.factorial_pos n : (0:ℝ)<n.factorial)).mpr (by exact_mod_cast Nat.factorial_pos n)
    have ha : ‖algebraMap ℚ ℂ (1/n.factorial:ℚ)+(-1:ℂ)^n*algebraMap ℚ ℂ (1/n.factorial:ℚ)‖≤2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      linarith
    norm_num at ha ⊢
    linarith
  refine ⟨1,hr,by norm_num,?_⟩
  intro z _
  have h₁ := NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℂ) z
  have h₂ := NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℂ) (-z)
  rw [← Complex.exp_eq_exp_ℂ] at h₁ h₂
  have hh := (h₁.add h₂).mul_left (1/2:ℂ)
  convert hh using 1
  · funext n
    simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,coshSeries_coeff]
    simp
    rw [neg_eq_neg_one_mul,mul_pow]
    ring
  · rw [zero_add,Complex.cosh]
    ring


/-- Formal corrected contact implies the same analytic remainder. -/
theorem pade_analytic_corrected {F : ℂ → ℂ} {f : PowerSeries ℂ}
    (hF : ComplexTaylor F f) (P Q A : ℂ[X]) (hQ : Q.coeff 0=1)
    (d : ℕ) (hh : padeContact d (padeError f P Q-(A:PowerSeries ℂ))) :
    (fun z => F z-P.eval z/Q.eval z-A.eval z) =O[𝓝 0] (fun z : ℂ => ‖z‖^d) := by
  have hq : PowerSeries.constantCoeff (Q:PowerSeries ℂ)≠0 := by
    rw [Polynomial.constantCoeff_coe,hQ]
    exact one_ne_zero
  have he : padeError f (P+A*Q) Q=padeError f P Q-(A:PowerSeries ℂ) := by
    unfold padeError
    push_cast
    rw [mul_add,← mul_assoc ((Q:PowerSeries ℂ)⁻¹),mul_comm ((Q:PowerSeries ℂ)⁻¹) (A:PowerSeries ℂ),
      mul_assoc,PowerSeries.inv_mul_cancel _ hq,mul_one]
    ring
  have h := (pade_analytic_quotient_iff hF _ _ hQ d).mp (he.symm ▸ hh)
  have hq0 : Q.eval 0≠0 := by rw [← Polynomial.coeff_zero_eq_eval_zero,hQ]; exact one_ne_zero
  have hn : ∀ᶠ z in 𝓝 (0:ℂ), Q.eval z≠0 := (Q.continuous.continuousAt).eventually_ne hq0
  apply h.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hn] with z hz
  simp
  field_simp
  ring

/-- Exact leading coefficient has the stated analytic remainder, not
just an equality between finitely many coefficients. -/
theorem pade_analytic_leading {F : ℂ → ℂ} {f : PowerSeries ℂ}
    (hF : ComplexTaylor F f) (P Q : ℂ[X]) (hQ : Q.coeff 0=1)
    (d : ℕ) (c : ℂ) (hd : padeContact d (padeError f P Q))
    (hc : PowerSeries.coeff d (padeError f P Q)=c) :
    (fun z => F z-P.eval z/Q.eval z-c*z^d) =O[𝓝 0] (fun z : ℂ => ‖z‖^(d+1)) := by
  let A : ℂ[X] := Polynomial.C c*Polynomial.X^d
  have hh : padeContact (d+1) (padeError f P Q-(A:PowerSeries ℂ)) := by
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    rw [map_sub,Polynomial.coeff_coe]
    by_cases he : k=d
    · subst k
      simp [A,hc,Polynomial.coeff_X_pow]
    · have hlt : k<d := by omega
      simp [A,(padeContact_iff_coeff _ _).mp hd k hlt,Polynomial.coeff_X_pow,he]
  exact (pade_analytic_corrected hF P Q A hQ (d+1) hh).congr_left (fun z => by simp [A])

/-- Analytic exponential [1/1] example of the source. -/
theorem exp_pade_11_analytic :
    (fun z : ℂ => Complex.exp z-(1+z/2)/(1-z/2)-(-1/12)*z^3) =O[𝓝 0]
      (fun z : ℂ => z^4) := by
  have h := pade_analytic_leading complexTaylor_exp
    (1+Polynomial.C (1/2:ℂ)*Polynomial.X) (1-Polynomial.C (1/2:ℂ)*Polynomial.X)
    exp_pade_11.1.normalized 3 (-1/12) exp_pade_11.2.1 exp_pade_11.2.2
  apply IsBigO.of_norm_right
  refine h.congr (fun z => ?_) (fun z => by rw [norm_pow])
  simp
  ring

theorem exp_pade_21_analytic :
    (fun z : ℂ => Complex.exp z-(1+2/3*z+z^2/6)/(1-z/3)-(-1/72)*z^4) =O[𝓝 0]
      (fun z : ℂ => z^5) := by
  have h := pade_analytic_leading complexTaylor_exp
    (1+Polynomial.C (2/3:ℂ)*Polynomial.X+Polynomial.C (1/6:ℂ)*Polynomial.X^2)
    (1-Polynomial.C (1/3:ℂ)*Polynomial.X)
    exp_pade_21.1.normalized 4 (-1/72) exp_pade_21.2.1 exp_pade_21.2.2
  apply IsBigO.of_norm_right
  refine h.congr (fun z => ?_) (fun z => by rw [norm_pow])
  simp
  ring_nf

theorem log_pade_11_analytic :
    (fun z : ℂ => Complex.log (1+z)-z/(1+z/2)-(1/12)*z^3) =O[𝓝 0]
      (fun z : ℂ => z^4) := by
  have h := pade_analytic_leading complexTaylor_log Polynomial.X
    (1+Polynomial.C (1/2:ℂ)*Polynomial.X)
    log_pade_11.1.normalized 3 (1/12) log_pade_11.2.1 log_pade_11.2.2.1
  apply IsBigO.of_norm_right
  refine h.congr (fun z => ?_) (fun z => by rw [norm_pow])
  simp
  ring

theorem cosh_pade_22_analytic :
    (fun z : ℂ => Complex.cosh z-(1+5/12*z^2)/(1-z^2/12)-(-1/480)*z^6) =O[𝓝 0]
      (fun z : ℂ => z^8) := by
  let P : ℂ[X] := 1+Polynomial.C (5/12:ℂ)*Polynomial.X^2
  let Q : ℂ[X] := 1-Polynomial.C (1/12:ℂ)*Polynomial.X^2
  let A : ℂ[X] := Polynomial.C (-1/480:ℂ)*Polynomial.X^6
  have hQ : Q.coeff 0=1 := cosh_pade_22.1.normalized
  have hc : padeContact 8 ((Q:PowerSeries ℂ)*coshSeries-((P+A*Q:ℂ[X]):PowerSeries ℂ)) := by
    apply (padeContact_iff_coeff _ _).mpr
    intro k hk
    rw [map_sub,Polynomial.coeff_coe]
    unfold Q
    rw [coeff_one_sub_quadratic_mul]
    have hp : P+A*Q = 1+Polynomial.C (5/12:ℂ)*Polynomial.X^2+
        Polynomial.C (-1/480:ℂ)*Polynomial.X^6+Polynomial.C (1/5760:ℂ)*Polynomial.X^8 := by
      unfold P A Q
      rw [mul_sub,mul_one]
      have hmul : Polynomial.C (-1/480:ℂ)*Polynomial.X^6*(Polynomial.C (1/12:ℂ)*Polynomial.X^2)=
          Polynomial.C (-1/5760:ℂ)*Polynomial.X^8 := by
        rw [show (8:ℕ)=6+2 by decide,pow_add,show (-1/5760:ℂ)=(-1/480)*(1/12) by norm_num,map_mul]
        ring
      rw [hmul,show (-1/5760:ℂ)= -(1/5760) by norm_num,map_neg]
      ring
    rw [hp]
    interval_cases k <;> norm_num [padeShiftCoeff,coshSeries_coeff,Nat.factorial,
      Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one]
  have hh : padeContact 8 (padeError coshSeries (P+A*Q) Q) :=
    (pade_quotient_contact _ _ _ hQ 8).mp hc
  have h := (pade_analytic_quotient_iff complexTaylor_cosh _ _ hQ 8).mp hh
  apply IsBigO.of_norm_right
  have hn : ∀ᶠ z in 𝓝 (0:ℂ),Q.eval z≠0 := Q.continuous.continuousAt.eventually_ne
    (by rw [← Polynomial.coeff_zero_eq_eval_zero,hQ]; exact one_ne_zero)
  refine h.congr' ?_ (Filter.Eventually.of_forall fun z => by simp [norm_pow])
  filter_upwards [hn] with z hz
  have he : (P+A*Q).eval z/Q.eval z=P.eval z/Q.eval z+A.eval z := by
    rw [eval_add,eval_mul,add_div,mul_div_assoc,div_self hz,mul_one]
  rw [he]
  simp [P,Q,A]
  ring

/-- For an actual even analytic function (even in a neighborhood is
enough), its normalized rational Padé approximant is even. -/
theorem pade_analytic_even {F : ℂ → ℂ} {f : PowerSeries ℂ} {m n : ℕ} {P Q : ℂ[X]}
    (hF : ComplexTaylor F f) (he : (fun z => F (-z)) =ᶠ[𝓝 0] F)
    (h : PadePair f m n P Q) :
    P*(Q.comp (-Polynomial.X))=(P.comp (-Polynomial.X))*Q ∧
    ∀ z : ℂ,Q.eval z≠0 → Q.eval (-z)≠0 →
      P.eval (-z)/Q.eval (-z)=P.eval z/Q.eval z := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k f)
  have hf : HasFPowerSeriesAt F p 0 := hF
  have hfn : HasFPowerSeriesAt F (p.compContinuousLinearMap (-ContinuousLinearMap.id ℂ ℂ)) 0 := by
    have hz : HasFPowerSeriesAt F p ((-ContinuousLinearMap.id ℂ ℂ) 0) := by simpa using hf
    exact hz.compContinuousLinearMap.congr he
  have hs := hfn.eq_formalMultilinearSeries hf
  change (FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k f)).compContinuousLinearMap _=_ at hs
  rw [FormalMultilinearSeries.ofScalars_comp_neg_id] at hs
  apply pade_even _ h
  ext k
  have hh := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p k (fun _ => (1:ℂ))) hs
  simpa [p,FormalMultilinearSeries.ofScalars_apply_eq,PowerSeries.coeff_rescale] using hh


/-- Math Workspace anchor: h-b96d0bf46398e410
Exact original analytic definition and equivalent quotient contact;
the normalized denominator only guarantees nonvanishing near zero. -/
theorem pade_analytic_pair_iff {F : ℂ → ℂ} {f : PowerSeries ℂ}
    (hF : ComplexTaylor F f) (m n : ℕ) (P Q : ℂ[X]) :
    PadePair f m n P Q ↔ P.natDegree≤m ∧ Q.natDegree≤n ∧ Q.eval 0=1 ∧
      (fun z => Q.eval z*F z-P.eval z) =O[𝓝 0] (fun z : ℂ => z^(m+n+1)) := by
  constructor
  · intro h
    refine ⟨h.numerator_degree,h.denominator_degree,?_,?_⟩
    · simpa only [← Polynomial.coeff_zero_eq_eval_zero] using h.normalized
    · apply IsBigO.of_norm_right
      simpa [norm_pow] using (pade_analytic_residual_iff hF P Q _).mp h.contact
  · rintro ⟨hm,hn,hQ,h⟩
    refine ⟨hm,hn,by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hQ,?_⟩
    exact (pade_analytic_residual_iff hF P Q _).mpr (by simpa [norm_pow] using h.norm_right)

/-- The actual scalar Taylor coefficients of (1+z)/(1-z). -/
private theorem padeGeometric_coeff (n : ℕ) :
    PowerSeries.coeff n padeGeometric=if n=0 then 1 else 2 := by
  have h (k : ℕ) := congrArg (PowerSeries.coeff k) padeGeometric_mul
  cases n with
  | zero =>
    have he := h 0
    simp [sub_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply] at he ⊢
    exact he
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false]
    induction n with
    | zero =>
      have he := h 1
      have hz := h 0
      simp [sub_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply] at hz
      rw [sub_mul,one_mul,map_sub,show (1:ℕ)=0+1 by decide,PowerSeries.coeff_succ_X_mul,
        map_add,PowerSeries.coeff_one,PowerSeries.coeff_X] at he
      simp at he
      rw [hz] at he
      linear_combination he
    | succ n ih =>
      have he := h (n+1+1)
      rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul,map_add,PowerSeries.coeff_one,PowerSeries.coeff_X] at he
      simp at he
      rw [ih] at he
      exact sub_eq_zero.mp he

private theorem complexTaylor_geometric :
    ComplexTaylor (fun z => (1+z)/(1-z)) padeGeometric := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k padeGeometric)
  have hr : (1:ℝ≥0∞)≤p.radius := by
    apply p.le_radius_of_bound 2 (r:=1)
    intro n
    simp only [NNReal.coe_one,one_pow,mul_one,p,FormalMultilinearSeries.ofScalars_norm,padeGeometric_coeff]
    split_ifs <;> norm_num
  refine ⟨1,hr,by norm_num,?_⟩
  intro z hz
  have hzn : ‖z‖<1 := by
    have hzz : ‖z‖ₑ<1 := by simpa [Metric.mem_eball,edist_zero_right] using hz
    rwa [← ofReal_norm_eq_enorm,← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hzz
  have h₁ := (hasSum_geometric_of_norm_lt_one hzn).mul_left (2:ℂ)
  have h₂ : HasSum (fun n : ℕ => if n=0 then (1:ℂ) else 0) 1 := by
    exact hasSum_ite_eq 0 1
  have hh := h₁.sub h₂
  convert hh using 1
  · funext n
    simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,padeGeometric_coeff]
    split_ifs with he
    · subst n; norm_num
    · simp
  · have hn : 1-z≠0 := by
      intro he
      have : z=1 := by linear_combination -he
      rw [this,norm_one] at hzn
      exact (lt_irrefl 1) hzn
    rw [zero_add]
    field_simp
    ring

theorem pade_geometric_analytic_all_pairs (P Q : ℂ[X]) :
    (P.natDegree≤2 ∧ Q.natDegree≤2 ∧ Q.eval 0=1 ∧
      (fun z : ℂ => Q.eval z*((1+z)/(1-z))-P.eval z) =O[𝓝 0] (fun z : ℂ => z^5)) ↔
    ∃ t : ℂ,P=(1+Polynomial.X)*(1+Polynomial.C t*Polynomial.X) ∧
      Q=(1-Polynomial.X)*(1+Polynomial.C t*Polynomial.X) :=
  (pade_analytic_pair_iff complexTaylor_geometric 2 2 P Q).symm.trans (pade_geometric_all_pairs P Q)


/-- The defective cubic example's exact residuals before and after
cancellation, and its actual analytic nonexistence. -/
theorem pade_defective_cubic_analytic :
    (¬ ∃ P Q : ℂ[X],P.natDegree≤2 ∧ Q.natDegree≤1 ∧ Q.eval 0=1 ∧
      (fun z : ℂ => Q.eval z*(1+z^3)-P.eval z) =O[𝓝 0] (fun z : ℂ => z^4)) ∧
    (∀ z : ℂ,z*(1+z^3)-z=z^4) ∧
    (∀ z : ℂ,1*(1+z^3)-1=z^3) := by
  refine ⟨?_,fun z => by ring,fun z => by ring⟩
  rintro ⟨P,Q,hP,hQ,h0,h⟩
  have ht : ComplexTaylor (fun z : ℂ => 1+z^3) (1+PowerSeries.X^3) := by
    convert complexTaylor_polynomial (1+Polynomial.X^3:ℂ[X]) using 1
    · funext z; simp
    · push_cast; rfl
  have hp : PadePair (1+PowerSeries.X^3:PowerSeries ℂ) 2 1 P Q :=
    (pade_analytic_pair_iff ht 2 1 P Q).mpr ⟨hP,hQ,h0,h⟩
  exact pade_defective_cubic.1 ⟨P,Q,hp⟩

end
end MathLibrary.ApproximationTheory

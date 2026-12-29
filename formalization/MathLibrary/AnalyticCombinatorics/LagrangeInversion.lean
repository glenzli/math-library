import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators PowerSeries

local notation "PS" => PowerSeries ℚ
local notation "Dq" => PowerSeries.derivative ℚ
local notation "x" => (PowerSeries.X : PS)

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_coeff_subst_X_mul (g H : PS) (n : ℕ) :
    coeff n (H.subst (x*g)) =
      ∑ k ∈ range (n+1), coeff k H * coeff n ((x*g)^k) := by
  have hg : HasSubst (x*g) := HasSubst.of_constantCoeff_zero (by change constantCoeff (x*g)=0; rw [map_mul, constantCoeff_X,zero_mul])
  rw [coeff_subst' hg, finsum_eq_sum_of_support_subset _ (s:=range (n+1))]
  · simp only [smul_eq_mul]
  · intro k hk
    by_contra hkn
    have hlt : n < k := by simpa using hkn
    exact hk (by simp [mul_pow, coeff_X_pow_mul', not_le.mpr hlt])

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_coeff_subst_mul (g H A : PS) (n : ℕ) :
    coeff n (H.subst (x*g) * A) =
      ∑ k ∈ range (n+1), coeff k H * coeff (n-k) (g^k*A) := by
  have hco : ∀ j ≤ n, coeff j (H.subst (x*g)) =
      coeff j (∑ k ∈ range (n+1), C (coeff k H) * (x*g)^k) := by
    intro j hj
    rw [lagrange_coeff_subst_X_mul]
    simp only [map_sum, coeff_C_mul]
    apply Finset.sum_subset (by intro k hk; simp only [mem_range] at *; omega)
    intro k hk hkj
    have hlt : j < k := by simp only [mem_range] at *; omega
    simp [mul_pow, coeff_X_pow_mul', not_le.mpr hlt]
  calc
    coeff n (H.subst (x*g) * A) =
        coeff n ((∑ k ∈ range (n+1), C (coeff k H) * (x*g)^k) * A) := by
      rw [coeff_mul, coeff_mul]
      apply sum_congr rfl
      intro ij hij
      rw [hco _ (by have := mem_antidiagonal.mp hij; omega)]
    _ = _ := by
      rw [sum_mul, map_sum]
      apply sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simp only [mem_range] at hk; omega
      rw [mul_assoc, coeff_C_mul, mul_pow, mul_assoc, coeff_X_pow_mul', if_pos hkn]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_subst_injective (g : PS) (hg : g.constantCoeff ≠ 0) :
    Function.Injective (fun H : PS => H.subst (x*g)) := by
  intro H J h
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h' := congrArg (coeff n) h
    rw [lagrange_coeff_subst_X_mul,lagrange_coeff_subst_X_mul,
      Finset.sum_range_succ, Finset.sum_range_succ] at h'
    have hs : (∑ k ∈ range n, coeff k H * coeff n ((x*g)^k)) =
        ∑ k ∈ range n, coeff k J * coeff n ((x*g)^k) := by
      apply sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk)]
    rw [hs, add_right_inj] at h'
    rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff, map_pow] at h'
    exact (mul_right_cancel₀ (pow_ne_zero _ hg)) h'

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_change_coeff (Phi H : PS) (hPhi : Phi.constantCoeff ≠ 0) (n : ℕ) :
    coeff n ((H.subst (x*Phi⁻¹)) * (Phi^(n+1)*Dq (x*Phi⁻¹))) = coeff n H := by
  rw [lagrange_coeff_subst_mul]
  have hunit : Phi⁻¹ * Phi = 1 := PowerSeries.inv_mul_cancel Phi hPhi
  have hderiv : Dq (x*Phi⁻¹) = Phi⁻¹ - x*(Phi⁻¹^2*Dq Phi) := by
    rw [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul, smul_eq_mul]
    ring
  rw [Finset.sum_eq_single n]
  · rw [Nat.sub_self, coeff_zero_eq_constantCoeff]
    have hpow : Phi⁻¹ ^ n * Phi^n = 1 := by rw [← mul_pow, hunit, one_pow]
    rw [pow_succ, ←mul_assoc, ←mul_assoc, hpow,one_mul,hderiv,mul_sub,map_sub,
      show Phi * Phi⁻¹=1 by rw [mul_comm,hunit]]
    have ht : constantCoeff (Phi*(x*(Phi⁻¹^2*Dq Phi)))=0 := by
      rw [map_mul,map_mul,constantCoeff_X,zero_mul,mul_zero]
    rw [ht, map_one, sub_zero, mul_one]
  · intro k hk hne
    have hkn : k < n := by simp only [mem_range] at hk; omega
    have hp : Phi⁻¹ ^ k * Phi^k = 1 := by rw [← mul_pow, hunit, one_pow]
    have htail : Phi⁻¹^k*(Phi^(n+1)*Dq (x*Phi⁻¹)) =
        Phi^(n-k) - x*(Phi^(n-k-1)*Dq Phi) := by
      calc
        _ = Phi^(n-k+1)*Dq (x*Phi⁻¹) := by
          rw [show n+1 = k+(n-k+1) by omega, pow_add]
          calc
            _ = (Phi⁻¹^k*Phi^k)*(Phi^(n-k+1)*Dq (x*Phi⁻¹)) := by ring
            _ = _ := by rw [hp,one_mul]
        _ = _ := by
          rw [hderiv,show n-k+1=(n-k-1)+2 by omega,pow_add]
          have hu : Phi^2*Phi⁻¹^2=1 := by rw [←mul_pow,mul_comm,hunit,one_pow]
          have hu' : Phi^2*Phi⁻¹=Phi := by
            rw [pow_two,mul_assoc, mul_comm Phi Phi⁻¹,hunit,mul_one]
          calc
            _ = Phi^(n-k-1)*(Phi^2*Phi⁻¹) -
                  x*(Phi^(n-k-1)*(Phi^2*Phi⁻¹^2)*Dq Phi) := by ring
            _ = _ := by rw [hu,hu',mul_one,←pow_succ,show n-k-1+1=n-k by omega]
    rw [htail,map_sub,←pow_one x,coeff_X_pow_mul',if_pos (by omega)]
    have hd := congrArg (coeff (n-k-1)) (PowerSeries.derivative_pow ℚ Phi (n-k))
    simp only [coeff_derivative] at hd
    have hd' : coeff (n-k) (Phi^(n-k)) * ((n-k:ℕ):ℚ) =
        ((n-k:ℕ):ℚ)*coeff (n-k-1) (Phi^(n-k-1)*Dq Phi) := by
      rw [show n-k-1+1=n-k by omega] at hd
      rw [mul_assoc, ← map_natCast (PowerSeries.C : ℚ →+* PS), coeff_C_mul] at hd
      rw [← Nat.cast_succ,show (n-k-1).succ=n-k by omega] at hd
      exact hd
    have he := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (show n-k ≠ 0 by omega))
      (show (((n-k:ℕ):ℚ)*coeff (n-k) (Phi^(n-k))) =
        ((n-k:ℕ):ℚ)*coeff (n-k-1) (Phi^(n-k-1)*Dq Phi) by simpa [mul_comm] using hd')
    rw [he,sub_self,mul_zero]
  · simp

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_constant_subst_X_mul (g H : PS) :
    constantCoeff (H.subst (x*g)) = constantCoeff H := by
  rw [←coeff_zero_eq_constantCoeff,lagrange_coeff_subst_X_mul]
  simp

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_subst_X_identity (H : PS) : H.subst x = H := by
  ext n
  simpa using (PowerSeries.coeff_subst_X_pow (R:=ℚ) (S:=ℚ) (k:=1) (by decide) H n)

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_hasSubst_X_mul (g : PS) : HasSubst (x*g) := by
  apply HasSubst.of_constantCoeff_zero'
  rw [map_mul,constantCoeff_X,zero_mul]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_inverse_left (Phi T : PS) (hPhi : Phi.constantCoeff ≠ 0)
    (hT : T.constantCoeff = 0) (he : T = x*(Phi.subst T)) :
    (x*Phi⁻¹).subst T = x := by
  have hTs := HasSubst.of_constantCoeff_zero' hT
  have hprod : Phi.subst T * Phi⁻¹.subst T = 1 := by
    rw [←subst_mul hTs,PowerSeries.mul_inv_cancel Phi hPhi,←coe_substAlgHom hTs,map_one]
  calc
    _ = T * Phi⁻¹.subst T := by rw [subst_mul hTs,subst_X hTs]
    _ = (x* (Phi.subst T)) * Phi⁻¹.subst T := congrArg (fun y : PS => y * Phi⁻¹.subst T) he
    _ = x := by rw [mul_assoc,hprod,mul_one]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_solution_subst_injective (Phi T : PS) (hPhi : Phi.constantCoeff≠0)
    (hT : T.constantCoeff=0) (he : T=x*(Phi.subst T)) :
    Function.Injective (fun H : PS => H.subst T) := by
  have hcc : constantCoeff (Phi.subst T) ≠ 0 := by
    obtain ⟨g,hg⟩ := X_dvd_iff.mpr hT
    rw [hg,lagrange_constant_subst_X_mul]
    exact hPhi
  intro H J hj
  have hi := lagrange_subst_injective (Phi.subst T) hcc
  have hj' : H.subst (x*(Phi.subst T)) = J.subst (x*(Phi.subst T)) :=
    Eq.trans (congrArg (fun y : PS => H.subst y) he.symm)
      (hj.trans (congrArg (fun y : PS => J.subst y) he))
  exact hi hj'

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_subst_assoc (A B H : PS) (ha : HasSubst A) (hb : HasSubst B) :
    PowerSeries.subst B (H.subst A) = H.subst (A.subst B) :=
  subst_comp_subst_apply (R:=ℚ) (S:=ℚ) (T:=ℚ) ha hb H

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_inverse_both (Phi T : PS) (hPhi : Phi.constantCoeff ≠ 0)
    (hT : T.constantCoeff = 0) (he : T = x*(Phi.subst T)) :
    (x*Phi⁻¹).subst T = x ∧ T.subst (x*Phi⁻¹)=x := by
  have hTs := HasSubst.of_constantCoeff_zero' hT
  have hfs := lagrange_hasSubst_X_mul Phi⁻¹
  have hleft := lagrange_inverse_left Phi T hPhi hT he
  have hcomp : PowerSeries.subst T (T.subst (x*Phi⁻¹)) = T.subst ((x*Phi⁻¹).subst T) :=
    lagrange_subst_assoc _ _ _ hfs hTs
  have hresult : PowerSeries.subst T (T.subst (x*Phi⁻¹)) = PowerSeries.subst T x := by
    rw [hcomp,hleft,lagrange_subst_X_identity,subst_X hTs]
  refine ⟨hleft,?_⟩
  exact lagrange_solution_subst_injective Phi T hPhi hT he hresult

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_power_derivative_coeff (Phi F : PS) {n : ℕ} (hn : 0<n) :
    (n:ℚ)*coeff n (F*Phi^n) =
      coeff (n-1) (Dq F*Phi^n) +
        (n:ℚ)*coeff (n-1) (F*(Phi^(n-1)*Dq Phi)) := by
  have h := congrArg (coeff (n-1)) (Derivation.leibniz (Dq) F (Phi^n))
  simp only [coeff_derivative] at h
  rw [show n-1+1=n by omega, derivative_pow, smul_eq_mul, smul_eq_mul,
    map_add] at h
  have hh : F * ((n:PS) * Phi^(n-1) * Dq Phi) =
      (n:PS)*(F*(Phi^(n-1)*Dq Phi)) := by ring
  rw [hh,←map_natCast (PowerSeries.C : ℚ →+* PS),coeff_C_mul] at h
  rw [←Nat.cast_succ,show (n-1).succ=n by omega] at h
  rw [mul_comm (Dq F) (Phi^n)]
  linarith

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_inversion_general (Phi T F : PS) (hPhi : Phi.constantCoeff ≠ 0)
    (hT : T.constantCoeff=0) (he : T=x*(Phi.subst T)) (n : ℕ) (hn : 0<n) :
    coeff n (F.subst T) = (n:ℚ)⁻¹ * coeff (n-1) (Dq F*Phi^n) := by
  have hfs : HasSubst (x*Phi⁻¹) := by
    apply HasSubst.of_constantCoeff_zero'
    rw [map_mul,constantCoeff_X,zero_mul]
  have hi := (lagrange_inverse_both Phi T hPhi hT he).2
  have hc := lagrange_change_coeff Phi (F.subst T) hPhi n
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hT) hfs,
    hi,lagrange_subst_X_identity] at hc
  have hunit : Phi⁻¹*Phi=1 := PowerSeries.inv_mul_cancel Phi hPhi
  have hderiv : Dq (x*Phi⁻¹) = Phi⁻¹ - x*(Phi⁻¹^2*Dq Phi) := by
    rw [Derivation.leibniz, derivative_X, derivative_inv', smul_eq_mul,smul_eq_mul]
    ring
  have hs : Phi^(n+1)*Dq (x*Phi⁻¹) =
      Phi^n-x*(Phi^(n-1)*Dq Phi) := by
    rw [hderiv,show n+1=n-1+2 by omega,pow_add]
    have hu : Phi^2*Phi⁻¹^2=1 := by rw [←mul_pow,mul_comm,hunit,one_pow]
    have hu' : Phi^2*Phi⁻¹=Phi := by
      rw [pow_two,mul_assoc,mul_comm Phi Phi⁻¹,hunit,mul_one]
    calc
      _ = Phi^(n-1)*(Phi^2*Phi⁻¹) -
            x*(Phi^(n-1)*(Phi^2*Phi⁻¹^2)*Dq Phi) := by ring
      _ = _ := by rw [hu,hu',mul_one,←pow_succ,show n-1+1=n by omega]
  rw [hs,mul_sub,map_sub,
    show F*(x*(Phi^(n-1)*Dq Phi)) = x*(F*(Phi^(n-1)*Dq Phi)) by ring,
    ←pow_one x,coeff_X_pow_mul',if_pos (by omega)] at hc
  have hd := lagrange_power_derivative_coeff Phi F hn
  apply (eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (show n≠0 by omega))).2
  rw [←hc]
  linarith

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_coeff_mul_congr (A B C₁ E : PS) (n : ℕ)
    (hAB : ∀ j ≤ n, coeff j A = coeff j B)
    (hCE : ∀ j ≤ n, coeff j C₁ = coeff j E) :
    coeff n (A*C₁)=coeff n (B*E) := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have hs := mem_antidiagonal.mp hij
  rw [hAB _ (by omega),hCE _ (by omega)]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_coeff_pow_congr (A B : PS) (n k : ℕ)
    (h : ∀ j ≤ n, coeff j A = coeff j B) : coeff n (A^k)=coeff n (B^k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    apply lagrange_coeff_mul_congr
    · intro j hj
      exact ih j (fun i hi => h i (hi.trans hj))
    · exact h

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_coeff_subst_congr (A B H : PS) (n : ℕ)
    (ha : A.constantCoeff=0) (hb : B.constantCoeff=0)
    (h : ∀ j ≤ n, coeff j A = coeff j B) : coeff n (H.subst A)=coeff n (H.subst B) := by
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr ha
  obtain ⟨l,hl⟩ := X_dvd_iff.mpr hb
  rw [hg,hl,lagrange_coeff_subst_X_mul,lagrange_coeff_subst_X_mul]
  apply sum_congr rfl
  intro k _
  rw [←hg,←hl,lagrange_coeff_pow_congr A B n k h]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
noncomputable def lagrangeIterate (Phi : PS) : ℕ → PS
  | 0 => 0
  | k+1 => x*(Phi.subst (lagrangeIterate Phi k))

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrangeIterate_constant (Phi : PS) (k : ℕ) :
    (lagrangeIterate Phi k).constantCoeff=0 := by
  cases k with
  | zero => simp [lagrangeIterate]
  | succ k => simp only [lagrangeIterate,map_mul,constantCoeff_X,zero_mul]
  
/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrangeIterate_stable (Phi : PS) (k : ℕ) :
    ∀ j ≤ k, coeff j (lagrangeIterate Phi (k+1))=coeff j (lagrangeIterate Phi k) := by
  induction k with
  | zero =>
    intro j hj
    have hj0 : j=0 := by omega
    rw [hj0,coeff_zero_eq_constantCoeff,lagrangeIterate_constant,lagrangeIterate_constant]
  | succ k ih =>
    intro j hj
    cases j with
    | zero => rw [coeff_zero_eq_constantCoeff,lagrangeIterate_constant,lagrangeIterate_constant]
    | succ j =>
      change coeff (j+1) (x*(Phi.subst (lagrangeIterate Phi (k+1)))) =
        coeff (j+1) (x*(Phi.subst (lagrangeIterate Phi k)))
      rw [←pow_one x,coeff_X_pow_mul,coeff_X_pow_mul]
      apply lagrange_coeff_subst_congr
      · exact lagrangeIterate_constant _ _
      · exact lagrangeIterate_constant _ _
      · exact fun i hi => ih i (by omega)

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrangeIterate_stable_long (Phi : PS) (j k : ℕ) (hj : j≤k) :
    coeff j (lagrangeIterate Phi k)=coeff j (lagrangeIterate Phi j) := by
  induction k with
  | zero => have h : j=0 := by omega
            subst j
            rfl
  | succ k ih =>
    by_cases hk : j≤k
    · rw [lagrangeIterate_stable Phi k j hk,ih hk]
    · have h : j=k+1 := by omega
      subst j
      rfl

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
noncomputable def lagrangeSolution (Phi : PS) : PS :=
  PowerSeries.mk (fun j => coeff j (lagrangeIterate Phi j))

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrangeSolution_coeff (Phi : PS) (j : ℕ) :
    coeff j (lagrangeSolution Phi) = coeff j (lagrangeIterate Phi j) :=
  PowerSeries.coeff_mk _ _

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrangeSolution_constant (Phi : PS) : (lagrangeSolution Phi).constantCoeff=0 := by
  rw [←coeff_zero_eq_constantCoeff,lagrangeSolution_coeff,coeff_zero_eq_constantCoeff,
    lagrangeIterate_constant]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrangeSolution_equation (Phi : PS) :
    lagrangeSolution Phi = x*(Phi.subst (lagrangeSolution Phi)) := by
  apply PowerSeries.ext
  intro j
  cases j with
  | zero => rw [coeff_zero_eq_constantCoeff,lagrangeSolution_constant,map_mul,constantCoeff_X,zero_mul]
  | succ j =>
    rw [lagrangeSolution_coeff,lagrangeIterate,←pow_one x,coeff_X_pow_mul,coeff_X_pow_mul]
    apply lagrange_coeff_subst_congr
    · exact lagrangeIterate_constant _ _
    · exact lagrangeSolution_constant _
    · intro i hi
      rw [lagrangeSolution_coeff,lagrangeIterate_stable_long Phi i j hi]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrangeSolution_unique (Phi T : PS) (hT : T.constantCoeff=0)
    (he : T=x*(Phi.subst T)) : T=lagrangeSolution Phi := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff,hT,lagrangeSolution_constant]
    | succ n =>
      calc
        _ = coeff (n+1) (x*(Phi.subst T)) := congrArg (coeff (n+1)) he
        _ = coeff n (Phi.subst T) := by rw [←pow_one x,coeff_X_pow_mul]
        _ = coeff n (Phi.subst (lagrangeSolution Phi)) := by
          apply lagrange_coeff_subst_congr
          · exact hT
          · exact lagrangeSolution_constant _
          · exact fun j hj => ih j (by omega)
        _ = coeff (n+1) (lagrangeSolution Phi) := by
          conv_rhs => rw [lagrangeSolution_equation Phi]
          rw [←pow_one x,coeff_X_pow_mul]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrangeSolution_exists_unique (Phi : PS) :
    ∃! T : PS, T.constantCoeff=0 ∧ T=x*(Phi.subst T) :=
  ⟨lagrangeSolution Phi,⟨lagrangeSolution_constant _,lagrangeSolution_equation _⟩,
    fun T h => lagrangeSolution_unique Phi T h.1 h.2⟩

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_inversion_constant (T F : PS) (hT : T.constantCoeff=0) :
    coeff 0 (F.subst T) = F.constantCoeff := by
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr hT
  rw [coeff_zero_eq_constantCoeff,hg,lagrange_constant_subst_X_mul]

/-- Math Workspace anchor: h-363e4c04e2116a8e -/
theorem lagrange_inversion_powers (Phi T : PS) (hPhi : Phi.constantCoeff≠0)
    (hT : T.constantCoeff=0) (he : T=x*(Phi.subst T)) (n k : ℕ)
    (hn : 0<n) (hk : 0<k) :
    coeff n (T^k) = if k≤n then (k:ℚ)/(n:ℚ)*coeff (n-k) (Phi^n) else 0 := by
  have ht := lagrange_inversion_general Phi T (x^k) hPhi hT he n hn
  rw [subst_pow (HasSubst.of_constantCoeff_zero' hT),subst_X (HasSubst.of_constantCoeff_zero' hT),
    derivative_pow,derivative_X,mul_one,mul_assoc,←map_natCast (PowerSeries.C : ℚ →+* PS),
    coeff_C_mul,coeff_X_pow_mul'] at ht
  by_cases hkn : k≤n
  · rw [if_pos hkn]
    rw [if_pos (by omega),show n-1-(k-1)=n-k by omega] at ht
    rw [ht]
    ring
  · rw [if_neg hkn]
    rw [if_neg (by omega),mul_zero,mul_zero] at ht
    exact ht

end MathLibrary.AnalyticCombinatorics

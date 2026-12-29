import MathLibrary.AnalyticCombinatorics.LagrangeInversion
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.NormNum

namespace MathLibrary.AnalyticCombinatorics
open PowerSeries HahnSeries
open scoped LaurentSeries

local notation "PS" => PowerSeries ℚ
local notation "LS" => LaurentSeries ℚ
local notation "DP" => PowerSeries.derivative ℚ
local notation "DL" => LaurentSeries.derivative ℚ
local notation "x" => (PowerSeries.X : PS)
local notation "eP" => HahnSeries.ofPowerSeries ℤ ℚ

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
noncomputable def formalResidue (H : LS) : ℚ := H.coeff (-1)

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem formalResidue_derivative_zero (H : LS) : formalResidue (DL H)=0 := by
  rw [formalResidue,LaurentSeries.derivative_apply,LaurentSeries.hasseDeriv_coeff,Ring.choose_one_right]
  norm_num

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_derivative_coe (P : PS) : DL (eP P)=eP (DP P) := by
  ext i
  rw [LaurentSeries.derivative_apply,LaurentSeries.hasseDeriv_coeff,Ring.choose_one_right,
    PowerSeries.coeff_coe,PowerSeries.coeff_coe]
  have hi' : (i+↑(1:ℕ):ℤ)=i+1 := by norm_num
  rw [hi']
  by_cases hi : i<0
  · rw [if_pos hi]
    by_cases hi1 : i+1<0
    · rw [if_pos hi1,smul_zero]
    · have hh : i+1=0 := by omega
      simp [hh]
  · have hi1 : ¬i+1<0 := by omega
    rw [if_neg hi,if_neg hi1,PowerSeries.coeff_derivative]
    have hnat : (i+1).natAbs=i.natAbs+1 := by omega
    rw [hnat,zsmul_eq_mul]
    have hnat' : ((i+1:ℤ):ℚ)=((i.natAbs:ℕ):ℚ)+1 := by
      have hi0 : 0 ≤ i := by omega
      rw [←Int.natAbs_of_nonneg hi0]
      norm_num
    rw [hnat']
    ring

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_embed_nonzero (P : PS) (hP : P≠0) : eP P≠0 := by
  intro h
  apply hP
  apply (HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (R:=ℚ))
  rw [map_zero,h]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_change_inner_nonzero (g : PS) (hg : g.constantCoeff≠0) : x*g≠0 := by
  apply mul_ne_zero PowerSeries.X_ne_zero
  intro h
  rw [h,map_zero] at hg
  exact hg rfl

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
noncomputable def laurentSubstBase (g : PS) : PS →+* LS :=
  (eP).comp (PowerSeries.substAlgHom (lagrange_hasSubst_X_mul g)).toRingHom

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurentSubstBase_apply (g P : PS) :
    laurentSubstBase g P=eP (P.subst (x*g)) := by
  change eP (PowerSeries.substAlgHom (lagrange_hasSubst_X_mul g) P) = _
  exact congrArg eP (congrFun (PowerSeries.coe_substAlgHom (R:=ℚ) (lagrange_hasSubst_X_mul g)) P)

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurentSubstBase_X (g : PS) : laurentSubstBase g x=eP (x*g) := by
  rw [laurentSubstBase_apply,PowerSeries.subst_X (lagrange_hasSubst_X_mul g)]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurentSubstBase_units (g : PS) (hg : g.constantCoeff≠0)
    (y : Submonoid.powers (x : PS)) : IsUnit (laurentSubstBase g y) := by
  obtain ⟨n,hn⟩ := y.property
  rw [←hn,map_pow,laurentSubstBase_X]
  exact (isUnit_iff_ne_zero.mpr (laurent_embed_nonzero _ (laurent_change_inner_nonzero g hg))).pow n

/-- The genuine Laurent-series substitution extending power-series substitution by X*g
through the localization of the actual power-series ring at the powers of X. 
Math Workspace anchor: h-e536b212ccde7c6d
-/
noncomputable def laurentSubst (g : PS) (hg : g.constantCoeff≠0) : LS →+* LS :=
  IsLocalization.lift (laurentSubstBase_units g hg)

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurentSubst_coe (g : PS) (hg : g.constantCoeff≠0) (P : PS) :
    laurentSubst g hg (eP P)=eP (P.subst (x*g)) := by
  change IsLocalization.lift (laurentSubstBase_units g hg) (algebraMap PS LS P) = _
  rw [IsLocalization.lift_eq,laurentSubstBase_apply]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurentSubst_X (g : PS) (hg : g.constantCoeff≠0) :
    laurentSubst g hg (eP x)=eP (x*g) := by
  rw [laurentSubst_coe,subst_X (lagrange_hasSubst_X_mul g)]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurentSubst_monomial (g : PS) (hg : g.constantCoeff≠0) (k : ℤ) :
    laurentSubst g hg ((eP x)^k)=(eP (x*g))^k := by
  rw [map_zpow₀,laurentSubst_X]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurentSubst_constants (g : PS) (hg : g.constantCoeff≠0) (c : ℚ) :
    laurentSubst g hg (eP (PowerSeries.C c))=eP (PowerSeries.C c) := by
  rw [laurentSubst_coe,PowerSeries.subst_C]
  rfl

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_powers_X (n : ℕ) :
    eP (x^n) = (HahnSeries.single (n:ℤ) 1 : LS) := by
  exact HahnSeries.ofPowerSeries_X_pow _

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_shift_cancel (n : ℕ) :
    (HahnSeries.single (-(n:ℤ)) (1:ℚ) : LS)*eP (x^n)=1 := by
  rw [laurent_powers_X,HahnSeries.single_mul_single,neg_add_cancel,mul_one,single_zero_one]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_represents (H : LS) : ∃ n : ℕ, ∃ P : PS, H*eP (x^n)=eP P := by
  obtain ⟨⟨P,y⟩,hy⟩ := IsLocalization.surj (Submonoid.powers (x : PS)) H
  obtain ⟨n,hn⟩ := y.property
  refine ⟨n,P,?_⟩
  rw [show x^n=(y:PS) from hn]
  exact hy

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_pow_inverse_part (g : PS) (hg : g.constantCoeff≠0) (n : ℕ) :
    (eP ((x*g)^n)) *
        ((HahnSeries.single (-(n:ℤ)) (1:ℚ) : LS)*eP (g⁻¹^n))=1 := by
  have hunit := PowerSeries.mul_inv_cancel g hg
  rw [mul_pow,map_mul,laurent_powers_X]
  calc
    _ = ((HahnSeries.single (-(n:ℤ)) (1:ℚ) : LS)*HahnSeries.single (n:ℤ) (1:ℚ)) *
          eP (g^n*g⁻¹^n) := by rw [map_mul]; ring
    _ = _ := by rw [single_mul_single,neg_add_cancel,mul_one,single_zero_one,one_mul,←mul_pow,hunit,one_pow,map_one]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_representation_form (H : LS) (n : ℕ) (P : PS) (h : H*eP (x^n)=eP P) :
    H = (HahnSeries.single (-(n:ℤ)) (1:ℚ) : LS)*eP P := by
  calc
    H = H * (eP (x^n) * HahnSeries.single (-(n:ℤ)) (1:ℚ)) := by
      rw [mul_comm (eP (x^n)),laurent_shift_cancel,mul_one]
    _ = HahnSeries.single (-(n:ℤ)) (1:ℚ)*(H*eP (x^n)) := by ring
    _ = _ := by rw [h]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurentSubst_representation_form (H : LS) (g : PS) (hg : g.constantCoeff≠0)
    (n : ℕ) (P : PS) (h : H*eP (x^n)=eP P) :
    laurentSubst g hg H = (HahnSeries.single (-(n:ℤ)) (1:ℚ) : LS)*
      eP (P.subst (x*g)*g⁻¹^n) := by
  have hh := congrArg (laurentSubst g hg) h
  rw [map_mul,laurentSubst_coe,laurentSubst_coe,
    subst_pow (lagrange_hasSubst_X_mul g),subst_X (lagrange_hasSubst_X_mul g)] at hh
  calc
    _ = laurentSubst g hg H *
        (eP ((x*g)^n) * ((HahnSeries.single (-(n:ℤ)) (1:ℚ) : LS)*eP (g⁻¹^n))) := by
      rw [laurent_pow_inverse_part g hg n,mul_one]
    _ = HahnSeries.single (-(n:ℤ)) (1:ℚ)*
        ((laurentSubst g hg H * eP ((x*g)^n))*eP (g⁻¹^n)) := by ring
    _ = _ := by rw [hh,map_mul]

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem formalResidue_shift (n : ℕ) (P : PS) :
    formalResidue ((HahnSeries.single (-(n:ℤ)) (1:ℚ) : LS)*eP P) =
      if n=0 then 0 else PowerSeries.coeff (n-1) P := by
  rw [formalResidue,coeff_single_mul,one_mul,PowerSeries.coeff_coe]
  by_cases hn : n=0
  · simp [hn]
  · have hi : ¬(-1 - -(n:ℤ))<0 := by omega
    have hn' : (-1 - -(n:ℤ)).natAbs=n-1 := by omega
    rw [if_neg hi,if_neg hn,hn']

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem laurent_inv_inv_nonzero_constant (g : PS) (hg : g.constantCoeff≠0) :
    g⁻¹⁻¹=g := by
  have hcc : constantCoeff g⁻¹≠0 := by rw [constantCoeff_inv]; exact inv_ne_zero hg
  have h := (PowerSeries.eq_mul_inv_iff_mul_eq hcc).mpr (PowerSeries.mul_inv_cancel g hg)
  simpa using h.symm

/-- Math Workspace anchor: h-e536b212ccde7c6d -/
theorem formalResidue_change_variable (H : LS) (g : PS) (hg : g.constantCoeff≠0) :
    formalResidue H = formalResidue (laurentSubst g hg H * DL (eP (x*g))) := by
  obtain ⟨n,P,h⟩ := laurent_represents H
  rw [laurentSubst_representation_form H g hg n P h,laurent_derivative_coe,
    laurent_representation_form H n P h,mul_assoc,←map_mul,
    formalResidue_shift,formalResidue_shift]
  by_cases hn : n=0
  · simp [hn]
  · rw [if_neg hn,if_neg hn]
    have hcc : constantCoeff g⁻¹≠0 := by rw [constantCoeff_inv]; exact inv_ne_zero hg
    have hh := lagrange_change_coeff g⁻¹ P hcc (n-1)
    rw [laurent_inv_inv_nonzero_constant g hg,show n-1+1=n by omega,←mul_assoc] at hh
    exact hh.symm

end MathLibrary.AnalyticCombinatorics

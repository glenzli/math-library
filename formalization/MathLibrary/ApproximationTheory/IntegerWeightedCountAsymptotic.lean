import MathLibrary.ApproximationTheory.IntegerWeightedCountGrowth
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

namespace MathLibrary.ApproximationTheory.IntegerWeightedCountAsymptotic
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCountPoles
open MathLibrary.ApproximationTheory.IntegerWeightedCountGrowth
open Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

def iCDen {d : ℕ} (w : Fin d → ℕ) : Polynomial ℂ := (iBDenPoly w).map Complex.ofRealHom
def iCNum {d : ℕ} (w : Fin d → ℕ) : Polynomial ℂ := (iBNumPoly w).map Complex.ofRealHom
def iBPS {d : ℕ} (w : Fin d → ℕ) : PowerSeries ℂ := PowerSeries.map Complex.ofRealHom (iBSeries w)
def iDGeom {d : ℕ} (w : Fin d → ℕ) : Polynomial ℂ :=
  ∏ i, ∑ k ∈ Finset.range (w i), Polynomial.X ^ k
def iDResidual {d : ℕ} (w : Fin d → ℕ) : Polynomial ℂ :=
  (1 - Polynomial.X) ^ (d - 1) * iDGeom w
def iMainGeo : PowerSeries ℂ := PowerSeries.mk 1
def iResidual {d : ℕ} (w : Fin d → ℕ) : PowerSeries ℂ :=
  iBPS w - PowerSeries.C (iA w : ℂ) * iMainGeo ^ d

theorem i_C_den_product {d : ℕ} (w : Fin d → ℕ) :
    iCDen w = ∏ i, (1 - Polynomial.X ^ w i) := by
  rw [iCDen, iBDenPoly, Polynomial.map_prod]
  simp

theorem i_C_num_product {d : ℕ} (w : Fin d → ℕ) :
    iCNum w = ∏ i, (1 - Polynomial.C (1/2 : ℂ) * Polynomial.X ^ w i) := by
  rw [iCNum, iBNumPoly, Polynomial.map_prod]
  simp

theorem i_den_factor_nonzero {p : ℕ} (hp : 0 < p) :
    (1 - Polynomial.X ^ p : Polynomial ℂ) ≠ 0 := by
  intro h
  have H := congrArg (Polynomial.eval (0 : ℂ)) h
  simp [zero_pow hp.ne'] at H

theorem i_C_den_nonzero {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) : iCDen w ≠ 0 := by
  rw [i_C_den_product]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => i_den_factor_nonzero (hw i))

theorem i_factor_root_mult {p : ℕ} (hp : 0 < p) (ζ : ℂ) :
    (1 - Polynomial.X ^ p : Polynomial ℂ).rootMultiplicity ζ = if ζ ^ p = 1 then 1 else 0 := by
  let f : Polynomial ℂ := 1 - Polynomial.X ^ p
  have hf : f ≠ 0 := i_den_factor_nonzero hp
  by_cases hζ : ζ ^ p = 1
  · rw [if_pos hζ]
    have hroot : f.IsRoot ζ := by simp [f, Polynomial.IsRoot, hζ]
    have hp' : 0 < f.rootMultiplicity ζ := (Polynomial.rootMultiplicity_pos hf).mpr hroot
    have hζ0 : ζ ≠ 0 := by intro h; rw [h, zero_pow hp.ne'] at hζ; exact zero_ne_one hζ
    have hder : ¬ f.derivative.IsRoot ζ := by
      simp only [f, Polynomial.IsRoot, Polynomial.derivative_sub, Polynomial.derivative_one,
        zero_sub, Polynomial.derivative_X_pow, Polynomial.eval_neg, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, neg_eq_zero]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (pow_ne_zero _ hζ0)
    have hle : ¬ 1 < f.rootMultiplicity ζ := fun h =>
      hder (((Polynomial.one_lt_rootMultiplicity_iff_isRoot hf).mp h).2)
    change f.rootMultiplicity ζ = 1
    omega
  · rw [if_neg hζ]
    apply Polynomial.rootMultiplicity_eq_zero
    intro hroot
    apply hζ
    have H : (1 : ℂ) - ζ ^ p = 0 := by simpa [f, Polynomial.IsRoot] using hroot
    exact (sub_eq_zero.mp H).symm

theorem i_C_den_root_mult {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (ζ : ℂ) :
    (iCDen w).rootMultiplicity ζ = iPoleCount w ζ := by
  have H : ∀ s : Finset (Fin d), (∏ i ∈ s, (1 - Polynomial.X ^ w i : Polynomial ℂ)).rootMultiplicity ζ =
      ∑ i ∈ s, if ζ ^ w i = 1 then 1 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, ← Polynomial.C_1, Polynomial.rootMultiplicity_C]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hn : (1 - Polynomial.X ^ w i : Polynomial ℂ) * ∏ j ∈ s, (1 - Polynomial.X ^ w j) ≠ 0 :=
        mul_ne_zero (i_den_factor_nonzero (hw i)) (Finset.prod_ne_zero_iff.mpr
          (fun j _ => i_den_factor_nonzero (hw j)))
      rw [Polynomial.rootMultiplicity_mul hn, i_factor_root_mult (hw i), ih]
  simp only [i_C_den_product, H Finset.univ, Finset.sum_boole, iPoleCount, Nat.cast_id]

theorem i_C_den_root_unit {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {ζ : ℂ} (hζ : (iCDen w).IsRoot ζ) : ‖ζ‖ = 1 := by
  have hm := (Polynomial.rootMultiplicity_pos (i_C_den_nonzero hw)).mpr hζ
  rw [i_C_den_root_mult hw, iPoleCount, Finset.card_pos] at hm
  obtain ⟨i, hi⟩ := hm
  exact Complex.norm_eq_one_of_pow_eq_one (Finset.mem_filter.mp hi).2 (hw i).ne'

theorem i_D_geom_factor {d : ℕ} (w : Fin d → ℕ) :
    iCDen w = (1 - Polynomial.X) ^ d * iDGeom w := by
  rw [i_C_den_product]
  unfold iDGeom
  have H : ∀ i : Fin d, (1 - Polynomial.X ^ w i : Polynomial ℂ) =
      (1 - Polynomial.X) * ∑ k ∈ Finset.range (w i), Polynomial.X ^ k := by
    intro i
    rw [mul_comm]
    exact (geom_sum_mul_neg _ _).symm
  simp_rw [H, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem i_D_residual_factor {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) :
    iCDen w = (1 - Polynomial.X) * iDResidual w := by
  rw [i_D_geom_factor, iDResidual, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]

theorem i_D_residual_nonzero {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    iDResidual w ≠ 0 := by
  intro h
  exact i_C_den_nonzero hw (by rw [i_D_residual_factor hd w, h, mul_zero])

theorem i_D_residual_roots {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) {ζ : ℂ} (hζ : ζ ∈ (iDResidual w).roots) :
    ‖ζ‖ = 1 ∧ (iDResidual w).rootMultiplicity ζ ≤ d - 1 := by
  have hroot : (iDResidual w).IsRoot ζ := (Polynomial.mem_roots (i_D_residual_nonzero hd hw)).mp hζ
  have hroot' : (iCDen w).IsRoot ζ := by
    unfold Polynomial.IsRoot at *
    rw [i_D_residual_factor hd w, Polynomial.eval_mul, hroot, mul_zero]
  have hm := i_C_den_root_mult hw ζ
  have hp : (1 - Polynomial.X : Polynomial ℂ) * iDResidual w ≠ 0 := by
    rw [← i_D_residual_factor hd w]; exact i_C_den_nonzero hw
  rw [i_D_residual_factor hd w, Polynomial.rootMultiplicity_mul hp] at hm
  have h1 := i_factor_root_mult (p := 1) Nat.zero_lt_one ζ
  simp only [pow_one] at h1
  rw [h1] at hm
  refine ⟨i_C_den_root_unit hw hroot', ?_⟩
  by_cases h : ζ = 1
  · subst ζ
    rw [if_pos rfl, i_pole_count_one] at hm
    omega
  · rw [if_neg h] at hm
    have H := i_other_pole_order hg h
    omega

theorem i_D_geom_eval_one {d : ℕ} (w : Fin d → ℕ) :
    (iDGeom w).eval 1 = ∏ i, (w i : ℂ) := by
  unfold iDGeom
  simp only [Polynomial.eval_prod, Polynomial.eval_finset_sum, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_one]

theorem i_C_num_eval_one {d : ℕ} (w : Fin d → ℕ) :
    (iCNum w).eval 1 = (1/2 : ℂ) ^ d := by
  rw [i_C_num_product, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  norm_num
  rw [one_div, inv_pow]

theorem i_A_mul_weights {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    (iA w : ℂ) * (∏ i, (w i : ℂ)) = (1/2 : ℂ) ^ d := by
  have H : (∏ i, (w i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (hw i).ne')
  unfold iA
  push_cast
  exact div_mul_cancel₀ _ H

theorem i_residual_num_div {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    ∃ F : Polynomial ℂ, iCNum w - Polynomial.C (iA w : ℂ) * iDGeom w =
      (1 - Polynomial.X) * F := by
  let N := iCNum w - Polynomial.C (iA w : ℂ) * iDGeom w
  have hroot : N.IsRoot 1 := by
    unfold N Polynomial.IsRoot
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, i_C_num_eval_one,
      i_D_geom_eval_one, i_A_mul_weights hw, sub_self]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨-Q, ?_⟩
  change N = _
  rw [hQ, Polynomial.C_1]
  ring

theorem i_BPS_identity {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    (iCDen w : PowerSeries ℂ) * iBPS w = (iCNum w : PowerSeries ℂ) := by
  have H := congrArg (PowerSeries.map Complex.ofRealHom) (i_B_fraction_exact w hw)
  simpa only [iCDen, iCNum, iBPS, map_mul, Polynomial.polynomial_map_coe] using H

theorem i_geo_inv_mul : (1 - PowerSeries.X : PowerSeries ℂ) * iMainGeo = 1 := by
  rw [mul_comm]
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℂ

theorem i_residual_identity {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ F : Polynomial ℂ, (iDResidual w : PowerSeries ℂ) * iResidual w = (F : PowerSeries ℂ) := by
  obtain ⟨F, hF⟩ := i_residual_num_div hw
  refine ⟨F, ?_⟩
  have h1 : (1 - PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
    intro h
    have H := congrArg PowerSeries.constantCoeff h
    simp at H
  apply mul_left_cancel₀ h1
  have hD : (iCDen w : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (iDResidual w : PowerSeries ℂ) := by
    have H := congrArg Polynomial.coeToPowerSeries.ringHom (i_D_residual_factor hd w)
    simpa only [map_mul, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using H
  have hG : (iCDen w : PowerSeries ℂ) =
      (1 - PowerSeries.X) ^ d * (iDGeom w : PowerSeries ℂ) := by
    have H := congrArg Polynomial.coeToPowerSeries.ringHom (i_D_geom_factor w)
    simpa only [map_mul, map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using H
  have hF' : (iCNum w : PowerSeries ℂ) - PowerSeries.C (iA w : ℂ) * (iDGeom w : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (F : PowerSeries ℂ) := by
    have H := congrArg Polynomial.coeToPowerSeries.ringHom hF
    simpa only [map_mul, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, Polynomial.coe_C] using H
  unfold iResidual
  rw [← mul_assoc, ← hD, mul_sub, i_BPS_identity w hw, hG]
  calc
    _ = (iCNum w : PowerSeries ℂ) - PowerSeries.C (iA w : ℂ) * (iDGeom w : PowerSeries ℂ) *
      (((1 - PowerSeries.X : PowerSeries ℂ) ^ d) * iMainGeo ^ d) := by ring
    _ = _ := by rw [← mul_pow, i_geo_inv_mul, one_pow, mul_one, hF']

def iLinInv (ζ : ℂ) : PowerSeries ℂ := (PowerSeries.X - PowerSeries.C ζ)⁻¹

theorem i_lin_const_nonzero {ζ : ℂ} (hζ : ζ ≠ 0) :
    PowerSeries.constantCoeff (PowerSeries.X - PowerSeries.C ζ) ≠ 0 := by simp [hζ]

theorem i_lin_inv_mul {ζ : ℂ} (hζ : ζ ≠ 0) :
    iLinInv ζ * (PowerSeries.X - PowerSeries.C ζ) = 1 :=
  PowerSeries.inv_mul_cancel _ (i_lin_const_nonzero hζ)

theorem i_lin_inv_formula {ζ : ℂ} (hζ : ζ ≠ 0) :
    iLinInv ζ = PowerSeries.C (-ζ⁻¹) * PowerSeries.rescale ζ⁻¹ iMainGeo := by
  have H : PowerSeries.rescale ζ⁻¹ iMainGeo *
      (1 - PowerSeries.C ζ⁻¹ * PowerSeries.X) = 1 := by
    have He := congrArg (PowerSeries.rescale ζ⁻¹) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
    simpa only [iMainGeo, map_mul, map_sub, map_one, PowerSeries.rescale_X] using He
  have Hf : (PowerSeries.X - PowerSeries.C ζ : PowerSeries ℂ) =
      PowerSeries.C (-ζ) * (1 - PowerSeries.C ζ⁻¹ * PowerSeries.X) := by
    have hC : (PowerSeries.C (-ζ) : PowerSeries ℂ) * PowerSeries.C ζ⁻¹ = -1 := by
      rw [← map_mul, neg_mul, mul_inv_cancel₀ hζ, map_neg, map_one]
    rw [mul_sub, mul_one, ← mul_assoc, hC, map_neg]
    ring
  symm
  apply (PowerSeries.eq_inv_iff_mul_eq_one (i_lin_const_nonzero hζ)).mpr
  rw [Hf]
  calc
    _ = (PowerSeries.C (-ζ⁻¹) * PowerSeries.C (-ζ)) *
      (PowerSeries.rescale ζ⁻¹ iMainGeo * (1 - PowerSeries.C ζ⁻¹ * PowerSeries.X)) := by ring
    _ = _ := by rw [H, mul_one, ← map_mul, neg_mul_neg, inv_mul_cancel₀ hζ, map_one]

theorem i_geo_pow_coeff {k : ℕ} (hk : 0 < k) (q : ℕ) :
    PowerSeries.coeff q (iMainGeo ^ k) = ((q + k - 1).choose (k - 1) : ℂ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [iMainGeo, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
  congr 2; omega

theorem i_lin_inv_pow_coeff {ζ : ℂ} (hζ : ζ ≠ 0) {k : ℕ} (hk : 0 < k) (q : ℕ) :
    PowerSeries.coeff q (iLinInv ζ ^ k) =
      (-ζ⁻¹) ^ k * (ζ⁻¹) ^ q * ((q + k - 1).choose (k - 1) : ℂ) := by
  rw [i_lin_inv_formula hζ, mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, i_geo_pow_coeff hk q]
  ring

theorem i_lin_inv_pow_norm {ζ : ℂ} (hζ : ‖ζ‖ = 1) {k : ℕ} (hk : 0 < k) (q : ℕ) :
    ‖PowerSeries.coeff q (iLinInv ζ ^ k)‖ = ((q + k - 1).choose (k - 1) : ℝ) := by
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ; norm_num at hζ
  rw [i_lin_inv_pow_coeff hζ0 hk q]
  simp [norm_pow, norm_inv, norm_neg, hζ]

theorem i_choose_bound {e k q : ℕ} (hk : 0 < k) (hke : k ≤ e) :
    ((q + k - 1).choose (k - 1) : ℝ) ≤ (e : ℝ) ^ (e - 1) * (1 + (q : ℝ)) ^ (e - 1) := by
  have he : 0 < e := hk.trans_le hke
  have hN : q + k - 1 ≤ e * (q + 1) := by
    have H : q ≤ e * q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ e from he)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have heq : 1 ≤ (e : ℝ) * (1 + (q : ℝ)) := by
    have he' : 1 ≤ (e : ℝ) := by exact_mod_cast (show 1 ≤ e from he)
    nlinarith [show 0 ≤ (q : ℝ) by positivity]
  calc
    _ ≤ ((q + k - 1 : ℕ) : ℝ) ^ (k - 1) := by exact_mod_cast Nat.choose_le_pow _ _
    _ ≤ ((e : ℝ) * (1 + (q : ℝ))) ^ (k - 1) := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      have H : ((q + k - 1 : ℕ) : ℝ) ≤ ((e * (q + 1) : ℕ) : ℝ) := by exact_mod_cast hN
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, add_comm (q : ℝ) 1] using H
    _ ≤ ((e : ℝ) * (1 + (q : ℝ))) ^ (e - 1) := pow_le_pow_right₀ heq (by omega)
    _ = _ := by rw [mul_pow]

theorem i_partial_fraction_bound {D F : Polynomial ℂ} {E : PowerSeries ℂ}
    (hD : D ≠ 0) (hEq : (D : PowerSeries ℂ) * E = (F : PowerSeries ℂ))
    {e : ℕ} (he : 0 < e)
    (hroots : ∀ ζ ∈ D.roots, ‖ζ‖ = 1 ∧ D.rootMultiplicity ζ ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ‖PowerSeries.coeff q E‖ ≤ C * (1 + (q : ℝ)) ^ (e - 1) := by
  let s := D.roots.toFinset
  let n : ℂ → ℕ := D.rootMultiplicity
  let g : ℂ → Polynomial ℂ := fun ζ => Polynomial.X - Polynomial.C ζ
  let gi : ℂ → PowerSeries ℂ := iLinInv
  letI : Algebra (Polynomial ℂ) (PowerSeries ℂ) := Polynomial.coeToPowerSeries.ringHom.toAlgebra
  have hroot : ∀ ζ ∈ s, ‖ζ‖ = 1 ∧ n ζ ≤ e := fun ζ hζ =>
    hroots ζ (Multiset.mem_toFinset.mp hζ)
  have hroot0 : ∀ ζ ∈ s, ζ ≠ 0 := by
    intro ζ hζ h0
    have H := (hroot ζ hζ).1
    rw [h0, norm_zero] at H
    exact zero_ne_one H
  have hmonic : ∀ ζ ∈ s, (g ζ).Monic := fun ζ _ => Polynomial.monic_X_sub_C ζ
  have hcop : Set.Pairwise (↑s : Set ℂ) fun ζ θ => IsCoprime (g ζ) (g θ) := by
    intro ζ _ θ _ hne
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
  have hgi : ∀ ζ ∈ s, gi ζ * algebraMap (Polynomial ℂ) (PowerSeries ℂ) (g ζ) = 1 := by
    intro ζ hζ
    change gi ζ * ((g ζ : Polynomial ℂ) : PowerSeries ℂ) = 1
    simpa only [gi, g, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C] using
      i_lin_inv_mul (hroot0 ζ hζ)
  have hlead : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD
  let f := Polynomial.C D.leadingCoeff⁻¹ * F
  obtain ⟨Q, r, hr, hPF⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      (K := PowerSeries ℂ) (s := s) f hmonic hcop n hgi
  have hDfactor : D = Polynomial.C D.leadingCoeff * ∏ ζ ∈ s, g ζ ^ n ζ := by
    conv_lhs => rw [(IsAlgClosed.splits D).eq_prod_roots, Polynomial.prod_multiset_root_eq_finset_root]
  have hDfactor' : (D : PowerSeries ℂ) = PowerSeries.C D.leadingCoeff *
      ∏ ζ ∈ s, ((g ζ : Polynomial ℂ) : PowerSeries ℂ) ^ n ζ := by
    have H := congrArg Polynomial.coeToPowerSeries.ringHom hDfactor
    simpa only [map_mul, map_prod, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C] using H
  let G : PowerSeries ℂ := ∏ ζ ∈ s, ((g ζ : Polynomial ℂ) : PowerSeries ℂ) ^ n ζ
  let I : PowerSeries ℂ := ∏ ζ ∈ s, gi ζ ^ n ζ
  have hIG : I * G = 1 := by
    unfold I G
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro ζ hζ
    rw [← mul_pow]
    change (gi ζ * algebraMap (Polynomial ℂ) (PowerSeries ℂ) (g ζ)) ^ n ζ = 1
    rw [hgi ζ hζ, one_pow]
  have hfE : G * E = (f : PowerSeries ℂ) := by
    have heq : PowerSeries.C D.leadingCoeff * G * E = (F : PowerSeries ℂ) := by
      rw [← hDfactor']
      exact hEq
    calc
      _ = (PowerSeries.C D.leadingCoeff⁻¹ * PowerSeries.C D.leadingCoeff) * (G * E) := by
        rw [← map_mul, inv_mul_cancel₀ hlead, map_one, one_mul]
      _ = PowerSeries.C D.leadingCoeff⁻¹ * (PowerSeries.C D.leadingCoeff * G * E) := by ring
      _ = _ := by rw [heq]; simp [f]
  have hE : E = (f : PowerSeries ℂ) * I := by
    calc
      _ = I * (G * E) := by rw [← mul_assoc, hIG, one_mul]
      _ = _ := by rw [hfE, mul_comm]
  change (f : PowerSeries ℂ) * I = (Q : PowerSeries ℂ) +
    ∑ ζ ∈ s, ∑ j, (r ζ j : PowerSeries ℂ) * gi ζ ^ (j.val + 1) at hPF
  rw [← hE] at hPF
  have hrC : ∀ ζ ∈ s, ∀ j, r ζ j = Polynomial.C ((r ζ j).coeff 0) := by
    intro ζ hζ j
    apply Polynomial.eq_C_of_degree_le_zero
    by_cases h : r ζ j = 0
    · rw [h]; exact Polynomial.degree_zero_le
    · have H := hr ζ hζ j
      change (r ζ j).degree < (Polynomial.X - Polynomial.C ζ).degree at H
      rw [Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree h] at H
      have hd : (r ζ j).natDegree < 1 := by exact_mod_cast H
      exact Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp (by omega)
  have hcoeff : ∀ q : ℕ, PowerSeries.coeff q E = Q.coeff q +
      ∑ ζ ∈ s, ∑ j, (r ζ j).coeff 0 * PowerSeries.coeff q (gi ζ ^ (j.val + 1)) := by
    intro q
    rw [hPF, map_add, map_sum, Polynomial.coeff_coe]
    congr 1
    apply Finset.sum_congr rfl
    intro ζ hζ
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have H := congrArg (fun p : Polynomial ℂ =>
      PowerSeries.coeff q ((p : PowerSeries ℂ) * gi ζ ^ (j.val + 1))) (hrC ζ hζ j)
    simpa only [Polynomial.coe_C, PowerSeries.coeff_C_mul] using H
  let K : ℝ := (e : ℝ) ^ (e - 1)
  let C : ℝ := 1 + ∑ ζ ∈ s, ∑ j, ‖(r ζ j).coeff 0‖ * K
  have hC : 0 < C := by unfold C K; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop Q.natDegree] with q hq
  rw [hcoeff q, Polynomial.coeff_eq_zero_of_natDegree_lt hq, zero_add]
  calc
    _ ≤ ∑ ζ ∈ s, ‖∑ j, (r ζ j).coeff 0 * PowerSeries.coeff q (gi ζ ^ (j.val + 1))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ ζ ∈ s, ∑ j, ‖(r ζ j).coeff 0 * PowerSeries.coeff q (gi ζ ^ (j.val + 1))‖ :=
      Finset.sum_le_sum (fun ζ _ => norm_sum_le _ _)
    _ ≤ ∑ ζ ∈ s, ∑ j, (‖(r ζ j).coeff 0‖ * K) * (1 + (q : ℝ)) ^ (e - 1) := by
      apply Finset.sum_le_sum
      intro ζ hζ
      apply Finset.sum_le_sum
      intro j _
      have hj : j.val + 1 ≤ e := (Nat.succ_le_iff.mpr j.isLt).trans (hroot ζ hζ).2
      have H := i_choose_bound (q := q) (k := j.val + 1) (by omega) hj
      rw [norm_mul, show gi ζ = iLinInv ζ from rfl,
        i_lin_inv_pow_norm (hroot ζ hζ).1 (by omega)]
      calc
        _ ≤ ‖(r ζ j).coeff 0‖ * (K * (1 + (q : ℝ)) ^ (e - 1)) :=
          mul_le_mul_of_nonneg_left H (norm_nonneg _)
        _ = _ := by ring
    _ = (∑ ζ ∈ s, ∑ j, ‖(r ζ j).coeff 0‖ * K) * (1 + (q : ℝ)) ^ (e - 1) := by
      simp_rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)

theorem i_residual_coeff {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (q : ℕ) :
    PowerSeries.coeff q (iResidual w) =
      ((iB w q - iA w * ((q + d - 1).choose (d - 1) : ℝ) : ℝ) : ℂ) := by
  simp only [iResidual, iBPS, map_sub, PowerSeries.coeff_map, iBSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul, i_geo_pow_coeff hd q]
  push_cast; rfl

theorem i_B_remainder_bound {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      |iB w q - iA w * ((q + d - 1).choose (d - 1) : ℝ)| ≤ C * (1 + (q : ℝ)) ^ (d - 2) := by
  have hd' : 0 < d := by omega
  obtain ⟨F, hF⟩ := i_residual_identity hd' w hw
  have hroots : ∀ ζ ∈ (iDResidual w).roots, ‖ζ‖ = 1 ∧ (iDResidual w).rootMultiplicity ζ ≤ d - 1 :=
    fun _ hζ => i_D_residual_roots hd' hw hg hζ
  obtain ⟨C, hC, hbound⟩ := i_partial_fraction_bound (i_D_residual_nonzero hd' hw) hF
    (show 0 < d - 1 by omega) hroots
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with q hq
  rw [i_residual_coeff hd' w q, Complex.norm_real, Real.norm_eq_abs,
    show d - 1 - 1 = d - 2 by omega] at hq
  exact hq

/-- Math Workspace anchor: h-bc9bc5cff206ea51 -/
theorem i_B_remainder_bigO {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    (fun q : ℕ => iB w q - iA w * ((q + d - 1).choose (d - 1) : ℝ)) =O[atTop]
      (fun q : ℕ => (1 + (q : ℝ)) ^ (d - 2)) := by
  obtain ⟨C, _, hC⟩ := i_B_remainder_bound hd w hw hg
  apply IsBigO.of_bound C
  filter_upwards [hC] with q hq
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1 + (q : ℝ)) ^ (d - 2) by positivity)] using hq

theorem i_shift_choose_limit (k : ℕ) :
    Tendsto (fun q : ℕ => ((q + k).choose k : ℝ) / (q : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  have he : (fun q : ℕ => ((q + k).choose k : ℝ) / (q : ℝ) ^ k) ~[atTop]
      (fun q : ℕ => (((q + k : ℕ) : ℝ) ^ k / (k.factorial : ℝ)) / (q : ℝ) ^ k) :=
    ((isEquivalent_choose k).comp_tendsto (tendsto_add_atTop_nat k)).div IsEquivalent.refl
  apply he.tendsto_nhds_iff.mpr
  have hi : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have H1 : Tendsto (fun q : ℕ => 1 + (k : ℝ) * (q : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul (k : ℝ))
  have H := (H1.pow k).div_const (k.factorial : ℝ)
  simp only [one_pow] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have Hfrac : 1 + (k : ℝ) * (q : ℝ)⁻¹ = ((q : ℝ) + (k : ℝ)) / (q : ℝ) := by
    field_simp
  rw [Hfrac, div_pow, Nat.cast_add]
  ring

theorem i_B_remainder_littleO {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    (fun q : ℕ => iB w q - iA w * ((q + d - 1).choose (d - 1) : ℝ)) =o[atTop]
        (fun q : ℕ => (q : ℝ) ^ (d - 1)) := by
  have hO : (fun q : ℕ => (1 + (q : ℝ)) ^ (d - 2)) =O[atTop] (fun q : ℕ => (q : ℝ) ^ (d - 2)) := by
    apply IsBigO.of_bound ((2 : ℝ) ^ (d - 2))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    have H : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have ho : (fun q : ℕ => (q : ℝ) ^ (d - 2)) =o[atTop] (fun q : ℕ => (q : ℝ) ^ (d - 1)) :=
    (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show d - 2 < d - 1 by omega)).comp_tendsto
      tendsto_natCast_atTop_atTop
  exact (i_B_remainder_bigO hd w hw hg).trans_isLittleO (hO.trans_isLittleO ho)

/-- Math Workspace anchor: h-bc9bc5cff206ea51 -/
theorem i_B_asymptotic_limit {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    Tendsto (fun q : ℕ => iB w q / (q : ℝ) ^ (d - 1)) atTop (𝓝 (iK w)) := by
  have herr := (i_B_remainder_littleO hd w hw hg).tendsto_div_nhds_zero
  have hm := (i_shift_choose_limit (d - 1)).const_mul (iA w)
  have hm' : Tendsto (fun q : ℕ => iA w * ((q + d - 1).choose (d - 1) : ℝ) / (q : ℝ) ^ (d - 1))
      atTop (𝓝 (iK w)) := by
    have he : (fun q : ℕ => iA w * (((q + (d - 1)).choose (d - 1) : ℝ) / (q : ℝ) ^ (d - 1))) =
        (fun q : ℕ => iA w * ((q + d - 1).choose (d - 1) : ℝ) / (q : ℝ) ^ (d - 1)) := by
      funext q
      rw [show q + (d - 1) = q + d - 1 by omega]
      ring
    rw [he] at hm
    simpa [iK, div_eq_mul_inv] using hm
  have H := herr.add hm'
  simp only [zero_add] at H
  apply H.congr'
  exact Eventually.of_forall (fun q => by ring)

theorem i_B_asymptotic_equiv {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    (fun q : ℕ => iB w q) ~[atTop] (fun q : ℕ => iK w * (q : ℝ) ^ (d - 1)) := by
  have hK := i_K_positive hw
  have hn : ∀ᶠ q : ℕ in atTop, iK w * (q : ℝ) ^ (d - 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    exact (mul_pos hK (pow_pos (Nat.cast_pos.mpr (show 0 < q from hq)) _)).ne'
  rw [isEquivalent_iff_tendsto_one hn]
  have H : Tendsto (fun q : ℕ => (iB w q / (q : ℝ) ^ (d - 1)) / iK w) atTop (𝓝 1) := by
    simpa [hK.ne'] using (i_B_asymptotic_limit hd w hw hg).div_const (iK w)
  apply H.congr'
  exact Eventually.of_forall (fun q => by simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev]; ring)

/-- Math Workspace anchor: h-bc9bc5cff206ea51 -/
theorem integer_weighted_highdim_count_complete {d : ℕ} (hd : 2 ≤ d) (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) :
    (∃ F : Polynomial ℂ, (iDResidual w : PowerSeries ℂ) * iResidual w = (F : PowerSeries ℂ)) ∧
    (∀ ζ ∈ (iDResidual w).roots, ‖ζ‖ = 1 ∧ (iDResidual w).rootMultiplicity ζ ≤ d - 1) ∧
    (fun q : ℕ => iB w q - iA w * ((q + d - 1).choose (d - 1) : ℝ)) =O[atTop]
      (fun q : ℕ => (1 + (q : ℝ)) ^ (d - 2)) ∧
    Tendsto (fun q : ℕ => iB w q / (q : ℝ) ^ (d - 1)) atTop (𝓝 (iK w)) ∧
    (fun q : ℕ => iB w q) ~[atTop] (fun q : ℕ => iK w * (q : ℝ) ^ (d - 1)) ∧
    iK w = (1/2 : ℝ) ^ d / (((d - 1).factorial : ℝ) * ∏ i, (w i : ℝ)) ∧ 0 < iK w :=
  ⟨i_residual_identity (by omega) w hw, fun _ hζ => i_D_residual_roots (by omega) hw hg hζ,
    i_B_remainder_bigO hd w hw hg, i_B_asymptotic_limit hd w hw hg, i_B_asymptotic_equiv hd w hw hg,
    by unfold iK iA; simp [div_eq_mul_inv, mul_inv_rev]; ring, i_K_positive hw⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedCountAsymptotic

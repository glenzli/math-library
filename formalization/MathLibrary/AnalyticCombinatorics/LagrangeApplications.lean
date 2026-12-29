import MathLibrary.AnalyticCombinatorics.LagrangeInversion
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators PowerSeries
local notation "PS" => PowerSeries ℚ
local notation "Dq" => PowerSeries.derivative ℚ
local notation "x" => (PowerSeries.X : PS)

-- Mathlib's nil is the leaf and a Unit-labeled node is an internal vertex.
/-- Math Workspace anchor: h-259888ba3ff38a1a -/
def actualBinaryTrees (n : ℕ) := Tree.treesOfNumNodesEq n

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem actualBinaryTrees_exact (n : ℕ) (t : Tree Unit) :
    t ∈ actualBinaryTrees n ↔ t.numNodes=n := Tree.mem_treesOfNumNodesEq

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
noncomputable def binaryTreeOGF : PS := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem binaryTreeOGF_count (n : ℕ) :
    coeff n binaryTreeOGF = ((actualBinaryTrees n).card:ℚ) := by
  rw [binaryTreeOGF,coeff_map,catalanSeries_coeff,actualBinaryTrees,
    Tree.treesOfNumNodesEq_card_eq_catalan]
  rfl

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem binaryTreeOGF_equation : binaryTreeOGF = 1+x*binaryTreeOGF^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add,map_mul,map_pow,PowerSeries.map_X,map_one] at h
  change binaryTreeOGF^2*x+1=binaryTreeOGF at h
  calc
    _ = binaryTreeOGF^2*x+1 := h.symm
    _ = _ := by ring

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem binaryTreeOGF_constant : binaryTreeOGF.constantCoeff=1 := by
  rw [←coeff_zero_eq_constantCoeff,binaryTreeOGF_count,actualBinaryTrees,Tree.treesOfNumNodesEq_zero,
    Finset.card_singleton,Nat.cast_one]

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem coeff_one_add_X_pow_rational (n k : ℕ) :
    coeff k ((1+x)^n)=((n.choose k):ℚ) := by
  simpa only [Polynomial.coeff_coe,Polynomial.coe_one,Polynomial.coe_X,
    Polynomial.coe_add,Polynomial.coe_pow] using
    (show coeff k (((1+Polynomial.X)^n : Polynomial ℚ) : PS)=(n.choose k : ℚ) by
      rw [Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow])

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem lagrange_subst_one_add_X_pow (W : PS) (hW : W.constantCoeff=0) (d : ℕ) :
    ((1+x)^d).subst W=(1+W)^d := by
  let h := HasSubst.of_constantCoeff_zero' hW
  rw [subst_pow h,subst_add h,subst_X h]
  have hm : PowerSeries.subst W (1 : PS) = 1 := by rw [←coe_substAlgHom h,map_one]
  rw [hm]

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem binaryTreeOGF_shift : (binaryTreeOGF-1).constantCoeff=0 ∧
    binaryTreeOGF-1 = x*(((1+x)^2).subst (binaryTreeOGF-1)) := by
  have hW : (binaryTreeOGF-1).constantCoeff=0 := by rw [map_sub,binaryTreeOGF_constant,map_one,sub_self]
  refine ⟨hW,?_⟩
  rw [lagrange_subst_one_add_X_pow _ hW]
  calc
    _ = (1+x*binaryTreeOGF^2)-1 := congrArg (fun y : PS => y-1) binaryTreeOGF_equation
    _ = _ := by ring

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem catalan_lagrange_coeff (n : ℕ) (hn : 0<n) :
    coeff n binaryTreeOGF = (n:ℚ)⁻¹*((2*n).choose (n-1):ℚ) := by
  obtain ⟨hW,he⟩ := binaryTreeOGF_shift
  have hPhi : ((1+x)^2).constantCoeff ≠ 0 := by
    rw [map_pow,map_add,map_one,constantCoeff_X,add_zero,one_pow]; norm_num
  have h := lagrange_inversion_powers ((1+x)^2) (binaryTreeOGF-1) hPhi hW he n 1 hn (by decide)
  rw [pow_one, if_pos (by omega), Nat.cast_one,one_div,←pow_mul,coeff_one_add_X_pow_rational,
    map_sub, coeff_one,if_neg (by omega),sub_zero] at h
  exact h

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem catalan_binomial_ratio (n : ℕ) (hn : 0<n) :
    (n:ℚ)⁻¹*((2*n).choose (n-1):ℚ)=((n:ℚ)+1)⁻¹*((2*n).choose n:ℚ) := by
  have hh := Nat.choose_succ_right_eq (2*n) (n-1)
  rw [show n-1+1=n by omega,show 2*n-(n-1)=n+1 by omega] at hh
  have hc := congrArg (fun t : ℕ => (t:ℚ)) hh
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hc
  field_simp
  linarith

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem binary_tree_count_lagrange (n : ℕ) (hn : 0<n) :
    ((actualBinaryTrees n).card:ℚ) = (n:ℚ)⁻¹*((2*n).choose (n-1):ℚ) ∧
    ((actualBinaryTrees n).card:ℚ) = ((n:ℚ)+1)⁻¹*((2*n).choose n:ℚ) := by
  rw [←binaryTreeOGF_count,catalan_lagrange_coeff n hn]
  exact ⟨rfl,catalan_binomial_ratio n hn⟩

/-- Math Workspace anchor: h-259888ba3ff38a1a -/
theorem binary_tree_zero : actualBinaryTrees 0={Tree.nil} := Tree.treesOfNumNodesEq_zero

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
noncomputable def exercisePhi : PS := 1+C 2*x
/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
noncomputable def exerciseF : PS := 1+x^2+x^3
/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
noncomputable def exerciseW : PS := lagrangeSolution exercisePhi

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exercisePhi_subst (W : PS) (hW : W.constantCoeff=0) :
    exercisePhi.subst W=1+C 2*W := by
  let h := HasSubst.of_constantCoeff_zero' hW
  rw [exercisePhi,subst_add h,subst_mul h,subst_C,subst_X h,
    ←coe_substAlgHom h,map_one]
  rfl

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseF_subst (W : PS) (hW : W.constantCoeff=0) :
    exerciseF.subst W=1+W^2+W^3 := by
  let h := HasSubst.of_constantCoeff_zero' hW
  rw [exerciseF,subst_add h,subst_add h,subst_pow h,subst_pow h,subst_X h,
    ←coe_substAlgHom h,map_one]

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseW_constant : exerciseW.constantCoeff=0 := lagrangeSolution_constant _
/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseW_equation : exerciseW=x*(1+C 2*exerciseW) := by
  have h := lagrangeSolution_equation exercisePhi
  change exerciseW=x*(exercisePhi.subst exerciseW) at h
  rwa [exercisePhi_subst _ exerciseW_constant] at h

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseW_unique (W : PS) (h : W=x*(1+C 2*W)) : W=exerciseW := by
  have hz : W.constantCoeff=0 := by
    exact (congrArg constantCoeff h).trans (by rw [map_mul,constantCoeff_X,zero_mul])
  exact lagrangeSolution_unique exercisePhi W hz (by rwa [exercisePhi_subst W hz])

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exercisePhi_four :
    exercisePhi^4 = 1+C 8*x+C 24*x^2+C 32*x^3+C 16*x^4 := by
  unfold exercisePhi
  simp only [map_ofNat]
  ring

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseF_derivative : Dq exerciseF=C 2*x+C 3*x^2 := by
  unfold exerciseF
  rw [map_add,map_add,PowerSeries.derivative_pow,PowerSeries.derivative_pow,
    Derivation.map_one_eq_zero,zero_add]
  norm_num [map_ofNat,derivative_X]

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exercisePhi_four_coeffTwo : coeff 2 (exercisePhi^4)=24 := by
  rw [exercisePhi_four]
  norm_num [map_add,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow]
/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exercisePhi_four_coeffOne : coeff 1 (exercisePhi^4)=8 := by
  rw [exercisePhi_four]
  norm_num [map_add,coeff_one,coeff_C_mul,coeff_X,coeff_X_pow]
/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseLagrange_numerator :
    coeff 3 (Dq exerciseF*exercisePhi^4)=72 := by
  rw [exerciseF_derivative,add_mul,map_add,mul_assoc,coeff_C_mul,
    ←pow_one x,coeff_X_pow_mul',if_pos (by decide),show 3-1=2 by decide,pow_one,
    exercisePhi_four_coeffTwo,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_pos (by decide),
    show 3-2=1 by decide,exercisePhi_four_coeffOne]
  norm_num

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseLagrange_value :
    coeff 4 (1+exerciseW^2+exerciseW^3)=18 := by
  have hPhi : exercisePhi.constantCoeff≠0 := by
    rw [exercisePhi,map_add,map_mul,map_one,constantCoeff_X,mul_zero,add_zero]
    norm_num
  have h := lagrange_inversion_general exercisePhi exerciseW exerciseF hPhi exerciseW_constant
    (lagrangeSolution_equation exercisePhi) 4 (by decide)
  rw [exerciseF_subst _ exerciseW_constant,show 4-1=3 by decide,exerciseLagrange_numerator] at h
  norm_num at h ⊢
  exact h

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
noncomputable def geometricTwo : PS := PowerSeries.rescale 2 (PowerSeries.mk 1)

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem geometricTwo_coeff (n : ℕ) : coeff n geometricTwo=2^n := by
  rw [geometricTwo,coeff_rescale,coeff_mk]
  simp

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem geometricTwo_inverse : geometricTwo*(1-C 2*x)=1 := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,mul_one,map_sub,mul_comm (C 2) x,←mul_assoc,coeff_mul_C]
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,mul_zero,
      ←coeff_zero_eq_constantCoeff,geometricTwo_coeff,coeff_one]
            norm_num
  | succ n =>
    rw [coeff_succ_mul_X,geometricTwo_coeff,geometricTwo_coeff,pow_succ,coeff_one,if_neg (by omega)]
    ring

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem geometricTwo_power_coeff (d n : ℕ) :
    coeff n (geometricTwo^(d+1))=2^n*((d+n).choose d:ℚ) := by
  rw [geometricTwo,←coe_rescaleAlgHom,←map_pow,coe_rescaleAlgHom,coeff_rescale,
    mk_one_pow_eq_mk_choose_add,coeff_mk]

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseW_rational : exerciseW=x*geometricTwo ∧
    geometricTwo=(1-C 2*x)⁻¹ := by
  have hC : (1-C 2*x).constantCoeff ≠ 0 := by
    rw [map_sub,map_one,map_mul,constantCoeff_X,mul_zero,sub_zero]
    norm_num
  have hu : geometricTwo=(1-C 2*x)⁻¹ := by
    have hh := (PowerSeries.eq_mul_inv_iff_mul_eq hC).mpr geometricTwo_inverse
    simpa using hh
  have hg : x*geometricTwo=x*(1+C 2*(x*geometricTwo)) := by
    have h := geometricTwo_inverse
    rw [mul_sub,mul_one] at h
    have hh : geometricTwo=1+C 2*(x*geometricTwo) := by
      calc
        _ = 1+geometricTwo*(C 2*x) := sub_eq_iff_eq_add.mp h
        _ = _ := by ring
    exact congrArg (fun y : PS => x*y) hh
  exact ⟨(exerciseW_unique _ hg).symm,hu⟩

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseRational_square : coeff 4 (exerciseW^2)=12 := by
  rw [exerciseW_rational.1,mul_pow,coeff_X_pow_mul',if_pos (by decide),
    show 4-2=2 by decide,show 2=1+1 by decide,geometricTwo_power_coeff]
  norm_num [Nat.choose]

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseRational_cube : coeff 4 (exerciseW^3)=6 := by
  rw [exerciseW_rational.1,mul_pow,coeff_X_pow_mul',if_pos (by decide),
    show 4-3=1 by decide,show 3=2+1 by decide,geometricTwo_power_coeff]
  norm_num [Nat.choose]

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseRational_value : coeff 4 (1+exerciseW^2+exerciseW^3)=18 := by
  rw [map_add,map_add,coeff_one,if_neg (by decide),zero_add,exerciseRational_square,exerciseRational_cube]
  norm_num

/-- Math Workspace anchor: h-d0dfc36b66d78e61 -/
theorem exerciseConstant_value : coeff 0 (1+exerciseW^2+exerciseW^3)=1 := by
  rw [coeff_zero_eq_constantCoeff,map_add,map_add,map_pow,map_pow,map_one,exerciseW_constant]
  norm_num

end MathLibrary.AnalyticCombinatorics

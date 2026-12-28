import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.CETripleAugmentation

open scoped TensorProduct Matrix
open UniversalEnvelopingAlgebra
noncomputable section
variable (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L]

abbrev U := UniversalEnvelopingAlgebra k L
abbrev W (n : ℕ) := ⋀[k]^n L
abbrev K (n : ℕ) := U k L ⊗[k] W k L n

def eps : U k L →ₐ[k] k := UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ k)

theorem eps_ι (x : L) : eps k L (ι k x) = 0 :=
  UniversalEnvelopingAlgebra.lift_ι_apply k _ x

def wedge (x y : L) : W k L 2 := exteriorPower.ιMulti k 2 ![x,y]

theorem wedge_add_left (x y z : L) :
    wedge k L (x+y) z = wedge k L x z + wedge k L y z := by
  exact (exteriorPower.ιMulti k 2).map_vecCons_add ![z] x y

theorem wedge_smul_left (a : k) (x y : L) :
    wedge k L (a • x) y = a • wedge k L x y := by
  exact (exteriorPower.ιMulti k 2).map_vecCons_smul ![y] a x

theorem wedge_self (x : L) : wedge k L x x = 0 :=
  (exteriorPower.ιMulti k 2).map_eq_zero_of_eq ![x,x] (by rfl : ![x,x] 0 = ![x,x] 1) (by decide)

theorem wedge_swap (x y : L) : wedge k L y x = -wedge k L x y := by
  have h := (exteriorPower.ιMulti k 2).map_swap ![x,y] (i:=0) (j:=1) (by decide)
  convert h using 1

theorem wedge_add_right (x y z : L) :
    wedge k L x (y+z) = wedge k L x y + wedge k L x z := by
  rw [wedge_swap k L (y+z) x,wedge_add_left,neg_add,
    wedge_swap k L y x,wedge_swap k L z x]

theorem wedge_smul_right (a : k) (x y : L) :
    wedge k L x (a • y) = a • wedge k L x y := by
  rw [wedge_swap k L (a • y) x,wedge_smul_left,← smul_neg,wedge_swap k L y x]

theorem wedge_zero_left (y : L) : wedge k L 0 y = 0 := by
  simpa using wedge_smul_left k L (0:k) (0:L) y

theorem wedge_neg_left (x y : L) : wedge k L (-x) y = -wedge k L x y := by
  simpa using wedge_smul_left k L (-1:k) x y

/-- The three signed bracket terms for the actual exterior square. -/
def bracketTriple (x y z : L) : W k L 2 :=
  -wedge k L ⁅x,y⁆ z + wedge k L ⁅x,z⁆ y - wedge k L ⁅y,z⁆ x

theorem bracketTriple_smul₀ (r : k) (x y z : L) :
    bracketTriple k L (r • x) y z = r • bracketTriple k L x y z := by
  simp [bracketTriple,smul_lie,wedge_smul_left,wedge_smul_right,smul_add,smul_sub]

theorem bracketTriple_smul₁ (r : k) (x y z : L) :
    bracketTriple k L x (r • y) z = r • bracketTriple k L x y z := by
  simp [bracketTriple,smul_lie,lie_smul,wedge_smul_left,wedge_smul_right,smul_add,smul_sub]

theorem bracketTriple_smul₂ (r : k) (x y z : L) :
    bracketTriple k L x y (r • z) = r • bracketTriple k L x y z := by
  simp [bracketTriple,lie_smul,wedge_smul_left,wedge_smul_right,smul_add,smul_sub]

/-- The six terms at the unit coefficient in the actual enveloping algebra. -/
def unitTriple (x y z : L) : K k L 2 :=
  (ι k x ⊗ₜ[k] wedge k L y z) - (ι k y ⊗ₜ[k] wedge k L x z) +
    (ι k z ⊗ₜ[k] wedge k L x y) + ((1 : U k L) ⊗ₜ[k] bracketTriple k L x y z)

theorem unitTriple_xxy (x y : L) : unitTriple k L x x y = 0 := by
  simp [unitTriple,bracketTriple,wedge_self,wedge_zero_left]

theorem unitTriple_xyx (x y : L) : unitTriple k L x y x = 0 := by
  rw [unitTriple,bracketTriple,lie_self,wedge_zero_left,add_zero]
  rw [← lie_skew x y,wedge_neg_left,wedge_self,wedge_swap k L x y]
  simp [TensorProduct.tmul_neg]

theorem unitTriple_xyy (x y : L) : unitTriple k L x y y = 0 := by
  simp [unitTriple,bracketTriple,wedge_self,wedge_zero_left]

def unitAlt3 : L [⋀^Fin 3]→ₗ[k] K k L 2 where
  toFun v := unitTriple k L (v 0) (v 1) (v 2)
  map_update_add' v i x y := by
    have h01 : (0:Fin 3) ≠ 1 := by omega
    have h02 : (0:Fin 3) ≠ 2 := by omega
    have h12 : (1:Fin 3) ≠ 2 := by omega
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> simp only [unitTriple,Function.update_self,Function.update_of_ne h01,
      Function.update_of_ne h01.symm,Function.update_of_ne h02,Function.update_of_ne h02.symm,
      Function.update_of_ne h12,Function.update_of_ne h12.symm] <;>
      simp [bracketTriple,add_lie,lie_add,wedge_add_left,
      wedge_add_right,TensorProduct.add_tmul,TensorProduct.tmul_add,TensorProduct.tmul_sub,
      TensorProduct.tmul_neg] <;> abel
  map_update_smul' v i a x := by
    have h01 : (0:Fin 3) ≠ 1 := by omega
    have h02 : (0:Fin 3) ≠ 2 := by omega
    have h12 : (1:Fin 3) ≠ 2 := by omega
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> simp only [unitTriple,Function.update_self,Function.update_of_ne h01,
      Function.update_of_ne h01.symm,Function.update_of_ne h02,Function.update_of_ne h02.symm,
      Function.update_of_ne h12,Function.update_of_ne h12.symm] <;>
      simp [bracketTriple_smul₀,
      bracketTriple_smul₁,bracketTriple_smul₂,wedge_smul_left,
      wedge_smul_right,TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_sub,smul_add]
  map_eq_zero_of_eq' v i j heq hne := by
    change unitTriple k L (v 0) (v 1) (v 2) = 0
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
    · exact (hne rfl).elim
    · change v 0 = v 1 at heq
      rw [heq]; exact unitTriple_xxy k L _ _
    · change v 0 = v 2 at heq
      rw [heq]; exact unitTriple_xyx k L _ _
    · change v 1 = v 0 at heq
      rw [heq]; exact unitTriple_xxy k L _ _
    · exact (hne rfl).elim
    · change v 1 = v 2 at heq
      rw [heq]; exact unitTriple_xyy k L _ _
    · change v 2 = v 0 at heq
      rw [heq]; exact unitTriple_xyx k L _ _
    · change v 2 = v 1 at heq
      rw [heq]; exact unitTriple_xyy k L _ _
    · exact (hne rfl).elim


def unitD3 : W k L 3 →ₗ[k] K k L 2 :=
  exteriorPower.alternatingMapLinearEquiv (unitAlt3 k L)

theorem unitD3_wedge (x y z : L) :
    unitD3 k L (exteriorPower.ιMulti k 3 ![x,y,z]) = unitTriple k L x y z := by
  rw [unitD3,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

def mulTensor (a : U k L) (n : ℕ) : K k L n →ₗ[k] K k L n :=
  TensorProduct.map (LinearMap.mulLeft k a) (LinearMap.id : W k L n →ₗ[k] W k L n)

theorem mulTensor_tmul (a b : U k L) (n : ℕ) (w : W k L n) :
    mulTensor k L a n (b ⊗ₜ[k] w) = (a*b) ⊗ₜ[k] w := rfl

theorem mulTensor_add (a b : U k L) (n : ℕ) :
    mulTensor k L (a+b) n = mulTensor k L a n + mulTensor k L b n := by
  apply TensorProduct.ext'
  intro x w
  simp only [mulTensor_tmul,LinearMap.add_apply,add_mul,TensorProduct.add_tmul]

theorem mulTensor_smul (r : k) (a : U k L) (n : ℕ) :
    mulTensor k L (r • a) n = r • mulTensor k L a n := by
  apply TensorProduct.ext'
  intro x w
  simp only [mulTensor_tmul,LinearMap.smul_apply,smul_mul_assoc,TensorProduct.smul_tmul']

def d3Bilinear : U k L →ₗ[k] W k L 3 →ₗ[k] K k L 2 :=
  LinearMap.mk₂ k
    (fun (a : U k L) (w : W k L 3) => mulTensor k L a 2 (unitD3 k L w))
    (fun a b w => by dsimp only; rw [mulTensor_add]; rfl)
    (fun r a w => by dsimp only; rw [mulTensor_smul]; rfl)
    (fun a u v => by dsimp only; rw [map_add,map_add]) (fun a r w => by dsimp only; rw [map_smul,map_smul])

def d3 : K k L 3 →ₗ[k] K k L 2 := TensorProduct.lift (d3Bilinear k L)

theorem d3_tmul (a : U k L) (w : W k L 3) :
    d3 k L (a ⊗ₜ[k] w) = mulTensor k L a 2 (unitD3 k L w) := by
  exact TensorProduct.lift.tmul (f' := d3Bilinear k L) a w

theorem d3_six_terms (a : U k L) (x y z : L) :
    d3 k L (a ⊗ₜ[k] exteriorPower.ιMulti k 3 ![x,y,z]) =
      ((a * ι k x) ⊗ₜ[k] wedge k L y z) -
      ((a * ι k y) ⊗ₜ[k] wedge k L x z) +
      ((a * ι k z) ⊗ₜ[k] wedge k L x y) -
      (a ⊗ₜ[k] wedge k L ⁅x,y⁆ z) +
      (a ⊗ₜ[k] wedge k L ⁅x,z⁆ y) -
      (a ⊗ₜ[k] wedge k L ⁅y,z⁆ x) := by
  rw [d3_tmul,unitD3_wedge,unitTriple,map_add,map_add,map_sub]
  rw [mulTensor_tmul,mulTensor_tmul,mulTensor_tmul,mulTensor_tmul,mul_one]
  rw [bracketTriple,TensorProduct.tmul_sub,TensorProduct.tmul_add,TensorProduct.tmul_neg]
  abel

/-- Evaluation through actual UEA augmentation, the underlying trivial coefficient base change. -/
def augEval (n : ℕ) : K k L n →ₗ[k] W k L n :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a w => eps k L a • w)
    (fun a b w => by simp [add_smul]) (fun r a w => by simp [smul_eq_mul,mul_smul])
    (fun a u v => smul_add _ _ _) (fun r a w => smul_comm _ _ _))

theorem augEval_tmul (n : ℕ) (a : U k L) (w : W k L n) :
    augEval k L n (a ⊗ₜ[k] w) = eps k L a • w := rfl

def embedW (n : ℕ) : W k L n →ₗ[k] K k L n :=
  TensorProduct.mk k _ _ 1

theorem embedW_apply (n : ℕ) (w : W k L n) :
    embedW k L n w = (1 : U k L) ⊗ₜ[k] w := rfl

theorem augEval_embedW (n : ℕ) (w : W k L n) :
    augEval k L n (embedW k L n w) = w := by
  change augEval k L n ((1:U k L) ⊗ₜ[k] w) = w
  simp [augEval_tmul]

/-- Actual balancing relations for tensoring by the one-dimensional right
augmentation module, after the canonical identification k⊗k K ≃ K. -/
def balancedRel (n : ℕ) : Submodule k (K k L n) :=
  Submodule.span k { t | ∃ (a b : U k L) (w : W k L n),
    t = ((a*b) ⊗ₜ[k] w) - eps k L a • (b ⊗ₜ[k] w) }

theorem balancedRel_le_ker (n : ℕ) :
    balancedRel k L n ≤ LinearMap.ker (augEval k L n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,w,rfl⟩
  simp [augEval_tmul,mul_smul]

theorem augEval_difference_mem (n : ℕ) (t : K k L n) :
    t - embedW k L n (augEval k L n t) ∈ balancedRel k L n := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    rw [augEval_tmul,map_smul]
    change (a ⊗ₜ[k] w) - eps k L a • ((1 : U k L) ⊗ₜ[k] w) ∈ _
    apply Submodule.subset_span
    exact ⟨a,1,w,by rw [mul_one]⟩
  | add t s ht hs =>
    rw [map_add,map_add]
    convert Submodule.add_mem _ ht hs using 1
    abel

theorem balancedRel_eq_ker (n : ℕ) :
    balancedRel k L n = LinearMap.ker (augEval k L n) := by
  apply le_antisymm (balancedRel_le_ker k L n)
  intro t ht
  have h := augEval_difference_mem k L n t
  rw [LinearMap.mem_ker.mp ht,map_zero,sub_zero] at h
  exact h

theorem augEval_surj (n : ℕ) : Function.Surjective (augEval k L n) :=
  fun w => ⟨embedW k L n w,augEval_embedW k L n w⟩

/-- Actual quotient by the balanced relation is exactly the exterior power. -/
def trivialTensorIso (n : ℕ) : (K k L n ⧸ balancedRel k L n) ≃ₗ[k] W k L n :=
  (Submodule.quotEquivOfEq _ _ (balancedRel_eq_ker k L n)).trans
    ((augEval k L n).quotKerEquivOfSurjective (augEval_surj k L n))

theorem trivialTensorIso_mk (n : ℕ) (t : K k L n) :
    trivialTensorIso k L n (Submodule.Quotient.mk t) = augEval k L n t := by
  rw [trivialTensorIso,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem aug_d3_six_terms (a : U k L) (x y z : L) :
    augEval k L 2 (d3 k L (a ⊗ₜ[k] exteriorPower.ιMulti k 3 ![x,y,z])) =
      eps k L a • bracketTriple k L x y z := by
  rw [d3_six_terms]
  simp only [map_sub,map_add,augEval_tmul,map_mul,eps_ι,mul_zero,zero_smul,sub_self,zero_add,zero_sub,
    bracketTriple,smul_sub,smul_add,smul_neg]

def bracketAlt : L [⋀^Fin 2]→ₗ[k] L where
  toFun v := ⁅v 0,v 1⁆
  map_update_add' v i x y := by
    fin_cases i <;> simp [Function.update,add_lie,lie_add]
  map_update_smul' v i a x := by
    fin_cases i <;> simp [Function.update,smul_lie,lie_smul]
  map_eq_zero_of_eq' v i j heq hne := by
    fin_cases i <;> fin_cases j <;> simp_all

def reducedD2 : W k L 2 →ₗ[k] L :=
  -exteriorPower.alternatingMapLinearEquiv (bracketAlt k L)

theorem reducedD2_wedge (x y : L) : reducedD2 k L (wedge k L x y) = -⁅x,y⁆ := by
  simp [reducedD2,wedge,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,bracketAlt]

/-- The actual degree-two textbook CE expression before trivial base change. -/
def d2Value (a : U k L) (x y : L) : K k L 1 :=
  ((a * ι k x) ⊗ₜ[k] (exteriorPower.oneEquiv k L).symm y) -
    ((a * ι k y) ⊗ₜ[k] (exteriorPower.oneEquiv k L).symm x) -
    (a ⊗ₜ[k] (exteriorPower.oneEquiv k L).symm ⁅x,y⁆)

theorem reducedD2_from_formula (a : U k L) (x y : L) :
    exteriorPower.oneEquiv k L (augEval k L 1 (d2Value k L a x y)) =
      eps k L a • reducedD2 k L (wedge k L x y) := by
  simp only [d2Value,map_sub,augEval_tmul,map_mul,eps_ι,mul_zero,zero_smul,
    sub_self,zero_sub,map_neg,map_smul,LinearEquiv.apply_symm_apply,reducedD2_wedge,smul_neg]

theorem nested_brackets (x y z : L) :
    reducedD2 k L (bracketTriple k L x y z) =
      ⁅⁅x,y⁆,z⁆ - ⁅⁅x,z⁆,y⁆ + ⁅⁅y,z⁆,x⁆ := by
  simp [bracketTriple,reducedD2_wedge]
  abel

theorem jacobi_cancel (x y z : L) :
    ⁅⁅x,y⁆,z⁆ - ⁅⁅x,z⁆,y⁆ + ⁅⁅y,z⁆,x⁆ = 0 := by
  rw [lie_lie x y z,← lie_skew ⁅x,z⁆ y,← lie_skew ⁅y,z⁆ x]
  abel

theorem reduced_d_square (a : U k L) (x y z : L) :
    reducedD2 k L (augEval k L 2
      (d3 k L (a ⊗ₜ[k] exteriorPower.ιMulti k 3 ![x,y,z]))) = 0 := by
  rw [aug_d3_six_terms,map_smul,nested_brackets,jacobi_cancel,smul_zero]

/-- The actual induced degree-three differential after base change. -/
def reducedD3 : W k L 3 →ₗ[k] W k L 2 :=
  (augEval k L 2).comp ((d3 k L).comp (embedW k L 3))

theorem reducedD3_wedge (x y z : L) :
    reducedD3 k L (exteriorPower.ιMulti k 3 ![x,y,z]) = bracketTriple k L x y z := by
  rw [reducedD3,LinearMap.comp_apply,LinearMap.comp_apply,embedW_apply,
    aug_d3_six_terms,map_one,one_smul]

theorem reducedD3_compat_wedge (a : U k L) (x y z : L) :
    augEval k L 2 (d3 k L (a ⊗ₜ[k] exteriorPower.ιMulti k 3 ![x,y,z])) =
      reducedD3 k L (augEval k L 3 (a ⊗ₜ[k] exteriorPower.ιMulti k 3 ![x,y,z])) := by
  rw [aug_d3_six_terms,augEval_tmul,map_smul,reducedD3_wedge]

theorem reducedD_square : (reducedD2 k L).comp (reducedD3 k L) = 0 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1,v 2] := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> rfl
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,LinearMap.zero_apply]
  conv_lhs => rw [hv]
  rw [reducedD3_wedge,nested_brackets,jacobi_cancel]

end
end MathLibrary.HomologicalAlgebra.CETripleAugmentation

import MathLibrary.HomologicalAlgebra.CyclicOrbitHomology
import MathLibrary.HomologicalAlgebra.CharacteristicTwoHochschildOrbit
import Mathlib.Tactic

/-! # The xy,yx primitive orbit in characteristic two

The actual orbit has two words and repetition count one. Calculate
both matrices on its true two-coordinate model and prove vanishing of
the actual small periodic complex homology in every integer degree.
This does not assert a new comparison of the full normalized mixed
bar complex with the small mixed model. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped BigOperators
namespace MathLibrary.HomologicalAlgebra.CharacteristicTwoOrbitPeriodic
open CyclicOrbitHomology CategoryTheory CategoryTheory.Limits

noncomputable section
universe u
abbrev x : ULift.{u} Bool := ⟨false⟩
abbrev y : ULift.{u} Bool := ⟨true⟩
abbrev w := ([x,y] : List (ULift.{u} Bool))
theorem w_pos : 0 < w.{u}.length := by decide

/-- The least genuine positive rotation period is two, not zero in
the coefficient field. -/
theorem least_period_two : leastPeriod w.{u} w_pos.{u} = 2 := by
  have hpos := leastPeriod_pos w.{u} w_pos.{u}
  have hle := leastPeriod_le_length w.{u} w_pos.{u}
  change leastPeriod w.{u} w_pos.{u} ≤ 2 at hle
  by_contra hn
  have h1 : leastPeriod w.{u} w_pos.{u} = 1 := by omega
  have h := leastPeriod_rotate w.{u} w_pos.{u}
  rw [h1] at h
  exact (by decide : w.{u}.rotate 1 ≠ w.{u}) h

theorem word_index_one : wordOrbitIndex w.{u} w_pos.{u} = 1 := by
  rw [wordOrbitIndex,least_period_two]

theorem repetitions_one : wordRepetitions w.{u} w_pos.{u} = 1 := by
  rw [wordRepetitions,least_period_two]
  decide

def wordIndex : Fin 2 ≃ wordOrbit w :=
  (finCongr (show 2=wordOrbitIndex w.{u} w_pos.{u}+1 by rw [word_index_one])).trans
    (wordEnumeration w.{u} w_pos.{u})

theorem wordIndex_value (i : Fin 2) : (wordIndex.{u} i).val = w.{u}.rotate i.val := rfl

theorem word_order : (wordIndex.{u} 0).val = [x,y] ∧
    (wordIndex.{u} 1).val = [y,x] := by
  rw [wordIndex_value,wordIndex_value]
  decide

/-- True word-orbit coordinates enumerating xy,yx exactly once. -/
def wordCoord (k : Type u) [Field k] :
    (wordOrbit w.{u} → k) ≃ₗ[k] (Fin 2 → k) where
  toFun v i := v (wordIndex.{u} i)
  invFun v o := v (wordIndex.{u}.symm o)
  left_inv v := by funext o; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k : Type u) [Field k]

theorem rotation_actual_zero (v : wordOrbit w.{u} → k) :
    wordRotateLinear k w.{u} 0 v = v := by
  funext o
  change v (wordRotate w.{u} 0 o) = v o
  congr 1
  exact Subtype.ext (List.rotate_zero _)

theorem rotation_actual_coordinates (v : wordOrbit w.{u} → k) :
    wordCoord k (wordRotateLinear k w.{u} 1 v) = CharacteristicTwoHochschildOrbit.rho k (wordCoord k v) := by
  funext i
  fin_cases i <;> rfl

/-- The true one-step boundary on word coordinates is exactly I−rho. -/
theorem actual_boundary_coordinates (v : wordOrbit w.{u} → k) :
    wordCoord k (v - wordRotateLinear k w.{u} 1 v) =
      CharacteristicTwoHochschildOrbit.differential k (wordCoord k v) := by
  rw [map_sub,rotation_actual_coordinates]
  rfl

/-- There are precisely two starting positions: the actual norm is
the sum of the identity and the one-step rotation. -/
theorem actual_norm_coordinates_binary (v : wordOrbit w.{u} → k) :
    wordCoord k (actualWordNorm k w.{u} v) = wordCoord k v + CharacteristicTwoHochschildOrbit.rho k (wordCoord k v) := by
  simp only [actualWordNorm,LinearMap.sum_apply,map_sum]
  change (∑ j : Fin 2, wordCoord k (wordRotateLinear k w.{u} j.val v)) = _
  rw [Fin.sum_univ_two]
  change wordCoord k (wordRotateLinear k w.{u} 0 v) + wordCoord k (wordRotateLinear k w.{u} 1 v) = _
  rw [rotation_actual_zero,rotation_actual_coordinates]

/-- Identify the actual previously established small mixed-complex
boundary and norm on this two-coordinate space. -/
theorem small_boundary_eq :
    CyclicOrbitHomology.boundary k 1 = CharacteristicTwoHochschildOrbit.differential k := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> rfl

theorem small_norm_eq :
    CyclicOrbitHomology.norm k 1 1 = LinearMap.id + CharacteristicTwoHochschildOrbit.rho k := by
  apply LinearMap.ext
  intro v
  funext i
  rw [norm_apply,epsilon_apply,Fin.sum_univ_two,Nat.cast_one,one_mul]
  fin_cases i
  · rfl
  · exact add_comm _ _

theorem small_boundary_matrix :
    LinearMap.toMatrix' (CyclicOrbitHomology.boundary k 1) = !![(1:k),-1;-1,1] := by
  rw [small_boundary_eq,CharacteristicTwoHochschildOrbit.differential_matrix]

theorem small_norm_matrix :
    LinearMap.toMatrix' (CyclicOrbitHomology.norm k 1 1) = !![(1:k),1;1,1] := by
  ext i j
  rw [LinearMap.toMatrix'_apply,small_norm_eq]
  fin_cases i <;> fin_cases j <;> simp [CharacteristicTwoHochschildOrbit.rho_zero,CharacteristicTwoHochschildOrbit.rho_one]

variable [CharP k 2]

/-- The orbit size two vanishes in the field; the integer repetition
number one does not. -/
theorem length_zero_repetitions_nonzero :
    (leastPeriod w.{u} w_pos.{u} : k) = 0 ∧ (wordRepetitions w.{u} w_pos.{u} : k) ≠ 0 := by
  rw [least_period_two,repetitions_one]
  exact ⟨CharP.cast_eq_zero k 2,by simp⟩

theorem both_matrices :
    LinearMap.toMatrix' (CyclicOrbitHomology.boundary k 1) = !![(1:k),1;1,1] ∧
    LinearMap.toMatrix' (CyclicOrbitHomology.norm k 1 1) = !![(1:k),1;1,1] := by
  exact ⟨by rw [small_boundary_eq,CharacteristicTwoHochschildOrbit.characteristic_two_matrix],small_norm_matrix k⟩

theorem small_operators_equal :
    CyclicOrbitHomology.boundary k 1 = CyclicOrbitHomology.norm k 1 1 := by
  apply LinearMap.toMatrix'.injective
  rw [(both_matrices k).1,(both_matrices k).2]

/-- Every adjacent pair is exact, despite the orbit length being zero
in the field. The kernel and image of each operator are the genuine
line spanned by the sum of the two words. -/
theorem both_kernels_images :
    LinearMap.ker (CyclicOrbitHomology.boundary k 1) = k ∙ CharacteristicTwoHochschildOrbit.orbitSum k ∧
    LinearMap.range (CyclicOrbitHomology.boundary k 1) = k ∙ CharacteristicTwoHochschildOrbit.orbitSum k ∧
    LinearMap.ker (CyclicOrbitHomology.norm k 1 1) = k ∙ CharacteristicTwoHochschildOrbit.orbitSum k ∧
    LinearMap.range (CyclicOrbitHomology.norm k 1 1) = k ∙ CharacteristicTwoHochschildOrbit.orbitSum k := by
  rw [← small_operators_equal,small_boundary_eq]
  exact ⟨CharacteristicTwoHochschildOrbit.differential_kernel k,CharacteristicTwoHochschildOrbit.differential_image k,
    CharacteristicTwoHochschildOrbit.differential_kernel k,CharacteristicTwoHochschildOrbit.differential_image k⟩

omit [CharP k 2] in
/-- This is a real vanishing statement for the homology of the
two-cell periodic model (not an assumption about a full bar model). -/
theorem small_periodic_vanishing (n : ℤ) :
    IsZero (HP k (wordOrbitIndex w.{u} w_pos.{u}) (wordRepetitions w.{u} w_pos.{u}) n) := by
  rw [word_index_one,repetitions_one]
  exact periodic_isZero k 1 1 n (by simp)

end
end MathLibrary.HomologicalAlgebra.CharacteristicTwoOrbitPeriodic

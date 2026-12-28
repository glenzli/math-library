import MathLibrary.HomologicalAlgebra.BinaryLengthTwoHochschild
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! # Characteristic-two mixed Hochschild orbit

The actual binary length-two mixed orbit has two marked letters.
In characteristic two its one-cycle remains nonzero in actual HH₁,
although the corresponding ordinary word sum is zero in actual HH₀. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Module Matrix
namespace MathLibrary.HomologicalAlgebra.CharacteristicTwoHochschildOrbit
open BinaryLengthTwoHochschild TensorAlgebraHochschildZero TensorAlgebraHochschildOne

noncomputable section
variable (k : Type*) [Field k]
abbrev Coord := Fin 2 → k

/-- Rotation on the two positions interchanges the two coordinates. -/
def rho : Coord k →ₗ[k] Coord k where
  toFun v i := v (Equiv.swap (0 : Fin 2) 1 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rho_zero (v : Coord k) : rho k v 0 = v 1 := rfl
theorem rho_one (v : Coord k) : rho k v 1 = v 0 := rfl

def differential : Coord k →ₗ[k] Coord k :=
  LinearMap.id - rho k

theorem diff_zero (v : Coord k) : differential k v 0 = v 0 - v 1 := rfl
theorem diff_one (v : Coord k) : differential k v 1 = v 1 - v 0 := rfl

/-- The actual word and marked-letter coordinate inclusions, ordered
xy, yx both times (the mark is attached at the right). -/
def wordEmbed : Coord k →ₗ[k] A k :=
  (LinearMap.toSpanSingleton k (A k) (words k [X,Y])).comp (LinearMap.proj 0) +
    (LinearMap.toSpanSingleton k (A k) (words k [Y,X])).comp (LinearMap.proj 1)

def markEmbed : Coord k →ₗ[k] Marked k Bool :=
  (LinearMap.toSpanSingleton k (Marked k Bool) (marked k Bool [X] Y)).comp
    (LinearMap.proj 0) +
  (LinearMap.toSpanSingleton k (Marked k Bool) (marked k Bool [Y] X)).comp
    (LinearMap.proj 1)

theorem wordEmbed_apply (v : Coord k) :
    wordEmbed k v = v 0 • words k [X,Y] + v 1 • words k [Y,X] := rfl

theorem markEmbed_apply (v : Coord k) :
    markEmbed k v = v 0 • marked k Bool [X] Y + v 1 • marked k Bool [Y] X := rfl

theorem wordEmbed_coeff (v : Coord k) (i : Fin 2) :
    (words k).repr (wordEmbed k v) (if i = 0 then [X,Y] else [Y,X]) = v i := by
  rw [wordEmbed_apply,map_add,map_smul,map_smul,Basis.repr_self,Basis.repr_self]
  fin_cases i <;> simp

theorem markEmbed_coeff (v : Coord k) (i : Fin 2) :
    (markEmbed k v) (if i = 0 then ([X],Y) else ([Y],X)) = v i := by
  rw [markEmbed_apply]
  fin_cases i <;> simp [marked]

theorem wordEmbed_injective : Function.Injective (wordEmbed k) := by
  intro u v h
  funext i
  rw [← wordEmbed_coeff k u i,h,wordEmbed_coeff]

theorem markEmbed_injective : Function.Injective (markEmbed k) := by
  intro u v h
  funext i
  rw [← markEmbed_coeff k u i,h,markEmbed_coeff]

/-- The actual previously established marked-letter differential, restricted
to this orbit, is exactly I−rho in the stated chain coordinates. -/
theorem boundary_compare (v : Coord k) :
    mark_boundary k Bool (A k) (words k) (markEmbed k v) =
      wordEmbed k (differential k v) := by
  rw [markEmbed_apply,wordEmbed_apply,map_add,map_smul,map_smul,
    mark_boundary_basis,mark_boundary_basis,diff_zero,diff_one]
  change v 0 • (words k [X,Y] - words k [Y,X]) +
    v 1 • (words k [Y,X] - words k [X,Y]) =
      (v 0-v 1) • words k [X,Y] + (v 1-v 0) • words k [Y,X]
  simp only [smul_sub,sub_smul]
  abel

/-- The stated integer-sign matrix is genuinely the matrix of the
two-chain restricted differential. -/
theorem differential_matrix :
    LinearMap.toMatrix' (differential k) = !![(1:k),-1;-1,1] := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  fin_cases i <;> fin_cases j <;> simp [diff_zero,diff_one,Pi.single_apply]

def orbitSum : Coord k := fun _ => 1

theorem orbitSum_ne_zero : orbitSum k ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h (0 : Fin 2))

theorem differential_kernel :
    LinearMap.ker (differential k) = k ∙ orbitSum k := by
  ext v
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro h
    have h01 : v 0 = v 1 := sub_eq_zero.mp (show v 0 - v 1 = 0 from congrFun h 0)
    refine ⟨v 0,?_⟩
    funext i
    fin_cases i
    · simp [orbitSum]
    · simpa [orbitSum] using h01
  · rintro ⟨c,rfl⟩
    funext i
    fin_cases i <;> simp [diff_zero,diff_one,orbitSum]

variable [CharP k 2]

theorem two_zero : (2:k) = 0 := CharP.cast_eq_zero k 2

theorem neg_eq_self (a : k) : -a = a := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← two_mul,two_zero,zero_mul]

/-- In characteristic two every matrix entry is one. -/
theorem characteristic_two_matrix :
    LinearMap.toMatrix' (differential k) = !![(1:k),1;1,1] := by
  rw [differential_matrix,neg_eq_self k 1]

theorem differential_image :
    LinearMap.range (differential k) = k ∙ orbitSum k := by
  ext v
  rw [LinearMap.mem_range,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨u 0+u 1,?_⟩
    funext i
    fin_cases i
    · simp [diff_zero,orbitSum,sub_eq_add_neg,neg_eq_self k]
    · simp [diff_one,orbitSum,sub_eq_add_neg,neg_eq_self k,add_comm]
  · rintro ⟨c,rfl⟩
    refine ⟨fun i => if i = 0 then c else 0,?_⟩
    funext i
    fin_cases i <;> simp [diff_zero,diff_one,orbitSum,neg_eq_self k]

theorem kernel_eq_image :
    LinearMap.ker (differential k) = LinearMap.range (differential k) := by
  rw [differential_kernel,differential_image]

/-- The marked vector xy+yx is the image under true HH₁ coordinates
of the middle element of the proven actual length-two basis. -/
def hh1Orbit : HH1 k (A k) := (basis1 k 1).val

theorem hh1_orbit_coordinates :
    (markCoords k (hh1Orbit k)).val = markEmbed k (orbitSum k) := by
  rw [hh1Orbit,basis1_marked,markEmbed_apply]
  simp [explicitMarked,orbitSum]

theorem hh1_orbit_ne_zero : hh1Orbit k ≠ 0 := by
  intro h
  apply (basis1 k).ne_zero (1 : Fin 3)
  exact Subtype.ext h

/-- The same vector in zero-chains is killed in the actual HH₀, using
the actual class equality xy=yx and characteristic two. -/
theorem hh0_orbit_zero :
    bar_class k (A k) (wordEmbed k (orbitSum k)) = 0 := by
  rw [wordEmbed_apply]
  simp only [orbitSum,one_smul,map_add,yx_class_eq_xy]
  rw [← two_smul k,two_zero,zero_smul]

/-- It really lies in the actual image of the one-chain boundary, not
only in a formally imposed quotient equality. -/
theorem original_chain_is_boundary :
    ∃ c : Marked k Bool, mark_boundary k Bool (A k) (words k) c =
      wordEmbed k (orbitSum k) := by
  have h : orbitSum k ∈ LinearMap.range (differential k) := by
    rw [differential_image]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨v,hv⟩ := h
  exact ⟨markEmbed k v,(boundary_compare k v).trans (congrArg (wordEmbed k) hv)⟩

end
end MathLibrary.HomologicalAlgebra.CharacteristicTwoHochschildOrbit

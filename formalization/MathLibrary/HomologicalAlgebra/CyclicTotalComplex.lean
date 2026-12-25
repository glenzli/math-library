import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MathLibrary.HomologicalAlgebra

noncomputable section

/-- The total differential sends the bidegree generators `u,v` to `n,m`. -/
def cyclicTotalBoundaryOne (m n : ℕ) : (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  (n : ℤ) • LinearMap.fst ℤ ℤ ℤ + (m : ℤ) • LinearMap.snd ℤ ℤ ℤ

/-- The sign on the vertical component in the first column gives `n v - m u`. -/
def cyclicTotalBoundaryTwo (m n : ℕ) : ℤ →ₗ[ℤ] (ℤ × ℤ) :=
  (((-(m : ℤ)) • LinearMap.id : ℤ →ₗ[ℤ] ℤ)).prod ((n : ℤ) • LinearMap.id)

theorem cyclic_total_d_squared (m n : ℕ) :
    (cyclicTotalBoundaryOne m n).comp (cyclicTotalBoundaryTwo m n) = 0 := by
  apply LinearMap.ext
  intro k
  simp only [cyclicTotalBoundaryOne, cyclicTotalBoundaryTwo, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.prod_apply, Pi.prod, LinearMap.id_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply, smul_eq_mul]
  ring

/-- The primitive vector representing `(n/g) v - (m/g) u`. -/
def cyclicCycleVector (m n : ℕ) : ℤ × ℤ :=
  (-((m / m.gcd n : ℕ) : ℤ), ((n / m.gcd n : ℕ) : ℤ))

private theorem gcd_cast_mul_divides (m n : ℕ) :
    (m.gcd n : ℤ) * ((m / m.gcd n : ℕ) : ℤ) = m ∧
      (m.gcd n : ℤ) * ((n / m.gcd n : ℕ) : ℤ) = n := by
  constructor
  · exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  · exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)

/-- The degree-one generator lies in the kernel of the total differential. -/
theorem cyclic_cycle_vector_is_cycle (m n : ℕ) :
    cyclicCycleVector m n ∈ LinearMap.ker (cyclicTotalBoundaryOne m n) := by
  obtain ⟨hm, hn⟩ := gcd_cast_mul_divides m n
  rw [LinearMap.mem_ker]
  simp only [cyclicTotalBoundaryOne, cyclicCycleVector, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
  rw [← hn, ← hm]
  ring

/-- In the primitive cycle coordinate the signed total boundary is multiplication by `g`. -/
theorem cyclic_total_boundary_eq_gcd_cycle (m n : ℕ) (k : ℤ) :
    cyclicTotalBoundaryTwo m n k = ((m.gcd n : ℤ) * k) • cyclicCycleVector m n := by
  obtain ⟨hm, hn⟩ := gcd_cast_mul_divides m n
  simp only [cyclicTotalBoundaryTwo, cyclicCycleVector, LinearMap.prod_apply,
    Pi.prod, LinearMap.smul_apply, LinearMap.id_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rw [← hm]; ring
  · rw [← hn]; ring

/-- The coordinate on the kernel of the total degree-one differential. -/
def cyclicCycleCoordinate (m n : ℕ) : (cyclicTotalBoundaryOne m n).ker →+ ℤ where
  toFun z := m.gcdB n * z.val.2 - m.gcdA n * z.val.1
  map_zero' := by simp
  map_add' _ _ := by simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; ring

private theorem cyclic_normalized_bezout (m n : ℕ) (hn : n ≠ 0) :
    ((m / m.gcd n : ℕ) : ℤ) * m.gcdA n + ((n / m.gcd n : ℕ) : ℤ) * m.gcdB n = 1 := by
  have hg : (m.gcd n : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hn)).ne'
  obtain ⟨hm, hn'⟩ := gcd_cast_mul_divides m n
  apply mul_left_cancel₀ hg
  rw [mul_add, ← mul_assoc, ← mul_assoc, hm, hn', mul_one, ← Nat.gcd_eq_gcd_ab]

private theorem cyclic_normalized_cycle (m n : ℕ) (hn : n ≠ 0)
    (z : (cyclicTotalBoundaryOne m n).ker) :
    ((n / m.gcd n : ℕ) : ℤ) * z.val.1 + ((m / m.gcd n : ℕ) : ℤ) * z.val.2 = 0 := by
  have hg : (m.gcd n : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hn)).ne'
  obtain ⟨hm, hn'⟩ := gcd_cast_mul_divides m n
  apply mul_left_cancel₀ hg
  rw [mul_add, ← mul_assoc, ← mul_assoc, hm, hn', mul_zero]
  exact LinearMap.mem_ker.mp z.property

/-- Every degree-one cycle is an integral multiple of the indicated primitive cycle,
with inverse given by the Bezout coordinate. -/
def cyclicTotalCyclesEquiv (m n : ℕ) (hn : n ≠ 0) :
    (cyclicTotalBoundaryOne m n).ker ≃+ ℤ where
  toFun := cyclicCycleCoordinate m n
  invFun k := ⟨k • cyclicCycleVector m n,
    Submodule.smul_mem _ _ (cyclic_cycle_vector_is_cycle m n)⟩
  left_inv z := by
    have hb := cyclic_normalized_bezout m n hn
    have hz := cyclic_normalized_cycle m n hn z
    apply Subtype.ext
    apply Prod.ext <;>
      simp only [cyclicCycleCoordinate, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        cyclicCycleVector, Prod.smul_mk, smul_eq_mul]
    · linear_combination -m.gcdB n * hz + z.val.1 * hb
    · linear_combination -m.gcdA n * hz + z.val.2 * hb
  right_inv k := by
    have hb := cyclic_normalized_bezout m n hn
    simp only [cyclicCycleCoordinate, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      cyclicCycleVector, Prod.smul_mk, smul_eq_mul]
    linear_combination k * hb
  map_add' := (cyclicCycleCoordinate m n).map_add

/-- The differential into the cycle module before quotienting by boundaries. -/
def cyclicTotalBoundaries (m n : ℕ) : ℤ →ₗ[ℤ] (cyclicTotalBoundaryOne m n).ker :=
  (cyclicTotalBoundaryTwo m n).codRestrict _ fun k => by
    rw [cyclic_total_boundary_eq_gcd_cycle]
    exact Submodule.smul_mem _ _ (cyclic_cycle_vector_is_cycle m n)

/-- The actual cycle quotient by the image of the signed differential. -/
noncomputable def cyclicTotalFirstHomology (m n : ℕ) (hn : n ≠ 0) :
    ((cyclicTotalBoundaryOne m n).ker ⧸ (cyclicTotalBoundaries m n).range.toAddSubgroup)
      ≃+ ZMod (m.gcd n) := by
  let e := cyclicTotalCyclesEquiv m n hn
  let f := (Int.castAddHom (ZMod (m.gcd n))).comp e.toAddMonoidHom
  have hsurj : Function.Surjective f := ZMod.intCast_surjective.comp e.surjective
  have hz (k : ℤ) : e (cyclicTotalBoundaries m n k) = (m.gcd n : ℤ) * k := by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    exact cyclic_total_boundary_eq_gcd_cycle m n k
  have hker : (cyclicTotalBoundaries m n).range.toAddSubgroup = f.ker := by
    ext z
    change (∃ k : ℤ, cyclicTotalBoundaries m n k = z) ↔ (e z : ZMod (m.gcd n)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, hz k⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, e.injective ((hz k).trans hk.symm)⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)

theorem cyclic_total_first_homology_mk (m n : ℕ) (hn : n ≠ 0)
    (z : (cyclicTotalBoundaryOne m n).ker) :
    cyclicTotalFirstHomology m n hn (QuotientAddGroup.mk z) =
      (cyclicTotalCyclesEquiv m n hn z : ZMod (m.gcd n)) := by
  unfold cyclicTotalFirstHomology
  rw [AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

/-- The two augmentations retain the second or first coordinate, respectively.
On the primitive cycle they give `n/g` and `-m/g` in the two cyclic modules. -/
theorem cyclic_augmentation_coordinates (m n : ℕ) (hn : n ≠ 0) (k : ℤ) :
    (((cyclicTotalCyclesEquiv m n hn).symm k).val.2 : ZMod n) =
      ((((n / m.gcd n : ℕ) : ℤ) * k : ℤ) : ZMod n) ∧
    (((cyclicTotalCyclesEquiv m n hn).symm k).val.1 : ZMod m) =
      ((-((m / m.gcd n : ℕ) : ℤ) * k : ℤ) : ZMod m) := by
  constructor
  · apply congrArg (fun a : ℤ => (a : ZMod n))
    simp [cyclicTotalCyclesEquiv, cyclicCycleVector, mul_comm]
  · apply congrArg (fun a : ℤ => (a : ZMod m))
    simp [cyclicTotalCyclesEquiv, cyclicCycleVector, mul_comm]

/-- The augmentation to the complex resolving the second argument retains `v`.
It induces the gcd isomorphism to the multiplication kernel on `ZMod n`. -/
theorem cyclic_first_homology_second_augmentation (m n : ℕ) (hn : n ≠ 0)
    (z : (cyclicTotalBoundaryOne m n).ker) :
    (zmod_multiplication_kernel_gcd m n hn
      (cyclicTotalFirstHomology m n hn (QuotientAddGroup.mk z))).val = (z.val.2 : ZMod n) := by
  rw [cyclic_total_first_homology_mk, zmod_multiplication_kernel_gcd_intCast]
  have h := (cyclic_augmentation_coordinates m n hn (cyclicTotalCyclesEquiv m n hn z)).1
  rw [AddEquiv.symm_apply_apply] at h
  exact h.symm

private theorem cast_modulus_eq {g h : ℕ} (e : g = h) (a : ℤ) :
    e ▸ (a : ZMod g) = (a : ZMod h) := by
  subst h
  rfl

/-- The other augmentation retains `u` and induces the negative of the gcd
coordinate in the multiplication kernel on `ZMod m`. -/
theorem cyclic_first_homology_first_augmentation (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (z : (cyclicTotalBoundaryOne m n).ker) :
    (zmod_multiplication_kernel_gcd n m hm
      (Nat.gcd_comm m n ▸ -(cyclicTotalFirstHomology m n hn (QuotientAddGroup.mk z)))).val =
        (z.val.1 : ZMod m) := by
  rw [cyclic_total_first_homology_mk, ← Int.cast_neg, cast_modulus_eq,
    zmod_multiplication_kernel_gcd_intCast, Nat.gcd_comm n m, mul_neg, ← neg_mul]
  have h := (cyclic_augmentation_coordinates m n hn (cyclicTotalCyclesEquiv m n hn z)).2
  rw [AddEquiv.symm_apply_apply] at h
  exact h.symm

end
end MathLibrary.HomologicalAlgebra

import MathLibrary.HomologicalAlgebra.FiniteGroupCohomologyDetection
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Tactic

namespace MathLibrary.HomologicalAlgebra.DihedralOddFirstCohomology

open CategoryTheory Limits groupCohomology DihedralGroup
variable (p : ℕ) [Fact p.Prime]

abbrev k := ZMod p
abbrev E := DihedralGroup p
abbrev N := Multiplicative (ZMod p)
abbrev coeffE := Rep.trivial (k p) (E p) (k p)
abbrev coeffN := Rep.trivial (k p) (N p) (k p)

/-- The actual rotation group included in the dihedral group. -/
def rotation : N p →* E p where
  toFun x := r x.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

theorem rotation_injective : Function.Injective (rotation p) := by
  intro x y h
  exact DihedralGroup.r.inj h

def reflection : E p := sr 0

omit [Fact p.Prime] in
theorem reflection_sq : reflection p * reflection p = 1 := sr_mul_self _

theorem conjugate_rotation (x : N p) :
    reflection p * rotation p x * (reflection p)⁻¹ = rotation p x⁻¹ := by
  change sr 0 * r x.toAdd * (sr 0 : E p)⁻¹ = r (-x.toAdd)
  simp

theorem two_ne_zero (hp : p ≠ 2) : (2 : k p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (k p) p 2).mp h
  exact hp ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left
    (Fact.out : p.Prime).ne_one)

theorem reflection_cocycle_zero (hp : p ≠ 2) (f : cocycles₁ (coeffE p)) (i : ZMod p) :
    f (sr i) = 0 := by
  have h := cocycles₁_map_mul_of_isTrivial f (sr i) (sr i)
  rw [sr_mul_self, cocycles₁_map_one] at h
  change (0 : k p) = f (sr i) + f (sr i) at h
  have hh : (2 : k p) * f (sr i) = 0 := by rw [two_mul, ← h]
  exact (mul_eq_zero.mp hh).resolve_left (two_ne_zero p hp)

theorem rotation_cocycle_zero (hp : p ≠ 2) (f : cocycles₁ (coeffE p)) (i : ZMod p) :
    f (r i) = 0 := by
  have h := cocycles₁_map_mul_of_isTrivial f (sr 0) (sr i)
  rw [sr_mul_sr, sub_zero, reflection_cocycle_zero p hp f 0,
    reflection_cocycle_zero p hp f i, add_zero] at h
  exact h

theorem cocycle_zero (hp : p ≠ 2) (f : cocycles₁ (coeffE p)) : f = 0 := by
  ext g
  cases g with
  | r i => exact rotation_cocycle_zero p hp f i
  | sr i => exact reflection_cocycle_zero p hp f i

theorem H1_eq_zero (hp : p ≠ 2) (x : H1 (coeffE p)) : x = 0 := by
  induction x using H1_induction_on with
  | h f => rw [cocycle_zero p hp f, map_zero]

theorem H1_isZero (hp : p ≠ 2) : IsZero (H1 (coeffE p)) := by
  apply (IsZero.iff_id_eq_zero _).2
  ext x
  exact H1_eq_zero p hp x

/-- Actual inversion automorphism of the cyclic rotation group. -/
def inversion : N p →* N p where
  toFun x := x⁻¹
  map_one' := inv_one
  map_mul' x y := by rw [mul_inv_rev, mul_comm]

noncomputable def inversionH1 : H1 (coeffN p) ⟶ H1 (coeffN p) :=
  groupCohomology.map (inversion p) (𝟙 (coeffN p)) 1

theorem inversionH1_neg (x : H1 (coeffN p)) : inversionH1 p x = -x := by
  induction x using H1_induction_on with
  | h f =>
    unfold inversionH1
    rw [H1π_comp_map_apply, ← map_neg]
    congr 1
    ext g
    change f g⁻¹ = -(f g)
    exact cocycles₁_map_inv f g

/-- The actual H¹(Cp,Fp) classes fixed by the quotient reflection are zero. -/
theorem invariants_zero (hp : p ≠ 2) (x : H1 (coeffN p))
    (hx : inversionH1 p x = x) : x = 0 := by
  rw [inversionH1_neg] at hx
  have h : (2 : k p) • x = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact hx
  exact (smul_eq_zero.mp h).resolve_left (two_ne_zero p hp)

abbrev Q := Multiplicative (ZMod 2)
def q : Q := Multiplicative.ofAdd 1

theorem q_sq : q*q = 1 := by decide
theorem q_ne_one : q ≠ 1 := by decide
theorem quotient_cases (x : Q) : x = 1 ∨ x = q := by
  exact (by decide : ∀ x : Q, x = 1 ∨ x = q) x

/-- Quotient parity: rotations map to the identity; reflections to q. -/
def parity : E p →* Q where
  toFun x := match x with | r _ => 1 | sr _ => q
  map_one' := rfl
  map_mul' x y := by cases x <;> cases y <;> simp [q_sq]

omit [Fact p.Prime] in
theorem parity_surjective : Function.Surjective (parity p) := by
  intro x
  rcases quotient_cases x with rfl|rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨reflection p, rfl⟩

theorem rotation_range_eq_ker : (rotation p).range = (parity p).ker := by
  ext x
  cases x with
  | r i =>
    constructor
    · intro _; rfl
    · intro _; exact ⟨Multiplicative.ofAdd i,rfl⟩
  | sr i =>
    constructor
    · rintro ⟨g,h⟩
      change r g.toAdd = sr i at h
      cases h
    · intro h
      exfalso
      exact q_ne_one h

noncomputable def quotientIso : E p ⧸ (parity p).ker ≃* Q :=
  QuotientGroup.quotientKerEquivOfSurjective (parity p) (parity_surjective p)

/-- All positive-degree cohomology of the actual quotient C₂ vanishes
for every Fp-linear representation, by the already verified transfer theorem. -/
theorem quotient_positive_zero (hp : p ≠ 2) (A : Rep (k p) Q) (n : ℕ) :
    IsZero (groupCohomology A (n+1)) := by
  apply MathLibrary.HomologicalAlgebra.FiniteGroupCohomologyDetection.vanishes_of_order_bijective
  have hcard : Fintype.card Q = 2 := ZMod.card 2
  rw [hcard]
  have h : IsUnit (2 : k p) := isUnit_iff_ne_zero.mpr (two_ne_zero p hp)
  simpa only [two_nsmul, two_smul] using (h.smul_bijective (β := A))

/-- The quotient action on actual H¹ of the rotation subgroup: the nontrivial
element acts through reflection conjugation, hence through inversion. -/
noncomputable def quotientAction : Representation (k p) Q (H1 (coeffN p)) where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases quotient_cases a with rfl|rfl <;>
      rcases quotient_cases b with rfl|rfl <;>
      simp [q_sq, q_ne_one]

theorem quotient_action_matches (x : H1 (coeffN p)) :
    quotientAction p q x = inversionH1 p x := by
  rw [inversionH1_neg]
  change (if q = 1 then (1 : Module.End (k p) (H1 (coeffN p))) else -1) x = -x
  simp [q_ne_one]

theorem quotient_fixed_submodule_bot (hp : p ≠ 2) :
    (quotientAction p).invariants = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  change x = 0
  apply invariants_zero p hp x
  rw [← quotient_action_matches]
  exact (Representation.mem_invariants _ _).mp hx q

/-- In particular no linear transgression with this actual invariant source
can be nonzero, independently of any construction of a spectral sequence. -/
theorem invariant_arrow_zero (hp : p ≠ 2) {V : Type} [AddCommGroup V] [Module (k p) V]
    (d : (quotientAction p).invariants →ₗ[k p] V) : d = 0 := by
  ext x
  have hx : x = 0 := by
    apply Subtype.ext
    have h : (x : H1 (coeffN p)) ∈ (⊥ : Submodule (k p) (H1 (coeffN p))) :=
      (le_of_eq (quotient_fixed_submodule_bot p hp)) x.property
    exact h
  rw [hx, map_zero]
  rfl

end MathLibrary.HomologicalAlgebra.DihedralOddFirstCohomology

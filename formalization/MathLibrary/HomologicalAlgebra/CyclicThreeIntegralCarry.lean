import MathLibrary.HomologicalAlgebra.CyclicThreeCarryTable
import Mathlib.GroupTheory.OrderOfElement

/-! Integral, not mod-three, normalized carry on C3. Compute normalized
coboundaries and prove the actual integral second cohomology class has
additive order three. -/
set_option autoImplicit false
open CategoryTheory groupCohomology
namespace MathLibrary.HomologicalAlgebra.CyclicThreeIntegralCarry
open CyclicThreeCarryTable (G g0 g1 g2 g_cases g0g1 g1g1 g2g1)
noncomputable section

abbrev coeff := Rep.trivial ℤ G ℤ

def carry (gh : G × G) : ℤ := ((gh.1.toAdd.val + gh.2.toAdd.val) / 3 : ℕ)

theorem carry_table :
    carry (g0,g0) = 0 ∧ carry (g0,g1) = 0 ∧ carry (g0,g2) = 0 ∧
    carry (g1,g0) = 0 ∧ carry (g1,g1) = 0 ∧ carry (g1,g2) = 1 ∧
    carry (g2,g0) = 0 ∧ carry (g2,g1) = 1 ∧ carry (g2,g2) = 1 := by decide

theorem carry_normalized (g : G) :
    carry (g0,g) = 0 ∧ carry (g,g0) = 0 := by
  rcases g_cases g with rfl|rfl|rfl <;> decide

theorem total_carry_left (g h j : G) :
    carry (g,h) + carry (g*h,j) =
      ((g.toAdd.val + h.toAdd.val + j.toAdd.val) / 3 : ℕ) := by
  rcases g_cases g with rfl|rfl|rfl <;>
    rcases g_cases h with rfl|rfl|rfl <;>
    rcases g_cases j with rfl|rfl|rfl <;> decide

theorem total_carry_right (g h j : G) :
    carry (h,j) + carry (g,h*j) =
      ((g.toAdd.val + h.toAdd.val + j.toAdd.val) / 3 : ℕ) := by
  rcases g_cases g with rfl|rfl|rfl <;>
    rcases g_cases h with rfl|rfl|rfl <;>
    rcases g_cases j with rfl|rfl|rfl <;> decide

theorem carry_cocycle : carry ∈ cocycles₂ coeff := by
  rw [mem_cocycles₂_def]
  intro g h j
  change carry (h,j) - carry (g*h,j) + carry (g,h*j) - carry (g,h) = 0
  have h := (total_carry_left g h j).trans (total_carry_right g h j).symm
  linarith

theorem boundary_apply (f : G → coeff) (g h : G) :
    (d₁₂ coeff f) (g,h) = f h - f (g*h) + f g := rfl
theorem g1g2 : g1*g2 = g0 := by decide
theorem g2g2 : g2*g2 = g1 := by decide
theorem g0g0 : g0*g0 = g0 := by decide

theorem g0_identity : g0 = (1 : G) := by decide

def fromCoordinates (a b : ℤ) (g : G) : coeff :=
  if g = g0 then 0 else if g = g1 then a else b

theorem coordinate_values (a b : ℤ) :
    fromCoordinates a b g0 = 0 ∧ fromCoordinates a b g1 = a ∧ fromCoordinates a b g2 = b := by
  have h10 : g1 ≠ g0 := by decide
  have h20 : g2 ≠ g0 := by decide
  have h21 : g2 ≠ g1 := by decide
  simp [fromCoordinates, h10, h20, h21]

theorem normalized_cochain_unique (f : G → coeff) (hf : f g0 = 0) :
    f = fromCoordinates (f g1) (f g2) := by
  funext g
  obtain ⟨h0,h1,h2⟩ := coordinate_values (f g1) (f g2)
  rcases g_cases g with rfl|rfl|rfl
  · exact hf.trans h0.symm
  · exact h1.symm
  · exact h2.symm

theorem boundary_normalized (f : G → coeff) (hf : f g0 = 0) (g : G) :
    (d₁₂ coeff f) (g0,g) = 0 ∧ (d₁₂ coeff f) (g,g0) = 0 := by
  rw [boundary_apply, boundary_apply]
  have hL : g0*g = g := by rw [g0_identity, one_mul]
  have hR : g*g0 = g := by rw [g0_identity, mul_one]
  rw [hL,hR,hf]
  simp

/-- Every normalized one-cochain has these four boundary coordinates. -/
theorem normalized_boundary_coords (f : G → coeff) (hf : f g0 = 0) :
    ((d₁₂ coeff f) (g1,g1), (d₁₂ coeff f) (g1,g2),
      (d₁₂ coeff f) (g2,g1), (d₁₂ coeff f) (g2,g2)) =
    (2*f g1-f g2, f g1+f g2, f g1+f g2, 2*f g2-f g1) := by
  rw [boundary_apply, boundary_apply, boundary_apply, boundary_apply, g1g1, g1g2, g2g1, g2g2, hf]
  change ((f g1 : ℤ)-f g2+f g1, (f g2 : ℤ)-0+f g1, (f g1 : ℤ)-0+f g2,
    (f g2 : ℤ)-f g1+f g2) =
      (2*(f g1 : ℤ)-f g2, (f g1 : ℤ)+f g2, (f g1 : ℤ)+f g2, 2*(f g2 : ℤ)-f g1)
  apply Prod.ext
  · ring
  · apply Prod.ext
    · ring
    · apply Prod.ext <;> ring

theorem no_integer_coordinates (a b c : ℤ)
    (h0 : c-c+c = 0) (h1 : a-b+a = 0) (h2 : b-c+a = 1) : False := by omega

/-- The argument tests arbitrary cochains, not only those assumed normalized:
the zero identity-pair coordinate forces normalization. -/
theorem carry_not_boundary : carry ∉ coboundaries₂ coeff := by
  rintro ⟨f,hf⟩
  have h00 := congrFun hf (g0,g0)
  have h11 := congrFun hf (g1,g1)
  have h12 := congrFun hf (g1,g2)
  rw [boundary_apply, g0g0] at h00
  rw [boundary_apply, g1g1] at h11
  rw [boundary_apply, g1g2] at h12
  change (f g0 : ℤ)-f g0+f g0 = 0 at h00
  change (f g1 : ℤ)-f g2+f g1 = 0 at h11
  change (f g2 : ℤ)-f g0+f g1 = 1 at h12
  exact no_integer_coordinates (f g1) (f g2) (f g0) h00 h11 h12

/-- The actual normalized one-cochain with f(t)=1, f(t²)=2. -/
def exponentCochain (g : G) : coeff := (g.toAdd.val : ℤ)
theorem exponent_values : exponentCochain g0 = 0 ∧ exponentCochain g1 = 1 ∧ exponentCochain g2 = 2 := by decide

theorem thrice_carry_boundary : d₁₂ coeff exponentCochain = (3 : ℕ) • carry := by
  funext gh
  obtain ⟨g,h⟩ := gh
  rw [boundary_apply]
  change exponentCochain h - exponentCochain (g*h) + exponentCochain g = (3 : ℕ) • carry (g,h)
  rcases g_cases g with rfl|rfl|rfl <;>
    rcases g_cases h with rfl|rfl|rfl <;> decide

def carryCocycle : cocycles₂ coeff := ⟨carry,carry_cocycle⟩
def carryClass : H2 coeff := H2π coeff carryCocycle

theorem class_nonzero : carryClass ≠ 0 := by
  intro h
  exact carry_not_boundary ((H2π_eq_zero_iff carryCocycle).mp h)

theorem class_three_mul : (3 : ℕ) • carryClass = 0 := by
  unfold carryClass
  rw [← map_nsmul]
  apply (H2π_eq_zero_iff _).mpr
  exact ⟨exponentCochain, thrice_carry_boundary⟩

theorem class_exact_order : addOrderOf carryClass = 3 := by
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI := hp
  exact addOrderOf_eq_prime class_three_mul class_nonzero

end
end MathLibrary.HomologicalAlgebra.CyclicThreeIntegralCarry

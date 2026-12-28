import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Denumerable
import Mathlib.Logic.Denumerable
import Mathlib.Topology.Instances.Rat

namespace MathLibrary.Analysis

open Set

private def rationalUnitInjection (n : ℕ) : Ioo (0 : ℚ) 1 :=
  ⟨((n : ℚ) + 2)⁻¹, by positivity,
    inv_lt_one_of_one_lt₀ (by
      have hn : (0 : ℚ) ≤ n := by positivity
      linarith)⟩

private theorem rationalUnitInjection_injective : Function.Injective rationalUnitInjection := by
  intro m n h
  have hv := congrArg Subtype.val h
  change ((m : ℚ) + 2)⁻¹ = ((n : ℚ) + 2)⁻¹ at hv
  have hmn : (m : ℚ) = n := add_right_cancel (inv_injective hv)
  exact_mod_cast hmn

/-- A duplicate-free enumeration of the rational numbers strictly inside the unit interval. -/
noncomputable def unitRationalEnumeration : ℕ ≃ Ioo (0 : ℚ) 1 := by
  letI : Infinite (Ioo (0 : ℚ) 1) := Infinite.of_injective rationalUnitInjection rationalUnitInjection_injective
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ Ioo (0 : ℚ) 1))

noncomputable def unitRationalCenter (n : ℕ) : ℝ := (unitRationalEnumeration n).val

theorem unitRationalCenter_mem (n : ℕ) : unitRationalCenter n ∈ Ioo (0 : ℝ) 1 := by
  have h := (unitRationalEnumeration n).property
  unfold unitRationalCenter
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem unitRationalCenter_injective : Function.Injective unitRationalCenter := by
  intro m n h
  apply unitRationalEnumeration.injective
  apply Subtype.ext
  unfold unitRationalCenter at h
  exact_mod_cast h

theorem mem_range_unitRationalCenter_iff {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ∈ range unitRationalCenter ↔ ∃ q : ℚ, (q : ℝ) = x := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨(unitRationalEnumeration n).val, rfl⟩
  · rintro ⟨q, rfl⟩
    have hq : q ∈ Ioo (0 : ℚ) 1 := ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩
    obtain ⟨n, hn⟩ := unitRationalEnumeration.surjective (⟨q, hq⟩ : Ioo (0 : ℚ) 1)
    exact ⟨n, congrArg (fun r : Ioo (0 : ℚ) 1 => (r.val : ℝ)) hn⟩

end MathLibrary.Analysis

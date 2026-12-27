import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MathLibrary.LinearAlgebra.Bifiltration

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Math Workspace anchor: h-7c7d3ad730dd3cdc
The intersection of the upper layers, quotiented by the sum of the intersections with
one lower layer. The comap views this denominator as a submodule of the upper intersection. -/
abbrev CellQuotient (F₀ F₁ G₀ G₁ : Submodule K V) :=
  ↥(F₁ ⊓ G₁) ⧸ (((F₀ ⊓ G₁) ⊔ (F₁ ⊓ G₀)).comap (F₁ ⊓ G₁).subtype)

/-- Math Workspace anchor: h-7c7d3ad730dd3cdc
The alternating dimension difference at a pair of filtration cuts, computed in the integers. -/
noncomputable def cell_dimension_difference (F₀ F₁ G₀ G₁ : Submodule K V) : ℤ :=
  (Module.finrank K ↥(F₁ ⊓ G₁) : ℤ) - (Module.finrank K ↥(F₀ ⊓ G₁) : ℤ)
    - (Module.finrank K ↥(F₁ ⊓ G₀) : ℤ) + (Module.finrank K ↥(F₀ ⊓ G₀) : ℤ)

/-- Math Workspace anchor: h-7c7d3ad730dd3cdc
The alternating dimension difference equals the dimension of the cell quotient and is nonnegative.
The filtration cuts use weak inclusions, so either layer may be repeated. -/
theorem cell_quotient_dimension [FiniteDimensional K V] (F₀ F₁ G₀ G₁ : Submodule K V)
    (hF : F₀ ≤ F₁) (hG : G₀ ≤ G₁) :
    0 ≤ cell_dimension_difference F₀ F₁ G₀ G₁ ∧
      cell_dimension_difference F₀ F₁ G₀ G₁ =
        (Module.finrank K (CellQuotient F₀ F₁ G₀ G₁) : ℤ) := by
  have hsum : (F₀ ⊓ G₁) ⊔ (F₁ ⊓ G₀) ≤ F₁ ⊓ G₁ :=
    sup_le (inf_le_inf hF le_rfl) (inf_le_inf le_rfl hG)
  have hoverlap : (F₀ ⊓ G₁) ⊓ (F₁ ⊓ G₀) = F₀ ⊓ G₀ := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
    · exact le_inf (inf_le_inf le_rfl hG) (inf_le_inf hF le_rfl)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (F₀ ⊓ G₁) (F₁ ⊓ G₀)
  rw [hoverlap] at hsup
  have hquot := Submodule.finrank_quotient_add_finrank
    (((F₀ ⊓ G₁) ⊔ (F₁ ⊓ G₀)).comap (F₁ ⊓ G₁).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hsum).finrank_eq] at hquot
  change Module.finrank K (CellQuotient F₀ F₁ G₀ G₁) +
      Module.finrank K ↥((F₀ ⊓ G₁) ⊔ (F₁ ⊓ G₀)) =
    Module.finrank K ↥(F₁ ⊓ G₁) at hquot
  have hEq : cell_dimension_difference F₀ F₁ G₀ G₁ =
      (Module.finrank K (CellQuotient F₀ F₁ G₀ G₁) : ℤ) := by
    unfold cell_dimension_difference
    omega
  exact ⟨hEq.symm ▸ Int.natCast_nonneg _, hEq⟩

end MathLibrary.LinearAlgebra.Bifiltration

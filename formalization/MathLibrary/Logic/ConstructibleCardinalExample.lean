import MathLibrary.Logic.ConstructibleExamples
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace MathLibrary.Logic.ConstructibleCardinalExample

open ZFSet Ordinal Cardinal Order
open MathLibrary.Logic.ConstructibleHierarchy
open MathLibrary.Logic.ConstructibleCardinality
open MathLibrary.Logic.ConstructibleExamples (first_birth_example)
universe u

private theorem omega_le_twoOmega : (ω : Ordinal.{u}) ≤ ω + ω :=
  le_self_add

theorem two_omega_card : (constructible (ω+ω : Ordinal.{u})).card = ℵ₀ := by
  rw [constructible_card_eq _ omega_le_twoOmega,Ordinal.card_add,Ordinal.card_omega0]
  simp

theorem two_omega_succ_card : (constructible (ω+ω+1 : Ordinal.{u})).card = ℵ₀ := by
  rw [constructible_card_eq _ (omega_le_twoOmega.trans (le_self_add)),
    Ordinal.card_add_one,Ordinal.card_add,Ordinal.card_omega0]
  simp

/-- The later and earlier actual layers differ by the new ordinal
ω+ω itself: this is a strict inclusion, not just different definitions. -/
theorem two_omega_layers_distinct :
    constructible (ω+ω : Ordinal.{u}) ⊂ constructible (ω+ω+1 : Ordinal.{u}) ∧
    (ω+ω : Ordinal.{u}).toZFSet ∈ constructible (ω+ω+1 : Ordinal.{u}) ∧
    (ω+ω : Ordinal.{u}).toZFSet ∉ constructible (ω+ω : Ordinal.{u}) := by
  have h := first_birth_example (ω+ω : Ordinal.{u})
  rw [Order.succ_eq_add_one] at h
  have hnon := h.2.1 (ω+ω) le_rfl
  refine ⟨?_,h.1,hnon⟩
  apply lt_of_le_of_ne (constructible_layer_properties.2.1 _ _ (le_self_add))
  intro he
  exact hnon (he.symm ▸ h.1)

/-- Every real member of the ordinal γ occurs in the actual L_γ. -/
def ordinal_member_into_layer (γ : Ordinal.{u}) : γ.toZFSet → constructible γ :=
  fun x => ⟨x.val,((constructible_layer_properties.2.2.2 γ x.val).mpr x.2).1⟩

private theorem index_exists (γ : Ordinal.{u}) (e : ℕ → constructible γ)
    (he : Function.Surjective e) (x : γ.toZFSet) :
    ∃ n, (e n).val = x.val := by
  obtain ⟨n,hn⟩ := he (ordinal_member_into_layer γ x)
  exact ⟨n,congrArg Subtype.val hn⟩

/-- Actual least index of an ordinal member in a hypothesized enumeration,
not a nonconstructive choice of an arbitrary preimage. -/
noncomputable def firstIndex (γ : Ordinal.{u}) (e : ℕ → constructible γ)
    (he : Function.Surjective e) (x : γ.toZFSet) : ℕ := by
  classical
  exact Nat.find (index_exists γ e he x)

theorem firstIndex_spec (γ : Ordinal.{u}) (e : ℕ → constructible γ)
    (he : Function.Surjective e) (x : γ.toZFSet) :
    (e (firstIndex γ e he x)).val = x.val ∧
    ∀ n, (e n).val = x.val → firstIndex γ e he x ≤ n := by
  classical
  exact ⟨Nat.find_spec (index_exists γ e he x),
    fun n hn => Nat.find_min' (index_exists γ e he x) hn⟩

theorem firstIndex_injective (γ : Ordinal.{u}) (e : ℕ → constructible γ)
    (he : Function.Surjective e) : Function.Injective (firstIndex γ e he) := by
  intro x y h
  apply Subtype.ext
  rw [← (firstIndex_spec γ e he x).1,← (firstIndex_spec γ e he y).1,h]

theorem uncountable_layer_no_enumeration (γ : Ordinal.{u}) (hγ : ℵ₀ < γ.card) :
    ¬ ∃ e : ℕ → constructible γ, Function.Surjective e := by
  rintro ⟨e,he⟩
  apply hγ.not_ge
  apply Cardinal.lift_le.{u+1,u}.mp
  rw [← Ordinal.card_toZFSet,← ZFSet.cardinalMk_coe_sort,Cardinal.lift_aleph0]
  exact Cardinal.mk_le_aleph0_iff.mpr ((firstIndex_injective γ e he).countable)

private theorem layer_equiv_nat (γ : Ordinal.{u}) (hc : (constructible γ).card = ℵ₀) :
    Nonempty (ℕ ≃ constructible γ) := by
  have hm : #(constructible γ) = ℵ₀ := by
    rw [ZFSet.cardinalMk_coe_sort,hc,Cardinal.lift_aleph0]
  obtain ⟨d⟩ := Cardinal.denumerable_iff.mpr hm
  exact ⟨(@Denumerable.eqv _ d).symm⟩

/-- Math Workspace anchor: h-76c723ab7208c3b7
The actual layer cardinals in the source's concrete two-omega example,
their strict distinction, and the explicit least-index obstruction to an
enumeration at every uncountable ordinal. -/
theorem constructible_cardinal_example :
    (constructible (ω+ω : Ordinal.{u})).card = ℵ₀ ∧
    (constructible (ω+ω+1 : Ordinal.{u})).card = ℵ₀ ∧
    Nonempty (ℕ ≃ constructible (ω+ω : Ordinal.{u})) ∧
    Nonempty (ℕ ≃ constructible (ω+ω+1 : Ordinal.{u})) ∧
    constructible (ω+ω : Ordinal.{u}) ⊂ constructible (ω+ω+1 : Ordinal.{u}) ∧
    (ω+ω : Ordinal.{u}).toZFSet ∈ constructible (ω+ω+1 : Ordinal.{u}) ∧
    (ω+ω : Ordinal.{u}).toZFSet ∉ constructible (ω+ω : Ordinal.{u}) ∧
    (∀ (γ : Ordinal.{u}) (e : ℕ → constructible γ) (he : Function.Surjective e),
      Function.Injective (firstIndex γ e he) ∧ ∀ x : γ.toZFSet,
        (e (firstIndex γ e he x)).val = x.val ∧
        ∀ n,(e n).val = x.val → firstIndex γ e he x ≤ n) ∧
    ∀ γ : Ordinal.{u}, ℵ₀ < γ.card →
      ¬ ∃ e : ℕ → constructible γ,Function.Surjective e :=
  ⟨two_omega_card,two_omega_succ_card,layer_equiv_nat _ two_omega_card,
    layer_equiv_nat _ two_omega_succ_card,two_omega_layers_distinct.1,
    two_omega_layers_distinct.2.1,two_omega_layers_distinct.2.2,
    fun γ e he => ⟨firstIndex_injective γ e he,firstIndex_spec γ e he⟩,
    uncountable_layer_no_enumeration⟩

end MathLibrary.Logic.ConstructibleCardinalExample

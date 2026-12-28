import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace MathLibrary.Logic.CofinalityConcreteExamples
open Set Ordinal Cardinal Order
universe u

/-- A sequence of actual ordinals below its strict upper limit, with each
ordinal below the limit exceeded by an actual term. -/
def CofinalSequence (α : Ordinal.{u}) (f : ℕ → Ordinal.{u}) : Prop :=
  StrictMono f ∧ (∀ n, f n < α) ∧ (∀ β < α, ∃ n, β < f n) ∧ (⨆ n, f n) = α

private theorem cofinal_of_sup (α : Ordinal.{u}) (f : ℕ → Ordinal.{u})
    (hs : StrictMono f) (hbelow : ∀ n, f n < α) (hSup : (⨆ n, f n) = α) :
    CofinalSequence α f := by
  refine ⟨hs,hbelow,?_,hSup⟩
  intro β hβ
  rw [← hSup] at hβ
  exact Ordinal.lt_iSup_iff.mp hβ

private theorem natural_sequence : CofinalSequence (ω : Ordinal.{u}) (fun n => n) :=
  cofinal_of_sup _ _ (fun _ _ h => Nat.cast_lt.mpr h)
    natCast_lt_omega0 iSup_natCast

private theorem omega_multiple_sequence :
    CofinalSequence ((ω : Ordinal.{u}) * ω) (fun n => ω * (n : Ordinal.{u})) :=
  cofinal_of_sup _ _ (fun _ _ h =>
    (isNormal_mul_right omega0_pos).strictMono (Nat.cast_lt.mpr h))
    (fun n => (isNormal_mul_right omega0_pos).strictMono (natCast_lt_omega0 n))
    (iSup_mul_natCast ω)

private theorem omega_one_tail_sequence :
    CofinalSequence ((ω₁ : Ordinal.{u}) + ω) (fun n => ω₁ + (n : Ordinal.{u})) :=
  cofinal_of_sup _ _ (fun _ _ h =>
    (isNormal_add_right ω₁).strictMono (Nat.cast_lt.mpr h))
    (fun n => (isNormal_add_right ω₁).strictMono (natCast_lt_omega0 n))
    (iSup_add_natCast ω₁)

/-- A finite collection of actual predecessors cannot be cofinal in any
ordinal admitting the explicit strict cofinal sequence. -/
private theorem finite_obstruction {α : Ordinal.{u}} {f : ℕ → Ordinal.{u}}
    (h : CofinalSequence α f) (s : Set Ordinal.{u}) (hs : s.Finite)
    (hbelow : ∀ x ∈ s, x < α) :
    ∃ β < α, ∀ x ∈ s, x < β := by
  by_cases he : s.Nonempty
  · have hm := he.csSup_mem hs
    obtain ⟨n,hn⟩ := h.2.2.1 _ (hbelow _ hm)
    exact ⟨f n,h.2.1 n,fun _ hx => (le_csSup hs.bddAbove hx).trans_lt hn⟩
  · exact ⟨f 0,h.2.1 0,fun x hx => False.elim (he ⟨x,hx⟩)⟩

private theorem omega_pow_two : (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) = ω * ω := by
  rw [show (2 : Ordinal.{u}) = ((2 : ℕ) : Ordinal.{u}) by rfl, opow_natCast,pow_two]

private theorem omega_square_cof : cof ((ω : Ordinal.{u}) * ω) = ℵ₀ := by
  rw [cof_map_of_isNormal (isNormal_mul_right omega0_pos) isSuccLimit_omega0,cof_omega0]

private theorem omega_one_tail_cof : cof ((ω₁ : Ordinal.{u}) + ω) = ℵ₀ := by
  rw [cof_add _ _ omega0_ne_zero,cof_omega0]

private theorem countable_subsets_bounded (s : Set Ordinal.{u}) (hc : s.Countable)
    (hs : ∀ x ∈ s, x < ω₁) : sSup s < ω₁ := by
  by_cases he : s.Nonempty
  · obtain ⟨f,hf⟩ := hc.exists_eq_range he
    rw [hf,sSup_range]
    apply Ordinal.iSup_lt_ord_lift
    · rw [cof_omega_one,Cardinal.mk_nat,Cardinal.lift_aleph0]
      exact aleph0_lt_aleph_one
    · intro n
      exact hs (f n) (hf ▸ Set.mem_range_self n)
  · rw [Set.not_nonempty_iff_eq_empty.mp he]
    simpa using (omega0_pos.trans omega0_lt_omega_one : (0 : Ordinal.{u}) < ω₁)

/-- Math Workspace anchor: h-8f3b1f7d16c04c61
The five actual ordinals, explicit strict cofinal sequences and
obstructions to smaller cofinal subsets, including the successor witness. -/
theorem cofinality_concrete_examples :
    cof (ω : Ordinal.{u}) = ℵ₀ ∧
    cof ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) = ℵ₀ ∧
    cof (ω₁ : Ordinal.{u}) = ℵ₁ ∧
    cof ((ω₁ : Ordinal.{u}) + ω) = ℵ₀ ∧
    cof ((ω₁ : Ordinal.{u}) + 1) = 1 ∧
    CofinalSequence (ω : Ordinal.{u}) (fun n => n) ∧
    CofinalSequence ((ω : Ordinal.{u}) ^ (2 : Ordinal.{u})) (fun n => ω * (n : Ordinal.{u})) ∧
    CofinalSequence ((ω₁ : Ordinal.{u}) + ω) (fun n => ω₁ + (n : Ordinal.{u})) ∧
    (∀ α ∈ ({ω,ω ^ (2 : Ordinal.{u}),ω₁ + ω} : Set Ordinal.{u}),
      ∀ s : Set Ordinal.{u}, s.Finite → (∀ x ∈ s, x < α) →
        ∃ β < α, ∀ x ∈ s, x < β) ∧
    (∀ s : Set Ordinal.{u}, s.Countable → (∀ x ∈ s, x < ω₁) → sSup s < ω₁) ∧
    ((ω₁ : Ordinal.{u}) < ω₁ + 1 ∧ ∀ β < ω₁ + 1, β ≤ (ω₁ : Ordinal.{u})) :=
  by
    rw [omega_pow_two]
    refine ⟨cof_omega0,omega_square_cof,cof_omega_one,omega_one_tail_cof,cof_add_one _,
      natural_sequence,omega_multiple_sequence,omega_one_tail_sequence,?_,
      countable_subsets_bounded,lt_add_one _,fun _ h => lt_add_one_iff.mp h⟩
    intro α hα s hs hbelow
    simp only [mem_insert_iff,mem_singleton_iff] at hα
    rcases hα with rfl | rfl | rfl
    · exact finite_obstruction natural_sequence s hs hbelow
    · exact finite_obstruction omega_multiple_sequence s hs hbelow
    · exact finite_obstruction omega_one_tail_sequence s hs hbelow

end MathLibrary.Logic.CofinalityConcreteExamples

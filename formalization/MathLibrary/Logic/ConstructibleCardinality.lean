import MathLibrary.Logic.ConstructibleHierarchy

namespace MathLibrary.Logic.ConstructibleCardinality

open Cardinal Ordinal ZFSet Set Order
open MathLibrary.Logic.FiniteLevyReflection
open MathLibrary.Logic.ConstructibleInitialStages (Def DefCode definedSubset)
open MathLibrary.Logic.ConstructibleHierarchy
universe u

-- Indexed first-order syntax is countable at every context size. Use the
-- generic countability derivation rather than copying a syntax encoder.
deriving instance Countable for Formula

private theorem Def_card_le (M : ZFSet.{u}) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hM : M.card ≤ κ) : (Def M).card ≤ κ := by
  let f (c : DefCode M) : (Def M : Type (u+1)) :=
    ⟨definedSubset M c, ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset,c,rfl⟩⟩
  have hf : Function.Surjective f := by
    intro X
    obtain ⟨c,hc⟩ := (ZFSet.mem_sep.mp X.2).2
    exact ⟨c,Subtype.ext hc.symm⟩
  have hκ' : ℵ₀ ≤ lift.{u+1,u} κ := by simpa using (lift_le.mpr hκ : lift.{u+1,u} ℵ₀ ≤ lift.{u+1,u} κ)
  have hM' : #M ≤ lift.{u+1,u} κ := by
    rw [ZFSet.cardinalMk_coe_sort]
    exact lift_le.mpr hM
  apply Cardinal.lift_le.{u+1,u}.mp
  rw [← ZFSet.cardinalMk_coe_sort]
  refine (mk_le_of_surjective hf).trans ?_
  unfold DefCode
  rw [mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : ℕ => lift.{u+1,u} κ) := by
      apply sum_le_sum
      intro n
      have hp : #(Formula (n+1)) ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
      have hp' : lift.{u+1,0} #(Formula (n+1)) ≤ lift.{u+1,u} κ := by
        have hl : lift.{u+1,0} #(Formula (n+1)) ≤ lift.{u+1,0} ℵ₀ := Cardinal.lift_le.mpr hp
        rw [Cardinal.lift_aleph0] at hl
        exact hl.trans hκ'
      rw [mk_prod, mk_arrow, mk_fin]
      simp only [Cardinal.lift_natCast, Cardinal.lift_uzero]
      calc
        _ ≤ lift.{u+1,u} κ * lift.{u+1,u} κ := by
          apply mul_le_mul'
          · exact hp'
          · exact (power_le_power_right hM').trans (power_nat_le hκ')
        _ = _ := mul_eq_self hκ'
    _ = ℵ₀ * lift.{u+1,u} κ := by simp [sum_const]
    _ ≤ lift.{u+1,u} κ * lift.{u+1,u} κ := mul_le_mul' hκ' le_rfl
    _ = _ := mul_eq_self hκ'

/-- A uniform upper bound simultaneously controls every level whose index has
cardinal at most the chosen infinite cardinal. -/
private theorem constructible_card_le (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ)
    (α : Ordinal.{u}) : α.card ≤ κ → (constructible α).card ≤ κ := by
  induction α using Ordinal.limitRecOn with
  | zero => intro _; simp [constructible_zero, ZFSet.card_empty]
  | succ α ih =>
    intro ha
    rw [constructible_succ]
    exact Def_card_le _ κ hκ (ih ((Ordinal.card_le_card (le_succ α)).trans ha))
  | limit α hlim ih =>
    intro ha
    rw [constructible_limit α hlim]
    have hκ' : ℵ₀ ≤ lift.{u+1,u} κ := by simpa using (lift_le.mpr hκ : lift.{u+1,u} ℵ₀ ≤ lift.{u+1,u} κ)
    apply Cardinal.lift_le.{u+1,u}.mp
    calc
      _ ≤ Cardinal.sum (fun b : Iio α => (constructible b.1).card) := ZFSet.lift_card_iUnion_le_sum_card
      _ ≤ Cardinal.sum (fun _ : Iio α => κ) := by
        apply sum_le_sum
        intro b
        exact ih b.1 b.2 ((Ordinal.card_le_card b.2.le).trans ha)
      _ = lift.{u+1,u} α.card * lift.{u+1,u} κ := by rw [sum_const, Ordinal.mk_Iio_ordinal]; simp
      _ ≤ lift.{u+1,u} κ * lift.{u+1,u} κ := mul_le_mul' (lift_le.mpr ha) le_rfl
      _ = _ := mul_eq_self hκ'

/-- Math Workspace anchor: h-ab0e1584b44061fa

External cardinality of an actual constructible level at every infinite
ordinal. This is not an assertion about a bijection internal to L. -/
theorem constructible_card_eq (α : Ordinal.{u}) (hα : ω ≤ α) :
    (constructible α).card = α.card := by
  apply le_antisymm
  · exact constructible_card_le α.card (Ordinal.aleph0_le_card.mpr hα) α le_rfl
  · rw [← Ordinal.card_toZFSet]
    apply ZFSet.card_mono
    intro x hx
    exact ((constructible_layer_properties.2.2.2 α x).mpr hx).1

end MathLibrary.Logic.ConstructibleCardinality

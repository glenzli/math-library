import MathLibrary.Logic.ClubStationary
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace MathLibrary.Logic.OrdinalMultipleClubs

open Cardinal Ordinal Set Order
open MathLibrary.Logic.ClubStationary
universe u

private theorem omega0_lt_omega1 : (ω : Ordinal.{u}) < ω₁ := by
  rw [← Cardinal.ord_aleph, ← Cardinal.ord_aleph0,Cardinal.ord_lt_ord]
  exact Cardinal.aleph0_lt_aleph_one

private theorem omegaOne_limit : IsSuccLimit (ω₁ : Ordinal.{u}) := by
  rw [← Cardinal.ord_aleph]
  exact Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le

private theorem add_omega_lt {a : Ordinal.{u}} (ha : a < ω₁) : a + ω < ω₁ := by
  rw [← Cardinal.ord_aleph,Cardinal.lt_ord,Ordinal.card_add,Ordinal.card_omega0]
  apply Cardinal.add_lt_of_lt Cardinal.aleph0_lt_aleph_one.le
  · rw [← Cardinal.lt_ord,Cardinal.ord_aleph]
    exact ha
  · exact Cardinal.aleph0_lt_aleph_one

private theorem omega_mul_lt {a : Ordinal.{u}} (ha : a < ω₁) : ω * a < ω₁ := by
  rw [← Cardinal.ord_aleph,Cardinal.lt_ord,Ordinal.card_mul,Ordinal.card_omega0]
  apply Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_aleph_one.le
  · exact Cardinal.aleph0_lt_aleph_one
  · rw [← Cardinal.lt_ord,Cardinal.ord_aleph]
    exact ha

/-- The actual n-th closed tail of nonzero limit ordinals below ω₁. -/
def limitTail (n : ℕ) : Set Ordinal.{u} :=
  {a | a < ω₁ ∧ IsSuccLimit a ∧ ω * (n : Ordinal.{u}) ≤ a}

private theorem nat_multiple_lt (n : ℕ) : (ω : Ordinal.{u}) * (n : Ordinal.{u}) < ω₁ :=
  omega_mul_lt ((Ordinal.natCast_lt_omega0 n).trans omega0_lt_omega1)

theorem limitTail_club (n : ℕ) : Club (ℵ₁ : Cardinal.{u}) (limitTail n) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [Cardinal.ord_aleph]
    exact ha.1
  · intro δ hδ hlim hsup
    have hδ' : δ < ω₁ := by simpa only [Cardinal.ord_aleph] using hδ
    refine ⟨hδ',hlim,?_⟩
    have hne : (limitTail n ∩ Iio δ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,csSup_empty] at hsup
      exact hlim.bot_lt.ne hsup
    obtain ⟨a,ha⟩ := hne
    exact ha.1.2.2.trans ha.2.le
  · intro β hβ
    have hβ' : β < ω₁ := by simpa only [Cardinal.ord_aleph] using hβ
    let t : Ordinal.{u} := max β (ω * (n : Ordinal.{u}))
    have ht : t < ω₁ := max_lt_iff.mpr ⟨hβ',nat_multiple_lt n⟩
    have hinc : t < t + ω := by
      simpa only [add_zero] using (Ordinal.isNormal_add_right t).strictMono Ordinal.omega0_pos
    exact ⟨t+ω,⟨add_omega_lt ht,Ordinal.isSuccLimit_add t Ordinal.isSuccLimit_omega0,
      (le_max_right β _).trans hinc.le⟩,(le_max_left β _).trans_lt hinc⟩

/-- Literal ordinary intersection of the countably indexed source clubs. -/
theorem limitTail_inter :
    (⋂ n : ℕ, limitTail.{u} n) =
    {a | a < ω₁ ∧ IsSuccLimit a ∧ ω * ω ≤ a} := by
  ext a
  simp only [Set.mem_iInter,limitTail,Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨(h 0).1,(h 0).2.1,?_⟩
    rw [← Ordinal.iSup_mul_natCast]
    exact Ordinal.iSup_le (fun n => (h n).2.2)
  · rintro ⟨ha,hlim,h⟩ n
    exact ⟨ha,hlim,((Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone
      (Ordinal.natCast_lt_omega0 n).le).trans h⟩

/-- The strict tail T_i in the first uncountable initial ordinal. -/
def strictTail (i : Ordinal.{u}) (_ : i < (ℵ₁ : Cardinal.{u}).ord) : Set Ordinal.{u} :=
  {a | a < ω₁ ∧ i < a}

theorem strictTail_club (i : Ordinal.{u}) (hi : i < (ℵ₁ : Cardinal.{u}).ord) :
    Club (ℵ₁ : Cardinal.{u}) (strictTail i hi) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    simpa only [Cardinal.ord_aleph] using ha.1
  · intro δ hδ hlim hsup
    have hne : (strictTail i hi ∩ Iio δ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,csSup_empty] at hsup
      exact hlim.bot_lt.ne hsup
    obtain ⟨a,ha⟩ := hne
    exact ⟨by simpa only [Cardinal.ord_aleph] using hδ,ha.1.2.trans ha.2⟩
  · intro β hβ
    have hlt : max i β < (ω₁ : Ordinal.{u}) :=
      max_lt_iff.mpr ⟨by simpa only [Cardinal.ord_aleph] using hi,
        by simpa only [Cardinal.ord_aleph] using hβ⟩
    exact ⟨succ (max i β),⟨omegaOne_limit.succ_lt hlt,(le_max_left _ _).trans_lt (Order.lt_succ _)⟩,
      (le_max_right _ _).trans_lt (Order.lt_succ _)⟩

theorem strictTail_inter :
    (⋂ i : Iio (ℵ₁ : Cardinal.{u}).ord, strictTail i.val i.2) = ∅ := by
  ext a
  simp only [Set.mem_iInter,Set.mem_empty_iff_false,strictTail,Set.mem_setOf_eq]
  constructor
  · intro h
    have h0 : (0 : Ordinal.{u}) < (ℵ₁ : Cardinal.{u}).ord := by
      rw [Cardinal.ord_aleph]
      exact omegaOne_limit.bot_lt
    have ha : a < (ℵ₁ : Cardinal.{u}).ord := by
      simpa only [Cardinal.ord_aleph] using (h ⟨0,h0⟩).1
    exact lt_irrefl a (h ⟨a,ha⟩).2
  · exact False.elim

theorem strictTail_diagonal :
    diagonal (ℵ₁ : Cardinal.{u}) strictTail = Iio (ω₁ : Ordinal.{u}) := by
  ext a
  constructor
  · intro h
    simpa only [Cardinal.ord_aleph] using h.1
  · intro ha
    exact ⟨by simpa only [Cardinal.ord_aleph] using ha,fun i _ hlt => ⟨ha,hlt⟩⟩

/-- Math Workspace anchor: h-3df9c3c45c85b7e0
Entire exercise: all specified club tails and both exact kinds of
intersection for the real domain ω₁. -/
theorem limit_tail_intersections_example :
    (∀ n, Club (ℵ₁ : Cardinal.{u}) (limitTail n)) ∧
    ((⋂ n : ℕ, limitTail.{u} n) = {a | a < ω₁ ∧ IsSuccLimit a ∧ ω * ω ≤ a}) ∧
    (∀ i hi, Club (ℵ₁ : Cardinal.{u}) (strictTail i hi)) ∧
    (⋂ i : Iio (ℵ₁ : Cardinal.{u}).ord, strictTail i.val i.2) = ∅ ∧
    diagonal (ℵ₁ : Cardinal.{u}) strictTail = Iio (ω₁ : Ordinal.{u}) :=
  ⟨limitTail_club,limitTail_inter,strictTail_club,strictTail_inter,strictTail_diagonal⟩

/-- Actual set of all values ω·ξ for ξ<ω₁, not an auxiliary approx set. -/
def omegaMultiples : Set Ordinal.{u} := Set.range (fun ξ : Iio (ω₁ : Ordinal.{u}) => ω * ξ.val)

private theorem le_omega_mul (a : Ordinal.{u}) : a ≤ ω * a :=
  Ordinal.le_mul_right a Ordinal.omega0_pos

/-- At a genuine limit point, recover the index supremum and show it is in
the range using continuity of multiplication in its right argument. -/
theorem recover_multiple_limit (δ : Ordinal.{u}) (hδ : δ < ω₁)
    (hlim : IsSuccLimit δ) (hsup : sSup (omegaMultiples ∩ Iio δ) = δ) :
    ∃ η < (ω₁ : Ordinal.{u}), (ω : Ordinal.{u}) * η = δ := by
  let indices : Set Ordinal.{u} := {ξ | ξ < ω₁ ∧ ω * ξ < δ}
  have hne : indices.Nonempty := ⟨0,omegaOne_limit.bot_lt,by simpa using hlim.bot_lt⟩
  have hbd : BddAbove indices := ⟨δ,fun ξ h => (le_omega_mul ξ).trans h.2.le⟩
  let η := sSup indices
  have hη : η ≤ δ := csSup_le hne (fun ξ h => (le_omega_mul ξ).trans h.2.le)
  refine ⟨η,hη.trans_lt hδ,?_⟩
  have he : ((ω : Ordinal.{u}) * ·) '' indices = omegaMultiples ∩ Iio δ := by
    ext a
    constructor
    · rintro ⟨ξ,hx,rfl⟩
      exact ⟨⟨⟨ξ,hx.1⟩,rfl⟩,hx.2⟩
    · rintro ⟨⟨ξ,rfl⟩,hξ⟩
      exact ⟨ξ.val,⟨ξ.2,hξ⟩,rfl⟩
  change (ω : Ordinal.{u}) * sSup indices = δ
  rw [(Ordinal.isNormal_mul_right Ordinal.omega0_pos).map_sSup hne hbd,he,hsup]

/-- Math Workspace anchor: h-02a6e9a0d69d9075
Source exercise: the multiples of ω in ω₁ form a club. Closure uses
the actual index supremum and right-argument ordinal multiplication
continuity. -/
theorem omega_multiple_club_example :
    Club (ℵ₁ : Cardinal.{u}) omegaMultiples ∧
    (∀ ξ < (ω₁ : Ordinal.{u}), (ω : Ordinal.{u}) * ξ < ω₁ ∧ ξ ≤ ω * ξ) ∧
    (∀ δ < (ω₁ : Ordinal.{u}), IsSuccLimit δ →
      sSup (omegaMultiples ∩ Iio δ) = δ →
        ∃ η < (ω₁ : Ordinal.{u}), (ω : Ordinal.{u}) * η = δ) := by
  refine ⟨⟨?_,?_,?_⟩,fun ξ h => ⟨omega_mul_lt h,le_omega_mul ξ⟩,recover_multiple_limit⟩
  · rintro a ⟨ξ,rfl⟩
    rw [Cardinal.ord_aleph]
    exact omega_mul_lt ξ.2
  · intro δ hδ hlim hsup
    obtain ⟨η,hη,he⟩ := recover_multiple_limit δ
      (by simpa only [Cardinal.ord_aleph] using hδ) hlim hsup
    exact ⟨⟨η,hη⟩,he⟩
  · intro β hβ
    have hβ' : β < ω₁ := by simpa only [Cardinal.ord_aleph] using hβ
    let ξ : Iio (ω₁ : Ordinal.{u}) := ⟨succ β,omegaOne_limit.succ_lt hβ'⟩
    exact ⟨ω*ξ.val,⟨ξ,rfl⟩,(Order.lt_succ β).trans_le (le_omega_mul ξ.val)⟩

end MathLibrary.Logic.OrdinalMultipleClubs

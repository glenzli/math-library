import MathLibrary.Logic.FullForcingTruth
import Mathlib.SetTheory.ZFC.Ordinal

namespace MathLibrary.Logic.ForcingOrdinalPreservation

open Set ZFSet Ordinal Order
open MathLibrary.Logic.AtomicForcingTruth
open MathLibrary.Logic.FullForcingTruth (Extension extension_transitive)
universe u
variable {N P : Type u}
variable (A : Names N P)

/-- The real value of a name has set rank at most the name's genuine
well-founded ordinal rank. -/
theorem value_rank_le (G : Set P) (τ : N) : (value A G τ).rank ≤ A.rank τ := by
  induction τ using (InvImage.wf A.rank Ordinal.lt_wf).induction with
  | h τ ih =>
    apply ZFSet.rank_le_iff.mpr
    intro x hx
    obtain ⟨ρ,r,hρ,_,he⟩ := (mem_value A G τ x).mp hx
    rw [← he]
    exact (ih ρ (A.lower τ ρ r hρ)).trans_lt (A.lower τ ρ r hρ)

/-- Exact child graph for check names in a given presentation. The image
contains one pair for each actual member of a, with the weakest condition;
no assertion about the value of a name is part of this condition. -/
def CheckCodes (M : ZFSet.{u}) (top : P) (check : M → N) : Prop :=
  ∀ a : M, A.children (check a) =
    {pr | ∃ b : M, b.1 ∈ a.1 ∧ pr = (check b,top)}

/-- Actual check-name values equal the corresponding old set, by
well-founded recursion in its actual member relation. -/
theorem check_value (M : ZFSet.{u}) (hM : M.IsTransitive) (top : P) (G : Set P)
    (hTop : top ∈ G) (check : M → N) (hCheck : CheckCodes A M top check) (a : M) :
    value A G (check a) = a.1 := by
  induction a using (InvImage.wf (fun a : M => a.1) ZFSet.mem_wf).induction with
  | h a ih =>
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      obtain ⟨ρ,r,hρ,_,he⟩ := (mem_value A G (check a) x).mp hx
      rw [hCheck a] at hρ
      obtain ⟨b,hba,hpair⟩ := hρ
      cases hpair
      have hx' : b.1 = x := (ih b hba).symm.trans he
      exact hx' ▸ hba
    · intro hx
      let b : M := ⟨x,hM.mem_trans hx a.2⟩
      refine (mem_value A G (check a) x).mpr ⟨check b,top,?_,hTop,ih b hx⟩
      rw [hCheck a]
      exact ⟨b,hx,rfl⟩

/-- Externally construct genuine check codes for all members of M. A ZFSet's
member type is small; Shrink merely places these actual members in the
universe of the presented names. No old-model membership of this newly
constructed presentation is claimed. -/
noncomputable def externalChecks (M : ZFSet.{u}) (top : P) :
    Names (Shrink.{u} ↥M) P where
  children := fun a =>
    {pr | ((equivShrink ↥M).symm pr.1).1 ∈ ((equivShrink ↥M).symm a).1 ∧ pr.2 = top}
  rank := fun a => ((equivShrink ↥M).symm a).1.rank
  lower := by
    intro τ ρ r h
    exact ZFSet.rank_lt_of_mem h.1

theorem externalChecks_codes (M : ZFSet.{u}) (top : P) :
    CheckCodes (externalChecks M top) M top (equivShrink ↥M) := by
  intro a
  ext pr
  rcases pr with ⟨b,r⟩
  change (((equivShrink ↥M).symm b).1 ∈ ((equivShrink ↥M).symm ((equivShrink ↥M) a)).1 ∧ r = top) ↔
    ∃ c : M, c.1 ∈ a.1 ∧ (b,r) = ((equivShrink ↥M) c,top)
  rw [Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hb,hr⟩
    exact ⟨(equivShrink ↥M).symm b,hb,Prod.ext (by simp) hr⟩
  · rintro ⟨c,hc,he⟩
    have hb : b = (equivShrink ↥M) c := congrArg Prod.fst he
    exact ⟨by rw [hb,Equiv.symm_apply_apply]; exact hc, congrArg Prod.snd he⟩

theorem external_check_value (M : ZFSet.{u}) (hM : M.IsTransitive) (top : P)
    (G : Set P) (hTop : top ∈ G) (a : M) :
    value (externalChecks M top) G ((equivShrink ↥M) a) = a.1 :=
  check_value _ M hM top G hTop _ (externalChecks_codes M top) a

/-- No new actual ordinals arise when each genuine name rank denotes a
member of the old transitive set. The condition is on ranks, not on values. -/
theorem no_new_ordinals (M : ZFSet.{u}) (hM : M.IsTransitive)
    (hRank : ∀ τ : N, (A.rank τ).toZFSet ∈ M) (G : Set P)
    (x : ZFSet.{u}) (hxord : x.IsOrdinal) (hx : x ∈ Extension A G) : x ∈ M := by
  obtain ⟨τ,he⟩ := ZFSet.mem_range.mp hx
  have hle : x.rank ≤ A.rank τ := he ▸ value_rank_le A G τ
  rcases hle.eq_or_lt with hEq | hlt
  · rw [← hxord.toZFSet_rank_eq,hEq]
    exact hRank τ
  · have hrank : x.rank < ((A.rank τ).toZFSet).rank := by simpa [Ordinal.rank_toZFSet] using hlt
    exact hM.mem_trans ((hxord.rank_lt_iff_mem (ZFSet.isOrdinal_toZFSet _)).mp hrank) (hRank τ)

variable [Preorder P]

private theorem weakest_mem (G : Set P) (hG : IsFilter G) (top : P)
    (hTop : ∀ p : P, p ≤ top) : top ∈ G := by
  obtain ⟨p,hp⟩ := hG.nonempty
  exact hG.weakClosed hp (hTop p)

/-- Math Workspace anchor: h-99059f5f94ba2ffc

External content of the textbook's name-value and ordinal-preservation
paragraph. Old check codes and name-rank membership in the transitive old
set are explicit local facts. The rank bound and the external construction
of check codes are unconditional; the no-new-ordinal claim is exact under
the stated closure facts, not an internal preservation theorem. -/
theorem name_rank_check_ordinal_preservation (M : ZFSet.{u}) (hM : M.IsTransitive)
    (top : P) (hTop : ∀ p : P, p ≤ top) (G : Set P) (hG : IsFilter G) :
    (∀ τ, (value A G τ).rank ≤ A.rank τ) ∧
    (∀ a : M, value (externalChecks M top) G ((equivShrink ↥M) a) = a.1) ∧
    (Extension A G).IsTransitive ∧
    (∀ check : M → N, CheckCodes A M top check →
      (∀ a : M, value A G (check a) = a.1) ∧ M ⊆ Extension A G ∧
      ((∀ τ : N, (A.rank τ).toZFSet ∈ M) →
        ∀ x : ZFSet.{u}, x.IsOrdinal → (x ∈ Extension A G ↔ x ∈ M))) := by
  refine ⟨value_rank_le A G,external_check_value M hM top G (weakest_mem G hG top hTop),
    extension_transitive A G,?_⟩
  intro check hCheck
  have hc := check_value A M hM top G (weakest_mem G hG top hTop) check hCheck
  have hsub : M ⊆ Extension A G := by
    intro x hx
    exact ZFSet.mem_range.mpr ⟨check ⟨x,hx⟩,hc ⟨x,hx⟩⟩
  exact ⟨hc,hsub,fun hRank x hxord => ⟨no_new_ordinals A M hM hRank G x hxord,fun h => hsub h⟩⟩

end MathLibrary.Logic.ForcingOrdinalPreservation

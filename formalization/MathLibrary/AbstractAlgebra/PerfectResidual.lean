import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The perfect residual of a finite group

We use Mathlib's derived series and represent its stable term by the
intersection of the derived subgroups.
-/

namespace MathLibrary.AbstractAlgebra.PerfectResidual

open Subgroup

variable (G : Type*) [Group G]

/-- The intersection of the derived subgroups. -/
def residual : Subgroup G := ⨅ n : ℕ, derivedSeries G n

theorem residual_le_derived_series (n : ℕ) : residual G ≤ derivedSeries G n :=
  iInf_le (derivedSeries G) n

/-- In a finite group the intersection is the eventual constant term. -/
theorem derived_series_stabilizes [Finite G] :
    ∃ N : ℕ, derivedSeries G N = residual G ∧
      ∀ n ≥ N, derivedSeries G n = residual G := by
  classical
  let possible (d : ℕ) : Prop := ∃ n : ℕ, Nat.card (derivedSeries G n) = d
  have hex : ∃ d, possible d := ⟨Nat.card (derivedSeries G 0), 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have htail (n : ℕ) (hn : N ≤ n) : derivedSeries G n = derivedSeries G N := by
    refine Subgroup.eq_of_le_of_card_ge (derivedSeries_antitone G hn) ?_
    rw [hN]
    exact Nat.find_min' hex ⟨n, rfl⟩
  have hstable : derivedSeries G N = residual G := by
    refine le_antisymm (le_iInf fun n => ?_) (residual_le_derived_series G N)
    rcases le_total n N with hn | hn
    · exact derivedSeries_antitone G hn
    · exact (htail n hn).ge
  exact ⟨N, hstable, fun n hn => (htail n hn).trans hstable⟩

variable {G}
variable {K : Type*} [Group K]

theorem map_residual_le (f : G →* K) : (residual G).map f ≤ residual K := by
  apply le_iInf
  intro n
  exact (Subgroup.map_mono (residual_le_derived_series G n)).trans
    (map_derivedSeries_le_derivedSeries f n)

instance residual_characteristic (G : Type*) [Group G] : (residual G).Characteristic :=
  Subgroup.characteristic_iff_map_le.2 fun e => map_residual_le e.toMonoidHom

/-- Math Workspace anchor: h-b7ed773d178686c7. Automorphisms fix the perfect residual. -/
theorem map_residual_aut (e : G ≃* G) : (residual G).map e.toMonoidHom = residual G :=
  Subgroup.characteristic_iff_map_eq.1 inferInstance e

theorem commutator_residual_eq [Finite G] : ⁅residual G, residual G⁆ = residual G := by
  obtain ⟨N, hN, ht⟩ := derived_series_stabilizes G
  calc
    ⁅residual G, residual G⁆ = ⁅derivedSeries G N, derivedSeries G N⁆ := by rw [hN]
    _ = derivedSeries G (N + 1) := (derivedSeries_succ G N).symm
    _ = residual G := ht _ (Nat.le_succ _)

instance residual_is_perfect (G : Type*) [Group G] [Finite G] :
    Group.IsPerfect (residual G) :=
  Subgroup.isPerfect_iff.2 (commutator_residual_eq (G := G))

/-- A perfect subgroup lies in every derived term, even when it is not normal. -/
theorem perfect_subgroup_le_derived_series (H : Subgroup G) [Group.IsPerfect H] (n : ℕ) :
    H ≤ derivedSeries G n := by
  induction n with
  | zero => exact le_top
  | succ n h =>
    rw [derivedSeries_succ, ← H.commutator_eq_self]
    exact Subgroup.commutator_mono h h

theorem perfect_subgroup_le_residual (H : Subgroup G) [Group.IsPerfect H] :
    H ≤ residual G :=
  le_iInf (perfect_subgroup_le_derived_series H)

theorem residual_eq_top_of_perfect [Group.IsPerfect G] : residual G = ⊤ :=
  le_antisymm le_top (perfect_subgroup_le_residual (⊤ : Subgroup G))

theorem residual_eq_bot_of_solvable [IsSolvable G] : residual G = ⊥ := by
  obtain ⟨n, hn⟩ := (inferInstance : IsSolvable G).solvable
  exact le_bot_iff.mp ((residual_le_derived_series G n).trans hn.le)

/-- The residual lies in the kernel of any solvable quotient. -/
theorem residual_le_of_solvable_quotient (N : Subgroup G) [N.Normal] [IsSolvable (G ⧸ N)] :
    residual G ≤ N := by
  obtain ⟨n, hn⟩ := (inferInstance : IsSolvable (G ⧸ N)).solvable
  have hm : (derivedSeries G n).map (QuotientGroup.mk' N) = ⊥ :=
    (map_derivedSeries_eq (QuotientGroup.mk'_surjective N) n).trans hn
  have h := (derivedSeries G n).map_eq_bot_iff.1 hm
  rw [QuotientGroup.ker_mk'] at h
  exact (residual_le_derived_series G n).trans h

theorem solvable_quotient_residual [Finite G] : IsSolvable (G ⧸ residual G) := by
  obtain ⟨n, hn, _⟩ := derived_series_stabilizes G
  refine ⟨n, ?_⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (residual G)), hn,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- The perfect residual of a subgroup, viewed inside the ambient group. -/
def ambientResidual (H : Subgroup G) : Subgroup G := (residual H).map H.subtype

/-- Math Workspace anchor: h-b7ed773d178686c7. Subgroup inclusion preserves residual inclusion. -/
theorem ambient_residual_mono : Monotone (ambientResidual (G := G)) := by
  intro H K hHK
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨Subgroup.inclusion hHK h, map_residual_le (Subgroup.inclusion hHK) ?_, rfl⟩
  exact ⟨h, hh, rfl⟩

/-- Math Workspace anchor: h-b7ed773d178686c7. A solvable quotient gives the first reverse inclusion. -/
theorem ambient_residual_le_of_solvable_quotient {H K : Subgroup G}
    [(H.subgroupOf K).Normal] [IsSolvable (K ⧸ H.subgroupOf K)] :
    ambientResidual K ≤ H := by
  rintro _ ⟨k, hk, rfl⟩
  exact residual_le_of_solvable_quotient (H.subgroupOf K) hk

/-- Math Workspace anchor: h-bf50f00b588bb82c. Normal inclusion with solvable quotient preserves the residual. -/
theorem ambient_residual_eq_of_solvable_quotient [Finite G] {H K : Subgroup G}
    (hHK : H ≤ K) [(H.subgroupOf K).Normal] [IsSolvable (K ⧸ H.subgroupOf K)] :
    ambientResidual H = ambientResidual K := by
  refine le_antisymm (ambient_residual_mono hHK) ?_
  let P := ambientResidual K
  have hPH : P ≤ H := ambient_residual_le_of_solvable_quotient
  letI : Group.IsPerfect P := Group.IsPerfect.map K.subtype
  let e := Subgroup.subgroupOfEquivOfLe hPH
  letI : Group.IsPerfect (P.subgroupOf H) :=
    Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hle := Subgroup.map_mono (f := H.subtype) (perfect_subgroup_le_residual (P.subgroupOf H))
  rwa [Subgroup.map_subgroupOf_eq_of_le hPH] at hle

private abbrev A5 := alternatingGroup (Fin 5)

theorem alternating_five_perfect : Group.IsPerfect A5 := by
  have hc : Subgroup.center A5 = ⊥ :=
    alternatingGroup.center_eq_bot (by simp [Nat.card_eq_fintype_card])
  have hn : (commutator A5).Normal := Subgroup.Normal.of_commutator_le A5 le_rfl
  refine ⟨hn.eq_bot_or_eq_top.resolve_left ?_⟩
  intro h
  exact bot_ne_top (hc.symm.trans ((commutator_eq_bot_iff_center_eq_top A5).mp h))

/-- Math Workspace anchor: h-b7ed773d178686c7. The trivial normal subgroup of the actual group A₅. -/
theorem alternating_five_residual_counterexample :
    residual A5 = ⊤ ∧
      ambientResidual (⊥ : Subgroup A5) = ⊥ ∧
      ¬ IsSolvable (A5 ⧸ (⊥ : Subgroup A5)) ∧
      ¬ residual A5 ≤ ambientResidual (⊥ : Subgroup A5) := by
  letI : Group.IsPerfect A5 := alternating_five_perfect
  have ht : residual A5 = ⊤ := residual_eq_top_of_perfect
  have hb : ambientResidual (⊥ : Subgroup A5) = ⊥ := by
    rw [ambientResidual, residual_eq_bot_of_solvable, Subgroup.map_bot]
  have hnot : ¬ residual A5 ≤ (⊥ : Subgroup A5) := by
    rw [ht]
    intro h
    exact bot_ne_top (le_antisymm bot_le h)
  refine ⟨ht, hb, ?_, by simpa only [hb] using hnot⟩
  intro hs
  letI := hs
  exact hnot (residual_le_of_solvable_quotient (⊥ : Subgroup A5))

end MathLibrary.AbstractAlgebra.PerfectResidual

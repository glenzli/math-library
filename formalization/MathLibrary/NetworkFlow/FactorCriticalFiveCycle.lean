import MathLibrary.NetworkFlow.FactorCriticalDeficiency
import Mathlib.Combinatorics.SimpleGraph.Circulant

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency.FiveCycleExample

private abbrev C := cycleGraph 5

private abbrev paired (v x y : Fin 5) : Prop :=
  (x = v + 1 ∧ y = v + 2) ∨ (x = v + 2 ∧ y = v + 1) ∨
    (x = v + 3 ∧ y = v + 4) ∨ (x = v + 4 ∧ y = v + 3)

private theorem paired_adj {v x y : Fin 5} (h : paired v x y) : C.Adj x y :=
  (cycleGraph_adj (n := 3)).mpr
    ((by decide : ∀ v x y : Fin 5, paired v x y → x - y = 1 ∨ y - x = 1) v x y h)

private theorem paired_mem {v x y : Fin 5} (h : paired v x y) : x ≠ v ∧ y ≠ v :=
  (by decide : ∀ v x y : Fin 5, paired v x y → x ≠ v ∧ y ≠ v) v x y h

private theorem paired_symm {v x y : Fin 5} (h : paired v x y) : paired v y x :=
  (by decide : ∀ v x y : Fin 5, paired v x y → paired v y x) v x y h

private theorem paired_unique {v x : Fin 5} (h : x ≠ v) : ∃! y, paired v x y := by
  obtain ⟨y, hy⟩ := (by decide : ∀ v x : Fin 5, x ≠ v → ∃ y, paired v x y) v x h
  refine ⟨y, hy, fun z hz => ?_⟩
  exact (by decide : ∀ v x y z : Fin 5, paired v x y → paired v x z → z = y) v x y z hy hz

/-- Along the four vertices left after omitting `v`, match the first two and the last two. -/
def matchingLeaving (v : Fin 5) : C.Subgraph where
  verts := ({v} : Set (Fin 5))ᶜ
  Adj := paired v
  adj_sub := paired_adj
  edge_vert h := (paired_mem h).1
  symm _ _ := paired_symm

theorem matchingLeaving_isMatching (v : Fin 5) : (matchingLeaving v).IsMatching := by
  intro x hx
  exact paired_unique hx

theorem matchingLeaving_unmatched (v : Fin 5) : unmatched (matchingLeaving v) = 1 := by
  simp [unmatched, matchingLeaving]

private def perfectRemaining (v : Fin 5) : (C.induce ({v} : Set (Fin 5))ᶜ).Subgraph where
  verts := Set.univ
  Adj x y := paired v x.val y.val
  adj_sub h := paired_adj h
  edge_vert _ := Set.mem_univ _
  symm _ _ := paired_symm

private theorem perfectRemaining_perfect (v : Fin 5) : (perfectRemaining v).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro x
  obtain ⟨y, hy, huniq⟩ := paired_unique x.property
  exact ⟨⟨y, (paired_mem hy).2⟩, hy, fun _ hz => Subtype.ext (huniq _ hz)⟩

/-- The five-cycle is factor-critical, via an actual perfect matching after every deletion. -/
theorem five_cycle_factor_critical : IsFactorCritical C := by
  refine ⟨⟨2, by simp⟩, fun v => ⟨perfectRemaining v, perfectRemaining_perfect v⟩⟩

private theorem neighbor_first {v y : Fin 5} (h : C.Adj (v + 1) y) (hy : y ≠ v) : y = v + 2 :=
  (by decide : ∀ v y : Fin 5, (v + 1 - y = 1 ∨ y - (v + 1) = 1) → y ≠ v → y = v + 2)
    v y ((cycleGraph_adj (n := 3)).mp h) hy

private theorem neighbor_last {v y : Fin 5} (h : C.Adj (v + 4) y) (hy : y ≠ v) : y = v + 3 :=
  (by decide : ∀ v y : Fin 5, (v + 4 - y = 1 ∨ y - (v + 4) = 1) → y ≠ v → y = v + 3)
    v y ((cycleGraph_adj (n := 3)).mp h) hy

/-- After deleting a specified point, the two endpoint edges of the residual path are forced. -/
theorem matchingLeaving_unique {v : Fin 5} {M : C.Subgraph} (hM : M.IsMatching)
    (hverts : M.verts = ({v} : Set (Fin 5))ᶜ) : M = matchingLeaving v := by
  have hv (x : Fin 5) : x ∈ M.verts ↔ x ≠ v := by rw [hverts]; rfl
  have hfirst : M.Adj (v + 1) (v + 2) := by
    have hne := (by decide : ∀ v : Fin 5, v + 1 ≠ v) v
    obtain ⟨w, hw, _⟩ := hM ((hv _).mpr hne)
    have he := neighbor_first (M.adj_sub hw) ((hv _).mp (M.edge_vert hw.symm))
    exact he ▸ hw
  have hlast : M.Adj (v + 4) (v + 3) := by
    have hne := (by decide : ∀ v : Fin 5, v + 4 ≠ v) v
    obtain ⟨w, hw, _⟩ := hM ((hv _).mpr hne)
    have he := neighbor_last (M.adj_sub hw) ((hv _).mp (M.edge_vert hw.symm))
    exact he ▸ hw
  apply SimpleGraph.Subgraph.ext hverts
  funext x y
  apply propext
  change M.Adj x y ↔ paired v x y
  constructor
  · intro h
    have hx := (hv x).mp (M.edge_vert h)
    rcases (by decide : ∀ v x : Fin 5, x ≠ v → x = v + 1 ∨ x = v + 2 ∨ x = v + 3 ∨ x = v + 4)
      v x hx with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, hM.eq_of_adj_left h hfirst⟩
    · exact Or.inr (Or.inl ⟨rfl, hM.eq_of_adj_left h hfirst.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hM.eq_of_adj_left h hlast.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hM.eq_of_adj_left h hlast⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hfirst
    · exact hfirst.symm
    · exact hlast.symm
    · exact hlast

/-- Omitting a point bijectively parametrizes every maximum matching of the cycle. -/
noncomputable def maximumMatchingsEquiv : Fin 5 ≃ {M : C.Subgraph // M.IsMatching ∧ unmatched M = 1} := by
  classical
  let f := fun v => (⟨matchingLeaving v, matchingLeaving_isMatching v, matchingLeaving_unmatched v⟩ :
    {M : C.Subgraph // M.IsMatching ∧ unmatched M = 1})
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have he : ({x} : Set (Fin 5))ᶜ = ({y} : Set (Fin 5))ᶜ :=
      congrArg (fun M : {M : C.Subgraph // M.IsMatching ∧ unmatched M = 1} => M.val.verts) h
    simpa using he
  · rintro ⟨M, hm, hu⟩
    obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hu
    have hverts : M.verts = ({v} : Set (Fin 5))ᶜ := by
      simpa using congrArg (fun s : Set (Fin 5) => sᶜ) hv
    exact ⟨v, Subtype.ext (matchingLeaving_unique hm hverts).symm⟩

/-- Exercise 17.5, the five-cycle has exactly five maximum matchings.

Math Workspace anchor: h-7bd152a9b8b9170b -/
theorem five_cycle_maximum_matching_count :
    Nat.card {M : C.Subgraph // M.IsMatching ∧ unmatched M = deficiency C} = 5 := by
  rw [(factor_critical_deficiency_one_and_unique C five_cycle_factor_critical).1]
  exact (Nat.card_congr maximumMatchingsEquiv).symm.trans (Nat.card_fin 5)

/-- The connected five-vertex star from the counterexample in the answer. -/
def fourLeafStar : SimpleGraph (Option (Fin 4)) where
  Adj v w := v.isNone ≠ w.isNone
  symm := by intro _ _ h; exact h.symm
  loopless := ⟨fun _ h => h rfl⟩

/-- Every matching of the five-vertex star covers at most the center and one leaf. -/
theorem four_leaf_star_unmatched_ge_three {M : fourLeafStar.Subgraph} (hM : M.IsMatching) :
    3 ≤ unmatched M := by
  have hle : M.verts.ncard ≤ 2 := by
    by_cases hcenter : none ∈ M.verts
    · obtain ⟨w, hw, _⟩ := hM hcenter
      have hsub : M.verts ⊆ ({none, w} : Set (Option (Fin 4))) := by
        intro v hv
        cases v with
        | none => exact Or.inl rfl
        | some i =>
          obtain ⟨p, hp, _⟩ := hM hv
          have hpCenter : p = none := by
            have h := M.adj_sub hp
            cases p <;> simp_all [fourLeafStar]
          subst p
          exact Or.inr (hM.eq_of_adj_right hp hw.symm)
      exact (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_pair (M.adj_sub hw).ne)
    · have he : M.verts = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨w, hw, _⟩ := hM hv
        have h := M.adj_sub hw
        cases v <;> cases w
        · exact hcenter hv
        · exact hcenter hv
        · exact hcenter (M.edge_vert hw.symm)
        · exact h rfl
      simp [he]
  have hsum := Set.ncard_add_ncard_compl M.verts
  change M.verts.ncard + unmatched M = Nat.card (Option (Fin 4)) at hsum
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at hsum
  omega

/-- Deleting the center leaves only isolated vertices, so the five-vertex star fails the criterion.

Math Workspace anchor: h-b65cd983f646036e -/
theorem four_leaf_star_counterexample : fourLeafStar.Connected ∧ Nat.card (Option (Fin 4)) = 5 ∧
    ¬ IsFactorCritical fourLeafStar := by
  refine ⟨⟨fun a b => ?_⟩, by rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin], ?_⟩
  · have h (v : Option (Fin 4)) : fourLeafStar.Reachable v none := by
      cases v
      · exact SimpleGraph.Reachable.rfl
      · exact (show fourLeafStar.Adj (some _) none by simp [fourLeafStar]).reachable
    exact (h a).trans (h b).symm
  · intro h
    obtain ⟨M, hM⟩ := h.2 none
    let a : (({none} : Set (Option (Fin 4)))ᶜ : Set (Option (Fin 4))) := ⟨some 0, by simp⟩
    obtain ⟨b, hb, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM a
    rcases b with ⟨b, hbn⟩
    cases b with
    | none => exact hbn rfl
    | some i => exact (M.adj_sub hb) rfl

end MathLibrary.NetworkFlow.TutteDeficiency.FiveCycleExample

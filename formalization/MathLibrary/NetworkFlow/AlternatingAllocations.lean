import MathLibrary.NetworkFlow.BarrierMatchingDecomposition
import Mathlib.Combinatorics.Hall.Basic

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency.AlternatingAllocation

variable {L R : Type*} (adj : L → R → Prop)

/-- Right neighbors of a set of left vertices. -/
def neighbors (U : Set L) : Set R := {r | ∃ l ∈ U, adj l r}

abbrev Covers (f : L ↪ R) := ∀ l, adj l (f l)

/-- Direct each unused edge from right to left and each assigned edge from left to right. -/
def Step (f : L ↪ R) : L ⊕ R → L ⊕ R → Prop
  | .inr r, .inl l => adj l r ∧ f l ≠ r
  | .inl l, .inr r => r = f l
  | .inl _, .inl _ | .inr _, .inr _ => False

def Reach (f : L ↪ R) (v : L ⊕ R) : Prop :=
  ∃ r ∉ Set.range f, Relation.ReflTransGen (Step adj f) (Sum.inr r) v

def rightReach (f : L ↪ R) : Set R := {r | Reach adj f (Sum.inr r)}
def leftReach (f : L ↪ R) : Set L := {l | Reach adj f (Sum.inl l)}

private theorem reach_step {adj : L → R → Prop} {f : L ↪ R} {u v : L ⊕ R}
    (hu : Reach adj f u) (h : Step adj f u v) : Reach adj f v := by
  obtain ⟨r, hr, hp⟩ := hu
  exact ⟨r, hr, hp.tail h⟩

theorem left_reachable_iff_partner (f : L ↪ R) (l : L) : l ∈ leftReach adj f ↔ f l ∈ rightReach adj f := by
  refine ⟨fun h => reach_step h rfl, ?_⟩
  rintro ⟨r, hr, hp⟩
  rcases hp.cases_tail with he | ⟨z, hz, hs⟩
  · exact (hr ⟨l, Sum.inr_injective he⟩).elim
  · cases z with
    | inl t =>
      have he : l = t := f.injective hs
      exact ⟨r, hr, he.symm ▸ hz⟩
    | inr t => exact hs.elim

theorem left_reachable_iff_neighbor (f : L ↪ R) (l : L) :
    l ∈ leftReach adj f ↔ ∃ r ∈ rightReach adj f, adj l r := by
  constructor
  · rintro ⟨r, hr, hp⟩
    rcases hp.cases_tail with he | ⟨z, hz, hs⟩
    · exact (Sum.inl_ne_inr he).elim
    · cases z with
      | inl t => exact hs.elim
      | inr t =>
        have h : adj l t ∧ f l ≠ t := hs
        exact ⟨t, ⟨r, hr, hz⟩, h.1⟩
  · rintro ⟨r, hr, ht⟩
    by_cases h : f l = r
    · exact (left_reachable_iff_partner adj f l).mpr (h.symm ▸ hr)
    · exact reach_step hr (show Step adj f (Sum.inr r) (Sum.inl l) from ⟨ht, h⟩)

private theorem neighbors_card_of_embedding [Finite R] {f : L ↪ R} (hf : Covers adj f) (U : Set L) :
    U.ncard ≤ (neighbors adj U).ncard := by
  have h : f '' U ⊆ neighbors adj U := by
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, hl, hf l⟩
  exact (Set.ncard_image_of_injective _ f.injective).symm.trans_le (Set.ncard_le_ncard h)

private theorem exists_cover_of_hall [Finite L] [Finite R]
    (h : ∀ U : Set L, U.ncard ≤ (neighbors adj U).ncard) : ∃ f : L ↪ R, Covers adj f := by
  classical
  letI : Fintype L := Fintype.ofFinite _
  letI : Fintype R := Fintype.ofFinite _
  have hFin (U : Finset L) : U.card ≤ (Finset.univ.filter fun r => ∃ l ∈ U, adj l r).card := by
    have he : (Finset.univ.filter fun r => ∃ l ∈ U, adj l r) = (neighbors adj (U : Set L)).toFinset := by
      ext r
      simp [neighbors]
    rw [he, ← Set.ncard_coe_finset U, ← Set.ncard_coe_finset (neighbors adj (U : Set L)).toFinset, Set.coe_toFinset]
    exact h U
  obtain ⟨f, hf, ha⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective adj).mp hFin
  exact ⟨⟨f, hf⟩, ha⟩

private theorem neighbors_avoid (r : R) (U : Set L) :
    neighbors (fun l s => adj l s ∧ s ≠ r) U = neighbors adj U \ {r} := by
  ext s
  constructor
  · rintro ⟨l, hl, hs, hn⟩
    exact ⟨⟨l, hl, hs⟩, hn⟩
  · rintro ⟨⟨l, hl, hs⟩, hn⟩
    exact ⟨l, hl, hs, hn⟩

private theorem avoid_iff_card_after_deletion [Finite L] [Finite R] (r : R) :
    (∃ f : L ↪ R, Covers adj f ∧ r ∉ Set.range f) ↔
      ∀ U : Set L, U.ncard ≤ (neighbors adj U \ {r}).ncard := by
  constructor
  · rintro ⟨f, hf, hr⟩ U
    rw [← neighbors_avoid]
    exact neighbors_card_of_embedding _ (f := f) (fun l => ⟨hf l, fun h => hr ⟨l, h⟩⟩) U
  · intro h
    obtain ⟨f, hf⟩ := exists_cover_of_hall (fun l s => adj l s ∧ s ≠ r)
      (fun U => by rw [neighbors_avoid]; exact h U)
    exact ⟨f, fun l => (hf l).1, fun ⟨l, hl⟩ => (hf l).2 hl⟩

private theorem not_reachable_of_tight_neighborhood {f : L ↪ R} {U : Set L}
    (h : f '' U = neighbors adj U) {r : R} (hr : r ∈ neighbors adj U) : r ∉ rightReach adj f := by
  rintro ⟨z, hz, hp⟩
  let P : L ⊕ R → Prop := Sum.elim (· ∈ U) (· ∈ neighbors adj U)
  have hPrior (u w : L ⊕ R) (hs : Step adj f u w) (hw : P w) : P u := by
    rcases u with l | a <;> rcases w with k | b
    · exact hs.elim
    · change b ∈ neighbors adj U at hw
      rw [← h] at hw
      obtain ⟨t, ht, he⟩ := hw
      exact (f.injective (he.trans hs)) ▸ ht
    · have he : adj k a ∧ f k ≠ a := hs
      exact ⟨k, hw, he.1⟩
    · exact hs.elim
  have hBack {b : L ⊕ R} (p : Relation.ReflTransGen (Step adj f) (Sum.inr z) b) : P b → P (Sum.inr z) := by
    induction p with
    | refl => exact id
    | tail _ he ih => exact fun x => ih (hPrior _ _ he x)
  have hRoot : z ∈ neighbors adj U := hBack hp hr
  rw [← h] at hRoot
  obtain ⟨l, _, hl⟩ := hRoot
  exact hz ⟨l, hl⟩

theorem reachable_iff_can_leave_free [Finite L] [Finite R] (f : L ↪ R) (hf : Covers adj f) (r : R) :
    r ∈ rightReach adj f ↔ ∃ g : L ↪ R, Covers adj g ∧ r ∉ Set.range g := by
  classical
  constructor
  · intro hr
    by_contra hAvoid
    have hFail := mt (avoid_iff_card_after_deletion adj r).mpr hAvoid
    push Not at hFail
    obtain ⟨U, hSmall⟩ := hFail
    have hBase := neighbors_card_of_embedding adj hf U
    have hmem : r ∈ neighbors adj U := by
      by_contra hn
      rw [Set.diff_singleton_eq_self hn] at hSmall
      omega
    have hLoss := Set.ncard_diff_singleton_add_one hmem
    have hEq : (neighbors adj U).ncard = U.ncard := by omega
    have hImage : f '' U = neighbors adj U := by
      apply Set.eq_of_subset_of_ncard_le
      · rintro _ ⟨l, hl, rfl⟩
        exact ⟨l, hl, hf l⟩
      · rw [Set.ncard_image_of_injective _ f.injective, hEq]
      · exact Set.toFinite _
    exact not_reachable_of_tight_neighborhood adj hImage hmem hr
  · intro hAvoid
    by_contra hr
    let U : Set L := (leftReach adj f)ᶜ
    have hN : neighbors adj U = (rightReach adj f)ᶜ := by
      ext x
      constructor
      · rintro ⟨l, hl, hx⟩ hReach
        exact hl ((left_reachable_iff_neighbor adj f l).mpr ⟨x, hReach, hx⟩)
      · intro hx
        have hRange : x ∈ Set.range f := by
          by_contra hn
          exact hx ⟨x, hn, Relation.ReflTransGen.refl⟩
        obtain ⟨l, rfl⟩ := hRange
        exact ⟨l, fun h => hx ((left_reachable_iff_partner adj f l).mp h), hf l⟩
    have hImage : f '' U = neighbors adj U := by
      ext x
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact ⟨l, hl, hf l⟩
      · intro hx
        rw [hN] at hx
        have hRange : x ∈ Set.range f := by
          by_contra hn
          exact hx ⟨x, hn, Relation.ReflTransGen.refl⟩
        obtain ⟨l, rfl⟩ := hRange
        exact ⟨l, fun h => hx ((left_reachable_iff_partner adj f l).mp h), rfl⟩
    have hEq : (neighbors adj U).ncard = U.ncard :=
      (congrArg Set.ncard hImage).symm.trans (Set.ncard_image_of_injective _ f.injective)
    have hmem : r ∈ neighbors adj U := hN.symm ▸ hr
    have hLoss := Set.ncard_diff_singleton_add_one hmem
    have hHall := (avoid_iff_card_after_deletion adj r).mp hAvoid U
    omega

theorem reachable_deficit [Finite L] [Finite R] (f : L ↪ R) :
    (rightReach adj f).ncard - (leftReach adj f).ncard = Nat.card R - Nat.card L := by
  classical
  have hSplit : rightReach adj f = f '' leftReach adj f ∪ (Set.range f)ᶜ := by
    ext x
    constructor
    · intro hx
      rcases em (x ∈ Set.range f) with ⟨l, rfl⟩ | h
      · exact Or.inl ⟨l, (left_reachable_iff_partner adj f l).mpr hx, rfl⟩
      · exact Or.inr h
    · rintro (⟨l, hl, rfl⟩ | h)
      · exact (left_reachable_iff_partner adj f l).mp hl
      · exact ⟨x, h, Relation.ReflTransGen.refl⟩
  have hDisj : Disjoint (f '' leftReach adj f) ((Set.range f)ᶜ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ h
    exact h ⟨a, rfl⟩
  have hc := Set.ncard_add_ncard_compl (Set.range f)
  rw [Set.ncard_range_of_injective f.injective] at hc
  rw [hSplit, Set.ncard_union_eq hDisj, Set.ncard_image_of_injective _ f.injective]
  omega

/-- A left cover can avoid every individual right vertex exactly when every nonempty left set
has at least one more neighbor than its size. -/
theorem robust_hall [Finite L] [Finite R] (f : L ↪ R) (hf : Covers adj f) :
    (∀ r : R, ∃ g : L ↪ R, Covers adj g ∧ r ∉ Set.range g) ↔
      ∀ U : Set L, U.Nonempty → U.ncard + 1 ≤ (neighbors adj U).ncard := by
  classical
  constructor
  · intro h U hU
    obtain ⟨l, hl⟩ := hU
    have hmem : f l ∈ neighbors adj U := ⟨l, hl, hf l⟩
    have hLoss := Set.ncard_diff_singleton_add_one hmem
    have hHall := (avoid_iff_card_after_deletion adj (f l)).mp (h (f l)) U
    omega
  · intro h r
    apply (avoid_iff_card_after_deletion adj r).mpr
    intro U
    by_cases hU : U.Nonempty
    · have hStrict := h U hU
      by_cases hmem : r ∈ neighbors adj U
      · have hLoss := Set.ncard_diff_singleton_add_one hmem
        omega
      · rw [Set.diff_singleton_eq_self hmem]
        omega
    · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.ncard_empty]
      exact Nat.zero_le _

open BarrierMatching in
abbrev BarrierAdjacency {V : Type*} (G : SimpleGraph V) (S : Set V) (s : S) (Q : Components G S) :=
  ∃ v : Q.supp, G.Adj s.val v.val.val

open BarrierMatching in
/-- Lemma 18.1, alternating reachability gives exactly the components that may remain unassigned,
the left neighbors of those components, and the deficiency as the difference in counts.

Math Workspace anchor: h-fe024df6193b7c76 -/
theorem barrier_reachable_rules {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Set V}
    (hS : IsMaximalDeficiencySet G S) (f : Allocation G S) :
    (∀ Q : Components G S, Q ∈ rightReach (BarrierAdjacency G S) f.val ↔
      ∃ g : Allocation G S, Q ∉ Set.range g.val) ∧
    (∀ s : S, s ∈ leftReach (BarrierAdjacency G S) f.val ↔
      ∃ Q ∈ rightReach (BarrierAdjacency G S) f.val, BarrierAdjacency G S s Q) ∧
    (rightReach (BarrierAdjacency G S) f.val).ncard - (leftReach (BarrierAdjacency G S) f.val).ncard = deficiency G := by
  refine ⟨?_, left_reachable_iff_neighbor _ _, ?_⟩
  · intro Q
    rw [reachable_iff_can_leave_free _ f.val f.property]
    exact ⟨fun ⟨g, hg, hQ⟩ => ⟨⟨g, hg⟩, hQ⟩, fun ⟨g, hg⟩ => ⟨g.val, g.property, hg⟩⟩
  · have hAll : (G.induce Sᶜ).oddComponents = Set.univ := by
      apply Set.eq_univ_of_forall
      intro Q
      have hOdd := (maximal_deficiency_components_factor_critical hS Q).1
      simpa only [Nat.card_coe_set_eq] using hOdd
    have hc : oddCount G S = Nat.card (Components G S) := by
      unfold oddCount
      rw [hAll, Set.ncard_univ]
    have hs : (oddCount G S : ℤ) - S.ncard = deficiency G := hS.1
    rw [reachable_deficit, ← hc, Nat.card_coe_set_eq]
    omega

namespace FourComponentsExample

/-- The left indices are `s,t`, and the right indices `0,1,2,3` name `Q₁,Q₂,Q₃,Q₄`. -/
def adjacent (l : Fin 2) (r : Fin 4) : Prop :=
  (l = 0 ∧ (r = 0 ∨ r = 2)) ∨ (l = 1 ∧ (r = 0 ∨ r = 1))

def initial : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)

def exchanged : Fin 2 ↪ Fin 4 := ⟨fun l => if l = 0 then 2 else 0,
  (by decide : ∀ i j : Fin 2, ((if i = 0 then 2 else 0) : Fin 4) = (if j = 0 then 2 else 0) → i = j)⟩

private theorem initial_range : Set.range initial = ({0, 1} : Set (Fin 4)) := by
  ext r
  exact (by decide : ∀ q : Fin 4, (∃ l : Fin 2, initial l = q) ↔ q = 0 ∨ q = 1) r

private theorem exchanged_range : Set.range exchanged = ({2, 0} : Set (Fin 4)) := by
  ext r
  exact (by decide : ∀ q : Fin 4, (∃ l : Fin 2, exchanged l = q) ↔ q = 2 ∨ q = 0) r

theorem initial_cover_and_roots : Covers adjacent initial ∧ (Set.range initial)ᶜ = ({2, 3} : Set (Fin 4)) ∧
    ∀ l : Fin 2, ¬ adjacent l 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (by decide : ∀ l : Fin 2, (l = 0 ∧ (initial l = 0 ∨ initial l = 2)) ∨
      (l = 1 ∧ (initial l = 0 ∨ initial l = 1)))
  · rw [initial_range]
    ext r
    exact (by decide : ∀ q : Fin 4, ¬ (q = 0 ∨ q = 1) ↔ q = 2 ∨ q = 3) r
  · exact (by decide : ∀ l : Fin 2, ¬ ((l = 0 ∧ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2)) ∨
      (l = 1 ∧ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1))))

private theorem step_one : Step adjacent initial (Sum.inr 2) (Sum.inl 0) :=
  ⟨Or.inl ⟨rfl, Or.inr rfl⟩, by decide⟩

private theorem step_two : Step adjacent initial (Sum.inl 0) (Sum.inr 0) := rfl

private theorem step_three : Step adjacent initial (Sum.inr 0) (Sum.inl 1) :=
  ⟨Or.inr ⟨rfl, Or.inl rfl⟩, by decide⟩

private theorem step_four : Step adjacent initial (Sum.inl 1) (Sum.inr 1) := rfl

/-- Exercise 18.1, the four specified edges form the directed path from `Q₃` to `Q₂`.

Math Workspace anchor: h-3968407c4397e6ad -/
theorem route_to_second :
    Step adjacent initial (Sum.inr 2) (Sum.inl 0) ∧ Step adjacent initial (Sum.inl 0) (Sum.inr 0) ∧
      Step adjacent initial (Sum.inr 0) (Sum.inl 1) ∧ Step adjacent initial (Sum.inl 1) (Sum.inr 1) ∧
      Relation.ReflTransGen (Step adjacent initial) (Sum.inr 2) (Sum.inr 1) :=
  ⟨step_one, step_two, step_three, step_four,
    (((Relation.ReflTransGen.single step_one).tail step_two).tail step_three).tail step_four⟩

theorem exchanged_cover : Covers adjacent exchanged ∧ (Set.range exchanged)ᶜ = ({1, 3} : Set (Fin 4)) := by
  refine ⟨?_, ?_⟩
  · exact (by decide : ∀ l : Fin 2, (l = 0 ∧ (exchanged l = 0 ∨ exchanged l = 2)) ∨
      (l = 1 ∧ (exchanged l = 0 ∨ exchanged l = 1)))
  · rw [exchanged_range]
    ext r
    exact (by decide : ∀ q : Fin 4, ¬ (q = 2 ∨ q = 0) ↔ q = 1 ∨ q = 3) r

theorem reachable_sets : rightReach adjacent initial = Set.univ ∧ leftReach adjacent initial = Set.univ ∧
    (rightReach adjacent initial).ncard - (leftReach adjacent initial).ncard = 2 := by
  have h2 : (2 : Fin 4) ∉ Set.range initial := by rw [initial_range]; simp
  have h3 : (3 : Fin 4) ∉ Set.range initial := by rw [initial_range]; simp
  have hLeft : leftReach adjacent initial = Set.univ := by
    apply Set.eq_univ_of_forall
    intro l
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) l with rfl | rfl
    · exact ⟨2, h2, Relation.ReflTransGen.single step_one⟩
    · exact ⟨2, h2, ((Relation.ReflTransGen.single step_one).tail step_two).tail step_three⟩
  have hRight : rightReach adjacent initial = Set.univ := by
    apply Set.eq_univ_of_forall
    intro r
    rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) r with rfl | rfl | rfl | rfl
    · exact ⟨2, h2, (Relation.ReflTransGen.single step_one).tail step_two⟩
    · exact ⟨2, h2, route_to_second.2.2.2.2⟩
    · exact ⟨2, h2, Relation.ReflTransGen.refl⟩
    · exact ⟨3, h3, Relation.ReflTransGen.refl⟩
  exact ⟨hRight, hLeft, by simp [hRight, hLeft]⟩

end FourComponentsExample

end MathLibrary.NetworkFlow.TutteDeficiency.AlternatingAllocation

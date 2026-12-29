import MathLibrary.AnalyticCombinatorics.ForestContraction

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section
attribute [local instance] forestComponentFintype forestComponentSupportFintype
variable {V : Type}

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem representative_reachable {G : SimpleGraph V} (r : V → V)
    (hAdj : ∀ a b, G.Adj a b → r a=r b) (hR : ∀ a, G.Reachable a (r a))
    (a b : V) : G.Reachable a b ↔ r a=r b := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h p ih => exact (hAdj _ _ h).trans ih
  · intro h
    exact (hR a).trans (h ▸ (hR b).symm)

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem representative_component_eq {G : SimpleGraph V} (r : V → V)
    (hAdj : ∀ a b, G.Adj a b → r a=r b) (hR : ∀ a, G.Reachable a (r a))
    (a b : V) : G.connectedComponentMk a=G.connectedComponentMk b ↔ r a=r b :=
  ⟨fun h => (representative_reachable r hAdj hR a b).mp (ConnectedComponent.exact h),
    fun h => ConnectedComponent.sound ((representative_reachable r hAdj hR a b).mpr h)⟩

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem representative_size {G : SimpleGraph V} (r : V → V)
    (hAdj : ∀ a b, G.Adj a b → r a=r b) (hR : ∀ a, G.Reachable a (r a))
    (a : V) (S : Finset V) (hS : ∀ b, r b=r a ↔ b∈S) :
    componentSize (G.connectedComponentMk a)=S.card := by
  let e : ↥(G.connectedComponentMk a).supp ≃ ↥S :=
    Equiv.subtypeEquiv (Equiv.refl V) (by
      intro b
      rw [ConnectedComponent.mem_supp_iff,representative_component_eq r hAdj hR]
      exact hS b)
  unfold componentSize
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem representative_product {G : SimpleGraph V} [Finite V] (r : V → V)
    (hAdj : ∀ a b, G.Adj a b → r a=r b) (hR : ∀ a, G.Reachable a (r a))
    (S : Finset V) (hFix : ∀ a∈S, r a=a)
    (hIso : ∀ a, r a∉S → ∀ b, r b=r a → b=a) :
    forestComponentProduct G = ∏ a∈S, componentSize (G.connectedComponentMk a) := by
  classical
  unfold forestComponentProduct
  let I := S.image G.connectedComponentMk
  calc
    _ = ∏ i∈I, componentSize i := by
      symm
      apply Finset.prod_subset (subset_univ I)
      intro i _ hi
      obtain ⟨a,rfl⟩ := i.exists_rep
      have hna : r a∉S := by
        intro h
        apply hi
        apply mem_image.mpr
        exact ⟨r a,h,(ConnectedComponent.sound (hR a)).symm⟩
      have hs : componentSize (G.connectedComponentMk a)=({a} : Finset V).card :=
        representative_size r hAdj hR a {a} (fun b => by
          rw [mem_singleton]
          exact ⟨hIso a hna b,fun h => congrArg r h⟩)
      change componentSize (G.connectedComponentMk a)=1
      rw [hs,card_singleton]
    _ = _ := by
      apply Finset.prod_image
      intro a ha b hb h
      have hr := (representative_component_eq r hAdj hR a b).mp h
      simpa [hFix a ha,hFix b hb] using hr

/-- Math Workspace anchor: h-646d76c423382454 -/
def oneEdgeRep [DecidableEq V] (a b : V) (v : V) : V :=
  if v=b then a else v

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem edge_rep_adj [DecidableEq V] {a b : V} (hab : a≠b) (u v : V)
    (h : (edge a b).Adj u v) : oneEdgeRep a b u=oneEdgeRep a b v := by
  rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [oneEdgeRep,hab]
  · simp [oneEdgeRep,hab]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem edge_rep_reach [DecidableEq V] {a b : V} (hab : a≠b) (v : V) :
    (edge a b).Reachable v (oneEdgeRep a b v) := by
  by_cases h : v=b
  · subst v
    simpa [oneEdgeRep] using ((edge_adj a b b a).mpr ⟨Or.inr ⟨rfl,rfl⟩,hab.symm⟩).reachable
  · simp [oneEdgeRep,h]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem edge_acyclic (a b : V) (hab : a≠b) : (edge a b).IsAcyclic := by
  rw [←bot_sup_eq (edge a b)]
  apply (isAcyclic_bot (V:=V)).isAcyclic_sup_fromEdgeSet_of_not_reachable
  intro h
  obtain ⟨c,hc⟩ := h.nonempty_neighborSet_left hab
  exact (SimpleGraph.bot_adj a c).mp hc

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem edge_card (a b : V) (hab : a≠b) :
    Nat.card (edge a b).edgeSet=1 := by
  rw [edge_edgeSet_of_ne hab]
  exact Nat.card_unique

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem edge_component_size [DecidableEq V] {a b : V} (hab : a≠b) :
    componentSize ((edge a b).connectedComponentMk a)=2 := by
  rw [representative_size (oneEdgeRep a b) (edge_rep_adj hab) (edge_rep_reach hab) a {a,b}]
  · simp [hab]
  · intro v
    by_cases h : v=b
    · simp [oneEdgeRep,h,hab]
    · simp [oneEdgeRep,h,hab]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem edge_component_product [Finite V] [DecidableEq V] {a b : V} (hab : a≠b) :
    forestComponentProduct (edge a b)=2 := by
  rw [representative_product (oneEdgeRep a b) (edge_rep_adj hab) (edge_rep_reach hab) {a}]
  · rw [prod_singleton,edge_component_size hab]
  · intro v hv
    rw [mem_singleton.mp hv]
    simp [oneEdgeRep,hab]
  · intro u hu v hv
    by_cases h : u=b
    · simp [oneEdgeRep,h] at hu
    · by_cases k : v=b
      · simp [oneEdgeRep,k,h] at hv
        simp [oneEdgeRep,←hv] at hu
      · simpa [oneEdgeRep,h,k] using hv

/-- Math Workspace anchor: h-646d76c423382454 -/
def disjointEdgeRep [DecidableEq V] (a b c d : V) (v : V) : V :=
  if v=b then a else if v=d then c else v

/-- Math Workspace anchor: h-646d76c423382454 -/
def adjacentEdgeRep [DecidableEq V] (a b c : V) (v : V) : V :=
  if v=b ∨ v=c then a else v

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_rep_adj [DecidableEq V] {a b c d : V}
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (u v : V) (h : (edge a b ⊔ edge c d).Adj u v) :
    disjointEdgeRep a b c d u=disjointEdgeRep a b c d v := by
  rcases h with h|h
  · rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [disjointEdgeRep,hab,had]
  · rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [disjointEdgeRep,hbc.symm,hbd.symm,hcd]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_rep_reach [DecidableEq V] {a b c d : V}
    (hab : a≠b) (hcd : c≠d) (v : V) :
    (edge a b ⊔ edge c d).Reachable v (disjointEdgeRep a b c d v) := by
  by_cases h : v=b
  · subst v
    simpa [disjointEdgeRep] using (((edge_adj a b b a).mpr ⟨Or.inr ⟨rfl,rfl⟩,hab.symm⟩).reachable.mono le_sup_left :
      (edge a b ⊔ edge c d).Reachable b a)
  · by_cases k : v=d
    · subst v
      simpa [disjointEdgeRep,h] using (((edge_adj c d d c).mpr ⟨Or.inr ⟨rfl,rfl⟩,hcd.symm⟩).reachable.mono le_sup_right :
        (edge a b ⊔ edge c d).Reachable d c)
    · simp [disjointEdgeRep,h,k]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_rep_adj [DecidableEq V] {a b c : V} (hab : a≠b) (hac : a≠c)
    (u v : V) (h : (edge a b ⊔ edge b c).Adj u v) :
    adjacentEdgeRep a b c u=adjacentEdgeRep a b c v := by
  rcases h with h|h
  · rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [adjacentEdgeRep,hab,hac]
  · rcases (edge_adj _ _ _ _).mp h |>.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [adjacentEdgeRep]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_rep_reach [DecidableEq V] {a b c : V} (hab : a≠b) (hbc : b≠c)
    (v : V) : (edge a b ⊔ edge b c).Reachable v (adjacentEdgeRep a b c v) := by
  have hba : (edge a b ⊔ edge b c).Reachable b a :=
    ((edge_adj a b b a).mpr ⟨Or.inr ⟨rfl,rfl⟩,hab.symm⟩).reachable.mono le_sup_left
  have hcb : (edge a b ⊔ edge b c).Reachable c b :=
    ((edge_adj b c c b).mpr ⟨Or.inr ⟨rfl,rfl⟩,hbc.symm⟩).reachable.mono le_sup_right
  by_cases h : v=b
  · subst v
    simpa [adjacentEdgeRep] using hba
  · by_cases k : v=c
    · subst v
      simpa [adjacentEdgeRep] using hcb.trans hba
    · simp [adjacentEdgeRep,h,k]


/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_acyclic [DecidableEq V] {a b c d : V}
    (hab : a≠b) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    (edge a b ⊔ edge c d).IsAcyclic := by
  apply (edge_acyclic a b hab).isAcyclic_sup_fromEdgeSet_of_not_reachable
  intro h
  have hh := (representative_reachable (oneEdgeRep a b) (edge_rep_adj hab) (edge_rep_reach hab) c d).mp h
  exact hcd (by simpa [oneEdgeRep,hbc.symm,hbd.symm] using hh)

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_acyclic [DecidableEq V] {a b c : V}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (edge a b ⊔ edge b c).IsAcyclic := by
  apply (edge_acyclic a b hab).isAcyclic_sup_fromEdgeSet_of_not_reachable
  intro h
  have hh := (representative_reachable (oneEdgeRep a b) (edge_rep_adj hab) (edge_rep_reach hab) b c).mp h
  exact hac (by simpa [oneEdgeRep,hbc.symm] using hh)

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem twoEdges_card (a b c d : V) (hab : a≠b) (hcd : c≠d)
    (he : s(a,b)≠s(c,d)) : Nat.card (edge a b ⊔ edge c d).edgeSet=2 := by
  classical
  have hs : (edge a b ⊔ edge c d).edgeSet=↑({s(a,b),s(c,d)} : Finset (Sym2 V)) := by
    rw [edgeSet_sup,edge_edgeSet_of_ne hab,edge_edgeSet_of_ne hcd]
    ext e
    simp [or_comm]
  rw [hs]
  change Nat.card ↥({s(a,b),s(c,d)} : Finset (Sym2 V))=2
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [he]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_component_a_size [DecidableEq V] {a b c d : V}
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    componentSize ((edge a b ⊔ edge c d).connectedComponentMk a)=2 := by
  rw [representative_size (disjointEdgeRep a b c d) (disjointEdges_rep_adj hab hac had hbc hbd hcd)
      (disjointEdges_rep_reach hab hcd) a {a,b}]
  · simp [hab]
  · intro v
    by_cases h : v=b
    · simp [disjointEdgeRep,h,hab,had]
    · by_cases k : v=d
      · simp [disjointEdgeRep,k,hab,had,had.symm,hac.symm,hbd.symm]
      · simp [disjointEdgeRep,h,k,hab,had]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_component_c_size [DecidableEq V] {a b c d : V}
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    componentSize ((edge a b ⊔ edge c d).connectedComponentMk c)=2 := by
  rw [representative_size (disjointEdgeRep a b c d) (disjointEdges_rep_adj hab hac had hbc hbd hcd)
      (disjointEdges_rep_reach hab hcd) c {c,d}]
  · simp [hcd]
  · intro v
    by_cases h : v=b
    · simp [disjointEdgeRep,h,hbc,hbc.symm,hcd,hac,hbd]
    · by_cases k : v=d
      · simp [disjointEdgeRep,k,hbc.symm,hcd,hbd.symm]
      · simp [disjointEdgeRep,h,k,hbc.symm,hcd]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_component_product [Finite V] [DecidableEq V] {a b c d : V}
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    forestComponentProduct (edge a b ⊔ edge c d)=4 := by
  rw [representative_product (disjointEdgeRep a b c d) (disjointEdges_rep_adj hab hac had hbc hbd hcd)
      (disjointEdges_rep_reach hab hcd) {a,c}]
  · rw [prod_insert (notMem_singleton.mpr hac),prod_singleton,
      disjointEdges_component_a_size hab hac had hbc hbd hcd,
      disjointEdges_component_c_size hab hac had hbc hbd hcd]
    decide
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · simp [disjointEdgeRep,hab,had]
    · rw [mem_singleton.mp hv]
      simp [disjointEdgeRep,hbc.symm,hcd]
  · intro u hu v hv
    by_cases h : u=b
    · simp only [disjointEdgeRep,if_pos h] at hu
      exact (hu (mem_insert_self _ _)).elim
    · by_cases k : u=d
      · simp only [disjointEdgeRep,if_neg h,if_pos k] at hu
        exact (hu (mem_insert_of_mem (mem_singleton_self c))).elim
      · have hu' : u∉({a,c} : Finset V) := by simpa only [disjointEdgeRep,if_neg h,if_neg k] using hu
        by_cases e : v=b
        · have he : a=u := by simpa only [disjointEdgeRep,if_pos e,if_neg h,if_neg k] using hv
          exact (hu' (mem_insert.mpr (Or.inl he.symm))).elim
        · by_cases f : v=d
          · have he : c=u := by simpa only [disjointEdgeRep,if_neg e,if_pos f,if_neg h,if_neg k] using hv
            exact (hu' (mem_insert.mpr (Or.inr (mem_singleton.mpr he.symm)))).elim
          · simpa only [disjointEdgeRep,if_neg h,if_neg k,if_neg e,if_neg f] using hv

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_component_a_size [DecidableEq V] {a b c : V}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    componentSize ((edge a b ⊔ edge b c).connectedComponentMk a)=3 := by
  rw [representative_size (adjacentEdgeRep a b c) (adjacentEdges_rep_adj hab hac)
      (adjacentEdges_rep_reach hab hbc) a {a,b,c}]
  · simp [hab,hac,hbc]
  · intro v
    by_cases h : v=b
    · simp [adjacentEdgeRep,h,hab,hac]
    · by_cases k : v=c
      · simp [adjacentEdgeRep,k,hab,hac]
      · simp [adjacentEdgeRep,h,k,hab,hac]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_component_product [Finite V] [DecidableEq V] {a b c : V}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    forestComponentProduct (edge a b ⊔ edge b c)=3 := by
  rw [representative_product (adjacentEdgeRep a b c) (adjacentEdges_rep_adj hab hac)
      (adjacentEdges_rep_reach hab hbc) {a}]
  · rw [prod_singleton,adjacentEdges_component_a_size hab hac hbc]
  · intro v hv
    rw [mem_singleton.mp hv]
    simp [adjacentEdgeRep,hab,hac]
  · intro u hu v hv
    by_cases h : u=b ∨ u=c
    · simp [adjacentEdgeRep,h] at hu
    · by_cases k : v=b ∨ v=c
      · have he : a=u := by simpa [adjacentEdgeRep,h,k] using hv
        have hu' : u∉({a} : Finset V) := by simpa only [adjacentEdgeRep,if_neg h] using hu
        exact (hu' (mem_singleton.mpr he.symm)).elim
      · simpa [adjacentEdgeRep,h,k] using hv


/-- Math Workspace anchor: h-646d76c423382454 -/
theorem edge_component_count (n : ℕ) (a b : Fin n) (hab : a≠b) :
    forestComponentCount (edge a b)=n-1 := by
  letI : Nonempty (Fin n) := ⟨a⟩
  have h := forestEdge_count (edge_acyclic a b hab)
  rw [edge_card a b hab,Nat.card_fin] at h
  omega

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_component_count (n : ℕ) (a b c d : Fin n)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    forestComponentCount (edge a b ⊔ edge c d)=n-2 := by
  letI : Nonempty (Fin n) := ⟨a⟩
  have h := forestEdge_count (disjointEdges_acyclic hab hbc hbd hcd)
  have he : s(a,b)≠s(c,d) := fun h => (Sym2.eq_iff.mp h).elim (fun hh => hac hh.1) (fun hh => had hh.1)
  rw [twoEdges_card a b c d hab hcd he,Nat.card_fin] at h
  omega

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_component_count (n : ℕ) (a b c : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    forestComponentCount (edge a b ⊔ edge b c)=n-2 := by
  letI : Nonempty (Fin n) := ⟨a⟩
  have h := forestEdge_count (adjacentEdges_acyclic hab hac hbc)
  have he : s(a,b)≠s(b,c) := fun h => (Sym2.eq_iff.mp h).elim (fun hh => hab hh.1) (fun hh => hac hh.1)
  rw [twoEdges_card a b b c hab hbc he,Nat.card_fin] at h
  omega

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem oneEdge_completion_count (n : ℕ) (hn : 4≤n) (a b : Fin n) (hab : a≠b) :
    Nat.card (ForestCompletion (edge a b))=2*n^(n-3) := by
  have hc := edge_component_count n a b hab
  rw [forestCompletion_count_fin n _ (edge_acyclic a b hab) (by rw [hc]; omega),
    hc,edge_component_product hab,show n-1-2=n-3 by omega,mul_comm]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_completion_count (n : ℕ) (hn : 4≤n) (a b c d : Fin n)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    Nat.card (ForestCompletion (edge a b ⊔ edge c d))=4*n^(n-4) := by
  have hc := disjointEdges_component_count n a b c d hab hac had hbc hbd hcd
  rw [forestCompletion_count_fin n _ (disjointEdges_acyclic hab hbc hbd hcd) (by rw [hc]; omega),
    hc,disjointEdges_component_product hab hac had hbc hbd hcd,show n-2-2=n-4 by omega,mul_comm]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_completion_count (n : ℕ) (hn : 4≤n) (a b c : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    Nat.card (ForestCompletion (edge a b ⊔ edge b c))=3*n^(n-4) := by
  have hc := adjacentEdges_component_count n a b c hab hac hbc
  rw [forestCompletion_count_fin n _ (adjacentEdges_acyclic hab hac hbc) (by rw [hc]; omega),
    hc,adjacentEdges_component_product hab hac hbc,show n-2-2=n-4 by omega,mul_comm]

/-- Math Workspace anchor: h-646d76c423382454 -/
def uniformTreeProb (n : ℕ) (E : LabelledTree (Fin n) → Prop) : ℚ :=
  (Nat.card {T : LabelledTree (Fin n) // E T} : ℚ)/(labelledTreeCount n : ℚ)

/-- Math Workspace anchor: h-646d76c423382454 -/
def treeEdgeEvent (n : ℕ) (a b : Fin n) (T : LabelledTree (Fin n)) : Prop :=
  T.val.Adj a b

/-- Math Workspace anchor: h-646d76c423382454 -/
def independentTreeEvents (n : ℕ) (E G : LabelledTree (Fin n) → Prop) : Prop :=
  uniformTreeProb n (fun T => E T ∧ G T)=uniformTreeProb n E*uniformTreeProb n G

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem uniformTreeProb_of_contains (n : ℕ) (F : SimpleGraph (Fin n))
    (E : LabelledTree (Fin n) → Prop) (h : ∀ T, F≤T.val ↔ E T) :
    uniformTreeProb n E = (Nat.card (ForestCompletion F):ℚ)/(labelledTreeCount n:ℚ) := by
  unfold uniformTreeProb
  have he : ForestCompletion F ≃ {T : LabelledTree (Fin n) // E T} :=
    Equiv.subtypeEquiv (Equiv.refl _) h
  rw [Nat.card_congr he]

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem oneEdge_probability (n : ℕ) (hn : 4≤n) (a b : Fin n) (hab : a≠b) :
    uniformTreeProb n (treeEdgeEvent n a b)=2/(n:ℚ) := by
  rw [uniformTreeProb_of_contains n (edge a b) _ (fun T => by rw [edge_le_iff]; simp [hab,treeEdgeEvent]),
    oneEdge_completion_count n hn a b hab,cayley_unrooted n (by omega),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    show n-2=n-3+1 by omega,pow_succ]
  have hn0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  norm_num

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_probability (n : ℕ) (hn : 4≤n) (a b c d : Fin n)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    uniformTreeProb n (fun T => treeEdgeEvent n a b T ∧ treeEdgeEvent n c d T)=4/(n:ℚ)^2 := by
  rw [uniformTreeProb_of_contains n (edge a b ⊔ edge c d) _ (fun T => by
      rw [sup_le_iff,edge_le_iff,edge_le_iff]
      simp [hab,hcd,treeEdgeEvent]),
    disjointEdges_completion_count n hn a b c d hab hac had hbc hbd hcd,
    cayley_unrooted n (by omega),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    show n-2=n-4+2 by omega,pow_add]
  have hn0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  norm_num

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_probability (n : ℕ) (hn : 4≤n) (a b c : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    uniformTreeProb n (fun T => treeEdgeEvent n a b T ∧ treeEdgeEvent n b c T)=3/(n:ℚ)^2 := by
  rw [uniformTreeProb_of_contains n (edge a b ⊔ edge b c) _ (fun T => by
      rw [sup_le_iff,edge_le_iff,edge_le_iff]
      simp [hab,hbc,treeEdgeEvent]),
    adjacentEdges_completion_count n hn a b c hab hac hbc,
    cayley_unrooted n (by omega),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    show n-2=n-4+2 by omega,pow_add]
  have hn0 : (n:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  norm_num

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem disjointEdges_independent (n : ℕ) (hn : 4≤n) (a b c d : Fin n)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    independentTreeEvents n (treeEdgeEvent n a b) (treeEdgeEvent n c d) := by
  unfold independentTreeEvents
  rw [disjointEdges_probability n hn a b c d hab hac had hbc hbd hcd,
    oneEdge_probability n hn a b hab,oneEdge_probability n hn c d hcd]
  ring

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_strictly_smaller (n : ℕ) (hn : 4≤n) (a b c : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    uniformTreeProb n (fun T => treeEdgeEvent n a b T ∧ treeEdgeEvent n b c T) <
      uniformTreeProb n (treeEdgeEvent n a b)*uniformTreeProb n (treeEdgeEvent n b c) := by
  rw [adjacentEdges_probability n hn a b c hab hac hbc,
    oneEdge_probability n hn a b hab,oneEdge_probability n hn b c hbc]
  have hn0 : 0<(n:ℚ) := by exact_mod_cast (show 0<n by omega)
  rw [show (2/(n:ℚ))*(2/(n:ℚ))=4/(n:ℚ)^2 by ring]
  exact div_lt_div_of_pos_right (by norm_num) (pow_pos hn0 2)

/-- Math Workspace anchor: h-646d76c423382454 -/
theorem adjacentEdges_not_independent (n : ℕ) (hn : 4≤n) (a b c : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ¬ independentTreeEvents n (treeEdgeEvent n a b) (treeEdgeEvent n b c) :=
  ne_of_lt (adjacentEdges_strictly_smaller n hn a b c hab hac hbc)

end
end MathLibrary.AnalyticCombinatorics

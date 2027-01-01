import MathLibrary.AnalyticCombinatorics.MappingTwoPointLaw
import MathLibrary.AnalyticCombinatorics.RootedForestDegree

namespace MathLibrary.AnalyticCombinatorics
open Function SimpleGraph Finset
open scoped Classical

noncomputable section

/-- Every cycle of the actual cycle-cut graph belongs to a single root fibre,
which has already been proved to be a tree. Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCut_acyclic (n : ℕ) (f : Fin n → Fin n) :
    (mappingGraph (mappingForest f)).IsAcyclic := by
  intro x p hp
  let r := mappingRoot f x
  let S : Set (Fin n) := {y | mappingRoot f y=r}
  have hs : ∀ y∈p.support, y∈S := by
    intro y hy
    obtain ⟨q,s,_⟩ := Walk.mem_support_iff_exists_append.mp hy
    exact ((mappingForest_reachable_iff f x y).1 q.reachable).symm
  let q := p.induce S hs
  have hm : q.map (Embedding.induce _).toHom=p := Walk.map_induce p hs
  have hq : q.IsCycle := by
    rw [←hm] at hp
    exact (Walk.map_isCycle_iff_of_injective (Embedding.induce (G:=mappingGraph (mappingForest f)) S).injective).mp hp
  have he : (mappingGraph (mappingForest f)).induce S = mappingGraph (mappingFiberParent f r) := by
    ext y z
    exact (mappingFiber_adjacency f r y z).symm
  exact (he ▸ (mappingFiber_isTree f r (mappingRoot_periodic f x)).isAcyclic) q hq

/-- Actual root-labelled undirected forest obtained by cutting cyclic arrows. Math Workspace anchor: h-8f9007926905fc06 -/
def mappingAsRootedForest (n : ℕ) (f : Fin n → Fin n) : RootedForest (Fin n) :=
  ⟨⟨mappingGraph (mappingForest f),mappingCyclicPoints n f⟩,
    mappingCut_acyclic n f,
    by
      intro x hx y hy hxy
      have he := (mappingForest_reachable_iff f x y).mp hxy
      rw [mappingRoot_eq_of_periodic f ((mappingCyclicPoints_mem n f x).mp hx),
        mappingRoot_eq_of_periodic f ((mappingCyclicPoints_mem n f y).mp hy)] at he
      exact he,
    by
      intro C
      obtain ⟨x,hx⟩ := C.nonempty_supp
      refine ⟨mappingRoot f x,(mappingCyclicPoints_mem n f _).mpr (mappingRoot_periodic f x),?_⟩
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact (ConnectedComponent.sound ((mappingForest_reachable_iff f _ x).mpr
        (mappingRoot_eq_of_periodic f (mappingRoot_periodic f x)))).trans hx⟩

variable {U : Type}

/-- The unique labelled root contained in the component of x. Math Workspace anchor: h-8f9007926905fc06 -/
def actualForestRoot (A : RootedForest U) (x : U) : ↥A.val.2 :=
  (rootedForest_componentEquiv A).symm (A.val.1.connectedComponentMk x)

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestRoot_reachable (A : RootedForest U) (x : U) :
    A.val.1.Reachable x (actualForestRoot A x).val := by
  have h := (rootedForest_componentEquiv A).apply_symm_apply (A.val.1.connectedComponentMk x)
  change A.val.1.connectedComponentMk (actualForestRoot A x).val = A.val.1.connectedComponentMk x at h
  exact (ConnectedComponent.exact h).symm

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestRoot_of_root (A : RootedForest U) (x : U) (hx : x∈A.val.2) :
    (actualForestRoot A x).val=x := by
  exact A.property.2.1 _ (actualForestRoot A x).property _ hx (actualForestRoot_reachable A x).symm

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestRoot_invariant (A : RootedForest U) {x y : U}
    (h : A.val.1.Reachable x y) : actualForestRoot A x=actualForestRoot A y :=
  congrArg (rootedForest_componentEquiv A).symm (ConnectedComponent.sound h)

/-- A finite rooted forest's distance to its actual component root. Math Workspace anchor: h-8f9007926905fc06 -/
def actualForestDepth (A : RootedForest U) (x : U) : ℕ :=
  A.val.1.dist x (actualForestRoot A x).val

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestDepth_zero (A : RootedForest U) (x : U) :
    actualForestDepth A x=0 ↔ x∈A.val.2 := by
  rw [actualForestDepth,(actualForestRoot_reachable A x).dist_eq_zero_iff]
  constructor
  · intro h
    rw [h]
    exact (actualForestRoot A x).property
  · intro h
    exact (actualForestRoot_of_root A x h).symm

/-- A shortest walk toward the root has a first edge reducing distance by one. Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestParent_exists (A : RootedForest U) (x : U) (hx : x∉A.val.2) :
    ∃ y, A.val.1.Adj x y ∧ actualForestDepth A y+1=actualForestDepth A x := by
  obtain ⟨p,hp⟩ := (actualForestRoot_reachable A x).exists_walk_length_eq_dist
  have hpos : 0<actualForestDepth A x := Nat.pos_of_ne_zero fun h => hx ((actualForestDepth_zero A x).1 h)
  have hp' : p.length=actualForestDepth A x := hp
  have hn : ¬p.Nil := by
    rw [Walk.not_nil_iff_lt_length,hp']
    exact hpos
  let y := p.snd
  have ha : A.val.1.Adj x y := p.adj_snd hn
  refine ⟨y,ha,?_⟩
  have hr := actualForestRoot_invariant A ha.reachable
  have hd : actualForestDepth A y ≤ p.tail.length := by
    unfold actualForestDepth
    rw [←hr]
    exact dist_le p.tail
  have htail : p.tail.length+1=p.length := Walk.length_tail_add_one hn
  have ht := ha.reachable.dist_triangle_left (actualForestRoot A x).val
  rw [dist_eq_one_iff_adj.mpr ha] at ht
  have ht' : actualForestDepth A x ≤ 1+actualForestDepth A y := by
    unfold actualForestDepth
    rw [←hr]
    exact ht
  omega

/-- In a forest the descent neighbour is unique: two distinct first edges
of shortest paths to the same root would violate uniqueness of paths. Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestParent_unique (A : RootedForest U) (x y z : U)
    (hy : A.val.1.Adj x y) (hz : A.val.1.Adj x z)
    (hdy : actualForestDepth A y+1=actualForestDepth A x)
    (hdz : actualForestDepth A z+1=actualForestDepth A x) : y=z := by
  let r := (actualForestRoot A x).val
  have hry : A.val.1.Reachable y r := hy.reachable.symm.trans (actualForestRoot_reachable A x)
  have hrz : A.val.1.Reachable z r := hz.reachable.symm.trans (actualForestRoot_reachable A x)
  obtain ⟨p,hp⟩ := hry.exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := hrz.exists_walk_length_eq_dist
  have hpy : p.length=actualForestDepth A y := by
    rw [hp,actualForestDepth,←actualForestRoot_invariant A hy.reachable]
  have hqz : q.length=actualForestDepth A z := by
    rw [hq,actualForestDepth,←actualForestRoot_invariant A hz.reachable]
  have h₁ : (p.cons hy).length=A.val.1.dist x r := by
    rw [Walk.length_cons,hpy,hdy]
    rfl
  have h₂ : (q.cons hz).length=A.val.1.dist x r := by
    rw [Walk.length_cons,hqz,hdz]
    rfl
  have he := (isAcyclic_iff_path_unique.mp A.property.1)
    ⟨p.cons hy,(p.cons hy).isPath_of_length_eq_dist h₁⟩
    ⟨q.cons hz,(q.cons hz).isPath_of_length_eq_dist h₂⟩
  exact (Walk.snd_cons p hy).symm.trans ((congrArg (fun u : A.val.1.Path x r => u.val.snd) he).trans (Walk.snd_cons q hz))

/-- Canonical orientation of the actual rooted forest. At a root the
parent map is fixed; elsewhere it takes the unique descent edge. Math Workspace anchor: h-8f9007926905fc06 -/
def actualForestParent (A : RootedForest U) (x : U) : U :=
  if hx : x∈A.val.2 then x else Classical.choose (actualForestParent_exists A x hx)

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestParent_of_root (A : RootedForest U) {x : U} (hx : x∈A.val.2) :
    actualForestParent A x=x := by simp [actualForestParent,hx]

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestParent_of_nonroot (A : RootedForest U) {x : U} (hx : x∉A.val.2) :
    A.val.1.Adj x (actualForestParent A x) ∧
      actualForestDepth A (actualForestParent A x)+1=actualForestDepth A x := by
  rw [actualForestParent,dif_neg hx]
  exact Classical.choose_spec (actualForestParent_exists A x hx)

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestParent_fixed_iff (A : RootedForest U) (x : U) :
    actualForestParent A x=x ↔ x∈A.val.2 := by
  constructor
  · intro h
    by_contra hx
    exact (actualForestParent_of_nonroot A hx).1.ne h.symm
  · exact actualForestParent_of_root A

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestParent_reaches (A : RootedForest U) (x : U) :
    ∃ j : ℕ, (actualForestParent A)^[j] x∈A.val.2 := by
  suffices h : ∀ j : ℕ, ∀ x : U, actualForestDepth A x=j →
      (actualForestParent A)^[j] x∈A.val.2 by exact ⟨actualForestDepth A x,h _ x rfl⟩
  intro j
  induction j with
  | zero =>
      intro x hx
      simpa using (actualForestDepth_zero A x).mp hx
  | succ j ih =>
      intro x hx
      have hn : x∉A.val.2 := fun hr => by have hh := (actualForestDepth_zero A x).mpr hr; omega
      have hd := (actualForestParent_of_nonroot A hn).2
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

/-- The actual oriented parent graph recovers every edge of the original
rooted forest, by uniqueness and the one-step distance property. Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForestParent_graph (A : RootedForest U) :
    mappingGraph (actualForestParent A)=A.val.1 := by
  ext x y
  constructor
  · rintro ⟨hne,h⟩
    rcases h with h|h
    · have hn : x∉A.val.2 := fun hx => hne ((actualForestParent_of_root A hx).symm.trans h)
      simpa only [h] using (actualForestParent_of_nonroot A hn).1
    · have hn : y∉A.val.2 := fun hy => hne (h.symm.trans (actualForestParent_of_root A hy))
      simpa only [h] using (actualForestParent_of_nonroot A hn).1.symm
  · intro ha
    have hr := actualForestRoot_invariant A ha.reachable
    have hd := A.property.1.dist_eq_dist_add_one_of_adj_of_reachable (actualForestRoot A x).val ha
      (actualForestRoot_reachable A x).symm
    rw [dist_comm (v:=x),dist_comm (v:=y),hr] at hd
    have hd' : actualForestDepth A x=actualForestDepth A y+1 ∨ actualForestDepth A y=actualForestDepth A x+1 := by
      unfold actualForestDepth
      rw [hr]
      exact hd
    refine ⟨ha.ne,?_⟩
    rcases hd' with hd'|hd'
    · left
      have hn : x∉A.val.2 := fun hx => by have h0 := (actualForestDepth_zero A x).mpr hx; omega
      obtain ⟨hb,hb'⟩ := actualForestParent_of_nonroot A hn
      exact actualForestParent_unique A x _ y hb ha hb' hd'.symm
    · right
      have hn : y∉A.val.2 := fun hy => by have h0 := (actualForestDepth_zero A y).mpr hy; omega
      obtain ⟨hb,hb'⟩ := actualForestParent_of_nonroot A hn
      exact actualForestParent_unique A y _ x hb ha.symm hb' hd'.symm

/-- Compose the canonical tree orientation with a genuine permutation of
its root labels. Math Workspace anchor: h-8f9007926905fc06 -/
def actualForestDecomposition (A : RootedForest U) (p : Equiv.Perm ↥A.val.2) : MappingDecomposition U where
  roots := A.val.2
  parent := actualForestParent A
  cyclic := p
  fixed_iff := actualForestParent_fixed_iff A
  reaches := actualForestParent_reaches A

/-- The actual root chosen in a cut function forest is its first cyclic vertex. Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingAsRootedForest_root (n : ℕ) (f : Fin n → Fin n) (x : Fin n) :
    (actualForestRoot (mappingAsRootedForest n f) x).val=mappingRoot f x := by
  have h := actualForestRoot_reachable (mappingAsRootedForest n f) x
  have he := (mappingForest_reachable_iff f x _).mp h
  rw [mappingRoot_eq_of_periodic f ((mappingCyclicPoints_mem n f _).mp (actualForestRoot (mappingAsRootedForest n f) x).property)] at he
  exact he.symm

/-- Along any edge of the cut graph the original first-arrival height may
rise by at most one. Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCut_edge_height (n : ℕ) (f : Fin n → Fin n) {x y : Fin n}
    (h : (mappingGraph (mappingForest f)).Adj x y) : mappingHeight f x ≤ mappingHeight f y+1 := by
  rcases (mappingForest_adjacency f x y).mp h with ⟨_,⟨hx,hxy⟩|⟨hy,hyx⟩⟩
  · have he := mappingHeight_step f x hx
    rw [hxy] at he
    omega
  · have he := mappingHeight_step f y hy
    rw [hyx] at he
    omega

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCut_walk_height (n : ℕ) (f : Fin n → Fin n) {x y : Fin n}
    (p : (mappingGraph (mappingForest f)).Walk x y) : mappingHeight f x ≤ mappingHeight f y+p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
      have hh := mappingCut_edge_height n f h
      rw [Walk.length_cons]
      omega

/-- The original height equals graph distance to the first-arrival root:
shortest paths cannot descend by more than one per edge, and the original
parent trajectory supplies exactly that length. Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCut_distance_height (n : ℕ) (f : Fin n → Fin n) (x : Fin n) :
    (mappingGraph (mappingForest f)).dist x (mappingRoot f x)=mappingHeight f x := by
  let G := mappingGraph (mappingForest f)
  have hr : G.Reachable x (mappingRoot f x) := by
    rw [mappingForest_reachable_iff,mappingRoot_eq_of_periodic f (mappingRoot_periodic f x)]
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  have hle := mappingCut_walk_height n f p
  rw [(mappingHeight_zero_iff f _).mpr (mappingRoot_periodic f x),zero_add,hp] at hle
  refine le_antisymm ?_ hle
  suffices h : ∀ j : ℕ, ∀ z : Fin n, mappingHeight f z=j → G.dist z (mappingRoot f z)≤j by
    exact h _ x rfl
  intro j
  induction j with
  | zero =>
      intro z hz
      rw [mappingRoot_eq_of_periodic f ((mappingHeight_zero_iff f z).mp hz),dist_self]
  | succ j ih =>
      intro z hz
      have hn : z∉periodicPts f := fun hp => by have hh := (mappingHeight_zero_iff f z).mpr hp; omega
      have hs:=mappingHeight_step f z hn
      have hh : mappingHeight f (f z)=j := by omega
      have ha : G.Adj z (f z) := (mappingForest_adjacency f z (f z)).mpr
        ⟨fun h => hn ⟨1,by decide,by simpa [IsPeriodicPt,IsFixedPt] using h.symm⟩,Or.inl ⟨hn,rfl⟩⟩
      have hi:=ih (f z) hh
      calc
        G.dist z (mappingRoot f z) ≤ 1+G.dist (f z) (mappingRoot f z) := by
          simpa only [dist_eq_one_iff_adj.mpr ha] using ha.reachable.dist_triangle_left (mappingRoot f z)
        _ = 1+G.dist (f z) (mappingRoot f (f z)) := by rw [mappingRoot_step f z hn]
        _ ≤ j+1 := by omega

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingAsRootedForest_depth (n : ℕ) (f : Fin n → Fin n) (x : Fin n) :
    actualForestDepth (mappingAsRootedForest n f) x=mappingHeight f x := by
  unfold actualForestDepth
  rw [mappingAsRootedForest_root]
  exact mappingCut_distance_height n f x

/-- Cutting and canonically orienting the actual forest recovers the exact
first-arrival parent map, not merely its edge count. Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingAsRootedForest_parent (n : ℕ) (f : Fin n → Fin n) :
    actualForestParent (mappingAsRootedForest n f)=mappingForest f := by
  funext x
  let A:=mappingAsRootedForest n f
  by_cases hx : x∈periodicPts f
  · have hr : x∈A.val.2 := (mappingCyclicPoints_mem n f x).mpr hx
    rw [actualForestParent_of_root A hr,mappingForest_eq_of_periodic f hx]
  · have hn : x∉A.val.2 := fun hr => hx ((mappingCyclicPoints_mem n f x).mp hr)
    have ha : A.val.1.Adj x (f x) := (mappingForest_adjacency f x (f x)).mpr
      ⟨fun h => hx ⟨1,by decide,by simpa [IsPeriodicPt,IsFixedPt] using h.symm⟩,Or.inl ⟨hx,rfl⟩⟩
    have hd : actualForestDepth A (f x)+1=actualForestDepth A x := by
      change actualForestDepth (mappingAsRootedForest n f) (f x)+1=actualForestDepth (mappingAsRootedForest n f) x
      rw [mappingAsRootedForest_depth,mappingAsRootedForest_depth]
      exact mappingHeight_step f x hx
    obtain ⟨hb,hb'⟩ := actualForestParent_of_nonroot A hn
    rw [mappingForest_eq_of_not_periodic f hx]
    exact actualForestParent_unique A x _ (f x) hb ha hb' hd

/-- Reassembling a rooted forest and cutting cyclic arrows again recovers
its root labels and the actual undirected forest simultaneously. Math Workspace anchor: h-8f9007926905fc06 -/
theorem actualForest_assemble_recover (n : ℕ) (A : RootedForest (Fin n)) (p : Equiv.Perm ↥A.val.2) :
    mappingAsRootedForest n (actualForestDecomposition A p).assemble=A := by
  apply Subtype.ext
  apply Prod.ext
  · change mappingGraph (mappingForest (actualForestDecomposition A p).assemble)=A.val.1
    rw [(actualForestDecomposition A p).parent_recovered]
    exact actualForestParent_graph A
  · ext x
    change x∈mappingCyclicPoints n (actualForestDecomposition A p).assemble ↔ x∈A.val.2
    rw [mappingCyclicPoints_mem,(actualForestDecomposition A p).roots_eq_periodicPts]
    rfl

/-- Real root permutation of a finite map, on the same rooted-forest label set. Math Workspace anchor: h-8f9007926905fc06 -/
def mappingForestRootPerm (n : ℕ) (f : Fin n → Fin n) : Equiv.Perm ↥(mappingAsRootedForest n f).val.2 :=
  (Equiv.subtypeEquivRight (mappingCyclicPoints_mem n f)).permCongr.symm (mappingCyclePermutation f)

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingForestRootPerm_val (n : ℕ) (f : Fin n → Fin n)
    (x : ↥(mappingAsRootedForest n f).val.2) : (mappingForestRootPerm n f x).val=f x.val := rfl

/-- Math Workspace anchor: h-8f9007926905fc06 -/
abbrev MappingCyclicEvent (n k : ℕ) := {f : Fin n → Fin n // mappingCyclicCount n f=k}

/-- Math Workspace anchor: h-8f9007926905fc06 -/
def mappingForestWithK (n k : ℕ) (f : MappingCyclicEvent n k) : RootedForestWithK (Fin n) k :=
  ⟨mappingAsRootedForest n f.val,by rw [rootedForest_components_card]; exact f.property⟩

/-- Number the genuine root set by Fin k; no graph labels are forgotten. Math Workspace anchor: h-8f9007926905fc06 -/
def mappingRootNumbering {n k : ℕ} (A : RootedForestWithK (Fin n) k) : ↥A.val.val.2 ≃ Fin k :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,←rootedForest_components_card]; exact A.property)

/-- Math Workspace anchor: h-8f9007926905fc06 -/
def mappingForestPermEncode (n k : ℕ) (f : MappingCyclicEvent n k) :
    RootedForestWithK (Fin n) k × Equiv.Perm (Fin k) :=
  ⟨mappingForestWithK n k f,(mappingRootNumbering (mappingForestWithK n k f)).permCongr (mappingForestRootPerm n f.val)⟩

/-- Math Workspace anchor: h-8f9007926905fc06 -/
def mappingForestPermDecode (n k : ℕ) (q : RootedForestWithK (Fin n) k × Equiv.Perm (Fin k)) : MappingCyclicEvent n k :=
  let d:=actualForestDecomposition q.1.val ((mappingRootNumbering q.1).permCongr.symm q.2)
  ⟨d.assemble,by
    have h : mappingCyclicPoints n d.assemble=q.1.val.val.2 := by
      ext x
      rw [mappingCyclicPoints_mem,d.roots_eq_periodicPts]
      rfl
    change (mappingCyclicPoints n d.assemble).card=k
    rw [h,←rootedForest_components_card]
    exact q.1.property⟩

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingForestPermDecode_forest (n k : ℕ) (q : RootedForestWithK (Fin n) k × Equiv.Perm (Fin k)) :
    mappingForestWithK n k (mappingForestPermDecode n k q)=q.1 := by
  apply Subtype.ext
  exact actualForest_assemble_recover n q.1.val ((mappingRootNumbering q.1).permCongr.symm q.2)

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingForestPermEncode_action (n k : ℕ) (f : MappingCyclicEvent n k)
    (x : ↥(mappingForestWithK n k f).val.val.2) :
    ((mappingRootNumbering (mappingForestWithK n k f)).symm
      ((mappingForestPermEncode n k f).2 (mappingRootNumbering (mappingForestWithK n k f) x))).val=f.val x.val := by
  unfold mappingForestPermEncode
  simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact mappingForestRootPerm_val n f.val x

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingForestPermDecode_root_action (n k : ℕ) (q : RootedForestWithK (Fin n) k × Equiv.Perm (Fin k))
    (x : ↥q.1.val.val.2) : (mappingForestPermDecode n k q).val x.val =
      ((mappingRootNumbering q.1).symm (q.2 (mappingRootNumbering q.1 x))).val := by
  exact (actualForestDecomposition q.1.val ((mappingRootNumbering q.1).permCongr.symm q.2)).assemble_of_root x.property

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingForestPermDecode_nonroot_action (n k : ℕ) (q : RootedForestWithK (Fin n) k × Equiv.Perm (Fin k))
    (x : Fin n) (hx : x∉q.1.val.val.2) : (mappingForestPermDecode n k q).val x = actualForestParent q.1.val x := by
  exact (actualForestDecomposition q.1.val ((mappingRootNumbering q.1).permCongr.symm q.2)).assemble_of_nonroot hx

/-- Genuine bijection: arbitrary finite map with k actual cyclic vertices
is an actual labelled forest of k rooted components plus a permutation
of the k roots. The inverse recovers the function pointwise. Math Workspace anchor: h-8f9007926905fc06 -/
def mappingCyclicEventEquiv (n k : ℕ) : MappingCyclicEvent n k ≃
    RootedForestWithK (Fin n) k × Equiv.Perm (Fin k) where
  toFun := mappingForestPermEncode n k
  invFun := mappingForestPermDecode n k
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : x∈(mappingForestWithK n k f).val.val.2
    · exact (mappingForestPermDecode_root_action n k (mappingForestPermEncode n k f) ⟨x,hx⟩).trans
        (mappingForestPermEncode_action n k f ⟨x,hx⟩)
    · rw [mappingForestPermDecode_nonroot_action n k (mappingForestPermEncode n k f) x hx]
      change actualForestParent (mappingAsRootedForest n f.val) x=f.val x
      rw [mappingAsRootedForest_parent,mappingForest_eq_of_not_periodic f.val (fun hp => hx ((mappingCyclicPoints_mem n f.val x).mpr hp))]
  right_inv q := by
    have hA:=mappingForestPermDecode_forest n k q
    apply Prod.ext
    · exact hA
    · apply Equiv.ext
      intro i
      let f:=mappingForestPermDecode n k q
      let A:=mappingForestWithK n k f
      have hh : A=q.1 := hA
      let x : ↥A.val.val.2 := (mappingRootNumbering A).symm i
      have he := mappingForestPermEncode_action n k f x
      have he' : ((mappingRootNumbering A).symm ((mappingForestPermEncode n k f).2 i)).val=f.val x.val := by
        change ((mappingRootNumbering A).symm ((mappingForestPermEncode n k f).2 (mappingRootNumbering A x))).val=f.val x.val at he
        rw [show mappingRootNumbering A x=i from (mappingRootNumbering A).apply_symm_apply i] at he
        exact he
      let y : ↥q.1.val.val.2 := (mappingRootNumbering q.1).symm i
      have hy : x.val=y.val := by unfold x y; rw [hh]
      rw [hy,mappingForestPermDecode_root_action n k q y] at he'
      have hp : ((mappingRootNumbering A).symm ((mappingForestPermEncode n k f).2 i)).val = ((mappingRootNumbering q.1).symm (q.2 i)).val := by
        simpa only [y,Equiv.apply_symm_apply] using he'
      apply (mappingRootNumbering q.1).symm.injective
      apply Subtype.ext
      rw [hh] at hp
      exact hp

/-- Count on actual event fibres via the verified rooted-forest theorem. Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicEventCount_forest (n k : ℕ) :
    mappingCyclicEventCount n k=rootedForestCount n k*k.factorial := by
  change Fintype.card (MappingCyclicEvent n k)=_
  rw [←Nat.card_eq_fintype_card,Nat.card_congr (mappingCyclicEventEquiv n k),Nat.card_prod,←rootedForestCount,
    Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

/-- The first formula (32.2), derived from actual function counts. Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicProbability_formula (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    mappingCyclicProbability n k=((k:ℝ)/n)*((n.descFactorial k:ℝ)/(n:ℝ)^k) := by
  have hn : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hR : (rootedForestCount n k:ℝ)=(n.choose k:ℝ)*((k:ℝ)/n)*(n:ℝ)^(n-k) := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) (rootedForestCount_formula n k hk hkn)
    push_cast at h
    exact h
  have hp : (n:ℝ)^n=(n:ℝ)^(n-k)*(n:ℝ)^k := by rw [←pow_add,Nat.sub_add_cancel hkn]
  rw [mappingCyclicProbability_card,mappingCyclicEventCount_forest,Nat.cast_mul,hR,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,hp]
  field_simp

/-- Exact probability on the actual upper event of the same finite PMF. Math Workspace anchor: h-8f9007926905fc06 -/
def mappingCyclicTailProbability (n m : ℕ) : ℝ :=
  ((mappingUniformPMF n).toOuterMeasure {f | m≤mappingCyclicCount n f}).toReal

/-- Math Workspace anchor: h-8f9007926905fc06 -/
def mappingCyclicTailCount (n m : ℕ) : ℕ :=
  Fintype.card {f : Fin n → Fin n // m≤mappingCyclicCount n f}

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicTailProbability_card (n m : ℕ) :
    mappingCyclicTailProbability n m=(mappingCyclicTailCount n m:ℝ)/(n:ℝ)^n := by
  letI : Nonempty (Fin n → Fin n) := ⟨id⟩
  rw [mappingCyclicTailProbability,mappingUniformPMF,PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    mappingSampleSpace_card,Nat.cast_pow]
  rfl

/-- Split the upper event into the exact value and strict upper event. Math Workspace anchor: h-8f9007926905fc06 -/
def mappingCyclicTailSplit (n m : ℕ) : {f : Fin n → Fin n // m≤mappingCyclicCount n f} ≃
    MappingCyclicEvent n m ⊕ {f : Fin n → Fin n // m+1≤mappingCyclicCount n f} where
  toFun f := if h : mappingCyclicCount n f.val=m then Sum.inl ⟨f.val,h⟩ else Sum.inr ⟨f.val,by have := f.property; omega⟩
  invFun := Sum.elim (fun f=>⟨f.val,by have := f.property; omega⟩) (fun f=>⟨f.val,by have := f.property; omega⟩)
  left_inv f := by by_cases h : mappingCyclicCount n f.val=m <;> simp [h]
  right_inv f := by
    rcases f with f|f
    · simp [f.property]
    · have h : mappingCyclicCount n f.val≠m := by have := f.property; omega
      simp [h]

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicTailCount_step (n m : ℕ) :
    mappingCyclicTailCount n m = mappingCyclicEventCount n m+mappingCyclicTailCount n (m+1) := by
  unfold mappingCyclicTailCount mappingCyclicEventCount
  rw [Fintype.card_congr (mappingCyclicTailSplit n m),Fintype.card_sum]

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicTailProbability_step (n m : ℕ) :
    mappingCyclicTailProbability n m=mappingCyclicProbability n m+mappingCyclicTailProbability n (m+1) := by
  rw [mappingCyclicTailProbability_card,mappingCyclicProbability_card,mappingCyclicTailProbability_card,
    mappingCyclicTailCount_step,Nat.cast_add,add_div]

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicTailProbability_above (n m : ℕ) (h : n<m) : mappingCyclicTailProbability n m=0 := by
  letI : IsEmpty {f : Fin n → Fin n // m≤mappingCyclicCount n f} := ⟨fun f => by
    have hp := f.property; have hm := mappingCyclicCount_le n f.val; omega⟩
  rw [mappingCyclicTailProbability_card,mappingCyclicTailCount,Fintype.card_of_isEmpty]
  simp

/-- Math Workspace anchor: h-8f9007926905fc06 -/
def mappingDescendingRatio (n m : ℕ) : ℝ := (n.descFactorial m:ℝ)/(n:ℝ)^m

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingDescendingRatio_step (n m : ℕ) (hn : 0<n) (hm : m≤n) :
    mappingDescendingRatio n m = ((m:ℝ)/n)*mappingDescendingRatio n m+mappingDescendingRatio n (m+1) := by
  unfold mappingDescendingRatio
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hm,pow_succ]
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp; ring

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingDescendingRatio_above (n m : ℕ) (h : n<m) : mappingDescendingRatio n m=0 := by
  rw [mappingDescendingRatio,Nat.descFactorial_of_lt h]
  simp

/-- The second formula (32.2), by finite backwards telescoping over actual
probability events, including the zero probability above n. Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicTailProbability_formula (n m : ℕ) (hm : 0<m) (hmn : m≤n) :
    mappingCyclicTailProbability n m=(n.descFactorial m:ℝ)/(n:ℝ)^m := by
  have hn : 0<n := hm.trans_le hmn
  suffices h : ∀ d : ℕ, ∀ j : ℕ, 0<j → j+d=n+1 →
      mappingCyclicTailProbability n j=mappingDescendingRatio n j from
    h (n+1-m) m hm (by omega)
  intro d
  induction d with
  | zero =>
      intro j _ hj
      rw [mappingCyclicTailProbability_above n j (by omega),mappingDescendingRatio_above n j (by omega)]
  | succ d ih =>
      intro j hj he
      have hjn : j≤n := by omega
      have hi:=ih (j+1) (by omega) (by omega)
      rw [mappingCyclicTailProbability_step,mappingCyclicProbability_formula n j hj hjn,hi,
        mappingDescendingRatio_step n j hn hjn]
      rfl

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicProbability_invalid (n m : ℕ) (hn : 0<n) (hm : m=0 ∨ n<m) :
    mappingCyclicProbability n m=0 := by
  letI : IsEmpty (MappingCyclicEvent n m) := ⟨fun f => by
    have hp:=mappingCyclicCount_pos n hn f.val
    have hl:=mappingCyclicCount_le n f.val
    have he:=f.property
    omega⟩
  rw [mappingCyclicProbability_card,mappingCyclicEventCount,Fintype.card_of_isEmpty]
  simp

/-- Math Workspace anchor: h-8f9007926905fc06 -/
theorem mappingCyclicTailProbability_one (n : ℕ) (hn : 0<n) : mappingCyclicTailProbability n 1=1 := by
  rw [mappingCyclicTailProbability_formula n 1 (by decide) hn,Nat.descFactorial_one,pow_one]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

end
end MathLibrary.AnalyticCombinatorics

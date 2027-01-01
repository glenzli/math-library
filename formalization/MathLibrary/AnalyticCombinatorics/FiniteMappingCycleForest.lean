import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MathLibrary.AnalyticCombinatorics

open Function SimpleGraph
noncomputable section

variable {V : Type*}

/-- The actual undirected graph obtained from the arrows of a function.
A loop is irrelevant to weak connectivity, but is kept in the periodic orbit
as a directed cycle of length one. Math Workspace anchor: h-c355b3f0163fef4f -/
def mappingGraph (f : V → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (f x = y ∨ f y = x)
  symm := by
    rintro x y ⟨hne,h⟩
    exact ⟨hne.symm,h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingGraph_next (f : V → V) (x : V) :
    (mappingGraph f).Reachable x (f x) := by
  by_cases h : x = f x
  · simpa only [←h] using (SimpleGraph.Reachable.refl (G:=mappingGraph f) x)
  · exact (show (mappingGraph f).Adj x (f x) from ⟨h,Or.inl rfl⟩).reachable

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingGraph_iterate (f : V → V) (n : ℕ) (x : V) :
    (mappingGraph f).Reachable x (f^[n] x) := by
  induction n generalizing x with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (mappingGraph_next f x).trans (ih (f x))

/-- Finiteness forces each trajectory to reach an actual periodic point. Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mapping_eventually_periodic [Finite V] (f : V → V) (x : V) :
    ∃ n : ℕ, f^[n] x ∈ periodicPts f := by
  obtain ⟨m,n,heq,hne⟩ : ∃ m n : ℕ, f^[m] x = f^[n] x ∧ m ≠ n := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] x)
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨m,n-m,by omega,?_⟩
    change f^[n-m] (f^[m] x) = f^[m] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact heq.symm
  · refine ⟨n,m-n,by omega,?_⟩
    change f^[m-n] (f^[n] x) = f^[n] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact heq

/-- First arrival time at the actual cyclic set, not a choice of an arbitrary
periodic point. Math Workspace anchor: h-c355b3f0163fef4f -/
def mappingHeight [Finite V] (f : V → V) (x : V) : ℕ := by
  classical
  exact Nat.find (mapping_eventually_periodic f x)

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingHeight_spec [Finite V] (f : V → V) (x : V) :
    f^[mappingHeight f x] x ∈ periodicPts f := by
  classical
  exact Nat.find_spec (mapping_eventually_periodic f x)

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingHeight_le [Finite V] (f : V → V) (x : V) {m : ℕ}
    (hm : f^[m] x ∈ periodicPts f) : mappingHeight f x ≤ m := by
  classical
  exact Nat.find_min' (mapping_eventually_periodic f x) hm

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingHeight_zero_iff [Finite V] (f : V → V) (x : V) :
    mappingHeight f x = 0 ↔ x ∈ periodicPts f := by
  constructor
  · intro h
    simpa [h] using mappingHeight_spec f x
  · intro h
    exact Nat.eq_zero_of_le_zero (mappingHeight_le f x (m:=0) (by simpa using h))

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingHeight_step [Finite V] (f : V → V) (x : V)
    (hx : x ∉ periodicPts f) : mappingHeight f (f x) + 1 = mappingHeight f x := by
  have hpos : 0 < mappingHeight f x :=
    Nat.pos_of_ne_zero (fun h => hx ((mappingHeight_zero_iff f x).1 h))
  have h₁ : mappingHeight f x ≤ mappingHeight f (f x)+1 :=
    mappingHeight_le f x (by
      rw [Function.iterate_succ_apply]
      exact mappingHeight_spec f (f x))
  have hh := mappingHeight_spec f x
  have he : mappingHeight f x = mappingHeight f x-1+1 := by omega
  have h₂ : mappingHeight f (f x) ≤ mappingHeight f x-1 :=
    mappingHeight_le f (f x) (by
      rw [he, Function.iterate_succ_apply] at hh
      exact hh)
  omega

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
def mappingRoot [Finite V] (f : V → V) (x : V) : V :=
  f^[mappingHeight f x] x

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingRoot_periodic [Finite V] (f : V → V) (x : V) :
    mappingRoot f x ∈ periodicPts f :=
  mappingHeight_spec f x

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingRoot_eq_of_periodic [Finite V] (f : V → V) {x : V}
    (hx : x ∈ periodicPts f) : mappingRoot f x = x := by
  simp [mappingRoot,(mappingHeight_zero_iff f x).2 hx]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingRoot_step [Finite V] (f : V → V) (x : V)
    (hx : x ∉ periodicPts f) : mappingRoot f (f x) = mappingRoot f x := by
  unfold mappingRoot
  rw [← mappingHeight_step f x hx, Function.iterate_succ_apply]

/-- Mathlib's actual rotation-quotiented finite directed orbit of the first
cycle reached by each vertex. Math Workspace anchor: h-c355b3f0163fef4f -/
def mappingCycle [Finite V] (f : V → V) (x : V) : Cycle V :=
  periodicOrbit f (mappingRoot f x)

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingCycle_periodic [Finite V] (f : V → V) {x : V}
    (hx : x ∈ periodicPts f) : mappingCycle f x = periodicOrbit f x := by
  rw [mappingCycle,mappingRoot_eq_of_periodic f hx]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingCycle_step [Finite V] (f : V → V) (x : V) :
    mappingCycle f (f x) = mappingCycle f x := by
  by_cases hx : x ∈ periodicPts f
  · have hy : f x ∈ periodicPts f := (Function.bijOn_periodicPts f).mapsTo hx
    rw [mappingCycle_periodic f hx,mappingCycle_periodic f hy]
    exact periodicOrbit_apply_eq hx
  · rw [mappingCycle,mappingCycle,mappingRoot_step f x hx]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingCycle_nonempty [Finite V] (f : V → V) (x : V) :
    mappingCycle f x ≠ Cycle.nil := by
  intro he
  exact (periodicOrbit_eq_nil_iff_not_periodic_pt.1 he) (mappingRoot_periodic f x)

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingCycle_nodup [Finite V] (f : V → V) (x : V) :
    (mappingCycle f x).Nodup :=
  nodup_periodicOrbit

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingCycle_directed [Finite V] (f : V → V) (x : V) :
    (mappingCycle f x).Chain (fun a b => f a = b) := by
  rw [mappingCycle,periodicOrbit_chain]
  intro n _
  rw [Function.iterate_succ_apply']

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingCycle_reachable_iff [Finite V] (f : V → V) (x y : V) :
    (mappingGraph f).Reachable x y ↔ mappingCycle f x = mappingCycle f y := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ hadj ih =>
        apply ih.trans
        rcases hadj.2 with h|h
        · rw [← h]
          exact (mappingCycle_step f _).symm
        · rw [← h]
          exact mappingCycle_step f _
  · intro he
    have hx := mappingRoot_periodic f x
    have hy := mappingRoot_periodic f y
    have hm : mappingRoot f y ∈ periodicOrbit f (mappingRoot f x) := by
      rw [← show mappingCycle f x = periodicOrbit f (mappingRoot f x) from rfl,he]
      exact self_mem_periodicOrbit hy
    obtain ⟨n,hn⟩ := (mem_periodicOrbit_iff hx).1 hm
    have hj := mappingGraph_iterate f n (mappingRoot f x)
    rw [hn] at hj
    exact (mappingGraph_iterate f (mappingHeight f x) x).trans
      (hj.trans (mappingGraph_iterate f (mappingHeight f y) y).symm)

/-- Every weak component contains the nonempty directed cycle of its first
cyclic root, and any other periodic vertex in the component yields exactly
that same directed cycle (up to rotation). Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mapping_component_unique_cycle [Finite V] (f : V → V) (x : V) :
    ∃ c : Cycle V, c ≠ Cycle.nil ∧ c.Nodup ∧
      (∃ p : V, p ∈ periodicPts f ∧ (mappingGraph f).Reachable x p ∧
        periodicOrbit f p = c) ∧
      (∀ q : V, q ∈ periodicPts f → (mappingGraph f).Reachable x q →
        periodicOrbit f q = c) := by
  refine ⟨mappingCycle f x,mappingCycle_nonempty f x,mappingCycle_nodup f x,
    ⟨mappingRoot f x,mappingRoot_periodic f x,mappingGraph_iterate f (mappingHeight f x) x,rfl⟩,?_⟩
  intro q hq hr
  rw [← mappingCycle_periodic f hq]
  exact ((mappingCycle_reachable_iff f x q).1 hr).symm

/-- Remove the outgoing arrow of each cyclic vertex; encode missing arrows
as fixed points. Undirected adjacency therefore removes precisely the
cyclic edges and adds no loops. Math Workspace anchor: h-c355b3f0163fef4f -/
def mappingForest (f : V → V) (x : V) : V := by
  classical
  exact if x ∈ periodicPts f then x else f x

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingForest_eq_of_periodic (f : V → V) {x : V} (hx : x ∈ periodicPts f) :
    mappingForest f x = x := by
  classical
  simp [mappingForest,hx]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingForest_eq_of_not_periodic (f : V → V) {x : V} (hx : x ∉ periodicPts f) :
    mappingForest f x = f x := by
  classical
  simp [mappingForest,hx]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingForest_fixed_iff (f : V → V) (x : V) :
    mappingForest f x = x ↔ x ∈ periodicPts f := by
  constructor
  · intro h
    by_contra hx
    rw [mappingForest_eq_of_not_periodic f hx] at h
    apply hx
    exact ⟨1,by omega,by simpa [IsPeriodicPt,IsFixedPt] using h⟩
  · exact mappingForest_eq_of_periodic f

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingForest_adjacency (f : V → V) (x y : V) :
    (mappingGraph (mappingForest f)).Adj x y ↔
      x ≠ y ∧ ((x ∉ periodicPts f ∧ f x=y) ∨
        (y ∉ periodicPts f ∧ f y=x)) := by
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨hne,?_⟩
    rcases h with h|h
    · left
      have hp : x ∉ periodicPts f := by
        intro hx
        rw [mappingForest_eq_of_periodic f hx] at h
        exact hne h
      rw [mappingForest_eq_of_not_periodic f hp] at h
      exact ⟨hp,h⟩
    · right
      have hp : y ∉ periodicPts f := by
        intro hy
        rw [mappingForest_eq_of_periodic f hy] at h
        exact hne h.symm
      rw [mappingForest_eq_of_not_periodic f hp] at h
      exact ⟨hp,h⟩
  · rintro ⟨hne,⟨hp,h⟩|⟨hp,h⟩⟩
    · exact ⟨hne,Or.inl ((mappingForest_eq_of_not_periodic f hp).trans h)⟩
    · exact ⟨hne,Or.inr ((mappingForest_eq_of_not_periodic f hp).trans h)⟩

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingForest_root_invariant [Finite V] (f : V → V) (x : V) :
    mappingRoot f (mappingForest f x) = mappingRoot f x := by
  by_cases hx : x ∈ periodicPts f
  · rw [mappingForest_eq_of_periodic f hx]
  · rw [mappingForest_eq_of_not_periodic f hx,mappingRoot_step f x hx]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingForest_iterate_root [Finite V] (f : V → V) (x : V) :
    (mappingForest f)^[mappingHeight f x] x = mappingRoot f x := by
  suffices h : ∀ n : ℕ, ∀ y : V, mappingHeight f y=n →
      (mappingForest f)^[n] y = mappingRoot f y by
    exact h _ x rfl
  intro n
  induction n with
  | zero =>
      intro y hy
      simp [mappingRoot,hy]
  | succ n ih =>
      intro y hy
      have hp : y ∉ periodicPts f := by
        intro hh
        have hz := (mappingHeight_zero_iff f y).2 hh
        omega
      have hs:=mappingHeight_step f y hp
      have hs' : mappingHeight f (f y)=n := by omega
      rw [Function.iterate_succ_apply,mappingForest_eq_of_not_periodic f hp]
      exact (ih (f y) hs').trans (mappingRoot_step f y hp)

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingForest_reachable_iff [Finite V] (f : V → V) (x y : V) :
    (mappingGraph (mappingForest f)).Reachable x y ↔ mappingRoot f x = mappingRoot f y := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ hadj ih =>
        apply ih.trans
        rcases hadj.2 with h|h
        · rw [←h]
          exact (mappingForest_root_invariant f _).symm
        · rw [←h]
          exact mappingForest_root_invariant f _
  · intro h
    have hx := mappingGraph_iterate (mappingForest f) (mappingHeight f x) x
    have hy := mappingGraph_iterate (mappingForest f) (mappingHeight f y) y
    rw [mappingForest_iterate_root f x] at hx
    rw [mappingForest_iterate_root f y,←h] at hy
    exact hx.trans hy.symm

/-- A finite functional digraph in which every vertex reaches the same fixed
root is a genuine undirected tree: derive the cardinality of edges from the
bijection between nonroot vertices and their parent edges. Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mapping_rooted_graph_isTree [Finite V] (g : V → V) (r : V)
    (hr : g r = r) (hreach : ∀ x : V, ∃ n : ℕ, g^[n] x = r) :
    (mappingGraph g).IsTree := by
  classical
  let G := mappingGraph g
  have honly : ∀ x : V, x ∈ periodicPts g → x = r := by
    intro x hx
    obtain ⟨n,hn⟩ := hreach x
    have h₁ : IsPeriodicPt g 1 (g^[n] x) := by
      rw [hn]
      simpa [IsPeriodicPt,IsFixedPt] using hr
    have h₂ : IsFixedPt g x := by
      simpa [IsPeriodicPt] using isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate hx h₁
    exact (h₂.iterate n).eq.symm.trans hn
  have hne : ∀ x : V, x ≠ r → x ≠ g x := by
    intro x hx hh
    exact hx (honly x ⟨1,by omega,by
      simpa [IsPeriodicPt,IsFixedPt] using hh.symm⟩)
  let E : {x : V // x ≠ r} → G.edgeSet := fun x =>
    ⟨s(x.val,g x.val), G.mem_edgeSet.2 ⟨hne x.val x.property,Or.inl rfl⟩⟩
  have hi : Injective E := by
    intro x y h
    have he : s(x.val,g x.val)=s(y.val,g y.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 he with hxy|hxy
    · exact Subtype.ext hxy.1
    · exfalso
      apply x.property
      apply honly x.val
      refine ⟨2,by omega,?_⟩
      change g (g x.val)=x.val
      rw [hxy.2,←hxy.1]
  have hs : Surjective E := by
    have ha : ∀ e : Sym2 V, ∀ he : e∈G.edgeSet, ∃ x, E x=⟨e,he⟩ := by
      intro e
      refine Sym2.inductionOn e ?_
      intro x y he
      have hxy := G.mem_edgeSet.1 he
      rcases hxy.2 with h|h
      · have hxr : x ≠ r := by
          intro hxr
          subst x
          exact hxy.1 (hr.symm.trans h)
        refine ⟨⟨x,hxr⟩,Subtype.ext ?_⟩
        change s(x,g x)=s(x,y)
        rw [h]
      · have hyr : y ≠ r := by
          intro hyr
          subst y
          exact hxy.1 (h.symm.trans hr)
        refine ⟨⟨y,hyr⟩,Subtype.ext ?_⟩
        change s(y,g y)=s(x,y)
        simpa only [h] using (Sym2.eq_swap : s(y,x)=s(x,y))
    intro e
    exact ha e.val e.property
  have hc : G.Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable G).2
    refine ⟨r,?_⟩
    intro x
    obtain ⟨n,hn⟩:=hreach x
    have hp:=mappingGraph_iterate g n x
    rw [hn] at hp
    exact hp.symm
  have he : Nat.card {x : V // x ≠ r} = Nat.card G.edgeSet :=
    Nat.card_congr (Equiv.ofBijective E ⟨hi,hs⟩)
  have hsingle : Nat.card {x : V // ¬ x ≠ r} = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨r,fun h => h rfl⟩,?_⟩
    intro y
    apply Subtype.ext
    by_contra h
    exact y.property h
  have hcard := Nat.card_congr (Equiv.sumCompl (fun x : V => x ≠ r))
  rw [Nat.card_sum,hsingle,he] at hcard
  change G.IsTree
  exact (SimpleGraph.isTree_iff_connected_and_card).2 ⟨hc,hcard⟩

/-- A root fibre is exactly one tree after the cycle arrows are cut. Math Workspace anchor: h-c355b3f0163fef4f -/
abbrev MappingFiber [Finite V] (f : V → V) (r : V) := {x : V // mappingRoot f x = r}

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
def mappingFiberParent [Finite V] (f : V → V) (r : V) :
    MappingFiber f r → MappingFiber f r := fun x =>
  ⟨mappingForest f x.val,(mappingForest_root_invariant f x.val).trans x.property⟩

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingFiberParent_iterate_val [Finite V] (f : V → V) (r : V)
    (n : ℕ) (x : MappingFiber f r) :
    ((mappingFiberParent f r)^[n] x).val = (mappingForest f)^[n] x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
      rfl

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingFiber_isTree [Finite V] (f : V → V) (r : V) (hr : r ∈ periodicPts f) :
    (mappingGraph (mappingFiberParent f r)).IsTree := by
  let root : MappingFiber f r := ⟨r,mappingRoot_eq_of_periodic f hr⟩
  have hfix : mappingFiberParent f r root = root :=
    Subtype.ext (mappingForest_eq_of_periodic f hr)
  apply mapping_rooted_graph_isTree (mappingFiberParent f r) root hfix
  intro x
  refine ⟨mappingHeight f x.val,Subtype.ext ?_⟩
  rw [mappingFiberParent_iterate_val,mappingForest_iterate_root f x.val]
  exact x.property

/-- Deletion really gives the induced tree on each actual root fibre. Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mappingFiber_adjacency [Finite V] (f : V → V) (r : V)
    (x y : MappingFiber f r) :
    (mappingGraph (mappingFiberParent f r)).Adj x y ↔
      (mappingGraph (mappingForest f)).Adj x.val y.val := by
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨fun he => hne (Subtype.ext he),?_⟩
    exact h.imp (fun hh => congrArg Subtype.val hh) (fun hh => congrArg Subtype.val hh)
  · rintro ⟨hne,h⟩
    refine ⟨fun he => hne (congrArg Subtype.val he),?_⟩
    exact h.imp Subtype.ext Subtype.ext

/-- The genuine directed cyclic part of the function is a permutation of
the periodic vertices (each permutation cycle carries the corresponding
trees). Math Workspace anchor: h-c355b3f0163fef4f -/
def mappingCyclePermutation (f : V → V) : periodicPts f ≃ periodicPts f :=
  Equiv.ofBijective (fun x => ⟨f x.val,(Function.bijOn_periodicPts f).mapsTo x.property⟩) (by
    constructor
    · intro x y h
      exact Subtype.ext ((Function.bijOn_periodicPts f).injOn x.property y.property (congrArg Subtype.val h))
    · intro y
      obtain ⟨x,hx,hxy⟩ := (Function.bijOn_periodicPts f).surjOn y.property
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩)

/-- Precise representation of disjoint rooted trees indexed by their roots,
with a cyclic ordering on each connected component represented by a
permutation on the root set. Math Workspace anchor: h-c355b3f0163fef4f -/
structure MappingDecomposition (V : Type*) where
  roots : Set V
  parent : V → V
  cyclic : roots ≃ roots
  fixed_iff : ∀ x : V, parent x=x ↔ x∈roots
  reaches : ∀ x : V, ∃ n : ℕ, parent^[n] x ∈ roots

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
def mappingDecompose [Finite V] (f : V → V) : MappingDecomposition V where
  roots := periodicPts f
  parent := mappingForest f
  cyclic := mappingCyclePermutation f
  fixed_iff := mappingForest_fixed_iff f
  reaches x := ⟨mappingHeight f x,by
    rw [mappingForest_iterate_root f x]
    exact mappingRoot_periodic f x⟩

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
def MappingDecomposition.assemble (d : MappingDecomposition V) (x : V) : V := by
  classical
  exact if h : x∈d.roots then (d.cyclic ⟨x,h⟩).val else d.parent x

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.assemble_of_root (d : MappingDecomposition V) {x : V}
    (hx : x ∈ d.roots) : d.assemble x = (d.cyclic ⟨x,hx⟩).val := by
  classical
  simp [MappingDecomposition.assemble,hx]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.assemble_of_nonroot (d : MappingDecomposition V) {x : V}
    (hx : x ∉ d.roots) : d.assemble x = d.parent x := by
  classical
  simp [MappingDecomposition.assemble,hx]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem mapping_assemble_decompose [Finite V] (f : V → V) :
    (mappingDecompose f).assemble = f := by
  funext x
  by_cases hx : x ∈ periodicPts f
  · exact (mappingDecompose f).assemble_of_root hx
  · exact ((mappingDecompose f).assemble_of_nonroot hx).trans
      (mappingForest_eq_of_not_periodic f hx)

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.assemble_root_closed (d : MappingDecomposition V)
    {x : V} (hx : x∈d.roots) : d.assemble x ∈ d.roots := by
  rw [d.assemble_of_root hx]
  exact (d.cyclic ⟨x,hx⟩).property

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.assemble_iterate_root_closed (d : MappingDecomposition V)
    (n : ℕ) {x : V} (hx : x ∈ d.roots) : d.assemble^[n] x ∈ d.roots := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (d.assemble_root_closed hx)

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.assemble_reaches (d : MappingDecomposition V) (n : ℕ) (x : V)
    (h : d.parent^[n] x∈d.roots) : d.assemble^[n] x∈d.roots := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
      by_cases hx : x ∈ d.roots
      · exact d.assemble_iterate_root_closed (n+1) hx
      · rw [Function.iterate_succ_apply,d.assemble_of_nonroot hx]
        exact ih (d.parent x) (by simpa only [Function.iterate_succ_apply] using h)

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.cyclic_iterate_val (d : MappingDecomposition V) (n : ℕ)
    (x : d.roots) : ((d.cyclic : d.roots → d.roots)^[n] x).val = d.assemble^[n] x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
      rw [d.assemble_of_root x.property]

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.roots_eq_periodicPts [Finite V] (d : MappingDecomposition V) :
    periodicPts d.assemble = d.roots := by
  ext x
  constructor
  · rintro ⟨k,hk,hper⟩
    obtain ⟨n,hn⟩ := d.reaches x
    have hhit := d.assemble_reaches n x hn
    have hnk : n ≤ k*(n+1) := by
      have hk' : 1 ≤ k := hk
      have hh : 1*(n+1) ≤ k*(n+1) := Nat.mul_le_mul_right _ hk'
      simp only [one_mul] at hh
      exact (Nat.le_succ n).trans hh
    have hroot : d.assemble^[k*(n+1)] x∈d.roots := by
      rw [←Nat.sub_add_cancel hnk,Function.iterate_add_apply]
      exact d.assemble_iterate_root_closed _ hhit
    rw [(hper.mul_const (n+1)).eq] at hroot
    exact hroot
  · intro hx
    let y : d.roots := ⟨x,hx⟩
    obtain ⟨n,hn,hper⟩ :=
      d.cyclic.injective.mem_periodicPts y
    refine ⟨n,hn,?_⟩
    have hp := congrArg Subtype.val hper.eq
    rw [d.cyclic_iterate_val n y] at hp
    exact hp

/-- Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.parent_recovered [Finite V] (d : MappingDecomposition V) :
    mappingForest d.assemble = d.parent := by
  funext x
  by_cases hx : x ∈ d.roots
  · have hp : x ∈ periodicPts d.assemble := d.roots_eq_periodicPts.symm ▸ hx
    rw [mappingForest_eq_of_periodic d.assemble hp,(d.fixed_iff x).2 hx]
  · have hp : x ∉ periodicPts d.assemble := d.roots_eq_periodicPts.symm ▸ hx
    rw [mappingForest_eq_of_not_periodic d.assemble hp,d.assemble_of_nonroot hx]

/-- The cyclic ordering is also recovered pointwise on the identified root
set. Thus the stored tree arrows and the stored cyclic arrows uniquely
determine the original finite function, and conversely. Math Workspace anchor: h-c355b3f0163fef4f -/
theorem MappingDecomposition.cyclic_recovered [Finite V] (d : MappingDecomposition V)
    (x : V) (hx : x∈d.roots) :
    (mappingCyclePermutation d.assemble ⟨x,d.roots_eq_periodicPts.symm ▸ hx⟩).val =
      (d.cyclic ⟨x,hx⟩).val :=
  d.assemble_of_root hx

end
end MathLibrary.AnalyticCombinatorics

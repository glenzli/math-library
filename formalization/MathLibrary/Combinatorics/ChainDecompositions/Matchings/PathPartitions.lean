import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite

/-!
# Strict-comparison matchings and chain partitions

The two copies of a point serve as the source and target of an arrow. An
actual matching on the two copies gives components with one root each.
-/

namespace MathLibrary.Combinatorics.ChainDecompositions

universe u v

/-- The edges of a matching between two copies of a poset, using all strict comparisons. -/
structure StrictMatching (P : Type u) [PartialOrder P] where
  edges : Finset (P × P)
  strict : ∀ {x y}, (x, y) ∈ edges → x < y
  unique_target : ∀ {x y z}, (x, y) ∈ edges → (x, z) ∈ edges → y = z
  unique_source : ∀ {x y z}, (x, z) ∈ edges → (y, z) ∈ edges → x = y

/-- A partition into nonempty chains, indexed by the actual fibers of a surjection. -/
structure IndexedChainPartition (P : Type u) [PartialOrder P] (I : Type v) where
  part : P → I
  onto : Function.Surjective part
  comparable : ∀ {x y}, part x = part y → x ≤ y ∨ y ≤ x

variable {P : Type u} [PartialOrder P]

namespace StrictMatching

variable (M : StrictMatching P)

/-- Follow a matched edge as an arrow in the original order. -/
def Step (x y : P) : Prop := (x, y) ∈ M.edges

/-- A point with no incoming arrow is the first point of its path. -/
def IsRoot (x : P) : Prop := ∀ y, ¬ M.Step y x

abbrev Roots := {x : P // M.IsRoot x}

private theorem path_le {x y : P} (path : Relation.ReflTransGen M.Step x y) : x ≤ y := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih => exact ih.trans (M.strict step).le

private theorem exists_root [Finite P] (x : P) :
    ∃ r : M.Roots, Relation.ReflTransGen M.Step r.val x := by
  let ancestors : Set P := {r | Relation.ReflTransGen M.Step r x}
  obtain ⟨r, minimal⟩ := ancestors.toFinite.exists_minimal ⟨x, .refl⟩
  have root : M.IsRoot r := by
    intro t edge
    have reaches : Relation.ReflTransGen M.Step r x := minimal.prop
    exact minimal.not_lt (reaches.head edge) (M.strict edge)
  exact ⟨⟨r, root⟩, minimal.prop⟩

private theorem roots_unique {x : P} {r s : M.Roots}
    (hr : Relation.ReflTransGen M.Step r.val x) (hs : Relation.ReflTransGen M.Step s.val x) : r = s := by
  apply Subtype.ext
  have backward : Relator.RightUnique (Function.swap M.Step) := by
    intro _ _ _ h k
    exact M.unique_source h k
  rcases Relation.ReflTransGen.total_of_right_unique backward hr.swap hs.swap with path | path
  · rcases path.cases_head with same | ⟨a, step, _⟩
    · exact same
    · exact (r.property a step).elim
  · rcases path.cases_head with same | ⟨a, step, _⟩
    · exact same.symm
    · exact (s.property a step).elim

/-- Choose the unique root of the component containing `x`. -/
noncomputable def rootOf [Finite P] (x : P) : M.Roots :=
  Classical.choose (M.exists_root x)

/-- The actual arrow path from the chosen root reaches the point. -/
theorem root_path [Finite P] (x : P) : Relation.ReflTransGen M.Step (M.rootOf x).val x :=
  Classical.choose_spec (M.exists_root x)

/-- The fibers of the root map form a partition into chains, including singleton paths. -/
noncomputable def toChainPartition [Finite P] : IndexedChainPartition P M.Roots where
  part := M.rootOf
  onto r := ⟨r.val, M.roots_unique (M.root_path r.val) .refl⟩
  comparable {x y} same := by
    have hx := M.root_path x
    have hy : Relation.ReflTransGen M.Step (M.rootOf x).val y := same.symm ▸ M.root_path y
    exact (Relation.ReflTransGen.total_of_right_unique (@M.unique_target) hx hy).imp M.path_le M.path_le

private def edgeTarget (e : M.edges) : {x : P // ¬ M.IsRoot x} :=
  ⟨e.val.2, fun root => root e.val.1 e.property⟩

private theorem edgeTarget_bijective : Function.Bijective M.edgeTarget := by
  classical
  constructor
  · intro e f same
    have targets : e.val.2 = f.val.2 := congrArg Subtype.val same
    apply Subtype.ext
    have converted : (f.val.1, e.val.2) ∈ M.edges := targets.symm ▸ f.property
    exact Prod.ext (M.unique_source e.property converted) targets
  · intro x
    obtain ⟨source, forbidden⟩ := not_forall.mp x.property
    exact ⟨⟨(source, x.val), not_not.mp forbidden⟩, rfl⟩

/-- Each nonroot point is the target of exactly one matched edge. -/
theorem card_edges_add_card_roots [Fintype P] [Fintype M.Roots] :
    M.edges.card + Fintype.card M.Roots = Fintype.card P := by
  classical
  letI : Fintype {x : P // ¬ M.IsRoot x} := Fintype.ofFinite _
  have count := Fintype.card_congr (Equiv.ofBijective M.edgeTarget M.edgeTarget_bijective)
  rw [Fintype.card_coe, Fintype.card_subtype_compl] at count
  rw [count, Nat.sub_add_cancel]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end StrictMatching

namespace IndexedChainPartition

variable {I : Type v} (C : IndexedChainPartition P I)

/-- Consecutive points of one fiber, with no point of that fiber strictly between them. -/
def Consecutive (x y : P) : Prop :=
  x < y ∧ C.part x = C.part y ∧ ∀ z, C.part z = C.part x → ¬ (x < z ∧ z < y)

private theorem consecutive_unique_target {x y z : P} (h : C.Consecutive x y) (k : C.Consecutive x z) :
    y = z := by
  obtain ⟨hxy, hpart, adjacent⟩ := h
  obtain ⟨hxz, kpart, adjacent'⟩ := k
  rcases C.comparable (hpart.symm.trans kpart) with hyz | hzy
  · rcases lt_or_eq_of_le hyz with smaller | equal
    · exact (adjacent' y hpart.symm ⟨hxy, smaller⟩).elim
    · exact equal
  · rcases lt_or_eq_of_le hzy with smaller | equal
    · exact (adjacent z kpart.symm ⟨hxz, smaller⟩).elim
    · exact equal.symm

private theorem consecutive_unique_source {x y z : P} (h : C.Consecutive x z) (k : C.Consecutive y z) :
    x = y := by
  obtain ⟨hxz, hpart, adjacent⟩ := h
  obtain ⟨hyz, kpart, adjacent'⟩ := k
  have same := hpart.trans kpart.symm
  rcases C.comparable same with hxy | hyx
  · rcases lt_or_eq_of_le hxy with smaller | equal
    · exact (adjacent y same.symm ⟨smaller, hyz⟩).elim
    · exact equal
  · rcases lt_or_eq_of_le hyx with smaller | equal
    · exact (adjacent' x same ⟨smaller, hxz⟩).elim
    · exact equal.symm

/-- The edges between consecutive points of each chain form a matching on the two copies. -/
noncomputable def toMatching [Fintype P] : StrictMatching P := by
  classical
  let edges := Finset.univ.filter (fun e : P × P => C.Consecutive e.1 e.2)
  have step_of_mem {x y : P} (h : (x, y) ∈ edges) : C.Consecutive x y := (Finset.mem_filter.mp h).2
  exact {
    edges := edges
    strict := fun h => (step_of_mem h).1
    unique_target := fun h k => C.consecutive_unique_target (step_of_mem h) (step_of_mem k)
    unique_source := fun h k => C.consecutive_unique_source (step_of_mem h) (step_of_mem k) }

theorem toMatching_step_iff [Fintype P] (x y : P) : C.toMatching.Step x y ↔ C.Consecutive x y := by
  simp [StrictMatching.Step, toMatching]

private theorem exists_consecutive_before [Finite P] {x y : P} (same : C.part y = C.part x)
    (hy : y < x) : ∃ z, C.Consecutive z x := by
  let before : Set P := {z | z < x ∧ C.part z = C.part x}
  obtain ⟨z, maximal⟩ := before.toFinite.exists_maximal ⟨y, hy, same⟩
  obtain ⟨hzx, hzpart⟩ : z < x ∧ C.part z = C.part x := maximal.prop
  refine ⟨z, hzx, hzpart, ?_⟩
  intro t hpart between
  exact maximal.not_gt ⟨between.2, hpart.trans hzpart⟩ between.1

private theorem matching_root_iff [Fintype P] (x : P) :
    C.toMatching.IsRoot x ↔ ∀ y, C.part y = C.part x → ¬ y < x := by
  constructor
  · intro root y hpart hy
    obtain ⟨z, adjacent⟩ := C.exists_consecutive_before hpart hy
    exact root z ((C.toMatching_step_iff z x).2 adjacent)
  · intro noEarlier y edge
    obtain ⟨hy, hpart, _⟩ := (C.toMatching_step_iff y x).1 edge
    exact noEarlier y hpart hy

/-- The first points of the consecutive-edge paths correspond to the original chain indices. -/
noncomputable def matchingRootsEquiv [Fintype P] : C.toMatching.Roots ≃ I := by
  classical
  apply Equiv.ofBijective (fun r => C.part r.val)
  constructor
  · intro x y same
    apply Subtype.ext
    rcases C.comparable same with h | h
    · exact (lt_or_eq_of_le h).resolve_left ((C.matching_root_iff y.val).1 y.property x.val same)
    · exact ((lt_or_eq_of_le h).resolve_left ((C.matching_root_iff x.val).1 x.property y.val same.symm)).symm
  · intro i
    obtain ⟨x, hx⟩ := C.onto i
    let fiber : Set P := {y | C.part y = i}
    obtain ⟨first, minimal⟩ := fiber.toFinite.exists_minimal ⟨x, hx⟩
    have hfirst : C.part first = i := minimal.prop
    have root : C.toMatching.IsRoot first := (C.matching_root_iff first).2
      (fun y hpart less => minimal.not_lt (hpart.trans hfirst) less)
    exact ⟨⟨first, root⟩, hfirst⟩

/-- A partition into `c` nonempty chains gives exactly `n-c` matching edges. -/
theorem card_matching_add_card_parts [Fintype P] [Fintype I] :
    C.toMatching.edges.card + Fintype.card I = Fintype.card P := by
  classical
  letI : Fintype C.toMatching.Roots := Fintype.ofFinite _
  rw [← Fintype.card_congr C.matchingRootsEquiv]
  exact C.toMatching.card_edges_add_card_roots

end IndexedChainPartition

/-- A partition of size `c` exists exactly when a matching has `n-c` edges, with the
equation written as an addition to retain the boundary cases. -/
theorem chain_partition_iff_matching [Fintype P] (c : ℕ) :
    Nonempty (IndexedChainPartition P (Fin c)) ↔
      ∃ M : StrictMatching P, M.edges.card + c = Fintype.card P := by
  classical
  constructor
  · rintro ⟨partition⟩
    exact ⟨partition.toMatching, by simpa only [Fintype.card_fin] using partition.card_matching_add_card_parts⟩
  · rintro ⟨M, sum⟩
    letI : Fintype M.Roots := Fintype.ofFinite _
    have hcard : Fintype.card M.Roots = c := by
      have hcount := M.card_edges_add_card_roots
      omega
    let number : M.Roots ≃ Fin c := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hcard)
    exact ⟨{ part := fun x => number (M.rootOf x)
             onto := number.surjective.comp M.toChainPartition.onto
             comparable := fun h => M.toChainPartition.comparable (number.injective h) }⟩

/-- Equation (36.1): subtracting the greatest matching size gives the least number of chains. -/
theorem least_chain_count_of_maximum_matching (P : Type u) [PartialOrder P] [Fintype P] :
    ∃ ν : ℕ, IsGreatest {m : ℕ | ∃ M : StrictMatching P, M.edges.card = m} ν ∧
      IsLeast {c : ℕ | Nonempty (IndexedChainPartition P (Fin c))} (Fintype.card P - ν) := by
  classical
  let sizes := (Finset.range (Fintype.card P + 1)).filter
    (fun m => ∃ M : StrictMatching P, M.edges.card = m)
  have mem_sizes (m : ℕ) : m ∈ sizes ↔ ∃ M : StrictMatching P, M.edges.card = m := by
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · rintro ⟨M, rfl⟩
      letI : Fintype M.Roots := Fintype.ofFinite _
      have count := M.card_edges_add_card_roots
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨M, rfl⟩⟩
  let empty : StrictMatching P := ⟨∅, by simp, by simp, by simp⟩
  have inhabited : sizes.Nonempty := ⟨0, (mem_sizes 0).2 ⟨empty, rfl⟩⟩
  let ν := sizes.max' inhabited
  have attained : ν ∈ sizes := sizes.max'_mem inhabited
  have maximum (m : ℕ) (h : ∃ M : StrictMatching P, M.edges.card = m) : m ≤ ν :=
    sizes.le_max' m ((mem_sizes m).2 h)
  have fits : ν ≤ Fintype.card P := by
    have inRange := Finset.mem_range.mp (Finset.mem_filter.mp attained).1
    omega
  obtain ⟨M, size⟩ := (mem_sizes ν).1 attained
  refine ⟨ν, ⟨⟨M, size⟩, fun _ => maximum _⟩, ⟨?_, ?_⟩⟩
  · exact (chain_partition_iff_matching _).2 ⟨M, by omega⟩
  · intro c hasPartition
    obtain ⟨other, count⟩ := (chain_partition_iff_matching c).1 hasPartition
    have leMax := maximum other.edges.card ⟨other, rfl⟩
    omega

end MathLibrary.Combinatorics.ChainDecompositions

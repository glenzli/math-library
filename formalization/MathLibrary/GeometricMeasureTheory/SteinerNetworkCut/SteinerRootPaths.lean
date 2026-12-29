import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set
open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V) (hConn : G.Connected)

include hConn in
private theorem exists_steiner_parent {root vertex : V} (h : vertex ≠ root) :
    ∃ parent, G.Adj vertex parent ∧ G.dist parent root + 1 = G.dist vertex root := by
  obtain ⟨walk, hLength⟩ := hConn.exists_walk_length_eq_dist vertex root
  obtain ⟨parent, hAdj, tail, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne h walk
  obtain ⟨shortTail, hShortTail⟩ := hConn.exists_walk_length_eq_dist parent root
  have hTailBound := SimpleGraph.dist_le tail
  have hWalkBound := SimpleGraph.dist_le (SimpleGraph.Walk.cons hAdj shortTail)
  rw [SimpleGraph.Walk.length_cons, hShortTail] at hWalkBound
  rw [SimpleGraph.Walk.length_cons] at hLength
  exact ⟨parent, hAdj, by omega⟩

/-- Choose the first neighbor on a genuine shortest walk toward the root.
The root itself is fixed. -/
noncomputable def steinerParent (root vertex : V) : V := by
  classical
  exact if h : vertex = root then root else Classical.choose (exists_steiner_parent G hConn h)

@[simp] theorem steinerParent_root (root : V) : steinerParent G hConn root root = root := by
  classical
  simp [steinerParent]

private theorem steinerParent_spec {root vertex : V} (h : vertex ≠ root) :
    G.Adj vertex (steinerParent G hConn root vertex) ∧
      G.dist (steinerParent G hConn root vertex) root + 1 = G.dist vertex root := by
  classical
  simpa only [steinerParent, dif_neg h] using Classical.choose_spec (exists_steiner_parent G hConn h)

/-- Every nonroot vertex is connected to its parent by a physical graph edge. -/
theorem steinerParent_adj {root vertex : V} (h : vertex ≠ root) :
    G.Adj vertex (steinerParent G hConn root vertex) := (steinerParent_spec G hConn h).1

/-- A parent step decreases the actual graph distance by exactly one. -/
theorem steinerParent_dist_succ {root vertex : V} (h : vertex ≠ root) :
    G.dist (steinerParent G hConn root vertex) root + 1 = G.dist vertex root := (steinerParent_spec G hConn h).2

theorem steinerParent_dist_lt {root vertex : V} (h : vertex ≠ root) :
    G.dist (steinerParent G hConn root vertex) root < G.dist vertex root := by
  have hStep := steinerParent_dist_succ G hConn h
  omega

theorem steinerParent_edge_mem_edgeSet {root vertex : V} (h : vertex ≠ root) :
    s(vertex, steinerParent G hConn root vertex) ∈ G.edgeSet := by
  simpa only [SimpleGraph.mem_edgeSet] using steinerParent_adj G hConn h

/-- Each oriented nonroot child identifies a distinct undirected parent edge:
identifying opposite orientations would make two successive distances decrease
back to their starting value. -/
theorem steinerParent_edge_injOn (root : V) :
    InjOn (fun vertex => s(vertex, steinerParent G hConn root vertex)) {v | v ≠ root} := by
  intro v hv w hw hEdge
  rcases Sym2.eq_iff.mp hEdge with ⟨h, _⟩ | ⟨hvw, hwv⟩
  · exact h
  · have h₁ := steinerParent_dist_succ G hConn hv
    have h₂ := steinerParent_dist_succ G hConn hw
    rw [hwv] at h₁
    rw [← hvw] at h₂
    omega

variable [DecidableEq V]

/-- The vertices visited when stepping from `vertex` toward `root`, with the
root itself omitted. Every recursive step follows the chosen actual edge. -/
noncomputable def steinerPathVertices (root vertex : V) : Finset V :=
  if _h : vertex = root then ∅
  else insert vertex (steinerPathVertices root (steinerParent G hConn root vertex))
termination_by G.dist vertex root
decreasing_by exact steinerParent_dist_lt G hConn _h

@[simp] theorem steinerPathVertices_root (root : V) : steinerPathVertices G hConn root root = ∅ := by
  rw [steinerPathVertices, dif_pos rfl]

theorem steinerPathVertices_nonroot {root vertex : V} (h : vertex ≠ root) :
    steinerPathVertices G hConn root vertex =
      insert vertex (steinerPathVertices G hConn root (steinerParent G hConn root vertex)) := by
  rw [steinerPathVertices, dif_neg h]

/-- No vertex farther from the root can occur along the path. -/
theorem steinerPathVertices_dist_le {root vertex x : V}
    (hx : x ∈ steinerPathVertices G hConn root vertex) : G.dist x root ≤ G.dist vertex root := by
  by_cases h : vertex = root
  · subst vertex
    simp only [steinerPathVertices_root, Finset.notMem_empty] at hx
  · rw [steinerPathVertices_nonroot G hConn h] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (steinerPathVertices_dist_le hx).trans (steinerParent_dist_lt G hConn h).le
termination_by G.dist vertex root
decreasing_by exact steinerParent_dist_lt G hConn h

/-- The current endpoint cannot occur again after the first parent step. -/
theorem steinerPathVertices_not_mem_parent {root vertex : V} (h : vertex ≠ root) :
    vertex ∉ steinerPathVertices G hConn root (steinerParent G hConn root vertex) := by
  intro hMem
  exact (not_le_of_gt (steinerParent_dist_lt G hConn h)) (steinerPathVertices_dist_le G hConn hMem)

/-- The root is never among the child vertices used to index edges of the path. -/
theorem root_not_mem_steinerPathVertices (root vertex : V) : root ∉ steinerPathVertices G hConn root vertex := by
  by_cases h : vertex = root
  · subst vertex
    rw [steinerPathVertices_root]
    exact Finset.notMem_empty _
  · rw [steinerPathVertices_nonroot G hConn h]
    intro hMem
    rcases Finset.mem_insert.mp hMem with hEqual | hMem
    · exact h hEqual.symm
    · exact root_not_mem_steinerPathVertices root (steinerParent G hConn root vertex) hMem
termination_by G.dist vertex root
decreasing_by exact steinerParent_dist_lt G hConn h

theorem steinerPathVertices_parent_adj {root vertex child : V}
    (hChild : child ∈ steinerPathVertices G hConn root vertex) :
    G.Adj child (steinerParent G hConn root child) :=
  steinerParent_adj G hConn fun h => root_not_mem_steinerPathVertices G hConn root vertex (h ▸ hChild)

/-- The number of child vertices on the path is the shortest-walk length. -/
theorem card_steinerPathVertices (root vertex : V) :
    (steinerPathVertices G hConn root vertex).card = G.dist vertex root := by
  by_cases h : vertex = root
  · subst vertex
    rw [steinerPathVertices_root, Finset.card_empty, SimpleGraph.dist_self]
  · rw [steinerPathVertices_nonroot G hConn h, Finset.card_insert_of_notMem (steinerPathVertices_not_mem_parent G hConn h),
      card_steinerPathVertices root (steinerParent G hConn root vertex), steinerParent_dist_succ G hConn h]
termination_by G.dist vertex root
decreasing_by exact steinerParent_dist_lt G hConn h

/-- Summing the oriented position differences along the actual root path
telescopes for arbitrary vertex positions in an additive commutative group. -/
theorem steinerPathVertices_sum_sub {A : Type*} [AddCommGroup A] (pos : V → A) (root vertex : V) :
    (∑ v ∈ steinerPathVertices G hConn root vertex, (pos v - pos (steinerParent G hConn root v))) =
      pos vertex - pos root := by
  by_cases h : vertex = root
  · subst vertex
    simp only [steinerPathVertices_root, Finset.sum_empty, sub_self]
  · rw [steinerPathVertices_nonroot G hConn h, Finset.sum_insert (steinerPathVertices_not_mem_parent G hConn h),
      steinerPathVertices_sum_sub pos root (steinerParent G hConn root vertex), sub_add_sub_cancel]
termination_by G.dist vertex root
decreasing_by exact steinerParent_dist_lt G hConn h

end MathLibrary.GeometricMeasureTheory

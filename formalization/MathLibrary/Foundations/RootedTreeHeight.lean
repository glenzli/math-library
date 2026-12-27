import Mathlib.Order.WellFounded
import Mathlib.Data.List.Perm.Basic

/-!
# Height of finite rooted trees

A child forest lists the child occurrences at a root. Vertex counts strictly
decrease along strict descendant edges. The root's height is zero for an empty
forest and one more than the maximum of the child heights otherwise.
-/

set_option autoImplicit false

namespace MathLibrary.Foundations

mutual
  inductive RootedTree
    | root (children : ChildForest)

  inductive ChildForest
    | nil
    | cons (first : RootedTree) (rest : ChildForest)
end

namespace ChildForest

def toList : ChildForest → List RootedTree
  | .nil => []
  | .cons first rest => first :: rest.toList

def isEmpty : ChildForest → Bool
  | .nil => true
  | .cons _ _ => false

/-- Membership records a child occurrence, allowing multiple children of the same shape. -/
inductive Contains (x : RootedTree) : ChildForest → Prop
  | first (rest : ChildForest) : Contains x (.cons x rest)
  | later {y : RootedTree} {rest : ChildForest} : Contains x rest → Contains x (.cons y rest)

end ChildForest

mutual
  def RootedTree.vertices : RootedTree → ℕ
    | .root children => 1 + children.vertices

  def ChildForest.vertices : ChildForest → ℕ
    | .nil => 0
    | .cons first rest => first.vertices + rest.vertices
end

mutual
  def RootedTree.height : RootedTree → ℕ
    | .root children => if children.isEmpty then 0 else 1 + children.maxHeight

  def ChildForest.maxHeight : ChildForest → ℕ
    | .nil => 0
    | .cons first rest => max first.height rest.maxHeight
end

end MathLibrary.Foundations

namespace MathLibrary.Foundations.RootedTree

def DirectChild (x : RootedTree) : RootedTree → Prop
  | .root children => children.Contains x

abbrev Descendant := Relation.TransGen DirectChild

private theorem child_vertices_le {x : RootedTree} {children : ChildForest}
    (member : children.Contains x) : x.vertices ≤ children.vertices := by
  induction member with
  | first rest =>
      change x.vertices ≤ x.vertices + rest.vertices
      omega
  | later earlier ih =>
      simp only [ChildForest.vertices]
      omega

private theorem direct_child_vertices_lt {x y : RootedTree} (child : DirectChild x y) :
    x.vertices < y.vertices := by
  cases y with
  | root children =>
      change x.vertices < 1 + children.vertices
      have smaller := child_vertices_le child
      omega

/-- Math Workspace anchor: h-6a25ca2cdae3d49b (The height of a finite rooted tree).
Following any nonempty child chain strictly lowers the number of vertices. -/
theorem descendant_vertices_lt {x y : RootedTree} (descendant : Descendant x y) :
    x.vertices < y.vertices := by
  induction descendant with
  | single step => exact direct_child_vertices_lt step
  | tail _ step ih => exact lt_trans ih (direct_child_vertices_lt step)

/-- Math Workspace anchor: h-6a25ca2cdae3d49b (The height of a finite rooted tree). -/
theorem descendant_well_founded : WellFounded Descendant :=
  Subrelation.wf (fun h => descendant_vertices_lt h) (InvImage.wf vertices Nat.lt_wfRel.wf)

private theorem forest_vertex_sum : ∀ children : ChildForest,
    children.vertices = (children.toList.map vertices).sum
  | .nil => rfl
  | .cons first rest => congrArg (first.vertices + ·) (forest_vertex_sum rest)

private theorem forest_height_fold : ∀ children : ChildForest,
    children.maxHeight = children.toList.foldr (fun child m => max child.height m) 0
  | .nil => rfl
  | .cons first rest => congrArg (max first.height) (forest_height_fold rest)

private theorem list_permutation_metrics {a b : List RootedTree} (perm : a.Perm b) :
    (a.map vertices).sum = (b.map vertices).sum ∧
      a.foldr (fun child m => max child.height m) 0 = b.foldr (fun child m => max child.height m) 0 := by
  induction perm with
  | nil => exact ⟨rfl, rfl⟩
  | cons x _ ih =>
      exact ⟨congrArg (x.vertices + ·) ih.1, congrArg (max x.height) ih.2⟩
  | swap x y rest =>
      exact ⟨Nat.add_left_comm y.vertices x.vertices _, max_left_comm y.height x.height _⟩
  | trans _ _ first second => exact ⟨first.1.trans second.1, first.2.trans second.2⟩

/-- Permuting the child occurrences changes neither their total size nor their maximum height. -/
theorem child_permutation_metrics {a b : ChildForest} (perm : a.toList.Perm b.toList) :
    a.vertices = b.vertices ∧ a.maxHeight = b.maxHeight := by
  rw [forest_vertex_sum a, forest_vertex_sum b, forest_height_fold a, forest_height_fold b]
  exact list_permutation_metrics perm

def leaf : RootedTree := .root .nil

def heightExample : RootedTree :=
  .root (.cons leaf (.cons (.root (.cons leaf (.cons leaf .nil))) .nil))

/-- Math Workspace anchor: h-6a25ca2cdae3d49b (The height of a finite rooted tree).
The two child heights are zero and one, so the example's height is two. -/
theorem height_example : heightExample.height = 2 := rfl

end MathLibrary.Foundations.RootedTree

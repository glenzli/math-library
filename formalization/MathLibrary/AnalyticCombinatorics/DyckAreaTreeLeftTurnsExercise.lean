import MathLibrary.AnalyticCombinatorics.DyckAreaFirstReturnExercise
import Mathlib.Data.List.Nodup

namespace MathLibrary.AnalyticCombinatorics

/-- A node is addressed from the root by actual left (false) and right (true) steps.
A nil tree has no internal node; the root of a nonempty tree has address []. Math Workspace anchor: h-7a978c261de2c995 -/
def dyckTreeHasAddress : Tree Unit→List Bool→Prop
  | .nil,_=>False
  | .node _ _ _,[]=>True
  | .node _ l _,false::a=>dyckTreeHasAddress l a
  | .node _ _ r,true::a=>dyckTreeHasAddress r a

/-- Actual list of all internal-node addresses in root-left-right order. Math Workspace anchor: h-7a978c261de2c995 -/
def dyckTreeNodeAddresses : Tree Unit→List (List Bool)
  | .nil=>[]
  | .node _ l r=>[]::((dyckTreeNodeAddresses l).map (fun p=>false::p) ++
    (dyckTreeNodeAddresses r).map (fun p=>true::p))

/-- Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckTreeNodeAddresses_mem (t:Tree Unit) (p:List Bool) :
    p∈dyckTreeNodeAddresses t↔dyckTreeHasAddress t p := by
  induction t generalizing p with
  | nil=>simp [dyckTreeNodeAddresses,dyckTreeHasAddress]
  | node u l r ihl ihr=>
    cases p with
    | nil=>simp [dyckTreeNodeAddresses,dyckTreeHasAddress]
    | cons b p=>
      cases b <;> simp [dyckTreeNodeAddresses,dyckTreeHasAddress,List.mem_append,List.mem_map,ihl,ihr]

/-- Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckTreeNodeAddresses_nodup (t:Tree Unit) : (dyckTreeNodeAddresses t).Nodup := by
  induction t with
  | nil=>simp [dyckTreeNodeAddresses]
  | node u l r ihl ihr=>
    unfold dyckTreeNodeAddresses
    rw [List.nodup_cons]
    refine ⟨?_,?_⟩
    · simp [List.mem_append,List.mem_map]
    · apply List.Nodup.append
      · exact ihl.map (fun _ _ he=>List.cons.inj he |>.2)
      · exact ihr.map (fun _ _ he=>List.cons.inj he |>.2)
      · rw [List.disjoint_left]
        intro a ha hb
        obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha
        obtain ⟨y,_,hy⟩:=List.mem_map.mp hb
        cases hy

/-- Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckTreeNodeAddresses_length (t:Tree Unit) :
    (dyckTreeNodeAddresses t).length=t.numNodes := by
  induction t with
  | nil=>rfl
  | node u l r ihl ihr=>simp [dyckTreeNodeAddresses,ihl,ihr,Tree.numNodes]

/-- The sum of actual left turns to every internal node, not a recurrence-only statistic. Math Workspace anchor: h-7a978c261de2c995 -/
def dyckTreeLeftTurnSum (t:Tree Unit) : ℕ :=
  ((dyckTreeNodeAddresses t).map (fun p=>p.count false)).sum

/-- Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckNodeAddresses_false_prefix (xs:List (List Bool)) :
    (((xs.map (fun p=>false::p)).map (fun p=>p.count false)).sum)=
      ((xs.map (fun p=>p.count false)).sum)+xs.length := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    simp only [List.map_cons,List.sum_cons,List.count_cons_self,List.length_cons,ih]
    omega

/-- Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckNodeAddresses_true_prefix (xs:List (List Bool)) :
    (((xs.map (fun p=>true::p)).map (fun p=>p.count false)).sum)=
      ((xs.map (fun p=>p.count false)).sum) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    simp only [List.map_cons,List.sum_cons,List.count_cons_of_ne (by decide:true≠false),ih]

/-- Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckTreeLeftTurnSum_nil : dyckTreeLeftTurnSum Tree.nil=0:=rfl

/-- Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckTreeLeftTurnSum_node (l r:Tree Unit) :
    dyckTreeLeftTurnSum (Tree.node () l r)=dyckTreeLeftTurnSum l+dyckTreeLeftTurnSum r+l.numNodes := by
  unfold dyckTreeLeftTurnSum
  -- Avoid unfolding the variable subtrees further; the previous address-prefix lemmas
  -- implement the one-extra-left and zero-extra-right contributions.
  simp only [dyckTreeNodeAddresses,List.map_cons,List.count_nil,List.sum_cons,zero_add,List.map_append,List.sum_append]
  rw [dyckNodeAddresses_false_prefix,dyckNodeAddresses_true_prefix,dyckTreeNodeAddresses_length]
  omega

/-- Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckAreaTree_reverse_identity (t:Tree Unit) :
    dyckPathReducedArea (DyckWord.ofTree t)=dyckTreeLeftTurnSum t := by
  induction t with
  | nil=>rfl
  | node u l r ihl ihr=>
    cases u
    rw [DyckWord.ofTree,dyckPathReducedArea_firstReturn,ihl,ihr,dyckTreeLeftTurnSum_node]
    have h:=DyckWord.numNodes_toTree (DyckWord.ofTree l)
    rw [DyckWord.toTree_ofTree] at h
    rw [h]

/-- Original Ex28.5 for the authentic first-return tree correspondence. Math Workspace anchor: h-7a978c261de2c995 -/
theorem dyckAreaTreeLeftTurns (p:DyckWord) :
    dyckPathReducedArea p=dyckTreeLeftTurnSum p.toTree := by
  have h:=dyckAreaTree_reverse_identity p.toTree
  rwa [DyckWord.ofTree_toTree] at h

end MathLibrary.AnalyticCombinatorics

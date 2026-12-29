import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-! Short paths and short positive closed walks in a finite directed quiver. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

open Quiver

variable {Q : Type*} [Quiver Q] {s f : Q}

/-- Math Workspace anchor: h-0a39ab21c6337a27 (vertexAt). -/
def vertexAt (p : Path s f) (i : ℕ) : Q := p.vertices.getD i f

/-- Math Workspace anchor: h-0a39ab21c6337a27 (vertex_at_index). -/
theorem vertex_at_index (p : Path s f) {i : ℕ} (inside : i < p.vertices.length) :
    vertexAt p i = p.vertices[i] := by
  simp only [vertexAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]

/-- Math Workspace anchor: h-0a39ab21c6337a27 (vertex_at_start). -/
theorem vertex_at_start (p : Path s f) : vertexAt p 0 = s := by
  rw [vertex_at_index p (by simp), Path.getElem_vertices_zero]

/-- Math Workspace anchor: h-0a39ab21c6337a27 (vertex_at_finish). -/
theorem vertex_at_finish (p : Path s f) : vertexAt p p.length = f := by
  have endIndex : p.vertices.length - 1 = p.length := by simp [Path.vertices_length]
  rw [← endIndex, vertex_at_index p (by simp [Path.vertices_length])]
  exact (List.getLast_eq_getElem p.vertices_ne_nil).symm.trans (p.vertices_getLast p.vertices_ne_nil)

/-- Math Workspace anchor: h-0a39ab21c6337a27 (pathWithEndpoints). -/
def pathWithEndpoints {s' f' : Q} (start : s = s') (finish : f = f') (p : Path s f) : Path s' f' :=
  start ▸ finish ▸ p

/-- Math Workspace anchor: h-0a39ab21c6337a27 (path_with_endpoints_length). -/
theorem path_with_endpoints_length {s' f' : Q} (start : s = s') (finish : f = f') (p : Path s f) :
    (pathWithEndpoints start finish p).length = p.length := by
  cases start
  cases finish
  rfl

/-- Math Workspace anchor: h-0a39ab21c6337a27 (vertex_at_comp_boundary). -/
theorem vertex_at_comp_boundary {m : Q} (left : Path s m) (right : Path m f) :
    vertexAt (left.comp right) left.length = m := by
  rw [vertex_at_index (left.comp right) (by simp)]
  exact left.vertices_comp_get_length_eq right

/-- Math Workspace anchor: h-0a39ab21c6337a27 (erase_repeated_vertex). -/
theorem erase_repeated_vertex (p : Path s f) {i j : ℕ} (order : i < j) (inside : j ≤ p.length)
    (same : vertexAt p i = vertexAt p j) :
    ∃ shorter : Path s f, shorter.length + j = p.length + i := by
  obtain ⟨a, pre, tail, whole, preLen⟩ := p.exists_eq_comp_of_le_length (show i ≤ p.length by omega)
  have total : p.length = i + tail.length := by rw [whole, Path.length_comp, preLen]
  obtain ⟨b, skipped, post, tailEq, skippedLen⟩ :=
    tail.exists_eq_comp_of_le_length (show j - i ≤ tail.length by omega)
  have split : p = (pre.comp skipped).comp post := by rw [whole, tailEq, Path.comp_assoc]
  have cut : (pre.comp skipped).length = j := by
    rw [Path.length_comp, preLen, skippedLen]
    omega
  have atI : vertexAt p i = a := by rw [whole, ← preLen, vertex_at_comp_boundary]
  have atJ : vertexAt p j = b := by rw [split, ← cut, vertex_at_comp_boundary]
  have ab : a = b := atI.symm.trans (same.trans atJ)
  refine ⟨pre.comp (pathWithEndpoints ab.symm rfl post), ?_⟩
  have tailLen : tail.length = (j - i) + post.length := by rw [tailEq, Path.length_comp, skippedLen]
  simp only [Path.length_comp, path_with_endpoints_length, preLen]
  omega

variable [Fintype Q]

/-- Math Workspace anchor: h-0a39ab21c6337a27 (short_path_of_reachable). -/
theorem short_path_of_reachable (reachable : Nonempty (Path s f)) :
    ∃ path : Path s f, path.length ≤ Fintype.card Q - 1 := by
  classical
  have lengths : ∃ n, ∃ p : Path s f, p.length = n := by
    obtain ⟨path⟩ := reachable
    exact ⟨path.length, path, rfl⟩
  obtain ⟨shortest, hlen⟩ := Nat.find_spec lengths
  have minimal (p : Path s f) : shortest.length ≤ p.length :=
    hlen.trans_le (Nat.find_min' lengths ⟨p, rfl⟩)
  let positions : Fin (shortest.length + 1) → Q := fun i => vertexAt shortest i.val
  have unique : Function.Injective positions := by
    intro i j same
    by_contra distinct
    have unequal : i.val ≠ j.val := fun equal => distinct (Fin.ext equal)
    have reject {a b : Fin (shortest.length + 1)} (order : a.val < b.val)
        (equal : positions a = positions b) : False := by
      obtain ⟨shorter, len⟩ := erase_repeated_vertex shortest order (Nat.le_of_lt_succ b.isLt) equal
      have bound := minimal shorter
      omega
    rcases lt_or_gt_of_ne unequal with earlier | later
    · exact reject earlier same
    · exact reject later same.symm
  have fits := Fintype.card_le_of_injective positions unique
  simp only [Fintype.card_fin] at fits
  exact ⟨shortest, by omega⟩

/-- Math Workspace anchor: h-0a39ab21c6337a27 (short_positive_closed_walk). -/
theorem short_positive_closed_walk (closed : ∃ p : Path f f, 0 < p.length) :
    ∃ p : Path f f, 0 < p.length ∧ p.length ≤ Fintype.card Q := by
  classical
  have lengths : ∃ n, ∃ p : Path f f, p.length = n ∧ 0 < n := by
    obtain ⟨path, positive⟩ := closed
    exact ⟨path.length, path, rfl, positive⟩
  obtain ⟨shortest, hlen, positive⟩ := Nat.find_spec lengths
  let positions : Fin shortest.length → Q := fun i => vertexAt shortest i.val
  have unique : Function.Injective positions := by
    intro i j same
    by_contra distinct
    have unequal : i.val ≠ j.val := fun equal => distinct (Fin.ext equal)
    have reject {a b : Fin shortest.length} (order : a.val < b.val)
        (equal : positions a = positions b) : False := by
      obtain ⟨shorter, len⟩ := erase_repeated_vertex shortest order (Nat.le_of_lt b.isLt) equal
      have before := b.isLt
      have shorterPositive : 0 < shorter.length := by omega
      have minimal := Nat.find_min' lengths ⟨shorter, rfl, shorterPositive⟩
      omega
    rcases lt_or_gt_of_ne unequal with earlier | later
    · exact reject earlier same
    · exact reject later same.symm
  have fits := Fintype.card_le_of_injective positions unique
  exact ⟨shortest, by omega, by simpa only [Fintype.card_fin] using fits⟩

end MathLibrary.MathematicalComputerScience.Buchi

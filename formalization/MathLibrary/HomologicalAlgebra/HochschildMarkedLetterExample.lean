import MathLibrary.HomologicalAlgebra.TensorAlgebraHochschildOne
import Mathlib.Tactic

/-! # The explicit normalized chain y[xxy]

Compute the actual free-algebra normalized one-chain, its three
marked-letter terms, and the boundary by cancellation of their
attached and rotated words; compare with the original bar boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Module
namespace MathLibrary.HomologicalAlgebra.HochschildMarkedLetterExample
open FreeAlgebraWordCutResolution TensorAlgebraHochschildZero TensorAlgebraHochschildOne

noncomputable section
variable (k : Type*) [Field k]
abbrev A := FreeAlgebra k Bool
abbrev x := false
abbrev y := true

abbrev B := algebra_word_basis k Bool

theorem empty_word : B k [] = 1 := by
  have h : LinearMap.mulLeft k (B k []) = LinearMap.id := by
    apply (B k).ext
    intro w
    change B k [] * B k w = B k w
    rw [algebra_word_basis_mul]
    rfl
  simpa using LinearMap.congr_fun h (1 : A k)

def chain : C1 k (A k) :=
  one_chain k (A k) (B k [y]) (B k [x,x,y])

def compression : C1 k (A k) →ₗ[k] Marked k Bool :=
  compress k Bool (A k) (B k) (empty_word k)

def markedImage : Marked k Bool :=
  marked k Bool [x,y,y] x + marked k Bool [y,y,x] x + marked k Bool [y,x,x] y

/-- The three positions of xxy give the stated three distinct marked
letters, computed in the actual normalized compression. -/
theorem compression_value :
    compression k (chain k) = markedImage k := by
  rw [compression,chain,compress_word]
  simp [markedImage,marks_cons,add_assoc]

/-- Attach a marked letter at the right, producing the ordinary word. -/
def attach : Marked k Bool →ₗ[k] A k :=
  Finsupp.linearCombination k (fun p => B k (p.1 ++ [p.2]))

/-- Attach the same marked letter at the left, giving the word after
rotation of the rightmost letter to the first position. -/
def rotate : Marked k Bool →ₗ[k] A k :=
  Finsupp.linearCombination k (fun p => B k (p.2 :: p.1))

theorem attach_marked (l : List Bool) (a : Bool) :
    attach k (marked k Bool l a) = B k (l++[a]) := by
  simp [attach,marked]

theorem rotate_marked (l : List Bool) (a : Bool) :
    rotate k (marked k Bool l a) = B k (a::l) := by
  simp [rotate,marked]

/-- This attach-minus-rotate calculation is the actual small-complex
boundary, not merely a newly assigned map. -/
theorem marked_boundary_formula : mark_boundary k Bool (A k) (B k) = attach k - rotate k := by
  apply Finsupp.lhom_ext'
  rintro ⟨l,a⟩
  apply LinearMap.ext_ring
  change mark_boundary k Bool (A k) (B k) (marked k Bool l a) =
    attach k (marked k Bool l a) - rotate k (marked k Bool l a)
  rw [TensorAlgebraHochschildOne.mark_boundary_basis,attach_marked,rotate_marked]

/-- The right attachments are xyyx, yyxx and yxxy. -/
theorem attached_words :
    attach k (markedImage k) = B k [x,y,y,x] + B k [y,y,x,x] + B k [y,x,x,y] := by
  simp only [markedImage,map_add,attach_marked]
  rfl

/-- Their one-step rotations are xxyy, xyyx and yyxx. -/
theorem rotated_words :
    rotate k (markedImage k) = B k [x,x,y,y] + B k [x,y,y,x] + B k [y,y,x,x] := by
  simp only [markedImage,map_add,rotate_marked]

/-- The two intermediate words cancel directly. -/
theorem direct_boundary :
    mark_boundary k Bool (A k) (B k) (markedImage k) =
      B k [y,x,x,y] - B k [x,x,y,y] := by
  rw [marked_boundary_formula,LinearMap.sub_apply,attached_words,rotated_words]
  abel

/-- The original chain has precisely the same commutator boundary,
computed before passing to the small complex. -/
theorem original_boundary :
    normalized_boundary k (A k) (chain k) =
      B k [y,x,x,y] - B k [x,x,y,y] := by
  rw [chain,normalized_boundary_one_chain,algebra_word_basis_mul,algebra_word_basis_mul]
  rfl

theorem comparison :
    mark_boundary k Bool (A k) (B k) (compression k (chain k)) =
      normalized_boundary k (A k) (chain k) := by
  rw [compression_value,direct_boundary,original_boundary]

end
end MathLibrary.HomologicalAlgebra.HochschildMarkedLetterExample

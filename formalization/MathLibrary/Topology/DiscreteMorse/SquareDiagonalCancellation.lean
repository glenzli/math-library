import MathLibrary.Topology.SimplicialNormalization.OrderedBasis
import Mathlib.Tactic.NormNum

/-!
# Square cancellation under reversal of the matched diagonal

The square is the union of the two oriented triangles `[0,1,2]` and `[0,2,3]`.
All computations use the integer boundary on normalized oriented words.
-/

namespace MathLibrary.Topology.DiscreteMorse.SquareDiagonalCancellation

open SimplicialPrism SimplicialNormalization

abbrev SquareChains := OrientedChains (Fin 4)

def simplex (vertices : List (Fin 4)) : SquareChains := normalize (word vertices)

def edge (i j : Fin 4) : SquareChains := simplex [i, j]

def p : SquareChains := simplex [0, 1, 2]

def tau : SquareChains := simplex [0, 2, 3]

def diagonal : Bool → SquareChains
  | false => edge 0 2
  | true => edge 2 0

/-- Reversal of the actual oriented word negates its class.

Math Workspace anchor: h-97a264f7c590ad59 -/
theorem diagonal_flip : diagonal true = -diagonal false := by
  exact normalize_word_swap [] (2 : Fin 4) 0 []

theorem triangle_boundary (i j k : Fin 4) :
    orientedBoundary (simplex [i, j, k]) = edge j k - edge i k + edge i j := by
  simp only [simplex, edge, orientedBoundary_normalize, boundary_word, boundaryOn,
    map_sub, map_zero, cone_word, sub_zero]
  abel

/-- Both coordinate presentations of the actual boundaries with the original diagonal.

Math Workspace anchor: h-97a264f7c590ad59 -/
theorem square_triangle_boundaries :
    orientedBoundary p = edge 1 2 - diagonal false + edge 0 1 ∧
    orientedBoundary tau = edge 2 3 - edge 0 3 + diagonal false :=
  ⟨triangle_boundary 0 1 2, triangle_boundary 0 2 3⟩

/-- Express the same chains in the basis with the reversed diagonal.

Math Workspace anchor: h-97a264f7c590ad59 -/
theorem square_triangle_boundaries_reversed :
    orientedBoundary p = edge 1 2 + diagonal true + edge 0 1 ∧
    orientedBoundary tau = edge 2 3 - edge 0 3 - diagonal true := by
  rw [square_triangle_boundaries.1, square_triangle_boundaries.2, diagonal_flip]
  constructor <;> abel

private def read_diagonal_word : Chains (Fin 4) →+ ℤ :=
  FreeAbelianGroup.lift fun xs => if xs = [0, 2] then 1 else 0

/-- The coefficient functional on the actual quotient, using its increasing-word representative. -/
def forward_coordinate : SquareChains →+ ℤ :=
  read_diagonal_word.comp sortedRepresentative

private theorem forward_coordinate_word (xs : List (Fin 4)) :
    forward_coordinate (simplex xs) = read_diagonal_word (sortWord xs) := by
  change read_diagonal_word (FreeAbelianGroup.lift sortWord (word xs)) = _
  rw [FreeAbelianGroup.lift_apply_of]

private theorem forward_coordinate_edge {i j : Fin 4} (h : i < j) :
    forward_coordinate (edge i j) = if [i, j] = [0, 2] then 1 else 0 := by
  have ordered : ([i, j] : List (Fin 4)).Pairwise (· < ·) := by simp [h]
  have sorted := List.mergeSort_eq_self (fun x y : Fin 4 => x ≤ y) (ordered.imp le_of_lt)
  have inv : inversionCount [i, j] = 0 := by simp [inversionCount, not_lt_of_gt h]
  rw [edge, forward_coordinate_word, sortWord, if_pos ordered.nodup, inv,
    pow_zero, one_zsmul, sorted]
  simp [read_diagonal_word]

private theorem forward_coordinates :
    forward_coordinate (edge 0 1) = 0 ∧ forward_coordinate (edge 1 2) = 0 ∧
    forward_coordinate (edge 2 3) = 0 ∧ forward_coordinate (edge 0 3) = 0 ∧
    forward_coordinate (diagonal false) = 1 := by
  simp only [diagonal,
    forward_coordinate_edge (by decide : (0 : Fin 4) < 1),
    forward_coordinate_edge (by decide : (1 : Fin 4) < 2),
    forward_coordinate_edge (by decide : (2 : Fin 4) < 3),
    forward_coordinate_edge (by decide : (0 : Fin 4) < 3),
    forward_coordinate_edge (by decide : (0 : Fin 4) < 2)]
  decide

/-- The same coordinate projection with respect to either oriented basis. -/
def diagonal_coordinate : Bool → SquareChains →+ ℤ
  | false => forward_coordinate
  | true => -forward_coordinate

theorem diagonal_coordinate_basis (reversed : Bool) :
    diagonal_coordinate reversed (diagonal reversed) = 1 := by
  cases reversed
  · exact forward_coordinates.2.2.2.2
  · rw [diagonal_flip]
    change -forward_coordinate (-diagonal false) = 1
    rw [map_neg, neg_neg]
    exact forward_coordinates.2.2.2.2

/-- The unit in the matched column. -/
def paired_unit (reversed : Bool) : ℤ := diagonal_coordinate reversed (orientedBoundary p)

/-- The diagonal coefficient of the critical triangle. -/
def incoming_weight (reversed : Bool) : ℤ := diagonal_coordinate reversed (orientedBoundary tau)

/-- The original paired/critical coefficients are `(-1,1)`; the reversed pair is `(1,-1)`.

Math Workspace anchor: h-97a264f7c590ad59 -/
theorem square_incidence_coordinates (reversed : Bool) :
    (paired_unit reversed, incoming_weight reversed) =
      if reversed then (1, -1) else (-1, 1) := by
  have hp : forward_coordinate (orientedBoundary p) = -1 := by
    rw [square_triangle_boundaries.1]
    simp [forward_coordinates]
  have ht : forward_coordinate (orientedBoundary tau) = 1 := by
    rw [square_triangle_boundaries.2]
    simp [forward_coordinates]
  cases reversed <;> simp [paired_unit, incoming_weight, diagonal_coordinate, hp, ht]

theorem square_paired_inverse (reversed : Bool) :
    paired_unit reversed * paired_unit reversed = 1 := by
  have h := congrArg Prod.fst (square_incidence_coordinates reversed)
  cases reversed <;> norm_num at h ⊢ <;> norm_num [h]

/-- The preimage of the paired component under the inverse unit. -/
def correction_chain (reversed : Bool) : SquareChains :=
  (paired_unit reversed * incoming_weight reversed) • p

/-- The residual after subtracting the actual boundary of the correcting chain. -/
def cancelled_boundary (reversed : Bool) : SquareChains :=
  orientedBoundary tau - orientedBoundary (correction_chain reversed)

def outside_boundary : SquareChains :=
  edge 0 1 + edge 1 2 + edge 2 3 - edge 0 3

theorem correction_chain_eq (reversed : Bool) : correction_chain reversed = -p := by
  have hp := congrArg Prod.fst (square_incidence_coordinates reversed)
  have ht := congrArg Prod.snd (square_incidence_coordinates reversed)
  cases reversed <;> norm_num at hp ht <;> norm_num [correction_chain, hp, ht]

/-- Actual single-pair elimination gives the same four-edge boundary in both orientations.

Math Workspace anchor: h-97a264f7c590ad59 -/
theorem cancelled_boundary_is_outside (reversed : Bool) :
    cancelled_boundary reversed = outside_boundary := by
  simp only [cancelled_boundary, correction_chain_eq, map_neg, square_triangle_boundaries.1,
    square_triangle_boundaries.2, outside_boundary]
  abel

theorem cancelled_boundary_clears_diagonal (reversed : Bool) :
    diagonal_coordinate reversed (cancelled_boundary reversed) = 0 := by
  cases reversed <;>
    simp [cancelled_boundary_is_outside, outside_boundary, diagonal_coordinate,
      forward_coordinates]

theorem cancelled_boundary_of_square (reversed : Bool) :
    cancelled_boundary reversed = orientedBoundary (p + tau) := by
  rw [cancelled_boundary, correction_chain_eq, map_neg, map_add, sub_neg_eq_add, add_comm]

/-- Drop the paired coordinate from the actual degree-one chain. -/
def drop_diagonal (reversed : Bool) (chain : SquareChains) : SquareChains :=
  chain - diagonal_coordinate reversed chain • diagonal reversed

theorem direct_and_exit_chains (reversed : Bool) :
    drop_diagonal reversed (orientedBoundary tau) = edge 2 3 - edge 0 3 ∧
    drop_diagonal reversed (orientedBoundary p) = edge 0 1 + edge 1 2 := by
  have hp := congrArg Prod.fst (square_incidence_coordinates reversed)
  have ht := congrArg Prod.snd (square_incidence_coordinates reversed)
  cases reversed
  · norm_num at hp ht
    change (orientedBoundary tau - incoming_weight false • diagonal false = _) ∧
      (orientedBoundary p - paired_unit false • diagonal false = _)
    rw [hp, ht, square_triangle_boundaries.1, square_triangle_boundaries.2]
    constructor <;> simp only [one_zsmul, neg_one_zsmul] <;> abel
  · norm_num at hp ht
    change (orientedBoundary tau - incoming_weight true • diagonal true = _) ∧
      (orientedBoundary p - paired_unit true • diagonal true = _)
    rw [hp, ht, square_triangle_boundaries_reversed.1, square_triangle_boundaries_reversed.2]
    constructor <;> simp only [one_zsmul, neg_one_zsmul] <;> abel

/-- With one matched pair, the path formula is the direct descent plus the detour
through the diagonal and the matched triangle. The reversed edge has weight
minus the inverse unit, and the two possible units here are their own inverses. -/
def signed_path_boundary (reversed : Bool) : SquareChains :=
  drop_diagonal reversed (orientedBoundary tau) +
    (incoming_weight reversed * -paired_unit reversed) •
      drop_diagonal reversed (orientedBoundary p)

/-- The two steps on the paired detour have weights `(1,1)` or `(-1,-1)`.

Math Workspace anchor: h-97a264f7c590ad59 -/
theorem detour_weights (reversed : Bool) :
    (incoming_weight reversed, -paired_unit reversed) =
      if reversed then (-1, -1) else (1, 1) := by
  have hp := congrArg Prod.fst (square_incidence_coordinates reversed)
  have ht := congrArg Prod.snd (square_incidence_coordinates reversed)
  cases reversed <;> norm_num at hp ht <;> norm_num [hp, ht]

/-- The signed path output agrees with actual elimination for both diagonal orientations.

Math Workspace anchor: h-97a264f7c590ad59 -/
theorem signed_path_agrees (reversed : Bool) :
    signed_path_boundary reversed = cancelled_boundary reversed := by
  have h := congrArg (fun weights : ℤ × ℤ => weights.1 * weights.2) (detour_weights reversed)
  have product : incoming_weight reversed * -paired_unit reversed = 1 := by
    cases reversed <;> simpa using h
  rw [signed_path_boundary, product, one_zsmul, (direct_and_exit_chains reversed).1,
    (direct_and_exit_chains reversed).2, cancelled_boundary_is_outside]
  unfold outside_boundary
  abel

end MathLibrary.Topology.DiscreteMorse.SquareDiagonalCancellation

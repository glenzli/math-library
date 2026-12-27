import MathLibrary.Topology.Rips.Correspondence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Euclidean metric and the same-position correspondence for two squares
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.Persistence.Stability

/-- Vertices of the square are opposite when their indices differ by two. -/
def squareOpposite (i j : Fin 4) : Prop :=
  i.val + 2 = j.val ∨ j.val + 2 = i.val

instance squareOpposite_decidable : DecidableRel squareOpposite := by
  intro i j
  unfold squareOpposite
  infer_instance

/-- Distances of the side-`c` square in cyclic vertex order.

Math Workspace anchor: h-323bace5dc33a385 -/
noncomputable def squareDist (c : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0 else if squareOpposite i j then c * Real.sqrt 2 else c

/-- The four vertices in cyclic order in the actual Euclidean plane. -/
def squarePoint (c : ℝ) (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[c, 0], !₂[c, c], !₂[0, c]] i

private theorem sqrt_diagonal {c : ℝ} (nonnegative : 0 ≤ c) :
    Real.sqrt (c ^ 2 + c ^ 2) = c * Real.sqrt 2 := by
  have doubling : c ^ 2 + c ^ 2 = 2 * c ^ 2 := by ring
  rw [doubling, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs,
    abs_of_nonneg nonnegative, mul_comm]

/-- The cyclic vertex model computes the Euclidean distance of every pair of vertices.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem dist_squarePoint_eq_squareDist (c : ℝ) (hc : 0 < c) (i j : Fin 4) :
    dist (squarePoint c i) (squarePoint c j) = squareDist c i j := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [squarePoint, squareDist, squareOpposite, PiLp.toLp_apply, Real.dist_eq,
      neg_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg hc.le, sqrt_diagonal hc.le]

/-- A positive side length gives four distinct Euclidean points.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem squarePoint_injective (c : ℝ) (hc : 0 < c) : Function.Injective (squarePoint c) := by
  intro i j equal
  by_contra different
  have positive : 0 < squareDist c i j := by
    rw [squareDist, if_neg different]
    split
    · exact mul_pos hc (Real.sqrt_pos.2 (by norm_num))
    · exact hc
  rw [← dist_squarePoint_eq_squareDist c hc i j, equal, dist_self] at positive
  exact lt_irrefl _ positive

private theorem sqrt_two_tenths_nonnegative : 0 ≤ Real.sqrt 2 / 10 :=
  div_nonneg (Real.sqrt_nonneg _) (by norm_num)

private theorem diagonal_change :
    |(1 : ℝ) * Real.sqrt 2 - (11 / 10) * Real.sqrt 2| = Real.sqrt 2 / 10 := by
  have difference :
      (1 : ℝ) * Real.sqrt 2 - (11 / 10) * Real.sqrt 2 = -(Real.sqrt 2 / 10) := by ring
  rw [difference, abs_neg, abs_of_nonneg sqrt_two_tenths_nonnegative]

/-- The corresponding pair distances change by at most the change of a diagonal. -/
theorem squareDist_unit_scaled_abs_sub_le (i j : Fin 4) :
    |squareDist 1 i j - squareDist (11 / 10) i j| ≤ Real.sqrt 2 / 10 := by
  by_cases same : i = j
  · simpa only [squareDist, if_pos same, sub_self, abs_zero] using sqrt_two_tenths_nonnegative
  · by_cases opposite : squareOpposite i j
    · simpa only [squareDist, if_neg same, if_pos opposite] using diagonal_change.le
    · have side_change : |(1 : ℝ) - 11 / 10| = 1 / 10 := by norm_num
      have bound : (1 / 10 : ℝ) ≤ Real.sqrt 2 / 10 :=
        (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).mpr Real.one_lt_sqrt_two.le
      simpa only [squareDist, if_neg same, if_neg opposite, side_change] using bound

/-- The opposite vertices zero and two attain the bound. -/
theorem squareDist_unit_scaled_diagonal :
    |squareDist 1 0 2 - squareDist (11 / 10) 0 2| = Real.sqrt 2 / 10 := by
  have different : (0 : Fin 4) ≠ 2 := by decide
  have opposite : squareOpposite 0 2 := by decide
  simpa only [squareDist, if_neg different, if_pos opposite] using diagonal_change


/-- The finite subset of the Euclidean plane consisting of the four given points. -/
abbrev SquareVertices (c : ℝ) : Type :=
  ↥(Set.range (squarePoint c))

/-- A cyclically numbered vertex as a point of the finite subset. -/
def squareVertex (c : ℝ) (i : Fin 4) : SquareVertices c :=
  ⟨squarePoint c i, Set.mem_range_self i⟩

theorem squareVertex_surjective (c : ℝ) : Function.Surjective (squareVertex c) := by
  rintro ⟨_, ⟨i, equal⟩⟩
  exact ⟨i, Subtype.ext equal⟩

instance squareVertices_finite (c : ℝ) : Finite (SquareVertices c) :=
  Finite.of_surjective (squareVertex c) (squareVertex_surjective c)

instance squareVertices_nonempty (c : ℝ) : Nonempty (SquareVertices c) :=
  ⟨squareVertex c 0⟩

/-- At positive side length the vertex numbering is a bijection onto the geometric square.

Math Workspace anchor: h-323bace5dc33a385 -/
noncomputable def squareVertexEquiv (c : ℝ) (hc : 0 < c) : Fin 4 ≃ SquareVertices c :=
  Equiv.ofBijective (squareVertex c) ⟨
    fun _ _ equal => squarePoint_injective c hc (congrArg Subtype.val equal),
    squareVertex_surjective c⟩

theorem dist_squareVertex_eq_squareDist (c : ℝ) (hc : 0 < c) (i j : Fin 4) :
    dist (squareVertex c i) (squareVertex c j) = squareDist c i j :=
  dist_squarePoint_eq_squareDist c hc i j

/-- The correspondence of the geometric point sets given by equal cyclic labels. -/
def squarePositionCorrespondence (c d : ℝ) :
    Rips.Correspondence (SquareVertices c) (SquareVertices d) where
  points := Set.range (fun i : Fin 4 => (squareVertex c i, squareVertex d i))
  fst_surjective x := by
    obtain ⟨i, equal⟩ := squareVertex_surjective c x
    exact ⟨⟨(squareVertex c i, squareVertex d i), Set.mem_range_self i⟩, equal⟩
  snd_surjective y := by
    obtain ⟨i, equal⟩ := squareVertex_surjective d y
    exact ⟨⟨(squareVertex c i, squareVertex d i), Set.mem_range_self i⟩, equal⟩

private def square_position_pair (c d : ℝ) (i : Fin 4) : (squarePositionCorrespondence c d).points :=
  ⟨(squareVertex c i, squareVertex d i), Set.mem_range_self i⟩

/-- The same-position correspondence on the actual Euclidean point sets has distortion
equal to the change of the diagonals.

Math Workspace anchor: h-323bace5dc33a385 -/
theorem squarePositionCorrespondence_unit_scaled_distortion :
    (squarePositionCorrespondence 1 (11 / 10)).distortion = Real.sqrt 2 / 10 := by
  apply le_antisymm
  · apply (squarePositionCorrespondence 1 (11 / 10)).distortion_le_of_pair_le
    rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩
    change |dist (squareVertex 1 i) (squareVertex 1 j) -
      dist (squareVertex (11 / 10) i) (squareVertex (11 / 10) j)| ≤ Real.sqrt 2 / 10
    rw [dist_squareVertex_eq_squareDist 1 (by norm_num),
      dist_squareVertex_eq_squareDist (11 / 10) (by norm_num)]
    exact squareDist_unit_scaled_abs_sub_le i j
  · have cost := (squarePositionCorrespondence 1 (11 / 10)).abs_sub_dist_le_distortion
      (square_position_pair 1 (11 / 10) 0) (square_position_pair 1 (11 / 10) 2)
    change |dist (squareVertex 1 0) (squareVertex 1 2) -
      dist (squareVertex (11 / 10) 0) (squareVertex (11 / 10) 2)| ≤ _ at cost
    rw [dist_squareVertex_eq_squareDist 1 (by norm_num),
      dist_squareVertex_eq_squareDist (11 / 10) (by norm_num),
      squareDist_unit_scaled_diagonal] at cost
    exact cost

end MathLibrary.Topology.Persistence.Stability

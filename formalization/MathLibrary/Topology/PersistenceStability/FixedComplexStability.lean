import MathLibrary.Topology.PersistenceStability.FixedBoundary
import MathLibrary.Topology.PersistenceStability.AffineOrderSegments
import MathLibrary.Topology.PersistenceStability.MatchingPath
import MathLibrary.Topology.PersistenceStability.BottleneckDistance

/-!
# Bottleneck stability of a fixed finite based complex
-/

open Set
open scoped Classical

namespace MathLibrary.Topology.Persistence.Stability

open PersistenceStability

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {F : Type*} [Field F]

noncomputable section

/-- The maximum absolute grade displacement, with value zero for an empty basis.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
def maxGradeChange (f g : ι → ℝ) : ℝ :=
  (insert 0 (Finset.univ.image (fun i => |f i - g i|))).max' ⟨0, Finset.mem_insert_self _ _⟩

omit [LinearOrder ι] in
theorem maxGradeChange_nonneg (f g : ι → ℝ) : 0 ≤ maxGradeChange f g :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

omit [LinearOrder ι] in
theorem abs_grade_diff_le_max (f g : ι → ℝ) (i : ι) : |f i - g i| ≤ maxGradeChange f g :=
  Finset.le_max' (insert 0 (Finset.univ.image (fun j => |f j - g j|))) |f i - g i|
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

omit [LinearOrder ι] in
/-- Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem maxGradeChange_eq_finset_max [Nonempty ι] (f g : ι → ℝ) :
    maxGradeChange f g = (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun i => |f i - g i|) := by
  apply le_antisymm
  · rw [maxGradeChange, Finset.max'_le_iff]
    intro r member
    rcases Finset.mem_insert.mp member with rfl | hr
    · let i : ι := Classical.choice inferInstance
      exact (abs_nonneg (f i - g i)).trans (Finset.le_sup' (fun j => |f j - g j|) (Finset.mem_univ i))
    · rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      exact Finset.le_sup' (fun j => |f j - g j|) hi
  · exact Finset.sup'_le _ _ (fun i _ => abs_grade_diff_le_max f g i)

namespace FixedBoundary

variable (P : FixedBoundary ι F)

omit [LinearOrder ι] in
theorem admissible_affine {f g : ι → ℝ} (validF : P.Admissible f) (validG : P.Admissible g)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : P.Admissible (affine_grade f g t) :=
  fun i j h => affine_grade_le_of_endpoints f g ht (validF i j h) (validG i j h)

private theorem affine_order_on_closed_segment (f g : ι → ℝ)
    (j : Fin (segment_count f g)) {u t : ℝ}
    (inside : u ∈ Ioo (segment_left f g j) (segment_right f g j))
    (in_segment : t ∈ Icc (segment_left f g j) (segment_right f g j))
    (validU : P.Admissible (affine_grade f g u)) :
    Monotone (affine_grade f g t ∘ (P.basisAt (affine_grade f g u) validU).enumerate) :=
  monotone_enumerate_comp P.degree (affine_grade f g u) _ (fun _ _ h =>
    sample_order_key_le_on_segment f g (degree_tie_key P.degree) j inside in_segment h)

private theorem matching_congr {f g f' g' : ι → ℝ}
    {hf : P.Admissible f} {hg : P.Admissible g} {hf' : P.Admissible f'} {hg' : P.Admissible g'}
    {k : ℕ} {ε : ℝ} (left : f = f') (right : g = g')
    (known : HasMatching (P.barcode f hf k) (P.barcode g hg k) ε) :
    HasMatching (P.barcode f' hf' k) (P.barcode g' hg' k) ε := by
  subst f'
  subst g'
  exact known

/-- Along a finite affine subdivision, the segment budgets add up to the original bound.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem stability_matching (f g : ι → ℝ)
    (validF : P.Admissible f) (validG : P.Admissible g) (k : ℕ)
    {ε : ℝ} (nonnegative : 0 ≤ ε) (bound : ∀ i, |f i - g i| ≤ ε) :
    HasMatching (P.barcode f validF k) (P.barcode g validG k) ε := by
  let parameter (i : Fin (segment_count f g + 1)) : ℝ := ordered_breakpoint f g i
  let grades (i : Fin (segment_count f g + 1)) : ι → ℝ := affine_grade f g (parameter i)
  have valid (i : Fin (segment_count f g + 1)) : P.Admissible (grades i) :=
    P.admissible_affine validF validG (breakpoint_mem_unit_interval f g (ordered_breakpoint_mem f g i))
  let barcodes (i : Fin (segment_count f g + 1)) := P.barcode (grades i) (valid i) k
  have step (j : Fin (segment_count f g)) :
      HasMatching (barcodes j.castSucc) (barcodes j.succ) (segment_length f g j * ε) := by
    let sample := (segment_left f g j + segment_right f g j) / 2
    have bounds := segment_bounds f g j
    have inside : sample ∈ Ioo (segment_left f g j) (segment_right f g j) :=
      midpoint_mem_open_segment f g j
    have sample_unit : sample ∈ Icc (0 : ℝ) 1 :=
      ⟨bounds.1.trans inside.1.le, inside.2.le.trans bounds.2.2⟩
    have sample_valid := P.admissible_affine validF validG sample_unit
    let basis := P.basisAt (affine_grade f g sample) sample_valid
    have left_order : Monotone (grades j.castSucc ∘ basis.enumerate) :=
      P.affine_order_on_closed_segment f g j inside ⟨le_rfl, bounds.2.1.le⟩ sample_valid
    have right_order : Monotone (grades j.succ ∘ basis.enumerate) :=
      P.affine_order_on_closed_segment f g j inside ⟨bounds.2.1.le, le_rfl⟩ sample_valid
    apply P.common_basis_match basis (grades j.castSucc) (grades j.succ) (valid j.castSucc)
      (valid j.succ) left_order right_order k (mul_nonneg (segment_length_pos f g j).le nonnegative)
    intro i
    rw [abs_sub_comm]
    exact affine_grade_segment_change_le f g j i (by simpa only [abs_sub_comm] using bound i)
  have whole := hasMatching_fin_path barcodes (fun j => segment_length f g j * ε) step
  have summed : (∑ j : Fin (segment_count f g), segment_length f g j * ε) = ε :=
    sum_scaled_segment_lengths f g ε
  rw [summed] at whole
  have initial : grades 0 = f := by
    funext i
    simp only [grades, parameter, ordered_breakpoint_zero, affine_grade_zero]
  have terminal : grades (Fin.last (segment_count f g)) = g := by
    funext i
    simp only [grades, parameter, ordered_breakpoint_last, affine_grade_one]
  exact P.matching_congr initial terminal whole

/-- Stability in the actual optimum matching metric for any pointwise grade budget.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem bottleneck_le_of_grade_bound (f g : ι → ℝ)
    (validF : P.Admissible f) (validG : P.Admissible g) (k : ℕ)
    {ε : ℝ} (nonnegative : 0 ≤ ε) (bound : ∀ i, |f i - g i| ≤ ε) :
    bottleneck (P.barcode f validF k) (P.barcode g validG k) ≤ (ε : WithTop ℝ) :=
  (bottleneck_le_iff _ _ _).mpr (P.stability_matching f g validF validG k nonnegative bound)

/-- The actual bottleneck minimum is bounded by the maximum grade displacement.

Math Workspace anchor: h-bc23c1368d23b6c6 -/
theorem bottleneck_stability (f g : ι → ℝ)
    (validF : P.Admissible f) (validG : P.Admissible g) (k : ℕ) :
    bottleneck (P.barcode f validF k) (P.barcode g validG k) ≤ (maxGradeChange f g : WithTop ℝ) :=
  P.bottleneck_le_of_grade_bound f g validF validG k (maxGradeChange_nonneg f g) (abs_grade_diff_le_max f g)

end FixedBoundary

end

end MathLibrary.Topology.Persistence.Stability

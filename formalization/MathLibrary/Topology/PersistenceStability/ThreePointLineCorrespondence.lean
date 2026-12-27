import MathLibrary.Topology.PersistenceStability.FiniteCorrespondenceDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A three-point line and its two endpoints
-/

open scoped Classical

namespace MathLibrary.Topology.Rips.Correspondence

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Fintype X] [Fintype Y]
variable [Nonempty X] [Nonempty Y]

/-- Send the middle vertex to the left endpoint. -/
def foldMiddle (i : Fin 3) : Fin 2 :=
  if i = 2 then 1 else 0

theorem foldMiddle_surjective : Function.Surjective foldMiddle := by
  intro j
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩

/-- Use the graph of the fold, with the supplied labels on both spaces. -/
def lineFoldCorrespondence (e : Fin 3 ≃ X) (f : Fin 2 ≃ Y) : Correspondence X Y where
  points := {p | f (foldMiddle (e.symm p.1)) = p.2}
  fst_surjective x := ⟨⟨(x, f (foldMiddle (e.symm x))), rfl⟩, rfl⟩
  snd_surjective y := by
    obtain ⟨i, at_j⟩ := foldMiddle_surjective (f.symm y)
    refine ⟨⟨(e i, y), ?_⟩, rfl⟩
    change f (foldMiddle (e.symm (e i))) = y
    rw [e.symm_apply_apply, at_j, f.apply_symm_apply]

private theorem folded_pair_bound (i j : Fin 3) :
    abs (abs ((i.val : ℝ) - (j.val : ℝ)) - (if foldMiddle i = foldMiddle j then 0 else 2)) ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [foldMiddle, Fin.ext_iff]

omit [Nonempty Y] in
private theorem fold_distortion_bound (e : Fin 3 ≃ X) (f : Fin 2 ≃ Y)
    (left : ∀ i j : Fin 3, dist (e i) (e j) = |(i.val : ℝ) - (j.val : ℝ)|)
    (right : ∀ i j : Fin 2, dist (f i) (f j) = if i = j then 0 else 2) :
    (lineFoldCorrespondence e f).distortion ≤ 1 := by
  let R := lineFoldCorrespondence e f
  apply R.distortion_le_of_pair_le
  intro p q
  let i := e.symm (R.fst p)
  let j := e.symm (R.fst q)
  have distX : dist (R.fst p) (R.fst q) = |(i.val : ℝ) - (j.val : ℝ)| :=
    by simpa only [i, j, e.apply_symm_apply] using left i j
  have pY : f (foldMiddle i) = R.snd p := p.property
  have qY : f (foldMiddle j) = R.snd q := q.property
  have distY : dist (R.snd p) (R.snd q) = if foldMiddle i = foldMiddle j then 0 else 2 := by
    rw [← pY, ← qY]
    exact right (foldMiddle i) (foldMiddle j)
  change |dist (R.fst p) (R.fst q) - dist (R.snd p) (R.snd q)| ≤ 1
  rw [distX, distY]
  exact folded_pair_bound i j

omit [Nonempty Y] in
/-- The three distinct source points have only two possible chosen images.
When two share an image, their source distance is at least one.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem line_to_endpoints_distortion_lower (e : Fin 3 ≃ X) (f : Fin 2 ≃ Y)
    (left : ∀ i j : Fin 3, dist (e i) (e j) = |(i.val : ℝ) - (j.val : ℝ)|)
    (R : Correspondence X Y) : 1 ≤ R.distortion := by
  let lift (i : Fin 3) : R.points := Classical.choose (R.fst_surjective (e i))
  have lift_first (i : Fin 3) : R.fst (lift i) = e i :=
    Classical.choose_spec (R.fst_surjective (e i))
  let chosen (i : Fin 3) : Y := R.snd (lift i)
  have repeated : ∃ i j : Fin 3, i ≠ j ∧ chosen i = chosen j := by
    by_contra absent
    have injective : Function.Injective chosen := by
      intro i j equal
      by_contra different
      exact absent ⟨i, j, different, equal⟩
    have impossible := Fintype.card_le_of_injective chosen injective
    rw [← Fintype.card_congr f, Fintype.card_fin, Fintype.card_fin] at impossible
    omega
  obtain ⟨i, j, different, equal⟩ := repeated
  have one_le : 1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    fin_cases i <;> fin_cases j <;> first | exact (different rfl).elim | norm_num
  have bound := R.abs_sub_dist_le_distortion (lift i) (lift j)
  change |dist (R.fst (lift i)) (R.fst (lift j)) - dist (chosen i) (chosen j)| ≤ R.distortion at bound
  rw [lift_first, lift_first, equal, dist_self, sub_zero, left, abs_abs] at bound
  exact one_le.trans bound

omit [Nonempty Y] in
/-- The displayed fold has distortion exactly one.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem line_fold_distortion_eq_one (e : Fin 3 ≃ X) (f : Fin 2 ≃ Y)
    (left : ∀ i j : Fin 3, dist (e i) (e j) = |(i.val : ℝ) - (j.val : ℝ)|)
    (right : ∀ i j : Fin 2, dist (f i) (f j) = if i = j then 0 else 2) :
    (lineFoldCorrespondence e f).distortion = 1 :=
  le_antisymm (fold_distortion_bound e f left right)
    (line_to_endpoints_distortion_lower e f left (lineFoldCorrespondence e f))

/-- The actual finite GH distance of the three-point line and its endpoints is one half.

Math Workspace anchor: h-09a075916603b7f2 -/
theorem line_endpoints_finiteGH_eq_half (e : Fin 3 ≃ X) (f : Fin 2 ≃ Y)
    (left : ∀ i j : Fin 3, dist (e i) (e j) = |(i.val : ℝ) - (j.val : ℝ)|)
    (right : ∀ i j : Fin 2, dist (f i) (f j) = if i = j then 0 else 2) :
    finiteGH (X := X) (Y := Y) = 1 / 2 := by
  have bound := finiteGH_le_half_distortion (lineFoldCorrespondence e f)
  rw [line_fold_distortion_eq_one e f left right] at bound
  obtain ⟨R, minimal⟩ := distortion_of_minimizer (X := X) (Y := Y)
  have lower := line_to_endpoints_distortion_lower e f left R
  rw [minimal] at lower
  exact le_antisymm bound (by linarith)

end MathLibrary.Topology.Rips.Correspondence

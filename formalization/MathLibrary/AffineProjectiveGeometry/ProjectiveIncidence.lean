import MathLibrary.AffineProjectiveGeometry.AffineLinesAndPlanes
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveIncidence

open AffineLinesAndPlanes (Space3)

noncomputable section

/-- The real projective points are the one-dimensional subspaces, using Mathlib's projectivization. -/
abbrev Point := Projectivization ℝ Space3

/-- A projective line is a two-dimensional linear subspace of the real homogeneous coordinate space. -/
abbrev Line := {L : Submodule ℝ Space3 // Module.finrank ℝ L = 2}

/-- Math Workspace anchor: h-be4667f72f406c63. Incidence is inclusion of subspaces. -/
def OnLine (p : Point) (L : Line) : Prop := p.submodule ≤ L.val

/-- A point is on a line precisely when any given nonzero representative belongs to its subspace. -/
theorem mk_onLine_iff {v : Space3} (hv : v ≠ 0) (L : Line) :
    OnLine (Projectivization.mk ℝ v hv) L ↔ v ∈ L.val := by
  rw [OnLine, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

/-- The actual homogeneous coordinate space has real dimension three. -/
theorem homogeneous_finrank : Module.finrank ℝ Space3 = 3 := by
  norm_num [Space3, Module.finrank_prod]

/-- The canonical representative with third coordinate one. -/
def chartVector (x y : ℝ) : Space3 := (x, y, 1)

private theorem chartVector_ne_zero (x y : ℝ) : chartVector x y ≠ 0 := by
  intro h
  have hz := congrArg (fun v : Space3 => v.2.2) h
  norm_num [chartVector] at hz

/-- The image of an affine point in homogeneous coordinates. -/
def chartPoint (x y : ℝ) : Point := Projectivization.mk ℝ (chartVector x y) (chartVector_ne_zero x y)

/-- A projective point represented by `v` has a representative with third coordinate one
exactly when the third coordinate of `v` is nonzero. -/
theorem can_normalize_iff {v : Space3} (hv : v ≠ 0) :
    (∃ x y : ℝ, Projectivization.mk ℝ v hv = chartPoint x y) ↔ v.2.2 ≠ 0 := by
  constructor
  · rintro ⟨x, y, h⟩ hz
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ hv (chartVector_ne_zero x y)).mp h
    have ht := congrArg (fun w : Space3 => w.2.2) ha
    change (a : ℝ) * 1 = v.2.2 at ht
    rw [mul_one, hz] at ht
    exact a.ne_zero ht
  · intro hz
    let x := v.1 / v.2.2
    let y := v.2.1 / v.2.2
    refine ⟨x, y, (Projectivization.mk_eq_mk_iff' ℝ _ _ hv (chartVector_ne_zero x y)).mpr ?_⟩
    refine ⟨v.2.2, ?_⟩
    apply Prod.ext
    · change v.2.2 * (v.1 / v.2.2) = v.1
      field_simp
    · apply Prod.ext
      · change v.2.2 * (v.2.1 / v.2.2) = v.2.1
        field_simp
      · change v.2.2 * 1 = v.2.2
        simp

private theorem finiteExample_ne_zero : ((2, -4, 2) : Space3) ≠ 0 := by
  intro h
  have hx := congrArg (fun v : Space3 => v.1) h
  norm_num at hx

private theorem infinityExample_ne_zero : ((2, -4, 0) : Space3) ≠ 0 := by
  intro h
  have hx := congrArg (fun v : Space3 => v.1) h
  norm_num at hx

/-- Math Workspace anchor: h-9d021971151e4b2c. The first point has representative `(1,-2,1)`. -/
theorem finite_example_normalizes :
    Projectivization.mk ℝ (2, -4, 2) finiteExample_ne_zero = chartPoint 1 (-2) := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨2, ?_⟩
  ext <;> norm_num [chartVector, smul_eq_mul]

/-- The legal point `[2:-4:0]` has no representative with third coordinate one. -/
theorem infinity_example_not_normalizable :
    ¬ ∃ x y : ℝ, Projectivization.mk ℝ (2, -4, 0) infinityExample_ne_zero = chartPoint x y := by
  rw [can_normalize_iff]
  simp

section JoinAndMeet

/-- The sum of the subspaces of two distinct projective points has dimension two. -/
theorem join_finrank {p q : Point} (hpq : p ≠ q) :
    Module.finrank ℝ (p.submodule ⊔ q.submodule : Submodule ℝ Space3) = 2 := by
  have hp := Submodule.isAtom_iff_finrank_eq_one.mpr p.finrank_submodule
  have hq := Submodule.isAtom_iff_finrank_eq_one.mpr q.finrank_submodule
  have hd := hp.disjoint_of_ne hq (fun he => hpq (Projectivization.submodule_injective he))
  have h := Submodule.finrank_sup_add_finrank_inf_eq p.submodule q.submodule
  rw [hd.eq_bot, finrank_bot, add_zero, p.finrank_submodule, q.finrank_submodule] at h
  exact h

/-- The projective join is the sum of the underlying one-dimensional subspaces. -/
def join (p q : Point) (hpq : p ≠ q) : Line := ⟨p.submodule ⊔ q.submodule, join_finrank hpq⟩

/-- Math Workspace anchor: h-eb2427736d440582. The line through distinct points is unique. -/
theorem unique_join {p q : Point} (hpq : p ≠ q) : ∃! L, OnLine p L ∧ OnLine q L := by
  refine ⟨join p q hpq, ⟨le_sup_left, le_sup_right⟩, ?_⟩
  intro L hL
  apply Subtype.ext
  change L.val = p.submodule ⊔ q.submodule
  exact (Submodule.eq_of_le_of_finrank_le (sup_le hL.1 hL.2)
    (by rw [L.property, join_finrank hpq])).symm

/-- Distinct projective lines span the full homogeneous coordinate space. -/
theorem line_sup_eq_top {L M : Line} (hLM : L ≠ M) : L.val ⊔ M.val = ⊤ := by
  have hnot : ¬ M.val ≤ L.val := by
    intro h
    apply hLM
    apply Subtype.ext
    exact (Submodule.eq_of_le_of_finrank_le h (by rw [L.property, M.property])).symm
  have hlt : L.val < L.val ⊔ M.val := by
    refine lt_of_le_of_ne le_sup_left (fun he => hnot ?_)
    have h : M.val ≤ L.val ⊔ M.val := le_sup_right
    rwa [← he] at h
  have hgt := Submodule.finrank_lt_finrank_of_lt hlt
  have hle := Submodule.finrank_le (L.val ⊔ M.val)
  rw [L.property] at hgt
  rw [homogeneous_finrank] at hle
  apply Submodule.eq_top_of_finrank_eq
  rw [homogeneous_finrank]
  omega

/-- The intersection of the subspaces of distinct projective lines is one-dimensional. -/
theorem meet_finrank {L M : Line} (hLM : L ≠ M) :
    Module.finrank ℝ (L.val ⊓ M.val : Submodule ℝ Space3) = 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq L.val M.val
  rw [line_sup_eq_top hLM, finrank_top, homogeneous_finrank, L.property, M.property] at h
  omega

/-- The projective meet is the point associated with the common one-dimensional subspace. -/
def meet (L M : Line) (hLM : L ≠ M) : Point := Projectivization.mk'' (L.val ⊓ M.val) (meet_finrank hLM)

/-- The subspace represented by the meet is the intersection of the two lines. -/
theorem meet_submodule (L M : Line) (hLM : L ≠ M) :
    (meet L M hLM).submodule = L.val ⊓ M.val := Projectivization.submodule_mk'' _ _

/-- The common point of two distinct projective lines exists and is unique. -/
theorem unique_meet {L M : Line} (hLM : L ≠ M) : ∃! p, OnLine p L ∧ OnLine p M := by
  refine ⟨meet L M hLM, ?_, ?_⟩
  · simp only [OnLine, meet_submodule]
    exact ⟨inf_le_left, inf_le_right⟩
  · intro p hp
    apply Projectivization.submodule_injective
    rw [meet_submodule]
    exact Submodule.eq_of_le_of_finrank_le (le_inf hp.1 hp.2)
      (by rw [meet_finrank hLM, p.finrank_submodule])

end JoinAndMeet

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveIncidence

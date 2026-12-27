import MathLibrary.Combinatorics.LatinSquares.AffineConstructions.SlopeSquares
import MathLibrary.Combinatorics.LatinSquares.AffineIncidence.FromArray

namespace MathLibrary.Combinatorics.LatinSquares.OrderThree

open AffineIncidence

/-- The nine points have their original row and column addresses. -/
abbrev Point := ZMod 3 × ZMod 3

/-- The left tags denote x and y, and the right tags denote the slopes 1 and 2. -/
abbrev Column := Sum Bool Bool

def slope_squares (b : Bool) : Point → ZMod 3 :=
  slope_square (if b then 2 else 1)

/-- The full array has columns x, y, L₁, and L₂. -/
def full_array : Point → Column → ZMod 3 :=
  array_of_squares slope_squares

/-- The columns of the full array have the indicated field formulas. -/
theorem full_array_column_values (p : Point) :
    full_array p (.inl false) = p.1 ∧
    full_array p (.inl true) = p.2 ∧
    full_array p (.inr false) = p.1 + p.2 ∧
    full_array p (.inr true) = 2 * p.1 + p.2 := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  change 1 * p.1 + p.2 = p.1 + p.2
  rw [one_mul]

/-- The two different nonzero slopes give the full strength-two array. -/
theorem full_array_is_orthogonal : IsOrthogonalArray full_array := by
  have hnonzero : ∀ b : Bool, (if b then (2 : ZMod 3) else 1) ≠ 0 := by decide
  have hdistinct : ∀ b c : Bool, b ≠ c →
      (if b then (2 : ZMod 3) else 1) ≠ (if c then 2 else 1) := by decide
  apply (array_of_squares_is_orthogonal_iff slope_squares).mpr
  refine ⟨fun b ↦ unit_slope_square_is_latin (isUnit_iff_ne_zero.mpr (hnonzero b)), ?_⟩
  intro b c hbc
  exact (slope_pair_equiv _ _ (hdistinct b c hbc)).bijective

/-- The retained columns are the two addresses and the slope-1 column. -/
def retained_column : Sum Bool Unit → Column
  | .inl b => .inl b
  | .inr () => .inr false

theorem retained_column_injective : Function.Injective retained_column := by
  unfold Function.Injective
  decide

/-- The actual array after dropping the slope-2 column. -/
def reduced_array (p : Point) (c : Sum Bool Unit) : ZMod 3 :=
  full_array p (retained_column c)

/-- Every pair of reduced columns is a pair of distinct full columns. -/
theorem reduced_array_is_orthogonal : IsOrthogonalArray reduced_array := by
  intro c d hcd
  exact full_array_is_orthogonal _ _ (fun h ↦ hcd (retained_column_injective h))

/-- The two indicated points agree only in the dropped column. Their reduced
profiles differ in every column, so no reduced line contains both points. -/
theorem reduced_array_source_points :
    let profile := fun p : Point ↦
      (reduced_array p (.inl false), reduced_array p (.inl true), reduced_array p (.inr ()))
    profile (0, 0) = (0, 0, 0) ∧ profile (1, 1) = (1, 1, 2) ∧
      (∀ ℓ ∈ array_lines reduced_array, ¬ (((0, 0) : Point) ∈ ℓ ∧ ((1, 1) : Point) ∈ ℓ)) ∧
      ((0, 0) : Point) ∈ array_line full_array (.inr true, 0) ∧
      ((1, 1) : Point) ∈ array_line full_array (.inr true, 0) := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨c, s⟩, rfl⟩ ⟨hp, hq⟩
    have hne : ∀ c : Sum Bool Unit, reduced_array (0, 0) c ≠ reduced_array (1, 1) c := by
      decide
    exact hne c (hp.trans hq.symm)
  · change full_array (0, 0) (.inr true) = 0
    decide
  · change full_array (1, 1) (.inr true) = 0
    decide

/-- The full and reduced arrays have respectively four and three columns. -/
theorem array_dimensions :
    Fintype.card Point = 9 ∧ Fintype.card Column = 4 ∧ Fintype.card (Sum Bool Unit) = 3 := by
  simp [Fintype.card_sum, Fintype.card_prod, ZMod.card]

/-- The saturated array gives an affine plane of order three. -/
theorem full_array_affine_plane : IsAffinePlaneOfOrder (array_lines full_array) 3 := by
  have hfull : Fintype.card Column = Fintype.card (ZMod 3) + 1 := by
    rw [array_dimensions.2.1, ZMod.card]
  simpa only [ZMod.card] using
    affine_plane_of_orthogonal_array full_array full_array_is_orthogonal (by simp [ZMod.card]) hfull

/-- The fiber L₂=1 in the full array. -/
def worked_line : Set Point := array_line full_array (.inr true, 1)

/-- The two original point profiles, including their common slope-2 value. -/
theorem worked_point_profiles :
    let profile := fun p : Point ↦
      (full_array p (.inl false), full_array p (.inl true),
        full_array p (.inr false), full_array p (.inr true))
    profile (0, 1) = (0, 1, 1, 1) ∧ profile (2, 0) = (2, 0, 2, 1) := by
  decide

/-- The actual points of the line L₂=1. -/
theorem worked_line_points : worked_line = {(0, 1), (1, 2), (2, 0)} := by
  have h : ∀ p : Point, full_array p (.inr true) = 1 ↔ p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 0) := by
    decide
  ext p
  simpa only [worked_line, array_line, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    using h p

/-- The line L₂=1 is the unique actual line through the two specified points. -/
theorem worked_line_unique :
    worked_line ∈ array_lines full_array ∧
      ((0, 1) : Point) ∈ worked_line ∧ ((2, 0) : Point) ∈ worked_line ∧
      ∀ ℓ ∈ array_lines full_array, ((0, 1) : Point) ∈ ℓ →
        ((2, 0) : Point) ∈ ℓ → ℓ = worked_line := by
  have hline : worked_line ∈ array_lines full_array := ⟨(.inr true, 1), rfl⟩
  have hp : ((0, 1) : Point) ∈ worked_line := by
    change full_array (0, 1) (.inr true) = 1
    decide
  have hq : ((2, 0) : Point) ∈ worked_line := by
    change full_array (2, 0) (.inr true) = 1
    decide
  have hpq : ((0, 1) : Point) ≠ (2, 0) := by decide
  refine ⟨hline, hp, hq, ?_⟩
  intro ℓ hℓ hpℓ hqℓ
  exact (full_array_affine_plane.pair_unique _ _ hpq).unique ⟨hℓ, hpℓ, hqℓ⟩ ⟨hline, hp, hq⟩

/-- Only the lines L₂=0 and L₂=2 are disjoint from the worked line. -/
theorem worked_line_disjoint_iff (label : Column × ZMod 3) :
    Disjoint worked_line (array_line full_array label) ↔
      label = (.inr true, 0) ∨ label = (.inr true, 2) := by
  rcases label with ⟨c, s⟩
  constructor
  · intro hdis
    have hc : (.inr true : Column) = c := by
      by_contra hne
      obtain ⟨r, hr, _⟩ := different_column_intersection full_array full_array_is_orthogonal
        (.inr true) c hne 1 s
      exact Set.disjoint_left.mp hdis hr.1 hr.2
    subst c
    have hs : s ≠ 1 := by
      rintro rfl
      have hp := worked_line_unique.2.1
      exact Set.disjoint_left.mp hdis hp hp
    have hcases : ∀ t : ZMod 3, t ≠ 1 → t = 0 ∨ t = 2 := by decide
    rcases hcases s hs with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · rw [h]
      exact same_column_disjoint full_array (.inr true) (by decide : (1 : ZMod 3) ≠ 0)
    · rw [h]
      exact same_column_disjoint full_array (.inr true) (by decide : (1 : ZMod 3) ≠ 2)

/-- There are twelve distinct actual lines and four actual lines through each point. -/
theorem full_array_line_counts (p : Point) :
    Nat.card (array_lines full_array) = 12 ∧
    Nat.card {ℓ : Set Point // ℓ ∈ array_lines full_array ∧ p ∈ ℓ} = 4 := by
  have hC : 2 ≤ Fintype.card Column := by rw [array_dimensions.2.1]; decide
  have hS : 2 ≤ Fintype.card (ZMod 3) := by rw [ZMod.card]; decide
  have hinj := array_line_injective full_array full_array_is_orthogonal hC hS
  have hcols : Nat.card Column = 4 := by rw [Nat.card_eq_fintype_card, array_dimensions.2.1]
  have hsymbols : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  constructor
  · let e : Column × ZMod 3 ≃ array_lines full_array :=
      Equiv.ofInjective (array_line full_array) hinj
    rw [← Nat.card_congr e, Nat.card_prod, hcols, hsymbols]
  · let f : Column → {ℓ : Set Point // ℓ ∈ array_lines full_array ∧ p ∈ ℓ} :=
      fun c ↦ ⟨array_line full_array (c, full_array p c), ⟨⟨(c, full_array p c), rfl⟩, rfl⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro c d h
        exact congrArg Prod.fst (hinj (congrArg Subtype.val h))
      · rintro ⟨_, ⟨⟨⟨c, s⟩, rfl⟩, hp⟩⟩
        refine ⟨c, Subtype.ext ?_⟩
        change array_line full_array (c, full_array p c) = array_line full_array (c, s)
        have he : full_array p c = s := hp
        rw [he]
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), hcols]

end MathLibrary.Combinatorics.LatinSquares.OrderThree

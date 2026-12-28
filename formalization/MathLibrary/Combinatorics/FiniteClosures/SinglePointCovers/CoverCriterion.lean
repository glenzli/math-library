import MathLibrary.Combinatorics.FiniteClosures.ExtremeGenerators.MinimalGenerators
import Mathlib.Order.Cover

/-! # Anti-exchange and single-point covers of closed sets -/

namespace MathLibrary.Combinatorics.FiniteClosures.SinglePointCovers

open ExtremeGenerators

variable {α : Type*} [DecidableEq α]

private theorem cover_extension (c : ClosureOperator (Finset α))
    {D C : c.Closeds} (cover : D ⋖ C) {x : α} (present : x ∈ C.1 \ D.1) :
    c (insert x D.1) = C.1 := by
  let E := c.toCloseds (insert x D.1)
  obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp present
  have left : D ≤ E := (Finset.subset_insert _ _).trans (c.le_closure _)
  have right : E ≤ C := c.closure_min (Finset.insert_subset_iff.mpr ⟨inside, cover.le⟩) C.2
  rcases (covBy_iff_lt_and_eq_or_eq.mp cover).2 E left right with same | reaches
  · exact (outside (congrArg Subtype.val same ▸ c.le_closure _ (Finset.mem_insert_self _ _))).elim
  · exact congrArg Subtype.val reaches

/-- In an anti-exchange closure, every cover of closed sets adds exactly one point. -/
theorem cover_sdiff_card_one (c : ClosureOperator (Finset α)) (exchange : AntiExchange c)
    {D C : c.Closeds} (cover : D ⋖ C) : (C.1 \ D.1).card = 1 := by
  have leftProper : D.1 ⊂ C.1 := cover.lt
  obtain ⟨x, inC, outside⟩ := Finset.not_subset.mp leftProper.2
  have present : x ∈ C.1 \ D.1 := Finset.mem_sdiff.mpr ⟨inC, outside⟩
  apply Finset.card_eq_one.mpr
  refine ⟨x, Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr present)⟩
  intro y member
  apply Finset.mem_singleton.mpr
  by_contra different
  obtain ⟨yinC, yout⟩ := Finset.mem_sdiff.mp member
  have yFromX := (cover_extension c cover present).symm ▸ yinC
  have xFromY := (cover_extension c cover member).symm ▸ inC
  exact exchange D.1 D.2 y x different yout outside yFromX xFromY

private theorem exists_cover_below (c : ClosureOperator (Finset α))
    {B C : c.Closeds} (proper : B < C) : ∃ D : c.Closeds, B ≤ D ∧ D ⋖ C := by
  classical
  let candidates := C.1.powerset.filter (fun D => c.IsClosed D ∧ B.1 ⊆ D ∧ D ≠ C.1)
  have nonempty : candidates.Nonempty :=
    ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr proper.le, B.2,
      fun _ h => h, fun same => proper.ne (Subtype.ext same)⟩⟩
  obtain ⟨S, member, largest⟩ := Finset.exists_max_image candidates Finset.card nonempty
  obtain ⟨inPower, closed, above, different⟩ := Finset.mem_filter.mp member
  have below := Finset.mem_powerset.mp inPower
  let D : c.Closeds := ⟨S, closed⟩
  have strict : D < C := Finset.ssubset_iff_subset_ne.mpr ⟨below, different⟩
  refine ⟨D, above, (covBy_iff_lt_and_eq_or_eq).mpr ⟨strict, ?_⟩⟩
  intro E lower upper
  by_cases equal : E = C
  · exact Or.inr equal
  · have belongs : E.1 ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr upper, E.2, above.trans lower, fun same => equal (Subtype.ext same)⟩
    exact Or.inl (Subtype.ext (Finset.eq_of_subset_of_card_le lower (largest _ belongs)).symm)

/-- Conversely, single-point covers forbid two distinct points from generating each other. -/
theorem antiExchange_of_cover_sdiff_card_one (c : ClosureOperator (Finset α))
    (singles : ∀ {D C : c.Closeds}, D ⋖ C → (C.1 \ D.1).card = 1) : AntiExchange c := by
  intro S closed x y different xOut yOut xFromY yFromX
  let B : c.Closeds := ⟨S, closed⟩
  let C := c.toCloseds (insert x S)
  have genX : x ∈ C.1 := c.le_closure _ (Finset.mem_insert_self _ _)
  have both : c (insert y S) = C.1 := by
    apply Finset.Subset.antisymm
    · exact c.closure_min (Finset.insert_subset_iff.mpr
        ⟨yFromX, (Finset.subset_insert _ _).trans (c.le_closure _)⟩) C.2
    · exact c.closure_min (Finset.insert_subset_iff.mpr
        ⟨xFromY, (Finset.subset_insert _ _).trans (c.le_closure _)⟩) (c.isClosed_closure _)
  have strict : B < C := Finset.ssubset_iff_subset_ne.mpr
    ⟨(Finset.subset_insert _ _).trans (c.le_closure _), fun equal => by
      apply xOut
      change x ∈ B.1
      rw [equal]
      exact genX⟩
  obtain ⟨D, above, cover⟩ := exists_cover_below c strict
  have notX : x ∉ D.1 := fun member => cover.lt.not_ge
    (c.closure_min (Finset.insert_subset_iff.mpr ⟨member, above⟩) D.2)
  have notY : y ∉ D.1 := by
    intro member
    have reaches := c.closure_min (Finset.insert_subset_iff.mpr ⟨member, above⟩) D.2
    rw [both] at reaches
    exact cover.lt.not_ge reaches
  obtain ⟨point, one⟩ := Finset.card_eq_one.mp (singles cover)
  have ax : x ∈ C.1 \ D.1 := Finset.mem_sdiff.mpr ⟨genX, notX⟩
  have ay : y ∈ C.1 \ D.1 := Finset.mem_sdiff.mpr ⟨yFromX, notY⟩
  rw [one, Finset.mem_singleton] at ax ay
  exact different (ax.trans ay.symm)

theorem antiExchange_iff_cover_sdiff_card_one (c : ClosureOperator (Finset α)) :
    AntiExchange c ↔ ∀ {D C : c.Closeds}, D ⋖ C → (C.1 \ D.1).card = 1 :=
  ⟨fun exchange _ _ cover => cover_sdiff_card_one c exchange cover,
    antiExchange_of_cover_sdiff_card_one c⟩

end MathLibrary.Combinatorics.FiniteClosures.SinglePointCovers

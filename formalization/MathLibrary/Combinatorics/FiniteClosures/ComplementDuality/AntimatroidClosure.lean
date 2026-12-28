import MathLibrary.Combinatorics.FiniteClosures.FeasibleGrowth.AccessibleFamilies
import MathLibrary.Combinatorics.FiniteClosures.SinglePointCovers.CoverCriterion
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Atoms.Finite

/-! # Complement duality for antimatroids and anti-exchange closures -/

namespace MathLibrary.Combinatorics.FiniteClosures.ComplementDuality

open ExtremeGenerators FeasibleGrowth SinglePointCovers

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The feasible sets obtained as complements of closed sets. -/
noncomputable def feasibleComplements (c : ClosureOperator (Finset α)) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter (fun A => c.IsClosed Aᶜ)

theorem mem_feasibleComplements (c : ClosureOperator (Finset α)) (A : Finset α) :
    A ∈ feasibleComplements c ↔ c.IsClosed Aᶜ := by
  classical
  simp [feasibleComplements]

theorem complements_antimatroid (c : ClosureOperator (Finset α))
    (normalized : c.IsClosed ∅) (exchange : AntiExchange c) : IsAntimatroid (feasibleComplements c) := by
  classical
  refine ⟨(mem_feasibleComplements c ∅).mpr ?_, (mem_feasibleComplements c _).mpr ?_, ?_, ?_⟩
  · simpa using c.isClosed_top
  · simpa using normalized
  · intro A B hA hB
    have closedA := (mem_feasibleComplements c A).mp hA
    have closedB := (mem_feasibleComplements c B).mp hB
    rw [mem_feasibleComplements, Finset.compl_union]
    apply c.isClosed_iff.mpr
    refine Finset.Subset.antisymm ?_ (c.le_closure _)
    exact Finset.subset_inter (c.closure_min Finset.inter_subset_left closedA)
      (c.closure_min Finset.inter_subset_right closedB)
  · intro A member nonempty
    let C : c.Closeds := ⟨Aᶜ, (mem_feasibleComplements c A).mp member⟩
    let M : c.Closeds := ⟨Finset.univ, c.isClosed_top⟩
    obtain ⟨a, ha⟩ := nonempty
    have missing : a ∉ C.1 := by simpa [C] using ha
    have strict : C < M := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun equal =>
      missing (equal.symm ▸ Finset.mem_univ a)⟩
    letI : Fintype c.Closeds := Fintype.ofFinite _
    letI : LocallyFiniteOrder c.Closeds := Fintype.toLocallyFiniteOrder
    obtain ⟨D, cover, _⟩ := exists_covBy_le_of_lt strict
    obtain ⟨x, difference⟩ := Finset.card_eq_one.mp (cover_sdiff_card_one c exchange cover)
    have isolated : x ∈ D.1 \ C.1 := difference.symm ▸ Finset.mem_singleton_self _
    have inA : x ∈ A := by simpa [C] using (Finset.mem_sdiff.mp isolated).2
    have adds : insert x C.1 = D.1 := by
      refine Finset.Subset.antisymm (Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_sdiff.mp isolated).1, cover.le⟩) ?_
      intro y inside
      by_cases inC : y ∈ C.1
      · exact Finset.mem_insert_of_mem inC
      · have extra := Finset.mem_sdiff.mpr ⟨inside, inC⟩
        rw [difference, Finset.mem_singleton] at extra
        exact Finset.mem_insert.mpr (Or.inl extra)
    refine ⟨x, inA, (mem_feasibleComplements c _).mpr ?_⟩
    rw [Finset.compl_erase, ← show C.1 = Aᶜ from rfl, adds]
    exact D.2

/-- The union of the feasible subsets of a set. -/
def largestFeasibleWithin (F : Finset (Finset α)) (A : Finset α) : Finset α :=
  (F.filter (· ⊆ A)).sup id

private theorem union_mem_of_subfamily {F T : Finset (Finset α)} (h : IsAntimatroid F)
    (inside : T ⊆ F) : T.sup id ∈ F := by
  induction T using Finset.induction_on with
  | empty => simpa using h.empty_mem
  | insert A T fresh ih =>
    rw [Finset.sup_insert]
    exact h.union_mem (inside (Finset.mem_insert_self _ _))
      (ih (fun _ member => inside (Finset.mem_insert_of_mem member)))

theorem largestFeasibleWithin_mem {F : Finset (Finset α)} (h : IsAntimatroid F) (A : Finset α) :
    largestFeasibleWithin F A ∈ F := union_mem_of_subfamily h (Finset.filter_subset _ _)

omit [Fintype α] in
theorem largestFeasibleWithin_le (F : Finset (Finset α)) (A : Finset α) :
    largestFeasibleWithin F A ⊆ A := by
  change ((F.filter (· ⊆ A)).sup id) ≤ A
  exact Finset.sup_le_iff.mpr (fun _ member => (Finset.mem_filter.mp member).2)

omit [Fintype α] in
theorem le_largestFeasibleWithin {F : Finset (Finset α)} {A B : Finset α}
    (member : B ∈ F) (contained : B ⊆ A) : B ⊆ largestFeasibleWithin F A :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨member, contained⟩)

/-- Complementing the largest feasible set in the complement gives the least closed superset. -/
def closureFromFeasible {F : Finset (Finset α)} (h : IsAntimatroid F) : ClosureOperator (Finset α) := by
  refine ClosureOperator.ofPred (fun A => (largestFeasibleWithin F Aᶜ)ᶜ) (fun A => Aᶜ ∈ F) ?_ ?_ ?_
  · intro A
    simpa using Finset.compl_subset_compl.mpr (largestFeasibleWithin_le F Aᶜ)
  · intro A
    simpa using largestFeasibleWithin_mem h Aᶜ
  · intro A B contained closed
    have smaller : Bᶜ ⊆ Aᶜ := Finset.compl_subset_compl.mpr contained
    exact (show (largestFeasibleWithin F Aᶜ)ᶜ ⊆ B by
      simpa using Finset.compl_subset_compl.mpr (le_largestFeasibleWithin closed smaller))

theorem closed_from_feasible_iff {F : Finset (Finset α)} (h : IsAntimatroid F) (A : Finset α) :
    (closureFromFeasible h).IsClosed A ↔ Aᶜ ∈ F := Iff.rfl

theorem closureFromFeasible_normalized {F : Finset (Finset α)} (h : IsAntimatroid F) :
    (closureFromFeasible h).IsClosed ∅ := by
  rw [closed_from_feasible_iff]
  simpa using h.univ_mem

/-- Membership in the closure is membership in every closed superset. -/
theorem mem_closureFromFeasible_iff {F : Finset (Finset α)} (h : IsAntimatroid F)
    (A : Finset α) (x : α) : x ∈ closureFromFeasible h A ↔
      ∀ B, A ⊆ B → Bᶜ ∈ F → x ∈ B := by
  let c := closureFromFeasible h
  constructor
  · intro member B contains closed
    exact c.closure_min contains ((closed_from_feasible_iff h B).mpr closed) member
  · intro every
    exact every (c A) (c.le_closure A) ((closed_from_feasible_iff h _).mp (c.isClosed_closure A))

theorem closureFromFeasible_antiExchange {F : Finset (Finset α)} (h : IsAntimatroid F) :
    AntiExchange (closureFromFeasible h) := by
  apply antiExchange_of_cover_sdiff_card_one
  intro C D cover
  have reverse : D.1ᶜ ⊂ C.1ᶜ := ⟨Finset.compl_subset_compl.mpr cover.le,
    fun inside => cover.lt.not_ge (by simpa using Finset.compl_subset_compl.mpr inside)⟩
  obtain ⟨x, inCcompl, outDcompl, feasible⟩ := feasible_augmentation h
    ((closed_from_feasible_iff h _).mp D.2) ((closed_from_feasible_iff h _).mp C.2) reverse
  have closed : (closureFromFeasible h).IsClosed (D.1.erase x) :=
    (closed_from_feasible_iff h _).mpr (by simpa [Finset.compl_erase] using feasible)
  let E : (closureFromFeasible h).Closeds := ⟨D.1.erase x, closed⟩
  have above : C ≤ E := by
    change C.1 ⊆ D.1.erase x
    intro y member
    exact Finset.mem_erase.mpr ⟨fun equal => (Finset.mem_compl.mp inCcompl) (equal ▸ member),
      cover.le member⟩
  have inD : x ∈ D.1 := by simpa using outDcompl
  have differs : E ≠ D := by
    intro equal
    apply Finset.notMem_erase x D.1
    change x ∈ E.1
    rwa [equal]
  have lower := ((covBy_iff_lt_and_eq_or_eq.mp cover).2 E above (Finset.erase_subset _ _)).resolve_right differs
  rw [← congrArg Subtype.val lower]
  change (D.1 \ D.1.erase x).card = 1
  rw [Finset.sdiff_erase_self inD, Finset.card_singleton]

theorem feasible_roundtrip {F : Finset (Finset α)} (h : IsAntimatroid F) :
    feasibleComplements (closureFromFeasible h) = F := by
  ext A
  rw [mem_feasibleComplements, closed_from_feasible_iff]
  simp

theorem closure_roundtrip (c : ClosureOperator (Finset α))
    (normalized : c.IsClosed ∅) (exchange : AntiExchange c) :
    closureFromFeasible (complements_antimatroid c normalized exchange) = c := by
  let h := complements_antimatroid c normalized exchange
  have closed (A : Finset α) : (closureFromFeasible h).IsClosed A ↔ c.IsClosed A := by
    rw [closed_from_feasible_iff, mem_feasibleComplements]
    simp
  apply ClosureOperator.ext
  intro A
  change closureFromFeasible h A = c A
  exact Finset.Subset.antisymm
    ((closureFromFeasible h).closure_min (c.le_closure A) ((closed _).mpr (c.isClosed_closure A)))
    (c.closure_min ((closureFromFeasible h).le_closure A)
      ((closed _).mp ((closureFromFeasible h).isClosed_closure A)))

end MathLibrary.Combinatorics.FiniteClosures.ComplementDuality

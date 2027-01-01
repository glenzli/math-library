import MathLibrary.AnalyticCombinatorics.FiniteMappingCycleForest
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fintype.BigOperators

namespace MathLibrary.AnalyticCombinatorics
open Function Finset

/-- The actual cyclic vertices of a finite endofunction, using the factorial
common period test (positive even for the empty label set). Math Workspace anchor: h-b6259b3d1f443cde -/
def mappingCyclicPoints (n : ℕ) (f : Fin n → Fin n) : Finset (Fin n) :=
  univ.filter (fun x => f^[n.factorial] x=x)

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingCyclicPoints_mem (n : ℕ) (f : Fin n → Fin n) (x : Fin n) :
    x∈mappingCyclicPoints n f ↔ x∈periodicPts f := by
  simp only [mappingCyclicPoints,mem_filter,mem_univ,true_and]
  rw [Function.mem_periodicPts_iff_isPeriodicPt_factorial_card,Fintype.card_fin]
  rfl

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
def mappingCyclicCount (n : ℕ) (f : Fin n → Fin n) : ℕ :=
  (mappingCyclicPoints n f).card

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingCyclicCount_le (n : ℕ) (f : Fin n → Fin n) :
    mappingCyclicCount n f ≤ n := by
  unfold mappingCyclicCount
  simpa using card_le_univ (mappingCyclicPoints n f)

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingCyclicCount_pos (n : ℕ) (hn : 0<n) (f : Fin n → Fin n) :
    0 < mappingCyclicCount n f := by
  let x : Fin n := ⟨0,hn⟩
  exact card_pos.mpr ⟨mappingRoot f x,
    (mappingCyclicPoints_mem n f _).2 (mappingRoot_periodic f x)⟩

/-- Count the actual finite set of maps with exactly m cyclic vertices. Math Workspace anchor: h-b6259b3d1f443cde -/
def mappingCyclicEventCount (n m : ℕ) : ℕ :=
  Fintype.card {f : Fin n → Fin n // mappingCyclicCount n f=m}

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingSampleSpace_card (n : ℕ) :
    Fintype.card (Fin n → Fin n)=n^n := by
  rw [Fintype.card_fun,Fintype.card_fin]

/-- The actual uniform PMF on the entire finite endofunction sample space. Math Workspace anchor: h-b6259b3d1f443cde -/
noncomputable def mappingUniformPMF (n : ℕ) : PMF (Fin n → Fin n) := by
  letI : Nonempty (Fin n → Fin n) := ⟨id⟩
  exact PMF.uniformOfFintype _

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
noncomputable def mappingCyclicProbability (n m : ℕ) : ℝ :=
  ((mappingUniformPMF n).toOuterMeasure {f | mappingCyclicCount n f=m}).toReal

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingCyclicProbability_card (n m : ℕ) :
    mappingCyclicProbability n m=(mappingCyclicEventCount n m:ℝ)/(n:ℝ)^n := by
  letI : Nonempty (Fin n → Fin n) := ⟨id⟩
  rw [mappingCyclicProbability,mappingUniformPMF,PMF.toOuterMeasure_uniformOfFintype_apply,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    mappingSampleSpace_card,Nat.cast_pow]
  rfl

/-- A two-label function specified by the images of labels 0 and 1 (these
are the textbook labels 1 and 2, respectively). Math Workspace anchor: h-b6259b3d1f443cde -/
def mappingTwo (a b : Fin 2) : Fin 2 → Fin 2 :=
  fun x => if x=0 then a else b

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_zero (a b : Fin 2) : mappingTwo a b 0=a := by simp [mappingTwo]

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_one (a b : Fin 2) : mappingTwo a b 1=b := by simp [mappingTwo]

/-- No possible function is omitted or counted twice: this is a true
bijection with the pairs of images of both labels. Math Workspace anchor: h-b6259b3d1f443cde -/
def mappingTwoEquiv : (Fin 2 → Fin 2) ≃ (Fin 2 × Fin 2) where
  toFun f := (f 0,f 1)
  invFun p := mappingTwo p.1 p.2
  left_inv f := by
    funext x
    fin_cases x
    · exact mappingTwo_zero (f 0) (f 1)
    · exact mappingTwo_one (f 0) (f 1)
  right_inv p := Prod.ext (mappingTwo_zero p.1 p.2) (mappingTwo_one p.1 p.2)

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_exhaustive (f : Fin 2 → Fin 2) :
    f=mappingTwo 0 0 ∨ f=mappingTwo 0 1 ∨ f=mappingTwo 1 0 ∨ f=mappingTwo 1 1 := by
  have h : mappingTwo (f 0) (f 1)=f := mappingTwoEquiv.left_inv f
  have hc : ∀ a b : Fin 2, mappingTwo a b=mappingTwo 0 0 ∨
      mappingTwo a b=mappingTwo 0 1 ∨ mappingTwo a b=mappingTwo 1 0 ∨
      mappingTwo a b=mappingTwo 1 1 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp
  exact h ▸ hc (f 0) (f 1)

/-- Direct, actual cyclic vertices of all four possibilities: the two
constant maps have a single loop, identity has two loops, and the swap
has both vertices on a length-two directed cycle. Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_cyclic_sets :
    mappingCyclicPoints 2 (mappingTwo 0 0) = {0} ∧
    mappingCyclicPoints 2 (mappingTwo 0 1) = univ ∧
    mappingCyclicPoints 2 (mappingTwo 1 0) = univ ∧
    mappingCyclicPoints 2 (mappingTwo 1 1) = {1} := by decide

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_directed_structure :
    mappingTwo 0 0 0 = 0 ∧ mappingTwo 0 0 1 = 0 ∧
    mappingTwo 0 1 0 = 0 ∧ mappingTwo 0 1 1 = 1 ∧
    mappingTwo 1 0 0 = 1 ∧ mappingTwo 1 0 1 = 0 ∧
    mappingTwo 1 1 0 = 1 ∧ mappingTwo 1 1 1 = 1 := by decide

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_cyclic_counts :
    mappingCyclicCount 2 (mappingTwo 0 0)=1 ∧
    mappingCyclicCount 2 (mappingTwo 0 1)=2 ∧
    mappingCyclicCount 2 (mappingTwo 1 0)=2 ∧
    mappingCyclicCount 2 (mappingTwo 1 1)=1 := by decide

/-- Direct exact count on the actual finite-function subtype, using kernel
decidable evaluation of the finite sample space. Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_event_counts :
    mappingCyclicEventCount 2 1=2 ∧ mappingCyclicEventCount 2 2=2 := by decide

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_total : Fintype.card (Fin 2 → Fin 2)=4 := by
  rw [mappingSampleSpace_card]
  norm_num

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_probability :
    mappingCyclicProbability 2 1=1/2 ∧ mappingCyclicProbability 2 2=1/2 := by
  rw [mappingCyclicProbability_card,mappingCyclicProbability_card,
    mappingTwo_event_counts.1,mappingTwo_event_counts.2]
  norm_num

/-- Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_probability_other (m : ℕ) (hm₁ : m≠1) (hm₂ : m≠2) :
    mappingCyclicProbability 2 m=0 := by
  have hnone : IsEmpty {f : Fin 2 → Fin 2 // mappingCyclicCount 2 f=m} := by
    refine ⟨fun f=>?_⟩
    have hp:=mappingCyclicCount_pos 2 (by decide) f.val
    have hl:=mappingCyclicCount_le 2 f.val
    have he : mappingCyclicCount 2 f.val=m := f.property
    omega
  letI := hnone
  rw [mappingCyclicProbability_card,mappingCyclicEventCount,Fintype.card_of_isEmpty]
  simp

/-- Check (32.2) at n=2 directly, without assuming its unformalized
general-n counting theorem. Math Workspace anchor: h-b6259b3d1f443cde -/
theorem mappingTwo_formula_comparison :
    mappingCyclicProbability 2 1 =
      ((1:ℝ)/2)*((Nat.descFactorial 2 1:ℝ)/2^1) ∧
    mappingCyclicProbability 2 2 =
      ((2:ℝ)/2)*((Nat.descFactorial 2 2:ℝ)/2^2) := by
  rw [mappingTwo_probability.1,mappingTwo_probability.2]
  norm_num [Nat.descFactorial]

end MathLibrary.AnalyticCombinatorics

import MathLibrary.Topology.PersistenceStability.BottleneckDistance
import MathLibrary.Topology.PersistenceStability.CommonOrderBarcodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform interval translation and the bottleneck distance
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.PersistenceStability

private theorem shifted_endpoint_lt_iff (b δ : ℝ) (d : WithTop ℝ) :
    ((b + δ : ℝ) : WithTop ℝ) < d.map (fun t => t + δ) ↔ (b : WithTop ℝ) < d := by
  cases d using WithTop.recTopCoe <;> simp

namespace Interval

/-- Translate the birth and every finite death, while keeping infinite death. -/
def shift (δ : ℝ) (I : Interval) : Interval where
  birth := I.birth + δ
  death := I.death.map (fun d => d + δ)
  nonempty := (shifted_endpoint_lt_iff I.birth δ I.death).mpr I.nonempty

@[simp] theorem shift_birth (δ : ℝ) (I : Interval) : (I.shift δ).birth = I.birth + δ :=
  rfl

@[simp] theorem shift_death (δ : ℝ) (I : Interval) :
    (I.shift δ).death = I.death.map (fun d => d + δ) :=
  rfl

@[simp] theorem shift_death_top_iff (δ : ℝ) (I : Interval) :
    (I.shift δ).death = ⊤ ↔ I.death = ⊤ := by
  cases h : I.death using WithTop.recTopCoe <;> simp [shift_death, h]

/-- Pairing a bar with its translate costs the absolute shift. -/
theorem pairCost_shift_self (δ : ℝ) (I : Interval) :
    I.pairCost (I.shift δ) = ((|δ| : ℝ) : WithTop ℝ) := by
  have birth_diff : I.birth - (I.birth + δ) = -δ := by ring
  cases h : I.death using WithTop.recTopCoe with
  | top => simp [pairCost, h, birth_diff]
  | coe d =>
      have death_diff : d - (d + δ) = -δ := by ring
      simp [pairCost, h, birth_diff, death_diff, -WithTop.coe_add]

end Interval

variable {ι κ : Type*}

/-- Translate every bar in a family without changing its label. -/
def shift_barcode (A : ι → Interval) (δ : ℝ) : ι → Interval :=
  fun i => (A i).shift δ

private theorem shift_hasMatching_of_equiv (A : ι → Interval) (B : κ → Interval) (e : ι ≃ κ)
    (δ : ℝ) (nonnegative : 0 ≤ δ) (preserves : ∀ i, B (e i) = (A i).shift δ) :
    HasMatching A B δ := by
  let M : PartialMatching ι κ :=
    { pairs := fun i j => e i = j
      left_unique := by
        intro _ _ _ h h'
        exact e.injective (h.trans h'.symm)
      right_unique := by
        intro _ _ _ h h'
        exact h.symm.trans h' }
  refine ⟨M, ⟨nonnegative, ?_, ?_, ?_⟩⟩
  · intro i j paired
    change e i = j at paired
    rw [← paired, preserves i, Interval.pairCost_shift_self, abs_of_nonneg nonnegative]
  · intro i absent
    exact (absent ⟨e i, rfl⟩).elim
  · intro j absent
    exact (absent ⟨e.symm j, e.apply_symm_apply j⟩).elim

/-- Matching a family to its translate by equal labels fits the shift budget.

Math Workspace anchor: h-a653e7952477513e -/
theorem shift_barcode_hasMatching (A : ι → Interval) (δ : ℝ) (nonnegative : 0 ≤ δ) :
    HasMatching A (shift_barcode A δ) δ :=
  shift_hasMatching_of_equiv A (shift_barcode A δ) (Equiv.refl ι) δ nonnegative (fun _ => rfl)

/-- The actual bottleneck distance is at most the nonnegative shift. -/
theorem bottleneck_shift_barcode_le [Fintype ι] (A : ι → Interval) (δ : ℝ)
    (nonnegative : 0 ≤ δ) : bottleneck A (shift_barcode A δ) ≤ (δ : WithTop ℝ) :=
  (bottleneck_le_iff _ _ δ).mpr (shift_barcode_hasMatching A δ nonnegative)

private theorem shift_budget_lower_of_infinite [Fintype ι]
    (A : ι → Interval) (B : κ → Interval) (e : ι ≃ κ) {δ ε : ℝ}
    (preserves : ∀ i, B (e i) = (A i).shift δ) (infinite : ∃ i, (A i).death = ⊤)
    (matching : HasMatching A B ε) : δ ≤ ε := by
  classical
  let labels := Finset.univ.filter (fun i => (A i).death = ⊤)
  obtain ⟨witness, death⟩ := infinite
  have exists_label : labels.Nonempty := ⟨witness, by simp [labels, death]⟩
  obtain ⟨earliest, mem_labels, earliest_birth⟩ :=
    labels.exists_min_image (fun i => (A i).birth) exists_label
  have first_infinite : (A earliest).death = ⊤ := (Finset.mem_filter.mp mem_labels).2
  obtain ⟨M, budget⟩ := matching
  obtain ⟨j, paired, partner_infinite⟩ := budget.match_infinite_left earliest first_infinite
  let original := e.symm j
  have partner_shift : B j = (A original).shift δ :=
    (congrArg B (e.apply_symm_apply j)).symm.trans (preserves original)
  have original_infinite : (A original).death = ⊤ := by
    apply (Interval.shift_death_top_iff δ (A original)).mp
    rw [← partner_shift]
    exact partner_infinite
  have birth_order := earliest_birth original (by simp [labels, original_infinite])
  have partner_birth : (B j).birth = (A original).birth + δ :=
    congrArg Interval.birth partner_shift
  have cost := budget.matched paired
  have distance : |(A earliest).birth - ((A original).birth + δ)| ≤ ε := by
    simpa [Interval.pairCost, first_infinite, partner_infinite, partner_birth] using cost
  linarith [(abs_le.mp distance).1]

private theorem bottleneck_eq_of_reindexed_shift_of_infinite [Fintype ι] [Fintype κ]
    (A : ι → Interval) (B : κ → Interval) (e : ι ≃ κ) (δ : ℝ) (nonnegative : 0 ≤ δ)
    (preserves : ∀ i, B (e i) = (A i).shift δ) (infinite : ∃ i, (A i).death = ⊤) :
    bottleneck A B = (δ : WithTop ℝ) := by
  apply le_antisymm
  · exact (bottleneck_le_iff A B δ).mpr (shift_hasMatching_of_equiv A B e δ nonnegative preserves)
  · cases h : bottleneck A B using WithTop.recTopCoe with
    | top => exact le_top
    | coe ε =>
        exact WithTop.coe_le_coe.mpr (shift_budget_lower_of_infinite A B e preserves infinite
          ((bottleneck_le_iff A B ε).mp h.le))

/-- If one or more bars have infinite death, the earliest infinite birth forces the full shift
as the bottleneck cost.

Math Workspace anchor: h-a653e7952477513e -/
theorem bottleneck_shift_barcode_eq_of_infinite [Fintype ι] (A : ι → Interval)
    (δ : ℝ) (nonnegative : 0 ≤ δ) (infinite : ∃ i, (A i).death = ⊤) :
    bottleneck A (shift_barcode A δ) = (δ : WithTop ℝ) :=
  bottleneck_eq_of_reindexed_shift_of_infinite A (shift_barcode A δ) (Equiv.refl ι) δ nonnegative
    (fun _ => rfl) infinite


section OrderedReduction

open MathLibrary.Topology.Persistence (LeadingAt)
open MathLibrary.Topology.Persistence.BoundaryIntervals
open MathLibrary.Topology.Persistence.Stability

variable {F : Type*} [Field F] {n : ℕ} {C : FilteredBoundary F n}
variable (output : C.Reduction) (f : Fin n → ℝ) (k : ℕ) (δ : ℝ)

/-- The birth in a fixed reduction moves by the uniform grade shift.

Math Workspace anchor: h-a653e7952477513e -/
theorem realBirth_add_shift (i : output.Births k) :
    realBirth output (fun j => f j + δ) k i = realBirth output f k i + δ :=
  rfl

/-- The fixed pivot gives the translated death, and the unpaired death remains infinite.

Math Workspace anchor: h-a653e7952477513e -/
theorem realDeath_add_shift (i : output.Births k) :
    realDeath output (fun j => f j + δ) k i =
      (realDeath output f k i).map (fun d => d + δ) := by
  classical
  by_cases paired : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val
  · simp only [realDeath, dif_pos paired, WithTop.map_coe]
  · simp only [realDeath, dif_neg paired, WithTop.map_top]

private theorem realBarcode_shift_nonempty_iff (i : output.Births k) :
    (realBirth output (fun j => f j + δ) k i : WithTop ℝ) <
      realDeath output (fun j => f j + δ) k i ↔
    (realBirth output f k i : WithTop ℝ) < realDeath output f k i := by
  rw [realBirth_add_shift, realDeath_add_shift]
  exact shifted_endpoint_lt_iff _ _ _

/-- The same zero-column label survives before and after a uniform grade shift.

Math Workspace anchor: h-a653e7952477513e -/
def realBarcode_shift_equiv :
    NonemptyLabels (realBirth output f k) (realDeath output f k) ≃
      NonemptyLabels (realBirth output (fun j => f j + δ) k)
        (realDeath output (fun j => f j + δ) k) where
  toFun i := ⟨i.val, (realBarcode_shift_nonempty_iff output f k δ i.val).mpr i.property⟩
  invFun i := ⟨i.val, (realBarcode_shift_nonempty_iff output f k δ i.val).mp i.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem interval_eq_of_endpoints {I J : Interval} (birth_eq : I.birth = J.birth)
    (death_eq : I.death = J.death) : I = J := by
  cases I
  cases J
  cases birth_eq
  cases death_eq
  rfl

/-- On the common surviving labels, changing the grades translates the actual intervals. -/
theorem realBarcode_add_shift_interval (i : NonemptyLabels (realBirth output f k) (realDeath output f k)) :
    realBarcode output (fun j => f j + δ) k (realBarcode_shift_equiv output f k δ i) =
      (realBarcode output f k i).shift δ :=
  interval_eq_of_endpoints (realBirth_add_shift output f k δ i.val)
    (realDeath_add_shift output f k δ i.val)

/-- The actual barcodes of a chosen reduction before and after translation are within the shift budget. -/
theorem realBarcode_add_shift_bottleneck_le (nonnegative : 0 ≤ δ) :
    bottleneck (realBarcode output f k) (realBarcode output (fun j => f j + δ) k) ≤
      (δ : WithTop ℝ) :=
  (bottleneck_le_iff _ _ δ).mpr (shift_hasMatching_of_equiv _ _
    (realBarcode_shift_equiv output f k δ) δ nonnegative (realBarcode_add_shift_interval output f k δ))

/-- An infinite raw death in the fixed reduction makes the shift bound sharp for its real barcodes.

Math Workspace anchor: h-a653e7952477513e -/
theorem realBarcode_add_shift_bottleneck_eq_of_infinite (nonnegative : 0 ≤ δ)
    (infinite : ∃ i : output.Births k, realDeath output f k i = ⊤) :
    bottleneck (realBarcode output f k) (realBarcode output (fun j => f j + δ) k) =
      (δ : WithTop ℝ) := by
  obtain ⟨i, death⟩ := infinite
  have live : (realBirth output f k i : WithTop ℝ) < realDeath output f k i := by
    rw [death]
    exact WithTop.coe_lt_top _
  exact bottleneck_eq_of_reindexed_shift_of_infinite _ _ (realBarcode_shift_equiv output f k δ)
    δ nonnegative (realBarcode_add_shift_interval output f k δ) ⟨⟨i, live⟩, death⟩

end OrderedReduction

end MathLibrary.Topology.PersistenceStability

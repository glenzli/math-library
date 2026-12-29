import MathLibrary.GeometricMeasureTheory.DyadicCapacity.FinitePartitionMass
import Mathlib.MeasureTheory.Measure.Dirac

namespace MathLibrary.GeometricMeasureTheory.FinitePartition

open MeasureTheory Set
open scoped BigOperators ENNReal

variable {I : Type} {L X : Type*} [Fintype I] [MeasurableSpace X]

/-- A finite feasible table of masses on disjoint Borel cells is realized
by a measure on the original set. At an occupied leaf, put its mass at
one point of the set in that leaf.

Math Workspace anchor: h-4d74a853257db385
-/
theorem exists_measure_of_feasibleMass (T : FinitePartition I L X)
    (hMeas : ∀ q, MeasurableSet (T.cell q)) (E : Set X) (n : ℕ) (q : L)
    {m : PartitionNode I n → ℝ} (hm : T.FeasibleMass E n q m) :
    ∃ ν : Measure E, ν univ = ENNReal.ofReal (m (partitionRoot I n)) ∧
      ν (Subtype.val ⁻¹' T.cell q)ᶜ = 0 ∧
      ∀ p : PartitionNode I n,
        ν (Subtype.val ⁻¹' T.cell (T.label n q p)) = ENNReal.ofReal (m p) := by
  classical
  induction n generalizing q with
  | zero =>
    by_cases hOccupied : (E ∩ T.cell q).Nonempty
    · obtain ⟨x,hxE,hxCell⟩ := hOccupied
      let z : E := ⟨x,hxE⟩
      let ν : Measure E := ENNReal.ofReal (m ()) • Measure.dirac z
      have hz : z ∈ (Subtype.val ⁻¹' T.cell q : Set E) := hxCell
      have hMeasPre : MeasurableSet (Subtype.val ⁻¹' T.cell q : Set E) :=
        measurable_subtype_coe (hMeas q)
      refine ⟨ν, by simp [ν,partitionRoot], ?_, ?_⟩
      · change (ENNReal.ofReal (m ()) • Measure.dirac z) (Subtype.val ⁻¹' T.cell q)ᶜ = 0
        have hNot : z ∉ (Subtype.val ⁻¹' T.cell q : Set E)ᶜ := by exact not_not_intro hz
        rw [Measure.smul_apply, Measure.dirac_apply' z hMeasPre.compl, indicator_of_notMem hNot]
        simp
      · intro p
        cases p
        change (ENNReal.ofReal (m ()) • Measure.dirac z) (Subtype.val ⁻¹' T.cell q) =
          ENNReal.ofReal (m ())
        rw [Measure.smul_apply, Measure.dirac_apply_of_mem hz]
        simp
    · have hmZero : m () = 0 := le_antisymm
        (hm.2.trans_eq (T.capacity_eq_zero_of_not_nonempty E 0 q hOccupied)) hm.1
      refine ⟨0, by simp [partitionRoot,hmZero], by simp, ?_⟩
      intro p
      cases p
      simp [hmZero]
  | succ n ih =>
    let childMass (i : I) (p : PartitionNode I n) := m (partitionBelow i p)
    have feasible (i : I) : T.FeasibleMass E n (T.child q i) (childMass i) := hm.2.2 i
    choose νi hMass hSupport hNode using fun i => ih (T.child q i) (feasible i)
    let ν : Measure E := ∑ i, νi i
    have hSum (U : Set E) : ν U = ∑ i, νi i U :=
      Measure.finset_sum_apply Finset.univ νi U
    have hTotal : ν univ = ENNReal.ofReal (m (partitionRoot I (n+1))) := by
      have hCons : m (partitionRoot I (n+1)) = ∑ i, childMass i (partitionRoot I n) := hm.2.1
      rw [hSum, hCons, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        (T.feasibleMass_bounds E n (T.child q i) (feasible i) (partitionRoot I n)).1)]
      exact Finset.sum_congr rfl (fun i _ => hMass i)
    have hParent : ν (Subtype.val ⁻¹' T.cell q)ᶜ = 0 := by
      rw [hSum]
      apply Finset.sum_eq_zero
      intro i _
      apply le_antisymm _ bot_le
      calc
        _ ≤ νi i (Subtype.val ⁻¹' T.cell (T.child q i))ᶜ := by
          apply measure_mono (compl_subset_compl.mpr (preimage_mono ?_))
          rw [T.partition q]
          exact fun x hx => mem_iUnion.2 ⟨i,hx⟩
        _ = 0 := hSupport i
    refine ⟨ν,hTotal,hParent,?_⟩
    intro p
    change Unit ⊕ (I × PartitionNode I n) at p
    rcases p with ⟨⟩ | ⟨i,u⟩
    · change ν (Subtype.val ⁻¹' T.cell q) = ENNReal.ofReal (m (partitionRoot I (n+1)))
      have hPre : MeasurableSet (Subtype.val ⁻¹' T.cell q : Set E) :=
        measurable_subtype_coe (hMeas q)
      calc
        _ = ν univ := by
          simpa only [hParent, add_zero] using (measure_add_measure_compl (μ := ν) hPre)
        _ = _ := hTotal
    · change ν (Subtype.val ⁻¹' T.cell (T.label n (T.child q i) u)) =
        ENNReal.ofReal (childMass i u)
      rw [hSum,Finset.sum_eq_single i]
      · exact hNode i u
      · intro j _ hij
        apply le_antisymm _ bot_le
        calc
          _ ≤ νi j (Subtype.val ⁻¹' T.cell (T.child q j))ᶜ := by
            apply measure_mono
            intro z hz hzBad
            exact Set.disjoint_left.1 (T.disjoint q hij.symm)
              (T.node_subset n (T.child q i) u hz) hzBad
          _ = 0 := hSupport j
      · simp

end MathLibrary.GeometricMeasureTheory.FinitePartition

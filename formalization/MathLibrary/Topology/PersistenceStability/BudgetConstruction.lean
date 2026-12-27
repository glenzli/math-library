import MathLibrary.Topology.PersistenceStability.PartialMatching
import MathLibrary.Topology.RipsStages.RealRankInversion

/-!
# Constructing finite-budget matchings

A common label gives a candidate pair whenever both intervals survive. If only
one survives, its diagonal cost is controlled by the same endpoint bound.
For different label sets, matching fibers over actual nonempty intervals
recovers a bijection from equality of all finite and infinite multiplicities.
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.PersistenceStability

open MathLibrary.Topology.RipsStages (realFiniteMultiplicity realInfiniteMultiplicity)

variable {ι κ : Type*}

private theorem pair_cost_le_of_endpoint_changes {I J : Interval} {ε : ℝ}
    (birth_close : |I.birth - J.birth| ≤ ε)
    (death_close : (I.death = ⊤ ∧ J.death = ⊤) ∨
      ∃ d e : ℝ, I.death = (d : WithTop ℝ) ∧ J.death = (e : WithTop ℝ) ∧ |d - e| ≤ ε) :
    I.pairCost J ≤ (ε : WithTop ℝ) := by
  rcases death_close with ⟨hI, hJ⟩ | ⟨d, e, hI, hJ, close⟩
  · simpa [Interval.pairCost, hI, hJ] using birth_close
  · simpa [Interval.pairCost, hI, hJ] using max_le birth_close close

private theorem diagonal_cost_le_of_other_empty {I : Interval} {b : ℝ} {D : WithTop ℝ}
    {ε : ℝ} (birth_close : |I.birth - b| ≤ ε)
    (death_close : (I.death = ⊤ ∧ D = ⊤) ∨
      ∃ d e : ℝ, I.death = (d : WithTop ℝ) ∧ D = (e : WithTop ℝ) ∧ |d - e| ≤ ε)
    (other_empty : ¬ (b : WithTop ℝ) < D) :
    I.diagonalCost ≤ (ε : WithTop ℝ) := by
  rcases death_close with ⟨_, hD⟩ | ⟨d, e, hI, hD, close⟩
  · exact (other_empty (hD.symm ▸ WithTop.coe_lt_top b)).elim
  · have reversed : e ≤ b := by
      apply le_of_not_gt
      simpa [hD] using other_empty
    have half_length := (abs_le.mp (Interval.halfLength_sub_abs_le birth_close close)).2
    have bound : (d - I.birth) / 2 ≤ ε := by linarith
    simpa [Interval.diagonalCost, hI] using bound

/-- Label-wise endpoint control gives a matching with the same budget after deleting empty bars.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem onLabels_withinBudget_of_endpoint_changes
    (birth birth' : ι → ℝ) (death death' : ι → WithTop ℝ) {ε : ℝ}
    (nonnegative : 0 ≤ ε) (birth_close : ∀ i, |birth i - birth' i| ≤ ε)
    (death_close : ∀ i, (death i = ⊤ ∧ death' i = ⊤) ∨
      ∃ d e : ℝ, death i = (d : WithTop ℝ) ∧ death' i = (e : WithTop ℝ) ∧ |d - e| ≤ ε) :
    (PartialMatching.onLabels (fun i => (birth i : WithTop ℝ) < death i)
      (fun i => (birth' i : WithTop ℝ) < death' i)).WithinBudget
        (intervalAt (birth := birth) (death := death))
        (intervalAt (birth := birth') (death := death')) ε := by
  refine ⟨nonnegative, ?_, ?_, ?_⟩
  · intro i j paired
    change i.val = j.val at paired
    apply pair_cost_le_of_endpoint_changes
    · change |birth i.val - birth' j.val| ≤ ε
      rw [← paired]
      exact birth_close i.val
    · simpa only [intervalAt, paired] using death_close i.val
  · intro i absent
    have other_empty : ¬ (birth' i.val : WithTop ℝ) < death' i.val :=
      fun present => absent ((PartialMatching.onLabels_exists_right _ _ i).mpr present)
    exact diagonal_cost_le_of_other_empty (birth_close i.val) (death_close i.val) other_empty
  · intro j absent
    have other_empty : ¬ (birth j.val : WithTop ℝ) < death j.val :=
      fun present => absent ((PartialMatching.onLabels_exists_left _ _ j).mpr present)
    have reverse_birth : |birth' j.val - birth j.val| ≤ ε := by
      rw [abs_sub_comm]
      exact birth_close j.val
    have reverse_death : (death' j.val = ⊤ ∧ death j.val = ⊤) ∨
        ∃ e d : ℝ, death' j.val = (e : WithTop ℝ) ∧ death j.val = (d : WithTop ℝ) ∧
          |e - d| ≤ ε := by
      rcases death_close j.val with ⟨h, h'⟩ | ⟨d, e, h, h', close⟩
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr ⟨e, d, h', h, by rwa [abs_sub_comm]⟩
    exact diagonal_cost_le_of_other_empty reverse_birth reverse_death other_empty


noncomputable section

private theorem interval_eq_of_endpoints {I J : Interval}
    (birth_eq : I.birth = J.birth) (death_eq : I.death = J.death) : I = J := by
  cases I
  cases J
  cases birth_eq
  cases death_eq
  rfl

private def raw_endpoint_fiber [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (I : Interval) : Finset ι :=
  Finset.univ.filter (fun i => birth i = I.birth ∧ death i = I.death)

private theorem mem_raw_endpoint_fiber [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (I : Interval) (i : ι) :
    i ∈ raw_endpoint_fiber birth death I ↔ birth i = I.birth ∧ death i = I.death := by
  simp [raw_endpoint_fiber]

private def interval_fiber_equiv_raw [Fintype ι] (birth : ι → ℝ) (death : ι → WithTop ℝ)
    (I : Interval) :
    {i : NonemptyLabels birth death // intervalAt i = I} ≃
      ↥(raw_endpoint_fiber birth death I) where
  toFun i := ⟨i.val.val, (mem_raw_endpoint_fiber birth death I _).mpr
    ⟨congrArg Interval.birth i.property, congrArg Interval.death i.property⟩⟩
  invFun i := by
    have endpoints := (mem_raw_endpoint_fiber birth death I _).mp i.property
    have nonempty : (birth i.val : WithTop ℝ) < death i.val := by
      rw [endpoints.1, endpoints.2]
      exact I.nonempty
    exact ⟨⟨i.val, nonempty⟩, interval_eq_of_endpoints endpoints.1 endpoints.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private theorem equal_raw_endpoint_fiber_card [Fintype ι] [Fintype κ]
    (birth₀ : ι → ℝ) (death₀ : ι → WithTop ℝ) (birth₁ : κ → ℝ) (death₁ : κ → WithTop ℝ)
    (finite_eq : ∀ b d,
      realFiniteMultiplicity birth₀ death₀ b d = realFiniteMultiplicity birth₁ death₁ b d)
    (infinite_eq : ∀ b,
      realInfiniteMultiplicity birth₀ death₀ b = realInfiniteMultiplicity birth₁ death₁ b)
    (I : Interval) :
    (raw_endpoint_fiber birth₀ death₀ I).card = (raw_endpoint_fiber birth₁ death₁ I).card := by
  cases h : I.death using WithTop.recTopCoe with
  | top =>
      simpa only [raw_endpoint_fiber, h, realInfiniteMultiplicity] using infinite_eq I.birth
  | coe d =>
      have valid : I.birth < d := by
        have ordered := I.nonempty
        rw [h] at ordered
        exact WithTop.coe_lt_coe.mp ordered
      simpa only [raw_endpoint_fiber, h, realFiniteMultiplicity, if_pos valid]
        using finite_eq I.birth d

/-- Equality of all multiplicities gives an interval-preserving bijection on the nonempty labels. -/
theorem exists_interval_equiv_of_equal_multiplicities [Fintype ι] [Fintype κ]
    (birth₀ : ι → ℝ) (death₀ : ι → WithTop ℝ) (birth₁ : κ → ℝ) (death₁ : κ → WithTop ℝ)
    (finite_eq : ∀ b d,
      realFiniteMultiplicity birth₀ death₀ b d = realFiniteMultiplicity birth₁ death₁ b d)
    (infinite_eq : ∀ b,
      realInfiniteMultiplicity birth₀ death₀ b = realInfiniteMultiplicity birth₁ death₁ b) :
    ∃ e : NonemptyLabels birth₀ death₀ ≃ NonemptyLabels birth₁ death₁, ∀ i,
      intervalAt i = intervalAt (e i) := by
  let A := intervalAt (birth := birth₀) (death := death₀)
  let B := intervalAt (birth := birth₁) (death := death₁)
  let fibers (I : Interval) : {i // A i = I} ≃ {j // B j = I} :=
    (interval_fiber_equiv_raw birth₀ death₀ I).trans
      ((Finset.equivOfCardEq
        (equal_raw_endpoint_fiber_card birth₀ death₀ birth₁ death₁ finite_eq infinite_eq I)).trans
        (interval_fiber_equiv_raw birth₁ death₁ I).symm)
  refine ⟨(Equiv.sigmaFiberEquiv A).symm.trans
    ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv B)), ?_⟩
  intro i
  exact ((fibers (A i) ⟨i, rfl⟩).property).symm

private theorem pair_cost_self (I : Interval) : I.pairCost I = 0 := by
  cases h : I.death using WithTop.recTopCoe <;> simp [Interval.pairCost, h]

/-- All finite and infinite multiplicities determine the finite barcode up to a zero-budget match.

Math Workspace anchor: h-68d75661e2e39544 -/
theorem zero_budget_of_equal_multiplicities [Fintype ι] [Fintype κ]
    (birth₀ : ι → ℝ) (death₀ : ι → WithTop ℝ) (birth₁ : κ → ℝ) (death₁ : κ → WithTop ℝ)
    (finite_eq : ∀ b d,
      realFiniteMultiplicity birth₀ death₀ b d = realFiniteMultiplicity birth₁ death₁ b d)
    (infinite_eq : ∀ b,
      realInfiniteMultiplicity birth₀ death₀ b = realInfiniteMultiplicity birth₁ death₁ b) :
    HasMatching (intervalAt (birth := birth₀) (death := death₀))
      (intervalAt (birth := birth₁) (death := death₁)) 0 := by
  obtain ⟨e, preserves⟩ :=
    exists_interval_equiv_of_equal_multiplicities birth₀ death₀ birth₁ death₁ finite_eq infinite_eq
  let M : PartialMatching (NonemptyLabels birth₀ death₀) (NonemptyLabels birth₁ death₁) :=
    { pairs := fun i j => e i = j
      left_unique := by
        intro i i' j h h'
        exact e.injective (h.trans h'.symm)
      right_unique := by
        intro i j j' h h'
        exact h.symm.trans h' }
  refine ⟨M, ⟨le_rfl, ?_, ?_, ?_⟩⟩
  · intro i j paired
    change e i = j at paired
    simpa only [← paired, ← preserves i, pair_cost_self, WithTop.coe_zero]
      using (le_rfl : (0 : WithTop ℝ) ≤ 0)
  · intro i absent
    exact (absent ⟨e i, rfl⟩).elim
  · intro j absent
    exact (absent ⟨e.symm j, e.apply_symm_apply j⟩).elim

end

end MathLibrary.Topology.PersistenceStability

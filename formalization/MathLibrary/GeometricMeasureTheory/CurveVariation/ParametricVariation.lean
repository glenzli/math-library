import Mathlib.Topology.EMetricSpace.BoundedVariation

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

variable {X : Type*} [PseudoEMetricSpace X]

private noncomputable def partitionSum (f : ℝ → X) (u : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))

private theorem prepend_left_endpoint (f : ℝ → X) {a b : ℝ} {n : ℕ} {u : ℕ → ℝ}
    (hu : StrictMonoOn u (Iic n)) (hmem : ∀ i ∈ Iic n, u i ∈ Icc a b) :
    ∃ m v, StrictMonoOn v (Iic m) ∧ (∀ i ∈ Iic m, v i ∈ Icc a b) ∧
      v 0 = a ∧ v m = u n ∧ partitionSum f u n ≤ partitionSum f v m := by
  by_cases h : u 0 = a
  · exact ⟨n, u, hu, hmem, h, rfl, le_rfl⟩
  let v : ℕ → ℝ := fun i => i.casesOn a u
  have hleft : a < u 0 := lt_of_le_of_ne (hmem 0 (Nat.zero_le n)).1 (fun he => h he.symm)
  have hab : a ≤ b := hleft.le.trans (hmem 0 (Nat.zero_le n)).2
  refine ⟨n + 1, v, ?_, ?_, rfl, rfl, ?_⟩
  · intro i hi j hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        change a < u j
        exact hleft.trans_le (hu.monotoneOn (Nat.zero_le n) (by simpa using hj) (Nat.zero_le j))
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        change u i < u j
        exact hu (by simpa using hi) (by simpa using hj) (Nat.lt_of_succ_lt_succ hij)
  · intro i hi
    cases i with
    | zero => exact ⟨le_rfl, hab⟩
    | succ i => exact hmem i (by simpa using hi)
  · unfold partitionSum
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (show 0 ≤ edist (f (u 0)) (f a) from zero_le _)

private theorem append_right_endpoint (f : ℝ → X) {a b : ℝ} {n : ℕ} {u : ℕ → ℝ}
    (hu : StrictMonoOn u (Iic n)) (hmem : ∀ i ∈ Iic n, u i ∈ Icc a b) :
    ∃ m v, StrictMonoOn v (Iic m) ∧ (∀ i ∈ Iic m, v i ∈ Icc a b) ∧
      v 0 = u 0 ∧ v m = b ∧ partitionSum f u n ≤ partitionSum f v m := by
  by_cases h : u n = b
  · exact ⟨n, u, hu, hmem, rfl, h, le_rfl⟩
  let v : ℕ → ℝ := fun i => if i ≤ n then u i else b
  have hright : u n < b := lt_of_le_of_ne (hmem n (Nat.le_refl n)).2 h
  have hab : a ≤ b := (hmem n (Nat.le_refl n)).1.trans hright.le
  refine ⟨n + 1, v, ?_, ?_, by simp [v], by simp [v], ?_⟩
  · intro i hi j hj hij
    have hin : i ≤ n := Nat.le_of_lt_succ (hij.trans_le hj)
    have hiv : v i = u i := if_pos hin
    by_cases hjn : j ≤ n
    · rw [hiv, show v j = u j from if_pos hjn]
      exact hu hin hjn hij
    · rw [hiv, show v j = b from if_neg hjn]
      exact (hu.monotoneOn hin (Nat.le_refl n) hin).trans_lt hright
  · intro i _
    by_cases hin : i ≤ n
    · rw [show v i = u i from if_pos hin]
      exact hmem i hin
    · rw [show v i = b from if_neg hin]
      exact ⟨hab, le_rfl⟩
  · unfold partitionSum
    rw [Finset.sum_range_succ]
    refine le_add_of_le_of_nonneg ?_ (zero_le _)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    rw [show v i = u i from if_pos (i.le_succ.trans hin), show v (i+1) = u (i+1) from if_pos hin]

/-- Variation on a closed real interval is the supremum over its finite strictly
increasing partitions with both endpoints fixed. The sequence representing a
partition is used only at indices from zero through its last index.

Math Workspace anchor: h-e528328926b7ed34
-/
theorem eVariationOn_Icc_eq_iSup_endpoint_partitions (f : ℝ → X) (a b : ℝ) :
    eVariationOn f (Icc a b) =
      ⨆ (n : ℕ) (u : ℕ → ℝ) (_ : StrictMonoOn u (Iic n)) (_ : u 0 = a) (_ : u n = b),
        ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
  apply le_antisymm
  · rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    apply iSup_le
    rintro ⟨n, u, hu, hmem⟩
    obtain ⟨l, v, hv, hvm, he₀, _, hl⟩ := prepend_left_endpoint f hu hmem
    obtain ⟨m, w, hw, _, he₀', he₁, hr⟩ := append_right_endpoint f hv hvm
    exact hl.trans (hr.trans
      (le_iSup_of_le m (le_iSup_of_le w (le_iSup_of_le hw
        (le_iSup_of_le (he₀'.trans he₀) (le_iSup_of_le he₁ le_rfl))))))
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu =>
      iSup_le fun hu₀ => iSup_le fun hun => ?_
    apply eVariationOn.sum_le_of_monotoneOn_Iic hu.monotoneOn
    intro i hi
    rw [← hu₀, ← hun]
    exact ⟨hu.monotoneOn (Nat.zero_le _) hi (Nat.zero_le _), hu.monotoneOn hi (Nat.le_refl n) hi⟩

end MathLibrary.GeometricMeasureTheory

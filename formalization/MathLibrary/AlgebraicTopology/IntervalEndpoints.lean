import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace MathLibrary.AlgebraicTopology

local notation "I" => Set.Icc (0 : ℝ) 1
local notation "Endpoints" => ({(0 : ℝ), 1} : Set ℝ)

/-- The inclusion of the two endpoints into the closed unit interval. -/
def endpoint_inclusion : Endpoints → I :=
  Set.inclusion (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Set.left_mem_Icc.mpr zero_le_one, Set.right_mem_Icc.mpr zero_le_one⟩)

/-- Math Workspace anchor: h-7fa8dfc7c3b7633a. The closed unit interval has no continuous
retraction to its endpoints. The real-valued composite would attain `1 / 2`. -/
theorem not_exists_continuous_endpoint_retraction :
    ¬ ∃ r : I → Endpoints, Continuous r ∧ Function.LeftInverse r endpoint_inclusion := by
  rintro ⟨r, continuous_r, retraction⟩
  let endpoint_zero : Endpoints := ⟨0, by simp⟩
  let endpoint_one : Endpoints := ⟨1, by simp⟩
  letI : ConnectedSpace I := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  let h : I → ℝ := fun t => (r t : ℝ)
  have continuous_h : Continuous h := continuous_subtype_val.comp continuous_r
  have h_zero : h (endpoint_inclusion endpoint_zero) = 0 :=
    congrArg (fun e : Endpoints => (e : ℝ)) (retraction endpoint_zero)
  have h_one : h (endpoint_inclusion endpoint_one) = 1 :=
    congrArg (fun e : Endpoints => (e : ℝ)) (retraction endpoint_one)
  have half_mem : (1 / 2 : ℝ) ∈
      Set.Icc (h (endpoint_inclusion endpoint_zero)) (h (endpoint_inclusion endpoint_one)) := by
    rw [h_zero, h_one, Set.mem_Icc]
    norm_num
  obtain ⟨t, ht⟩ :=
    intermediate_value_univ (endpoint_inclusion endpoint_zero) (endpoint_inclusion endpoint_one)
      continuous_h half_mem
  have h_endpoint : h t ∈ Endpoints := (r t).property
  rw [ht] at h_endpoint
  norm_num [Set.mem_insert_iff, Set.mem_singleton_iff] at h_endpoint

end MathLibrary.AlgebraicTopology

import MathLibrary.MathematicalControl.DiscreteReachability
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace MathLibrary.MathematicalControl

open Matrix

noncomputable section

variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)

/-- Read the output at time k after the unforced discrete dynamics.
Math Workspace anchor: h-509be113cd69da34 -/
def outputAt (x : Fin n → ℝ) (k : ℕ) : Fin p → ℝ :=
  C *ᵥ stateAt A (0 : Matrix (Fin n) (Fin 0) ℝ) x k (fun _ => 0)

/-- Stack the readings at times zero through m minus one in chronological order.
Math Workspace anchor: h-509be113cd69da34 -/
def observationRecord (x : Fin n → ℝ) (m : ℕ) : Fin m × Fin p → ℝ :=
  fun row => outputAt A C x row.1 row.2

/-- Time block k of the observation matrix is C times A to the k-th power.
Math Workspace anchor: h-509be113cd69da34 -/
def observationMatrix (m : ℕ) : Matrix (Fin m × Fin p) (Fin n) ℝ :=
  Matrix.of fun row j => (C * A ^ (row.1 : ℕ)) row.2 j

/-- The only time block of the one-reading matrix is the output matrix.
Math Workspace anchor: h-509be113cd69da34 -/
theorem observationMatrix_one (i : Fin p) (j : Fin n) :
    observationMatrix A C 1 (0, i) j = C i j := by
  simp [observationMatrix]

/-- The output at time k is obtained by applying C to the homogeneous state A^k x.
Math Workspace anchor: h-5f5664f6094b1c4e -/
theorem outputAt_eq_power (x : Fin n → ℝ) (k : ℕ) :
    outputAt A C x k = C *ᵥ (A ^ k *ᵥ x) := by
  simp [outputAt, stateAt_eq_power_add_sum]

/-- The observation record equals the observation matrix applied to the initial state.
Math Workspace anchor: h-5f5664f6094b1c4e -/
theorem observationRecord_eq_mulVec (x : Fin n → ℝ) (m : ℕ) :
    observationRecord A C x m = observationMatrix A C m *ᵥ x := by
  funext row
  rcases row with ⟨k, i⟩
  calc
    outputAt A C x k i = ((C * A ^ (k : ℕ)) *ᵥ x) i := by
      rw [outputAt_eq_power, Matrix.mulVec_mulVec]
    _ = (observationMatrix A C m *ᵥ x) (k, i) := rfl

/-- The linear map sending an initial state to its observation record.
Math Workspace anchor: h-5f5664f6094b1c4e -/
def observationLinearMap (m : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin m × Fin p → ℝ) :=
  (observationMatrix A C m).mulVecLin

/-- The linear map agrees with the record obtained from the discrete evolution.
Math Workspace anchor: h-5f5664f6094b1c4e -/
theorem observationRecord_eq_linearMap (x : Fin n → ℝ) (m : ℕ) :
    observationRecord A C x m = observationLinearMap A C m x :=
  observationRecord_eq_mulVec A C x m

/-- The first m readings uniquely identify the initial state.
Math Workspace anchor: h-ba5dbd360bf2fbc0 -/
def observableWithin (m : ℕ) : Prop :=
  Function.Injective fun x => observationRecord A C x m

/-- Some finite record uniquely identifies the initial state.
Math Workspace anchor: h-ba5dbd360bf2fbc0 -/
def observable : Prop :=
  ∃ m, observableWithin A C m

/-- The kernel of the linear map sending initial states to their m-reading records.
Math Workspace anchor: h-ead3c4e7be0f81ee -/
def observationKernel (m : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (observationLinearMap A C m)

/-- Two equal records are equivalent to membership of the state difference in the kernel.
Math Workspace anchor: h-ead3c4e7be0f81ee -/
theorem observationRecord_eq_iff_sub_mem_kernel (x y : Fin n → ℝ) (m : ℕ) :
    observationRecord A C x m = observationRecord A C y m ↔
      x - y ∈ observationKernel A C m := by
  rw [observationRecord_eq_linearMap, observationRecord_eq_linearMap]
  change _ ↔ observationLinearMap A C m (x - y) = 0
  rw [map_sub, sub_eq_zero]

/-- The initial states giving a fixed realizable record are a translate of the kernel.
Math Workspace anchor: h-ead3c4e7be0f81ee -/
theorem observationRecord_fiber (x : Fin n → ℝ) (m : ℕ) :
    {y | observationRecord A C y m = observationRecord A C x m} =
      Set.range (fun z : observationKernel A C m => x + z.1) := by
  ext y
  constructor
  · intro h
    have hy := (observationRecord_eq_iff_sub_mem_kernel A C y x m).mp h
    exact ⟨⟨y - x, hy⟩, by change x + (y - x) = y; rw [add_comm, sub_add_cancel]⟩
  · rintro ⟨z, rfl⟩
    apply (observationRecord_eq_iff_sub_mem_kernel A C (x + z.1) x m).mpr
    simp

/-- Finite-horizon observability is equivalent to a trivial observation kernel.
Math Workspace anchor: h-ead3c4e7be0f81ee -/
theorem observableWithin_iff_kernel_bot (m : ℕ) :
    observableWithin A C m ↔ observationKernel A C m = ⊥ := by
  simp only [observableWithin, observationRecord_eq_linearMap, observationKernel, LinearMap.ker_eq_bot]

/-- Finite-horizon observability is equivalent to full column rank.
Math Workspace anchor: h-ead3c4e7be0f81ee -/
theorem observableWithin_iff_rank (m : ℕ) :
    observableWithin A C m ↔ (observationMatrix A C m).rank = n := by
  have hdim : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have h := LinearMap.finrank_range_add_finrank_ker (observationLinearMap A C m)
  change (observationMatrix A C m).rank + Module.finrank ℝ (observationKernel A C m) = _ at h
  rw [hdim] at h
  rw [observableWithin_iff_kernel_bot, ← Submodule.finrank_eq_zero]
  omega

/-- A state lies in the observation kernel when the first m output vectors are all zero.
Math Workspace anchor: h-605cb1b05e22b9de -/
theorem mem_observationKernel_iff (x : Fin n → ℝ) (m : ℕ) :
    x ∈ observationKernel A C m ↔ ∀ k : Fin m, outputAt A C x k = 0 := by
  change observationLinearMap A C m x = 0 ↔ _
  rw [← observationRecord_eq_linearMap]
  constructor
  · intro h k
    funext i
    exact congrFun h (k, i)
  · intro h
    funext row
    exact congrFun (h row.1) row.2

/-- At zero readings the kernel is the whole state space.
Math Workspace anchor: h-605cb1b05e22b9de -/
theorem observationKernel_zero : observationKernel A C 0 = ⊤ := by
  ext x
  rw [mem_observationKernel_iff]
  simp

/-- The observation kernels decrease when the number of readings increases.
Math Workspace anchor: h-605cb1b05e22b9de -/
theorem observationKernel_antitone : Antitone (observationKernel A C) := by
  apply antitone_nat_of_succ_le
  intro m x hx
  rw [mem_observationKernel_iff] at hx ⊢
  exact fun k => hx k.castSucc

/-- One more zero reading requires a zero first output and a next state in the previous kernel.
Math Workspace anchor: h-605cb1b05e22b9de -/
theorem observationKernel_succ (m : ℕ) :
    observationKernel A C (m + 1) =
      LinearMap.ker C.mulVecLin ⊓ (observationKernel A C m).comap A.mulVecLin := by
  ext x
  change x ∈ observationKernel A C (m + 1) ↔
    C *ᵥ x = 0 ∧ A *ᵥ x ∈ observationKernel A C m
  rw [mem_observationKernel_iff, mem_observationKernel_iff]
  have htime (k : Fin m) : outputAt A C x k.succ = outputAt A C (A *ᵥ x) k := by
    simp [outputAt_eq_power, pow_succ]
  constructor
  · intro h
    refine ⟨?_, fun k => (htime k).symm.trans (h k.succ)⟩
    simpa [outputAt_eq_power] using h 0
  · rintro ⟨h₀, h⟩ k
    refine Fin.cases ?_ (fun j => (htime j).trans (h j)) k
    simpa [outputAt_eq_power] using h₀

/-- Consecutive equality of observation kernels persists at every later horizon.
Math Workspace anchor: h-605cb1b05e22b9de -/
theorem observationKernel_stabilizes (r : ℕ)
    (h : observationKernel A C (r + 1) = observationKernel A C r) :
    ∀ m ≥ r, observationKernel A C m = observationKernel A C r := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [observationKernel_succ, ih, ← observationKernel_succ, h]

/-- The observation kernel is stable once the number of readings reaches the state dimension.
Math Workspace anchor: h-605cb1b05e22b9de -/
theorem observationKernel_at_dimension (m : ℕ) (hm : n ≤ m) :
    observationKernel A C m = observationKernel A C n := by
  by_cases h : ∃ r < n, observationKernel A C (r + 1) = observationKernel A C r
  · obtain ⟨r, hr, heq⟩ := h
    exact (observationKernel_stabilizes A C r heq m (hr.le.trans hm)).trans
      (observationKernel_stabilizes A C r heq n hr.le).symm
  · have hdim : ∀ j ≤ n, Module.finrank ℝ (observationKernel A C j) ≤ n - j := by
      intro j
      induction j with
      | zero =>
        intro _
        calc
          Module.finrank ℝ (observationKernel A C 0) ≤ Module.finrank ℝ (Fin n → ℝ) :=
            Submodule.finrank_le _
          _ = n - 0 := by simp
      | succ j ih =>
        intro hj
        have hjn : j < n := by omega
        have hle : observationKernel A C (j + 1) ≤ observationKernel A C j :=
          observationKernel_antitone A C (Nat.le_succ j)
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne hle (fun heq => h ⟨j, hjn, heq⟩))
        have hbound := ih hjn.le
        omega
    have hn : observationKernel A C n = ⊥ := Submodule.finrank_eq_zero.mp
      (Nat.eq_zero_of_le_zero (by simpa using hdim n le_rfl))
    refine le_antisymm (observationKernel_antitone A C hm) ?_
    rw [hn]
    exact bot_le

/-- Finite observability is decided by the kernel at the state dimension.
Math Workspace anchor: h-605cb1b05e22b9de -/
theorem observable_iff_kernel_at_dimension : observable A C ↔ observationKernel A C n = ⊥ := by
  constructor
  · rintro ⟨m, hm⟩
    have h := (observableWithin_iff_kernel_bot A C m).mp hm
    rcases le_total m n with hmn | hnm
    · refine le_antisymm ?_ bot_le
      rw [← h]
      exact observationKernel_antitone A C hmn
    · rwa [observationKernel_at_dimension A C m hnm] at h
  · intro h
    exact ⟨n, (observableWithin_iff_kernel_bot A C n).mpr h⟩

/-- The kernel at the state dimension is precisely the ambiguity of the entire output sequence.
Math Workspace anchor: h-605cb1b05e22b9de -/
theorem outputs_eq_all_iff_sub_mem_kernel (x y : Fin n → ℝ) :
    (∀ k : ℕ, outputAt A C x k = outputAt A C y k) ↔ x - y ∈ observationKernel A C n := by
  constructor
  · intro h
    apply (observationRecord_eq_iff_sub_mem_kernel A C x y n).mp
    funext row
    exact congrFun (h row.1) row.2
  · intro h k
    let m := max n (k + 1)
    have hk : k < m := (Nat.lt_succ_self k).trans_le (le_max_right n (k + 1))
    have hm : x - y ∈ observationKernel A C m := by
      rwa [observationKernel_at_dimension A C m (le_max_left n (k + 1))]
    have heq := (observationRecord_eq_iff_sub_mem_kernel A C x y m).mpr hm
    funext i
    exact congrFun heq (⟨k, hk⟩, i)

end

end MathLibrary.MathematicalControl

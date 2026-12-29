import MathLibrary.InformationTheory.BlockCoding.Covering.Likelihood
import Mathlib.Probability.Distributions.Uniform

/-!
# Deterministic finite codes for a memoryless channel
-/

open scoped BigOperators ENNReal
open Classical

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding

noncomputable section

variable {α β σ : Type*} {n M : ℕ}

/-- An ordered transmission table and a deterministic decoder. -/
structure ChannelCode (α β : Type*) (n M : ℕ) where
  encode : Fin M → (Fin n → α)
  decode : (Fin n → β) → Fin M

/-- The empirical coding rate is the log of the message count divided by the length. -/
def ChannelCode.rate (_C : ChannelCode α β n M) : ℝ := indexRate n M

variable [Fintype β]

/-- A single message induces the product channel row of its encoded word. -/
def ChannelCode.outputLaw (C : ChannelCode α β n M) (W : α → PMF β) (m : Fin M) :
    PMF (Fin n → β) :=
  blockRows W (C.encode m)

theorem ChannelCode.outputLaw_mass (C : ChannelCode α β n M) (W : α → PMF β) (m : Fin M)
    (y : Fin n → β) : C.outputLaw W m y = ∏ i, W (C.encode m i) (y i) :=
  blockRows_mass W (C.encode m) y

/-- The event that the entire decoded message differs from the transmitted one. -/
def ChannelCode.messageError (C : ChannelCode α β n M) (W : α → PMF β) (m : Fin M) : ℝ :=
  eventProb (C.outputLaw W m) {y | C.decode y ≠ m}

theorem ChannelCode.messageError_nonneg (C : ChannelCode α β n M) (W : α → PMF β) (m : Fin M) :
    0 ≤ C.messageError W m := eventProb_nonneg _ _

theorem ChannelCode.messageError_le_one (C : ChannelCode α β n M) (W : α → PMF β) (m : Fin M) :
    C.messageError W m ≤ 1 := eventProb_le_one _ _

omit [Fintype β] in
theorem joint_event_probability_rows [Fintype σ] {δ : Type*} [Fintype δ]
    (p : PMF σ) (K : σ → PMF δ) (A : σ → Set δ) :
    eventProb (channelJoint p K) {z | z.2 ∈ A z.1} = ∑ s, (p s).toReal * eventProb (K s) (A s) := by
  simp_rw [eventProb_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ A x <;> simp [hy, channelJoint_mass, ENNReal.toReal_mul]

variable [NeZero M]

def uniformMessages (M : ℕ) [NeZero M] : PMF (Fin M) :=
  PMF.uniformOfFintype (Fin M)

omit [Fintype β] [NeZero M] in
theorem uniformMessages_mass_real (M : ℕ) [NeZero M] (m : Fin M) :
    (uniformMessages M m).toReal = (M : ℝ)⁻¹ := by
  rw [uniformMessages, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The true message and the noisy observation are drawn together. -/
def ChannelCode.messageOutput (C : ChannelCode α β n M) (W : α → PMF β) :
    PMF (Fin M × (Fin n → β)) :=
  channelJoint (uniformMessages M) (C.outputLaw W)

/-- Average block error is measured under the actual uniform-message law. -/
def ChannelCode.averageError (C : ChannelCode α β n M) (W : α → PMF β) : ℝ :=
  eventProb (C.messageOutput W) {z | C.decode z.2 ≠ z.1}

/-- Worst conditional error among the messages in the transmission table. -/
def ChannelCode.maximumError (C : ChannelCode α β n M) (W : α → PMF β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (C.messageError W)

theorem ChannelCode.messageError_le_maximum (C : ChannelCode α β n M) (W : α → PMF β) (m : Fin M) :
    C.messageError W m ≤ C.maximumError W :=
  Finset.le_sup' (C.messageError W) (Finset.mem_univ m)

/-- Math Workspace anchor: #h-3d76e187b41de10a

A memoryless output law is sampled after drawing the message uniformly.
The average is the mean of the message-wise block errors, and the maximum
bounds it. The cost of the table uses its number of indices.
-/
theorem ChannelCode.averageError_eq_mean (C : ChannelCode α β n M) (W : α → PMF β) :
    C.averageError W = (∑ m, C.messageError W m) / M := by
  calc
    _ = ∑ m, (uniformMessages M m).toReal * eventProb (C.outputLaw W m) {y | C.decode y ≠ m} :=
      joint_event_probability_rows (uniformMessages M) (C.outputLaw W) (fun m => {y | C.decode y ≠ m})
    _ = _ := by
      simp only [uniformMessages_mass_real, ChannelCode.messageError, ← Finset.mul_sum, div_eq_inv_mul]

theorem ChannelCode.averageError_le_maximum (C : ChannelCode α β n M) (W : α → PMF β) :
    C.averageError W ≤ C.maximumError W := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  rw [C.averageError_eq_mean, div_le_iff₀ hM]
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
    (fun m _ => C.messageError_le_maximum W m)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hle

end

end MathLibrary.InformationTheory.ChannelCoding

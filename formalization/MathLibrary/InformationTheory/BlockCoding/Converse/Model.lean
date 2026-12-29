import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.Mismatch.Independent
import MathLibrary.InformationTheory.RateDistortion.Finite.Model

/-!
# A finite deterministic block source code
-/

open scoped BigOperators ENNReal

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding RateDistortion

/-- The code promises a single one of M template indices for each input word. -/
structure Code (α β : Type*) (n M : ℕ) where
  encode : (Fin n → α) → Fin M
  decode : Fin M → (Fin n → β)

noncomputable section

variable {α β : Type*} {n M : ℕ}

def Code.reconstruct (C : Code α β n M) (x : Fin n → α) : Fin n → β :=
  C.decode (C.encode x)

/-- The index budget is log₂ M bits per block. -/
def indexRate (n M : ℕ) : ℝ := Real.logb 2 M / n

/-- Average letter distortion of a single input and reproduction pair. -/
def wordDistortion (d : α → β → ℝ) (x : Fin n → α) (y : Fin n → β) : ℝ :=
  (∑ i, d (x i) (y i)) / n

variable [Fintype α]

/-- Push the independent block law forward by the actual encoder and decoder. -/
def Code.joint (C : Code α β n M) (p : PMF α) : PMF ((Fin n → α) × (Fin n → β)) :=
  (iidLaw p n).map fun x => (x, C.reconstruct x)

theorem Code.joint_input (C : Code α β n M) (p : PMF α) : (C.joint p).map Prod.fst = iidLaw p n := by
  rw [Code.joint, PMF.map_comp]
  exact PMF.map_id _

theorem Code.joint_reproduction (C : Code α β n M) (p : PMF α) :
    (C.joint p).map Prod.snd = ((iidLaw p n).map C.encode).map C.decode := by
  rw [Code.joint, PMF.map_comp, PMF.map_comp]
  rfl

/-- Math Workspace anchor: #h-09794779a2e1143e

The average distortion is evaluated under the actual independent input law
and the deterministic reconstruction selected through the template index.
-/
def Code.expectedDistortion (C : Code α β n M) (p : PMF α) (d : α → β → ℝ) : ℝ :=
  ∑ x, (iidLaw p n x).toReal * wordDistortion d x (C.reconstruct x)

/-- The joint law of the input and reconstruction at one coordinate. -/
def coordinateJoint (J : PMF ((Fin n → α) × (Fin n → β))) (i : Fin n) : PMF (α × β) :=
  J.map fun z => (z.1 i, z.2 i)

/-- Finite expectation is unchanged by moving the observable across a PMF map. -/
theorem expect_map {γ δ : Type*} [Fintype γ] [Fintype δ]
    (P : PMF γ) (f : γ → δ) (g : δ → ℝ) :
    (∑ y, (P.map f y).toReal * g y) = ∑ x, (P x).toReal * g (f x) := by
  classical
  have h (y : δ) : (P.map f y).toReal = ∑ x, (if y = f x then (P x).toReal else 0) := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    · intro x _
      split
      · exact P.apply_ne_top x
      · exact ENNReal.zero_ne_top
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_mul]

variable [Fintype β]

theorem Code.coordinateDistortion_eq (C : Code α β n M) (p : PMF α) (d : α → β → ℝ)
    (i : Fin n) :
    jointDistortion d (coordinateJoint (C.joint p) i) =
      ∑ x, (iidLaw p n x).toReal * d (x i) (C.reconstruct x i) := by
  rw [coordinateJoint, Code.joint, PMF.map_comp]
  simpa only [jointDistortion, Fintype.sum_prod_type, Function.comp_def] using
    expect_map (iidLaw p n) (fun x => (x i, C.reconstruct x i)) (fun z => d z.1 z.2)

theorem Code.expectedDistortion_coordinates (C : Code α β n M) (p : PMF α)
    (d : α → β → ℝ) :
    C.expectedDistortion p d = (∑ i, jointDistortion d (coordinateJoint (C.joint p) i)) / n := by
  simp_rw [Code.coordinateDistortion_eq, Code.expectedDistortion, wordDistortion,
    ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]

end

end MathLibrary.InformationTheory.BlockCoding

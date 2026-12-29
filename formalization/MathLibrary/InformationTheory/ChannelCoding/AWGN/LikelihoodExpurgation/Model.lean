import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A real Gaussian word channel with per-codeword power constraints
-/

open scoped BigOperators ENNReal NNReal
open Classical MeasureTheory ProbabilityTheory Set

namespace MathLibrary.InformationTheory.ChannelCoding.AWGN

noncomputable section

abbrev Word (n : ℕ) := Fin n → ℝ

def wordEnergy {n : ℕ} (x : Word n) : ℝ := ∑ i, (x i)^2

theorem wordEnergy_nonneg {n : ℕ} (x : Word n) : 0 ≤ wordEnergy x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem measurable_wordEnergy {n : ℕ} : Measurable (wordEnergy (n := n)) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).pow_const _

def gaussianWord (n : ℕ) (N : ℝ≥0) : Measure (Word n) :=
  Measure.pi (fun _ => gaussianReal 0 N)

instance gaussianWord_probability (n : ℕ) (N : ℝ≥0) : IsProbabilityMeasure (gaussianWord n N) := by
  unfold gaussianWord
  infer_instance

def wordRow {n : ℕ} (N : ℝ≥0) (x : Word n) : Measure (Word n) :=
  Measure.pi (fun i => gaussianReal (x i) N)

instance wordRow_probability {n : ℕ} (N : ℝ≥0) (x : Word n) : IsProbabilityMeasure (wordRow N x) := by
  unfold wordRow
  infer_instance

theorem gaussianWord_add {n : ℕ} (N : ℝ≥0) (x : Word n) :
    (gaussianWord n N).map (fun z => x+z) = wordRow N x := by
  unfold gaussianWord wordRow
  have hm (i : Fin n) : Measurable (fun z : ℝ => x i+z) := by fun_prop
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 N)).map (fun z i => x i+z i) = _
  rw [Measure.pi_map_pi fun i => (hm i).aemeasurable]
  congr 1
  funext i
  rw [gaussianReal_map_const_add,zero_add]

theorem gaussianWord_eval {n : ℕ} (N : ℝ≥0) (i : Fin n) :
    (gaussianWord n N).map (Function.eval i) = gaussianReal 0 N :=
  (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 N) i).map_eq

/-- The encoder assigns a deterministic word to each message. A decoder is
a measurable function of the output word. -/
structure Code (n M : ℕ) where
  encode : Fin M → Word n
  decode : Word n → Fin M
  measurable_decode : Measurable decode

def Code.powerConstraint {n M : ℕ} (C : Code n M) (P : ℝ≥0) : Prop :=
  ∀ m, wordEnergy (C.encode m) ≤ (n:ℝ)*P

def Code.messageError {n M : ℕ} (C : Code n M) (N : ℝ≥0) (m : Fin M) : ℝ :=
  (wordRow N (C.encode m)).real {y | C.decode y ≠ m}

theorem Code.messageError_nonneg {n M : ℕ} (C : Code n M) (N : ℝ≥0) (m : Fin M) :
    0 ≤ C.messageError N m := ENNReal.toReal_nonneg

def Code.successProbability {n M : ℕ} (C : Code n M) (N : ℝ≥0) : ℝ :=
  (∑ m, (wordRow N (C.encode m)).real {y | C.decode y = m})/M

theorem Code.successProbability_nonneg {n M : ℕ} (C : Code n M) (N : ℝ≥0) :
    0 ≤ C.successProbability N :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)

def Code.rate {n M : ℕ} (_ : Code n M) : ℝ := Real.log (M:ℝ)/n

def capacityValue (P N : ℝ≥0) : ℝ := Real.log (1+(P:ℝ)/N)/2

def dispersionBound (P N : ℝ≥0) : ℝ :=
  (P:ℝ)*((P:ℝ)+2*(N:ℝ))/(2*((P:ℝ)+(N:ℝ))^2)

theorem capacityValue_nonneg (P N : ℝ≥0) : 0 ≤ capacityValue P N :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))))
    (by norm_num)

theorem dispersionBound_nonneg (P N : ℝ≥0) : 0 ≤ dispersionBound P N := by
  unfold dispersionBound
  positivity

end

end MathLibrary.InformationTheory.ChannelCoding.AWGN

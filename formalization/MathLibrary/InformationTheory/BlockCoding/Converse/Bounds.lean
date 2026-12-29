import MathLibrary.InformationTheory.BlockCoding.Converse.VectorEntropy
import MathLibrary.InformationTheory.RateDistortion.Finite.Optimization
import MathLibrary.InformationTheory.DeterministicEntropy

/-!
# Finite-block converse for expected distortion
-/

open Set
open scoped BigOperators ENNReal

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding RateDistortion

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] {n M : ℕ}

/-- An index is drawn from the complete template set, so entropy of the
decoded block is bounded by the logarithm of the size of the index set. -/
theorem Code.reproduction_entropy_le_index (C : Code α β n M) (p : PMF α) :
    entropy ((C.joint p).map Prod.snd) ≤ Real.logb 2 M := by
  rw [C.joint_reproduction]
  obtain ⟨hs, ha⟩ := entropy_support_upper_bounds ((iidLaw p n).map C.encode)
  have hM := hs.trans ha
  rw [Fintype.card_fin] at hM
  exact (entropy_map_le_and_eq_iff ((iidLaw p n).map C.encode) C.decode).1.trans hM

omit [Fintype β] in
theorem Code.index_count_pos (C : Code α β n M) (p : PMF α) : 0 < M := by
  obtain ⟨x, _⟩ := (iidLaw p n).support_nonempty
  exact (C.encode x).isLt.pos

variable [Nonempty β]

theorem minimumDistortion_le_joint (p : PMF α) (d : α → β → ℝ) (J : PMF (α × β))
    (hJ : J.map Prod.fst = p) : minimumDistortion p d ≤ jointDistortion d J := by
  have h : channelJoint p (rowsOfJoint J) = J := hJ ▸ channelJoint_rowsOfJoint J
  simpa only [channelDistortion, h] using minimumDistortion_le p d (rowsOfJoint J)

theorem rateDistortion_le_joint (p : PMF α) (d : α → β → ℝ) (J : PMF (α × β))
    (hJ : J.map Prod.fst = p) :
    rateDistortion p d (jointDistortion d J) ≤ ENNReal.ofReal (mutualInformation J) := by
  have h : channelJoint p (rowsOfJoint J) = J := hJ ▸ channelJoint_rowsOfJoint J
  have hw : channelDistortion p d (rowsOfJoint J) ≤ jointDistortion d J := by
    rw [channelDistortion, h]
  simpa only [h] using rateDistortion_le_of_feasible p d (rowsOfJoint J) hw

theorem Code.expected_distortion_feasible (C : Code α β n M) (p : PMF α) (d : α → β → ℝ)
    (hn : 0 < n) : minimumDistortion p d ≤ C.expectedDistortion p d := by
  have hi (i : Fin n) : minimumDistortion p d ≤ jointDistortion d (coordinateJoint (C.joint p) i) :=
    minimumDistortion_le_joint p d _ (coordinateJoint_input_iid p _ (C.joint_input p) i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hi i
  rw [C.expectedDistortion_coordinates]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
  simpa [nsmul_eq_mul, mul_comm] using h

private theorem sum_rateDistortion_ge_average (C : Code α β n M) (p : PMF α) (d : α → β → ℝ)
    (hn : 0 < n) :
    (n : ℝ) * (rateDistortion p d (C.expectedDistortion p d)).toReal ≤
      ∑ i, (rateDistortion p d (jointDistortion d (coordinateJoint (C.joint p) i))).toReal := by
  let D (i : Fin n) := jointDistortion d (coordinateJoint (C.joint p) i)
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi (i : Fin n) : D i ∈ Ici (minimumDistortion p d) :=
    minimumDistortion_le_joint p d _ (coordinateJoint_input_iid p _ (C.joint_input p) i)
  have hw : (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hj := (rateDistortion_convex p d).map_sum_le (t := Finset.univ) (w := fun _i : Fin n => (n : ℝ)⁻¹)
    (p := D) (fun _ _ => inv_nonneg.mpr hpos.le) hw (fun i _ => hi i)
  simp_rw [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hj
  have hD : (∑ i, D i) / n = C.expectedDistortion p d := (C.expectedDistortion_coordinates p d).symm
  rw [hD] at hj
  exact (le_div_iff₀' hpos).mp hj

/-- Math Workspace anchor: #h-592d40f02099daac

A deterministic block code spends at least nR of its actual mean distortion
bits per block. No independence hypothesis is imposed on the reproduction.
-/
theorem finite_block_converse (C : Code α β n M) (p : PMF α) (d : α → β → ℝ) (hn : 0 < n) :
    (n : ℝ) * (rateDistortion p d (C.expectedDistortion p d)).toReal ≤ Real.logb 2 M := by
  let J := C.joint p
  calc
    _ ≤ ∑ i, (rateDistortion p d (jointDistortion d (coordinateJoint J i))).toReal :=
      sum_rateDistortion_ge_average C p d hn
    _ ≤ ∑ i, mutualInformation (coordinateJoint J i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let K := coordinateJoint J i
      have h := rateDistortion_le_joint p d K (coordinateJoint_input_iid p J (C.joint_input p) i)
      simpa only [ENNReal.toReal_ofReal (mutualInformation_nonneg K)] using
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top h)
    _ ≤ mutualInformation J := iid_joint_information_ge_coordinates p J (C.joint_input p)
    _ ≤ entropy (J.map Prod.snd) := (mutualInformation_le_min_entropy J).trans (min_le_right _ _)
    _ ≤ _ := C.reproduction_entropy_le_index p

/-- The converse at a prescribed upper budget, in bits per source symbol. -/
theorem finite_block_converse_budget (C : Code α β n M) (p : PMF α) (d : α → β → ℝ) (hn : 0 < n)
    {D : ℝ} (hD : C.expectedDistortion p d ≤ D) :
    rateDistortion p d D ≠ ⊤ ∧ (rateDistortion p d D).toReal ≤ indexRate n M := by
  have hmean := C.expected_distortion_feasible p d hn
  have hfinite : rateDistortion p d (C.expectedDistortion p d) ≠ ⊤ :=
    fun h => ((rateDistortion_top_iff _ _ _).mp h).not_ge hmean
  refine ⟨fun h => ((rateDistortion_top_iff _ _ _).mp h).not_ge (hmean.trans hD), ?_⟩
  have h := ENNReal.toReal_mono hfinite (rateDistortion_antitone p d hD)
  unfold indexRate
  exact h.trans ((le_div_iff₀' (Nat.cast_pos.mpr hn)).mpr (finite_block_converse C p d hn))

end

end MathLibrary.InformationTheory.BlockCoding

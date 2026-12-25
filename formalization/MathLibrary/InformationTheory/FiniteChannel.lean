import MathLibrary.InformationTheory.FiniteMutualInformation

/-! A finite channel is a probability mass function at each input label. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α β : Type*}

/-- Draw the input and then the output from its corresponding channel row. -/
def channelJoint (p : PMF α) (W : α → PMF β) : PMF (α × β) :=
  p.bind fun x => (W x).map fun y => (x, y)

/-- The joint mass is the product of the input and conditional masses. -/
theorem channelJoint_mass (p : PMF α) (W : α → PMF β) (x : α) (y : β) :
    channelJoint p W (x, y) = p x * W x y := by
  classical
  rw [channelJoint, PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro v hv
      simp [Ne.symm hv]
  · intro u hu
    simp [Ne.symm hu]

/-- The original input law is the first marginal. -/
theorem channelJoint_fst (p : PMF α) (W : α → PMF β) : (channelJoint p W).map Prod.fst = p := by
  rw [channelJoint, PMF.map_bind]
  calc
    _ = p.bind PMF.pure := by
      congr 1
      funext x
      rw [PMF.map_comp]
      exact PMF.map_const (W x) x
    _ = p := PMF.bind_pure p

/-- The second marginal is the PMF mixture of the rows. -/
theorem channelJoint_snd (p : PMF α) (W : α → PMF β) : (channelJoint p W).map Prod.snd = p.bind W := by
  rw [channelJoint, PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- On finite alphabets an output marginal is the finite sum of input-weighted rows. -/
theorem channelOutput_mass [Fintype α] (p : PMF α) (W : α → PMF β) (y : β) :
    ((channelJoint p W).map Prod.snd) y = ∑ x, p x * W x y := by
  rw [channelJoint_snd, PMF.bind_apply, tsum_fintype]

/-- The same joint law read with the output as the first coordinate. -/
theorem channelJoint_swap_mass (p : PMF α) (W : α → PMF β) (x : α) (y : β) :
    ((channelJoint p W).map Prod.swap) (y, x) = p x * W x y := by
  classical
  rw [PMF.map_apply, tsum_eq_single (x, y)]
  · simpa only [Prod.swap_prod_mk, if_true] using channelJoint_mass p W x y
  · intro a ha
    have hn : (y, x) ≠ Prod.swap a := fun h => ha (by simpa using (congrArg Prod.swap h).symm)
    rw [if_neg hn]

/-- For every supported input, its normalized conditional row is the specified channel row. -/
theorem channelJoint_row [Fintype α] [Fintype β] (p : PMF α) (W : α → PMF β) (x : α)
    (h : (channelJoint p W).map Prod.fst x ≠ 0) : conditionalRow (channelJoint p W) x h = W x := by
  have hp : p x ≠ 0 := (channelJoint_fst p W) ▸ h
  apply PMF.ext
  intro y
  rw [conditionalRow_mass, channelJoint_mass, channelJoint_fst, mul_comm]
  exact ENNReal.mul_div_cancel_right hp (p.apply_ne_top x)

/-- A fixed input distribution identifies exactly the rows it uses with positive probability. -/
theorem channelJoint_eq_iff_rows (p : PMF α) (W V : α → PMF β) :
    channelJoint p W = channelJoint p V ↔ ∀ x, p x ≠ 0 → W x = V x := by
  constructor
  · intro h x hx
    apply PMF.ext
    intro y
    have he : p x * W x y = p x * V x y := by
      rw [← channelJoint_mass p W, ← channelJoint_mass p V, h]
    have hd := congrArg (fun m : ℝ≥0∞ => m / p x) he
    change p x * W x y / p x = p x * V x y / p x at hd
    rw [mul_comm (p x) (W x y), mul_comm (p x) (V x y),
      ENNReal.mul_div_cancel_right hx (p.apply_ne_top x),
      ENNReal.mul_div_cancel_right hx (p.apply_ne_top x)] at hd
    exact hd
  · intro h
    apply PMF.ext
    rintro ⟨x, y⟩
    rw [channelJoint_mass, channelJoint_mass]
    by_cases hx : p x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [h x hx]

/-- Bayes' rule at a positive output has the output marginal as its denominator. -/
theorem channelJoint_posterior [Fintype α] [Fintype β] (p : PMF α) (W : α → PMF β) (y : β)
    (hy : ((channelJoint p W).map Prod.swap).map Prod.fst y ≠ 0) (x : α) :
    conditionalRow ((channelJoint p W).map Prod.swap) y hy x = p x * W x y / (p.bind W) y := by
  have hm : ((channelJoint p W).map Prod.swap).map Prod.fst = (channelJoint p W).map Prod.snd :=
    PMF.map_comp Prod.swap (channelJoint p W) Prod.fst
  rw [conditionalRow_mass, channelJoint_swap_mass, hm, channelJoint_snd]

/-- Row entropy stays defined when its input probability is zero. -/
theorem channel_conditionalEntropy [Fintype α] [Fintype β] (p : PMF α) (W : α → PMF β) :
    conditionalEntropy (channelJoint p W) = ∑ x, (p x).toReal * entropy (W x) := by
  classical
  unfold conditionalEntropy
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x = 0
  · have h : (channelJoint p W).map Prod.fst x = 0 := (channelJoint_fst p W).symm ▸ hx
    simp [h, hx]
  · have h : (channelJoint p W).map Prod.fst x ≠ 0 := (channelJoint_fst p W).symm ▸ hx
    rw [dif_pos h, channelJoint_row, channelJoint_fst]

/-- The output-minus-row-entropy formula for the single-use mutual information. -/
theorem channel_mutualInformation_rows [Fintype α] [Fintype β] (p : PMF α) (W : α → PMF β) :
    mutualInformation (channelJoint p W) = entropy (p.bind W) - ∑ x, (p x).toReal * entropy (W x) := by
  rw [(mutualInformation_conditional_entropy _).2, channelJoint_snd, channel_conditionalEntropy]

end

end MathLibrary.InformationTheory

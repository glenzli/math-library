import MathLibrary.InformationTheory.BlockCoding.Covering.Events

/-!
# Test-channel likelihood on a reproduction word
-/

open scoped BigOperators ENNReal

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β : Type*} {n : ℕ}

/-- The binary logarithm of the likelihood ratio on positive joint cells. -/
def informationDensity (p : PMF α) (W : α → PMF β) (x : α) (y : β) : ℝ :=
  Real.logb 2 ((W x y).toReal / (p.bind W y).toReal)

def wordInformationDensity (p : PMF α) (W : α → PMF β)
    (x : Fin n → α) (y : Fin n → β) : ℝ :=
  (∑ i, informationDensity p W (x i) (y i)) / n

variable [Fintype α] [Fintype β]

omit [Fintype β] in
theorem output_mass_ne_zero_of_positive_cell (p : PMF α) (W : α → PMF β) (x : α) (y : β)
    (hx : p x ≠ 0) (hxy : W x y ≠ 0) : p.bind W y ≠ 0 := by
  classical
  have hle : p x * W x y ≤ p.bind W y := by
    rw [← channelJoint_snd p W, channelOutput_mass]
    exact Finset.single_le_sum (f := fun a : α => p a * W a y)
      (fun _ _ => zero_le _) (Finset.mem_univ x)
  exact ne_of_gt ((bot_lt_iff_ne_bot.mpr (mul_ne_zero hx hxy)).trans_le hle)

theorem informationDensity_mean (p : PMF α) (W : α → PMF β) :
    (∑ z, (channelJoint p W z).toReal * informationDensity p W z.1 z.2) =
      mutualInformation (channelJoint p W) := by
  classical
  rw [mutualInformation, klDivergence_toReal _ _ (support_joint_subset_product _), Finset.sum_div]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
  simp only [informationDensity, Real.logb, channelJoint_mass, productLaw_mass,
    channelJoint_fst, channelJoint_snd]
  by_cases hx : p x = 0
  · simp [hx]
  · have hxreal := (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne'
    simp only [ENNReal.toReal_mul, mul_div_mul_left _ _ hxreal, mul_div_assoc]

/-- Conditional product law given the whole input word. -/
def blockRows (W : α → PMF β) (x : Fin n → α) : PMF (Fin n → β) :=
  PMF.ofFintype (fun y => ∏ i, W (x i) (y i)) (by
    rw [← Fintype.prod_sum]
    have hrow (i : Fin n) : ∑ y, W (x i) y = 1 := by
      simpa only [tsum_fintype] using (W (x i)).tsum_coe
    simp [hrow])

omit [Fintype α] in
@[simp] theorem blockRows_mass (W : α → PMF β) (x : Fin n → α) (y : Fin n → β) :
    blockRows W x y = ∏ i, W (x i) (y i) := rfl

omit [Fintype α] in
theorem blockRows_mass_real (W : α → PMF β) (x : Fin n → α) (y : Fin n → β) :
    (blockRows W x y).toReal = ∏ i, (W (x i) (y i)).toReal := by
  rw [blockRows_mass, ENNReal.toReal_prod]

theorem template_likelihood_dominates (p : PMF α) (W : α → PMF β) (hn : 0 < n)
    (x : Fin n → α) (y : Fin n → β) (B : ℝ) (hx : iidLaw p n x ≠ 0)
    (hy : blockRows W x y ≠ 0) (hinfo : wordInformationDensity p W x y ≤ B) :
    (2 : ℝ) ^ (-(n : ℝ) * B) * (blockRows W x y).toReal ≤ (iidLaw (p.bind W) n y).toReal := by
  classical
  have hw (i : Fin n) : W (x i) (y i) ≠ 0 := by
    rw [blockRows_mass, Finset.prod_ne_zero_iff] at hy
    exact hy i (Finset.mem_univ i)
  have hp (i : Fin n) : p (x i) ≠ 0 := by
    rw [iidLaw_mass, Finset.prod_ne_zero_iff] at hx
    exact hx i (Finset.mem_univ i)
  have hW (i : Fin n) : 0 < (W (x i) (y i)).toReal := ENNReal.toReal_pos
    (hw i) ((W (x i)).apply_ne_top _)
  have hQ (i : Fin n) : 0 < (p.bind W (y i)).toReal := ENNReal.toReal_pos
    (output_mass_ne_zero_of_positive_cell p W _ _ (hp i) (hw i)) ((p.bind W).apply_ne_top _)
  have hratio (i : Fin n) : 0 < (W (x i) (y i)).toReal / (p.bind W (y i)).toReal :=
    div_pos (hW i) (hQ i)
  have hlog : Real.logb 2 ((∏ i, (W (x i) (y i)).toReal) / ∏ i, (p.bind W (y i)).toReal) ≤
      (n : ℝ) * B := by
    rw [← Finset.prod_div_distrib, Real.logb_prod _ _ (fun i _ => (hratio i).ne')]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simpa only [mul_comm B (n : ℝ), informationDensity] using
      (div_le_iff₀ hnR).mp hinfo
  have hQprod : 0 < ∏ i, (p.bind W (y i)).toReal :=
    Finset.prod_pos fun i _ => hQ i
  have hWprod : 0 < ∏ i, (W (x i) (y i)).toReal :=
    Finset.prod_pos fun i _ => hW i
  have hratioBound := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (div_pos hWprod hQprod)).mp hlog
  have hmul := (div_le_iff₀ hQprod).mp hratioBound
  have hbase : (0 : ℝ) < 2 ^ ((n : ℝ) * B) := by positivity
  rw [iidLaw_mass_real, blockRows_mass_real, neg_mul, Real.rpow_neg (by norm_num),
    inv_mul_eq_div]
  exact (div_le_iff₀ hbase).mpr (by simpa only [mul_comm] using hmul)

/-- Math Workspace anchor: #h-777413dd2239aae5

Sum the pointwise likelihood comparison on a supported good set. Only the
upper bound on information density is needed for this step.
-/
theorem good_template_mass_lower (p : PMF α) (W : α → PMF β) (hn : 0 < n)
    (x : Fin n → α) (s : Set (Fin n → β)) (I η : ℝ) (hx : iidLaw p n x ≠ 0)
    (hsupport : ∀ y ∈ s, blockRows W x y ≠ 0)
    (hinfo : ∀ y ∈ s, wordInformationDensity p W x y ≤ I + η)
    (hhalf : 1 / 2 ≤ eventProb (blockRows W x) s) :
    (2 : ℝ) ^ (-(n : ℝ) * (I + η)) / 2 ≤ eventProb (iidLaw (p.bind W) n) s := by
  classical
  let weight := (2 : ℝ) ^ (-(n : ℝ) * (I + η))
  calc
    weight / 2 = weight * (1 / 2) := by ring
    _ ≤ weight * eventProb (blockRows W x) s :=
      mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ ≤ _ := by
      rw [eventProb_sum, eventProb_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ s
      · simp only [if_pos hy]
        exact template_likelihood_dominates p W hn x y (I + η) hx (hsupport y hy) (hinfo y hy)
      · simp only [if_neg hy, mul_zero, le_refl]

end

end MathLibrary.InformationTheory.BlockCoding

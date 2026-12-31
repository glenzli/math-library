import MathLibrary.UncertaintyQuantification.FiniteTwoInputANOVA

namespace MathLibrary.UncertaintyQuantification

open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (p : FiniteInputLaw ι) (q : FiniteInputLaw κ)

/-- The book's normalized shares are defined only for positive total variance. -/
def varianceShares (f : ι → κ → ℝ) : Option (ℝ × ℝ × ℝ) :=
  let V := productVariance p q f
  if 0 < V then
    some (p.variance (mainEffectX p q f) / V, q.variance (mainEffectZ p q f) / V,
      productVariance p q (interaction p q f) / V)
  else none

/-- Definition 1.4 and its stated consequences at positive and zero total variance. -/
theorem finite_anova_variance_shares (f : ι → κ → ℝ) :
    let V := productVariance p q f
    let VX := p.variance (mainEffectX p q f)
    let VZ := q.variance (mainEffectZ p q f)
    let VR := productVariance p q (interaction p q f)
    0 ≤ V ∧
      (0 < V → varianceShares p q f = some (VX / V, VZ / V, VR / V) ∧
        0 ≤ VX / V ∧ 0 ≤ VZ / V ∧ 0 ≤ VR / V ∧ VX / V + VZ / V + VR / V = 1) ∧
      (V = 0 → VX = 0 ∧ VZ = 0 ∧ VR = 0 ∧ varianceShares p q f = none) := by
  let V := productVariance p q f
  let VX := p.variance (mainEffectX p q f)
  let VZ := q.variance (mainEffectZ p q f)
  let VR := productVariance p q (interaction p q f)
  obtain ⟨hSplit, _, hZero⟩ := finite_anova_variance p q f
  change V = VX + VZ + VR at hSplit
  have hV : 0 ≤ V := p.mean_nonneg fun _ => q.mean_nonneg fun _ => sq_nonneg _
  have hVX : 0 ≤ VX := p.mean_nonneg fun _ => sq_nonneg _
  have hVZ : 0 ≤ VZ := q.mean_nonneg fun _ => sq_nonneg _
  have hVR : 0 ≤ VR := p.mean_nonneg fun _ => q.mean_nonneg fun _ => sq_nonneg _
  refine ⟨hV, ?_, ?_⟩
  · intro hPos
    change 0 < V at hPos
    have hShares : varianceShares p q f = some (VX / V, VZ / V, VR / V) := if_pos hPos
    refine ⟨hShares, div_nonneg hVX hV, div_nonneg hVZ hV, div_nonneg hVR hV, ?_⟩
    change VX / V + VZ / V + VR / V = 1
    rw [← add_div, ← add_div, ← hSplit, div_self hPos.ne']
  · intro h
    obtain ⟨hX, hZ, hR⟩ := hZero h
    change V = 0 at h
    have hShares : varianceShares p q f = none := if_neg (not_lt_of_ge h.le)
    exact ⟨hX, hZ, hR, hShares⟩

/-- Math Workspace anchor: h-d7afa259c7a0a63a

Exercise 1.2. Equal sign inputs give a pure interaction. A change of the first input
has opposite effects at the two fixed values of the second input. -/
theorem symmetric_sign_anova :
    let p := binaryLaw (1 / 2) (by norm_num) (by norm_num)
    let sign := fun i : Fin 2 => 2 * (i.val : ℝ) - 1
    let f := fun x z => sign x * sign z
    let A := mainEffectX p p f
    let B := mainEffectZ p p f
    let R := interaction p p f
    productMean p p f = 0 ∧
      (∀ x, p.mean (f x) = 0) ∧ (∀ z, (p.mean fun x => f x z) = 0) ∧
      (∀ x, A x = 0) ∧ (∀ z, B z = 0) ∧ (∀ x z, R x z = sign x * sign z) ∧
      (productVariance p p f, p.variance A, p.variance B, productVariance p p R) =
        (1, 0, 0, 1) ∧ varianceShares p p f = some (0, 0, 1) ∧
      f 1 1 - f 0 1 = 2 ∧ f 1 0 - f 0 0 = -2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro x
    try intro z
    (try fin_cases x) <;> (try fin_cases z) <;>
      norm_num [productMean, productVariance, FiniteInputLaw.mean, FiniteInputLaw.variance,
        mainEffectX, mainEffectZ, interaction, varianceShares, binaryLaw, Fin.sum_univ_two]

/-- The law supported on exactly one input value. -/
def unitLaw : FiniteInputLaw Unit where
  mass _ := 1
  positive _ := zero_lt_one
  total := by simp

@[simp] theorem unitLaw_mean (f : Unit → ℝ) : unitLaw.mean f = f () := by
  simp [FiniteInputLaw.mean, unitLaw]

/-- Math Workspace anchor: h-1707bbe29b57acd4

Exercise 1.3. The law of a constant first input factors with the second marginal.
Only the second main effect remains, including the undefined shares when it is constant. -/
theorem constant_first_input_anova (q : FiniteInputLaw κ) (joint : Unit → κ → ℝ)
    (hMarginal : ∀ z, ∑ x, joint x z = q.mass z) (f : Unit → κ → ℝ) :
    let μ := q.mean (f ())
    let A := mainEffectX unitLaw q f
    let B := mainEffectZ unitLaw q f
    let R := interaction unitLaw q f
    let V := productVariance unitLaw q f
    (∀ x z, joint x z = unitLaw.mass x * q.mass z) ∧ productMean unitLaw q f = μ ∧
      (∀ x, A x = 0) ∧ (∀ z, B z = f () z - μ) ∧ (∀ x z, R x z = 0) ∧
      unitLaw.variance A = 0 ∧ productVariance unitLaw q R = 0 ∧ q.variance B = V ∧
      ((∃ c : ℝ, ∀ z, f () z = c) → V = 0 ∧ varianceShares unitLaw q f = none) ∧
      (¬ (∃ c : ℝ, ∀ z, f () z = c) → 0 < V ∧ varianceShares unitLaw q f = some (0, 1, 0)) := by
  let μ := q.mean (f ())
  let A := mainEffectX unitLaw q f
  let B := mainEffectZ unitLaw q f
  let R := interaction unitLaw q f
  let V := productVariance unitLaw q f
  have hIndep (x : Unit) (z : κ) : joint x z = unitLaw.mass x * q.mass z := by
    cases x
    simpa [unitLaw] using hMarginal z
  have hMean : productMean unitLaw q f = μ := unitLaw_mean _
  have hA (x : Unit) : A x = 0 := by
    cases x
    change q.mean (f ()) - productMean unitLaw q f = 0
    rw [hMean, sub_self]
  have hB (z : κ) : B z = f () z - μ := by
    change (unitLaw.mean fun x => f x z) - productMean unitLaw q f = f () z - μ
    rw [unitLaw_mean, hMean]
  have hR (x : Unit) (z : κ) : R x z = 0 := by
    cases x
    change f () z - productMean unitLaw q f - A () - B z = 0
    simp only [hMean, hA, hB, sub_zero, sub_self]
  have hVX : unitLaw.variance A = 0 := by
    rw [show A = (fun _ => 0) from funext hA]
    simp [FiniteInputLaw.variance]
  have hVR : productVariance unitLaw q R = 0 := by
    rw [show R = (fun _ _ => 0) from funext fun x => funext (hR x)]
    simp [productVariance, productMean]
  have hVZ : q.variance B = V := by
    have hSplit : V = unitLaw.variance A + q.variance B + productVariance unitLaw q R :=
      (finite_anova_variance unitLaw q f).1
    simpa only [hVX, hVR, zero_add, add_zero] using hSplit.symm
  refine ⟨hIndep, hMean, hA, hB, hR, hVX, hVR, hVZ, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hZero : V = 0 := (finite_anova_variance unitLaw q f).2.1.mpr
      ⟨c, fun x z => by cases x; exact hc z⟩
    exact ⟨hZero, ((finite_anova_variance_shares unitLaw q f).2.2 hZero).2.2.2⟩
  · intro hNonconstant
    have hVne : V ≠ 0 := by
      intro hZero
      obtain ⟨c, hc⟩ := (finite_anova_variance unitLaw q f).2.1.mp hZero
      exact hNonconstant ⟨c, hc ()⟩
    have hVpos : 0 < V := lt_of_le_of_ne (finite_anova_variance_shares unitLaw q f).1 hVne.symm
    have hShares := ((finite_anova_variance_shares unitLaw q f).2.1 hVpos).1
    change varianceShares unitLaw q f =
      some (unitLaw.variance A / V, q.variance B / V, productVariance unitLaw q R / V) at hShares
    rw [hVX, hVZ, hVR, zero_div, div_self hVne] at hShares
    exact ⟨hVpos, hShares⟩

end

end MathLibrary.UncertaintyQuantification

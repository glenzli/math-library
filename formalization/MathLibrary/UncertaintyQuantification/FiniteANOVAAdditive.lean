import MathLibrary.UncertaintyQuantification.FiniteTwoInputANOVA

namespace MathLibrary.UncertaintyQuantification

open scoped BigOperators

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem FiniteInputLaw.support_nonempty (p : FiniteInputLaw ι) : Nonempty ι := by
  by_contra h
  letI : IsEmpty ι := not_nonempty_iff.mp h
  simpa using p.total

variable (p : FiniteInputLaw ι) (q : FiniteInputLaw κ)

/-- Math Workspace anchor: h-e8f4f2540d722a1c

Exercise 1.4. Vanishing interaction variance, additive response, and vanishing mixed
rectangle differences are equivalent on the positive-probability product support. -/
theorem zero_interaction_iff_additive_and_rectangles (f : ι → κ → ℝ) :
    let Additive := ∃ (c : ℝ) (u : ι → ℝ) (v : κ → ℝ), ∀ x z, f x z = c + u x + v z
    (productVariance p q (interaction p q f) = 0 ↔ Additive) ∧
      (Additive ↔ ∀ x x' z z', f x z - f x' z - f x z' + f x' z' = 0) := by
  constructor
  · constructor
    · intro h
      obtain ⟨r, hr⟩ := (finite_anova_variance p q (interaction p q f)).2.1.mp h
      have hMean : productMean p q (interaction p q f) = r := by
        change (p.mean fun x => q.mean (fun z => interaction p q f x z)) = r
        simp [hr]
      have hrZero : r = 0 := hMean.symm.trans (finite_anova_centered_orthogonal p q f).2.2.1
      refine ⟨productMean p q f, mainEffectX p q f, mainEffectZ p q f, fun x z => ?_⟩
      have hCell : interaction p q f x z = 0 := (hr x z).trans hrZero
      calc
        f x z = interaction p q f x z +
            (productMean p q f + mainEffectX p q f x + mainEffectZ p q f z) := by
          unfold interaction
          ring
        _ = _ := by rw [hCell, zero_add]
    · rintro ⟨c, u, v, hf⟩
      have hResponse : f = fun x z => c + u x + v z := funext fun x => funext (hf x)
      have hMean : productMean p q f = c + p.mean u + q.mean v := by
        rw [hResponse]
        simp [productMean, FiniteInputLaw.mean_add]
      have hX (x : ι) : mainEffectX p q f x = u x - p.mean u := by
        rw [mainEffectX, hMean, hResponse]
        simp only [FiniteInputLaw.mean_add, FiniteInputLaw.mean_const]
        ring
      have hZ (z : κ) : mainEffectZ p q f z = v z - q.mean v := by
        rw [mainEffectZ, hMean, hResponse]
        simp only [FiniteInputLaw.mean_add, FiniteInputLaw.mean_const]
        ring
      have hR : interaction p q f = fun _ _ => 0 := by
        funext x z
        simp only [interaction, hMean, hX, hZ, hf]
        ring
      rw [hR]
      simp [productVariance, productMean]
  · constructor
    · rintro ⟨c, u, v, h⟩ x x' z z'
      simp only [h]
      ring
    · intro h
      obtain ⟨x₀⟩ := p.support_nonempty
      obtain ⟨z₀⟩ := q.support_nonempty
      refine ⟨f x₀ z₀, fun x => f x z₀ - f x₀ z₀, fun z => f x₀ z - f x₀ z₀, fun x z => ?_⟩
      calc
        f x z = (f x z - f x₀ z - f x z₀ + f x₀ z₀) +
            (f x₀ z₀ + (f x z₀ - f x₀ z₀) + (f x₀ z - f x₀ z₀)) := by ring
        _ = _ := by rw [h x x₀ z z₀, zero_add]

theorem productMean_sub (f g : ι → κ → ℝ) :
    productMean p q (fun x z => f x z - g x z) =
      productMean p q f - productMean p q g := by
  simp only [productMean, FiniteInputLaw.mean_sub]

theorem productMean_sq (f : ι → κ → ℝ) :
    productMean p q (fun x z => f x z ^ 2) =
      productVariance p q f + (productMean p q f) ^ 2 := by
  let μ := productMean p q f
  have hExpand : (fun x z => (f x z - μ) ^ 2) =
      fun x z => f x z ^ 2 - (2 * μ) * f x z + μ ^ 2 := by
    funext x z
    ring
  have hConstant : productMean p q (fun _ _ => μ ^ 2) = μ ^ 2 := by
    simp [productMean]
  have hVar : productVariance p q f =
      productMean p q (fun x z => f x z ^ 2) - (2 * μ) * μ + μ ^ 2 := by
    change productMean p q (fun x z => (f x z - μ) ^ 2) = _
    rw [hExpand, productMean_add, productMean_sub, productMean_const_mul, hConstant]
  change productMean p q (fun x z => f x z ^ 2) = productVariance p q f + μ ^ 2
  rw [hVar]
  ring

/-- Mean squared error of an additive approximation with intercept `c`. -/
def additiveSquaredError (f : ι → κ → ℝ) (c : ℝ) (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  productMean p q fun x z => (f x z - c - u x - v z) ^ 2

/-- The squared error separates into the original interaction variance and three
nonnegative squared deviations when both approximate main effects are centered. -/
theorem additive_squared_error_decomposition (f : ι → κ → ℝ) (c : ℝ)
    (u : ι → ℝ) (v : κ → ℝ) (hu : p.mean u = 0) (hv : q.mean v = 0) :
    additiveSquaredError p q f c u v =
      productVariance p q (interaction p q f) + (productMean p q f - c) ^ 2 +
        p.mean (fun x => (mainEffectX p q f x - u x) ^ 2) +
        q.mean (fun z => (mainEffectZ p q f z - v z) ^ 2) := by
  let μ := productMean p q f
  let A := mainEffectX p q f
  let B := mainEffectZ p q f
  let R := interaction p q f
  let g : ι → κ → ℝ := fun x z => f x z - c - u x - v z
  obtain ⟨hA, hB, _⟩ := finite_anova_centered_orthogonal p q f
  change p.mean A = 0 at hA
  change q.mean B = 0 at hB
  have hConstant : productMean p q (fun _ _ => c) = c := by simp [productMean]
  have hMean : productMean p q g = μ - c := by
    change productMean p q (fun x z => f x z - c - u x - v z) = μ - c
    rw [productMean_sub, productMean_sub, productMean_sub, hConstant, productMean_first,
      productMean_second, hu, hv, sub_zero, sub_zero]
  have hX : mainEffectX p q g = fun x => A x - u x := by
    funext x
    change (q.mean fun z => f x z - c - u x - v z) - productMean p q g = A x - u x
    simp only [FiniteInputLaw.mean_sub, FiniteInputLaw.mean_const, hMean, hv, sub_zero]
    change q.mean (f x) - c - u x - (μ - c) = q.mean (f x) - μ - u x
    ring
  have hZ : mainEffectZ p q g = fun z => B z - v z := by
    funext z
    change (p.mean fun x => f x z - c - u x - v z) - productMean p q g = B z - v z
    simp only [FiniteInputLaw.mean_sub, FiniteInputLaw.mean_const, hMean, hu, sub_zero]
    change (p.mean fun x => f x z) - c - v z - (μ - c) = (p.mean fun x => f x z) - μ - v z
    ring
  have hR : interaction p q g = R := by
    funext x z
    change f x z - c - u x - v z - productMean p q g - mainEffectX p q g x -
        mainEffectZ p q g z = f x z - μ - A x - B z
    rw [hMean, hX, hZ]
    ring
  have hVX : p.variance (mainEffectX p q g) = p.mean fun x => (A x - u x) ^ 2 := by
    rw [hX]
    have hCenter : (p.mean fun x => A x - u x) = 0 := by
      simp only [FiniteInputLaw.mean_sub, hA, hu, sub_self]
    simp [FiniteInputLaw.variance, hCenter]
  have hVZ : q.variance (mainEffectZ p q g) = q.mean fun z => (B z - v z) ^ 2 := by
    rw [hZ]
    have hCenter : (q.mean fun z => B z - v z) = 0 := by
      simp only [FiniteInputLaw.mean_sub, hB, hv, sub_self]
    simp [FiniteInputLaw.variance, hCenter]
  have hDecompose := (finite_anova_variance p q g).1
  change productMean p q (fun x z => g x z ^ 2) =
    productVariance p q R + (μ - c) ^ 2 + p.mean (fun x => (A x - u x) ^ 2) +
      q.mean (fun z => (B z - v z) ^ 2)
  rw [productMean_sq, hMean, hDecompose, hVX, hVZ, hR]
  ring

/-- Math Workspace anchor: h-3c212d20484b70a4

Exercise 1.5. In the class of centered additive approximations, the prescribed
intercept and main effects give the unique minimum, equal to the interaction variance. -/
theorem best_centered_additive_approximation (f : ι → κ → ℝ) :
    let μ := productMean p q f
    let A := mainEffectX p q f
    let B := mainEffectZ p q f
    let VR := productVariance p q (interaction p q f)
    p.mean A = 0 ∧ q.mean B = 0 ∧ additiveSquaredError p q f μ A B = VR ∧
      ∀ (c : ℝ) (u : ι → ℝ) (v : κ → ℝ), p.mean u = 0 → q.mean v = 0 →
        VR ≤ additiveSquaredError p q f c u v ∧
          (additiveSquaredError p q f c u v = VR ↔ c = μ ∧ u = A ∧ v = B) := by
  let μ := productMean p q f
  let A := mainEffectX p q f
  let B := mainEffectZ p q f
  let VR := productVariance p q (interaction p q f)
  obtain ⟨hA, hB, _⟩ := finite_anova_centered_orthogonal p q f
  refine ⟨hA, hB, ?_, ?_⟩
  · change additiveSquaredError p q f μ A B = VR
    rw [additive_squared_error_decomposition p q f μ A B hA hB]
    change VR + (μ - μ) ^ 2 + p.mean (fun x => (A x - A x) ^ 2) +
      q.mean (fun z => (B z - B z) ^ 2) = VR
    simp
  · intro c u v hu hv
    let U := p.mean fun x => (A x - u x) ^ 2
    let W := q.mean fun z => (B z - v z) ^ 2
    have hU : 0 ≤ U := p.mean_nonneg fun _ => sq_nonneg _
    have hW : 0 ≤ W := q.mean_nonneg fun _ => sq_nonneg _
    have hC : 0 ≤ (μ - c) ^ 2 := sq_nonneg _
    have hError : additiveSquaredError p q f c u v = VR + (μ - c) ^ 2 + U + W :=
      additive_squared_error_decomposition p q f c u v hu hv
    change VR ≤ additiveSquaredError p q f c u v ∧
      (additiveSquaredError p q f c u v = VR ↔ c = μ ∧ u = A ∧ v = B)
    rw [hError]
    refine ⟨(le_add_of_nonneg_right hC).trans
      ((le_add_of_nonneg_right hU).trans (le_add_of_nonneg_right hW)), ?_⟩
    constructor
    · intro h
      have hSum : (μ - c) ^ 2 + U + W = 0 := by
        apply add_left_cancel (a := VR)
        simpa only [← add_assoc, add_zero] using h
      obtain ⟨hCU, hW0⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg hC hU) hW).mp hSum
      obtain ⟨hC0, hU0⟩ := (add_eq_zero_iff_of_nonneg hC hU).mp hCU
      have hUPoint := (p.mean_eq_zero_iff_of_nonneg (fun x => sq_nonneg (A x - u x))).mp hU0
      have hWPoint := (q.mean_eq_zero_iff_of_nonneg (fun z => sq_nonneg (B z - v z))).mp hW0
      exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp hC0)).symm,
        funext fun x => (sub_eq_zero.mp (sq_eq_zero_iff.mp (hUPoint x))).symm,
        funext fun z => (sub_eq_zero.mp (sq_eq_zero_iff.mp (hWPoint z))).symm⟩
    · rintro ⟨rfl, rfl, rfl⟩
      change VR + (μ - μ) ^ 2 + p.mean (fun x => (A x - A x) ^ 2) +
        q.mean (fun z => (B z - B z) ^ 2) = VR
      simp

end

end MathLibrary.UncertaintyQuantification

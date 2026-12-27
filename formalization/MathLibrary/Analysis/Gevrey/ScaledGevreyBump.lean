import MathLibrary.Analysis.Gevrey.GevreyBump

namespace MathLibrary.Analysis

open Set
open scoped ContDiff

/-- Transport the unit Gevrey bump onto the interval with endpoints `a` and `a + ℓ`. -/
noncomputable def scaledGevreyBump (p a ℓ x : ℝ) : ℝ := gevreyBump p ((x - a) / ℓ)

/-- The actual chain rule under the affine change to the unit interval. -/
theorem iteratedDeriv_scaledGevreyBump {p : ℝ} (hp : 0 < p) (a ℓ : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (scaledGevreyBump p a ℓ) x =
      ℓ⁻¹ ^ n * iteratedDeriv n (gevreyBump p) ((x - a) / ℓ) := by
  have hArg (y : ℝ) : ℓ⁻¹ * y + -a / ℓ = (y - a) / ℓ := by
    simp only [div_eq_mul_inv]
    ring
  have hAffine := iteratedDeriv_comp_affine_on_open isOpen_univ
    (gevreyBump_global_bound hp).1.contDiffOn ℓ⁻¹ (-a / ℓ) n (x := x) (mem_univ _)
  simpa only [hArg, scaledGevreyBump] using hAffine

/-- Rescaling by a positive length divides the exponential derivative constant by that length.

Math Workspace anchor: h-0e7b4bdcf7548ba5
-/
theorem scaledGevreyBump_bound {p a ℓ C A : ℝ} (hp : 0 < p) (hℓ : 0 < ℓ)
    (hBound : ∀ n : ℕ, ∀ x : ℝ, |iteratedDeriv n (gevreyBump p) x| ≤
      C * A ^ n * (n.factorial : ℝ) ^ (1 + p⁻¹)) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (scaledGevreyBump p a ℓ) x| ≤
      C * (A / ℓ) ^ n * (n.factorial : ℝ) ^ (1 + p⁻¹) := by
  rw [iteratedDeriv_scaledGevreyBump hp, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hℓ)]
  calc
    _ ≤ ℓ⁻¹ ^ n * (C * A ^ n * (n.factorial : ℝ) ^ (1 + p⁻¹)) :=
      mul_le_mul_of_nonneg_left (hBound n _) (by positivity)
    _ = _ := by rw [div_eq_mul_inv A, mul_pow]; ring

/-- Rescaling transfers both the open positivity set and its exact closed support. -/
theorem scaledGevreyBump_support (p a : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ x, 0 ≤ scaledGevreyBump p a ℓ x) ∧
      (∀ x, 0 < scaledGevreyBump p a ℓ x ↔ x ∈ Ioo a (a + ℓ)) ∧
      tsupport (scaledGevreyBump p a ℓ) = Icc a (a + ℓ) := by
  have hNonneg (x : ℝ) : 0 ≤ scaledGevreyBump p a ℓ x :=
    (gevreyBump_nonneg_and_pos_iff p _).1
  have hPos (x : ℝ) : 0 < scaledGevreyBump p a ℓ x ↔ x ∈ Ioo a (a + ℓ) := by
    rw [scaledGevreyBump, (gevreyBump_nonneg_and_pos_iff p _).2]
    change (0 < (x - a) / ℓ ∧ (x - a) / ℓ < 1) ↔ (a < x ∧ x < a + ℓ)
    rw [lt_div_iff₀ hℓ, div_lt_iff₀ hℓ, zero_mul, one_mul, sub_pos]
    exact and_congr_right fun _ => by constructor <;> intro hx <;> linarith
  refine ⟨hNonneg, hPos, ?_⟩
  have hSupport : Function.support (scaledGevreyBump p a ℓ) = Ioo a (a + ℓ) := by
    ext x
    change scaledGevreyBump p a ℓ x ≠ 0 ↔ x ∈ Ioo a (a + ℓ)
    exact ⟨fun hn => (hPos x).mp (lt_of_le_of_ne (hNonneg x) hn.symm),
      fun hx => ne_of_gt ((hPos x).mpr hx)⟩
  rw [tsupport, hSupport, closure_Ioo (by linarith : a ≠ a + ℓ)]

/-- The two endpoints remain flat after the affine change. -/
theorem scaledGevreyBump_flat {p : ℝ} (hp : 0 < p) (a : ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (n : ℕ) :
    iteratedDeriv n (scaledGevreyBump p a ℓ) a = 0 ∧
      iteratedDeriv n (scaledGevreyBump p a ℓ) (a + ℓ) = 0 := by
  constructor
  · rw [iteratedDeriv_scaledGevreyBump hp, sub_self, zero_div,
      (gevreyBump_iteratedDeriv_endpoints hp n).1, mul_zero]
  · rw [iteratedDeriv_scaledGevreyBump hp, add_sub_cancel_left, div_self hℓ.ne',
      (gevreyBump_iteratedDeriv_endpoints hp n).2, mul_zero]

/-- A lower Gevrey estimate at either scaled endpoint would give the same estimate
at the corresponding endpoint of the unit bump. -/
theorem scaledGevreyBump_not_gevreyOn {p a ℓ σ : ℝ} (hp : 0 < p) (hℓ : 0 < ℓ)
    (hσ : 1 ≤ σ) (hLow : σ < 1 + p⁻¹) {U : Set ℝ} (hU : IsOpen U)
    (hEnd : a ∈ U ∨ a + ℓ ∈ U) : ¬ GevreyOn σ (scaledGevreyBump p a ℓ) U := by
  intro hAssume
  let T := fun t : ℝ => ℓ * t + a
  have hPull : GevreyOn σ (fun t => scaledGevreyBump p a ℓ (T t)) (T ⁻¹' U) :=
    hAssume.affine hU ℓ a hℓ.ne'
  have hInverse : (fun t => scaledGevreyBump p a ℓ (T t)) = gevreyBump p := by
    funext t
    dsimp [T, scaledGevreyBump]
    rw [add_sub_cancel_right, mul_comm ℓ t, mul_div_cancel_right₀ _ hℓ.ne']
  have hOpen : IsOpen (T ⁻¹' U) :=
    hU.preimage ((continuous_const.mul continuous_id).add continuous_const)
  have hUnitEndpoints : 0 ∈ T ⁻¹' U ∨ 1 ∈ T ⁻¹' U := by
    rcases hEnd with hLeft | hRight
    · exact Or.inl (by simpa [T] using hLeft)
    · exact Or.inr (by simpa [T, add_comm] using hRight)
  rw [hInverse] at hPull
  exact (gevreyBump_exact_order hp).2 σ hσ hLow (T ⁻¹' U) hOpen hUnitEndpoints hPull

/-- The explicit rescaled bump attains any specified order `s > 1`, is supported
exactly on the prescribed interval, and cannot have a lower Gevrey order at its endpoints.

Math Workspace anchor: h-0e7b4bdcf7548ba5
-/
theorem scaledGevreyBump_prescribed_order {s ℓ : ℝ} (hs : 1 < s) (hℓ : 0 < ℓ) (a : ℝ) :
    let f := scaledGevreyBump (s - 1)⁻¹ a ℓ
    (∀ x, 0 ≤ f x) ∧ tsupport f = Icc a (a + ℓ) ∧
    (∀ n : ℕ, iteratedDeriv n f a = 0 ∧ iteratedDeriv n f (a + ℓ) = 0) ∧
    GevreyOn s f univ ∧
    ∀ (σ : ℝ), 1 ≤ σ → σ < s → ∀ (U : Set ℝ), IsOpen U →
      (a ∈ U ∨ a + ℓ ∈ U) → ¬ GevreyOn σ f U := by
  let p := (s - 1)⁻¹
  have hp : 0 < p := inv_pos.mpr (sub_pos.mpr hs)
  have hOrder : 1 + p⁻¹ = s := by simp only [p, inv_inv]; ring
  obtain ⟨hNonneg, _, hSupport⟩ := scaledGevreyBump_support p a hℓ
  have hSmooth := (gevreyBump_global_bound hp).1
  obtain ⟨_, C, hC, A, hA, hBound⟩ := gevreyBump_global_bound hp
  have hChanged : ContDiff ℝ ∞ (scaledGevreyBump p a ℓ) := by
    unfold scaledGevreyBump
    exact hSmooth.fun_comp ((contDiff_id.sub contDiff_const).div_const ℓ)
  refine ⟨hNonneg, hSupport, scaledGevreyBump_flat hp a hℓ, ⟨hChanged.contDiffOn, ?_⟩, ?_⟩
  · intro l r _
    refine ⟨C, A / ℓ, hC, div_pos hA hℓ, fun n x _ => ?_⟩
    simpa only [hOrder] using scaledGevreyBump_bound (a := a) hp hℓ hBound n x
  · intro σ hσ hLess U hU hEnd
    exact scaledGevreyBump_not_gevreyOn hp hℓ hσ (hOrder.symm ▸ hLess) hU hEnd

end MathLibrary.Analysis

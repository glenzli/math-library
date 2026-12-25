import MathLibrary.Analysis.WhitneyExteriorGluing
import MathLibrary.Analysis.WhitneyAffineEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder rates for the Whitney extension

The original gradient modulus gives the rates at a nearest point and at a
fixed base point of the closed set. The powers below are real powers.
-/

namespace MathLibrary.Analysis.Whitney

open Filter InnerProductSpace Metric Set
open scoped ENNReal Topology

private theorem whitney_scaled_holder_value {r scale length M γ : ℝ}
    (hr : 0 ≤ r) (hScale : 0 ≤ scale) (hγ : 0 ≤ γ) :
    (length * r) * (M * (scale * r) ^ γ) = length * scale ^ γ * M * r ^ (1 + γ) := by
  rw [Real.mul_rpow hScale hr, Real.rpow_add_of_nonneg hr zero_le_one hγ, Real.rpow_one]
  ring

/-- Substitute `e = M (5d)^γ` in the two nearest-point estimates. -/
theorem whitney_holder_nearest_rates {A D d M γ C : ℝ} (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (hValue : A ≤ 5 * d * (M * (5 * d) ^ γ))
    (hDerivative : D ≤ M * (5 * d) ^ γ + 5 * (M * (5 * d) ^ γ) * C) :
    A ≤ 5 * (5 : ℝ) ^ γ * M * d ^ (1 + γ) ∧
      D ≤ (1 + 5 * C) * (5 : ℝ) ^ γ * M * d ^ γ := by
  refine ⟨hValue.trans_eq (whitney_scaled_holder_value hd (by norm_num) hγ), hDerivative.trans_eq ?_⟩
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hd]
  ring

section FixedBase

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem gradientWhitneyAffine_at_base (a : V → ℝ) (g : V → V) (x : V) :
    gradientWhitneyAffine a g x x = a x := by simp [gradientWhitneyAffine]

/-- Moving from the nearest jet to the jet of a fixed point costs at most
`3 · 2^γ · M · r^(1+γ)`, where `r` is the distance to the fixed point. -/
theorem whitney_holder_move_affine_base {E : Set V} {a : V → ℝ} {g : V → V}
    {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hModulus : ∀ r > (0 : ℝ), gradientWhitneyModulus E a g r ≤ ENNReal.ofReal (M * r ^ γ))
    {x x₀ p : V} (hx₀ : x₀ ∈ E) (hp : p ∈ E) (hpNear : infDist x E = dist x p)
    (hx : x ≠ x₀) :
    |gradientWhitneyAffine a g p x - gradientWhitneyAffine a g x₀ x| ≤
      3 * (2 : ℝ) ^ γ * M * dist x x₀ ^ (1 + γ) := by
  let r := dist x x₀
  have hr : 0 < r := dist_pos.mpr hx
  have hd : infDist x E ≤ r := infDist_le_dist_of_mem hx₀
  have hTriangle : dist p x₀ ≤ infDist x E + r := by
    rw [hpNear, dist_comm x p]
    exact dist_triangle p x x₀
  have hClose : ‖p - x₀‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    linarith only [hTriangle, hd]
  have hSize : ‖p - x₀‖ + ‖x - p‖ ≤ 3 * r := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← hpNear]
    linarith only [hTriangle, hd]
  have hScale : 0 < 2 * r := mul_pos (by norm_num) hr
  have hWeight : 0 ≤ M * (2 * r) ^ γ := mul_nonneg hM (Real.rpow_nonneg hScale.le _)
  have hA := (gradientWhitneyAffine_sub_and_gradient_le hp hx₀ hWeight
    (hModulus (2 * r) hScale) hClose x).1
  calc
    _ ≤ _ := hA
    _ ≤ (3 * r) * (M * (2 * r) ^ γ) := mul_le_mul_of_nonneg_right hSize hWeight
    _ = _ := whitney_scaled_holder_value hr.le (by norm_num) hγ

/-- The fixed-base rate follows from the nearest-jet value estimate outside the set
and directly from the Whitney modulus on the set. -/
theorem whitney_holder_fixed_base_bound {E : Set V} (hE : IsCompact E) (hne : E.Nonempty)
    {a : V → ℝ} {g : V → V} {F : V → ℝ}
    {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ)
    (hModulus : ∀ r > (0 : ℝ), gradientWhitneyModulus E a g r ≤ ENNReal.ofReal (M * r ^ γ))
    (hEq : EqOn F a E)
    (hExterior : ∀ {x p : V}, x ∉ E → p ∈ E → infDist x E = dist x p →
      |F x - gradientWhitneyAffine a g p x| ≤ 5 * (5 : ℝ) ^ γ * M * infDist x E ^ (1 + γ))
    {x₀ : V} (hx₀ : x₀ ∈ E) (x : V) :
    |F x - gradientWhitneyAffine a g x₀ x| ≤
      (5 * (5 : ℝ) ^ γ + 3 * (2 : ℝ) ^ γ) * M * dist x x₀ ^ (1 + γ) := by
  let r := dist x x₀
  have hr₀ : 0 ≤ r := dist_nonneg
  have hPower : 0 ≤ r ^ (1 + γ) := Real.rpow_nonneg hr₀ _
  have h5 : 1 ≤ (5 : ℝ) ^ γ := Real.one_le_rpow (by norm_num) hγ
  have h2 : 0 ≤ (2 : ℝ) ^ γ := Real.rpow_nonneg (by norm_num) _
  have hConst : 1 ≤ 5 * (5 : ℝ) ^ γ + 3 * (2 : ℝ) ^ γ := by linarith only [h5, h2]
  by_cases hxx : x = x₀
  · subst x
    rw [hEq hx₀, gradientWhitneyAffine_at_base, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hConst) hM) hPower
  have hr : 0 < r := dist_pos.mpr hxx
  by_cases hx : x ∈ E
  · have hClose : ‖x - x₀‖ ≤ r := by rw [← dist_eq_norm]
    have hB : 0 ≤ M * r ^ γ := mul_nonneg hM (Real.rpow_nonneg hr₀ _)
    have hA := (gradientWhitneyAffine_sub_and_gradient_le hx hx₀ hB (hModulus r hr) hClose x).1
    have hOne : r * (M * r ^ γ) = M * r ^ (1 + γ) := by
      rw [Real.rpow_add_of_nonneg hr₀ zero_le_one hγ, Real.rpow_one]
      ring
    calc
      |F x - gradientWhitneyAffine a g x₀ x| =
          |gradientWhitneyAffine a g x x - gradientWhitneyAffine a g x₀ x| := by
        rw [hEq hx, gradientWhitneyAffine_at_base]
      _ ≤ r * (M * r ^ γ) := by
        simpa only [← dist_eq_norm, dist_self, add_zero] using hA
      _ = M * r ^ (1 + γ) := hOne
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hConst hM) hPower
  · obtain ⟨p, hp, hpNear⟩ := hE.exists_infDist_eq_dist hne x
    have hd : infDist x E ≤ r := infDist_le_dist_of_mem hx₀
    have hPow := Real.rpow_le_rpow infDist_nonneg hd (add_nonneg zero_le_one hγ)
    have hC : 0 ≤ 5 * (5 : ℝ) ^ γ * M :=
      mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans h5)) hM
    have hValue := (hExterior hx hp hpNear).trans (mul_le_mul_of_nonneg_left hPow hC)
    have hMove := whitney_holder_move_affine_base hM hγ hModulus hx₀ hp hpNear hxx
    have hSplit : F x - gradientWhitneyAffine a g x₀ x =
        (F x - gradientWhitneyAffine a g p x) +
          (gradientWhitneyAffine a g p x - gradientWhitneyAffine a g x₀ x) := by ring
    rw [hSplit]
    calc
      _ ≤ _ := abs_add_le ..
      _ ≤ _ := add_le_add hValue hMove
      _ = _ := by ring

end FixedBase

section DyadicExtension

local notation "Space" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {E : Set (Space n)}

private theorem norm_gradient_sub_eq_norm_fderiv_sub {F : (Space n) → ℝ} {x : Space n} (v : Space n) :
    ‖gradient F x - v‖ = ‖fderiv ℝ F x - toDualMap ℝ (Space n) v‖ := by
  have hDual : toDualMap ℝ (Space n) (gradient F x) = fderiv ℝ F x := by
    rw [← toDual_apply_eq_toDualMap_apply, gradient, (toDual ℝ (Space n)).apply_symm_apply]
  rw [← (toDualMap ℝ (Space n)).norm_map (gradient F x - v), map_sub, hDual]

/-- The actual Whitney extension has the claimed value and gradient rates at every
exterior point, measured from any nearest point of the data set. -/
theorem dyadicWhitneyExtension_holder_nearest (hE : IsCompact E) (hne : E.Nonempty) (hn : 0 < n)
    (a : (Space n) → ℝ) (g : (Space n) → Space n) {M γ : ℝ} (hM : 0 ≤ M) (hγ : γ ∈ Ioc 0 1)
    (hModulus : ∀ r > (0 : ℝ), gradientWhitneyModulus E a g r ≤ ENNReal.ofReal (M * r ^ γ))
    {x p : Space n} (hx : x ∉ E) (hp : p ∈ E) (hpNear : infDist x E = dist x p) :
    let F := dyadicWhitneyExtension hE hne a g
    let d := infDist x E
    |F x - gradientWhitneyAffine a g p x| ≤ 5 * (5 : ℝ) ^ γ * M * d ^ (1 + γ) ∧
      ‖gradient F x - g p‖ ≤
        (1 + 5 * dyadicWhitneyDerivativeConstant n) * (5 : ℝ) ^ γ * M * d ^ γ := by
  let d := infDist x E
  have hd : 0 < d := (hE.isClosed.notMem_iff_infDist_pos hne).mp hx
  have hScale : 0 < 5 * d := mul_pos (by norm_num) hd
  have he : 0 ≤ M * (5 * d) ^ γ := mul_nonneg hM (Real.rpow_nonneg hScale.le _)
  obtain ⟨hV, hD⟩ := (dyadicWhitneyExtension_exterior hE hne hn a g hx).2 hp hpNear he
    (hModulus (5 * d) hScale)
  obtain ⟨hValue, hDerivative⟩ := whitney_holder_nearest_rates hd.le hγ.1.le hV hD
  dsimp only
  rw [norm_gradient_sub_eq_norm_fderiv_sub]
  exact ⟨hValue, hDerivative⟩

/-- The same actual extension satisfies the fixed-base affine remainder bound,
both on the data set and in its complement. -/
theorem dyadicWhitneyExtension_holder_fixed_base (hE : IsCompact E) (hne : E.Nonempty) (hn : 0 < n)
    (a : (Space n) → ℝ) (g : (Space n) → Space n) {M γ : ℝ} (hM : 0 ≤ M) (hγ : γ ∈ Ioc 0 1)
    (hModulus : ∀ r > (0 : ℝ), gradientWhitneyModulus E a g r ≤ ENNReal.ofReal (M * r ^ γ))
    {x₀ : Space n} (hx₀ : x₀ ∈ E) (x : Space n) :
    |dyadicWhitneyExtension hE hne a g x - gradientWhitneyAffine a g x₀ x| ≤
      (5 * (5 : ℝ) ^ γ + 3 * (2 : ℝ) ^ γ) * M * dist x x₀ ^ (1 + γ) := by
  have hEq : EqOn (dyadicWhitneyExtension hE hne a g) a E := by
    intro y hy
    simp [dyadicWhitneyExtension, dyadicWhitneyBlend, hy]
  refine whitney_holder_fixed_base_bound hE hne hM hγ.1.le hModulus hEq ?_ hx₀ x
  intro y p hy hp hpNear
  exact (dyadicWhitneyExtension_holder_nearest hE hne hn a g hM hγ hModulus hy hp hpNear).1

/-- The fixed-base remainder of the actual Whitney extension is `O(r^(1+γ))` at `x₀`. -/
theorem dyadicWhitneyExtension_holder_fixed_base_isBigO
    (hE : IsCompact E) (hne : E.Nonempty) (hn : 0 < n)
    (a : (Space n) → ℝ) (g : (Space n) → Space n) {M γ : ℝ} (hM : 0 ≤ M) (hγ : γ ∈ Ioc 0 1)
    (hModulus : ∀ r > (0 : ℝ), gradientWhitneyModulus E a g r ≤ ENNReal.ofReal (M * r ^ γ))
    {x₀ : Space n} (hx₀ : x₀ ∈ E) :
    Asymptotics.IsBigO (𝓝 x₀)
      (fun x => dyadicWhitneyExtension hE hne a g x - gradientWhitneyAffine a g x₀ x)
      (fun x => dist x x₀ ^ (1 + γ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(5 * (5 : ℝ) ^ γ + 3 * (2 : ℝ) ^ γ) * M,
    Eventually.of_forall fun x => ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x x₀) (1 + γ))]
    using dyadicWhitneyExtension_holder_fixed_base hE hne hn a g hM hγ hModulus hx₀ x

end DyadicExtension

end MathLibrary.Analysis.Whitney

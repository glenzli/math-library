import MathLibrary.GeometricMeasureTheory.FractionalEuclideanPolar.FractionalEuclideanPolar

/-! # The fractional perimeter as an integral across a set -/

open Function MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "χ[" E "]" => Set.indicator E (fun _ => (1 : ℝ))

/-- The fractional perimeter counts the ordered pairs with the first point
in the actual set and the second point outside it. -/
noncomputable def euclideanFractionalPerimeter (m : ℕ) (s : ℝ) (E : Set 𝔼[m]) : ℝ≥0∞ :=
  ∫⁻ x in E, ∫⁻ y in Eᶜ, euclideanFractionalKernel m s x y

/-- The indicator seminorm counts each inside/outside pair in both orders.
This identity includes the possibility of infinite fractional perimeter. -/
theorem euclidean_slobodeckij_indicator_eq_two_perimeter {m : ℕ} (s : ℝ)
    {E : Set 𝔼[m]} (hE : MeasurableSet E) :
    euclideanSlobodeckijSeminorm m s χ[E] = 2 * euclideanFractionalPerimeter m s E := by
  have hKernel : Measurable (uncurry (euclideanFractionalKernel m s)) := by
    unfold uncurry euclideanFractionalKernel
    fun_prop
  have hInside (x : 𝔼[m]) (hx : x ∈ E) :
      (∫⁻ y : 𝔼[m], ENNReal.ofReal |χ[E] x - χ[E] y| * euclideanFractionalKernel m s x y) =
        ∫⁻ y in Eᶜ, euclideanFractionalKernel m s x y := by
    rw [← lintegral_indicator hE.compl]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ E <;> norm_num [Set.indicator, hx, hy]
  have hOutside (x : 𝔼[m]) (hx : x ∈ Eᶜ) :
      (∫⁻ y : 𝔼[m], ENNReal.ofReal |χ[E] x - χ[E] y| * euclideanFractionalKernel m s x y) =
        ∫⁻ y in E, euclideanFractionalKernel m s x y := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ E <;> norm_num [Set.indicator, (mem_compl_iff _ _).mp hx, hy]
  have hSwap : (∫⁻ x in Eᶜ, ∫⁻ y in E, euclideanFractionalKernel m s x y) =
      ∫⁻ x in E, ∫⁻ y in Eᶜ, euclideanFractionalKernel m s x y := by
    refine (lintegral_lintegral_swap hKernel.aemeasurable).trans ?_
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [euclideanFractionalKernel, norm_sub_rev y x]
  rw [euclidean_slobodeckij_seminorm_eq_iterated s (measurable_const.indicator hE),
    ← lintegral_add_compl _ hE, setLIntegral_congr_fun hE hInside, setLIntegral_congr_fun hE.compl hOutside,
    hSwap, two_mul, euclideanFractionalPerimeter]

end MathLibrary.GeometricMeasureTheory

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Planar substitution and finite square covers

The product norm on `ℝ × ℝ` is the maximum norm, so its metric closed
balls are axis-parallel squares. The volume computations use product
Lebesgue measure.
-/

open Set Metric MeasureTheory
open scoped BigOperators ENNReal Matrix NNReal

namespace MathLibrary.Analysis

noncomputable section

/-- A Lipschitz perturbation fixing the origin contains the smaller square in
its image of the original square. The larger square bounds the same image. -/
theorem normalized_square_image_bounds (E : ℝ × ℝ → ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r)
    (η : ℝ≥0) (hη : η < 1) (hzero : E 0 = 0)
    (hE : LipschitzOnWith η E (closedBall 0 r)) :
    closedBall 0 ((1 - (η : ℝ)) * r) ⊆ (fun y => y + E y) '' closedBall 0 r ∧
    (fun y => y + E y) '' closedBall 0 r ⊆ closedBall 0 ((1 + (η : ℝ)) * r) := by
  let Q : Set (ℝ × ℝ) := closedBall 0 r
  have hQ0 : 0 ∈ Q := mem_closedBall_self hr
  have hbound (y : ℝ × ℝ) (hy : y ∈ Q) : ‖E y‖ ≤ (η : ℝ) * r := by
    have hy' : ‖y‖ ≤ r := by simpa only [Q, mem_closedBall, dist_zero_right] using hy
    calc
      ‖E y‖ ≤ (η : ℝ) * ‖y‖ := by
        simpa only [hzero, dist_zero_right] using hE.dist_le_mul y hy 0 hQ0
      _ ≤ (η : ℝ) * r := mul_le_mul_of_nonneg_left hy' η.coe_nonneg
  constructor
  · intro u hu
    have hu' : ‖u‖ ≤ (1 - (η : ℝ)) * r := by
      simpa only [mem_closedBall, dist_zero_right] using hu
    let step : ℝ × ℝ → ℝ × ℝ := fun y => u - E y
    have hm : MapsTo step Q Q := by
      intro y hy
      change dist (u - E y) 0 ≤ r
      rw [dist_zero_right]
      calc
        ‖u - E y‖ ≤ ‖u‖ + ‖E y‖ := norm_sub_le _ _
        _ ≤ (1 - (η : ℝ)) * r + (η : ℝ) * r := add_le_add hu' (hbound y hy)
        _ = r := by ring
    have hc : ContractingWith η (hm.restrict step Q Q) := by
      refine ⟨hη, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
      change dist (u - E y.val) (u - E z.val) ≤ (η : ℝ) * dist y.val z.val
      rw [dist_sub_left]
      exact hE.dist_le_mul _ y.property _ z.property
    obtain ⟨y, hy, hyfixed, _, _⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete hm hc hQ0 (edist_ne_top _ _)
    refine ⟨y, hy, ?_⟩
    change u - E y = y at hyfixed
    calc
      y + E y = (u - E y) + E y := by rw [hyfixed]
      _ = u := sub_add_cancel _ _
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : ‖y‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hy
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖y + E y‖ ≤ ‖y‖ + ‖E y‖ := norm_add_le _ _
      _ ≤ r + (η : ℝ) * r := add_le_add hy' (hbound y hy)
      _ = (1 + (η : ℝ)) * r := by ring

private abbrev Plane := ℝ × ℝ

private theorem affine_closed_square_volume (L : Plane →L[ℝ] Plane) (b : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume ((fun x => b + L x) '' closedBall 0 r) = ENNReal.ofReal (|L.det| * (2 * r) ^ 2) := by
  letI : (volume : Measure Plane).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  have htranslate : (fun x => b + L x) '' closedBall 0 r = (fun x => -b + x) ⁻¹' (L '' closedBall 0 r) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp⟩
    · rintro ⟨y, hy, he⟩
      refine ⟨y, hy, ?_⟩
      change L y = -b + x at he
      simp [he]
  rw [htranslate, measure_preimage_add, Measure.addHaar_image_continuousLinearMap]
  have hvolume : (volume : Measure Plane) (closedBall 0 r) = ENNReal.ofReal ((2 * r) ^ 2) := by
    change (volume.prod volume : Measure Plane) (closedBall ((0 : ℝ), (0 : ℝ)) r) = _
    rw [← closedBall_prod_same, Measure.prod_prod, Real.volume_closedBall,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r), pow_two]
  rw [hvolume, ← ENNReal.ofReal_mul (abs_nonneg _)]

/-- The square inclusions give quantitative Lebesgue area bounds after
restoring a linear map and translation. The area factors use the original side length `2*r`. -/
theorem normalized_square_affine_volume_bounds (E : Plane → Plane) (r : ℝ) (hr : 0 ≤ r)
    (η : ℝ≥0) (hη : η < 1) (hzero : E 0 = 0) (hE : LipschitzOnWith η E (closedBall 0 r))
    (L : Plane →L[ℝ] Plane) (b : Plane) :
    let A := (fun y => b + L (y + E y)) '' closedBall 0 r
    ENNReal.ofReal (|L.det| * (1 - (η : ℝ)) ^ 2 * (2 * r) ^ 2) ≤ volume A ∧
      volume A ≤ ENNReal.ofReal (|L.det| * (1 + (η : ℝ)) ^ 2 * (2 * r) ^ 2) := by
  have hη' : (η : ℝ) < 1 := by exact_mod_cast hη
  obtain ⟨hin, hout⟩ := normalized_square_image_bounds E r hr η hη hzero hE
  let S : Set Plane := (fun y => y + E y) '' closedBall 0 r
  let F : Plane → Plane := fun x => b + L x
  have hlow := affine_closed_square_volume L b (mul_nonneg (sub_nonneg.mpr hη'.le) hr)
  have hupp := affine_closed_square_volume L b (mul_nonneg (by positivity : 0 ≤ 1 + (η : ℝ)) hr)
  have himage : F '' S = (fun y => b + L (y + E y)) '' closedBall 0 r := by
    simp only [F, S, image_image]
  dsimp only
  rw [← himage]
  constructor
  · calc
      _ = volume (F '' closedBall 0 ((1 - (η : ℝ)) * r)) := by rw [hlow]; congr 1; ring
      _ ≤ volume (F '' S) := measure_mono (image_mono hin)
  · calc
      _ ≤ volume (F '' closedBall 0 ((1 + (η : ℝ)) * r)) := measure_mono (image_mono hout)
      _ = _ := by rw [hupp]; congr 1; ring

private def skewGrid (p : Plane) : Plane := (p.1 + p.2, p.1 ^ 2 + p.2)

private def skewGridDerivative (p : Plane) : Plane →L[ℝ] Plane :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (X + Y).prod ((2 * p.1) • X + Y)

private theorem skewGrid_hasFDerivAt (p : Plane) : HasFDerivAt skewGrid (skewGridDerivative p) p := by
  have hx : HasFDerivAt (fun q : Plane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : Plane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  simpa [skewGrid, skewGridDerivative] using (hx.add hy).prodMk ((hx.pow 2).add hy)

private theorem skewGrid_det (p : Plane) : (skewGridDerivative p).det = 1 - 2 * p.1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ)]
  have hmatrix : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (skewGridDerivative p).toLinearMap = !![1, 1; 2 * p.1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [skewGridDerivative, LinearMap.toMatrix_apply,
      Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  rw [hmatrix, Matrix.det_fin_two_of]
  ring

private abbrev skewGridNeighborhood : Set Plane := Iio (1 / 2 : ℝ) ×ˢ univ

private abbrev skewGridRectangle : Set Plane := Icc (0 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) 1

private theorem skewGrid_injOn : InjOn skewGrid skewGridNeighborhood := by
  intro p hp q hq h
  have hp' : p.1 < 1 / 2 := hp.1
  have hq' : q.1 < 1 / 2 := hq.1
  have hu : p.1 + p.2 = q.1 + q.2 := congrArg Prod.fst h
  have hv : p.1 ^ 2 + p.2 = q.1 ^ 2 + q.2 := congrArg Prod.snd h
  have hmul : (p.1 - q.1) * (1 - p.1 - q.1) = 0 := by nlinarith
  have hfst : p.1 = q.1 := by
    rcases mul_eq_zero.mp hmul with hzero | hzero
    · linarith
    · linarith
  exact Prod.ext hfst (by linarith)

private theorem integral_unit_height (f : ℝ → ℝ) :
    ∫ p in skewGridRectangle, f p.1 = ∫ x in (0 : ℝ)..(1 / 4), f x := by
  calc
    _ = (∫ x in Icc (0 : ℝ) (1 / 4), f x) * ∫ y in Icc (0 : ℝ) 1, (1 : ℝ) := by
      simpa only [mul_one] using
        MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume) f (fun _ : ℝ => (1 : ℝ))
          (Icc 0 (1 / 4)) (Icc 0 1)
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      simp [Real.volume_Icc, Measure.real]

/-- The vector-valued grid map is injective on an open neighborhood of the
rectangle. Its image has area `3/16` and its `u-v` integral is `9/512`. -/
theorem skew_grid_planar_substitution :
    ContDiff ℝ 1 skewGrid ∧ IsOpen skewGridNeighborhood ∧
    skewGridRectangle ⊆ skewGridNeighborhood ∧ InjOn skewGrid skewGridNeighborhood ∧
    (∀ p, HasFDerivAt skewGrid (skewGridDerivative p) p ∧ (skewGridDerivative p).det = 1 - 2 * p.1) ∧
    (∀ p ∈ skewGridNeighborhood, 0 < (skewGridDerivative p).det) ∧
    IsCompact (skewGrid '' skewGridRectangle) ∧
    volume.real (skewGrid '' skewGridRectangle) = 3 / 16 ∧
    (∫ p in skewGrid '' skewGridRectangle, (p.1 - p.2 : ℝ)) = 9 / 512 := by
  have hsmooth : ContDiff ℝ 1 skewGrid := by unfold skewGrid; fun_prop
  have hrect : skewGridRectangle ⊆ skewGridNeighborhood := by
    intro p hp
    have hx : p.1 ≤ (1 : ℝ) / 4 := hp.1.2
    exact ⟨show p.1 < 1 / 2 by linarith, mem_univ _⟩
  have hpos (p : Plane) (hp : p ∈ skewGridNeighborhood) : 0 < (skewGridDerivative p).det := by
    rw [skewGrid_det]
    have hx : p.1 < (1 : ℝ) / 2 := hp.1
    linarith
  have hcompact : IsCompact (skewGrid '' skewGridRectangle) :=
    (isCompact_Icc.prod isCompact_Icc).image hsmooth.continuous
  have hmeas : MeasurableSet skewGridRectangle := measurableSet_Icc.prod measurableSet_Icc
  have hchange (g : Plane → ℝ) :
      ∫ p in skewGrid '' skewGridRectangle, g p =
        ∫ p in skewGridRectangle, (1 - 2 * p.1) * g (skewGrid p) := by
    letI : (volume : Measure Plane).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hmeas
      (fun p _ => (skewGrid_hasFDerivAt p).hasFDerivWithinAt) (skewGrid_injOn.mono hrect)]
    apply setIntegral_congr_fun hmeas
    intro p hp
    change |(skewGridDerivative p).det| • g (skewGrid p) = (1 - 2 * p.1) * g (skewGrid p)
    rw [abs_of_pos (hpos p (hrect hp)), skewGrid_det, smul_eq_mul]
  have hderiv (x : ℝ) : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * x) x := by
    simpa using (hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)
  refine ⟨hsmooth, isOpen_Iio.prod isOpen_univ, hrect, skewGrid_injOn,
    fun p => ⟨skewGrid_hasFDerivAt p, skewGrid_det p⟩, hpos, hcompact, ?_, ?_⟩
  · calc
      _ = ∫ _p in skewGrid '' skewGridRectangle, (1 : ℝ) := by simp
      _ = ∫ p in skewGridRectangle, (1 - 2 * p.1) := by
        simpa only [mul_one] using hchange (fun _ => 1)
      _ = ∫ x in (0 : ℝ)..(1 / 4), (1 - 2 * x) := integral_unit_height (fun x => 1 - 2 * x)
      _ = _ := by
        have hcont : Continuous (fun x : ℝ => 1 - 2 * x) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
          (hcont.intervalIntegrable _ _)]
        norm_num
  · rw [hchange]
    have hweight (p : Plane) :
        (1 - 2 * p.1) * ((skewGrid p).1 - (skewGrid p).2) = (p.1 - p.1 ^ 2) * (1 - 2 * p.1) := by
      simp only [skewGrid]
      ring
    simp only [hweight]
    rw [integral_unit_height (fun x => (x - x ^ 2) * (1 - 2 * x))]
    have hprimitive (x : ℝ) : HasDerivAt (fun s : ℝ => (s - s ^ 2) ^ 2 / 2)
        ((x - x ^ 2) * (1 - 2 * x)) x := by
      convert ((hderiv x).pow 2).div_const 2 using 1
      ring
    have hcont : Continuous (fun x : ℝ => (x - x ^ 2) * (1 - 2 * x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprimitive x)
      (hcont.intervalIntegrable _ _)]
    norm_num

/-- A finite cover by axis-parallel squares of common positive side length
can have arbitrarily small sum of square areas. -/
def HasArbitrarilySmallSquareCovers (S : Set (ℝ × ℝ)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (n : ℕ) (center : Fin n → ℝ × ℝ) (side : ℝ),
    0 < side ∧ S ⊆ ⋃ i, closedBall (center i) (side / 2) ∧ (n : ℝ) * side ^ 2 < ε

/-- A bounded planar set has Jordan area zero if it admits finite open
rectangle covers with arbitrarily small sums of areas. -/
def HasJordanZeroArea (S : Set (ℝ × ℝ)) : Prop :=
  Bornology.IsBounded S ∧ ∀ ε > (0 : ℝ), ∃ (n : ℕ) (a b c d : Fin n → ℝ),
    (∀ i, a i < b i ∧ c i < d i) ∧ S ⊆ ⋃ i, Ioo (a i) (b i) ×ˢ Ioo (c i) (d i) ∧
    (∑ i, (b i - a i) * (d i - c i)) < ε

private theorem jordan_zero_area_of_small_square_covers {S : Set (ℝ × ℝ)}
    (hbounded : Bornology.IsBounded S) (hS : HasArbitrarilySmallSquareCovers S) :
    HasJordanZeroArea S := by
  refine ⟨hbounded, ?_⟩
  intro ε hε
  obtain ⟨n, center, side, hs, hcover, harea⟩ := hS (ε / 4) (by positivity)
  refine ⟨n, fun i => (center i).1 - side, fun i => (center i).1 + side,
    fun i => (center i).2 - side, fun i => (center i).2 + side, ?_, hcover.trans ?_, ?_⟩
  · intro i
    constructor <;> linarith
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hi
    exact mem_iUnion.mpr ⟨i, ⟨⟨by linarith [hi.1.1], by linarith [hi.1.2]⟩,
      ⟨by linarith [hi.2.1], by linarith [hi.2.2]⟩⟩⟩
  · have heq (i : Fin n) : ((center i).1 + side - ((center i).1 - side)) *
        ((center i).2 + side - ((center i).2 - side)) = 4 * side ^ 2 := by ring
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith

/-- Subdivide `[0,1]` into `n+1` equal intervals. Their midpoint images
give a square cover of a Lipschitz curve with the stated radii. -/
theorem unit_interval_lipschitz_image_square_cover (γ : ℝ → Plane) {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc 0 1)) (n : ℕ) :
    γ '' Icc 0 1 ⊆ ⋃ i : Fin (n + 1),
      closedBall (γ (((i.val : ℝ) + 1 / 2) / (n + 1))) ((K : ℝ) / (2 * (n + 1))) := by
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  rintro _ ⟨t, ht, rfl⟩
  have hcell : ∃ i : Fin (n + 1), (i.val : ℝ) / N ≤ t ∧ t ≤ ((i.val : ℝ) + 1) / N := by
    by_cases hlast : t = 1
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_, ?_⟩
      · rw [hlast, div_le_iff₀ hN, one_mul]
        change (n : ℝ) ≤ (n : ℝ) + 1
        linarith
      · rw [hlast, le_div_iff₀ hN, one_mul]
    · let j := ⌊t * N⌋₊
      have htN : 0 ≤ t * N := mul_nonneg ht.1 hN.le
      have hj : j < n + 1 := by
        refine (Nat.floor_lt htN).2 ?_
        push_cast
        simpa only [N, one_mul] using mul_lt_mul_of_pos_right (lt_of_le_of_ne ht.2 hlast) hN
      refine ⟨⟨j, hj⟩, (div_le_iff₀ hN).2 (Nat.floor_le htN), ?_⟩
      exact (le_div_iff₀ hN).2 (Nat.lt_floor_add_one (t * N)).le
  obtain ⟨i, hlo, hhi⟩ := hcell
  let c : ℝ := ((i.val : ℝ) + 1 / 2) / N
  have hc : c ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [c]; positivity, (div_le_iff₀ hN).2 ?_⟩
    have hi' : (i.val : ℝ) + 1 ≤ N := by
      have hj : i.val ≤ n := Nat.le_of_lt_succ i.isLt
      dsimp [N]
      linarith [(Nat.cast_le.mpr hj : (i.val : ℝ) ≤ (n : ℝ))]
    change (i.val : ℝ) + 1 / 2 ≤ 1 * N
    linarith
  have hcN : c * N = (i.val : ℝ) + 1 / 2 := div_mul_cancel₀ _ hN.ne'
  have hdist : dist t c ≤ (1 / 2) / N := by
    have hleft := (div_le_iff₀ hN).mp hlo
    have hright := (le_div_iff₀ hN).mp hhi
    rw [Real.dist_eq, abs_le]
    constructor
    · rw [← neg_div, div_le_iff₀ hN, sub_mul, hcN]
      linarith
    · rw [le_div_iff₀ hN, sub_mul, hcN]
      linarith
  refine mem_iUnion.mpr ⟨i, ?_⟩
  change dist (γ t) (γ c) ≤ (K : ℝ) / (2 * N)
  calc
    _ ≤ (K : ℝ) * dist t c := hγ.dist_le_mul t ht c hc
    _ ≤ (K : ℝ) * ((1 / 2) / N) := mul_le_mul_of_nonneg_left hdist K.coe_nonneg
    _ = _ := by field_simp

private theorem small_square_covers_of_lipschitz_curve (γ : ℝ → Plane) {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc 0 1)) : HasArbitrarilySmallSquareCovers (γ '' Icc 0 1) := by
  intro ε hε
  let M : ℝ≥0 := K + 1
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  have hKM : K ≤ M := by dsimp [M]; exact le_add_of_nonneg_right (zero_le _)
  obtain ⟨n, hn⟩ := exists_nat_gt ((M : ℝ) ^ 2 / ε)
  have hn' : (M : ℝ) ^ 2 / ε < (n : ℝ) + 1 := by linarith
  have hN : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨n + 1, fun i => γ (((i.val : ℝ) + 1 / 2) / (n + 1)),
    (M : ℝ) / (n + 1), div_pos hM hN, ?_, ?_⟩
  · simpa only [div_div, mul_comm _ (2 : ℝ)] using
      unit_interval_lipschitz_image_square_cover γ (hγ.weaken hKM) n
  · push_cast
    have heq : ((n : ℝ) + 1) * ((M : ℝ) / (n + 1)) ^ 2 = (M : ℝ) ^ 2 / (n + 1) := by
      field_simp
    rw [heq, div_lt_iff₀ hN]
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn'

private def parabolaCurve (t : ℝ) : Plane := (t, t ^ 2)

private theorem parabola_lipschitz : LipschitzOnWith 2 parabolaCurve (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [parabolaCurve, parabolaCurve, Prod.dist_eq]
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  have hxy0 : 0 ≤ x + y := add_nonneg hx.1 hy.1
  have hxy2 : x + y ≤ 2 := by linarith [hx.2, hy.2]
  apply max_le
  · linarith [abs_nonneg (x - y)]
  · rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul, abs_of_nonneg hxy0]
    calc
      _ ≤ |x - y| * 2 := mul_le_mul_of_nonneg_left hxy2 (abs_nonneg _)
      _ = _ := mul_comm _ _

/-- The parabola segment admits the textbook `n+1` square cover with side
length `2/(n+1)`. A continuously differentiable image of it admits square
covers of arbitrarily small total area. -/
theorem parabola_and_c1_image_have_small_square_covers (T : Plane → Plane) {U : Set Plane}
    (hU : IsOpen U) (hcontain : parabolaCurve '' Icc 0 1 ⊆ U) (hT : ContDiffOn ℝ 1 T U) :
    (∀ n : ℕ, parabolaCurve '' Icc 0 1 ⊆ ⋃ i : Fin (n + 1),
      closedBall (parabolaCurve (((i.val : ℝ) + 1 / 2) / (n + 1))) (1 / (n + 1))) ∧
    HasJordanZeroArea (parabolaCurve '' Icc 0 1) ∧
    HasJordanZeroArea (T '' (parabolaCurve '' Icc 0 1)) := by
  have hγ : ContDiff ℝ 1 parabolaCurve := by unfold parabolaCurve; fun_prop
  have hcomp : ContDiffOn ℝ 1 (T ∘ parabolaCurve) (Icc 0 1) := by
    intro t ht
    have htU : parabolaCurve t ∈ U := hcontain (mem_image_of_mem _ ht)
    exact ((hT.contDiffAt (hU.mem_nhds htU)).comp t hγ.contDiffAt).contDiffWithinAt
  obtain ⟨K, hLip⟩ := hcomp.exists_lipschitzOnWith (by decide) (convex_Icc 0 1) isCompact_Icc
  have hparabola := isCompact_Icc.image hγ.continuous (s := Icc (0 : ℝ) 1)
  have hcompact := isCompact_Icc.image_of_continuousOn hcomp.continuousOn
  refine ⟨?_, jordan_zero_area_of_small_square_covers hparabola.isBounded
    (small_square_covers_of_lipschitz_curve _ parabola_lipschitz), ?_⟩
  · intro n
    have hN : 0 < (n : ℝ) + 1 := by positivity
    have hrad : ((2 : ℝ≥0) : ℝ) / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      simp only [NNReal.coe_ofNat]
      field_simp
    simpa only [hrad] using unit_interval_lipschitz_image_square_cover parabolaCurve parabola_lipschitz n
  · rw [image_image]
    exact jordan_zero_area_of_small_square_covers hcompact.isBounded (small_square_covers_of_lipschitz_curve _ hLip)

end

end MathLibrary.Analysis

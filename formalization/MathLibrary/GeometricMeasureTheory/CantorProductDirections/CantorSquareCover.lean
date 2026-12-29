import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareGeometry

open Filter Metric MeasureTheory Set MathLibrary.Analysis.Whitney
open scoped ENNReal NNReal Topology

namespace MathLibrary.GeometricMeasureTheory

private abbrev Word (n : ℕ) := Fin n → Bool

/-- A pair of level words specifies the product of the two corresponding
cylinders in the Cantor square.

Math Workspace anchor: h-13dd066e1e3c4165
-/
noncomputable def cantorSquareCylinder {n : ℕ} (w : Word n × Word n) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ cantorWordCylinder w.1 ∧ p 1 ∈ cantorWordCylinder w.2}

/-- All pairs of level words cover the actual Euclidean Cantor square.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_level_cover (n : ℕ) :
    (⋃ w : Word n × Word n, cantorSquareCylinder w) = cantorSquare := by
  ext p
  constructor
  · intro hp
    obtain ⟨w, hw⟩ := mem_iUnion.1 hp
    exact ⟨hw.1.1,hw.2.1⟩
  · intro hp
    obtain ⟨w,hw⟩ := mem_iUnion.1 ((cantor_level_cylinders_cover n).symm ▸ hp.1)
    obtain ⟨v,hv⟩ := mem_iUnion.1 ((cantor_level_cylinders_cover n).symm ▸ hp.2)
    exact mem_iUnion.2 ⟨(w,v),hw,hv⟩

private theorem cantorWordCylinder_ediam_aux {n : ℕ} (w : Word n) :
    ediam (cantorWordCylinder w) = ENNReal.ofReal ((3⁻¹ : ℝ)^n) := by
  simpa only [cantorWordCylinder, List.length_ofFn] using ediam_cantor_cylinder (List.ofFn w)

private theorem cantorWordCylinder_width {n : ℕ} (w : Word n) :
    cantorPrefixValue 3 (List.ofFn w) 1 - cantorPrefixValue 3 (List.ofFn w) 0 = (3⁻¹ : ℝ)^n := by
  calc
    _ = (3⁻¹ : ℝ)^(List.ofFn w).length := by
      rw [cantor_prefix_three_eq_digit_sum (List.ofFn w) 1, cantor_prefix_three_eq_digit_sum (List.ofFn w) 0]
      ring
    _ = _ := by rw [List.length_ofFn]

/-- Each product cylinder has exact Euclidean diameter (sqrt2\,3^{-n}),
attained by the diagonal pair of endpoints.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem ediam_cantorSquareCylinder {n : ℕ} (w : Word n × Word n) :
    ediam (cantorSquareCylinder w) = ENNReal.ofReal (√(2 : ℝ) * (3⁻¹ : ℝ)^n) := by
  let q := (3⁻¹ : ℝ)^n
  have hq : 0 ≤ q := by positivity
  have hRadius : 0 ≤ √(2 : ℝ) * q := by positivity
  have hRoot : √(q^2 + q^2) = √(2 : ℝ) * q := by
    rw [show q^2 + q^2 = 2*q^2 by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hq]
  have hLine (v : Word n) {x y : ℝ} (hx : x ∈ cantorWordCylinder v) (hy : y ∈ cantorWordCylinder v) :
      dist x y ≤ q := by
    have h := edist_le_ediam_of_mem hx hy
    rwa [cantorWordCylinder_ediam_aux, edist_dist, ENNReal.ofReal_le_ofReal_iff hq] at h
  apply le_antisymm
  · apply ediam_le_of_forall_dist_le
    intro x hx y hy
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← hRoot]
    exact Real.sqrt_le_sqrt (add_le_add
      (pow_le_pow_left₀ dist_nonneg (hLine w.1 hx.1 hy.1) 2)
      (pow_le_pow_left₀ dist_nonneg (hLine w.2 hx.2 hy.2) 2))
  · obtain ⟨hx₀,hx₁⟩ := cantor_cylinder_endpoints_mem (List.ofFn w.1)
    obtain ⟨hy₀,hy₁⟩ := cantor_cylinder_endpoints_mem (List.ofFn w.2)
    let u := euclideanPlaneOfPair (cantorPrefixValue 3 (List.ofFn w.1) 1,
      cantorPrefixValue 3 (List.ofFn w.2) 1)
    let v := euclideanPlaneOfPair (cantorPrefixValue 3 (List.ofFn w.1) 0,
      cantorPrefixValue 3 (List.ofFn w.2) 0)
    have hu : u ∈ cantorSquareCylinder w := ⟨hx₁,hy₁⟩
    have hv : v ∈ cantorSquareCylinder w := ⟨hx₀,hy₀⟩
    have hD (a : Word n) : dist (cantorPrefixValue 3 (List.ofFn a) 1)
        (cantorPrefixValue 3 (List.ofFn a) 0) = q := by
      rw [Real.dist_eq, cantorWordCylinder_width, abs_of_nonneg hq]
    have hUV : dist u v = √(2 : ℝ) * q := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      change √((dist (cantorPrefixValue 3 (List.ofFn w.1) 1) (cantorPrefixValue 3 (List.ofFn w.1) 0))^2 +
        (dist (cantorPrefixValue 3 (List.ofFn w.2) 1) (cantorPrefixValue 3 (List.ofFn w.2) 0))^2) = _
      rw [hD,hD,hRoot]
    have h := edist_le_ediam_of_mem hu hv
    rwa [edist_dist,hUV] at h

/-- The (4^n) product cylinders give the exact cost at each level.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_level_cost (t : ℝ) (n : ℕ) :
    (∑ w : Word n × Word n, ediam (cantorSquareCylinder w)^t) =
      ENNReal.ofReal ((√(2 : ℝ))^t * (4 * (3⁻¹ : ℝ)^t)^n) := by
  have hCard : Fintype.card (Word n × Word n) = 4^n := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← mul_pow]
    norm_num
  have hCount : ENNReal.ofReal ((4 : ℝ)^n) = (4 : ℝ≥0∞)^n := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ENNReal.ofReal_natCast (4^n)
  have hPow : (((3⁻¹ : ℝ)^n)^t) = ((3⁻¹ : ℝ)^t)^n := by
    calc
      _ = (3⁻¹ : ℝ)^((n : ℝ) * t) := by rw [Real.rpow_mul (by positivity),Real.rpow_natCast]
      _ = (3⁻¹ : ℝ)^(t*(n : ℝ)) := by rw [mul_comm]
      _ = _ := by rw [Real.rpow_mul (by positivity),Real.rpow_natCast]
  calc
    _ = ENNReal.ofReal ((4 : ℝ)^n * ((√(2 : ℝ)) * (3⁻¹ : ℝ)^n)^t) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4^n),hCount,
        ← ENNReal.ofReal_rpow_of_pos (by positivity)]
      simp only [ediam_cantorSquareCylinder, Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat]
    _ = _ := by
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),hPow,mul_pow]
      congr 1
      ring

/-- Above the critical dimension, the actual level cover costs decay to zero.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_level_cost_tendsto_zero {t : ℝ} (ht : 2 * cantorCriticalExponent < t) :
    Tendsto (fun n : ℕ => ∑ w : Word n × Word n, ediam (cantorSquareCylinder w)^t) atTop (𝓝 0) := by
  have hFour : (3 : ℝ)^(2 * cantorCriticalExponent) = 4 := by
    rw [two_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 3), three_rpow_cantor_critical_exponent]
    norm_num
  have hPow : (4 : ℝ) < (3 : ℝ)^t := by
    rw [← hFour]
    exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).2 ht
  have hFactor : (4 * (3⁻¹ : ℝ)^t) < 1 := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).2 hPow
  have hLim : Tendsto (fun n : ℕ => (√(2 : ℝ))^t * (4 * (3⁻¹ : ℝ)^t)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hFactor)
  simpa only [cantorSquare_level_cost, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hLim

private theorem cantorSquare_level_scale_bound (t : ℝ) (n : ℕ) {δ : ℝ≥0∞}
    (hδ : ENNReal.ofReal (√(2 : ℝ) * (3⁻¹ : ℝ)^n) ≤ δ) :
    OuterMeasure.mkMetric'.pre (fun U : Set (EuclideanSpace ℝ (Fin 2)) => ediam U ^ t) δ cantorSquare ≤
      ENNReal.ofReal ((√(2 : ℝ))^t * (4 * (3⁻¹ : ℝ)^t)^n) := by
  let m := OuterMeasure.mkMetric'.pre (fun U : Set (EuclideanSpace ℝ (Fin 2)) => ediam U ^ t) δ
  calc
    m cantorSquare = m (⋃ w : Word n × Word n, cantorSquareCylinder w) := by
      rw [cantorSquare_level_cover n]
    _ ≤ ∑ w : Word n × Word n, m (cantorSquareCylinder w) := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := m) (fun w : Word n × Word n => cantorSquareCylinder w))
    _ ≤ ∑ w : Word n × Word n, ediam (cantorSquareCylinder w)^t :=
      Finset.sum_le_sum fun w _ => OuterMeasure.mkMetric'.pre_le
        (show ediam (cantorSquareCylinder w) ≤ δ by rwa [ediam_cantorSquareCylinder])
    _ = _ := cantorSquare_level_cost t n

private theorem cantorSquare_level_size_tendsto :
    Tendsto (fun n : ℕ => ENNReal.ofReal (√(2 : ℝ) * (3⁻¹ : ℝ)^n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => √(2 : ℝ) * (3⁻¹ : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num))
  simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h

/-- The product covers give a finite Hausdorff measure at exponent (2s)
and thus the upper dimension bound.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_dim_upper : dimH cantorSquare ≤ ENNReal.ofReal (2 * cantorCriticalExponent) := by
  let t := 2 * cantorCriticalExponent
  have hCost : 4 * (3⁻¹ : ℝ)^t = 1 := by
    dsimp only [t]
    rw [two_mul,Real.rpow_add (by norm_num : (0 : ℝ) < 3⁻¹),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),three_rpow_cantor_critical_exponent]
    norm_num
  have hMeasure : μH[t] cantorSquare ≤ ENNReal.ofReal ((√(2 : ℝ))^t) := by
    simp only [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric,
      OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
    refine iSup₂_le fun δ hδ => ?_
    obtain ⟨n, hn⟩ := (cantorSquare_level_size_tendsto.eventually (Iio_mem_nhds hδ)).exists
    simpa only [hCost,one_pow,mul_one] using cantorSquare_level_scale_bound t n hn.le
  have hNonneg : 0 ≤ t := mul_nonneg zero_le_two cantor_critical_exponent_pos.le
  change dimH cantorSquare ≤ ENNReal.ofReal t
  rw [ENNReal.ofReal_eq_coe_nnreal hNonneg]
  exact dimH_le_of_hausdorffMeasure_ne_top (by
    change μH[t] cantorSquare ≠ ∞
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMeasure)

end MathLibrary.GeometricMeasureTheory

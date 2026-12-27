import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis.CylinderParameterization

open Filter MeasureTheory Set
open scoped ENNReal Real RealInnerProductSpace Topology

noncomputable section

local notation "Space" => EuclideanSpace ℝ (Fin 3)

def point (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

/-- The original angle-height parametrization, with an ordinary Euclidean target. -/
def cylinder (R : ℝ) (p : ℝ × ℝ) : Space :=
  point (R * Real.cos p.1) (R * Real.sin p.1) p.2

def angleDomain (H : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 (2 * π) ×ˢ Ioo 0 H

def doubleDomain (H : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 (4 * π) ×ˢ Ioo 0 H

def seam (R H : ℝ) : Set Space := (fun v => cylinder R (0, v)) '' Ioo 0 H

def lateralSurface (R H : ℝ) : Set Space := cylinder R '' doubleDomain H

def parameterFiber (R H : ℝ) (q : Space) : Set (ℝ × ℝ) :=
  {p ∈ doubleDomain H | cylinder R p = q}

def angleColumn (R u : ℝ) : Space := point (-(R * Real.sin u)) (R * Real.cos u) 0

def heightColumn : Space := point 0 0 1

def differential (R u : ℝ) : (ℝ × ℝ) →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (angleColumn R u) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight heightColumn

theorem differential_apply (R u : ℝ) (h : ℝ × ℝ) :
    differential R u h = point (h.1 * (-(R * Real.sin u))) (h.1 * (R * Real.cos u)) h.2 := by
  ext i
  fin_cases i <;> simp [differential, angleColumn, heightColumn, point]

theorem hasStrictFDerivAt_cylinder (R : ℝ) (p : ℝ × ℝ) :
    HasStrictFDerivAt (cylinder R) (differential R p.1) p := by
  apply (hasStrictFDerivAt_piLp 2).mpr
  intro i
  fin_cases i
  · have h := ((Real.hasStrictDerivAt_cos p.1).const_mul R).comp_hasStrictFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
    convert h using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [differential_apply, point, mul_comm]
  · have h := ((Real.hasStrictDerivAt_sin p.1).const_mul R).comp_hasStrictFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
    convert h using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [differential_apply, point, mul_comm]
  · convert (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt (x := p) using 1
    apply ContinuousLinearMap.ext
    intro x
    simp [differential_apply, point]

private theorem norm_sq_point (x y z : ℝ) : ‖point x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [point]

private theorem angleColumn_norm_sq (R u : ℝ) : ‖angleColumn R u‖ ^ 2 = R ^ 2 := by
  rw [angleColumn, norm_sq_point]
  calc
    _ = R ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
    _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

private theorem angleColumn_inner_heightColumn (R u : ℝ) :
    ⟪angleColumn R u, heightColumn⟫ = 0 := by
  simp [angleColumn, heightColumn, PiLp.inner_apply, Fin.sum_univ_three, point]

/-- The Jacobian is the square root of the Gram determinant of the true derivative columns. -/
def gramFactor (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  let D := fderiv ℝ (cylinder R) p
  Real.sqrt (‖D (1, 0)‖ ^ 2 * ‖D (0, 1)‖ ^ 2 - ⟪D (1, 0), D (0, 1)⟫ ^ 2)

/-- Math Workspace anchor: h-bb37e9fbb6cfcef6
-/
theorem gramFactor_eq_radius {R : ℝ} (hR : 0 ≤ R) (p : ℝ × ℝ) : gramFactor R p = R := by
  have hAngle : differential R p.1 (1, 0) = angleColumn R p.1 := by
    simp [differential_apply, angleColumn]
  have hHeight : differential R p.1 (0, 1) = heightColumn := by
    simp [differential_apply, heightColumn]
  rw [gramFactor, (hasStrictFDerivAt_cylinder R p).hasFDerivAt.fderiv, hAngle, hHeight,
    angleColumn_norm_sq, angleColumn_inner_heightColumn, heightColumn, norm_sq_point]
  norm_num [Real.sqrt_sq hR]

/-- The exact ambiguity of two parameters is an integer full turn and an equal height. -/
theorem cylinder_eq_iff {R : ℝ} (hR : R ≠ 0) (p q : ℝ × ℝ) :
    cylinder R p = cylinder R q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 = q.1 + (k : ℝ) * (2 * π) := by
  constructor
  · intro h
    have hCos : Real.cos p.1 = Real.cos q.1 :=
      mul_left_cancel₀ hR (by simpa [cylinder, point] using congrArg (fun x : Space => x 0) h)
    have hSin : Real.sin p.1 = Real.sin q.1 :=
      mul_left_cancel₀ hR (by simpa [cylinder, point] using congrArg (fun x : Space => x 1) h)
    have hZ : p.2 = q.2 := by simpa [cylinder, point] using congrArg (fun x : Space => x 2) h
    have hCosSub : Real.cos (p.1 - q.1) = 1 := by
      rw [Real.cos_sub, hCos, hSin]
      nlinarith only [Real.sin_sq_add_cos_sq q.1]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hCosSub
    exact ⟨hZ, k, by linarith⟩
  · rintro ⟨hZ, k, hk⟩
    simp [cylinder, hZ, hk, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem cylinder_add_turn (R u v : ℝ) :
    cylinder R (u + 2 * π, v) = cylinder R (u, v) := by
  simp [cylinder, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem injOn_single_turn {R H : ℝ} (hR : R ≠ 0) : InjOn (cylinder R) (angleDomain H) := by
  rintro p ⟨hp, _⟩ q ⟨hq, _⟩ heq
  obtain ⟨hZ, k, hk⟩ := (cylinder_eq_iff hR p q).mp heq
  have hPeriod : 0 < 2 * π := by positivity
  have hLower : (-1 : ℝ) < (k : ℝ) := by
    apply (mul_lt_mul_iff_of_pos_right hPeriod).mp
    linarith [hp.1, hq.2]
  have hUpper : (k : ℝ) < 1 := by
    apply (mul_lt_mul_iff_of_pos_right hPeriod).mp
    linarith [hp.2, hq.1]
  have hl : (-1 : ℤ) < k := by exact_mod_cast hLower
  have hu : k < 1 := by exact_mod_cast hUpper
  have hkZero : k = 0 := by omega
  rw [hkZero, Int.cast_zero, zero_mul, add_zero] at hk
  exact Prod.ext hk hZ

theorem fiber_off_seam {R H u v : ℝ} (hR : R ≠ 0) (hu : u ∈ Ioo 0 (2 * π)) (hv : v ∈ Ioo 0 H) :
    parameterFiber R H (cylinder R (u, v)) = {(u, v), (u + 2 * π, v)} := by
  ext p
  change (p ∈ doubleDomain H ∧ cylinder R p = cylinder R (u, v)) ↔
    p ∈ ({(u, v), (u + 2 * π, v)} : Set (ℝ × ℝ))
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hp, _⟩, heq⟩
    obtain ⟨hZ, k, hk⟩ := (cylinder_eq_iff hR p (u, v)).mp heq
    have hPeriod : 0 < 2 * π := by positivity
    have hLower : (-1 : ℝ) < (k : ℝ) := by
      apply (mul_lt_mul_iff_of_pos_right hPeriod).mp
      linarith [hp.1, hu.2]
    have hUpper : (k : ℝ) < 2 := by
      apply (mul_lt_mul_iff_of_pos_right hPeriod).mp
      linarith [hp.2, hu.1]
    have hl : (-1 : ℤ) < k := by exact_mod_cast hLower
    have hhi : k < 2 := by exact_mod_cast hUpper
    have hCases : k = 0 ∨ k = 1 := by omega
    rcases hCases with hZero | hOne
    · rw [hZero, Int.cast_zero, zero_mul, add_zero] at hk
      exact Or.inl (Prod.ext hk hZ)
    · rw [hOne, Int.cast_one, one_mul] at hk
      exact Or.inr (Prod.ext hk hZ)
  · rintro (rfl | rfl)
    · exact ⟨⟨⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩, hv⟩, rfl⟩
    · exact ⟨⟨⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩, hv⟩,
        cylinder_add_turn R u v⟩

theorem fiber_at_seam {R H v : ℝ} (hR : R ≠ 0) (hv : v ∈ Ioo 0 H) :
    parameterFiber R H (cylinder R (0, v)) = {(2 * π, v)} := by
  ext p
  change (p ∈ doubleDomain H ∧ cylinder R p = cylinder R (0, v)) ↔
    p ∈ ({(2 * π, v)} : Set (ℝ × ℝ))
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨⟨hp, _⟩, heq⟩
    obtain ⟨hZ, k, hk⟩ := (cylinder_eq_iff hR p (0, v)).mp heq
    have hPeriod : 0 < 2 * π := by positivity
    have hLower : (0 : ℝ) < (k : ℝ) := by
      apply (mul_lt_mul_iff_of_pos_right hPeriod).mp
      linarith [hp.1]
    have hUpper : (k : ℝ) < 2 := by
      apply (mul_lt_mul_iff_of_pos_right hPeriod).mp
      linarith [hp.2]
    have hl : (0 : ℤ) < k := by exact_mod_cast hLower
    have hu : k < 2 := by exact_mod_cast hUpper
    have hkOne : k = 1 := by omega
    rw [hkOne, Int.cast_one, one_mul] at hk
    exact Prod.ext (by linarith) hZ
  · rintro rfl
    exact ⟨⟨⟨by positivity, by linarith [Real.pi_pos]⟩, hv⟩,
      by simpa only [zero_add] using cylinder_add_turn R 0 v⟩

theorem lateral_eq_union (R H : ℝ) :
    lateralSurface R H = cylinder R '' angleDomain H ∪ seam R H := by
  ext q
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rcases lt_trichotomy u (2 * π) with hLeft | hExact | hRight
    · exact Or.inl ⟨(u, v), ⟨⟨hu.1, hLeft⟩, hv⟩, rfl⟩
    · exact Or.inr ⟨v, hv, by
        rw [hExact]
        simpa only [zero_add] using (cylinder_add_turn R 0 v).symm⟩
    · have hArg : u - 2 * π ∈ Ioo 0 (2 * π) := ⟨by linarith, by linarith [hu.2]⟩
      have hTurn := cylinder_add_turn R (u - 2 * π) v
      rw [sub_add_cancel] at hTurn
      exact Or.inl ⟨(u - 2 * π, v), ⟨hArg, hv⟩, hTurn.symm⟩
  · rintro (⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨(u, v), ⟨⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩, hv⟩, rfl⟩
    · exact ⟨(2 * π, v), ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, hv⟩,
        by simpa only [zero_add] using cylinder_add_turn R 0 v⟩

theorem fiber_outside {R H : ℝ} {q : Space} (hq : q ∉ lateralSurface R H) :
    parameterFiber R H q = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro p ⟨hp, hEq⟩
  exact hq ⟨p, hp, hEq⟩

/-- Math Workspace anchor: h-bb37e9fbb6cfcef6
-/
theorem encard_fiber_at_seam {R H : ℝ} {q : Space} (hR : R ≠ 0) (hq : q ∈ seam R H) :
    (parameterFiber R H q).encard = 1 := by
  rcases hq with ⟨v, hv, rfl⟩
  rw [fiber_at_seam hR hv, encard_singleton]

/-- Math Workspace anchor: h-bb37e9fbb6cfcef6
-/
theorem encard_fiber_off_seam {R H : ℝ} {q : Space} (hR : R ≠ 0)
    (hq : q ∈ lateralSurface R H) (hOff : q ∉ seam R H) :
    (parameterFiber R H q).encard = 2 := by
  rw [lateral_eq_union] at hq
  rcases hq with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ | hSeam
  · rw [fiber_off_seam hR hu hv]
    apply encard_pair
    intro h
    have hx : u = u + 2 * π := congrArg Prod.fst h
    linarith [Real.pi_pos]
  · exact (hOff hSeam).elim

/-- The two turns cover the entire lateral surface at the prescribed open heights. -/
theorem lateral_eq_radial {R : ℝ} (hR : 0 < R) (H : ℝ) :
    lateralSurface R H = {q : Space | (q 0) ^ 2 + (q 1) ^ 2 = R ^ 2 ∧ q 2 ∈ Ioo 0 H} := by
  ext q
  constructor
  · rintro ⟨⟨u, v⟩, ⟨_, hv⟩, rfl⟩
    change (R * Real.cos u) ^ 2 + (R * Real.sin u) ^ 2 = R ^ 2 ∧ v ∈ Ioo 0 H
    refine ⟨?_, hv⟩
    calc
      _ = R ^ 2 * (Real.sin u ^ 2 + Real.cos u ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · rintro ⟨hRadial, hHeight⟩
    let z : ℂ := ⟨q 0, q 1⟩
    have hNorm : ‖z‖ = R := by
      apply (sq_eq_sq₀ (norm_nonneg z) hR.le).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      change q 0 * q 0 + q 1 * q 1 = R ^ 2
      simpa only [pow_two] using hRadial
    have hCos : R * Real.cos (Complex.arg z) = q 0 := by
      rw [← hNorm]
      exact Complex.norm_mul_cos_arg z
    have hSin : R * Real.sin (Complex.arg z) = q 1 := by
      rw [← hNorm]
      exact Complex.norm_mul_sin_arg z
    have hAngle : Complex.arg z + 2 * π ∈ Ioo 0 (4 * π) :=
      ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
        by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
    refine ⟨(Complex.arg z + 2 * π, q 2), ⟨hAngle, hHeight⟩, ?_⟩
    ext i
    fin_cases i <;> simp [cylinder, point, Real.cos_add_two_pi, Real.sin_add_two_pi, hCos, hSin]

theorem measurableSet_lateralSurface {R : ℝ} (hR : 0 < R) (H : ℝ) :
    MeasurableSet (lateralSurface R H) := by
  rw [lateral_eq_radial hR]
  have hCoordinate (i : Fin 3) : Continuous (fun q : Space => q i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).continuous
  exact (measurableSet_eq_fun (((hCoordinate 0).pow 2).add ((hCoordinate 1).pow 2)).measurable
    measurable_const).inter (measurableSet_Ioo.preimage (hCoordinate 2).measurable)

private theorem seamLine_isometry (R : ℝ) : Isometry (fun v : ℝ => point R 0 v) := by
  apply Isometry.of_dist_eq
  intro v w
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [point, Real.sqrt_sq (dist_nonneg : 0 ≤ dist v w)]

/-- Math Workspace anchor: h-bb37e9fbb6cfcef6
-/
theorem seam_area_zero (R H : ℝ) : μHE[2] (seam R H) = 0 := by
  have hLine : (fun v : ℝ => cylinder R (0, v)) = (fun v : ℝ => point R 0 v) := by
    funext v
    simp [cylinder]
  rw [seam, hLine, (seamLine_isometry R).euclideanHausdorffMeasure_image]
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (by norm_num : (1 : ℕ) < 2)
      (Ioo (0 : ℝ) H) with hNull | hTop
  · exact hNull
  · have hVolume : (μHE[1] : Measure ℝ) = volume := by
      simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
    rw [hVolume, Real.volume_Ioo] at hTop
    exact (ENNReal.ofReal_ne_top hTop).elim

theorem ae_encard_fiber_eq_two {R H : ℝ} (hR : 0 < R) :
    ∀ᵐ q ∂(μHE[2] : Measure Space).restrict (lateralSurface R H),
      (parameterFiber R H q).encard = 2 := by
  have hOff : ∀ᵐ q : Space ∂μHE[2], q ∉ seam R H :=
    measure_eq_zero_iff_ae_notMem.mp (seam_area_zero R H)
  filter_upwards [ae_restrict_of_ae hOff,
    ae_restrict_mem (μ := (μHE[2] : Measure Space)) (measurableSet_lateralSurface hR H)] with q hSeam hSurface
  exact encard_fiber_off_seam hR.ne' hSurface hSeam

theorem integral_gramFactor {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (∫ p in doubleDomain H, gramFactor R p) = 4 * π * R * H := by
  simp_rw [gramFactor_eq_radius hR.le]
  rw [setIntegral_const, measureReal_def, doubleDomain, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * π), ENNReal.toReal_ofReal hH.le]
  change (4 * π * H) * R = _
  ring

/-- The true multiplicity integral is twice the actual normalized lateral area. -/
theorem lintegral_multiplicity {R H : ℝ} (hR : 0 < R) :
    (∫⁻ q in lateralSurface R H, (parameterFiber R H q).encard.toENNReal ∂μHE[2]) =
      2 * μHE[2] (lateralSurface R H) := by
  have hAE : (fun q => (parameterFiber R H q).encard.toENNReal)
      =ᵐ[(μHE[2] : Measure Space).restrict (lateralSurface R H)] (fun _ => 2) := by
    filter_upwards [ae_encard_fiber_eq_two hR (H := H)] with q hq
    rw [hq, ENat.toENNReal_ofNat]
  rw [lintegral_congr_ae hAE, setLIntegral_const]

end
end MathLibrary.Analysis.CylinderParameterization

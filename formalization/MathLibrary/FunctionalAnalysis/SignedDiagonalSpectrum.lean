import MathLibrary.FunctionalAnalysis.CompactL2Diagonal
import MathLibrary.FunctionalAnalysis.L2CoordinateLimits
import MathLibrary.FunctionalAnalysis.CompactSpectrumZero

set_option autoImplicit false
noncomputable section
open Set Filter Module End
open scoped Topology ENNReal BigOperators ComplexConjugate InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
local notation "ℓ₂" => lp (fun _ : ℕ => ℂ) 2

/-- The zero-based coordinates are exactly the source's (-1)^j/j for j≥1. -/
def signedDiagonalCoeff (j : ℕ) : ℝ := (-1:ℝ)^(j+1)/((j:ℝ)+1)

theorem signedDiagonalCoeff_abs (j : ℕ) :
    |signedDiagonalCoeff j| = 1/((j:ℝ)+1) := by
  rw [signedDiagonalCoeff,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (by positivity)]

theorem signedDiagonalCoeff_ne_zero (j : ℕ) : signedDiagonalCoeff j ≠ 0 := by
  unfold signedDiagonalCoeff
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem signedDiagonalCoeff_norm_le (j : ℕ) : ‖(signedDiagonalCoeff j:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,signedDiagonalCoeff_abs]
  exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])

theorem signedDiagonalCoeff_bounds (j : ℕ) : -1 ≤ signedDiagonalCoeff j ∧ signedDiagonalCoeff j ≤ 1/2 := by
  have h := signedDiagonalCoeff_norm_le j
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le] at h
  refine ⟨h.1,?_⟩
  by_cases hj : j=0
  · subst j; norm_num [signedDiagonalCoeff]
  · have hj' : (1:ℝ)≤j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj)
    have ha : |signedDiagonalCoeff j| ≤ 1/2 := by
      rw [signedDiagonalCoeff_abs]
      exact (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).2 (by linarith)
    exact (le_abs_self _).trans ha

theorem signedDiagonalCoeff_tendsto :
    Tendsto (fun j : ℕ => (signedDiagonalCoeff j:ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply h.congr
  intro j
  rw [Complex.norm_real,Real.norm_eq_abs,signedDiagonalCoeff_abs]

def signedDiagonal : ℓ₂ →L[ℂ] ℓ₂ :=
  l2DiagonalOperator (fun j => (signedDiagonalCoeff j:ℂ)) 1 signedDiagonalCoeff_norm_le

theorem signedDiagonal_apply (x : ℓ₂) (j : ℕ) :
    signedDiagonal x j = (signedDiagonalCoeff j:ℂ)*x j := rfl

theorem signedDiagonal_selfadjoint : signedDiagonal.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪signedDiagonal x,y⟫_ℂ = ⟪x,signedDiagonal y⟫_ℂ
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  rw [RCLike.inner_apply,RCLike.inner_apply,signedDiagonal_apply,signedDiagonal_apply,map_mul,Complex.conj_ofReal]
  ring

theorem signedDiagonal_compact : IsCompactOperator signedDiagonal :=
  (l2Diagonal_isCompact_iff (fun j => (signedDiagonalCoeff j:ℂ)) 1 signedDiagonalCoeff_norm_le).mpr signedDiagonalCoeff_tendsto

theorem signedDiagonal_coordinate (j : ℕ) :
    signedDiagonal (l2CoordinateVector (𝕜 := ℂ) j) = lp.single 2 j (signedDiagonalCoeff j:ℂ) :=
  l2DiagonalOperator_coordinateVector _ _ _ _

theorem signedDiagonal_norm : ‖signedDiagonal‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (l2DiagonalValue_norm_le _ _ signedDiagonalCoeff_norm_le)
  · have h := signedDiagonal.le_opNorm (l2CoordinateVector (𝕜 := ℂ) 0)
    rw [l2CoordinateVector_norm,mul_one,signedDiagonal_coordinate,lp.norm_single (by norm_num)] at h
    simpa [signedDiagonalCoeff] using h

def signedDiagonalReadout (x : ℓ₂) : ℝ := Complex.re ⟪x,signedDiagonal x⟫_ℂ

/-- The actual readout is the original weighted square sum. -/
theorem signedDiagonal_readout_eq_tsum (x : ℓ₂) :
    signedDiagonalReadout x = ∑' j : ℕ, signedDiagonalCoeff j*‖x j‖^2 := by
  unfold signedDiagonalReadout
  rw [lp.inner_eq_tsum,Complex.re_tsum (lp.summable_inner x (signedDiagonal x))]
  apply tsum_congr
  intro j
  rw [RCLike.inner_apply,signedDiagonal_apply,mul_assoc,Complex.mul_conj',
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem signedDiagonal_readout_summable (x : ℓ₂) :
    Summable (fun j : ℕ => signedDiagonalCoeff j*‖x j‖^2) := by
  apply Summable.of_norm_bounded (l2SquaredCoordinates_summable x)
  intro j
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖x j‖)]
  have hc : |signedDiagonalCoeff j| ≤ 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs] using signedDiagonalCoeff_norm_le j
  exact mul_le_of_le_one_left (sq_nonneg _) hc

theorem signedDiagonal_readout_bounds (x : ℓ₂) (hx : ‖x‖=1) :
    -1 ≤ signedDiagonalReadout x ∧ signedDiagonalReadout x ≤ 1/2 := by
  have hs := signedDiagonal_readout_summable x
  have hn := l2SquaredCoordinates_summable x
  have hsum : (∑' j : ℕ, ‖x j‖^2)=1 := by rw [← l2Norm_sq_eq_tsum x,hx,one_pow]
  rw [signedDiagonal_readout_eq_tsum]
  constructor
  · have h := (hn.mul_left (-1:ℝ)).tsum_le_tsum (fun j =>
      mul_le_mul_of_nonneg_right (signedDiagonalCoeff_bounds j).1 (sq_nonneg _)) hs
    rwa [tsum_mul_left,hsum,mul_one] at h
  · have h := hs.tsum_le_tsum (fun j =>
      mul_le_mul_of_nonneg_right (signedDiagonalCoeff_bounds j).2 (sq_nonneg _)) (hn.mul_left (1/2:ℝ))
    rwa [tsum_mul_left,hsum,mul_one] at h

theorem signedDiagonal_readout_coordinate (j : ℕ) :
    signedDiagonalReadout (l2CoordinateVector (𝕜 := ℂ) j) = signedDiagonalCoeff j := by
  unfold signedDiagonalReadout
  rw [signedDiagonal_coordinate,l2CoordinateVector,lp.inner_single_left,lp.single_apply,RCLike.inner_apply]
  simp

/-- Endpoint values are attained at two genuine unit vectors, not merely approached. -/
theorem signedDiagonal_readout_extrema :
    let A : Set ℝ := {r | ∃ x : ℓ₂, ‖x‖=1 ∧ r=signedDiagonalReadout x}
    IsLeast A (-1) ∧ IsGreatest A (1/2) ∧ sInf A = -1 ∧ sSup A = 1/2 := by
  let A : Set ℝ := {r | ∃ x : ℓ₂, ‖x‖=1 ∧ r=signedDiagonalReadout x}
  have ha : IsLeast A (-1) := by
    refine ⟨⟨l2CoordinateVector 0,l2CoordinateVector_norm _,?_⟩,?_⟩
    · rw [signedDiagonal_readout_coordinate]; norm_num [signedDiagonalCoeff]
    · rintro r ⟨x,hx,rfl⟩; exact (signedDiagonal_readout_bounds x hx).1
  have hb : IsGreatest A (1/2) := by
    refine ⟨⟨l2CoordinateVector 1,l2CoordinateVector_norm _,?_⟩,?_⟩
    · rw [signedDiagonal_readout_coordinate]; norm_num [signedDiagonalCoeff]
    · rintro r ⟨x,hx,rfl⟩; exact (signedDiagonal_readout_bounds x hx).2
  exact ⟨ha,hb,ha.csInf_eq,hb.csSup_eq⟩

/-- The exact set of genuine eigenvalues. -/
theorem signedDiagonal_eigenvalues (z : ℂ) :
    HasEigenvalue signedDiagonal.toLinearMap z ↔ ∃ j : ℕ, z=(signedDiagonalCoeff j:ℂ) := by
  constructor
  · intro hz
    obtain ⟨x,hx,hne⟩ := hz.exists_hasEigenvector
    have he : signedDiagonal x=z • x := mem_eigenspace_iff.mp hx
    have hj : ∃ j : ℕ, x j ≠ 0 := by
      by_contra! hz
      apply hne
      apply lp.ext
      funext j
      exact hz j
    obtain ⟨j,hj⟩ := hj
    have hcoord := congrArg (fun x : ℓ₂ => x j) he
    change signedDiagonal x j=z*x j at hcoord
    rw [signedDiagonal_apply] at hcoord
    exact ⟨j,(mul_right_cancel₀ hj hcoord).symm⟩
  · rintro ⟨j,rfl⟩
    apply hasEigenvalue_of_hasEigenvector (x := l2CoordinateVector (𝕜 := ℂ) j)
    refine ⟨mem_eigenspace_iff.mpr ?_,?_⟩
    · change signedDiagonal (l2CoordinateVector j) = (signedDiagonalCoeff j:ℂ) • l2CoordinateVector j
      rw [signedDiagonal_coordinate,l2CoordinateVector,← lp.single_smul,smul_eq_mul,mul_one]
    · intro h; simpa [h] using l2CoordinateVector_norm (𝕜 := ℂ) j

theorem signedDiagonal_zero_not_eigenvalue : ¬ HasEigenvalue signedDiagonal.toLinearMap 0 := by
  rw [signedDiagonal_eigenvalues]
  rintro ⟨j,hj⟩
  exact signedDiagonalCoeff_ne_zero j (by exact_mod_cast hj.symm)

/-- The reciprocal sequence from the original solution is not in the image. -/
theorem signedDiagonal_reciprocal_not_range :
    l2ReciprocalTest (𝕜 := ℂ) ∉ range signedDiagonal := by
  rintro ⟨x,hx⟩
  have hone (j : ℕ) : ‖x j‖ = 1 := by
    have hj := congrArg (fun x : ℓ₂ => ‖x j‖) hx
    change ‖signedDiagonal x j‖=‖l2ReciprocalTest (𝕜 := ℂ) j‖ at hj
    rw [signedDiagonal_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,signedDiagonalCoeff_abs,l2ReciprocalTest_apply] at hj
    change 1/((j:ℝ)+1) * ‖x j‖ = ‖((1/((j:ℝ)+1):ℝ):ℂ)‖ at hj
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hj
    exact mul_left_cancel₀ (by positivity : 1/((j:ℝ)+1) ≠ 0) (by simpa only using hj.trans (mul_one _).symm)
  have hs := (l2SquaredCoordinates_summable x).tendsto_atTop_zero
  have he : (fun j : ℕ => ‖x j‖^2) = fun _ => (1:ℝ) := by funext j; rw [hone,one_pow]
  rw [he] at hs
  have hfalse := tendsto_nhds_unique hs tendsto_const_nhds
  norm_num at hfalse

/-- Full original spectrum: only the signed diagonal values and their zero limit.
Math Workspace anchor: h-fe841c2a17f503bd 模最大负特征值的解 -/
theorem signedDiagonal_spectrum :
    spectrum ℂ signedDiagonal = range (fun j : ℕ => (signedDiagonalCoeff j:ℂ)) ∪ {0} := by
  ext z
  by_cases hz : z=0
  · subst z
    refine ⟨fun _ => Or.inr rfl,fun _ => ?_⟩
    rw [spectrum.zero_mem_iff,ContinuousLinearMap.isUnit_iff_bijective]
    intro h
    exact signedDiagonal_reciprocal_not_range (h.2 (l2ReciprocalTest (𝕜 := ℂ)))
  · rw [← signedDiagonal_compact.hasEigenvalue_iff_mem_spectrum hz,signedDiagonal_eigenvalues]
    constructor
    · rintro ⟨j,hj⟩; exact Or.inl ⟨j,hj.symm⟩
    · rintro (⟨j,hj⟩|h)
      · exact ⟨j,hj.symm⟩
      · exact (hz h).elim

/-- Math Workspace anchor: h-dad2d4394f802e3f 模最大负特征值 -/
theorem signedDiagonal_exercise :
    IsCompactOperator signedDiagonal ∧ signedDiagonal.toLinearMap.IsSymmetric ∧
    ‖signedDiagonal‖=1 ∧
    sInf {r:ℝ | ∃ x : ℓ₂, ‖x‖=1 ∧ r=signedDiagonalReadout x} = -1 ∧
    sSup {r:ℝ | ∃ x : ℓ₂, ‖x‖=1 ∧ r=signedDiagonalReadout x} = 1/2 ∧
    spectrum ℂ signedDiagonal = range (fun j : ℕ => (signedDiagonalCoeff j:ℂ)) ∪ {0} ∧
    ¬ HasEigenvalue signedDiagonal.toLinearMap 0 :=
  ⟨signedDiagonal_compact,signedDiagonal_selfadjoint,signedDiagonal_norm,
    signedDiagonal_readout_extrema.2.2.1,signedDiagonal_readout_extrema.2.2.2,
    signedDiagonal_spectrum,signedDiagonal_zero_not_eigenvalue⟩

end MathLibrary.FunctionalAnalysis

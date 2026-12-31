import MathLibrary.DifferentialGeometry.WeightedDimensionSquare
import MathLibrary.DifferentialGeometry.GaussianWeightedBochner
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace MathLibrary.DifferentialGeometry.WeightedSpectralConstants
open Set Filter MeasureTheory Module Manifold ChartedSpace IsManifold InnerProductSpace
open scoped ContDiff Manifold Topology InnerProductSpace Real BigOperators
open MathLibrary.DifferentialGeometry.CoordinateConnection (Euclidean)
open MathLibrary.DifferentialGeometry.TangentCurves (Tangent)
open MathLibrary.DifferentialGeometry.RiemannianMetrics (RiemannianMetric BilinField)
open MathLibrary.DifferentialGeometry.OneFormPullback (dFunction)
open MathLibrary.DifferentialGeometry.WeightedDimensionSquare (grad grad_pair driftPair drift_read tensor_weighted_cs)
open MathLibrary.DifferentialGeometry.EntropyTraceBound (Symmetric traceRead normRead norm_nonneg)
noncomputable section

/-- The two exact constants in the original spectral and Poincaré
conclusions, using the already established estimates in §48.4–5. -/
def finiteLower (N K : ℝ) : ℝ := N*K/(N-1)
def finitePoincare (N K : ℝ) : ℝ := (N-1)/(N*K)

theorem finite_lower_pos {N K : ℝ} (hN : 1<N) (hK : 0<K) :
    0<finiteLower N K := by
  unfold finiteLower
  exact div_pos (mul_pos (by linarith) hK) (sub_pos.mpr hN)

theorem finite_poincare_pos {N K : ℝ} (hN : 1<N) (hK : 0<K) :
    0<finitePoincare N K := by
  unfold finitePoincare
  exact div_pos (sub_pos.mpr hN) (mul_pos (by linarith) hK)

theorem reciprocal_finite (N K : ℝ) :
    (finiteLower N K)⁻¹=finitePoincare N K := by
  unfold finiteLower finitePoincare
  rw [inv_div]

theorem inverse_antitone_positive {L lam : ℝ} (hL : 0<L) (hlam : L≤lam) :
    lam⁻¹≤L⁻¹ := by
  exact (inv_le_inv₀ (hL.trans_le hlam) hL).2 hlam

theorem inverse_strict_positive {L lam : ℝ} (hL : 0<L) (hlam : L<lam) :
    lam⁻¹<L⁻¹ := by
  exact (inv_lt_inv₀ (hL.trans hlam) hL).2 hlam

theorem finite_stronger {N K : ℝ} (hN : 1<N) (hK : 0<K) :
    K<finiteLower N K ∧ finitePoincare N K<K⁻¹ := by
  have H : K<finiteLower N K := by
    unfold finiteLower
    apply (lt_div_iff₀ (sub_pos.mpr hN)).2
    nlinarith
  refine ⟨H,?_⟩
  rw [←reciprocal_finite N K]
  exact inverse_strict_positive hK H

theorem numerical_constants :
    finiteLower 4 3=4 ∧ finitePoincare 4 3=1/4 ∧ (3:ℝ)⁻¹=1/3 ∧
      (3:ℝ)<finiteLower 4 3 ∧ finitePoincare 4 3<(3:ℝ)⁻¹ := by
  norm_num [finiteLower,finitePoincare]

/-- Exact numerical implication of the finite-dimensional
Lichnerowicz estimate and its compact strict version. Neither
general spectral existence nor a spectral bound is assumed proved
here; lam is the original first positive eigenvalue in these inputs. -/
theorem finite_spectral_read {lam : ℝ} (h : finiteLower 4 3≤lam) :
    4≤lam ∧ lam⁻¹≤1/4 := by
  have h' : 4≤lam := by norm_num [finiteLower] at h; exact h
  exact ⟨h',by simpa only [one_div] using inverse_antitone_positive (by norm_num : (0:ℝ)<4) h'⟩

theorem finite_spectral_strict {lam : ℝ} (h : finiteLower 4 3<lam) :
    4<lam ∧ lam⁻¹<1/4 := by
  have h' : 4<lam := by norm_num [finiteLower] at h; exact h
  exact ⟨h',by simpa only [one_div] using inverse_strict_positive (by norm_num : (0:ℝ)<4) h'⟩

theorem infinite_spectral_read {lam : ℝ} (h : 3≤lam) :
    3≤lam ∧ lam⁻¹≤1/3 :=
  ⟨h,by simpa only [one_div] using inverse_antitone_positive (by norm_num : (0:ℝ)<3) h⟩

section ActualGeometry
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euclidean n) M]
  [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M]
variable (g : RiemannianMetric (ι:=Fin n) (M:=M))
local notation "TensorField" => BilinField (ι:=Fin n) (M:=M)

def dfSquare (f : M→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f) : TensorField :=
  fun p=>(dFunction f hf p).smulRight (dFunction f hf p)

/-- The actual tensor correction in (48.6). For A=Ric+Hess f
this is Ricⁿ_f; the n=N singular case is deliberately not asserted. -/
def finiteRicci (A : TensorField) (f : M→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f) (N : ℝ) : TensorField :=
  fun p=>A p-(N-(n:ℝ))⁻¹ • dfSquare f hf p

theorem finite_ricci_pair (A : TensorField) (f : M→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    (N : ℝ) (p : M) (v w : Tangent (Euclidean n) p) :
    finiteRicci A f hf N p v w=A p v w-(dFunction f hf p v*dFunction f hf p w)/(N-(n:ℝ)) := by
  simp only [finiteRicci,dfSquare,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul,div_eq_mul_inv]
  ring

/-- A finite effective dimension comparison implies the ordinary
unweighted lower bound, but the converse does not follow from
pointwise comparison: the genuinely additional term must also
be controlled. -/
theorem finite_implies_infinite (A : TensorField) (f : M→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    {N K : ℝ} (hN : (n:ℝ)<N)
    (h : ∀ p v,K*g.bilinear p v v≤finiteRicci A f hf N p v v) :
    ∀ p v,K*g.bilinear p v v≤A p v v := by
  intro p v
  have H:=h p v
  rw [finite_ricci_pair] at H
  have hnon : 0≤(dFunction f hf p v*dFunction f hf p v)/(N-(n:ℝ)) :=
    div_nonneg (mul_self_nonneg _) (sub_nonneg.mpr hN.le)
  linarith

theorem finite_strict_defect (A : TensorField) (f : M→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    {N K : ℝ} (hN : (n:ℝ)<N) (p : M) (v : Tangent (Euclidean n) p)
    (hA : A p v v=K*g.bilinear p v v) (hd : dFunction f hf p v≠0) :
    finiteRicci A f hf N p v v<K*g.bilinear p v v := by
  rw [finite_ricci_pair,hA]
  have H : 0<(dFunction f hf p v*dFunction f hf p v)/(N-(n:ℝ)) :=
    div_pos (mul_self_pos.mpr hd) (sub_pos.mpr hN)
  linarith

/-- The finite CD estimate follows from the prior Bochner expression
on the actual metric and actual symmetric Hessian tensor, as a
general tensor inequality. We explicitly use the earlier identity
and do not claim to have constructed the general LC Hessian. -/
theorem finite_cd_tensor (hn : 0<n) {N K : ℝ} (hN : (n:ℝ)<N)
    (A H : TensorField) (hH : Symmetric H)
    (f u : M→ℝ)
    (hf : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ f)
    (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u)
    (hA : ∀ p v,K*g.bilinear p v v≤finiteRicci A f hf N p v v)
    (p : M) :
    K*g.bilinear p (grad g u hu p) (grad g u hu p)+
      (traceRead g H p-driftPair g f u hf hu p)^2/N≤
        normRead g H p+A p (grad g u hu p) (grad g u hu p) := by
  let v := grad g u hu p
  have HA := hA p v
  rw [finite_ricci_pair] at HA
  have HB : driftPair g f u hf hu p=dFunction f hf p v := drift_read g f u hf hu p
  have HC := tensor_weighted_cs g hn hN H hH p (driftPair g f u hf hu p)
  rw [HB] at HC
  change K*g.bilinear p v v+(traceRead g H p-driftPair g f u hf hu p)^2/N≤
      normRead g H p+A p v v
  rw [HB]
  simp only [pow_two] at HC ⊢
  linarith

theorem infinite_cd_tensor {K : ℝ} (A H : TensorField) (hH : Symmetric H)
    (u : M→ℝ) (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u)
    (hA : ∀ p v,K*g.bilinear p v v≤A p v v) (p : M) :
    K*g.bilinear p (grad g u hu p) (grad g u hu p)≤
      normRead g H p+A p (grad g u hu p) (grad g u hu p) := by
  have H0:=MathLibrary.DifferentialGeometry.EntropyTraceBound.norm_nonneg g H hH p
  linarith [hA p (grad g u hu p)]

section ActualPoincare
variable [MeasurableSpace M] (μ : Measure M)

def mean (u : M→ℝ) := ∫ p,u p ∂μ
def variance (u : M→ℝ) := ∫ p,(u p-mean μ u)^2 ∂μ
def energy (u : M→ℝ) (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u) :=
  ∫ p,g.bilinear p (grad g u hu p) (grad g u hu p) ∂μ

theorem energy_nonneg (u : M→ℝ) (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u) :
    0≤energy g μ u hu := by
  apply integral_nonneg
  intro p
  by_cases H : grad g u hu p=0
  · simp [H]
  · exact (g.positive p _ H).le

/-- Substitute the finite Lichnerowicz estimate in the actual
prior Poincaré integral inequality (48.11), valid in particular
for original unit-mass weighted volume. -/
theorem finite_poincare_read {lam : ℝ} (hlam : finiteLower 4 3≤lam)
    (u : M→ℝ) (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u)
    (hprior : variance μ u≤lam⁻¹*energy g μ u hu) :
    variance μ u≤(1/4)*energy g μ u hu :=
  hprior.trans (mul_le_mul_of_nonneg_right (finite_spectral_read hlam).2 (energy_nonneg g μ u hu))

theorem finite_poincare_strict_of_energy {lam : ℝ} (hlam : finiteLower 4 3<lam)
    (u : M→ℝ) (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u)
    (hprior : variance μ u≤lam⁻¹*energy g μ u hu)
    (hpos : 0<energy g μ u hu) :
    variance μ u<(1/4)*energy g μ u hu :=
  lt_of_le_of_lt hprior (mul_lt_mul_of_pos_right (finite_spectral_strict hlam).2 hpos)

theorem infinite_poincare_read {lam : ℝ} (hlam : 3≤lam)
    (u : M→ℝ) (hu : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ u)
    (hprior : variance μ u≤lam⁻¹*energy g μ u hu) :
    variance μ u≤(1/3)*energy g μ u hu :=
  hprior.trans (mul_le_mul_of_nonneg_right (infinite_spectral_read hlam).2 (energy_nonneg g μ u hu))

end ActualPoincare
end ActualGeometry

/-- A supplementary pointwise illustration of why the condition
is stronger, using the previously verified ACTUAL noncompact
Gaussian example, not as a counterexample to a compact spectral
theorem. At x=e₀, df(e₀)=3, so Ric_f^4(e₀,e₀)=−3/2<3. -/
def gaussianPoint : Euclidean 2 := EuclideanSpace.basisFun (Fin 2) ℝ 0

theorem gaussian_point_inner : inner ℝ gaussianPoint gaussianPoint=1 := by
  exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal 0 0).trans (if_pos rfl)

theorem gaussian_df_read :
    fderiv ℝ (MathLibrary.DifferentialGeometry.GaussianSoliton.potential 3) gaussianPoint gaussianPoint=3 := by
  rw [(MathLibrary.DifferentialGeometry.GaussianSoliton.potential_hasGradient 3 gaussianPoint).fderiv_apply,
    real_inner_smul_left,gaussian_point_inner,mul_one]

theorem gaussian_finite_failure :
    MathLibrary.DifferentialGeometry.GaussianWeightedBochner.weightedRicci 3 gaussianPoint gaussianPoint gaussianPoint-
      (fderiv ℝ (MathLibrary.DifferentialGeometry.GaussianSoliton.potential 3) gaussianPoint gaussianPoint)^2/(4-2)
      = -3/2 := by
  rw [MathLibrary.DifferentialGeometry.GaussianWeightedBochner.weighted_ricci_read,gaussian_point_inner,
    gaussian_df_read]
  norm_num

/-- Math Workspace anchor: h-fdc1f6b7a33ed756
Exact Exercise 48.4: numerical substitution in the original earlier
finite/infinite Lichnerowicz and Poincaré estimates, their strict
compact version and the stricter genuine tensor condition. -/
theorem original_exercise {lamf lami : ℝ} (hf : finiteLower 4 3≤lamf)
    (hi : 3≤lami) :
    4≤lamf ∧ lamf⁻¹≤1/4 ∧ 3≤lami ∧ lami⁻¹≤1/3 ∧ (1/4:ℝ)<1/3 ∧
    (finiteLower 4 3<lamf→4<lamf ∧ lamf⁻¹<1/4) :=
  ⟨(finite_spectral_read hf).1,(finite_spectral_read hf).2,
    hi,(infinite_spectral_read hi).2,by norm_num,finite_spectral_strict⟩

end
end MathLibrary.DifferentialGeometry.WeightedSpectralConstants

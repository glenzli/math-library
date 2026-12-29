import MathLibrary.OpticalCoherence.ContinuousCovariance
import MathLibrary.OpticalCoherence.FirstOrder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.Integration

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
universe u v
variable {H : Type u} {G : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem covariance_unique_from_tests {A : Ω → H} (hA : MemLp A 2 μ)
    (K : H →L[ℂ] H) (hK : ∀ u v, inner ℂ v (K u) =
      ∫ t, inner ℂ v (A t) * inner ℂ (A t) u ∂μ) :
    K = covariance μ A := by
  ext1 u
  apply ext_inner_left ℂ
  intro v
  rw [hK, covariance_weak_form hA]

def eigenspaceTransportEquiv (K : H →L[ℂ] H) (U : H →L[ℂ] G)
    (hU : ∀ x, ‖U x‖ = ‖x‖) {z : ℂ} (hz : z ≠ 0) :
    Module.End.eigenspace (K : H →ₗ[ℂ] H) z ≃ₗ[ℂ]
      Module.End.eigenspace ((U.comp (K.comp U.adjoint) : G →L[ℂ] G) : G →ₗ[ℂ] G) z := by
  have hh := U.norm_map_iff_adjoint_comp_self.mp hU
  have hleft (x : H) : U.adjoint (U x) = x := by
    exact congrFun (congrArg DFunLike.coe hh) x
  let L := Module.End.eigenspace (K : H →ₗ[ℂ] H) z
  let M := Module.End.eigenspace ((U.comp (K.comp U.adjoint) : G →L[ℂ] G) : G →ₗ[ℂ] G) z
  have hforward (x : L) : U x ∈ M := by
    apply Module.End.mem_eigenspace_iff.mpr
    change U (K (U.adjoint (U x))) = z • U x
    rw [hleft]
    have hx : K (x : H) = z • (x : H) := Module.End.mem_eigenspace_iff.mp x.2
    rw [hx, map_smul]
  have hback (y : M) : U.adjoint y ∈ L := by
    apply Module.End.mem_eigenspace_iff.mpr
    have hy : U (K (U.adjoint (y : G))) = z • (y : G) := Module.End.mem_eigenspace_iff.mp y.2
    have hy' := congrArg U.adjoint hy
    rwa [hleft, map_smul] at hy'
  refine { toFun := fun x => ⟨U x, hforward x⟩
           invFun := fun y => ⟨U.adjoint y, hback y⟩
           left_inv := fun x => Subtype.ext (hleft x)
           right_inv := ?_
           map_add' := fun x y => Subtype.ext (map_add U (x : H) (y : H))
           map_smul' := fun c x => Subtype.ext (map_smul U c (x : H)) }
  intro y
  apply Subtype.ext
  change U (U.adjoint (y : G)) = y.val
  have hy : U (K (U.adjoint (y : G))) = z • (y : G) := Module.End.mem_eigenspace_iff.mp y.2
  have he : K (U.adjoint (y : G)) = z • U.adjoint (y : G) :=
    Module.End.mem_eigenspace_iff.mp (hback y)
  rw [he, map_smul] at hy
  exact smul_right_injective G hz hy

/-- Math Workspace anchor: h-44f9dcc34e081cd1。实际非零 eigenspace 等价。 -/
def covarianceTransportEquiv {A : Ω → H} (hA : MemLp A 2 μ) (U : H →L[ℂ] G)
    (hU : ∀ x, ‖U x‖ = ‖x‖) {z : ℂ} (hz : z ≠ 0) :
    Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) z ≃ₗ[ℂ]
      Module.End.eigenspace (covariance μ (fun x => U (A x)) : G →ₗ[ℂ] G) z := by
  rw [covariance_transport hA]
  exact eigenspaceTransportEquiv (covariance μ A) U hU hz

theorem covariance_transport_eigenvalues {A : Ω → H} (hA : MemLp A 2 μ) (U : H →L[ℂ] G)
    (hU : ∀ x, ‖U x‖ = ‖x‖) (z : ℂ) (hz : z ≠ 0) :
    (Module.End.HasEigenvalue (covariance μ A : H →ₗ[ℂ] H) z ↔
      Module.End.HasEigenvalue (covariance μ (fun x => U (A x)) : G →ₗ[ℂ] G) z) ∧
    Module.finrank ℂ (Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) z) =
      Module.finrank ℂ (Module.End.eigenspace (covariance μ (fun x => U (A x)) : G →ₗ[ℂ] G) z) := by
  let e := covarianceTransportEquiv hA U hU hz
  refine ⟨?_, e.finrank_eq⟩
  simp only [Module.End.hasEigenvalue_iff, ne_eq, ← Submodule.subsingleton_iff_eq_bot]
  constructor
  · intro h hn
    letI := hn
    exact h (e.injective.subsingleton)
  · intro h hn
    letI := hn
    exact h (e.symm.injective.subsingleton)


/-- Math Workspace anchor: h-44f9dcc34e081cd1。任意 Hilbert 空间的有界线性变换。 -/
theorem covariance_propagation {A : Ω → H} (hA : MemLp A 2 μ) (U : H →L[ℂ] G) :
    covariance μ (fun x => U (A x)) = U.comp ((covariance μ A).comp U.adjoint) ∧
    ((∀ x, ‖U x‖ = ‖x‖) →
      ((∀ z : ℂ, z ≠ 0 →
        (Module.End.HasEigenvalue (covariance μ A : H →ₗ[ℂ] H) z ↔
          Module.End.HasEigenvalue (covariance μ (fun x => U (A x)) : G →ₗ[ℂ] G) z) ∧
        Module.finrank ℂ (Module.End.eigenspace (covariance μ A : H →ₗ[ℂ] H) z) =
        Module.finrank ℂ (Module.End.eigenspace (covariance μ (fun x => U (A x)) : G →ₗ[ℂ] G) z)) ∧
        meanEnergy μ (fun x => U (A x)) = meanEnergy μ A)) ∧
    (‖U‖ ≤ 1 → meanEnergy μ (fun x => U (A x)) ≤ meanEnergy μ A) := by
  refine ⟨covariance_transport hA U, ?_, energy_transport_contraction hA U⟩
  intro hU
  exact ⟨fun z hz => covariance_transport_eigenvalues hA U hU z hz, energy_transport_isometry A U hU⟩

-- Every genuine Hilbert basis, including an infinite countable one, obeys Parseval.
omit [CompleteSpace H] in
theorem hilbert_parseval_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have hs := (b.hasSum_inner_mul_inner x x).mapL (RCLike.reCLM (K := ℂ))
  convert hs using 1
  · funext i
    change ‖inner ℂ (b i) x‖ ^ 2 = (inner ℂ x (b i) * inner ℂ (b i) x).re
    rw [← inner_conj_symm x (b i), ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (x := x)).symm

theorem covariance_diagonal_real {A : Ω → H} (hA : MemLp A 2 μ) (u : H) :
    (inner ℂ u (covariance μ A u)).re = ∫ t, ‖inner ℂ u (A t)‖ ^ 2 ∂μ := by
  rw [(covariance_quadratic hA u).2, Complex.ofReal_re]

/-- Math Workspace anchor: h-3526630668b5f0d0。真实随机场的基无关迹与能量。 -/
theorem covariance_trace_parseval {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : MemLp A 2 μ) :
    Summable (fun i => (inner ℂ (b i) (covariance μ A (b i))).re) ∧
    (∑' i, (inner ℂ (b i) (covariance μ A (b i))).re) = meanEnergy μ A := by
  let q (i : ι) (t : Ω) : ℝ := ‖inner ℂ (b i) (A t)‖ ^ 2
  have hq (i : ι) : Integrable (q i) μ := (covariance_quadratic hA (b i)).1
  have hsum (t : Ω) := hilbert_parseval_hasSum b (A t)
  have hen (i : ι) :
      ENNReal.ofReal (∫ t, q i t ∂μ) = ∫⁻ t, ENNReal.ofReal (q i t) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hq i) (Eventually.of_forall fun _ => sq_nonneg _)
  have he : ∑' i, ENNReal.ofReal (∫ t, q i t ∂μ) = ENNReal.ofReal (meanEnergy μ A) := by
    simp_rw [hen]
    rw [← lintegral_tsum (fun i => (hq i).1.aemeasurable.ennreal_ofReal)]
    have hE : ∀ t, (∑' i, ENNReal.ofReal (q i t)) = ENNReal.ofReal (‖A t‖ ^ 2) := by
      intro t
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) (hsum t).summable,
        (hsum t).tsum_eq]
    simp_rw [hE]
    exact (ofReal_integral_eq_lintegral_ofReal (meanEnergy_integrable hA)
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hf (i : ι) : (0 : ℝ) ≤ ∫ t, q i t ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hEf : 0 ≤ meanEnergy μ A := integral_nonneg fun _ => sq_nonneg _
  have hh := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (∫ t, q i t ∂μ))
    (he.trans_ne ENNReal.ofReal_ne_top)
  have hs : Summable (fun i => ∫ t, q i t ∂μ) := by
    simpa only [ENNReal.toReal_ofReal (hf _)] using hh
  simp_rw [covariance_diagonal_real hA]
  refine ⟨hs, ?_⟩
  have H := congrArg ENNReal.toReal he
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal hEf] at H
  simpa only [ENNReal.toReal_ofReal (hf _)] using H

theorem covariance_eigen_coefficients {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : MemLp A 2 μ) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) (i j : ι) :
    ∫ t, inner ℂ (b i) (A t) * conj (inner ℂ (b j) (A t)) ∂μ =
      if i = j then (lam i : ℂ) else 0 := by
  rw [show (fun t => inner ℂ (b i) (A t) * conj (inner ℂ (b j) (A t))) =
      (fun t => inner ℂ (b i) (A t) * inner ℂ (A t) (b j)) from
      funext (fun t => by rw [inner_conj_symm (A t) (b j)])]
  rw [← covariance_weak_form hA (b j) (b i), he, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  split <;> rename_i hij
  · subst j; simp
  · simp

theorem covariance_eigen_trace {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : MemLp A 2 μ) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) :
    (∀ i, 0 ≤ lam i) ∧ Summable lam ∧ ∑' i, lam i = meanEnergy μ A := by
  have hdiag (i : ι) : (inner ℂ (b i) (covariance μ A (b i))).re = lam i := by
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
    simp
  have ht := covariance_trace_parseval b hA
  simp_rw [hdiag] at ht
  refine ⟨fun i => ?_, ht⟩
  rw [← hdiag i, covariance_diagonal_real hA]
  exact integral_nonneg fun _ => sq_nonneg _



omit [CompleteSpace H] in
theorem orthonormal_family_countable [TopologicalSpace.SeparableSpace H]
    {ι : Type*} (b : ι → H) (hb : Orthonormal ℂ b) : Countable ι := by
  let S (i : ι) := Metric.ball (b i) (1 / 2)
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x h1 h2
    have h1' := Metric.mem_ball.mp h1
    have h2' := Metric.mem_ball.mp h2
    change dist x (b i) < 1/2 at h1'
    change dist x (b j) < 1/2 at h2'
    have hn : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hb.2 hij, hb.1 i, hb.1 j]
      norm_num
    have htri := dist_triangle (b i) x (b j)
    rw [dist_comm (b i) x] at htri
    have hp : dist (b i) (b j) < 1 := by linarith
    nlinarith [dist_nonneg (α := H) (x := b i) (y := b j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

/-- Math Workspace anchor: h-3526630668b5f0d0。实际紧自伴协方差的可数无限特征基。 -/
theorem covariance_complete_eigenbasis [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace H]
    {A : Ω → H} (hA : MemLp A 2 μ) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ),
      (∀ i, 0 ≤ lam i) ∧ ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i := by
  let K := covariance μ A
  let S (z : ℂ) := Module.End.eigenspace (K : H →ₗ[ℂ] H) z
  have hcomp (z : ℂ) : CompleteSpace (S z) := by
    change CompleteSpace (Module.End.eigenspace (K : H →ₗ[ℂ] H) z)
    exact IsClosed.completeSpace_coe (hs := ContinuousLinearMap.isClosed_eigenspace K z)
  have hbase (z : ℂ) : ∃ (I : Set (S z)) (b : HilbertBasis I ℂ (S z)), ⇑b = ((↑) : I → S z) := by
    exact @exists_hilbertBasis ℂ inferInstance (S z) inferInstance inferInstance (hcomp z)
  choose I b hb using hbase
  let V (i : Σ z, I z) : H := (b i.1 i.2 : S i.1)
  have hS : (K : H →ₗ[ℂ] H).IsSymmetric := covariance_symmetric hA
  have hO : Orthonormal ℂ V :=
    hS.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun z => (b z).orthonormal)
  have hd : (Submodule.span ℂ (Set.range V))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hxs : ∀ z : ℂ, x ∈ (S z)ᗮ := by
      intro z
      apply ((S z).mem_orthogonal' x).2
      intro w hw
      have hbase (i : I z) : inner ℂ x ((b z i : S z) : H) = 0 :=
        (Submodule.span ℂ (Set.range V)).mem_orthogonal' x |>.1 hx _
          (Submodule.subset_span ⟨⟨z,i⟩,rfl⟩)
      have hsum := ((b z).hasSum_repr ⟨w, hw⟩).mapL (S z).subtypeL
      have hsum' := hsum.mapL (innerSL ℂ x)
      have hterm (i : I z) : (innerSL ℂ x) ((S z).subtypeL ((b z).repr ⟨w,hw⟩ i • b z i)) = 0 := by
        simp only [map_smul, Submodule.subtypeL_apply, innerSL_apply_apply, smul_eq_mul, hbase, mul_zero]
      simp_rw [hterm] at hsum'
      have hz := hsum'.tsum_eq
      simp only [tsum_zero, Submodule.subtypeL_apply, innerSL_apply_apply] at hz
      exact hz.symm
    have H := (covariance_operator_spectral hA).1
    change (⨆ z : ℂ, S z)ᗮ = ⊥ at H
    rw [← Submodule.iInf_orthogonal] at H
    have hx' : x ∈ ⨅ z, (S z)ᗮ := by simpa only [Submodule.mem_iInf] using hxs
    rwa [H] at hx'
  let B := HilbertBasis.mkOfOrthogonalEqBot hO hd
  have hB : ⇑B = V := HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  have hcard : Countable (Σ z, I z) := orthonormal_family_countable V hO
  let lam : (Σ z, I z) → ℝ := fun i => i.1.re
  have he (i : Σ z, I z) : K (B i) = i.1 • B i := by
    rw [hB]
    exact Module.End.mem_eigenspace_iff.mp (b i.1 i.2).2
  have hreal (i : Σ z, I z) : i.1 = (lam i : ℂ) ∧ 0 ≤ lam i := by
    have hv := (covariance_quadratic hA (B i)).2
    change inner ℂ (B i) (K (B i)) = _ at hv
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, B.orthonormal.1] at hv
    have hv' : i.1 = ((∫ t, ‖inner ℂ (B i) (A t)‖ ^ 2 ∂μ : ℝ) : ℂ) := by simpa using hv
    clear hv

    refine ⟨?_, ?_⟩
    · apply Complex.ext
      · rfl
      · rw [hv', Complex.ofReal_im, Complex.ofReal_im]
    · change 0 ≤ i.1.re
      rw [hv', Complex.ofReal_re]
      exact integral_nonneg fun _ => sq_nonneg _
  refine ⟨Σ z, I z, hcard, B, lam, (fun i => (hreal i).2), fun i => ?_⟩
  exact (he i).trans (congrArg (fun z : ℂ => z • B i) (hreal i).1)

section Kernel

universe w
variable {X : Type w} [MeasurableSpace X] {ν : Measure X} [SFinite ν] [SFinite μ]

def pointIntensity (μ : Measure Ω) (F : Ω × X → ℂ) (x : X) : ℝ :=
  ∫ t, ‖F (t,x)‖ ^ 2 ∂μ

def continuousKernel (μ : Measure Ω) (F : Ω × X → ℂ) (p : X × X) : ℂ :=
  ∫ t, F (t,p.1) * conj (F (t,p.2)) ∂μ

theorem pointIntensity_integrable {F : Ω × X → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    Integrable (pointIntensity μ F) ν :=
  ((memLp_two_iff_integrable_sq_norm hF.1).1 hF).integral_prod_right

theorem pointIntensity_tonelli {F : Ω × X → ℂ} (hF : MemLp F 2 (μ.prod ν)) :
    ∫ x, pointIntensity μ F x ∂ν = ∫ t, (∫ x, ‖F (t,x)‖ ^ 2 ∂ν) ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hF.1).1 hF
  exact ((integral_prod_symm (fun p : Ω × X => ‖F p‖ ^ 2) hi).symm).trans
    (integral_prod _ hi)

theorem measurable_continuousKernel {F : Ω × X → ℂ} (hF : Measurable F) :
    StronglyMeasurable (continuousKernel μ F) := by
  let g (p : (X × X) × Ω) := F (p.2,p.1.1) * conj (F (p.2,p.1.2))
  have hS : Measurable g := by
    exact (hF.comp (measurable_snd.prodMk (measurable_fst.fst))).mul
      (Complex.continuous_conj.measurable.comp (hF.comp (measurable_snd.prodMk (measurable_fst.snd))))
  exact hS.stronglyMeasurable.integral_prod_right'

theorem pointwise_sections_memLp {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂ν, MemLp (fun t => F (t,x)) 2 μ := by
  have hi := ((memLp_two_iff_integrable_sq_norm hF.1).1 hF).prod_left_ae
  filter_upwards [hi] with x hx
  have hm : AEStronglyMeasurable (fun t => F (t,x)) μ := (hFm.comp (measurable_id.prodMk measurable_const : Measurable (fun t : Ω => (t,x)))).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).2 hx

theorem continuousKernel_cs {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ p ∂ν.prod ν, ‖continuousKernel μ F p‖ ^ 2 ≤ pointIntensity μ F p.1 * pointIntensity μ F p.2 := by
  have hsects := pointwise_sections_memLp hFm hF
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hsects
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hsects
  filter_upwards [h1, h2] with p hp1 hp2
  have h := coherence_bound hp2 hp1
  change ‖(∫ t, conj (F (t,p.2)) * F (t,p.1) ∂μ)‖ ^ 2 ≤ _ at h
  simpa only [continuousKernel, pointIntensity, intensity, mul_comm] using h

theorem continuousKernel_memLp {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (continuousKernel μ F) 2 (ν.prod ν) := by
  have hm : AEStronglyMeasurable (continuousKernel μ F) (ν.prod ν) := (measurable_continuousKernel (μ := μ) hFm).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hi := (pointIntensity_integrable hF).mul_prod (pointIntensity_integrable hF)
  apply hi.mono' (hm.norm.pow 2)
  exact (continuousKernel_cs hFm hF).mono fun p hp => by
    change ‖(‖continuousKernel μ F p‖ ^ 2 : ℝ)‖ ≤ _
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

-- Actual pointwise phase multiplication uses the same integral kernel and intensity.
def phaseMultiply (φ : X → ℝ) (F : Ω × X → ℂ) : Ω × X → ℂ :=
  fun p => phase (φ p.2) * F p

omit [MeasurableSpace X] [SFinite μ] in
theorem phaseMultiply_kernel (φ : X → ℝ) (F : Ω × X → ℂ) (x y : X) :
    continuousKernel μ (phaseMultiply φ F) (x,y) =
      phase (φ x - φ y) * continuousKernel μ F (x,y) := by
  have hc : conj (phase (φ y)) = phase (-φ y) := by
    simp [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]
  have hm : phase (φ x) * phase (-φ y) = phase (φ x - φ y) := by
    rw [phase, phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  change (∫ t, phase (φ x) * F (t,x) * conj (phase (φ y) * F (t,y)) ∂μ) =
    phase (φ x - φ y) * ∫ t, F (t,x) * conj (F (t,y)) ∂μ
  calc
    _ = ∫ t, phase (φ x - φ y) * (F (t,x) * conj (F (t,y))) ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [map_mul, hc, ← hm]
      ring
    _ = _ := integral_const_mul _ _

omit [MeasurableSpace X] [SFinite μ] in
theorem phaseMultiply_intensity (φ : X → ℝ) (F : Ω × X → ℂ) (x : X) :
    pointIntensity μ (phaseMultiply φ F) x = pointIntensity μ F x := by
  simp [pointIntensity, phaseMultiply, norm_phase]


omit [SFinite ν] [SFinite μ] in
theorem unit_multiplier_memLp {e : X → ℂ} (hm : Measurable e) (hn : ∀ x, ‖e x‖ = 1)
    (f : Lp ℂ 2 ν) : MemLp (fun x => e x * f x) 2 ν := by
  have hme : AEStronglyMeasurable e ν := hm.aestronglyMeasurable
  apply (Lp.memLp f).of_le_mul (c := 1) (hme.mul (Lp.memLp f).1)
  exact Eventually.of_forall fun x => by change ‖e x * f x‖ ≤ 1 * ‖f x‖; rw [norm_mul, hn]

def unitMultiplier (e : X → ℂ) (hm : Measurable e) (hn : ∀ x, ‖e x‖ = 1)
    (f : Lp ℂ 2 ν) : Lp ℂ 2 ν :=
  (unit_multiplier_memLp hm hn f).toLp (fun x => e x * f x)

omit [SFinite ν] [SFinite μ] in
theorem unitMultiplier_ae (e : X → ℂ) (hm : Measurable e) (hn : ∀ x, ‖e x‖ = 1)
    (f : Lp ℂ 2 ν) : (fun x => unitMultiplier e hm hn f x) =ᵐ[ν] fun x => e x * f x :=
  (unit_multiplier_memLp hm hn f).coeFn_toLp

def unitMultiplierIsometry (e : X → ℂ) (hm : Measurable e) (hn : ∀ x, ‖e x‖ = 1) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun := unitMultiplier e hm hn
  map_add' f g := by
    apply Lp.ext
    filter_upwards [unitMultiplier_ae e hm hn (f+g), unitMultiplier_ae e hm hn f,
      unitMultiplier_ae e hm hn g, Lp.coeFn_add f g,
      Lp.coeFn_add (unitMultiplier e hm hn f) (unitMultiplier e hm hn g)] with x hx hf hg hfg hadd
    simp only [hx, hadd, Pi.add_apply, hf,hg,hfg,mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [unitMultiplier_ae e hm hn (a • f), unitMultiplier_ae e hm hn f,
      Lp.coeFn_smul a f, Lp.coeFn_smul a (unitMultiplier e hm hn f)] with x hx hf hs hs'
    change unitMultiplier e hm hn (a • f) x = (a • unitMultiplier e hm hn f) x
    simp only [hx,hs',Pi.smul_apply,hf,hs,smul_eq_mul]
    ring
  norm_map' f := by
    change ‖unitMultiplier e hm hn f‖ = ‖f‖
    unfold unitMultiplier
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    exact Eventually.of_forall fun x => by rw [norm_mul, hn, one_mul]

omit [SFinite ν] [SFinite μ] in
/-- Math Workspace anchor: h-ad2fb441ccdf13f6。实际 L² 乘子的共轭相位逆。 -/
theorem unitMultiplier_inverse (e : X → ℂ) (hm : Measurable e) (hn : ∀ x, ‖e x‖ = 1)
    (f : Lp ℂ 2 ν) :
    unitMultiplier (fun x => conj (e x)) (Complex.continuous_conj.measurable.comp hm)
      (fun x => by simp [hn x]) (unitMultiplier e hm hn f) = f := by
  let hm' : Measurable (fun x => conj (e x)) := Complex.continuous_conj.measurable.comp hm
  let hn' (x : X) : ‖conj (e x)‖ = 1 := by simp [hn x]
  apply Lp.ext
  filter_upwards [unitMultiplier_ae _ hm' hn' (unitMultiplier e hm hn f),
    unitMultiplier_ae e hm hn f] with x hx hy
  rw [hx,hy, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one, one_mul]

omit [SFinite ν] [SFinite μ] in
theorem unitMultiplier_surjective (e : X → ℂ) (hm : Measurable e) (hn : ∀ x, ‖e x‖ = 1) :
    Function.Surjective (unitMultiplierIsometry (ν := ν) e hm hn) := by
  intro f
  let hm' : Measurable (fun x => conj (e x)) := Complex.continuous_conj.measurable.comp hm
  let hn' (x : X) : ‖conj (e x)‖ = 1 := by simp [hn x]
  refine ⟨unitMultiplier (fun x => conj (e x)) hm' hn' f, ?_⟩
  have H := unitMultiplier_inverse (fun x => conj (e x)) hm' hn' f
  change unitMultiplier e hm hn (unitMultiplier (fun x => conj (e x)) hm' hn' f) = f
  convert H using 2
  funext x
  simp

omit [SFinite ν] [SFinite μ] in
theorem phase_measurable (φ : X → ℝ) (hφ : Measurable φ) :
    Measurable (fun x => phase (φ x)) := by
  unfold phase
  exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hφ).mul measurable_const)

def phaseLpIsometry (φ : X → ℝ) (hφ : Measurable φ) :
    Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  unitMultiplierIsometry (fun x => phase (φ x)) (phase_measurable φ hφ) (fun x => norm_phase (φ x))

omit [SFinite ν] [SFinite μ] in
theorem phaseLpIsometry_ae (φ : X → ℝ) (hφ : Measurable φ) (f : Lp ℂ 2 ν) :
    (fun x => phaseLpIsometry φ hφ f x) =ᵐ[ν] fun x => phase (φ x) * f x :=
  unitMultiplier_ae _ (phase_measurable φ hφ) (fun x => norm_phase (φ x)) f

omit [SFinite ν] [SFinite μ] in
theorem phaseLpIsometry_surjective (φ : X → ℝ) (hφ : Measurable φ) :
    Function.Surjective (phaseLpIsometry (ν := ν) φ hφ) :=
  unitMultiplier_surjective _ _ _

omit [SFinite ν] [SFinite μ] in
theorem phase_field_representation {A : Ω → Lp ℂ 2 ν} {F : Ω × X → ℂ}
    (hrep : ∀ᵐ t ∂μ, (fun x => A t x) =ᵐ[ν] fun x => F (t,x))
    (φ : X → ℝ) (hφ : Measurable φ) :
    ∀ᵐ t ∂μ, (fun x => phaseLpIsometry φ hφ (A t) x) =ᵐ[ν]
      fun x => phaseMultiply φ F (t,x) := by
  filter_upwards [hrep] with t ht
  filter_upwards [phaseLpIsometry_ae φ hφ (A t), ht] with x hx he
  rw [hx, he]
  rfl

-- The actual multiplier is a surjective isometry, and its scalar kernel transforms pointwise.
omit [SFinite ν] [SFinite μ] in
theorem phase_screen_actual {A : Ω → Lp ℂ 2 ν} (hA : MemLp A 2 μ) {F : Ω × X → ℂ}
    (hrep : ∀ᵐ t ∂μ, (fun x => A t x) =ᵐ[ν] fun x => F (t,x))
    (φ : X → ℝ) (hφ : Measurable φ) :
    let U := (phaseLpIsometry (ν := ν) φ hφ).toContinuousLinearMap
    (∀ x y, continuousKernel μ (phaseMultiply φ F) (x,y) =
      phase (φ x - φ y) * continuousKernel μ F (x,y)) ∧
    (∀ x, pointIntensity μ (phaseMultiply φ F) x = pointIntensity μ F x) ∧
    Function.Surjective U ∧
    (∀ᵐ t ∂μ, (fun x => U (A t) x) =ᵐ[ν] fun x => phaseMultiply φ F (t,x)) ∧
    (covariance μ (fun t => U (A t)) = U.comp ((covariance μ A).comp U.adjoint)) ∧
    (∀ z : ℂ, z ≠ 0 →
      (Module.End.HasEigenvalue (covariance μ A : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z ↔
        Module.End.HasEigenvalue (covariance μ (fun t => U (A t)) : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z) ∧
      Module.finrank ℂ (Module.End.eigenspace (covariance μ A : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z) =
      Module.finrank ℂ (Module.End.eigenspace (covariance μ (fun t => U (A t)) : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z)) := by
  refine ⟨phaseMultiply_kernel φ F, phaseMultiply_intensity φ F, phaseLpIsometry_surjective φ hφ,
    phase_field_representation hrep φ hφ, covariance_transport hA _, fun z hz => ?_⟩
  exact covariance_transport_eigenvalues hA _ (fun f => (phaseLpIsometry φ hφ).norm_map f) z hz


-- The pointwise joint field actually lifts to an L²-valued random variable.
def sectionField (ν : Measure X) (F : Ω × X → ℂ) (t : Ω) : Lp ℂ 2 ν :=
  if h : MemLp (fun x => F (t,x)) 2 ν then h.toLp (fun x => F (t,x)) else 0

omit [SFinite ν] [SFinite μ] [MeasurableSpace Ω] in
theorem sectionField_ae {F : Ω × X → ℂ} {t : Ω} (ht : MemLp (fun x => F (t,x)) 2 ν) :
    (fun x => sectionField ν F t x) =ᵐ[ν] fun x => F (t,x) := by
  unfold sectionField
  rw [dif_pos ht]
  exact ht.coeFn_toLp

omit [SFinite μ] in
theorem measurable_good_sections {F : Ω × X → ℂ} (hFm : Measurable F) :
    MeasurableSet {t : Ω | MemLp (fun x => F (t,x)) 2 ν} := by
  have hM : Measurable (fun t : Ω => ∫⁻ x, ENNReal.ofReal (‖F (t,x)‖ ^ 2) ∂ν) :=
    (hFm.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have he : {t : Ω | MemLp (fun x => F (t,x)) 2 ν} =
      {t : Ω | ∫⁻ x, ENNReal.ofReal (‖F (t,x)‖ ^ 2) ∂ν < ⊤} := by
    ext t
    have hm : AEStronglyMeasurable (fun x => F (t,x)) ν :=
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simp only [Set.mem_setOf_eq]
    rw [memLp_two_iff_integrable_sq_norm hm, Integrable,
      hasFiniteIntegral_iff_norm]
    have hp : AEStronglyMeasurable (fun x => ‖F (t,x)‖ ^ 2) ν := hm.norm.pow 2
    simp only [hp, true_and, Real.norm_eq_abs, abs_pow, abs_norm]
  rw [he]
  exact measurableSet_lt hM measurable_const

omit [SFinite ν] [SFinite μ] [MeasurableSpace Ω] in
theorem sectionField_distance_sq {F : Ω × X → ℂ} (t : Ω) (f : Lp ℂ 2 ν)
    (g : X → ℂ) (hg : g =ᵐ[ν] fun x => f x)
    (ht : MemLp (fun x => F (t,x)) 2 ν) :
    dist (sectionField ν F t) f ^ 2 = ∫ x, ‖F (t,x) - g x‖ ^ 2 ∂ν := by
  rw [dist_eq_norm]
  let B : Lp ℂ 2 ν := sectionField ν F t - f
  change ‖B‖ ^ 2 = _
  have H := intensity_eq_norm_sq (Lp.memLp B)
  rw [Lp.toLp_coeFn] at H
  rw [← H]
  unfold intensity
  apply integral_congr_ae
  filter_upwards [sectionField_ae ht, hg, Lp.coeFn_sub (sectionField ν F t) f] with x hx hy hz
  change ‖(sectionField ν F t - f) x‖ ^ 2 = _
  simp only [hz, Pi.sub_apply, hx, hy]

omit [SFinite μ] in
theorem sectionField_measurable [IsSeparable ν] {F : Ω × X → ℂ} (hFm : Measurable F) :
    @Measurable Ω (Lp ℂ 2 ν) _ (borel _) (sectionField ν F) := by
  letI : MeasurableSpace (Lp ℂ 2 ν) := borel _
  letI : BorelSpace (Lp ℂ 2 ν) := ⟨rfl⟩
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hgood := measurable_good_sections (ν := ν) hFm
  have hdist (f : Lp ℂ 2 ν) : Measurable (fun t => dist (sectionField ν F t) f) := by
    let g := (Lp.memLp f).1.mk (fun x => f x)
    have hg : g =ᵐ[ν] fun x => f x := (Lp.memLp f).1.ae_eq_mk.symm
    have hgm : Measurable g := (Lp.memLp f).1.stronglyMeasurable_mk.measurable
    have hfun : StronglyMeasurable (fun p : Ω × X => ‖F p - g p.2‖ ^ 2) :=
      (hFm.sub (hgm.comp measurable_snd)).norm.pow_const 2 |>.stronglyMeasurable
    have hJ : Measurable (fun t : Ω => ∫ x, ‖F (t,x) - g x‖ ^ 2 ∂ν) :=
      hfun.integral_prod_right'.measurable
    have hpiece : Measurable (fun t : Ω =>
      if MemLp (fun x => F (t,x)) 2 ν then (∫ x, ‖F (t,x) - g x‖ ^ 2 ∂ν) else dist (0 : Lp ℂ 2 ν) f ^ 2) :=
      Measurable.ite hgood hJ measurable_const
    convert Real.continuous_sqrt.measurable.comp hpiece using 1
    funext t
    by_cases ht : MemLp (fun x => F (t,x)) 2 ν
    · change dist (sectionField ν F t) f = Real.sqrt (if _ then _ else _)
      rw [if_pos ht, ← sectionField_distance_sq t f g hg ht, Real.sqrt_sq dist_nonneg]
    · simp [sectionField, ht]
  apply measurable_of_isOpen
  intro S hS
  let C : Set (Set (Lp ℂ 2 ν)) := {B | ∃ f r, B = Metric.ball f r ∧ B ⊆ S}
  have hO (B : Set (Lp ℂ 2 ν)) (hB : B ∈ C) : IsOpen B := by
    obtain ⟨f,r,rfl,_⟩ := hB
    exact Metric.isOpen_ball
  have hCS : ⋃₀ C = S := by
    ext f
    constructor
    · rintro ⟨B,hB,hf⟩
      obtain ⟨_,_,_,hs⟩ := hB
      exact hs hf
    · intro hf
      obtain ⟨r,hr,hbr⟩ := Metric.isOpen_iff.mp hS f hf
      exact ⟨Metric.ball f r, ⟨f,r,rfl,hbr⟩, Metric.mem_ball_self hr⟩
  obtain ⟨D,hDc,hDC,hDS⟩ := TopologicalSpace.isOpen_sUnion_countable C hO
  rw [← hCS, ← hDS, Set.preimage_sUnion]
  apply MeasurableSet.biUnion hDc
  intro B hB
  obtain ⟨f,r,rfl,_⟩ := hDC hB
  exact measurableSet_lt (hdist f) measurable_const

/-- Math Workspace anchor: h-9f4262214b50c26c。真实联合随机场的 L² 随机变量表示。 -/
theorem sectionField_memLp_rep [IsSeparable ν] {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (sectionField ν F) 2 μ ∧
    (∀ᵐ t ∂μ, (fun x => sectionField ν F t x) =ᵐ[ν] fun x => F (t,x)) := by
  letI : MeasurableSpace (Lp ℂ 2 ν) := borel _
  letI : BorelSpace (Lp ℂ 2 ν) := ⟨rfl⟩
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hm := sectionField_measurable (ν := ν) hFm
  have hM : AEStronglyMeasurable (sectionField ν F) μ := hm.aestronglyMeasurable
  have hi := (memLp_two_iff_integrable_sq_norm hF.1).1 hF
  have hgood : ∀ᵐ t ∂μ, MemLp (fun x => F (t,x)) 2 ν := by
    filter_upwards [hi.prod_right_ae] with t ht
    have h : AEStronglyMeasurable (fun x => F (t,x)) ν :=
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm h).2 ht
  have hrep := hgood.mono fun t ht => sectionField_ae ht
  refine ⟨(memLp_two_iff_integrable_sq_norm hM).2 ?_, hrep⟩
  apply hi.integral_prod_left.congr
  filter_upwards [hgood] with t ht
  change intensity ν (fun x => F (t,x)) = ‖sectionField ν F t‖ ^ 2
  unfold sectionField
  rw [dif_pos ht]
  exact intensity_eq_norm_sq ht


omit [SFinite μ] in
/-- Math Workspace anchor: h-9f4262214b50c26c。原书逐样本有限总能量推出积空间平方可积。 -/
theorem joint_memLp_of_sample_energy {F : Ω × X → ℂ} (hFm : Measurable F)
    (hsec : ∀ᵐ t ∂μ, MemLp (fun x => F (t,x)) 2 ν)
    (henergy : Integrable (fun t => ∫ x, ‖F (t,x)‖ ^ 2 ∂ν) μ) :
    MemLp F 2 (μ.prod ν) := by
  have hc : AEStronglyMeasurable F (μ.prod ν) := hFm.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hc).2
  apply (integrable_prod_iff (hc.norm.pow 2)).2
  refine ⟨hsec.mono (fun t ht => (memLp_two_iff_integrable_sq_norm ht.1).1 ht), ?_⟩
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using henergy

theorem sectionField_meanEnergy [IsSeparable ν] {F : Ω × X → ℂ}
    (hF : MemLp F 2 (μ.prod ν)) :
    meanEnergy μ (sectionField ν F) = ∫ x, pointIntensity μ F x ∂ν := by
  have hr := ((memLp_two_iff_integrable_sq_norm hF.1).1 hF).prod_right_ae
  have hm := hF.1.prodMk_left
  have ht : ∀ᵐ t ∂μ, MemLp (fun x => F (t,x)) 2 ν := by
    filter_upwards [hm, hr] with t htm hti
    exact (memLp_two_iff_integrable_sq_norm htm).2 hti
  rw [pointIntensity_tonelli hF]
  unfold meanEnergy
  apply integral_congr_ae
  filter_upwards [ht] with t h
  rw [sectionField, dif_pos h]
  exact (intensity_eq_norm_sq h).symm

omit [SFinite ν] [SFinite μ] in
theorem norm_product_L2_bound {X' : Type*} [MeasurableSpace X'] {ρ : Measure X'}
    {f g : X' → ℂ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂ρ ≤ Real.sqrt (intensity ρ f) * Real.sqrt (intensity ρ g) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have H := integral_mul_norm_le_Lp_mul_Lq hp
    (by simpa using hf) (by simpa using hg)
  simpa only [intensity, Real.rpow_two, Real.sqrt_eq_rpow] using H

def integralKernelApply (ν : Measure X) (W : X × X → ℂ) (u : X → ℂ) (x : X) : ℂ :=
  ∫ y, W (x,y) * u y ∂ν

theorem integralKernelApply_cs {W : X × X → ℂ} (hW : MemLp W 2 (ν.prod ν))
    {u : X → ℂ} (hu : MemLp u 2 ν) :
    ∀ᵐ x ∂ν, ‖integralKernelApply ν W u x‖ ^ 2 ≤
      (∫ y, ‖W (x,y)‖ ^ 2 ∂ν) * intensity ν u := by
  have hm := hW.1.prodMk_left
  have hi := ((memLp_two_iff_integrable_sq_norm hW.1).1 hW).prod_right_ae
  filter_upwards [hm,hi] with x hx hxi
  have hw : MemLp (fun y => W (x,y)) 2 ν := (memLp_two_iff_integrable_sq_norm hx).2 hxi
  have hc := coherence_bound (f := fun y => star (W (x,y))) (g := u) hw.star hu
  change ‖(∫ y, conj (star (W (x,y))) * u y ∂ν)‖ ^ 2 ≤ _ at hc
  simp only [starRingEnd_apply, star_star, intensity, norm_star] at hc
  exact hc

theorem integralKernelApply_memLp {W : X × X → ℂ} (hWm : Measurable W)
    (hW : MemLp W 2 (ν.prod ν))
    {u : X → ℂ} (hum : Measurable u) (hu : MemLp u 2 ν) :
    MemLp (integralKernelApply ν W u) 2 ν := by
  have hM : StronglyMeasurable (integralKernelApply ν W u) :=
    (hWm.mul (hum.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  apply (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).2
  have hi := (((memLp_two_iff_integrable_sq_norm hW.1).1 hW).integral_prod_left).mul_const (intensity ν u)
  apply hi.mono' (hM.aestronglyMeasurable.norm.pow 2)
  filter_upwards [integralKernelApply_cs hW hu] with x hx
  change ‖(‖integralKernelApply ν W u x‖ ^ 2 : ℝ)‖ ≤ _
  rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

-- The weak Fubini identity really uses the joint scalar field, not a finite matrix substitute.
theorem covariance_kernel_weak [IsSeparable ν] {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) {u v : X → ℂ}
    (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    inner ℂ (hv.toLp v) (covariance μ (sectionField ν F) (hu.toLp u)) =
      ∫ p : X × X, conj (v p.1) * continuousKernel μ F p * u p.2 ∂(ν.prod ν) := by
  let J (r : Ω × (X × X)) : ℂ :=
    (conj (v r.2.1) * F (r.1,r.2.1)) * (conj (F (r.1,r.2.2)) * u r.2.2)
  have hJm : Measurable J := by
    unfold J
    fun_prop
  have hsec : ∀ᵐ t ∂μ, MemLp (fun x => F (t,x)) 2 ν := by
    have h1 := hF.1.prodMk_left
    have h2 := ((memLp_two_iff_integrable_sq_norm hF.1).1 hF).prod_right_ae
    exact h1.mp (h2.mono fun t h2 h1 => (memLp_two_iff_integrable_sq_norm h1).2 h2)
  have hi : Integrable (fun t => (Real.sqrt (intensity ν v) * Real.sqrt (intensity ν u)) *
      ∫ x, ‖F (t,x)‖ ^ 2 ∂ν) μ :=
    (((memLp_two_iff_integrable_sq_norm hF.1).1 hF).integral_prod_left).const_mul _
  have hJi : Integrable J (μ.prod (ν.prod ν)) := by
    apply (integrable_prod_iff hJm.aestronglyMeasurable).2
    refine ⟨?_, ?_⟩
    · filter_upwards [hsec] with t ht
      have hleft : Integrable (fun x => conj (v x) * F (t,x)) ν := hv.star.integrable_mul ht
      have hright : Integrable (fun y => conj (F (t,y)) * u y) ν := ht.star.integrable_mul hu
      exact hleft.mul_prod hright
    · apply hi.mono' (hJm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      filter_upwards [hsec] with t ht
      have hN1 := norm_product_L2_bound hv ht
      have hN2 := norm_product_L2_bound ht hu
      have hn1 : 0 ≤ ∫ x, ‖v x‖ * ‖F (t,x)‖ ∂ν :=
        integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hn2 : 0 ≤ ∫ y, ‖F (t,y)‖ * ‖u y‖ ∂ν :=
        integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      change ‖∫ p : X × X, ‖J (t,p)‖ ∂(ν.prod ν)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hJnorm : (∫ p : X × X, ‖J (t,p)‖ ∂(ν.prod ν)) =
          (∫ x, ‖v x‖ * ‖F (t,x)‖ ∂ν) * ∫ y, ‖F (t,y)‖ * ‖u y‖ ∂ν := by
        simp only [J, norm_mul, RCLike.norm_conj]
        exact integral_prod_mul (fun x => ‖v x‖ * ‖F (t,x)‖) (fun y => ‖F (t,y)‖ * ‖u y‖)
      rw [hJnorm]
      apply (mul_le_mul hN1 hN2 hn2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans
      rw [show (Real.sqrt (intensity ν v) * Real.sqrt (intensity ν fun x => F (t,x))) *
          (Real.sqrt (intensity ν fun x => F (t,x)) * Real.sqrt (intensity ν u)) =
          (Real.sqrt (intensity ν v) * Real.sqrt (intensity ν u)) *
          (Real.sqrt (intensity ν fun x => F (t,x))) ^ 2 by ring,
        Real.sq_sqrt (intensity_nonneg _)]
      exact le_rfl
  have hA := (sectionField_memLp_rep hFm hF).1
  rw [covariance_weak_form hA]
  calc
    _ = ∫ t, (∫ p, J (t,p) ∂(ν.prod ν)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsec] with t ht
      have hAeq : sectionField ν F t = ht.toLp (fun x => F (t,x)) := by
        simp [sectionField, ht]
      rw [hAeq, ← cross_eq_inner hv ht, ← cross_eq_inner ht hu]
      unfold cross
      exact (integral_prod_mul _ _).symm
    _ = ∫ r, J r ∂(μ.prod (ν.prod ν)) := (integral_prod J hJi).symm
    _ = ∫ p, (∫ t, J (t,p) ∂μ) ∂(ν.prod ν) := integral_prod_symm _ hJi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      change (∫ t, (conj (v p.1) * F (t,p.1)) * (conj (F (t,p.2)) * u p.2) ∂μ) =
        conj (v p.1) * continuousKernel μ F p * u p.2
      calc
        _ = ∫ t, (conj (v p.1) * (F (t,p.1) * conj (F (t,p.2)))) * u p.2 ∂μ := by
          apply integral_congr_ae
          filter_upwards with t
          ring
        _ = (∫ t, conj (v p.1) * (F (t,p.1) * conj (F (t,p.2))) ∂μ) * u p.2 :=
          integral_mul_const _ _
        _ = _ := by
          congr 1
          exact integral_const_mul _ _


omit [SFinite ν] [SFinite μ] in
theorem integralKernelApply_congr {W : X × X → ℂ} {u v : X → ℂ}
    (h : u =ᵐ[ν] v) (x : X) : integralKernelApply ν W u x = integralKernelApply ν W v x := by
  unfold integralKernelApply
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

omit [SFinite ν] in
theorem kernel_test_memLp {u v : X → ℂ} (hum : Measurable u) (hvm : Measurable v)
    (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    MemLp (fun p : X × X => conj (v p.1) * u p.2) 2 (ν.prod ν) := by
  have he : Measurable (fun p : X × X => conj (v p.1) * u p.2) := by fun_prop
  have h1 := (memLp_two_iff_integrable_sq_norm hv.1).1 hv
  have h2 := (memLp_two_iff_integrable_sq_norm hu.1).1 hu
  apply (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).2
  convert h1.mul_prod h2 using 1
  funext p
  simp only [norm_mul, RCLike.norm_conj, mul_pow]

theorem covariance_kernel_apply [IsSeparable ν] {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) {u : X → ℂ} (hum : Measurable u) (hu : MemLp u 2 ν) :
    (fun x => covariance μ (sectionField ν F) (hu.toLp u) x) =ᵐ[ν]
      integralKernelApply ν (continuousKernel μ F) u := by
  let W := continuousKernel μ F
  have hWm := (measurable_continuousKernel (μ := μ) hFm).measurable
  have hW := continuousKernel_memLp hFm hF
  let w := integralKernelApply ν W u
  have hw := integralKernelApply_memLp hWm hW hum hu
  have he : covariance μ (sectionField ν F) (hu.toLp u) = hw.toLp w := by
    apply ext_inner_left ℂ
    intro V
    let v := (Lp.memLp V).1.mk (fun x => V x)
    have hvm : Measurable v := (Lp.memLp V).1.stronglyMeasurable_mk.measurable
    have hvae : (fun x => V x) =ᵐ[ν] v := (Lp.memLp V).1.ae_eq_mk
    have hv := MemLp.ae_eq hvae (Lp.memLp V)
    have hV : V = hv.toLp v := by
      apply Lp.ext
      exact hvae.trans hv.coeFn_toLp.symm
    rw [hV, covariance_kernel_weak hFm hF hum hvm hu hv, ← cross_eq_inner hv hw]
    have hJ : Integrable (fun p : X × X => conj (v p.1) * W p * u p.2) (ν.prod ν) := by
      have h := (kernel_test_memLp hum hvm hu hv).integrable_mul hW
      apply h.congr
      filter_upwards with p
      change (conj (v p.1) * u p.2) * W p = conj (v p.1) * W p * u p.2
      ring
    rw [integral_prod _ hJ]
    unfold cross
    apply integral_congr_ae
    filter_upwards with x
    change (∫ y, conj (v x) * W (x,y) * u y ∂ν) = conj (v x) * ∫ y, W (x,y) * u y ∂ν
    calc
      _ = ∫ y, conj (v x) * (W (x,y) * u y) ∂ν := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := integral_const_mul _ _
  rw [he]
  exact hw.coeFn_toLp

/-- Math Workspace anchor: h-9f4262214b50c26c。实际 L² 核算子积分表示。 -/
theorem covariance_kernel_applyLp [IsSeparable ν] {F : Ω × X → ℂ}
    (hFm : Measurable F) (hF : MemLp F 2 (μ.prod ν)) (u : Lp ℂ 2 ν) :
    (fun x => covariance μ (sectionField ν F) u x) =ᵐ[ν]
      integralKernelApply ν (continuousKernel μ F) (fun x => u x) := by
  let v := (Lp.memLp u).1.mk (fun x => u x)
  have hvm : Measurable v := (Lp.memLp u).1.stronglyMeasurable_mk.measurable
  have hvae : (fun x => u x) =ᵐ[ν] v := (Lp.memLp u).1.ae_eq_mk
  have hv := MemLp.ae_eq hvae (Lp.memLp u)
  have he : u = hv.toLp v := Lp.ext (hvae.trans hv.coeFn_toLp.symm)
  have h := covariance_kernel_apply hFm hF hvm hv
  calc
    (fun x => covariance μ (sectionField ν F) u x) =ᵐ[ν] integralKernelApply ν (continuousKernel μ F) v := by
      rw [he]; exact h
    _ =ᵐ[ν] _ := Eventually.of_forall fun x => integralKernelApply_congr hvae.symm x

-- Nonnegative countable Tonelli with summability in ℝ, not a formally zero divergent tsum.
omit [SFinite ν] [SFinite μ] in
theorem countable_energy_integrals {ι Y : Type*} [Countable ι] [MeasurableSpace Y]
    {ρ : Measure Y} (q : ι → Y → ℝ) (Q : Y → ℝ)
    (hq : ∀ i, Integrable (q i) ρ) (hn : ∀ i y, 0 ≤ q i y)
    (hQ : Integrable Q ρ) (hQn : ∀ᵐ y ∂ρ, 0 ≤ Q y)
    (hs : ∀ᵐ y ∂ρ, HasSum (fun i => q i y) (Q y)) :
    Summable (fun i => ∫ y, q i y ∂ρ) ∧
      ∑' i, (∫ y, q i y ∂ρ) = ∫ y, Q y ∂ρ := by
  have hqnn (i : ι) : 0 ≤ ∫ y, q i y ∂ρ := integral_nonneg (hn i)
  have hQnn : 0 ≤ ∫ y, Q y ∂ρ := integral_nonneg_of_ae hQn
  have H : ∑' i, ENNReal.ofReal (∫ y, q i y ∂ρ) = ENNReal.ofReal (∫ y, Q y ∂ρ) := by
    simp_rw [ofReal_integral_eq_lintegral_ofReal (hq _) (Eventually.of_forall (hn _))]
    rw [← lintegral_tsum (fun i => (hq i).1.aemeasurable.ennreal_ofReal)]
    calc
      _ = ∫⁻ y, ENNReal.ofReal (Q y) ∂ρ := by
        apply lintegral_congr_ae
        filter_upwards [hs] with y hy
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hn i y) hy.summable, hy.tsum_eq]
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hQ hQn).symm
  have hi := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (∫ y, q i y ∂ρ))
    (H.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨by simpa only [ENNReal.toReal_ofReal (hqnn _)] using hi, ?_⟩
  have he := congrArg ENNReal.toReal H
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal hQnn] at he
  simpa only [ENNReal.toReal_ofReal (hqnn _)] using he

/-- Math Workspace anchor: h-9f4262214b50c26c。任意可数完备正交基的 Hilbert–Schmidt 范数恒等式。 -/
theorem covariance_kernel_hilbertSchmidt [IsSeparable ν]
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
    {F : Ω × X → ℂ} (hFm : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    let K := covariance μ (sectionField ν F)
    Summable (fun i => ‖K (b i)‖ ^ 2) ∧
    (∑' i, ‖K (b i)‖ ^ 2) = ∫ p, ‖continuousKernel μ F p‖ ^ 2 ∂(ν.prod ν) := by
  let K := covariance μ (sectionField ν F)
  let W := continuousKernel μ F
  have hW := continuousKernel_memLp hFm hF
  have hWi := (memLp_two_iff_integrable_sq_norm hW.1).1 hW
  let q (i : ι) (x : X) : ℝ := ‖K (b i) x‖ ^ 2
  let Q (x : X) : ℝ := ∫ y, ‖W (x,y)‖ ^ 2 ∂ν
  have hq (i : ι) : Integrable (q i) ν := intensity_integrable (Lp.memLp (K (b i)))
  have hQ : Integrable Q ν := hWi.integral_prod_left
  have hQn (x : X) : 0 ≤ Q x := integral_nonneg fun _ => sq_nonneg _
  have hrows : ∀ᵐ x ∂ν, MemLp (fun y => W (x,y)) 2 ν := by
    filter_upwards [hW.1.prodMk_left,hWi.prod_right_ae] with x hx hy
    exact (memLp_two_iff_integrable_sq_norm hx).2 hy
  have hker : ∀ᵐ x ∂ν, ∀ i, K (b i) x = integralKernelApply ν W (fun y => b i y) x :=
    ae_all_iff.mpr fun i => covariance_kernel_applyLp hFm hF (b i)
  have hsum : ∀ᵐ x ∂ν, HasSum (fun i => q i x) (Q x) := by
    filter_upwards [hrows,hker] with x hx hkr
    let Frow := (hx.star).toLp (star (fun y => W (x,y)))
    have he (i : ι) : K (b i) x = inner ℂ Frow (b i) := by
      have H := cross_eq_inner hx.star (Lp.memLp (b i))
      rw [Lp.toLp_coeFn] at H
      rw [hkr]
      calc
        _ = cross ν (star (fun y => W (x,y))) (fun y => b i y) := by
          unfold integralKernelApply cross
          apply integral_congr_ae
          filter_upwards with y
          simp only [Pi.star_apply, starRingEnd_apply, star_star]
        _ = _ := H
    have hsum' := hilbert_parseval_hasSum b Frow
    have he' (i : ι) : q i x = ‖inner ℂ (b i) Frow‖ ^ 2 := by
      unfold q
      rw [he, ← inner_conj_symm Frow (b i), RCLike.norm_conj]
    have hnorm : ‖Frow‖ ^ 2 = Q x := by
      unfold Frow Q
      rw [← intensity_eq_norm_sq hx.star]
      simp only [intensity, Pi.star_apply, norm_star]
    simpa only [he', ← hnorm] using hsum'
  obtain ⟨ha,hb⟩ := countable_energy_integrals q Q hq (fun _ _ => sq_nonneg _)
    hQ (Eventually.of_forall hQn) hsum
  have hqi (i : ι) : ∫ x, q i x ∂ν = ‖K (b i)‖ ^ 2 := by
    have hf := intensity_eq_norm_sq (Lp.memLp (K (b i)))
    rw [Lp.toLp_coeFn] at hf
    exact hf
  simp_rw [hqi] at ha hb
  exact ⟨ha, hb.trans (integral_prod _ hWi).symm⟩


omit [SFinite ν] in
theorem pairMode_memLp (f : Lp ℂ 2 ν) :
    MemLp (fun p : X × X => f p.1 * conj (f p.2)) 2 (ν.prod ν) := by
  have hf := Lp.memLp f
  have h1 := hf.1.comp_fst (ν := ν)
  have h2 := hf.1.comp_snd (μ := ν)
  have hm : AEStronglyMeasurable (fun p : X × X => f p.1 * conj (f p.2)) (ν.prod ν) :=
    h1.mul (Complex.continuous_conj.comp_aestronglyMeasurable h2)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  have hi := intensity_integrable hf
  convert hi.mul_prod hi using 1
  funext p
  simp only [norm_mul, RCLike.norm_conj, mul_pow]

def pairMode (f : Lp ℂ 2 ν) : Lp ℂ 2 (ν.prod ν) :=
  (pairMode_memLp f).toLp (fun p : X × X => f p.1 * conj (f p.2))

theorem pairMode_inner (f g : Lp ℂ 2 ν) :
    inner ℂ (pairMode f) (pairMode g) = inner ℂ f g * inner ℂ g f := by
  have h := cross_eq_inner (pairMode_memLp f) (pairMode_memLp g)
  have hfg := cross_eq_inner (Lp.memLp f) (Lp.memLp g)
  have hgf := cross_eq_inner (Lp.memLp g) (Lp.memLp f)
  rw [Lp.toLp_coeFn,Lp.toLp_coeFn] at hfg hgf
  rw [← hfg, ← hgf]
  change inner ℂ (pairMode f) (pairMode g) = _
  rw [show inner ℂ (pairMode f) (pairMode g) = _ from h.symm]
  unfold cross
  calc
    _ = ∫ p : X × X, (conj (f p.1) * g p.1) * (conj (g p.2) * f p.2) ∂(ν.prod ν) := by
      apply integral_congr_ae
      filter_upwards with p
      rw [map_mul, starRingEnd_self_apply]
      ring
    _ = _ := integral_prod_mul (fun x => conj (f x) * g x) (fun y => conj (g y) * f y)

theorem pairMode_orthonormal {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    Orthonormal ℂ (fun i => pairMode (b i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [pairMode_inner, orthonormal_iff_ite.mp b.orthonormal,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases h : i = j
  · subst j; simp
  · simp [h,Ne.symm h]

theorem pairMode_kernel_inner [IsSeparable ν] {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) (f : Lp ℂ 2 ν) :
    inner ℂ (pairMode f) ((continuousKernel_memLp hFm hF).toLp (continuousKernel μ F)) =
      inner ℂ f (covariance μ (sectionField ν F) f) := by
  let W := continuousKernel μ F
  have hc := cross_eq_inner (pairMode_memLp f) (continuousKernel_memLp hFm hF)
  change _ = inner ℂ f (covariance μ (sectionField ν F) f)
  rw [show inner ℂ (pairMode f) ((continuousKernel_memLp hFm hF).toLp W) = _ from hc.symm]
  let K := covariance μ (sectionField ν F)
  have H := cross_eq_inner (Lp.memLp f) (Lp.memLp (K f))
  rw [Lp.toLp_coeFn,Lp.toLp_coeFn] at H
  change _ = inner ℂ f (K f)
  rw [← H]
  have hInt : Integrable (fun p : X × X => conj (f p.1) * W p * f p.2) (ν.prod ν) := by
    have hi := cross_integrable (pairMode_memLp f) (continuousKernel_memLp hFm hF)
    apply hi.congr
    filter_upwards with p
    change conj (f p.1 * conj (f p.2)) * W p = _
    rw [map_mul, starRingEnd_self_apply]
    ring
  unfold cross
  calc
    _ = ∫ p : X × X, conj (f p.1) * W p * f p.2 ∂(ν.prod ν) := by
      apply integral_congr_ae
      filter_upwards with p
      rw [map_mul, starRingEnd_self_apply]
      ring
    _ = ∫ x, (∫ y, conj (f x) * W (x,y) * f y ∂ν) ∂ν := integral_prod _ hInt
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [covariance_kernel_applyLp hFm hF f] with x hx
      change _ = conj (f x) * K f x
      rw [hx]
      unfold integralKernelApply
      calc
        _ = ∫ y, conj (f x) * (W (x,y) * f y) ∂ν := by
          apply integral_congr_ae
          filter_upwards with y
          ring
        _ = _ := integral_const_mul _ _

/-- Math Workspace anchor: h-3526630668b5f0d0。实际连续核的 L² 谱级数收敛。 -/
theorem covariance_kernel_spectral_expansion [IsSeparable ν] {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) (lam : ι → ℝ)
    (he : ∀ i, covariance μ (sectionField ν F) (b i) = (lam i : ℂ) • b i) :
    HasSum (fun i => (lam i : ℂ) • pairMode (b i))
      ((continuousKernel_memLp hFm hF).toLp (continuousKernel μ F)) := by
  let V (i : ι) := pairMode (b i)
  let W := (continuousKernel_memLp hFm hF).toLp (continuousKernel μ F)
  let K := covariance μ (sectionField ν F)
  have hA := (sectionField_memLp_rep hFm hF).1
  obtain ⟨hlam, hlamsum, _⟩ := covariance_eigen_trace b hA lam he
  have hO := pairMode_orthonormal b
  have hsum : Summable (fun i => (lam i : ℂ) • V i) := by
    apply Summable.of_norm
    have hn (i : ι) : ‖(lam i : ℂ) • V i‖ = lam i := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam i), hO.1]
      ring
    simpa only [hn] using hlamsum
  have hcoeff (i : ι) : inner ℂ (V i) W = (lam i : ℂ) := by
    rw [pairMode_kernel_inner hFm hF, he, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
    simp
  have hHS := covariance_kernel_hilbertSchmidt b hFm hF
  have hn (i : ι) : ‖K (b i)‖ ^ 2 = lam i ^ 2 := by
    change ‖covariance μ (sectionField ν F) (b i)‖ ^ 2 = _
    rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hlam i), b.orthonormal.1]
    simp
  change Summable (fun i => ‖K (b i)‖ ^ 2) ∧
    (∑' i, ‖K (b i)‖ ^ 2) = intensity (ν.prod ν) (continuousKernel μ F) at hHS
  rw [intensity_eq_norm_sq (continuousKernel_memLp hFm hF)] at hHS
  change Summable (fun i => ‖K (b i)‖ ^ 2) ∧ _ = ‖W‖ ^ 2 at hHS
  simp_rw [hn] at hHS
  obtain ⟨hlamsq,hlameq⟩ := hHS
  let T := ∑' i, (lam i : ℂ) • V i
  have htcoeff (i : ι) : inner ℂ (V i) T = (lam i : ℂ) := by
    have hh := (hsum.hasSum.mapL (innerSL ℂ (V i))).tsum_eq
    change (∑' j, inner ℂ (V i) ((lam j : ℂ) • V j)) = inner ℂ (V i) T at hh
    rw [← hh, tsum_eq_single i]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hO.1]; simp
    · intro j hj
      rw [inner_smul_right, hO.2 (Ne.symm hj), mul_zero]
  have hlamcomplex : (∑' i, ((lam i ^ 2 : ℝ) : ℂ)) = (‖W‖ ^ 2 : ℝ) := by
    have hh := (hlamsq.hasSum.mapL (RCLike.ofRealLI (K := ℂ)).toContinuousLinearMap).tsum_eq
    simpa only [RCLike.ofRealLI_apply, hlameq] using hh
  have hWT : inner ℂ W T = (‖W‖ ^ 2 : ℝ) := by
    have hh := (hsum.hasSum.mapL (innerSL ℂ W)).tsum_eq
    change (∑' i, inner ℂ W ((lam i : ℂ) • V i)) = inner ℂ W T at hh
    rw [← hh]
    have hi (i : ι) : inner ℂ W ((lam i : ℂ) • V i) = ((lam i ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, ← inner_conj_symm W (V i), hcoeff, Complex.conj_ofReal, Complex.ofReal_pow, pow_two]
    simp_rw [hi]
    exact hlamcomplex
  have hTT : inner ℂ T T = (‖W‖ ^ 2 : ℝ) := by
    have hh := (hsum.hasSum.mapL (innerSL ℂ T)).tsum_eq
    change (∑' i, inner ℂ T ((lam i : ℂ) • V i)) = inner ℂ T T at hh
    rw [← hh]
    have hi (i : ι) : inner ℂ T ((lam i : ℂ) • V i) = ((lam i ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, ← inner_conj_symm T (V i), htcoeff, Complex.conj_ofReal, Complex.ofReal_pow, pow_two]
    simp_rw [hi]
    exact hlamcomplex
  have hnorm : ‖T‖ ^ 2 = ‖W‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K] at hTT
    change ((‖T‖ : ℝ) : ℂ)^2 = ((‖W‖^2 : ℝ) : ℂ) at hTT
    rw [← Complex.ofReal_pow] at hTT
    exact Complex.ofReal_injective hTT
  have hzero : ‖W - T‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hWT]
    change ‖W‖ ^ 2 - 2 * ((‖W‖ ^ 2 : ℝ) : ℂ).re + ‖T‖ ^ 2 = 0
    rw [Complex.ofReal_re, hnorm]
    ring
  have hWT' : T = W := (sub_eq_zero.mp ((norm_eq_zero).mp (eq_zero_of_pow_eq_zero hzero))).symm
  change HasSum (fun i => (lam i : ℂ) • V i) W
  rw [← hWT']
  exact hsum.hasSum


omit [SFinite μ] in
theorem zero_eigen_coefficient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : Ω → H} (hA : MemLp A 2 μ) (b : H)
    (he : covariance μ A b = 0) : (fun t => inner ℂ b (A t)) =ᵐ[μ] 0 := by
  have hq := (covariance_quadratic hA b).2
  rw [he, inner_zero_right] at hq
  have hzero : ∫ t, ‖inner ℂ b (A t)‖ ^ 2 ∂μ = 0 := Complex.ofReal_eq_zero.mp hq.symm
  have H := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (covariance_quadratic hA b).1).1 hzero
  filter_upwards [H] with t ht
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero ht)

omit [CompleteSpace H] [SFinite μ] in
theorem nonzero_covariance_has_positive_mode {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (lam : ι → ℝ) (hn : ∀ i, 0 ≤ lam i)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i)
    (hK : covariance μ A ≠ 0) : ∃ i, 0 < lam i := by
  by_contra! hc
  have hz (i : ι) : lam i = 0 := le_antisymm (hc i) (hn i)
  apply hK
  ext1 x
  have hs := (b.hasSum_repr x).mapL (covariance μ A)
  have hterm (i : ι) : covariance μ A ((b.repr x i) • b i) = 0 := by simp [he, hz]
  simp_rw [hterm] at hs
  simpa only [tsum_zero, ContinuousLinearMap.zero_apply] using hs.tsum_eq.symm

/-- Math Workspace anchor: h-3526630668b5f0d0。真实连续核谱级数、迹及随机系数。 -/
theorem continuous_covariance_spectral [IsProbabilityMeasure μ] [IsSeparable ν]
    {F : Ω × X → ℂ} (hFm : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    let A := sectionField ν F
    let K := covariance μ A
    ∃ (ι : Type w) (_ : Countable ι) (b : HilbertBasis ι ℂ (Lp ℂ 2 ν))
      (lam : ι → ℝ),
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, K (b i) = (lam i : ℂ) • b i) ∧
      (K ≠ 0 → ∃ i, 0 < lam i) ∧
      HasSum (fun i : {i // 0 < lam i} => (lam i : ℂ) • pairMode (b i))
        ((continuousKernel_memLp hFm hF).toLp (continuousKernel μ F)) ∧
      HasSum (fun i : {i // 0 < lam i} => lam i) (∫ x, pointIntensity μ F x ∂ν) ∧
      (∀ i j, ∫ t, inner ℂ (b i) (A t) * conj (inner ℂ (b j) (A t)) ∂μ =
        if i = j then (lam i : ℂ) else 0) ∧
      ∀ i, lam i = 0 → (fun t => inner ℂ (b i) (A t)) =ᵐ[μ] 0 := by
  dsimp only
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Lp ℂ 2 ν) := inferInstance
  let A := sectionField ν F
  have hA := (sectionField_memLp_rep hFm hF).1
  obtain ⟨ι, hcount, b, lam, hn, he⟩ := covariance_complete_eigenbasis hA
  letI := hcount
  obtain ⟨_, hsum, htrace⟩ := covariance_eigen_trace b hA lam he
  have hkernel := covariance_kernel_spectral_expansion b hFm hF lam he
  have henergy := sectionField_meanEnergy hF
  have hsupport : Function.support lam ⊆ {i | 0 < lam i} := by
    intro i hi
    exact lt_of_le_of_ne (hn i) (Ne.symm hi)
  have hsupport' : Function.support (fun i => (lam i : ℂ) • pairMode (b i)) ⊆ {i | 0 < lam i} := by
    intro i hi
    have hz : lam i ≠ 0 := fun h => hi (by simp [h])
    exact lt_of_le_of_ne (hn i) (Ne.symm hz)
  refine ⟨ι, hcount, b, lam, hn, he, nonzero_covariance_has_positive_mode b lam hn he,
    (hasSum_subtype_iff_of_support_subset hsupport').2 hkernel, ?_,
    covariance_eigen_coefficients b hA lam he, ?_⟩
  · apply (hasSum_subtype_iff_of_support_subset hsupport).2
    rw [← henergy, ← htrace]
    exact hsum.hasSum
  · intro i hz
    apply zero_eigen_coefficient hA (b i)
    rw [he, hz]
    simp


/-- Math Workspace anchor: h-9f4262214b50c26c。真实连续正紧核积分算子与 Hilbert–Schmidt 范数恒等式。 -/
theorem continuous_covariance_kernel [IsProbabilityMeasure μ] [IsSeparable ν]
    {F : Ω × X → ℂ} (hFm : Measurable F) (hF : MemLp F 2 (μ.prod ν)) :
    let A := sectionField ν F
    let K := covariance μ A
    let W := continuousKernel μ F
    K.IsPositive ∧ IsSelfAdjoint K ∧ IsCompactOperator K ∧
    ‖K‖ ≤ meanEnergy μ A ∧
    (∀ u v, inner ℂ v (K u) = ∫ t, inner ℂ v (A t) * inner ℂ (A t) u ∂μ) ∧
    (∀ᵐ p ∂ν.prod ν, ‖W p‖ ^ 2 ≤ pointIntensity μ F p.1 * pointIntensity μ F p.2) ∧
    MemLp W 2 (ν.prod ν) ∧
    (∀ u : Lp ℂ 2 ν, (fun x => K u x) =ᵐ[ν] integralKernelApply ν W (fun x => u x)) ∧
    (∀ {ι : Type w} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)),
      Summable (fun i => ‖K (b i)‖ ^ 2) ∧
      (∑' i, ‖K (b i)‖ ^ 2) = ∫ p, ‖W p‖ ^ 2 ∂(ν.prod ν) ∧
      Real.sqrt (∑' i, ‖K (b i)‖ ^ 2) =
        ‖(continuousKernel_memLp hFm hF).toLp W‖) := by
  dsimp only
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Lp ℂ 2 ν) := inferInstance
  let A := sectionField ν F
  have hA := (sectionField_memLp_rep hFm hF).1
  let K := covariance μ A
  let W := continuousKernel μ F
  obtain ⟨hp,hs⟩ := covariance_positive hA
  refine ⟨hp,hs,covariance_isCompact hA,covariance_norm_le A,covariance_weak_form hA,
    continuousKernel_cs hFm hF,continuousKernel_memLp hFm hF,
    fun u => covariance_kernel_applyLp hFm hF u, ?_⟩
  intro ι b
  letI : Countable ι := orthonormal_family_countable b b.orthonormal
  obtain ⟨hf,he⟩ := covariance_kernel_hilbertSchmidt b hFm hF
  refine ⟨hf,he, ?_⟩
  rw [he]
  change Real.sqrt (intensity (ν.prod ν) W) = _
  rw [intensity_eq_norm_sq (continuousKernel_memLp hFm hF), Real.sqrt_sq (norm_nonneg _)]

/-- Math Workspace anchor: h-44f9dcc34e081cd1。真实有界线性变换下连续协方差及总能量。 -/
theorem continuous_covariance_propagation [IsSeparable ν]
    {F : Ω × X → ℂ} (hFm : Measurable F) (hF : MemLp F 2 (μ.prod ν))
    (U : Lp ℂ 2 ν →L[ℂ] G) :
    let A := sectionField ν F
    let K := covariance μ A
    let Kout := covariance μ (fun t => U (A t))
    Kout = U.comp (K.comp U.adjoint) ∧
    ((∀ x, ‖U x‖ = ‖x‖) →
      ((∀ z : ℂ, z ≠ 0 →
        (Module.End.HasEigenvalue (K : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z ↔
          Module.End.HasEigenvalue (Kout : G →ₗ[ℂ] G) z) ∧
        Module.finrank ℂ (Module.End.eigenspace (K : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z) =
        Module.finrank ℂ (Module.End.eigenspace (Kout : G →ₗ[ℂ] G) z)) ∧
        meanEnergy μ (fun t => U (A t)) = meanEnergy μ A)) ∧
    (‖U‖ ≤ 1 → meanEnergy μ (fun t => U (A t)) ≤ meanEnergy μ A) :=
  covariance_propagation (sectionField_memLp_rep hFm hF).1 U

omit [SFinite ν] [SFinite μ] in
theorem phaseMultiply_measurable {F : Ω × X → ℂ} (hFm : Measurable F)
    (φ : X → ℝ) (hφ : Measurable φ) : Measurable (phaseMultiply φ F) :=
  ((phase_measurable φ hφ).comp measurable_snd).mul hFm

omit [SFinite ν] [SFinite μ] in
theorem phaseMultiply_memLp {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) (φ : X → ℝ) (hφ : Measurable φ) :
    MemLp (phaseMultiply φ F) 2 (μ.prod ν) := by
  apply hF.of_le_mul (c := 1) (phaseMultiply_measurable hFm φ hφ).aestronglyMeasurable
  exact Eventually.of_forall fun p => by simp [phaseMultiply, norm_phase]

omit [SFinite ν] [SFinite μ] [CompleteSpace H] in
theorem covariance_congr_ae {A B : Ω → H} (h : A =ᵐ[μ] B) :
    covariance μ A = covariance μ B := by
  unfold covariance
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

/-- Math Workspace anchor: h-ad2fb441ccdf13f6。实际变换后联合标量场与 L² 乘子的相容性。 -/
theorem sectionField_phase_eq [IsSeparable ν]
    {F : Ω × X → ℂ} (hFm : Measurable F) (hF : MemLp F 2 (μ.prod ν))
    (φ : X → ℝ) (hφ : Measurable φ) :
    sectionField ν (phaseMultiply φ F) =ᵐ[μ]
      fun t => phaseLpIsometry φ hφ (sectionField ν F t) := by
  have ha := (sectionField_memLp_rep hFm hF).2
  have hb := (sectionField_memLp_rep (phaseMultiply_measurable hFm φ hφ)
      (phaseMultiply_memLp hFm hF φ hφ)).2
  have hc := phase_field_representation ha φ hφ
  filter_upwards [hb, hc] with t ht hc
  exact Lp.ext (ht.trans hc.symm)

/-- Math Workspace anchor: h-ad2fb441ccdf13f6。真实相位乘子作用下连续核、强度和谱不变量。 -/
theorem phase_screen_source [IsSeparable ν]
    {F : Ω × X → ℂ} (hFm : Measurable F) (hF : MemLp F 2 (μ.prod ν))
    (φ : X → ℝ) (hφ : Measurable φ) :
    let U := (phaseLpIsometry (ν := ν) φ hφ).toContinuousLinearMap
    let K := covariance μ (sectionField ν F)
    let Kout := covariance μ (sectionField ν (phaseMultiply φ F))
    (∀ x y, continuousKernel μ (phaseMultiply φ F) (x,y) =
      phase (φ x - φ y) * continuousKernel μ F (x,y)) ∧
    (∀ x, pointIntensity μ (phaseMultiply φ F) x = pointIntensity μ F x) ∧
    Function.Surjective U ∧ (∀ f, ‖U f‖ = ‖f‖) ∧
    Kout = U.comp (K.comp U.adjoint) ∧
    (∀ z : ℂ, z ≠ 0 →
      (Module.End.HasEigenvalue (K : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z ↔
        Module.End.HasEigenvalue (Kout : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z) ∧
      Module.finrank ℂ (Module.End.eigenspace (K : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z) =
      Module.finrank ℂ (Module.End.eigenspace (Kout : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) z)) := by
  dsimp only
  let U := (phaseLpIsometry (ν := ν) φ hφ).toContinuousLinearMap
  have hN : ∀ f, ‖U f‖ = ‖f‖ := (phaseLpIsometry φ hφ).norm_map
  have hA := (sectionField_memLp_rep hFm hF).1
  have hcov := covariance_congr_ae (sectionField_phase_eq hFm hF φ hφ)
  refine ⟨phaseMultiply_kernel φ F, phaseMultiply_intensity φ F,
    phaseLpIsometry_surjective φ hφ, hN, ?_, ?_⟩
  · rw [hcov]
    exact covariance_transport hA U
  · intro z hz
    rw [hcov]
    exact covariance_transport_eigenvalues hA U hN z hz

end Kernel
end MathLibrary.OpticalCoherence

import MathLibrary.FunctionalAnalysis.GalerkinNormError
import MathLibrary.FunctionalAnalysis.CompactOperatorSequences
import Mathlib.Analysis.InnerProductSpace.Spectrum

set_option autoImplicit false
noncomputable section
open Set Filter Metric Module End
open scoped Topology BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
local notation "Op" => H →L[𝕜] H

/-- The actual finite Galerkin endomorphism A=P T|V, distinct from its zero extension. -/
def galerkinFinite (T : Op) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] : V →ₗ[𝕜] V :=
  V.orthogonalProjection.toLinearMap.comp (T.toLinearMap.comp V.subtype)

omit [CompleteSpace H] in
theorem galerkinFinite_apply (T : Op) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] (x : V) :
    (galerkinFinite T V x : H) = galerkinProjection V (T x) := rfl

theorem galerkinFinite_symmetric (T : Op) (hT : IsSelfAdjoint T) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] :
    (galerkinFinite T V).IsSymmetric := by
  intro x y
  change ⟪(galerkinFinite T V x : H),(y:H)⟫_𝕜 = ⟪(x:H),(galerkinFinite T V y:H)⟫_𝕜
  rw [galerkinFinite_apply,galerkinFinite_apply]
  change ⟪V.starProjection (T x), (y:H)⟫_𝕜 = ⟪(x:H),V.starProjection (T y)⟫_𝕜
  rw [V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr y.property,
      ← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr x.property]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) x y

/-- A residual lower bound on an actual finite-dimensional self-adjoint space,
obtained from its orthonormal eigenvector basis, without adding zero-extension eigenvalues. -/
theorem finiteSymmetric_residual_eigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E) (hA : A.IsSymmetric) (w : E) (hw : w ≠ 0) (lam : 𝕜) :
    ∃ μ : 𝕜, HasEigenvalue A μ ∧ ‖μ-lam‖*‖w‖ ≤ ‖A w-lam • w‖ := by
  classical
  let n := Module.finrank 𝕜 E
  let b := hA.eigenvectorBasis (rfl : Module.finrank 𝕜 E = n)
  let e := hA.eigenvalues (rfl : Module.finrank 𝕜 E = n)
  have hn : 0<n := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨w,hw⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) (fun j => ‖(e j:𝕜)-lam‖) Finset.univ_nonempty
  refine ⟨(e i:𝕜),hA.hasEigenvalue_eigenvalues rfl i,?_⟩
  have hcoord (j : Fin n) : b.repr (A w-lam • w) j = ((e j:𝕜)-lam)*b.repr w j := by
    rw [map_sub,map_smul]
    change b.repr (A w) j - lam*b.repr w j = _
    rw [hA.eigenvectorBasis_apply_self_apply rfl]
    ring
  have he (x : E) : ‖x‖^2 = ∑ j : Fin n, ‖b.repr x j‖^2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hsq : (‖(e i:𝕜)-lam‖*‖w‖)^2 ≤ ‖A w-lam • w‖^2 := by
    rw [mul_pow,he w,he (A w-lam • w),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [hcoord,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hi j (Finset.mem_univ j)) 2) (sq_nonneg _)
  nlinarith [mul_nonneg (norm_nonneg ((e i:𝕜)-lam)) (norm_nonneg w),norm_nonneg (A w-lam • w)]

omit [CompleteSpace H] in
/-- Actual residual estimate for the projected original unit eigenvector. -/
theorem galerkin_projected_residual (T : Op) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V]
    (u : H) (hu : ‖u‖=1) (lam : 𝕜) (he : T u=lam • u) :
    ‖galerkinFinite T V (V.orthogonalProjection u)-lam • V.orthogonalProjection u‖ ≤ ‖T-galerkinLift T V‖ := by
  let P := galerkinProjection V
  have hP (x : H) : P (P x) = P x := V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)
  have hfix : P (galerkinLift T V u) = galerkinLift T V u := by
    change P (P (T (P u))) = P (T (P u))
    exact hP _
  change ‖(galerkinFinite T V (V.orthogonalProjection u) : H)-lam • P u‖ ≤ _
  rw [galerkinFinite_apply]
  have hres : P (T (P u))-lam • P u = P ((galerkinLift T V - T) u) := by
    change galerkinLift T V u - lam • P u = _
    rw [ContinuousLinearMap.sub_apply,map_sub,hfix,he,map_smul]
  change ‖P (T (P u))-lam • P u‖ ≤ _
  rw [hres]
  calc
    _ ≤ ‖(galerkinLift T V-T) u‖ := by simpa only [one_mul] using P.le_of_opNorm_le (galerkinProjection_norm V).1 ((galerkinLift T V-T) u)
    _ ≤ ‖galerkinLift T V-T‖*‖u‖ := (galerkinLift T V-T).le_opNorm u
    _ = _ := by rw [hu,mul_one,norm_sub_rev]

theorem galerkin_eigenvalue_near (T : Op) (hT : IsSelfAdjoint T)
    (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] (u : H) (hu : ‖u‖=1)
    (lam : 𝕜) (he : T u=lam • u) (hP : 0 < ‖galerkinProjection V u‖) :
    ∃ μ : 𝕜, HasEigenvalue (galerkinFinite T V) μ ∧
       ‖μ-lam‖ ≤ ‖T-galerkinLift T V‖/‖galerkinProjection V u‖ := by
  let w : V := V.orthogonalProjection u
  have hw : w≠0 := by intro h; exact (ne_of_gt hP) (by change ‖w‖=0; rw [h,norm_zero])
  obtain ⟨μ,hμ,hb⟩ := finiteSymmetric_residual_eigenvalue (galerkinFinite T V) (galerkinFinite_symmetric T hT V) w hw lam
  refine ⟨μ,hμ,(le_div_iff₀ hP).mpr ?_⟩
  exact hb.trans (galerkin_projected_residual T V u hu lam he)

/-- The actual finite eigenvalues converge to the chosen nonzero eigenvalue,
with no fictitious eigenvalue on the zero extension. -/
theorem galerkin_eigenvalue_sequence (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (V : ℕ → Submodule 𝕜 H) [∀ n, FiniteDimensional 𝕜 (V n)]
    (hV : ∀ x : H, Tendsto (fun n => galerkinProjection (V n) x) atTop (𝓝 x))
    (u : H) (hu : ‖u‖=1) (lam : 𝕜) (hlam : lam≠0) (he : T u=lam • u) :
    ∃ μ : ℕ → 𝕜, (∀ᶠ n in atTop, HasEigenvalue (galerkinFinite T (V n)) (μ n) ∧ μ n≠0) ∧
      Tendsto μ atTop (𝓝 lam) := by
  classical
  have hp : Tendsto (fun n => ‖galerkinProjection (V n) u‖) atTop (𝓝 1) := hu ▸ (hV u).norm
  have hpos : ∀ᶠ n in atTop, 0 < ‖galerkinProjection (V n) u‖ := hp.eventually (lt_mem_nhds zero_lt_one)
  let μ := fun n => if h : 0 < ‖galerkinProjection (V n) u‖ then Classical.choose (galerkin_eigenvalue_near T hT (V n) u hu lam he h) else lam
  have hb : ∀ᶠ n in atTop, HasEigenvalue (galerkinFinite T (V n)) (μ n) ∧
      ‖μ n-lam‖ ≤ ‖T-galerkinLift T (V n)‖/‖galerkinProjection (V n) u‖ := by
    filter_upwards [hpos] with n hn
    simpa only [μ,dif_pos hn] using Classical.choose_spec (galerkin_eigenvalue_near T hT (V n) u hu lam he hn)
  have hδ := (galerkin_compression_norm_error T hc hT V hV).2.2
  have hdiv : Tendsto (fun n => ‖T-galerkinLift T (V n)‖/‖galerkinProjection (V n) u‖) atTop (𝓝 0) := by
    simpa using hδ.div hp one_ne_zero
  have hnorm : Tendsto (fun n => ‖μ n-lam‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv (Eventually.of_forall fun _ => norm_nonneg _) (hb.mono fun _ hn => hn.2)
  have ht : Tendsto μ atTop (𝓝 lam) := (tendsto_iff_norm_sub_tendsto_zero).mpr hnorm
  have hnz : ∀ᶠ n in atTop, μ n≠0 := ht.eventually_ne hlam
  exact ⟨μ,by filter_upwards [hb,hnz] with n hn hnz; exact ⟨hn.1,hnz⟩,ht⟩

omit [CompleteSpace H] in
/-- Eigenvectors of actual finite compressions, not arbitrary zero-extension vectors. -/
theorem galerkinFinite_lift_eigenvector (T : Op) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V]
    (w : V) (μ : 𝕜) (hw : galerkinFinite T V w=μ • w) :
    galerkinLift T V (w:H)=μ • (w:H) := by
  have hP : galerkinProjection V (w:H)=w := V.starProjection_eq_self_iff.mpr w.property
  change galerkinProjection V (T (galerkinProjection V (w:H))) = _
  rw [hP,← galerkinFinite_apply]
  exact congrArg Subtype.val hw

/-- Every chosen sequence of normalized finite eigenvectors whose eigenvalues
approach a nonzero limit has an actual norm-convergent subsequence. -/
theorem galerkin_eigenvector_subsequence (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (V : ℕ → Submodule 𝕜 H) [∀ n, FiniteDimensional 𝕜 (V n)]
    (hV : ∀ x : H, Tendsto (fun n => galerkinProjection (V n) x) atTop (𝓝 x))
    (ι : ℕ → ℕ) (hι : StrictMono ι) (μ : ℕ → 𝕜) (lam : 𝕜) (hlam : lam≠0) (hμ : Tendsto μ atTop (𝓝 lam))
    (w : ∀ k, V (ι k)) (hw : ∀ k, ‖w k‖=1) (he : ∀ k, galerkinFinite T (V (ι k)) (w k)=μ k • w k) :
    ∃ u : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => (w (φ k):H)) atTop (𝓝 u) ∧
      ‖u‖=1 ∧ T u=lam • u ∧ HasEigenvalue T.toLinearMap lam := by
  let v : ℕ → H := fun k => (w k:H)
  have hvnorm (k : ℕ) : ‖v k‖=1 := hw k
  have hδ := (galerkin_compression_norm_error T hc hT V hV).2.2
  have hres (k : ℕ) : ‖T (v k)-μ k • v k‖ ≤ ‖T-galerkinLift T (V (ι k))‖ := by
    rw [← galerkinFinite_lift_eigenvector T (V (ι k)) (w k) (μ k) (he k)]
    change ‖(T-galerkinLift T (V (ι k))) (v k)‖ ≤ _
    have h := (T-galerkinLift T (V (ι k))).le_opNorm (v k)
    rwa [hvnorm,mul_one] at h
  have hr : Tendsto (fun k => ‖T (v k)-μ k • v k‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hδ.comp hι.tendsto_atTop) (fun _ => norm_nonneg _) hres
  have hb : Bornology.IsBounded (range v) := (compactOperator_sequence_bounded_iff v).mpr ⟨1,fun k => (hvnorm k).le⟩
  obtain ⟨y,φ,hφ,hy⟩ := (compactOperator_iff_boundedSequence T).mp hc v hb
  have hlim : Tendsto (fun k => μ (φ k) • v (φ k)) atTop (𝓝 y) := by
    apply hy.congr_dist
    have h := hr.comp hφ.tendsto_atTop
    simpa only [dist_eq_norm] using h
  have hμ' := hμ.comp hφ.tendsto_atTop
  have hnz : ∀ᶠ k in atTop, μ (φ k)≠0 := hμ'.eventually_ne hlam
  let u := lam⁻¹ • y
  have hv : Tendsto (fun k => v (φ k)) atTop (𝓝 u) := by
    apply ((hμ'.inv₀ hlam).smul hlim).congr'
    filter_upwards [hnz] with k hk
    change (μ (φ k))⁻¹ • (μ (φ k) • v (φ k)) = v (φ k)
    rw [smul_smul,inv_mul_cancel₀ hk,one_smul]
  have hun : ‖u‖=1 := tendsto_nhds_unique hv.norm (by simpa only [hvnorm] using tendsto_const_nhds)
  have hTu : T u=y := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hv) hy
  have hlamu : lam • u=y := tendsto_nhds_unique (hμ'.smul hv) hlim
  have heig : T u=lam • u := hTu.trans hlamu.symm
  have hne : u≠0 := by intro h; simp [h] at hun
  exact ⟨u,φ,hφ,hv,hun,heig,hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr heig,hne⟩⟩

/-- Any actual finite eigenvalue sequence provides the actual unit eigenvectors
needed for the reverse implication. -/
theorem galerkin_eigenvalue_limit (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (V : ℕ → Submodule 𝕜 H) [∀ n, FiniteDimensional 𝕜 (V n)]
    (hV : ∀ x : H, Tendsto (fun n => galerkinProjection (V n) x) atTop (𝓝 x))
    (ι : ℕ → ℕ) (hι : StrictMono ι) (μ : ℕ → 𝕜) (lam : 𝕜) (hlam : lam≠0) (hμ : Tendsto μ atTop (𝓝 lam))
    (he : ∀ k, HasEigenvalue (galerkinFinite T (V (ι k))) (μ k)) : HasEigenvalue T.toLinearMap lam := by
  have hunit (k : ℕ) : ∃ w : V (ι k), ‖w‖=1 ∧ galerkinFinite T (V (ι k)) w=μ k • w := by
    obtain ⟨x,hx,hne⟩ := (he k).exists_hasEigenvector
    have h := mem_eigenspace_iff.mp hx
    let a : 𝕜 := (‖x‖⁻¹:ℝ)
    refine ⟨a • x,?_,?_⟩
    · rw [norm_smul]
      change ‖((‖x‖⁻¹:ℝ):𝕜)‖*‖x‖=1
      rw [RCLike.norm_ofReal,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    · rw [map_smul,h,smul_comm]
  choose w hw hwe using hunit
  obtain ⟨u,φ,hφ,hlim,hun,hue,hueig⟩ := galerkin_eigenvector_subsequence T hc hT V hV ι hι μ lam hlam hμ w hw hwe
  exact hueig

/-- Both source directions of nonzero spectral matching for the genuine finite compression.
Math Workspace anchor: h-715c407d9f555a09 非零谱双向验证 -/
theorem galerkin_spectral_matching (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (V : ℕ → Submodule 𝕜 H) [∀ n, FiniteDimensional 𝕜 (V n)]
    (hV : ∀ x : H, Tendsto (fun n => galerkinProjection (V n) x) atTop (𝓝 x)) :
    (∀ (u : H) (lam : 𝕜), ‖u‖=1 → lam≠0 → T u=lam • u →
      (∀ n, 0 < ‖galerkinProjection (V n) u‖ → ∃ μ : 𝕜, HasEigenvalue (galerkinFinite T (V n)) μ ∧
        ‖μ-lam‖ ≤ ‖T-galerkinLift T (V n)‖/‖galerkinProjection (V n) u‖) ∧
      (∃ μ : ℕ → 𝕜, (∀ᶠ n in atTop, HasEigenvalue (galerkinFinite T (V n)) (μ n) ∧ μ n≠0) ∧ Tendsto μ atTop (𝓝 lam))) ∧
    (∀ (ι : ℕ → ℕ), StrictMono ι → ∀ (μ : ℕ → 𝕜) (lam : 𝕜), lam≠0 → Tendsto μ atTop (𝓝 lam) →
      ∀ w : ∀ k, V (ι k), (∀ k, ‖w k‖=1) → (∀ k, galerkinFinite T (V (ι k)) (w k)=μ k • w k) →
      ∃ u : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => (w (φ k):H)) atTop (𝓝 u) ∧
        ‖u‖=1 ∧ T u=lam • u ∧ HasEigenvalue T.toLinearMap lam) := by
  constructor
  · intro u lam hu hlam he
    exact ⟨fun n => galerkin_eigenvalue_near T hT (V n) u hu lam he,
      galerkin_eigenvalue_sequence T hc hT V hV u hu lam hlam he⟩
  · intro ι hι μ lam hlam hμ w hw he
    exact galerkin_eigenvector_subsequence T hc hT V hV ι hι μ lam hlam hμ w hw he

end MathLibrary.FunctionalAnalysis

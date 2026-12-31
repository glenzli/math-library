-- Corollary 14.6: non-selfadjoint compact spectrum and actual positive diagonal.
import MathLibrary.FunctionalAnalysis.FredholmChains
import MathLibrary.FunctionalAnalysis.CompactL2Diagonal
import Mathlib.Analysis.Normed.Operator.FredholmAlternative
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum

set_option autoImplicit false
noncomputable section
open Set Filter Function Module End Metric
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
local notation "Op" => X →L[ℂ] X

omit [CompleteSpace X] in
/-- The exact nonzero spectral equivalence is standard Mathlib. Its finite
multiplicity follows from the actual closed-range compact perturbation theorem. -/
theorem compactBanach_eigenspace_finite (K:Op) (hK:IsCompactOperator K) (z:ℂ) (hz:z≠0) :
    FiniteDimensional ℂ (eigenspace K.toLinearMap z) := by
  have h := fredholmDefect_ker_finite (z⁻¹ • K) (hK.smul z⁻¹)
  have he : eigenspace K.toLinearMap z=LinearMap.ker (fredholmDefect (z⁻¹ • K)).toLinearMap := by
    ext x
    rw [mem_eigenspace_iff]
    change K x=z • x ↔ x-z⁻¹ • K x=0
    rw [sub_eq_zero]
    constructor
    · intro hx; rw [hx,inv_smul_smul₀ hz]
    · intro hx
      calc
        K x = z • (z⁻¹ • K x) := by rw [smul_inv_smul₀ hz]
        _ = z • x := by rw [←hx]
  rw [he]
  exact h

omit [CompleteSpace X] in
theorem compactBanach_eigenvalues_finite (K:Op) (hK:IsCompactOperator K) (ε:ℝ) (hε:0<ε) :
    {z:ℂ | HasEigenvalue K.toLinearMap z ∧ ε≤‖z‖}.Finite := by
  classical
  by_contra hf
  let S : Set ℂ := {z:ℂ | HasEigenvalue K.toLinearMap z ∧ ε≤‖z‖}
  have hS : S.Infinite := hf
  let e := hS.natEmbedding S
  let z : ℕ→ℂ := fun n => e n
  have hz : Injective z := Subtype.val_injective.comp e.injective
  have hzε (n:ℕ) : ε≤‖z n‖ := (e n).property.2
  have hzn (n:ℕ) : z n≠0 := by
    intro h; have hh:=hzε n; rw [h,norm_zero] at hh; linarith
  have hv (n:ℕ) : ∃ v:X, HasEigenvector K.toLinearMap (z n) v :=
    (e n).property.1.exists_hasEigenvector
  choose v hv using hv
  have hl := eigenvectors_linearIndependent' K.toLinearMap z hz v hv
  have heig (n:ℕ) : K (v n)=z n • v n := mem_eigenspace_iff.mp (hv n).1
  let M (n:ℕ) := Submodule.span ℂ (v '' Iio n)
  have hm : Monotone M := fun n m h=>Submodule.span_mono (image_mono (Iio_subset_Iio h))
  have hfin (n:ℕ) : FiniteDimensional ℂ (M n) :=
    FiniteDimensional.span_of_finite ℂ ((finite_lt_nat n).image v)
  have hclosed (n:ℕ) : IsClosed (M n:Set X) := by
    letI := hfin n
    exact Submodule.closed_of_finiteDimensional _
  have hstrict (n:ℕ) : M n<M (n+1) := by
    refine lt_of_le_not_ge (hm (by omega)) fun h => ?_
    have hn : v n∈M (n+1) := Submodule.subset_span ⟨n,by simp,rfl⟩
    exact hl.notMem_span_image (show n∉Iio n by simp) (h hn)
  have hKmem (n:ℕ) : ∀ x∈M n,K x∈M n := by
    have hh : M n≤(M n).comap K.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change K (v i)∈M n
      rw [heig]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    exact fun x hx => hh hx
  have hdiff (n:ℕ) : ∀ x∈M (n+1),K x-z n•x∈M n := by
    let L : X→ₗ[ℂ] X:=K.toLinearMap-z n•LinearMap.id
    have hh : M (n+1)≤(M n).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change K (v i)-z n•v i∈M n
      rw [heig,←sub_smul]
      by_cases hi' : i=n
      · subst i; simp
      · have hi0 : i<n := by
          change i<n+1 at hi
          omega
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi0,rfl⟩)
    exact fun x hx=>hh hx
  choose w hw hnorm hfar using fun n=>fredholmChain_riesz_between (M n) (M (n+1)) (hstrict n) (hclosed n)
  have hb := (compactOperator_sequence_bounded_iff w).mpr ⟨1,fun n=>(hnorm n).le⟩
  apply fredholmCompact_no_separated K hK w hb (ε/2) (by positivity)
  intro i j hij
  have hsep (i j:ℕ) (hij:i<j) : ε/2<‖K (w j)-K (w i)‖ := by
    have hKi : K (w i)∈M j := hm (by omega) (hKmem (i+1) _ (hw i))
    have hDj : K (w j)-z j•w j∈M j := hdiff j _ (hw j)
    let y := (z j)⁻¹ • (K (w i)-(K (w j)-z j•w j))
    have hy : y∈M j := Submodule.smul_mem _ _ (Submodule.sub_mem _ hKi hDj)
    have he : z j•(w j-y)=K (w j)-K (w i) := by
      rw [smul_sub]
      dsimp [y]
      rw [smul_inv_smul₀ (hzn j)]
      abel
    rw [←he,norm_smul]
    have hh := mul_lt_mul_of_pos_left (hfar j y hy) ((norm_pos_iff.mpr (hzn j)))
    exact (by linarith [mul_le_mul_of_nonneg_right (hzε j) (show 0≤(1:ℝ)/2 by norm_num)] :
      ε/2≤‖z j‖*(1/2)).trans_lt hh
  rcases lt_or_gt_of_ne hij with hij|hji
  · rw [norm_sub_rev];exact hsep i j hij
  · exact hsep j i hji

theorem compactBanach_spectral_finite (K:Op) (hK:IsCompactOperator K) (ε:ℝ) (hε:0<ε) :
    {z:ℂ | z∈spectrum ℂ K ∧ ε≤‖z‖}.Finite := by
  apply (compactBanach_eigenvalues_finite K hK ε hε).subset
  intro z hz
  have hn : z≠0 := by
    intro h; have hh:=hz.2;rw [h,norm_zero] at hh; linarith
  exact ⟨(hK.hasEigenvalue_iff_mem_spectrum hn).mpr hz.1,hz.2⟩

theorem compactBanach_spectral_isolated (K:Op) (hK:IsCompactOperator K) (z:ℂ) (hz:z≠0) :
    ∃ δ:ℝ,0<δ ∧ ∀ w∈spectrum ℂ K, dist w z<δ→w=z := by
  let ε := ‖z‖/2
  have hε : 0<ε := by dsimp [ε]; positivity
  let F : Set ℂ := {w | w∈spectrum ℂ K ∧ ε≤‖w‖} \ {z}
  have hF : F.Finite := (compactBanach_spectral_finite K hK ε hε).diff
  have ho : IsOpen Fᶜ := hF.isClosed.isOpen_compl
  have hzF : z∈Fᶜ := by simp [F]
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho z hzF
  refine ⟨min r ε,lt_min hr hε,fun w hw hdist=>?_⟩
  by_contra hne
  have hd : dist w z<ε := hdist.trans_le (min_le_right _ _)
  have hd' : dist w z<r := hdist.trans_le (min_le_left _ _)
  have hn : ε≤‖w‖ := by
    rw [dist_eq_norm] at hd
    have h := norm_le_norm_add_norm_sub w z
    dsimp [ε] at *
    linarith
  exact (hball hd') ⟨⟨hw,hn⟩,by simpa using hne⟩

theorem compactBanach_spectral_limit (K:Op) (hK:IsCompactOperator K)
    (z:ℕ→ℂ) (hz:Injective z) (hs:∀ n,z n∈spectrum ℂ K) (a:ℂ)
    (ha:Tendsto z atTop (𝓝 a)) : a=0 := by
  by_contra hn
  obtain ⟨δ,hδ,hiso⟩ := compactBanach_spectral_isolated K hK a hn
  have he : ∀ᶠ n in atTop,dist (z n) a<δ :=
    ha (Metric.ball_mem_nhds a hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have h1 := hiso (z N) (hs N) (hN N le_rfl)
  have h2 := hiso (z (N+1)) (hs (N+1)) (hN (N+1) (by omega))
  have h := hz (h1.trans h2.symm)
  omega

omit [CompleteSpace X] in
theorem compactBanach_spectrum_zero (K:Op) (hK:IsCompactOperator K)
    (hinf:¬FiniteDimensional ℂ X) : 0∈spectrum ℂ K := by
  rw [spectrum.zero_mem_iff]
  intro hu
  obtain ⟨L,_,hL⟩:=isUnit_iff_exists.mp hu
  have h := hK.clm_comp L
  have he : (L ∘ K : X→X)=id := by
    funext x
    change (L*K) x=x
    rw [hL,ContinuousLinearMap.one_apply]
  rw [he] at h
  exact hinf (isCompactOperator_id_iff_finiteDimensional.mp h)

local notation "ℓ₂" => lp (fun _ : ℕ => ℂ) 2
def compactBanach_positiveCoeff (n:ℕ) : ℂ := ((1/((n:ℝ)+1):ℝ):ℂ)
theorem compactBanach_positiveCoeff_bound (n:ℕ) : ‖compactBanach_positiveCoeff n‖≤1 := by
  rw [compactBanach_positiveCoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)])
theorem compactBanach_positiveCoeff_ne (n:ℕ) : compactBanach_positiveCoeff n≠0 := by
  unfold compactBanach_positiveCoeff
  exact_mod_cast (show (1/((n:ℝ)+1):ℝ)≠0 by positivity)
theorem compactBanach_positiveCoeff_tends :
    Tendsto compactBanach_positiveCoeff atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_one_div_add_atTop_nhds_zero_nat.congr
  intro n
  rw [compactBanach_positiveCoeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
def compactBanach_positiveDiagonal : ℓ₂→L[ℂ] ℓ₂ :=
  l2DiagonalOperator compactBanach_positiveCoeff 1 compactBanach_positiveCoeff_bound
theorem compactBanach_positiveDiagonal_compact : IsCompactOperator compactBanach_positiveDiagonal :=
  (l2Diagonal_isCompact_iff _ _ _).mpr compactBanach_positiveCoeff_tends
theorem compactBanach_positiveDiagonal_injective : Injective compactBanach_positiveDiagonal := by
  intro x y h
  apply lp.ext
  funext j
  have hh:=congrArg (fun v:ℓ₂=>v j) h
  change compactBanach_positiveCoeff j*x j=compactBanach_positiveCoeff j*y j at hh
  exact mul_left_cancel₀ (compactBanach_positiveCoeff_ne j) hh
theorem compactBanach_positiveDiagonal_zero_not_eigen : ¬ HasEigenvalue compactBanach_positiveDiagonal.toLinearMap 0 := by
  rw [hasEigenvalue_iff,eigenspace_zero]
  push Not
  exact LinearMap.ker_eq_bot.mpr compactBanach_positiveDiagonal_injective
theorem compactBanach_positiveDiagonal_coordinate (j:ℕ) :
    compactBanach_positiveDiagonal (l2CoordinateVector j)=compactBanach_positiveCoeff j • l2CoordinateVector j := by
  rw [compactBanach_positiveDiagonal,l2DiagonalOperator_coordinateVector]
  apply lp.ext
  funext i
  rw [l2CoordinateVector,lp.single_apply]
  by_cases h:i=j
  · subst i; simp
  · simp [Pi.single_eq_of_ne h]
theorem compactBanach_positiveDiagonal_zero_spectral : 0∈spectrum ℂ compactBanach_positiveDiagonal := by
  apply (spectrum.isClosed compactBanach_positiveDiagonal).mem_of_tendsto compactBanach_positiveCoeff_tends
  apply Eventually.of_forall
  intro n
  apply (compactBanach_positiveDiagonal_compact.hasEigenvalue_iff_mem_spectrum
    (compactBanach_positiveCoeff_ne n)).mp
  apply hasEigenvalue_of_hasEigenvector (x:=l2CoordinateVector n)
  rw [hasEigenvector_iff,mem_eigenspace_iff]
  refine ⟨compactBanach_positiveDiagonal_coordinate n,?_⟩
  intro hz
  have he:=l2CoordinateVector_norm (𝕜:=ℂ) n
  rw [hz,norm_zero] at he
  norm_num at he

theorem compactBanach_source_14_6 (K:Op) (hK:IsCompactOperator K) :
    (∀ z:ℂ,z≠0→(z∈spectrum ℂ K ↔ HasEigenvalue K.toLinearMap z) ∧
      FiniteDimensional ℂ (eigenspace K.toLinearMap z)) ∧
    (∀ ε:ℝ,0<ε→{z:ℂ|HasEigenvalue K.toLinearMap z ∧ ε≤‖z‖}.Finite) ∧
    (∀ z:ℂ,z≠0→∃ δ:ℝ,0<δ ∧ ∀ w∈spectrum ℂ K,dist w z<δ→w=z) ∧
    (∀ z:ℕ→ℂ,Injective z→(∀ n,z n∈spectrum ℂ K)→∀ a:ℂ,Tendsto z atTop (𝓝 a)→a=0) ∧
    (¬FiniteDimensional ℂ X→0∈spectrum ℂ K) ∧
    (IsCompactOperator compactBanach_positiveDiagonal ∧ Injective compactBanach_positiveDiagonal ∧
      0∈spectrum ℂ compactBanach_positiveDiagonal ∧ ¬ HasEigenvalue compactBanach_positiveDiagonal.toLinearMap 0) :=
  ⟨fun z hz=>⟨(hK.hasEigenvalue_iff_mem_spectrum hz).symm,compactBanach_eigenspace_finite K hK z hz⟩,
    compactBanach_eigenvalues_finite K hK,compactBanach_spectral_isolated K hK,
    compactBanach_spectral_limit K hK,compactBanach_spectrum_zero K hK,
    compactBanach_positiveDiagonal_compact,compactBanach_positiveDiagonal_injective,
    compactBanach_positiveDiagonal_zero_spectral,compactBanach_positiveDiagonal_zero_not_eigen⟩
end MathLibrary.FunctionalAnalysis

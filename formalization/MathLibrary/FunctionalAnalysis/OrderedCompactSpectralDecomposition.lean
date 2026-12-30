import MathLibrary.FunctionalAnalysis.CompactSelfAdjointExtremalEigenvalue
import MathLibrary.FunctionalAnalysis.CompactOperatorSequences
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
noncomputable section
open Classical
open Set Filter Metric Module End InnerProductSpace
open scoped Topology BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
local notation "Op" => H →L[𝕜] H

omit [CompleteSpace H] in
/-- A rank-one summand has finite-dimensional actual image. -/
theorem spectral_rankOne_compact (u : H) : IsCompactOperator (rankOne 𝕜 u u) := by
  apply finiteRank_isCompactOperator
  apply Submodule.finiteDimensional_of_le (S₂ := 𝕜 ∙ u)
  rintro _ ⟨x,rfl⟩
  change rankOne 𝕜 u u x ∈ 𝕜 ∙ u
  rw [rankOne_apply]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

/-- One compact self-adjoint residual together with its exact invariants. -/
structure SpectralResidual where
  op : Op
  compact : IsCompactOperator op
  symmetric : op.IsSymmetric

/-- Pick the next genuine normalized extremal eigenvector, or pad the stopped
finite list by zero vectors and zero eigenvalues. -/
def spectralPick (R : SpectralResidual (𝕜 := 𝕜) (H := H)) : H × ℝ :=
  if h : R.op=0 then (0,0) else
    let h' := compactSelfAdjoint_extremal_eigenvalue R.op R.compact R.symmetric h
    (Classical.choose h', Classical.choose (Classical.choose_spec h'))

theorem spectralPick_spec (R : SpectralResidual (𝕜 := 𝕜) (H := H)) :
    |(spectralPick R).2|=‖R.op‖ ∧ R.op (spectralPick R).1=((spectralPick R).2:𝕜) • (spectralPick R).1 ∧
      (if R.op=0 then (spectralPick R).1=0 else ‖(spectralPick R).1‖=1) := by
  classical
  unfold spectralPick
  by_cases h : R.op=0
  · simp [h]
  · simp only [dif_neg h,if_neg h]
    let h' := compactSelfAdjoint_extremal_eigenvalue R.op R.compact R.symmetric h
    have hs := Classical.choose_spec (Classical.choose_spec h')
    exact ⟨hs.2.2,hs.2.1,hs.1⟩

def spectralStep (R : SpectralResidual (𝕜 := 𝕜) (H := H)) : SpectralResidual (𝕜 := 𝕜) (H := H) :=
  { op := R.op-((spectralPick R).2:𝕜) • rankOne 𝕜 (spectralPick R).1 (spectralPick R).1
    compact := R.compact.sub ((spectral_rankOne_compact (spectralPick R).1).smul _)
    symmetric := R.symmetric.sub ((InnerProductSpace.isSymmetric_rankOne_self (𝕜 := 𝕜) (spectralPick R).1).smul (RCLike.conj_ofReal _)) }

def spectralResidualSeq (T : Op) (hc : IsCompactOperator T) (hs : T.IsSymmetric) : ℕ → SpectralResidual (𝕜 := 𝕜) (H := H)
  | 0 => ⟨T,hc,hs⟩
  | n+1 => spectralStep (spectralResidualSeq T hc hs n)

def spectralVector (T : Op) (hc : IsCompactOperator T) (hs : T.IsSymmetric) (n : ℕ) : H :=
  (spectralPick (spectralResidualSeq T hc hs n)).1

def spectralValue (T : Op) (hc : IsCompactOperator T) (hs : T.IsSymmetric) (n : ℕ) : ℝ :=
  (spectralPick (spectralResidualSeq T hc hs n)).2

section Fixed
variable (T : H →L[𝕜] H) (hc : IsCompactOperator T) (hs : T.IsSymmetric)

theorem spectral_value_norm (n : ℕ) : |(spectralValue T hc hs) n|=‖(fun n : ℕ => (spectralResidualSeq T hc hs n).op) n‖ := (spectralPick_spec (spectralResidualSeq T hc hs n)).1

theorem spectral_vector_eigen_residual (n : ℕ) : (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n ((spectralVector T hc hs) n)=(((spectralValue T hc hs) n:ℝ):𝕜) • (spectralVector T hc hs) n := (spectralPick_spec (spectralResidualSeq T hc hs n)).2.1

theorem spectral_vector_zero_or_unit (n : ℕ) : ((spectralValue T hc hs) n=0 → (spectralVector T hc hs) n=0) ∧ ((spectralValue T hc hs) n≠0 → ‖(spectralVector T hc hs) n‖=1) := by
  have h := spectral_value_norm T hc hs n
  have hp := (spectralPick_spec (spectralResidualSeq T hc hs n)).2.2
  change if (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n=0 then (spectralVector T hc hs) n=0 else ‖(spectralVector T hc hs) n‖=1 at hp
  constructor
  · intro hz; have hR : (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n=0 := norm_eq_zero.mp (by simpa [hz] using h.symm); simpa [hR] using hp
  · intro hz
    have hR : (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n≠0 := by intro hR; apply hz; simpa [hR] using h
    simpa [hR] using hp

theorem spectral_residual_succ (n : ℕ) : (fun n : ℕ => (spectralResidualSeq T hc hs n).op) (n+1) = (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n-((spectralValue T hc hs) n:𝕜) • rankOne 𝕜 ((spectralVector T hc hs) n) ((spectralVector T hc hs) n) := rfl

theorem spectral_residual_eq_sum (n : ℕ) :
    (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n = T-∑ j ∈ Finset.range n, ((spectralValue T hc hs) j:𝕜) • rankOne 𝕜 ((spectralVector T hc hs) j) ((spectralVector T hc hs) j) := by
  induction n with
  | zero => simp [spectralResidualSeq]
  | succ n ih => rw [spectral_residual_succ,ih,Finset.sum_range_succ]; abel

theorem spectral_residual_annihilates (n : ℕ) : ∀ j<n, (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n ((spectralVector T hc hs) j)=0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [spectral_residual_succ]
    change (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n ((spectralVector T hc hs) j)-((spectralValue T hc hs) n:𝕜) • (rankOne 𝕜 ((spectralVector T hc hs) n) ((spectralVector T hc hs) n) ((spectralVector T hc hs) j))=0
    rw [rankOne_apply]
    by_cases heq : j=n
    · subst j; rw [spectral_vector_eigen_residual]
      by_cases hz : (spectralValue T hc hs) n=0
      · simp [hz]
      · have hu := (spectral_vector_zero_or_unit T hc hs n).2 hz
        rw [inner_self_eq_norm_sq_to_K,hu]; simp
    · have hj' : j<n := by omega
      have hj0 := ih j hj'
      rw [hj0,zero_sub]
      by_cases hz : (spectralValue T hc hs) n=0
      · simp [hz]
      · have h := (spectralResidualSeq T hc hs n).symmetric ((spectralVector T hc hs) n) ((spectralVector T hc hs) j)
        change ⟪(fun n : ℕ => (spectralResidualSeq T hc hs n).op) n ((spectralVector T hc hs) n),(spectralVector T hc hs) j⟫_𝕜 = ⟪(spectralVector T hc hs) n,(fun n : ℕ => (spectralResidualSeq T hc hs n).op) n ((spectralVector T hc hs) j)⟫_𝕜 at h
        rw [spectral_vector_eigen_residual,hj0,inner_zero_right,inner_smul_left,RCLike.conj_ofReal] at h
        have hnz : ((spectralValue T hc hs) n:𝕜)≠0 := by exact_mod_cast hz
        have hi := (mul_eq_zero.mp h).resolve_left hnz
        simp [hi]

theorem spectral_vectors_orthogonal (i j : ℕ) (hij : i≠j) : ⟪(spectralVector T hc hs) i,(spectralVector T hc hs) j⟫_𝕜=0 := by
  wlog hlt : i<j generalizing i j
  · rw [inner_eq_zero_symm]; exact this j i hij.symm (by omega)
  by_cases hz : (spectralValue T hc hs) j=0
  · rw [(spectral_vector_zero_or_unit T hc hs j).1 hz,inner_zero_right]
  · have h := (spectralResidualSeq T hc hs j).symmetric ((spectralVector T hc hs) i) ((spectralVector T hc hs) j)
    change ⟪(fun n : ℕ => (spectralResidualSeq T hc hs n).op) j ((spectralVector T hc hs) i),(spectralVector T hc hs) j⟫_𝕜 = ⟪(spectralVector T hc hs) i,(fun n : ℕ => (spectralResidualSeq T hc hs n).op) j ((spectralVector T hc hs) j)⟫_𝕜 at h
    rw [spectral_residual_annihilates T hc hs j i hlt,inner_zero_left,spectral_vector_eigen_residual,inner_smul_right] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hz)

theorem spectral_vector_eigen_original (n : ℕ) : T ((spectralVector T hc hs) n)=((spectralValue T hc hs) n:𝕜) • (spectralVector T hc hs) n := by
  have hr := spectral_vector_eigen_residual T hc hs n
  rw [spectral_residual_eq_sum] at hr
  have hz : (∑ j ∈ Finset.range n, ((spectralValue T hc hs) j:𝕜) • rankOne 𝕜 ((spectralVector T hc hs) j) ((spectralVector T hc hs) j)) ((spectralVector T hc hs) n)=0 := by
    rw [ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    change ((spectralValue T hc hs) j:𝕜) • (rankOne 𝕜 ((spectralVector T hc hs) j) ((spectralVector T hc hs) j) ((spectralVector T hc hs) n)) = 0
    rw [rankOne_apply,spectral_vectors_orthogonal T hc hs j n (by have := Finset.mem_range.mp hj; omega)]
    simp
  change T ((spectralVector T hc hs) n)-(∑ j ∈ Finset.range n, ((spectralValue T hc hs) j:𝕜) • rankOne 𝕜 ((spectralVector T hc hs) j) ((spectralVector T hc hs) j)) ((spectralVector T hc hs) n) = _ at hr
  rwa [hz,sub_zero] at hr

theorem spectral_residual_norm_antitone : Antitone (fun n => ‖(fun n : ℕ => (spectralResidualSeq T hc hs n).op) n‖) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [spectral_residual_succ]
  by_cases hz : (spectralValue T hc hs) n=0
  · simp [hz]
  · have hu := (spectral_vector_zero_or_unit T hc hs n).2 hz
    have hP : rankOne 𝕜 ((spectralVector T hc hs) n) ((spectralVector T hc hs) n) = (𝕜 ∙ (spectralVector T hc hs) n).starProjection := by
      apply ContinuousLinearMap.ext; intro x; rw [rankOne_apply,Submodule.starProjection_unit_singleton 𝕜 hu]
    have he : (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n-((spectralValue T hc hs) n:𝕜) • rankOne 𝕜 ((spectralVector T hc hs) n) ((spectralVector T hc hs) n) = (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n*(1-rankOne 𝕜 ((spectralVector T hc hs) n) ((spectralVector T hc hs) n)) := by
      apply ContinuousLinearMap.ext; intro x
      change (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n x-((spectralValue T hc hs) n:𝕜) • rankOne 𝕜 ((spectralVector T hc hs) n) ((spectralVector T hc hs) n) x = (fun n : ℕ => (spectralResidualSeq T hc hs n).op) n (x-rankOne 𝕜 ((spectralVector T hc hs) n) ((spectralVector T hc hs) n) x)
      rw [map_sub,rankOne_apply,map_smul,spectral_vector_eigen_residual T hc hs n,smul_comm]
    rw [he,hP,← Submodule.starProjection_orthogonal']
    exact (norm_mul_le _ _).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Submodule.starProjection_norm_le _) (norm_nonneg ((fun n : ℕ => (spectralResidualSeq T hc hs n).op) n)))

theorem spectral_value_antitone : Antitone (fun n => |(spectralValue T hc hs) n|) := by
  intro i j hij
  change |spectralValue T hc hs j| ≤ |spectralValue T hc hs i|
  rw [spectral_value_norm,spectral_value_norm]
  exact spectral_residual_norm_antitone T hc hs hij

theorem spectral_residual_tendsto_zero : Tendsto (fun n => ‖(fun n : ℕ => (spectralResidualSeq T hc hs n).op) n‖) atTop (𝓝 0) := by
  by_contra h
  have h' : ∃ ε>0, ∀ N : ℕ, ∃ n≥N, ε≤‖(fun n : ℕ => (spectralResidualSeq T hc hs n).op) n‖ := by
    rw [Metric.tendsto_atTop] at h
    push Not at h
    simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using h
  obtain ⟨ε,hε,hN⟩ := h'
  have he (n : ℕ) : ε≤‖(fun n : ℕ => (spectralResidualSeq T hc hs n).op) n‖ := by obtain ⟨j,hj,hj'⟩ := hN n; exact hj'.trans (spectral_residual_norm_antitone T hc hs hj)
  have hr (n : ℕ) : (spectralValue T hc hs) n≠0 := by intro h; have hh:=spectral_value_norm T hc hs n; rw [h,abs_zero] at hh; linarith [he n]
  have hu (n : ℕ) : ‖(spectralVector T hc hs) n‖=1 := (spectral_vector_zero_or_unit T hc hs n).2 (hr n)
  have hb : Bornology.IsBounded (range (spectralVector T hc hs)) := (compactOperator_sequence_bounded_iff (spectralVector T hc hs)).mpr ⟨1,fun n => (hu n).le⟩
  obtain ⟨y,φ,hφ,hy⟩ := (compactOperator_iff_boundedSequence T).mp hc (spectralVector T hc hs) hb
  obtain ⟨N,hclose⟩ := Metric.tendsto_atTop.mp hy (ε/2) (by positivity)
  have hdist : ‖T ((spectralVector T hc hs) (φ N))-T ((spectralVector T hc hs) (φ (N+1)))‖ < ε := by
    have h₁ := hclose N le_rfl
    have h₂ := hclose (N+1) (by omega)
    rw [dist_eq_norm] at h₁ h₂
    calc
      _ ≤ ‖T ((spectralVector T hc hs) (φ N))-y‖+‖T ((spectralVector T hc hs) (φ (N+1)))-y‖ := by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_le (T ((spectralVector T hc hs) (φ N))-y) (T ((spectralVector T hc hs) (φ (N+1)))-y)
      _ < ε := by linarith
  have ho : ⟪T ((spectralVector T hc hs) (φ N)), -(T ((spectralVector T hc hs) (φ (N+1))))⟫_𝕜=0 := by
    rw [spectral_vector_eigen_original,spectral_vector_eigen_original,inner_neg_right,inner_smul_left,inner_smul_right,
      spectral_vectors_orthogonal T hc hs _ _ ((hφ (show N<N+1 by omega)).ne)]; simp
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (T ((spectralVector T hc hs) (φ N))) (-(T ((spectralVector T hc hs) (φ (N+1))))) ho
  have hnorm (n : ℕ) : ‖T ((spectralVector T hc hs) n)‖=‖(fun n : ℕ => (spectralResidualSeq T hc hs n).op) n‖ := by
    rw [spectral_vector_eigen_original,norm_smul,hu,mul_one,RCLike.norm_ofReal,spectral_value_norm]
  rw [← sub_eq_add_neg,norm_neg,hnorm,hnorm] at hp
  nlinarith [he (φ N),he (φ (N+1)),norm_nonneg (T ((spectralVector T hc hs) (φ N))-T ((spectralVector T hc hs) (φ (N+1))))]

theorem spectral_values_tendsto_zero : Tendsto (spectralValue T hc hs) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,spectral_value_norm] using spectral_residual_tendsto_zero T hc hs

def spectralPartial (n : ℕ) : Op := ∑ j ∈ Finset.range n, ((spectralValue T hc hs) j:𝕜) • rankOne 𝕜 ((spectralVector T hc hs) j) ((spectralVector T hc hs) j)

theorem spectral_truncation_norm (n : ℕ) : ‖T-spectralPartial T hc hs n‖=|(spectralValue T hc hs) n| := by
  rw [spectral_value_norm,spectral_residual_eq_sum]; rfl

theorem spectral_partial_tendsto : Tendsto (spectralPartial T hc hs) atTop (𝓝 T) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  have h := spectral_residual_tendsto_zero T hc hs
  refine h.congr (fun n => ?_)
  rw [spectral_residual_eq_sum,norm_sub_rev]; rfl

theorem spectral_vector_partial_tendsto (x : H) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, ((spectralValue T hc hs) j:𝕜) • (⟪(spectralVector T hc hs) j,x⟫_𝕜 • (spectralVector T hc hs) j)) atTop (𝓝 (T x)) := by
  have h := (ContinuousLinearMap.apply 𝕜 H x).continuous.continuousAt.tendsto.comp (spectral_partial_tendsto T hc hs)
  simpa [Function.comp_def,spectralPartial,ContinuousLinearMap.sum_apply,rankOne_apply] using h

/-- Orthogonal complement of the closed span of all active vectors equals the actual kernel. -/
theorem spectral_kernel_eq_orthogonal : (Submodule.span 𝕜 (range (spectralVector T hc hs))).topologicalClosureᗮ=LinearMap.ker T.toLinearMap := by
  rw [Submodule.orthogonal_closure]
  ext x
  constructor
  · intro hx
    have hzero (j : ℕ) : ⟪(spectralVector T hc hs) j,x⟫_𝕜=0 := (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (mem_range_self j))
    have h := spectral_vector_partial_tendsto T hc hs x
    have h' : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,((spectralValue T hc hs) j:𝕜) • (⟪(spectralVector T hc hs) j,x⟫_𝕜 • (spectralVector T hc hs) j)) atTop (𝓝 (0:H)) := by simpa only [hzero,zero_smul,smul_zero,Finset.sum_const_zero] using tendsto_const_nhds
    exact tendsto_nhds_unique h h'
  · intro hx
    change T x=0 at hx
    have hzero (j : ℕ) : ⟪(spectralVector T hc hs) j,x⟫_𝕜=0 := by
      by_cases hz : (spectralValue T hc hs) j=0
      · rw [(spectral_vector_zero_or_unit T hc hs j).1 hz,inner_zero_left]
      · have h := hs ((spectralVector T hc hs) j) x
        change ⟪T ((spectralVector T hc hs) j),x⟫_𝕜 = ⟪(spectralVector T hc hs) j,T x⟫_𝕜 at h
        rw [hx,inner_zero_right,spectral_vector_eigen_original,inner_smul_left,RCLike.conj_ofReal] at h
        exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hz)
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    have hle : Submodule.span 𝕜 (range (spectralVector T hc hs)) ≤ (𝕜 ∙ x)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩; exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hzero j)
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hy)

/-- Countably indexed actual active orthonormal list, empty for T=0, and
all trailing slots are zero once a zero eigenvalue is reached. -/
theorem spectral_active_orthonormal : Orthonormal 𝕜 (fun j : {j : ℕ // (spectralValue T hc hs) j≠0} => (spectralVector T hc hs) j) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases he : i=j
  · subst j; rw [if_pos rfl,inner_self_eq_norm_sq_to_K,(spectral_vector_zero_or_unit T hc hs i).2 i.property]; simp
  · rw [if_neg he,spectral_vectors_orthogonal T hc hs _ _ (fun h => he (Subtype.ext h))]

theorem spectral_active_prefix (i j : ℕ) (hij : i≤j) (hzero : (spectralValue T hc hs) i=0) : (spectralValue T hc hs) j=0 := by
  have h := spectral_value_antitone T hc hs hij
  change |spectralValue T hc hs j| ≤ |spectralValue T hc hs i| at h
  rw [hzero,abs_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- Nonzero eigenvalues occur at only finitely many positions. -/
theorem spectral_multiplicity_finite (a : ℝ) (ha : a≠0) : Set.Finite {j : ℕ | (spectralValue T hc hs) j=a} := by
  have h := (spectral_values_tendsto_zero T hc hs).eventually_ne ha.symm
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  apply (Set.finite_Iio N).subset
  intro j hj
  by_contra! hn
  exact hN j (not_lt.mp (show ¬ j<N from hn)) hj

/-- Any nonzero eigenvector belongs to the span of exactly the listed
positions with its own eigenvalue; finite-dimensionality gives closedness. -/
theorem spectral_eigenspace_span (a : ℝ) (ha : a≠0) :
    eigenspace T.toLinearMap (a:𝕜) = Submodule.span 𝕜 ((spectralVector T hc hs) '' {j : ℕ | (spectralValue T hc hs) j=a}) := by
  let V := Submodule.span 𝕜 ((spectralVector T hc hs) '' {j : ℕ | (spectralValue T hc hs) j=a})
  have hfin : ((spectralVector T hc hs) '' {j : ℕ | (spectralValue T hc hs) j=a}).Finite := (spectral_multiplicity_finite T hc hs a ha).image _
  letI : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 hfin
  apply le_antisymm
  · intro x hx
    have he : T x=(a:𝕜) • x := mem_eigenspace_iff.mp hx
    have hcoef (j : ℕ) (hj : (spectralValue T hc hs) j≠a) : ⟪(spectralVector T hc hs) j,x⟫_𝕜=0 := by
      have hh := hs ((spectralVector T hc hs) j) x
      change ⟪T ((spectralVector T hc hs) j),x⟫_𝕜=⟪(spectralVector T hc hs) j,T x⟫_𝕜 at hh
      rw [spectral_vector_eigen_original,he,inner_smul_left,inner_smul_right,RCLike.conj_ofReal] at hh
      have hz : (((spectralValue T hc hs) j:𝕜)-(a:𝕜))≠0 := sub_ne_zero.mpr (by exact_mod_cast hj)
      have heq : (((spectralValue T hc hs) j:𝕜)-(a:𝕜))*⟪(spectralVector T hc hs) j,x⟫_𝕜=0 := by rw [sub_mul,hh,sub_self]
      exact (mul_eq_zero.mp heq).resolve_left hz
    have hsum (n : ℕ) : (∑ j ∈ Finset.range n,((spectralValue T hc hs) j:𝕜) • (⟪(spectralVector T hc hs) j,x⟫_𝕜 • (spectralVector T hc hs) j)) ∈ V := by
      apply Submodule.sum_mem
      intro j hj
      by_cases heq : (spectralValue T hc hs) j=a
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,heq,rfl⟩))
      · rw [hcoef j heq,zero_smul,smul_zero]; exact V.zero_mem
    have hTx : T x ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto (spectral_vector_partial_tendsto T hc hs x) (Eventually.of_forall hsum)
    rw [he] at hTx
    have h := V.smul_mem ((a:𝕜)⁻¹) hTx
    rw [smul_smul,inv_mul_cancel₀ (by exact_mod_cast ha : (a:𝕜)≠0),one_smul] at h
    exact h
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    apply mem_eigenspace_iff.mpr
    change spectralValue T hc hs j=a at hj
    change T (spectralVector T hc hs j)=(a:𝕜) • spectralVector T hc hs j
    simpa only [hj] using spectral_vector_eigen_original T hc hs j

theorem spectral_eigen_multiplicity (a : ℝ) (ha : a≠0) :
    Module.finrank 𝕜 (eigenspace T.toLinearMap (a:𝕜)) = Nat.card {j : ℕ // (spectralValue T hc hs) j=a} := by
  let I := {j : ℕ // (spectralValue T hc hs) j=a}
  letI : Fintype I := (spectral_multiplicity_finite T hc hs a ha).fintype
  let b : I → H := fun j => (spectralVector T hc hs) j
  have hb : Orthonormal 𝕜 b := (spectral_active_orthonormal T hc hs).comp (f := fun j : I => (⟨j.1,by rw [j.2]; exact ha⟩ : {j : ℕ // (spectralValue T hc hs) j≠0})) (fun i j h => Subtype.ext (congrArg (fun x : {j : ℕ // spectralValue T hc hs j≠0} => x.val) h))
  have hr : range b = (spectralVector T hc hs) '' {j : ℕ | (spectralValue T hc hs) j=a} := by
    ext x; constructor
    · rintro ⟨j,hj⟩; exact ⟨j,j.property,hj⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩
  rw [spectral_eigenspace_span T hc hs a ha,← hr,finrank_span_eq_card hb.linearIndependent,Nat.card_eq_fintype_card]

theorem spectral_kernel_direct_sum : IsCompl (LinearMap.ker T.toLinearMap) (Submodule.span 𝕜 (range (spectralVector T hc hs))).topologicalClosure := by
  rw [← spectral_kernel_eq_orthogonal T hc hs]
  exact (Submodule.isCompl_orthogonal_of_hasOrthogonalProjection).symm

theorem spectral_all_eigenvalues (z : 𝕜) (hz : z≠0) :
    HasEigenvalue T.toLinearMap z ↔ ∃ j : ℕ, ((spectralValue T hc hs) j:𝕜)=z := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := RCLike.conj_eq_iff_real.mp (hs.conj_eigenvalue_eq_self h)
    have hane : a≠0 := fun h0 => hz (by simp [ha,h0])
    subst z
    by_contra! hnone
    have hset : {j : ℕ | (spectralValue T hc hs) j=a}=∅ := by
      ext j; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]; intro h; exact hnone j (by rw [h])
    have he := spectral_eigenspace_span T hc hs a hane
    rw [hset,image_empty,Submodule.span_empty] at he
    exact (hasEigenvalue_iff.mp h) he
  · rintro ⟨j,rfl⟩
    apply hasEigenvalue_of_hasEigenvector (x := (spectralVector T hc hs) j)
    refine ⟨mem_eigenspace_iff.mpr (spectral_vector_eigen_original T hc hs j),?_⟩
    have h : (spectralValue T hc hs) j≠0 := fun hh => hz (by rw [hh]; simp)
    exact norm_ne_zero_iff.mp (by rw [(spectral_vector_zero_or_unit T hc hs j).2 h]; norm_num)

theorem spectral_zero_empty (hT : T=0) : ∀ n, (spectralValue T hc hs) n=0 := by
  have h0 : (spectralValue T hc hs) 0=0 := by
    have h := spectral_value_norm T hc hs 0
    change |(spectralValue T hc hs) 0|=‖T‖ at h
    rw [norm_eq_zero.mpr hT] at h
    exact abs_eq_zero.mp h
  exact fun n => spectral_active_prefix T hc hs 0 n (Nat.zero_le n) h0

/-- Full original ordered compact self-adjoint spectral theorem, with padded
zeros only after stopping the finite list. Exact truncation is in operator norm.
Math Workspace anchor: h-73e34f0bca647f08 紧自伴谱分解 -/
theorem spectral_ordered_decomposition :
    Orthonormal 𝕜 (fun j : {j : ℕ // (spectralValue T hc hs) j≠0} => (spectralVector T hc hs) j) ∧
    (∀ i j : ℕ, i≤j → (spectralValue T hc hs) i=0 → (spectralValue T hc hs) j=0) ∧ Antitone (fun n => |(spectralValue T hc hs) n|) ∧
    (∀ n, T ((spectralVector T hc hs) n)=((spectralValue T hc hs) n:𝕜) • (spectralVector T hc hs) n) ∧ Tendsto (spectralValue T hc hs) atTop (𝓝 0) ∧
    (Submodule.span 𝕜 (range (spectralVector T hc hs))).topologicalClosureᗮ=LinearMap.ker T.toLinearMap ∧
    IsCompl (LinearMap.ker T.toLinearMap) (Submodule.span 𝕜 (range (spectralVector T hc hs))).topologicalClosure ∧
    (∀ z : 𝕜, z≠0 → (HasEigenvalue T.toLinearMap z ↔ ∃ j : ℕ, ((spectralValue T hc hs) j:𝕜)=z)) ∧
    (∀ x : H, Tendsto (fun n => ∑ j ∈ Finset.range n, ((spectralValue T hc hs) j:𝕜) • (⟪(spectralVector T hc hs) j,x⟫_𝕜 • (spectralVector T hc hs) j)) atTop (𝓝 (T x))) ∧
    (∀ n, ‖T-spectralPartial T hc hs n‖=|(spectralValue T hc hs) n|) ∧
    (∀ a : ℝ, a≠0 → Module.finrank 𝕜 (eigenspace T.toLinearMap (a:𝕜)) = Nat.card {j : ℕ // (spectralValue T hc hs) j=a}) :=
  ⟨spectral_active_orthonormal T hc hs,spectral_active_prefix T hc hs,spectral_value_antitone T hc hs,
   spectral_vector_eigen_original T hc hs,spectral_values_tendsto_zero T hc hs,spectral_kernel_eq_orthogonal T hc hs,
   spectral_kernel_direct_sum T hc hs,spectral_all_eigenvalues T hc hs,spectral_vector_partial_tendsto T hc hs,spectral_truncation_norm T hc hs,spectral_eigen_multiplicity T hc hs⟩

end Fixed
end MathLibrary.FunctionalAnalysis

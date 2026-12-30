import MathLibrary.FunctionalAnalysis.GalerkinSpectralMatching
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option autoImplicit false
noncomputable section
open Set Filter Metric Module End
open scoped Topology BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
local notation "Op" => H →L[𝕜] H

/-- Projection onto the entire nonzero eigenspace rather than a selected vector. -/
def eigenspaceGapProjection (T : Op) (_hc : IsCompactOperator T) (lam : 𝕜) (_hlam : lam≠0) : Op :=
  (eigenspace T.toLinearMap lam).starProjection

theorem eigenspaceGapProjection_apply (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (lam : 𝕜) (hlam : lam≠0) (μ : 𝕜) (x : (eigenspace T.toLinearMap μ)) :
    eigenspaceGapProjection T hc lam hlam x = if μ=lam then (x:H) else 0 := by
  classical
  letI : FiniteDimensional 𝕜 (eigenspace T.toLinearMap lam) := ContinuousLinearMap.finite_dimensional_eigenspace hc lam hlam
  change (eigenspace T.toLinearMap lam).starProjection (x:H)=_
  by_cases h : μ=lam
  · subst μ; rw [if_pos rfl]; exact (eigenspace T.toLinearMap lam).starProjection_eq_self_iff.mpr x.property
  · rw [if_neg h]
    apply (eigenspace T.toLinearMap lam).starProjection_apply_eq_zero_iff.mpr
    apply ((eigenspace T.toLinearMap lam).mem_orthogonal _).mpr
    intro y hy
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT).orthogonalFamily_eigenspaces (Ne.symm h) ⟨y,hy⟩ x

/-- On finite sums of genuine orthogonal eigenspaces, the actual norm inequality
is the Pythagorean component estimate. This includes the full zero eigenspace. -/
theorem eigenspaceGap_finite_sum (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (lam : 𝕜) (hlam : lam≠0) (d : ℝ) (hd : 0<d) (hdlam : d≤‖lam‖)
    (hgap : ∀ μ : 𝕜, μ≠0 → μ≠lam → HasEigenvalue T.toLinearMap μ → d≤‖μ-lam‖)
    (s : Finset 𝕜) (f : ∀ μ, (eigenspace T.toLinearMap μ)) :
    d*‖(∑ μ ∈ s,(f μ:H))-eigenspaceGapProjection T hc lam hlam (∑ μ ∈ s,(f μ:H))‖ ≤
      ‖(T-lam • (1:Op)) (∑ μ ∈ s,(f μ:H))‖ := by
  classical
  let P := eigenspaceGapProjection T hc lam hlam
  let g : ∀ μ, (eigenspace T.toLinearMap μ) := fun μ => if μ=lam then 0 else f μ
  let k : ∀ μ, (eigenspace T.toLinearMap μ) := fun μ => (μ-lam) • f μ
  have horth := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT).orthogonalFamily_eigenspaces
  have hP : (∑ μ ∈ s,(f μ:H))-P (∑ μ ∈ s,(f μ:H)) = ∑ μ ∈ s,(g μ:H) := by
    rw [map_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro μ hμ
    change (f μ:H)-eigenspaceGapProjection T hc lam hlam (f μ) = (g μ:H)
    rw [eigenspaceGapProjection_apply T hc hT lam hlam]
    by_cases h : μ=lam <;> simp [g,h]
  have hTsum : (T-lam • (1:Op)) (∑ μ ∈ s,(f μ:H)) = ∑ μ ∈ s,(k μ:H) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro μ hμ
    have he : T (f μ:H) = μ • (f μ:H) := mem_eigenspace_iff.mp (f μ).property
    change T (f μ:H)-lam • (f μ:H) = (μ-lam) • (f μ:H)
    rw [he,sub_smul]
  change d*‖(∑ μ ∈ s,(f μ:H))-P (∑ μ ∈ s,(f μ:H))‖ ≤ _
  rw [hP,hTsum]
  have hn (l : ∀ μ, (eigenspace T.toLinearMap μ)) : ‖∑ μ ∈ s,(l μ:H)‖^2 = ∑ μ ∈ s,‖l μ‖^2 := horth.norm_sum l s
  have hs : (d*‖∑ μ ∈ s,(g μ:H)‖)^2 ≤ ‖∑ μ ∈ s,(k μ:H)‖^2 := by
    rw [mul_pow,hn g,hn k,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro μ hμ
    by_cases heq : μ=lam
    · simp [g,k,heq]
    · by_cases hz : f μ=0
      · simp [g,k,heq,hz]
      · have hb : d≤‖μ-lam‖ := by
          by_cases hzero : μ=0
          · subst μ; simpa only [zero_sub,norm_neg] using hdlam
          · apply hgap μ hzero heq
            exact hasEigenvalue_of_hasEigenvector ⟨(f μ).property,fun h => hz (Subtype.ext h)⟩
        simp only [g,if_neg heq,k,norm_smul,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hb 2) (sq_nonneg _)
  nlinarith [mul_nonneg hd.le (norm_nonneg (∑ μ ∈ s,(g μ:H))),norm_nonneg (∑ μ ∈ s,(k μ:H))]

/-- Complete compact self-adjoint spectral span is dense, hence the finite-sum
bound extends to every x without any separability hypothesis. -/
theorem eigenspaceGap_distance (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (lam : 𝕜) (hlam : lam≠0) (d : ℝ) (hd : 0<d) (hdlam : d≤‖lam‖)
    (hgap : ∀ μ : 𝕜, μ≠0 → μ≠lam → HasEigenvalue T.toLinearMap μ → d≤‖μ-lam‖) (x : H) :
    ‖x-eigenspaceGapProjection T hc lam hlam x‖ ≤ d⁻¹*‖(T-lam • (1:Op)) x‖ := by
  classical
  let P := eigenspaceGapProjection T hc lam hlam
  let U : Submodule 𝕜 H := ⨆ μ, (eigenspace T.toLinearMap μ)
  have hdense : U.topologicalClosure = ⊤ := by
    rw [← U.orthogonal_orthogonal_eq_closure]
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT),Submodule.bot_orthogonal_eq_top]
  let A : Set H := {y | d*‖y-P y‖ ≤ ‖(T-lam • (1:Op)) y‖}
  have hA : IsClosed A := isClosed_le (by fun_prop) (by fun_prop)
  have hU : (U : Set H) ⊆ A := by
    intro y hy
    change y ∈ ⨆ μ,(eigenspace T.toLinearMap μ) at hy
    obtain ⟨f,hf⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ y).mp hy
    change f.sum (fun _ xi => (xi:H))=y at hf
    rw [← hf]
    exact eigenspaceGap_finite_sum T hc hT lam hlam d hd hdlam hgap f.support f
  have hx : x ∈ A := by
    apply (closure_minimal hU hA)
    change x ∈ (U.topologicalClosure : Set H)
    rw [hdense]; trivial
  change ‖x-P x‖ ≤ d⁻¹*‖(T-lam • (1:Op)) x‖
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hd).mpr (by simpa [A,mul_comm] using hx)

theorem eigenspaceGap_dist_eq (T : Op) (hc : IsCompactOperator T) (lam : 𝕜) (hlam : lam≠0) (x : H) :
    Metric.infDist x ((eigenspace T.toLinearMap lam) : Set H)=‖x-eigenspaceGapProjection T hc lam hlam x‖ := by
  letI : FiniteDimensional 𝕜 (eigenspace T.toLinearMap lam) := ContinuousLinearMap.finite_dimensional_eigenspace hc lam hlam
  rw [Metric.infDist_eq_iInf]
  change (⨅ y : (eigenspace T.toLinearMap lam), dist x (y:H)) = ‖x-(eigenspace T.toLinearMap lam).starProjection x‖
  simpa only [dist_eq_norm] using (Submodule.starProjection_minimal (U := (eigenspace T.toLinearMap lam)) x).symm

/-- Original actual Galerkin residual bound, expressed as distance to the entire eigenspace. -/
theorem eigenspaceGap_galerkin_distance (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (lam : 𝕜) (hlam : lam≠0) (d : ℝ) (hd : 0<d) (hdlam : d≤‖lam‖)
    (hgap : ∀ μ : 𝕜, μ≠0 → μ≠lam → HasEigenvalue T.toLinearMap μ → d≤‖μ-lam‖)
    (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] (w : V) (hw : ‖w‖=1) (μ : 𝕜)
    (he : galerkinFinite T V w=μ • w) :
    Metric.infDist (w:H) ((eigenspace T.toLinearMap lam) : Set H) ≤ (‖T-galerkinLift T V‖+‖μ-lam‖)/d := by
  rw [eigenspaceGap_dist_eq T hc lam hlam]
  apply (eigenspaceGap_distance T hc hT lam hlam d hd hdlam hgap (w:H)).trans
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
  have hL := galerkinFinite_lift_eigenvector T V w μ he
  have hsplit : (T-lam • (1:Op)) (w:H) = (T-galerkinLift T V) (w:H)+(μ-lam) • (w:H) := by
    change T (w:H)-lam • (w:H) = T (w:H)-galerkinLift T V (w:H)+(μ-lam) • (w:H)
    rw [hL,sub_smul]; abel
  rw [hsplit]
  calc
    _ ≤ ‖(T-galerkinLift T V) (w:H)‖+‖(μ-lam) • (w:H)‖ := norm_add_le _ _
    _ ≤ ‖T-galerkinLift T V‖+‖μ-lam‖ := by
      rw [norm_smul,show ‖(w:H)‖=1 from hw,mul_one]
      apply add_le_add_left
      have h := (T-galerkinLift T V).le_opNorm (w:H)
      rwa [show ‖(w:H)‖=1 from hw,mul_one] at h

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-- The exact paired ℝ² identity example: alternate the two standard unit axes. -/
def eigenspaceGapAlternating (n : ℕ) : R2 :=
  if n%2=0 then EuclideanSpace.single (0:Fin 2) 1 else EuclideanSpace.single (1:Fin 2) 1

theorem eigenspaceGapAlternating_not_convergent : ¬ ∃ u : R2, Tendsto eigenspaceGapAlternating atTop (𝓝 u) := by
  rintro ⟨u,hu⟩
  have h₀ : Tendsto (fun n : ℕ => 2*n) atTop atTop := (show StrictMono (fun n : ℕ => 2*n) by intro a b h; change 2*a < 2*b; omega).tendsto_atTop
  have h₁ : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := (show StrictMono (fun n : ℕ => 2*n+1) by intro a b h; change 2*a+1 < 2*b+1; omega).tendsto_atTop
  have h0 (n : ℕ) : eigenspaceGapAlternating (2*n) = EuclideanSpace.single (0:Fin 2) 1 := by simp [eigenspaceGapAlternating]
  have h1 (n : ℕ) : eigenspaceGapAlternating (2*n+1) = EuclideanSpace.single (1:Fin 2) 1 := by simp [eigenspaceGapAlternating]
  have hu₀ : Tendsto (fun _ : ℕ => (EuclideanSpace.single (0:Fin 2) 1 : R2)) atTop (𝓝 u) := by simpa only [Function.comp_def,h0] using hu.comp h₀
  have hu₁ : Tendsto (fun _ : ℕ => (EuclideanSpace.single (1:Fin 2) 1 : R2)) atTop (𝓝 u) := by simpa only [Function.comp_def,h1] using hu.comp h₁
  have he : (EuclideanSpace.single (0:Fin 2) 1:R2) = EuclideanSpace.single (1:Fin 2) 1 :=
    (tendsto_nhds_unique hu₀ tendsto_const_nhds).symm.trans (tendsto_nhds_unique hu₁ tendsto_const_nhds)
  have he0 := congrArg (fun v : R2 => v (0:Fin 2)) he
  norm_num [PiLp.single_apply] at he0

/-- Math Workspace anchor: h-8a8a44fa446826b3 重特征值空间距离解 -/
theorem eigenspaceGapAlternating_identity :
    let T : R2 →L[ℝ] R2 := 1
    let V : Submodule ℝ R2 := ⊤
    IsCompactOperator T ∧ IsSelfAdjoint T ∧
    galerkinLift T V = T ∧ (∀ n, ‖eigenspaceGapAlternating n‖=1 ∧ T (eigenspaceGapAlternating n)=eigenspaceGapAlternating n ∧
      Metric.infDist (eigenspaceGapAlternating n) (eigenspace T.toLinearMap (1:ℝ) : Set R2)=0) ∧
    ¬ ∃ u : R2, Tendsto eigenspaceGapAlternating atTop (𝓝 u) := by
  simp only
  have hp : galerkinProjection (⊤ : Submodule ℝ R2)=1 := by apply ContinuousLinearMap.ext; intro x; change (⊤ : Submodule ℝ R2).starProjection x = x; exact Submodule.starProjection_eq_self_iff.mpr (by trivial)
  have hE : eigenspace (1 : R2 →L[ℝ] R2).toLinearMap (1:ℝ) = ⊤ := by ext x; simp
  refine ⟨(isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := R2)).mpr inferInstance,(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (by intro x y; rfl)),?_,?_,eigenspaceGapAlternating_not_convergent⟩
  · simp [galerkinLift,hp]
  · intro n
    rw [hE]
    refine ⟨?_,by rfl,Metric.infDist_zero_of_mem (by trivial)⟩
    unfold eigenspaceGapAlternating
    split <;> simp

/-- Math Workspace anchor: h-873b289048a036c4 重特征值时量到空间的距离 -/
theorem eigenspaceGap_exercise (T : Op) (hc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    (lam : 𝕜) (hlam : lam≠0) (_he : HasEigenvalue T.toLinearMap lam) (d : ℝ) (hd : 0<d) (hdlam : d≤‖lam‖)
    (hgap : ∀ μ : 𝕜, μ≠0 → μ≠lam → HasEigenvalue T.toLinearMap μ → d≤‖μ-lam‖) :
    (∀ x : H, ‖x-eigenspaceGapProjection T hc lam hlam x‖ ≤ d⁻¹*‖(T-lam • (1:Op)) x‖) ∧
    (∀ (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] (w : V) (μ : 𝕜), ‖w‖=1 → galerkinFinite T V w=μ • w →
      Metric.infDist (w:H) ((eigenspace T.toLinearMap lam) : Set H) ≤ (‖T-galerkinLift T V‖+‖μ-lam‖)/d) :=
  ⟨eigenspaceGap_distance T hc hT lam hlam d hd hdlam hgap,
    fun V _ w μ hw he => eigenspaceGap_galerkin_distance T hc hT lam hlam d hd hdlam hgap V w hw μ he⟩

end MathLibrary.FunctionalAnalysis

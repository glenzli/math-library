import MathLibrary.LinearAlgebra.KyFanVariational
import MathLibrary.LinearAlgebra.LowRankApproximation

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Module
open scoped Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Math Workspace anchor: h-2781847d652ab071
The sum of the first k singular values in the zero-extended ordered spectrum. -/
noncomputable def ky_fan_sum (k : ℕ) (A : Matrix (Fin m) (Fin n) 𝕜) : ℝ :=
  ∑ i : Fin k, A.toEuclideanLin.singularValues i

/-- Math Workspace anchor: h-2781847d652ab071
Every Ky Fan partial sum is nonnegative. -/
theorem ky_fan_sum_nonneg (k : ℕ) (A : Matrix (Fin m) (Fin n) 𝕜) :
    0 ≤ ky_fan_sum k A :=
  Finset.sum_nonneg fun i _ => A.toEuclideanLin.singularValues_nonneg i

/-- Math Workspace anchor: h-2781847d652ab071
A positive-length Ky Fan sum vanishes exactly on the zero matrix. -/
theorem ky_fan_sum_eq_zero_iff {k : ℕ} (hk : 0 < k) (A : Matrix (Fin m) (Fin n) 𝕜) :
    ky_fan_sum k A = 0 ↔ A = 0 := by
  constructor
  · intro h
    let T := A.toEuclideanLin
    have hFirst : T.singularValues 0 ≤ ky_fan_sum k A :=
      Finset.single_le_sum (f := fun i : Fin k => T.singularValues i)
        (fun i _ => T.singularValues_nonneg i) (Finset.mem_univ ⟨0, hk⟩)
    have hAll : T.singularValues = 0 := by
      ext i
      apply le_antisymm ?_ (T.singularValues_nonneg i)
      exact (T.singularValues_antitone (Nat.zero_le i)).trans (h ▸ hFirst)
    apply Matrix.toEuclideanLin.injective
    simpa only [map_zero] using T.singularValues_eq_zero_iff.mp hAll
  · rintro rfl
    simp [ky_fan_sum]

/-- Math Workspace anchor: h-2781847d652ab071
The variational formula gives absolute homogeneity. -/
theorem ky_fan_sum_smul {k : ℕ} (hk : k ≤ min m n) (c : 𝕜)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ky_fan_sum k (c • A) = ‖c‖ * ky_fan_sum k A := by
  have hScaling (P : Matrix (Fin m) (Fin k) 𝕜) (Q : Matrix (Fin n) (Fin k) 𝕜) :
      ‖(Pᴴ * (c • A) * Q).trace‖ = ‖c‖ * ‖(Pᴴ * A * Q).trace‖ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, norm_smul]
  have hA := (ky_fan_trace_variational A hk).2
  have hCA := (ky_fan_trace_variational (c • A) hk).2
  apply le_antisymm
  · obtain ⟨P, Q, hP, hQ, h⟩ := hCA.1
    change ky_fan_sum k (c • A) = _ at h
    rw [h, hScaling]
    exact mul_le_mul_of_nonneg_left (hA.2 ⟨P, Q, hP, hQ, rfl⟩) (norm_nonneg c)
  · obtain ⟨P, Q, hP, hQ, h⟩ := hA.1
    change ky_fan_sum k A = _ at h
    rw [h, ← hScaling]
    exact hCA.2 ⟨P, Q, hP, hQ, rfl⟩

/-- Math Workspace anchor: h-2781847d652ab071
The variational formula yields the triangle inequality. -/
theorem ky_fan_sum_add_le {k : ℕ} (hk : k ≤ min m n)
    (A B : Matrix (Fin m) (Fin n) 𝕜) :
    ky_fan_sum k (A + B) ≤ ky_fan_sum k A + ky_fan_sum k B := by
  have hA := (ky_fan_trace_variational A hk).1
  have hB := (ky_fan_trace_variational B hk).1
  obtain ⟨P, Q, hP, hQ, h⟩ := (ky_fan_trace_variational (A + B) hk).1.1
  change ky_fan_sum k (A + B) = _ at h
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, map_add]
  exact add_le_add (hA.2 ⟨P, Q, hP, hQ, rfl⟩) (hB.2 ⟨P, Q, hP, hQ, rfl⟩)

/-- Math Workspace anchor: h-2781847d652ab071
The Ky Fan sum satisfies the Ky Fan and operator norm perturbation bounds. -/
theorem ky_fan_sum_perturbation {k : ℕ} (hk : k ≤ min m n)
    (A B : Matrix (Fin m) (Fin n) 𝕜) :
    |ky_fan_sum k A - ky_fan_sum k B| ≤ ky_fan_sum k (A - B) ∧
      ky_fan_sum k (A - B) ≤ k * ‖(A - B).toEuclideanLin.toContinuousLinearMap‖ := by
  constructor
  · have h1 := ky_fan_sum_add_le hk (A - B) B
    rw [sub_add_cancel] at h1
    have h2 := ky_fan_sum_add_le hk (B - A) A
    rw [sub_add_cancel] at h2
    have hn : ky_fan_sum k (B - A) = ky_fan_sum k (A - B) := by
      have he : (-1 : 𝕜) • (A - B) = B - A := by rw [neg_smul, one_smul, neg_sub]
      rw [← he, ky_fan_sum_smul hk, norm_neg, norm_one, one_mul]
    rw [hn] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [LowRankApproximation.operator_norm_eq_first_singular_value]
    calc
      ky_fan_sum k (A - B) ≤ ∑ _ : Fin k, (A - B).toEuclideanLin.singularValues 0 :=
        Finset.sum_le_sum fun i _ =>
          (A - B).toEuclideanLin.singularValues_antitone (Nat.zero_le i)
      _ = _ := by simp [Finset.sum_const]

/-- Math Workspace anchor: h-580ad9849c346aeb
The singular-value sequence of a sum satisfies all weak majorization inequalities. -/
theorem ky_fan_weak_majorization (A B : Matrix (Fin m) (Fin n) 𝕜) :
    Antitone (fun i : Fin (min m n) =>
      A.toEuclideanLin.singularValues i + B.toEuclideanLin.singularValues i) ∧
    ∀ k ≤ min m n, (∑ i : Fin k, (A + B).toEuclideanLin.singularValues i) ≤
      ∑ i : Fin k, (A.toEuclideanLin.singularValues i + B.toEuclideanLin.singularValues i) := by
  refine ⟨fun i j h => add_le_add (A.toEuclideanLin.singularValues_antitone h)
    (B.toEuclideanLin.singularValues_antitone h), fun k hk => ?_⟩
  rw [Finset.sum_add_distrib]
  exact ky_fan_sum_add_le hk A B

section Compression

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]

/-- Math Workspace anchor: h-82ab06423f237c1a
Left and right composition bounds each singular value by the two operator norms. -/
theorem singular_value_comp_comp_le (L : F →ₗ[𝕜] H) (T : E →ₗ[𝕜] F) (R : G →ₗ[𝕜] E)
    (i : ℕ) :
    ((L ∘ₗ T) ∘ₗ R).singularValues i ≤
      ‖L.toContinuousLinearMap‖ * T.singularValues i * ‖R.toContinuousLinearMap‖ := by
  obtain ⟨B, hB, hError⟩ := (LowRankApproximation.is_least_operator_norm_low_rank_error T i).1
  have hBR : finrank 𝕜 (B ∘ₗ R).range ≤ finrank 𝕜 B.range :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range R B)
  have hRank : finrank 𝕜 ((L ∘ₗ B) ∘ₗ R).range ≤ i := by
    change finrank 𝕜 (L ∘ₗ (B ∘ₗ R)).range ≤ i
    rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans (hBR.trans hB)
  calc
    _ ≤ ‖(((L ∘ₗ T) ∘ₗ R) - ((L ∘ₗ B) ∘ₗ R)).toContinuousLinearMap‖ :=
      (LowRankApproximation.is_least_operator_norm_low_rank_error ((L ∘ₗ T) ∘ₗ R) i).2
        ⟨_, hRank, rfl⟩
    _ = ‖((L ∘ₗ (T - B)) ∘ₗ R).toContinuousLinearMap‖ := by
      rw [LinearMap.comp_sub, LinearMap.sub_comp]
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖(T - B).toContinuousLinearMap‖ *
        ‖R.toContinuousLinearMap‖ := by
      change ‖(L.toContinuousLinearMap.comp (T - B).toContinuousLinearMap).comp
        R.toContinuousLinearMap‖ ≤ _
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ = _ := by rw [hError]

end Compression

/-- Math Workspace anchor: h-82ab06423f237c1a
Contractive compression cannot increase any zero-padded singular-value prefix sum. -/
theorem ky_fan_sum_compression {p q : ℕ} (k : ℕ)
    (L : Matrix (Fin p) (Fin m) 𝕜) (A : Matrix (Fin m) (Fin n) 𝕜)
    (R : Matrix (Fin n) (Fin q) 𝕜)
    (hL : ‖L.toEuclideanLin.toContinuousLinearMap‖ ≤ 1)
    (hR : ‖R.toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    ky_fan_sum k (L * A * R) ≤ ky_fan_sum k A := by
  have hProduct : (L * A * R).toEuclideanLin =
      (L.toEuclideanLin ∘ₗ A.toEuclideanLin) ∘ₗ R.toEuclideanLin := by
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [Matrix.toLin_mul _ (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis _,
      Matrix.toLin_mul _ (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis _]
  unfold ky_fan_sum
  rw [hProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ‖L.toEuclideanLin.toContinuousLinearMap‖ *
        A.toEuclideanLin.singularValues i * ‖R.toEuclideanLin.toContinuousLinearMap‖ :=
      singular_value_comp_comp_le L.toEuclideanLin A.toEuclideanLin R.toEuclideanLin i
    _ ≤ ‖L.toEuclideanLin.toContinuousLinearMap‖ * A.toEuclideanLin.singularValues i :=
      mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (A.toEuclideanLin.singularValues_nonneg i)) hR
    _ ≤ _ := mul_le_of_le_one_left (A.toEuclideanLin.singularValues_nonneg i) hL

end MathLibrary.LinearAlgebra

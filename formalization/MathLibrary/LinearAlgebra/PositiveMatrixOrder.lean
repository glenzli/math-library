import MathLibrary.LinearAlgebra.LeastSquares
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Parallel sums and the Löwner order

The Moore–Penrose parallel sum gives the minimum energy of a split for real
positive-semidefinite inputs, including singular ones. Fractional powers in
Löwner order are studied through the integral of the matrix resolvent.
-/

namespace MathLibrary.LinearAlgebra.PositiveMatrixOrder

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open MathLibrary.LinearAlgebra.LeastSquares
open Filter MeasureTheory Set
open Module

section RealOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem positive_energy_eq_zero_iff (T : E →ₗ[ℝ] E) (hT : T.IsPositive) (x : E) :
    ⟪x, T x⟫_ℝ = 0 ↔ T x = 0 := by
  constructor
  · intro hz
    have h : T.toContinuousLinearMap.IsPositive := T.isPositive_toContinuousLinearMap_iff.mpr hT
    obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp h
    have hx : T x = ∑ i, ⟪u i, x⟫_ℝ • u i := by
      simpa only [ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply] using
        congrArg (fun L : E →L[ℝ] E => L x) hu
    have hsum : (∑ i, ⟪u i, x⟫_ℝ ^ 2) = 0 := by
      rw [← hz, hx, inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right, real_inner_comm x (u i), pow_two]
    rw [hx]
    apply Finset.sum_eq_zero
    intro i _
    have hi : ⟪u i, x⟫_ℝ ^ 2 ≤ ∑ j, ⟪u j, x⟫_ℝ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m => ⟪u j, x⟫_ℝ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hsum] at hi
    rw [eq_zero_of_pow_eq_zero (le_antisymm hi (sq_nonneg _)), zero_smul]
  · intro hz
    rw [hz, inner_zero_right]

private theorem ker_sum_of_positive {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) :
    (A + B).ker = A.ker ⊓ B.ker := by
  ext x
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hx
    have hz : ⟪x, A x⟫_ℝ + ⟪x, B x⟫_ℝ = 0 := by
      rw [← inner_add_right, ← LinearMap.add_apply, hx, inner_zero_right]
    have hza : ⟪x, A x⟫_ℝ = 0 := by linarith [hA.inner_nonneg_right x, hB.inner_nonneg_right x]
    have hzb : ⟪x, B x⟫_ℝ = 0 := by linarith
    exact ⟨(positive_energy_eq_zero_iff A hA x).mp hza, (positive_energy_eq_zero_iff B hB x).mp hzb⟩
  · rintro ⟨ha, hb⟩
    simp [ha, hb]

private theorem positive_range_eq_orthogonal_ker {A : E →ₗ[ℝ] E} (hA : A.IsPositive) :
    A.range = A.kerᗮ := by rw [A.orthogonal_ker, hA.adjoint_eq]

/-- The first component of the canonical least-cost splitting. -/
noncomputable def parallel_minimizer (A B : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  (moorePenrose (A + B)).comp B

/-- The actual Moore–Penrose parallel sum. -/
noncomputable def parallel_linear_map (A B : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  A.comp (parallel_minimizer A B)

/-- The normal equation for the canonical optimal split, without an invertibility assumption. -/
theorem parallel_normal_equation {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) (x : E) :
    (A + B) (parallel_minimizer A B x) = B x := by
  have hr : B x ∈ (A + B).range := by
    rw [positive_range_eq_orthogonal_ker (hA.add hB), Submodule.mem_orthogonal]
    intro y hy
    rw [ker_sum_of_positive hA hB] at hy
    rw [← hB.isSymmetric y x, LinearMap.mem_ker.mp hy.2, inner_zero_left]
  exact (map_moorePenrose (A + B) (B x)).trans ((A + B).range.starProjection_eq_self_iff.mpr hr)

private theorem parallel_apply_eq {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) (x : E) :
    parallel_linear_map A B x = B x - B (parallel_minimizer A B x) := by
  have h := parallel_normal_equation hA hB x
  change A (parallel_minimizer A B x) = _
  rw [LinearMap.add_apply] at h
  rw [← h, add_sub_cancel_right]

private theorem parallel_is_symmetric {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) :
    (parallel_linear_map A B).IsSymmetric := by
  intro x y
  rw [parallel_apply_eq hA hB x, parallel_apply_eq hA hB y, inner_sub_left, inner_sub_right,
    hB.isSymmetric x y]
  congr 1
  calc
    ⟪B (parallel_minimizer A B x), y⟫_ℝ = ⟪parallel_minimizer A B x, B y⟫_ℝ := hB.isSymmetric _ _
    _ = ⟪parallel_minimizer A B x, (A + B) (parallel_minimizer A B y)⟫_ℝ := by
      rw [parallel_normal_equation hA hB y]
    _ = ⟪(A + B) (parallel_minimizer A B x), parallel_minimizer A B y⟫_ℝ :=
      ((hA.add hB).isSymmetric _ _).symm
    _ = ⟪x, B (parallel_minimizer A B y)⟫_ℝ := by
      rw [parallel_normal_equation hA hB x, hB.isSymmetric]

/-- Completing the square around the canonical first component gives the exact excess cost. -/
theorem parallel_split_energy {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) (x y : E) :
    ⟪y, A y⟫_ℝ + ⟪x - y, B (x - y)⟫_ℝ =
      ⟪x, parallel_linear_map A B x⟫_ℝ +
        ⟪y - parallel_minimizer A B x, (A + B) (y - parallel_minimizer A B x)⟫_ℝ := by
  let z := parallel_minimizer A B x
  have hUz : (A + B) z = B x := parallel_normal_equation hA hB x
  have hCross : ⟪x, B y⟫_ℝ = ⟪z, A y⟫_ℝ + ⟪z, B y⟫_ℝ := by
    rw [← hB.isSymmetric x y, ← hUz, (hA.add hB).isSymmetric, LinearMap.add_apply, inner_add_right]
  have hzCross : ⟪x, B z⟫_ℝ = ⟪z, B x⟫_ℝ := by
    rw [← hB.isSymmetric x z, real_inner_comm]
  change ⟪y, A y⟫_ℝ + ⟪x - y, B (x - y)⟫_ℝ =
    ⟪x, parallel_linear_map A B x⟫_ℝ + ⟪y - z, (A + B) (y - z)⟫_ℝ
  rw [parallel_apply_eq hA hB x, map_sub B, map_sub (A + B), hUz]
  change ⟪y, A y⟫_ℝ + ⟪x - y, B x - B y⟫_ℝ =
    ⟪x, B x - B z⟫_ℝ + ⟪y - z, (A + B) y - B x⟫_ℝ
  simp only [inner_sub_right, inner_sub_left, LinearMap.add_apply, inner_add_right]
  rw [hCross, hzCross]
  ring

/-- The Moore–Penrose parallel sum is positive for positive inputs. -/
theorem parallel_linear_map_is_positive {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) :
    (parallel_linear_map A B).IsPositive := by
  refine (LinearMap.isPositive_iff _).mpr ⟨parallel_is_symmetric hA hB, fun x => ?_⟩
  rw [real_inner_comm]
  have h := parallel_split_energy hA hB x (parallel_minimizer A B x)
  rw [sub_self, inner_zero_left, add_zero] at h
  rw [← h]
  exact add_nonneg (hA.inner_nonneg_right _) (hB.inner_nonneg_right _)

/-- The actual minimum among splits of an input, attained at the canonical split. -/
theorem parallel_split_is_least {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) (x : E) :
    IsLeast (Set.range (fun y : E => ⟪y, A y⟫_ℝ + ⟪x - y, B (x - y)⟫_ℝ))
      ⟪x, parallel_linear_map A B x⟫_ℝ := by
  constructor
  · refine ⟨parallel_minimizer A B x, ?_⟩
    simpa only [sub_self, inner_zero_left, add_zero] using parallel_split_energy hA hB x (parallel_minimizer A B x)
  · rintro b ⟨y, rfl⟩
    change ⟪x, parallel_linear_map A B x⟫_ℝ ≤ ⟪y, A y⟫_ℝ + ⟪x-y, B (x-y)⟫_ℝ
    rw [parallel_split_energy hA hB]
    exact le_add_of_nonneg_right ((hA.add hB).inner_nonneg_right _)

/-- The canonical splitting describes every optimum, including the singular case. -/
theorem parallel_split_eq_minimum_iff {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive)
    (x y : E) : ⟪y, A y⟫_ℝ + ⟪x - y, B (x - y)⟫_ℝ = ⟪x, parallel_linear_map A B x⟫_ℝ ↔
      y - parallel_minimizer A B x ∈ (A + B).ker := by
  rw [parallel_split_energy hA hB, add_eq_left, LinearMap.mem_ker]
  exact positive_energy_eq_zero_iff _ (hA.add hB) _

omit [FiniteDimensional ℝ E] in
private theorem eq_of_symmetric_energy {A B : E →ₗ[ℝ] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (h : ∀ x, ⟪x, A x⟫_ℝ = ⟪x, B x⟫_ℝ) : A = B := by
  ext x
  apply ext_inner_left ℝ
  intro y
  have hxy := h (x + y)
  simp only [map_add, inner_add_left, inner_add_right] at hxy
  rw [← hA x y, ← hB x y, real_inner_comm (A x) y, real_inner_comm (B x) y] at hxy
  calc
    ⟪y, A x⟫_ℝ = ⟪A x, y⟫_ℝ := real_inner_comm _ _
    _ = ⟪B x, y⟫_ℝ := by linarith [h x, h y]
    _ = ⟪y, B x⟫_ℝ := real_inner_comm _ _

/-- The parallel sum is symmetric in its two inputs. -/
theorem parallel_linear_map_comm {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) :
    parallel_linear_map A B = parallel_linear_map B A := by
  apply eq_of_symmetric_energy (parallel_is_symmetric hA hB) (parallel_is_symmetric hB hA)
  intro x
  have hs : Set.range (fun y : E => ⟪y, A y⟫_ℝ + ⟪x - y, B (x - y)⟫_ℝ) =
      Set.range (fun y : E => ⟪y, B y⟫_ℝ + ⟪x - y, A (x - y)⟫_ℝ) := by
    ext r
    constructor <;> rintro ⟨y, rfl⟩ <;> refine ⟨x - y, ?_⟩ <;> simp [add_comm]
  have h := parallel_split_is_least hA hB x
  rw [hs] at h
  exact h.unique (parallel_split_is_least hB hA x)

/-- The kernel is the sum of the kernels, including when the inputs are singular. -/
theorem ker_parallel_linear_map {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) :
    (parallel_linear_map A B).ker = A.ker ⊔ B.ker := by
  ext x
  rw [LinearMap.mem_ker, ← positive_energy_eq_zero_iff _ (parallel_linear_map_is_positive hA hB), Submodule.mem_sup]
  constructor
  · intro h
    let y := parallel_minimizer A B x
    have he := parallel_split_energy hA hB x y
    change ⟪y, A y⟫_ℝ + ⟪x - y, B (x - y)⟫_ℝ = ⟪x, parallel_linear_map A B x⟫_ℝ +
      ⟪y - y, (A + B) (y - y)⟫_ℝ at he
    rw [sub_self, inner_zero_left, add_zero, h] at he
    have ha : ⟪y, A y⟫_ℝ = 0 := by linarith [hA.inner_nonneg_right y, hB.inner_nonneg_right (x - y)]
    have hb : ⟪x - y, B (x - y)⟫_ℝ = 0 := by linarith
    exact ⟨y, LinearMap.mem_ker.mpr ((positive_energy_eq_zero_iff A hA y).mp ha),
      x - y, LinearMap.mem_ker.mpr ((positive_energy_eq_zero_iff B hB _).mp hb), by abel⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    have ub := (parallel_split_is_least hA hB (y + z)).2 ⟨y, rfl⟩
    change ⟪y + z, parallel_linear_map A B (y + z)⟫_ℝ ≤
      ⟪y, A y⟫_ℝ + ⟪y + z - y, B (y + z - y)⟫_ℝ at ub
    rw [add_sub_cancel_left, LinearMap.mem_ker.mp hy, LinearMap.mem_ker.mp hz,
      inner_zero_right, inner_zero_right, zero_add] at ub
    exact le_antisymm ub ((parallel_linear_map_is_positive hA hB).inner_nonneg_right _)

/-- The range is the intersection of the two ranges. -/
theorem range_parallel_linear_map {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) :
    (parallel_linear_map A B).range = A.range ⊓ B.range := by
  rw [positive_range_eq_orthogonal_ker (parallel_linear_map_is_positive hA hB),
    positive_range_eq_orthogonal_ker hA, positive_range_eq_orthogonal_ker hB, ker_parallel_linear_map hA hB]
  ext x
  rw [Submodule.mem_orthogonal, Submodule.mem_inf, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨fun y hy => h y (Submodule.mem_sup_left hy), fun y hy => h y (Submodule.mem_sup_right hy)⟩
  · rintro ⟨ha, hb⟩ y hy
    obtain ⟨a, hra, b, hrb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [inner_add_left, ha a hra, hb b hrb, zero_add]

omit [FiniteDimensional ℝ E] in
private theorem energy_le_of_positive_sub {A B : E →ₗ[ℝ] E} (h : (B - A).IsPositive) (x : E) :
    ⟪x, A x⟫_ℝ ≤ ⟪x, B x⟫_ℝ := by
  have hx := h.inner_nonneg_right x
  rw [LinearMap.sub_apply, inner_sub_right, sub_nonneg] at hx
  exact hx

/-- The parallel sum is monotone in both of its positive inputs. -/
theorem parallel_linear_map_mono {A₀ A₁ B₀ B₁ : E →ₗ[ℝ] E}
    (hA₀ : A₀.IsPositive) (hB₀ : B₀.IsPositive)
    (hA : (A₁ - A₀).IsPositive) (hB : (B₁ - B₀).IsPositive) :
    (parallel_linear_map A₁ B₁ - parallel_linear_map A₀ B₀).IsPositive := by
  have hA₁ : A₁.IsPositive := by simpa only [sub_add_cancel] using hA.add hA₀
  have hB₁ : B₁.IsPositive := by simpa only [sub_add_cancel] using hB.add hB₀
  refine (LinearMap.isPositive_iff _).mpr ⟨(parallel_is_symmetric hA₁ hB₁).sub (parallel_is_symmetric hA₀ hB₀), ?_⟩
  intro x
  rw [real_inner_comm, LinearMap.sub_apply, inner_sub_right, sub_nonneg]
  let y := parallel_minimizer A₁ B₁ x
  have h₁ := (parallel_split_is_least hA₀ hB₀ x).2 ⟨y, rfl⟩
  have h₂ : ⟪y, A₁ y⟫_ℝ + ⟪x - y, B₁ (x-y)⟫_ℝ = ⟪x, parallel_linear_map A₁ B₁ x⟫_ℝ :=
    by
      have h := parallel_split_energy hA₁ hB₁ x y
      change ⟪y, A₁ y⟫_ℝ + ⟪x - y, B₁ (x-y)⟫_ℝ =
        ⟪x, parallel_linear_map A₁ B₁ x⟫_ℝ + ⟪y-y, (A₁+B₁) (y-y)⟫_ℝ at h
      simpa only [sub_self, inner_zero_left, add_zero] using h
  exact h₁.trans ((add_le_add (energy_le_of_positive_sub hA y)
    (energy_le_of_positive_sub hB (x-y))).trans_eq h₂)

omit [FiniteDimensional ℝ E] in
private theorem energy_add_scalar_id (A : E →ₗ[ℝ] E) (ε : ℝ) (x : E) :
    ⟪x, (A + ε • (LinearMap.id : E →ₗ[ℝ] E)) x⟫_ℝ = ⟪x, A x⟫_ℝ + ε * ‖x‖ ^ 2 := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- The exact pointwise estimate for adding the same scalar identity to both costs. -/
theorem parallel_regularization_quadratic_bounds {A B : E →ₗ[ℝ] E}
    (hA : A.IsPositive) (hB : B.IsPositive) {ε : ℝ} (hε : 0 ≤ ε) (x : E) :
    let T := parallel_minimizer A B
    let D := parallel_linear_map (A + ε • LinearMap.id) (B + ε • LinearMap.id) - parallel_linear_map A B
    0 ≤ ⟪x, D x⟫_ℝ ∧ ⟪x, D x⟫_ℝ ≤ ε * (‖T x‖ ^ 2 + ‖x - T x‖ ^ 2) := by
  intro T D
  have hid : (ε • LinearMap.id : E →ₗ[ℝ] E).IsPositive := LinearMap.isPositive_id.smul_of_nonneg hε
  have hD : D.IsPositive := parallel_linear_map_mono hA hB (by simpa using hid) (by simpa using hid)
  refine ⟨hD.inner_nonneg_right x, ?_⟩
  let y := T x
  have hx := (parallel_split_is_least (hA.add hid) (hB.add hid) x).2 ⟨y, rfl⟩
  change ⟪x, parallel_linear_map (A + ε • LinearMap.id) (B + ε • LinearMap.id) x⟫_ℝ ≤
    ⟪y, (A + ε • (LinearMap.id : E →ₗ[ℝ] E)) y⟫_ℝ + ⟪x-y, (B + ε • (LinearMap.id : E →ₗ[ℝ] E)) (x-y)⟫_ℝ at hx
  simp only [energy_add_scalar_id] at hx
  have he := parallel_split_energy hA hB x y
  change ⟪y, A y⟫_ℝ + ⟪x-y, B (x-y)⟫_ℝ =
    ⟪x, parallel_linear_map A B x⟫_ℝ + ⟪y-y, (A+B) (y-y)⟫_ℝ at he
  simp only [sub_self, inner_zero_left, add_zero] at he
  change ⟪x, D x⟫_ℝ ≤ ε * (‖y‖ ^ 2 + ‖x-y‖ ^ 2)
  dsimp only [D]
  rw [LinearMap.sub_apply, inner_sub_right, mul_add]
  linarith only [hx, he]

/-- The pointwise regularization estimate gives a uniform linear operator-norm error. -/
theorem parallel_regularization_norm_le {A B : E →ₗ[ℝ] E}
    (hA : A.IsPositive) (hB : B.IsPositive) {ε : ℝ} (hε : 0 ≤ ε) :
    let T := parallel_minimizer A B
    let D := parallel_linear_map (A + ε • LinearMap.id) (B + ε • LinearMap.id) - parallel_linear_map A B
    ‖D.toContinuousLinearMap‖ ≤ ε * (‖T.toContinuousLinearMap‖ ^ 2 +
      ‖(LinearMap.id - T).toContinuousLinearMap‖ ^ 2) := by
  intro T D
  let C := ‖T.toContinuousLinearMap‖ ^ 2 + ‖(LinearMap.id - T).toContinuousLinearMap‖ ^ 2
  let f := D.toContinuousLinearMap
  have hid : (ε • LinearMap.id : E →ₗ[ℝ] E).IsPositive := LinearMap.isPositive_id.smul_of_nonneg hε
  have hD : D.IsPositive := parallel_linear_map_mono hA hB (by simpa using hid) (by simpa using hid)
  have hf := D.isPositive_toContinuousLinearMap_iff.mpr hD
  have hbound (x : E) : ⟪x, D x⟫_ℝ ≤ ε * C * ‖x‖^2 := by
    have hTx : ‖T x‖ ^ 2 ≤ ‖T.toContinuousLinearMap‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (T.toContinuousLinearMap.le_opNorm x)
    have hSx : ‖x - T x‖ ^ 2 ≤ ‖(LinearMap.id - T).toContinuousLinearMap‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        ((LinearMap.id - T).toContinuousLinearMap.le_opNorm x)
    have hb := (parallel_regularization_quadratic_bounds hA hB hε x).2
    change ⟪x, D x⟫_ℝ ≤ ε * (‖T x‖ ^ 2 + ‖x - T x‖ ^ 2) at hb
    exact hb.trans (by simpa only [C, add_mul, mul_assoc] using mul_le_mul_of_nonneg_left (add_le_add hTx hSx) hε)
  change ‖f‖ ≤ ε * C
  rw [f.norm_eq_iSup_rayleighQuotient hf.isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero]
    unfold C
    positivity
  · have hx' : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hn := hD.inner_nonneg_right x
    unfold ContinuousLinearMap.rayleighQuotient ContinuousLinearMap.reApplyInnerSelf
    change |⟪D x, x⟫_ℝ / ‖x‖ ^ 2| ≤ ε * C
    have hcomm : ⟪D x, x⟫_ℝ = ⟪x, D x⟫_ℝ := real_inner_comm _ _
    rw [hcomm, abs_of_nonneg (div_nonneg hn hx'.le), div_le_iff₀ hx']
    exact hbound x

/-- The regularized parallel sum converges from positive regularization to the original sum. -/
theorem tendsto_parallel_regularization {A B : E →ₗ[ℝ] E} (hA : A.IsPositive) (hB : B.IsPositive) :
    Tendsto (fun ε : ℝ =>
      (parallel_linear_map (A + ε • LinearMap.id) (B + ε • LinearMap.id)).toContinuousLinearMap)
      (𝓝[>] (0 : ℝ)) (𝓝 (parallel_linear_map A B).toContinuousLinearMap) := by
  let T := parallel_minimizer A B
  let C := ‖T.toContinuousLinearMap‖ ^ 2 + ‖(LinearMap.id - T).toContinuousLinearMap‖ ^ 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun ε : ℝ => ε * C) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 ≤ ε := (show 0 < ε from hε).le
    simpa only [map_sub] using parallel_regularization_norm_le hA hB hε'
  · have hC : Continuous (fun ε : ℝ => ε * C) := continuous_id.mul continuous_const
    have h0 : Tendsto (fun ε : ℝ => ε * C) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) * C)) := hC.continuousAt
    simpa only [zero_mul] using h0.mono_left nhdsWithin_le_nhds

end RealOperators

section RealMatrices

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem inv_sub_inv_as_conjugation (A B : Matrix n n ℝ) (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ - B⁻¹ = B⁻¹ * ((B - A) + (B - A) * A⁻¹ * (B - A)) * B⁻¹ := by
  let D := B - A
  have ha := A.isUnit_iff_isUnit_det.mp hA
  have hb := B.isUnit_iff_isUnit_det.mp hB
  have hc : 1 + A⁻¹ * D = A⁻¹ * B := by
    change 1 + A⁻¹ * (B - A) = _
    rw [mul_sub, Matrix.nonsing_inv_mul A ha]
    abel
  symm
  change B⁻¹ * (D + D * A⁻¹ * D) * B⁻¹ = _
  calc
    _ = B⁻¹ * (D * (1 + A⁻¹ * D)) * B⁻¹ := by noncomm_ring
    _ = B⁻¹ * D * A⁻¹ := by rw [hc]; simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hb]
    _ = A⁻¹ - B⁻¹ := by
      change B⁻¹ * (B - A) * A⁻¹ = _
      rw [mul_sub, Matrix.nonsing_inv_mul B hb, sub_mul, one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A ha, mul_one]

/-- Matrix inversion reverses the Löwner order on positive-definite real matrices. -/
theorem inverse_antitone {A B : Matrix n n ℝ} (hA : A.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  have hD := Matrix.le_iff.mp hAB
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hD
  have term : ((B - A) * A⁻¹ * (B - A)).PosSemidef := by
    simpa only [hD.isHermitian.eq] using hA.inv.posSemidef.conjTranspose_mul_mul_same (B-A)
  have h := (hD.add term).conjTranspose_mul_mul_same B⁻¹
  rw [Matrix.le_iff, inv_sub_inv_as_conjugation A B hA.isUnit hB.isUnit]
  simpa only [hB.inv.isHermitian.eq] using h

/-- A positive-definite gap remains positive definite after reversing inversion. -/
theorem inverse_strict_antitone {A B : Matrix n n ℝ} (hA : A.PosDef) (hAB : (B - A).PosDef) :
    (A⁻¹ - B⁻¹).PosDef := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hAB.posSemidef
  have term : ((B - A) * A⁻¹ * (B - A)).PosSemidef := by
    simpa only [hAB.isHermitian.eq] using hA.inv.posSemidef.conjTranspose_mul_mul_same (B-A)
  have h := (hAB.add_posSemidef term).conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit hB.inv.isUnit)
  rw [inv_sub_inv_as_conjugation A B hA.isUnit hB.isUnit]
  simpa only [hB.inv.isHermitian.eq] using h

/-- The parallel sum in the original matrix coordinates. -/
noncomputable def parallel_sum (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  A * moorePenroseMatrix (A + B) * B

/-- The Moore–Penrose formula is preserved in Euclidean coordinates. -/
theorem to_euclidean_lin_parallel_sum (A B : Matrix n n ℝ) :
    (parallel_sum A B).toEuclideanLin = parallel_linear_map A.toEuclideanLin B.toEuclideanLin := by
  unfold parallel_sum parallel_linear_map parallel_minimizer moorePenroseMatrix
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearEquiv.apply_symm_apply, map_add]
  exact LinearMap.comp_assoc _ _ _

/-- The matrix parallel sum has nonnegative quadratic energy. -/
theorem parallel_sum_pos_semidef {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (parallel_sum A B).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, to_euclidean_lin_parallel_sum]
  exact parallel_linear_map_is_positive (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB)

/-- The matrix parallel sum is symmetric in the two inputs. -/
theorem parallel_sum_comm {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    parallel_sum A B = parallel_sum B A := by
  apply Matrix.toEuclideanLin.injective
  simp only [to_euclidean_lin_parallel_sum]
  exact parallel_linear_map_comm (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB)

/-- Löwner monotonicity of the matrix parallel sum in each input. -/
theorem parallel_sum_mono {A₀ A₁ B₀ B₁ : Matrix n n ℝ}
    (hA₀ : A₀.PosSemidef) (hB₀ : B₀.PosSemidef) (hA : A₀ ≤ A₁) (hB : B₀ ≤ B₁) :
    parallel_sum A₀ B₀ ≤ parallel_sum A₁ B₁ := by
  rw [Matrix.le_iff, ← Matrix.isPositive_toEuclideanLin_iff, map_sub,
    to_euclidean_lin_parallel_sum, to_euclidean_lin_parallel_sum]
  have hpA := Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hA)
  have hpB := Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp hB)
  rw [map_sub] at hpA hpB
  exact parallel_linear_map_mono (Matrix.isPositive_toEuclideanLin_iff.mpr hA₀)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB₀) hpA hpB

/-- The matrix kernel of a parallel sum is the sum of the two kernels. -/
theorem ker_parallel_sum {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (parallel_sum A B).toEuclideanLin.ker = A.toEuclideanLin.ker ⊔ B.toEuclideanLin.ker := by
  rw [to_euclidean_lin_parallel_sum]
  exact ker_parallel_linear_map (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB)

/-- The matrix range of a parallel sum is the intersection of the two ranges. -/
theorem range_parallel_sum {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (parallel_sum A B).toEuclideanLin.range = A.toEuclideanLin.range ⊓ B.toEuclideanLin.range := by
  rw [to_euclidean_lin_parallel_sum]
  exact range_parallel_linear_map (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB)

private theorem moore_penrose_matrix_eq_inv (A : Matrix n n ℝ) (hA : IsUnit A) :
    moorePenroseMatrix A = A⁻¹ := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  have hsurj : A.toEuclideanLin.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    refine ⟨(A⁻¹).toEuclideanLin x, ?_⟩
    change (A.toEuclideanLin ∘ₗ (A⁻¹).toEuclideanLin) x = x
    rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv A hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  symm
  apply Matrix.inv_eq_right_inv
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one, moorePenroseMatrix, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, map_moorePenrose, LinearMap.id_apply]
  exact A.toEuclideanLin.range.starProjection_eq_self_iff.mpr (by rw [hsurj]; trivial)

/-- For positive definite inputs the parallel sum is the inverse of the sum of inverses. -/
theorem parallel_sum_eq_inv_add_inv {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    parallel_sum A B = (A⁻¹ + B⁻¹)⁻¹ := by
  let U := A+B
  have hU : U.PosDef := hA.add_posSemidef hB.posSemidef
  have ha := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hb := B.isUnit_iff_isUnit_det.mp hB.isUnit
  have hu := U.isUnit_iff_isUnit_det.mp hU.isUnit
  have hsum : B⁻¹ * U * A⁻¹ = A⁻¹ + B⁻¹ := by
    change B⁻¹ * (A+B) * A⁻¹ = _
    calc
      _ = B⁻¹ * (A * A⁻¹) + (B⁻¹ * B) * A⁻¹ := by noncomm_ring
      _ = _ := by rw [Matrix.mul_nonsing_inv A ha, Matrix.nonsing_inv_mul B hb, mul_one, one_mul, add_comm]
  have hP : parallel_sum A B = A * U⁻¹ * B := by
    change A * moorePenroseMatrix U * B = _
    rw [moore_penrose_matrix_eq_inv U hU.isUnit]
  rw [hP, ← hsum]
  symm
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul A ha, one_mul,
    ← Matrix.mul_assoc U U⁻¹, Matrix.mul_nonsing_inv U hu, Matrix.nonsing_inv_mul B hb]

/-- Matrix-coordinate version of the variational minimum. -/
theorem parallel_sum_split_is_least {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (x : EuclideanSpace ℝ n) :
    IsLeast (Set.range (fun y : EuclideanSpace ℝ n =>
      ⟪y, A.toEuclideanLin y⟫_ℝ + ⟪x-y, B.toEuclideanLin (x-y)⟫_ℝ))
      ⟪x, (parallel_sum A B).toEuclideanLin x⟫_ℝ := by
  rw [to_euclidean_lin_parallel_sum]
  exact parallel_split_is_least (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB) x

private theorem matrix_energy_toLp (A : Matrix n n ℝ) (x : n → ℝ) :
    ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = star x ⬝ᵥ (A *ᵥ x) := by
  change (A *ᵥ x) ⬝ᵥ star x = _
  exact dotProduct_comm _ _

/-- The attained variational minimum in the original real vector coordinates. -/
theorem parallel_sum_split_is_least_mulVec {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (x : n → ℝ) :
    IsLeast (Set.range (fun y : n → ℝ =>
      star y ⬝ᵥ (A *ᵥ y) + star (x-y) ⬝ᵥ (B *ᵥ (x-y)))) (star x ⬝ᵥ (parallel_sum A B *ᵥ x)) := by
  have h := parallel_sum_split_is_least hA hB (WithLp.toLp 2 x)
  have hr : Set.range (fun y : EuclideanSpace ℝ n =>
      ⟪y, A.toEuclideanLin y⟫_ℝ +
        ⟪WithLp.toLp 2 x - y, B.toEuclideanLin (WithLp.toLp 2 x - y)⟫_ℝ) =
      Set.range (fun y : n → ℝ => star y ⬝ᵥ (A *ᵥ y) + star (x-y) ⬝ᵥ (B *ᵥ (x-y))) := by
    ext u
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨WithLp.ofLp y, ?_⟩
      simp only [← matrix_energy_toLp, WithLp.toLp_sub, WithLp.toLp_ofLp]
    · rintro ⟨y, rfl⟩
      refine ⟨WithLp.toLp 2 y, ?_⟩
      simp only [← WithLp.toLp_sub, matrix_energy_toLp]
  rwa [hr, matrix_energy_toLp] at h

/-- Twice the parallel sum of two equal positive-definite inputs returns that input. -/
theorem harmonic_mean_idempotent {A : Matrix n n ℝ} (hA : A.PosDef) :
    (2 : ℝ) • parallel_sum A A = A := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hinv : (A⁻¹ + A⁻¹)⁻¹ = (1 / 2 : ℝ) • A := by
    apply Matrix.inv_eq_right_inv
    rw [mul_smul_comm, add_mul, Matrix.nonsing_inv_mul _ hdet, ← two_smul ℝ (1 : Matrix n n ℝ),
      smul_smul]
    norm_num
  rw [parallel_sum_eq_inv_add_inv hA hA, hinv, smul_smul]
  norm_num

/-- The uniform operator norm bound holds for the actual regularized matrices. -/
theorem parallel_sum_regularization_norm_le {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    let T := moorePenroseMatrix (A + B) * B
    ‖parallel_sum (A + ε • 1) (B + ε • 1) - parallel_sum A B‖ ≤
      ε * (‖T‖ ^ 2 + ‖1 - T‖ ^ 2) := by
  intro T
  have hT : T.toEuclideanLin = parallel_minimizer A.toEuclideanLin B.toEuclideanLin := by
    change (moorePenroseMatrix (A + B) * B).toEuclideanLin = _
    rw [Matrix.toLpLin_mul_same, moorePenroseMatrix, LinearEquiv.apply_symm_apply, map_add]
    rfl
  simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, map_sub,
    to_euclidean_lin_parallel_sum, map_add, map_smul,
    Matrix.toLpLin_one, hT] using
    parallel_regularization_norm_le (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
      (Matrix.isPositive_toEuclideanLin_iff.mpr hB) hε

/-- In the Euclidean operator norm the matrix regularizations converge from the right. -/
theorem tendsto_matrix_parallel_regularization {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Tendsto (fun ε : ℝ => parallel_sum (A + ε • 1) (B + ε • 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (parallel_sum A B)) := by
  have h := tendsto_parallel_regularization (Matrix.isPositive_toEuclideanLin_iff.mpr hA)
    (Matrix.isPositive_toEuclideanLin_iff.mpr hB)
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, map_sub,
    to_euclidean_lin_parallel_sum, map_add, map_smul, Matrix.toLpLin_one] using h

end RealMatrices

section Examples

open Matrix

private def second_diagonal : Matrix (Fin 2) (Fin 2) ℝ := !![2,0;0,1]
private def square_larger : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 2]
private def parallel_partner : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]

private theorem second_diagonal_pos_def : second_diagonal.PosDef := by
  have h : second_diagonal = Matrix.diagonal (![2,1] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [second_diagonal, Matrix.diagonal_apply]
  rw [h, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

private theorem square_larger_diff_pos_semidef : (square_larger - second_diagonal).PosSemidef := by
  have h : square_larger - second_diagonal = vecMulVec (![1,1] : Fin 2 → ℝ) (star ![1,1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [square_larger, second_diagonal, Matrix.diagonal, vecMulVec]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

private theorem parallel_partner_pos_def : parallel_partner.PosDef := by
  have h : parallel_partner = 1 + vecMulVec (![1,1] : Fin 2 → ℝ) (star ![1,1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [parallel_partner, Matrix.one_apply, vecMulVec]
  rw [h]
  exact Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star _)

/-- The two ordered positive-definite matrices do not preserve their order after squaring.
The shifted squared determinant stays negative for every nonnegative common shift. -/
theorem square_order_counterexample_and_shifts (ε : ℝ) (hε : 0 ≤ ε) :
    let A := second_diagonal
    let B := square_larger
    let D := B ^ 2 - A ^ 2
    A.PosDef ∧ B.PosDef ∧ A ≤ B ∧ ¬(A ^ 2 ≤ B ^ 2) ∧
      D = !![6,5;5,4] ∧ det D = -1 ∧
      (A + ε • 1).PosDef ∧ (B + ε • 1).PosDef ∧ A + ε • 1 ≤ B + ε • 1 ∧
      (B + ε • 1) ^ 2 - (A + ε • 1) ^ 2 = !![6+2*ε,5+2*ε;5+2*ε,4+2*ε] ∧
      det ((B + ε • 1) ^ 2 - (A + ε • 1) ^ 2) = -1 ∧
      (star (![3, -4] : Fin 2 → ℝ) ⬝ᵥ D *ᵥ ![3, -4]) = -2 := by
  intro A B D
  have hAB : (B-A).PosSemidef := square_larger_diff_pos_semidef
  have hA : A.PosDef := second_diagonal_pos_def
  have hB : B.PosDef := by simpa using (show (A + (B - A)).PosDef from hA.add_posSemidef hAB)
  have hI : (ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hε
  have hVal : (B + ε • 1) ^ 2 - (A + ε • 1) ^ 2 =
      !![6+2*ε, 5+2*ε; 5+2*ε, 4+2*ε] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, square_larger, second_diagonal, Fin.sum_univ_two, pow_two,
        Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal] <;> ring
  have h0 : D = !![6, 5; 5, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, D, square_larger, second_diagonal, Fin.sum_univ_two, pow_two,
        Matrix.mul_apply, Matrix.diagonal]
  have hneg : (star (![3, -4] : Fin 2 → ℝ) ⬝ᵥ D *ᵥ ![3, -4]) = -2 := by
    rw [h0]
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  refine ⟨hA, hB, Matrix.le_iff.mpr hAB, ?_, h0, ?_, hA.add_posSemidef hI, hB.add_posSemidef hI,
    ?_, hVal, ?_, hneg⟩
  · intro h
    have hn := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (![3,-4] : Fin 2 → ℝ)
    change 0 ≤ star (![3,-4] : Fin 2 → ℝ) ⬝ᵥ D *ᵥ ![3,-4] at hn
    rw [hneg] at hn
    norm_num at hn
  · rw [h0, Matrix.det_fin_two]
    norm_num
  · apply Matrix.le_iff.mpr
    simpa only [add_sub_add_right_eq_sub] using hAB
  · rw [hVal, Matrix.det_fin_two]
    norm_num
    ring

/-- The two positive-definite inputs have the stated actual inverse and parallel sum. -/
theorem positive_two_by_two_parallel_sum_values :
    let A := second_diagonal
    let B := parallel_partner
    (A+B)⁻¹ = !![3/11, -1/11; -1/11, 4/11] ∧
      parallel_sum A B = !![10/11, 2/11; 2/11, 7/11] := by
  intro A B
  have hU : (A+B).PosDef := second_diagonal_pos_def.add_posSemidef parallel_partner_pos_def.posSemidef
  have hinv : (A+B)⁻¹ = !![3/11, -1/11; -1/11, 4/11] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, second_diagonal, parallel_partner, Matrix.mul_apply, Matrix.diagonal,
        Matrix.one_apply, Fin.sum_univ_two]
  constructor
  · exact hinv
  · rw [parallel_sum, moore_penrose_matrix_eq_inv _ hU.isUnit, hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, second_diagonal, parallel_partner, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]

/-- The given finite instance has the stated optimizer, both costs, and minimum. -/
theorem positive_two_by_two_parallel_sum_optimizer :
    let A := second_diagonal
    let B := parallel_partner
    let x : Fin 2 → ℝ := ![1,2]
    let y : Fin 2 → ℝ := ![7/11,16/11]
    let z : Fin 2 → ℝ := ![4/11,6/11]
    (A + B)⁻¹ *ᵥ (B *ᵥ x) = y ∧ y + z = x ∧
      star y ⬝ᵥ (A *ᵥ y) = 354/121 ∧ star z ⬝ᵥ (B *ᵥ z) = 152/121 ∧
      star x ⬝ᵥ (parallel_sum A B *ᵥ x) = 46/11 ∧
      IsLeast (Set.range (fun w : Fin 2 → ℝ =>
        star w ⬝ᵥ (A *ᵥ w) + star (x-w) ⬝ᵥ (B *ᵥ (x-w)))) (46/11) := by
  intro A B x y z
  have hInv : (A+B)⁻¹ = !![3/11, -1/11; -1/11, 4/11] :=
    positive_two_by_two_parallel_sum_values.1
  have hP : parallel_sum A B = !![10/11, 2/11; 2/11, 7/11] :=
    positive_two_by_two_parallel_sum_values.2
  have hq : star x ⬝ᵥ (parallel_sum A B *ᵥ x) = 46/11 := by
    rw [hP]
    norm_num [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, hq, ?_⟩
  · rw [hInv]
    funext i
    fin_cases i <;> norm_num [B, x, y, parallel_partner, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [x, y, z]
  · norm_num [A, y, second_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [B, z, parallel_partner, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [← hq]
    exact parallel_sum_split_is_least_mulVec second_diagonal_pos_def.posSemidef
      parallel_partner_pos_def.posSemidef x

private def rank_one_coordinate : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
private def rank_one_ones : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,1]

private theorem rank_one_coordinate_pos_semidef : rank_one_coordinate.PosSemidef := by
  have h : rank_one_coordinate = vecMulVec (![1,0] : Fin 2 → ℝ) (star ![1,0]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rank_one_coordinate, vecMulVec]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

private theorem rank_one_ones_pos_semidef : rank_one_ones.PosSemidef := by
  have h : rank_one_ones = vecMulVec (![1,1] : Fin 2 → ℝ) (star ![1,1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rank_one_ones, vecMulVec]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- The stated zero-cost split and the two actual coordinate ranges of the singular inputs. -/
theorem singular_two_by_two_parallel_sum_zero :
    let A := rank_one_coordinate
    let B := rank_one_ones
    let e : Fin 2 → ℝ := ![1,0]
    let v : Fin 2 → ℝ := ![1,1]
    (∀ x : Fin 2 → ℝ,
      let y : Fin 2 → ℝ := ![0,x 1 + x 0]
      let z : Fin 2 → ℝ := ![x 0,-x 0]
      y + z = x ∧ A *ᵥ y = 0 ∧ B *ᵥ z = 0) ∧
      A.toEuclideanLin.range = ℝ ∙ WithLp.toLp 2 e ∧
      B.toEuclideanLin.range = ℝ ∙ WithLp.toLp 2 v ∧
      A.toEuclideanLin.range ⊓ B.toEuclideanLin.range = ⊥ ∧ parallel_sum A B = 0 := by
  intro A B e v
  have hs (x : Fin 2 → ℝ) :
      let y : Fin 2 → ℝ := ![0,x 1 + x 0]
      let z : Fin 2 → ℝ := ![x 0,-x 0]
      y + z = x ∧ A *ᵥ y = 0 ∧ B *ᵥ z = 0 := by
    intro y z
    refine ⟨?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [y, z, Pi.add_apply]
    · funext i
      fin_cases i <;> simp [A, y, rank_one_coordinate, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · funext i
      fin_cases i <;> simp [B, z, rank_one_ones, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ha (x : Fin 2 → ℝ) : A *ᵥ x = x 0 • e := by
    funext i
    fin_cases i <;> simp [A, e, rank_one_coordinate, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hb (x : Fin 2 → ℝ) : B *ᵥ x = (x 0 + x 1) • v := by
    funext i
    fin_cases i <;> simp [B, v, rank_one_ones, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have har : A.toEuclideanLin.range = ℝ ∙ WithLp.toLp 2 e := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨(WithLp.ofLp x) 0, ?_⟩
      exact congrArg (WithLp.toLp 2) (ha (WithLp.ofLp x)).symm
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨WithLp.toLp 2 e, ?_⟩
      change WithLp.toLp 2 (A *ᵥ e) = _
      rw [ha]
      simp [e]
  have hbr : B.toEuclideanLin.range = ℝ ∙ WithLp.toLp 2 v := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨(WithLp.ofLp x) 0 + (WithLp.ofLp x) 1, ?_⟩
      exact congrArg (WithLp.toLp 2) (hb (WithLp.ofLp x)).symm
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨WithLp.toLp 2 e, ?_⟩
      change WithLp.toLp 2 (B *ᵥ e) = _
      rw [hb]
      simp [e]
  have hr : A.toEuclideanLin.range ⊓ B.toEuclideanLin.range = ⊥ := by
    rw [har, hbr, ← le_bot_iff]
    intro w hw
    obtain ⟨r, hrw⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hw).1
    obtain ⟨s, hsw⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hw).2
    have h : r • e = s • v := congrArg WithLp.ofLp (hrw.trans hsw.symm)
    have h1 := congrFun h 1
    have h0 := congrFun h 0
    simp [e, v] at h1 h0
    have hr0 : r = 0 := h0.trans h1.symm
    simpa [hr0] using hrw.symm
  refine ⟨hs, har, hbr, hr, Matrix.toEuclideanLin.injective ?_⟩
  rw [map_zero, ← LinearMap.range_eq_bot, range_parallel_sum rank_one_coordinate_pos_semidef
    rank_one_ones_pos_semidef]
  exact hr

end Examples

section FractionalPowers

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def spectral_linear {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (n → ℝ) →L[ℝ] Matrix n n ℝ :=
  ((Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary).toAlgEquiv.toLinearMap.comp
    (Matrix.diagonalLinearMap n ℝ ℝ)).toContinuousLinearMap

private noncomputable def weighted_resolvent (p t : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  t ^ (p - 1) • (A * (t • 1 + A)⁻¹)

private theorem resolvent_eq_spectral {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    A * (t • 1 + A)⁻¹ = spectral_linear hA.isHermitian
      (fun i => hA.isHermitian.eigenvalues i / (t + hA.isHermitian.eigenvalues i)) := by
  let Q := (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.isHermitian.eigenvectorUnitary).toAlgEquiv
  let a : n → ℝ := hA.isHermitian.eigenvalues
  let d : n → ℝ := fun i => t + a i
  let e : n → ℝ := fun i => (d i)⁻¹
  have hA' : Q (Matrix.diagonal a) = A := hA.isHermitian.spectral_theorem.symm
  have hs : t • (1 : Matrix n n ℝ) + A = Q (Matrix.diagonal d) := by
    rw [← hA', ← map_one Q, ← map_smul Q, ← map_add Q, Matrix.smul_one_eq_diagonal, ← Matrix.diagonal_add]
  have hinv : (t • (1 : Matrix n n ℝ) + A)⁻¹ = Q (Matrix.diagonal e) := by
    apply Matrix.inv_eq_right_inv
    rw [hs, ← map_mul Q, ← map_one Q, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg (fun x => Q (diagonal x))
    funext i
    change d i * (d i)⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt (add_pos_of_pos_of_nonneg ht (hA.eigenvalues_nonneg i)))
  change _ = Q (diagonal fun i => a i / (t + a i))
  rw [hinv, ← hA', ← map_mul Q, Matrix.diagonal_mul_diagonal]
  apply congrArg (fun x => Q (diagonal x))
  funext i
  exact (div_eq_mul_inv _ _).symm

private theorem weighted_resolvent_eq_spectral {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t) :
    weighted_resolvent p t A = spectral_linear hA.isHermitian
      (fun i => Real.rpowIntegrand₀₁ p t (hA.isHermitian.eigenvalues i)) := by
  unfold weighted_resolvent
  rw [resolvent_eq_spectral hA ht, ← map_smul]
  apply congrArg (spectral_linear hA.isHermitian)
  funext i
  rw [Real.rpowIntegrand₀₁_eq_pow_div hp ht.le (hA.eigenvalues_nonneg i),
    Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- Fractional powers of real positive-semidefinite matrices are norm-convergent
Bochner integrals of the actual matrix resolvent, with the scalar normalizing constant. -/
theorem fractional_power_integral {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {p : ℝ} (hp : p ∈ Ioo 0 1) :
    let c := (∫ t in Ioi (0 : ℝ), t ^ (p - 1) / (1 + t))⁻¹
    0 < c ∧ IntegrableOn (fun t : ℝ => t ^ (p - 1) • (A * (t • 1 + A)⁻¹)) (Ioi 0) ∧
      A ^ p = c • ∫ t in Ioi (0 : ℝ), t ^ (p - 1) • (A * (t • 1 + A)⁻¹) := by
  intro c
  let a : n → ℝ := hA.isHermitian.eigenvalues
  let g (t : ℝ) (i : n) := Real.rpowIntegrand₀₁ p t (a i)
  let L := spectral_linear hA.isHermitian
  let f t := weighted_resolvent p t A
  have hf : EqOn f (L ∘ g) (Ioi 0) := fun t ht => weighted_resolvent_eq_spectral hA hp ht
  have hi (i : n) : Integrable (fun t => g t i) ((volume : Measure ℝ).restrict (Ioi 0)) :=
    Real.integrableOn_rpowIntegrand₀₁_Ioi hp (hA.eigenvalues_nonneg i)
  have hg : IntegrableOn g (Ioi 0) := Integrable.of_eval hi
  have hLg : IntegrableOn (L ∘ g) (Ioi 0) := L.integrable_comp hg
  have hconst : (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ p t 1) =
      ∫ t in Ioi (0 : ℝ), t ^ (p - 1) / (1 + t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change Real.rpowIntegrand₀₁ p t 1 = t ^ (p - 1) / (1 + t)
    rw [Real.rpowIntegrand₀₁_eq_pow_div hp (le_of_lt ht) zero_le_one, mul_one, add_comm t 1]
  have hc : 0 < c := inv_pos.mpr (hconst ▸ Real.integral_rpowIntegrand₀₁_one_pos hp)
  have hpw : A ^ p = L (fun i => a i ^ p) := by
    rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq]
    simp [IsHermitian.cfc, L, spectral_linear, a, Function.comp_def]
  have hv : (fun i => a i ^ p) = c • ∫ t in Ioi (0 : ℝ), g t := by
    funext i
    rw [Pi.smul_apply, MeasureTheory.eval_integral hi i,
      Real.rpow_eq_const_mul_integral hp (hA.eigenvalues_nonneg i), hconst]
    rfl
  change 0 < c ∧ IntegrableOn f (Ioi 0) ∧ A ^ p = c • ∫ t in Ioi (0 : ℝ), f t
  refine ⟨hc, (integrableOn_congr_fun hf measurableSet_Ioi).mpr hLg, ?_⟩
  rw [hpw, hv, map_smul, setIntegral_congr_fun measurableSet_Ioi hf]
  exact congrArg (c • ·) (L.integral_comp_comm hg).symm

private theorem norm_spectral_linear {A : Matrix n n ℝ} (hA : A.IsHermitian) (v : n → ℝ) :
    ‖spectral_linear hA v‖ = ‖v‖ := by
  change ‖Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hA.eigenvectorUnitary (diagonal v)‖ = ‖v‖
  rw [Unitary.conjStarAlgAut_apply]
  let u := hA.eigenvectorUnitary
  change ‖(u : Matrix n n ℝ) * diagonal v * ((star u : unitary (Matrix n n ℝ)) : Matrix n n ℝ)‖ = ‖v‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

/-- The resolvent factor is uniformly bounded near zero and decays as the inverse
shift at infinity, in the Euclidean operator norm. -/
theorem norm_resolvent_le {A : Matrix n n ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ‖A * (t • 1 + A)⁻¹‖ ≤ min 1 (‖A‖ / t) := by
  rw [resolvent_eq_spectral hA ht, norm_spectral_linear]
  have hAeq : A = spectral_linear hA.isHermitian hA.isHermitian.eigenvalues :=
    hA.isHermitian.spectral_theorem
  have hnorm : ‖A‖ = ‖hA.isHermitian.eigenvalues‖ :=
    (congrArg (fun M : Matrix n n ℝ => ‖M‖) hAeq).trans (norm_spectral_linear _ _)
  refine (pi_norm_le_iff_of_nonneg (le_min zero_le_one (div_nonneg (norm_nonneg _) ht.le))).mpr ?_
  intro i
  let a := hA.isHermitian.eigenvalues i
  have ha : 0 ≤ a := hA.eigenvalues_nonneg i
  have hta : 0 < t + a := add_pos_of_pos_of_nonneg ht ha
  change ‖a / (t + a)‖ ≤ _
  rw [Real.norm_of_nonneg (div_nonneg ha hta.le)]
  refine le_min ((div_le_one hta).mpr (le_add_of_nonneg_left ht.le)) ?_
  have hai : a ≤ ‖A‖ := by
    rw [hnorm, ← Real.norm_of_nonneg ha]
    exact norm_le_pi_norm (f := hA.isHermitian.eigenvalues) i
  exact (div_le_div_of_nonneg_left ha ht (le_add_of_nonneg_right ha)).trans
    ((div_le_div_iff_of_pos_right ht).mpr hai)

/-- At exponent one half the resolvent integral has normalizing constant `1 / π`. -/
theorem fractional_power_half_normalizing_constant :
    (∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) / (1 + t))⁻¹ = 1 / Real.pi := by
  let g (t : ℝ) := t ^ ((1 / 2 : ℝ) - 1) / (1 + t)
  change (∫ t in Ioi (0 : ℝ), g t)⁻¹ = 1 / Real.pi
  have hsubst := integral_comp_rpow_Ioi g (p := 2) (by norm_num)
  have hvalue : (∫ t in Ioi (0 : ℝ), g t) = Real.pi := by
    calc
      _ = ∫ v in Ioi (0 : ℝ), (|(2 : ℝ)| * v ^ ((2 : ℝ) - 1)) • g (v ^ (2 : ℝ)) := hsubst.symm
      _ = ∫ v in Ioi (0 : ℝ), 2 * (1 + v ^ 2)⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro v hv
        have hv' : 0 < v := hv
        have he : (v ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1) = v⁻¹ := by
          rw [← Real.rpow_mul hv'.le, show (2 : ℝ) * (1 / 2 - 1) = -1 by norm_num, Real.rpow_neg_one]
        change (|(2 : ℝ)| * v ^ ((2 : ℝ) - 1)) • g (v ^ (2 : ℝ)) = _
        dsimp only [g]
        rw [he, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) - 1 = 1 by norm_num,
          Real.rpow_one, Real.rpow_two, smul_eq_mul, div_eq_mul_inv,
          ← mul_assoc, mul_assoc (2 : ℝ) v v⁻¹, mul_inv_cancel₀ hv'.ne', mul_one]
      _ = Real.pi := by
        rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
        ring
  rw [hvalue, one_div]

omit [Fintype n] in
private theorem shift_pos_def {A : Matrix n n ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (t • (1 : Matrix n n ℝ) + A).PosDef := by
  have hI : (t • (1 : Matrix n n ℝ)).PosDef := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.posDef_diagonal_iff]
    exact fun _ => ht
  exact hI.add_posSemidef hA

private theorem resolvent_eq_one_sub {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    A * (t • 1 + A)⁻¹ = 1 - t • (t • 1 + A)⁻¹ := by
  have hu := (t • 1 + A).isUnit_iff_isUnit_det.mp (shift_pos_def hA ht).isUnit
  calc
    _ = ((t • 1 + A) - t • 1) * (t • 1 + A)⁻¹ :=
      congrArg (fun M : Matrix n n ℝ => M * (t • 1 + A)⁻¹) (by abel)
    _ = _ := by rw [sub_mul, Matrix.mul_nonsing_inv _ hu, smul_mul_assoc, one_mul]

private theorem weighted_resolvent_sub {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (p : ℝ) {t : ℝ} (ht : 0 < t) :
    weighted_resolvent p t B - weighted_resolvent p t A =
      t ^ (p - 1) • (t • ((t • 1 + A)⁻¹ - (t • 1 + B)⁻¹)) := by
  unfold weighted_resolvent
  rw [← smul_sub, resolvent_eq_one_sub hA ht, resolvent_eq_one_sub hB ht]
  congr 1
  rw [smul_sub]
  abel

private noncomputable def quadratic_evaluation (x : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  ({ toFun A := star x ⬝ᵥ (A *ᵥ x)
     map_add' A B := by rw [Matrix.add_mulVec, dotProduct_add]
     map_smul' t A := by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] } :
      Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem eval_fractional_sub {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {p : ℝ} (hp : p ∈ Ioo 0 1) (x : n → ℝ) :
    let c := (∫ t in Ioi (0 : ℝ), t ^ (p - 1) / (1 + t))⁻¹
    let f t := quadratic_evaluation x (weighted_resolvent p t B - weighted_resolvent p t A)
    0 < c ∧ IntegrableOn f (Ioi 0) ∧
      quadratic_evaluation x (B ^ p - A ^ p) = c * ∫ t in Ioi (0 : ℝ), f t := by
  intro c f
  obtain ⟨hc, hiA, heA⟩ := fractional_power_integral hA hp
  obtain ⟨_, hiB, heB⟩ := fractional_power_integral hB hp
  change IntegrableOn (fun t : ℝ => weighted_resolvent p t A) (Ioi 0) at hiA
  change IntegrableOn (fun t : ℝ => weighted_resolvent p t B) (Ioi 0) at hiB
  have hi : IntegrableOn (fun t : ℝ => weighted_resolvent p t B - weighted_resolvent p t A)
      (Ioi 0) := hiB.sub hiA
  refine ⟨hc, (quadratic_evaluation x).integrable_comp hi, ?_⟩
  change B ^ p = c • ∫ t in Ioi (0 : ℝ), weighted_resolvent p t B at heB
  change A ^ p = c • ∫ t in Ioi (0 : ℝ), weighted_resolvent p t A at heA
  rw [heB, heA, ← smul_sub, map_smul, smul_eq_mul, ← integral_sub hiB hiA]
  exact congrArg (c * ·) ((quadratic_evaluation x).integral_comp_comm hi).symm

private theorem fractional_sub_isHermitian (A B : Matrix n n ℝ) (p : ℝ) :
    (B ^ p - A ^ p).IsHermitian :=
  (CFC.rpow_nonneg (a := B) (y := p)).posSemidef.isHermitian.sub
    (CFC.rpow_nonneg (a := A) (y := p)).posSemidef.isHermitian

/-- Löwner monotonicity of fractional powers of real positive-semidefinite matrices. -/
theorem fractional_power_mono {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hAB : A ≤ B)
    {p : ℝ} (hp : p ∈ Ioo 0 1) : A ^ p ≤ B ^ p := by
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add (Matrix.le_iff.mp hAB)
  apply Matrix.le_iff.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (fractional_sub_isHermitian A B p)
  intro x
  change 0 ≤ quadratic_evaluation x (B ^ p - A ^ p)
  obtain ⟨hc, _, he⟩ := eval_fractional_sub hA hB hp x
  rw [he]
  refine mul_nonneg hc.le (integral_nonneg_of_ae ?_)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have hs : t • (1 : Matrix n n ℝ) + A ≤ t • 1 + B := add_le_add_right hAB _
  have hgap := Matrix.le_iff.mp (inverse_antitone (shift_pos_def hA ht) hs)
  have ht' : 0 < t := ht
  have hz := (hgap.smul ht'.le).smul (Real.rpow_nonneg ht'.le (p - 1))
  change 0 ≤ quadratic_evaluation x (weighted_resolvent p t B - weighted_resolvent p t A)
  rw [weighted_resolvent_sub hA hB p ht]
  exact hz.dotProduct_mulVec_nonneg x

/-- For a positive-definite gap, fractional powers preserve strict Löwner order even when
the smaller matrix is singular. -/
theorem fractional_power_strict_mono {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hAB : (B - A).PosDef) {p : ℝ} (hp : p ∈ Ioo 0 1) : (B ^ p - A ^ p).PosDef := by
  have hB : B.PosSemidef := by simpa only [add_sub_cancel] using hA.add hAB.posSemidef
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (fractional_sub_isHermitian A B p)
  intro x hx
  change 0 < quadratic_evaluation x (B ^ p - A ^ p)
  obtain ⟨hc, hi, he⟩ := eval_fractional_sub hA hB hp x
  rw [he]
  refine mul_pos hc ?_
  let f t := quadratic_evaluation x (weighted_resolvent p t B - weighted_resolvent p t A)
  have hpos (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 < f t := by
    have hs : ((t • 1 + B) - (t • (1 : Matrix n n ℝ) + A)).PosDef := by
      rwa [add_sub_add_left_eq_sub]
    have hgap := inverse_strict_antitone (shift_pos_def hA ht) hs
    unfold f
    rw [weighted_resolvent_sub hA hB p ht, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (mul_pos ht (hgap.dotProduct_mulVec_pos hx))
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => (hpos t ht).le)
  refine (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr ?_
  have hsupport : Function.support f ∩ Ioi (0 : ℝ) = Ioi 0 :=
    inter_eq_right.mpr (fun t ht => (hpos t ht).ne')
  simp [hsupport, Real.volume_Ioi]

private theorem weighted_resolvent_mulVec_zero {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (p : ℝ) {t : ℝ} (ht : 0 < t) {x : n → ℝ} (hx : A *ᵥ x = 0) :
    weighted_resolvent p t A *ᵥ x = 0 := by
  let M : Matrix n n ℝ := t • 1 + A
  have hdet := M.isUnit_iff_isUnit_det.mp (shift_pos_def hA ht).isUnit
  have hMx : M *ᵥ (t⁻¹ • x) = x := by
    change (t • 1 + A) *ᵥ (t⁻¹ • x) = x
    rw [mulVec_smul, add_mulVec, smul_mulVec, one_mulVec, hx, add_zero, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  have hInv : M⁻¹ *ᵥ x = t⁻¹ • x := by
    calc
      _ = M⁻¹ *ᵥ (M *ᵥ (t⁻¹ • x)) := congrArg (fun v => M⁻¹ *ᵥ v) hMx.symm
      _ = _ := by rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  change (t ^ (p - 1) • (A * M⁻¹)) *ᵥ x = 0
  rw [smul_mulVec, ← mulVec_mulVec, hInv, mulVec_smul, hx, smul_zero, smul_zero]

/-- A common null direction remains a null direction after a positive fractional power. -/
theorem fractional_power_mulVec_eq_zero_of_mulVec_eq_zero {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {p : ℝ} (hp : p ∈ Ioo 0 1) {x : n → ℝ} (hx : A *ᵥ x = 0) :
    (A ^ p) *ᵥ x = 0 := by
  apply (CFC.rpow_nonneg (a := A) (y := p)).posSemidef.dotProduct_mulVec_zero_iff x |>.mp
  change quadratic_evaluation x (A ^ p) = 0
  obtain ⟨_, hi, he⟩ := fractional_power_integral hA hp
  let c := (∫ t in Ioi (0 : ℝ), t ^ (p - 1) / (1 + t))⁻¹
  change IntegrableOn (fun t : ℝ => weighted_resolvent p t A) (Ioi 0) at hi
  change A ^ p = c • ∫ t in Ioi (0 : ℝ), weighted_resolvent p t A at he
  rw [he, map_smul, ← (quadratic_evaluation x).integral_comp_comm hi]
  have hz : EqOn (fun t => quadratic_evaluation x (weighted_resolvent p t A)) (fun _ => 0) (Ioi 0) := by
    intro t ht
    change star x ⬝ᵥ (weighted_resolvent p t A *ᵥ x) = 0
    rw [weighted_resolvent_mulVec_zero hA p ht hx, dotProduct_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hz, integral_zero, smul_zero]

/-- A weakly ordered pair with a common kernel need not have a strictly ordered pair of powers. -/
theorem fractional_power_weak_order_counterexample {p : ℝ} (hp : p ∈ Ioo 0 1) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2,0;0,0]
    let e : Fin 2 → ℝ := ![0,1]
    A.PosSemidef ∧ B.PosSemidef ∧ A ≤ B ∧ A ≠ B ∧ e ≠ 0 ∧ A *ᵥ e = 0 ∧ B *ᵥ e = 0 ∧
      (A ^ p) *ᵥ e = 0 ∧ (B ^ p) *ᵥ e = 0 ∧ ¬(B ^ p - A ^ p).PosDef := by
  intro A B e
  have hA : A.PosSemidef := rank_one_coordinate_pos_semidef
  have hD : B - A = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hDP : (B - A).PosSemidef := by rwa [hD]
  have hB : B.PosSemidef := by simpa only [add_sub_cancel] using hA.add hDP
  have hne : A ≠ B := by
    intro h
    have hn := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [A, B] at hn
  have he : e ≠ 0 := by
    intro h
    have hn := congrFun h 1
    norm_num [e] at hn
  have hAe : A *ᵥ e = 0 := by
    funext i
    fin_cases i <;> norm_num [A, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBe : B *ᵥ e = 0 := by
    funext i
    fin_cases i <;> norm_num [B, e, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAp := fractional_power_mulVec_eq_zero_of_mulVec_eq_zero hA hp hAe
  have hBp := fractional_power_mulVec_eq_zero_of_mulVec_eq_zero hB hp hBe
  refine ⟨hA, hB, Matrix.le_iff.mpr hDP, hne, he, hAe, hBe, hAp, hBp, ?_⟩
  intro h
  have hq := h.dotProduct_mulVec_pos he
  rw [Matrix.sub_mulVec, hAp, hBp, sub_zero, dotProduct_zero] at hq
  exact (lt_irrefl 0) hq

end FractionalPowers

end MathLibrary.LinearAlgebra.PositiveMatrixOrder

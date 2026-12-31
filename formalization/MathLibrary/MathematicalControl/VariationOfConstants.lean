import MathLibrary.MathematicalControl.HorizonEnergyMonotonicity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

namespace MathLibrary.MathematicalControl

open Filter Matrix MeasureTheory NormedSpace Set
open scoped BigOperators Interval Matrix Matrix.Norms.Operator

noncomputable section

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

private theorem exp_control_add (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

private theorem exp_control_sub (s t : ℝ) :
    exp (s • A) * exp (t • (-A)) = exp ((s - t) • A) := by
  rw [smul_neg, ← neg_smul, ← exp_control_add, sub_eq_add_neg]

private theorem exp_control_cancel (t : ℝ) :
    exp (t • A) * exp (t • (-A)) = 1 := by
  rw [exp_control_sub, sub_self, zero_smul, NormedSpace.exp_zero]

private def matrixEntry (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private theorem exp_entry_derivative (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => exp (s • A) i j) ((exp (t • A) * A) i j) t :=
  (matrixEntry i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

private theorem exp_entry_derivative' (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => exp (s • A) i j) ((A * exp (t • A)) i j) t :=
  (matrixEntry i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)

private theorem exp_entry_ac (T : ℝ) (i j : Fin n) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => exp (t • A) i j) 0 T := by
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ => exp (s • A) i j) t =
      (exp (t • A) * A) i j := fun t => (exp_entry_derivative A t i j).deriv
  have hExp : Continuous (fun t : ℝ => exp (t • A)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hd : Continuous (deriv (fun s : ℝ => exp (s • A) i j)) := by
    rw [funext hderiv]
    exact (matrixEntry i j).continuous.comp (hExp.mul continuous_const)
  have hs : ContDiff ℝ 1 (fun t : ℝ => exp (t • A) i j) :=
    contDiff_one_iff_deriv.2 ⟨fun t => (exp_entry_derivative A t i j).differentiableAt, hd⟩
  obtain ⟨K, hK⟩ := hs.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  exact hK.absolutelyContinuousOnInterval

private theorem ac_finset_sum {ι : Type*} (T : ℝ) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ j ∈ s, AbsolutelyContinuousOnInterval (f j) 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ∑ j ∈ s, f j t) 0 T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    exact (LipschitzWith.const (α := ℝ) (0 : ℝ)).lipschitzOnWith
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self ..)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem exp_mulVec_ac (T : ℝ) {x : ℝ → Fin n → ℝ}
    (hx : ∀ j, AbsolutelyContinuousOnInterval (fun t => x t j) 0 T) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun t => (exp (t • A) *ᵥ x t) i) 0 T := by
  simp only [Matrix.mulVec, dotProduct]
  exact ac_finset_sum T Finset.univ _ fun j _ => (exp_entry_ac A T i j).mul (hx j)

private theorem hasDerivAt_matrix_mulVec (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) {t : ℝ}
    {dM : Matrix (Fin n) (Fin n) ℝ} {dx : Fin n → ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (dM i j) t)
    (hx : ∀ j, HasDerivAt (fun s => x s j) (dx j) t) (i : Fin n) :
    HasDerivAt (fun s => (M s *ᵥ x s) i) (((dM *ᵥ x t) + M t *ᵥ dx) i) t := by
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hM i j).mul (hx j)

private def transformedForcing (u : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ) : Fin n → ℝ :=
  (exp (s • (-A)) * B) *ᵥ WithLp.ofLp (u s)

private theorem transformedForcing_integrable (T : ℝ) (hT : 0 ≤ T)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) (i : Fin n) :
    IntervalIntegrable (fun s => transformedForcing A B u s i) volume 0 T := by
  have hL1 : Integrable u (volume.restrict (Ioc 0 T)) := hu.integrable (by norm_num)
  have hcoord (j : Fin m) :
      IntervalIntegrable (fun s => WithLp.ofLp (u s) j) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hL1
  have hΦ : Continuous (fun t : ℝ => exp (t • (-A))) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  unfold transformedForcing
  simp only [Matrix.mulVec, dotProduct]
  have hterm (j : Fin m) :
      IntervalIntegrable (fun s => (exp (s • (-A)) * B) i j * WithLp.ofLp (u s) j) volume 0 T := by
    have hc : Continuous (fun s : ℝ => (exp (s • (-A)) * B) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum _ fun k _ => ((matrixEntry i k).continuous.comp hΦ).mul continuous_const
    simpa only [mul_comm] using (hcoord j).mul_continuousOn hc.continuousOn
  let f (j : Fin m) (s : ℝ) := (exp (s • (-A)) * B) i j * WithLp.ofLp (u s) j
  change IntervalIntegrable (fun s => ∑ j, f j s) volume 0 T
  have heq : (fun s => ∑ j, f j s) = ∑ j, f j := by
    funext s
    rw [Finset.sum_apply]
  rw [heq]
  exact IntervalIntegrable.sum Finset.univ (fun j _ => hterm j)

private def transformedState (x₀ : Fin n → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) : Fin n → ℝ :=
  fun i => x₀ i + ∫ s in 0..t, transformedForcing A B u s i

private theorem transformedState_zero (x₀ : Fin n → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    transformedState A B x₀ u 0 = x₀ := by
  funext i
  simp [transformedState]

private theorem transformedState_ac (T : ℝ) (hT : 0 ≤ T) (x₀ : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun t => transformedState A B x₀ u t i) 0 T := by
  have hconst : AbsolutelyContinuousOnInterval (fun _ => x₀ i) 0 T :=
    LipschitzOnWith.absolutelyContinuousOnInterval
      ((LipschitzWith.const (α := ℝ) (x₀ i)).lipschitzOnWith)
  exact hconst.add
    ((transformedForcing_integrable A B T hT u hu i).absolutelyContinuousOnInterval_intervalIntegral (by simp))

private theorem transformedState_derivative (T : ℝ) (hT : 0 ≤ T) (x₀ : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    ∀ᵐ t ∂volume, t ∈ uIcc 0 T → ∀ i,
      HasDerivAt (fun s => transformedState A B x₀ u s i) (transformedForcing A B u t i) t := by
  rw [show (fun t => t ∈ uIcc 0 T → ∀ i : Fin n,
      HasDerivAt (fun s => transformedState A B x₀ u s i) (transformedForcing A B u t i) t) =
    (fun t => ∀ i : Fin n, t ∈ uIcc 0 T →
      HasDerivAt (fun s => transformedState A B x₀ u s i) (transformedForcing A B u t i) t) by
        funext t; exact propext forall_comm]
  rw [ae_all_iff]
  intro i
  filter_upwards [(transformedForcing_integrable A B T hT u hu i).ae_hasDerivAt_integral] with t ht htT
  simpa only [transformedState, zero_add] using
    (hasDerivAt_const t (x₀ i)).add (ht htT 0 (by simp))

private theorem ac_iff_coordinates (x : ℝ → Fin n → ℝ) (T : ℝ) :
    AbsolutelyContinuousOnInterval x 0 T ↔
      ∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T := by
  constructor
  · intro hx i
    unfold AbsolutelyContinuousOnInterval at hx ⊢
    refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ hx
    exact fun e => Finset.sum_le_sum fun j _ => dist_le_pi_dist (x (e.2 j).1) (x (e.2 j).2) i
  · intro hx
    unfold AbsolutelyContinuousOnInterval at hx ⊢
    have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin n)) (fun i _ => hx i)
    simp only [Finset.sum_const_zero] at hsum
    refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ hsum
    intro e
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_le_sum fun j _ => (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)).2 ?_
    exact fun i => Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ i)

/-- An absolutely continuous state satisfying the fixed linear differential equation a.e.
Math Workspace anchor: h-5d37d0382d2597c2 -/
def IsContinuousControlSolution (T : ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → Fin n → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
  x 0 = x₀ ∧
  ∀ᵐ t ∂volume, t ∈ uIcc 0 T → HasDerivAt x (A *ᵥ x t + B *ᵥ WithLp.ofLp (u t)) t

private theorem solution_iff_coordinates (T : ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (x : ℝ → Fin n → ℝ) :
    IsContinuousControlSolution A B T x₀ u x ↔
      (∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T) ∧ x 0 = x₀ ∧
      ∀ᵐ t ∂volume, t ∈ uIcc 0 T → ∀ i,
        HasDerivAt (fun s => x s i) ((A *ᵥ x t + B *ᵥ WithLp.ofLp (u t)) i) t := by
  simp only [IsContinuousControlSolution, ac_iff_coordinates, hasDerivAt_pi]

/-- Finite-dimensional state obtained by integrating the control in the coordinates moving
with the homogeneous flow and then restoring the homogeneous flow.
Math Workspace anchor: h-5d37d0382d2597c2 -/
def continuousControlState (x₀ : Fin n → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) : Fin n → ℝ :=
  exp (t • A) *ᵥ transformedState A B x₀ u t

/-- The control state has the required initial value and solves the differential equation.
Math Workspace anchor: h-5d37d0382d2597c2 -/
theorem continuousControlState_solves (T : ℝ) (hT : 0 ≤ T) (x₀ : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    IsContinuousControlSolution A B T x₀ u (continuousControlState A B x₀ u) := by
  rw [solution_iff_coordinates]
  refine ⟨exp_mulVec_ac A T (transformedState_ac A B T hT x₀ u hu), ?_, ?_⟩
  · simp [continuousControlState, transformedState_zero]
  filter_upwards [transformedState_derivative A B T hT x₀ u hu] with t ht htT i
  have hd := hasDerivAt_matrix_mulVec (fun s => exp (s • A)) (transformedState A B x₀ u)
    (exp_entry_derivative' A t) (ht htT) i
  simpa only [continuousControlState, transformedForcing, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    exp_control_cancel, Matrix.one_mul] using hd

/-- Every solution of the same initial value problem agrees on the whole time interval.
Math Workspace anchor: h-5d37d0382d2597c2 -/
theorem continuousControlState_unique (T : ℝ) (hT : 0 ≤ T) (x₀ : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u 2 (volume.restrict (Ioc 0 T)))
    (x : ℝ → Fin n → ℝ) (hx : IsContinuousControlSolution A B T x₀ u x) :
    Set.EqOn x (continuousControlState A B x₀ u) (Icc 0 T) := by
  rw [solution_iff_coordinates] at hx
  let y (s : ℝ) : Fin n → ℝ := exp (s • (-A)) *ᵥ x s - transformedState A B x₀ u s
  have hy (i : Fin n) : AbsolutelyContinuousOnInterval (fun s => y s i) 0 T :=
    (exp_mulVec_ac (-A) T hx.1 i).sub (transformedState_ac A B T hT x₀ u hu i)
  have hy' (i : Fin n) : ∀ᵐ t ∂volume, t ∈ uIcc 0 T → HasDerivAt (fun s => y s i) 0 t := by
    filter_upwards [hx.2.2, transformedState_derivative A B T hT x₀ u hu] with t hxt ht htT
    have hd := hasDerivAt_matrix_mulVec (fun s => exp (s • (-A))) x
      (exp_entry_derivative (-A) t) (hxt htT) i
    convert hd.sub (ht htT i) using 1
    simp only [transformedForcing, Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mul_neg,
      Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply]
    ring
  have hy0 : y 0 = 0 := by
    simp [y, hx.2.1, transformedState_zero]
  intro t ht
  have hy_eq : y t = 0 := by
    funext i
    obtain ⟨C, hC⟩ := (hy i).const_of_ae_hasDerivAt_zero (hy' i)
    have ht' : t ∈ uIcc 0 T := by simpa only [uIcc_of_le hT] using ht
    rw [hC t ht', ← hC 0 (by simp), hy0]
  have hfactor : exp (t • (-A)) *ᵥ x t = transformedState A B x₀ u t := sub_eq_zero.mp hy_eq
  rw [continuousControlState, ← hfactor, Matrix.mulVec_mulVec, exp_control_cancel, Matrix.one_mulVec]

/-- Variation of constants in the original coordinates, at every time in the horizon.
Math Workspace anchor: h-5d37d0382d2597c2 -/
theorem continuousControlState_formula (T : ℝ) (hT : 0 ≤ T) (x₀ : Fin n → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u 2 (volume.restrict (Ioc 0 T)))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    continuousControlState A B x₀ u t = (exp (t • A) *ᵥ x₀) + horizonDisplacement A B t u := by
  have hi (j : Fin n) :
      IntervalIntegrable (fun s => transformedForcing A B u s j) volume 0 t :=
    (transformedForcing_integrable A B T hT u hu j).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2)
  have hvec : transformedState A B x₀ u t =
      x₀ + fun i => ∫ s in 0..t, transformedForcing A B u s i := rfl
  rw [continuousControlState, hvec, Matrix.mulVec_add]
  congr 1
  funext i
  calc
    (exp (t • A) *ᵥ (fun j => ∫ s in 0..t, transformedForcing A B u s j)) i
        = ∫ s in 0..t, (exp (t • A) *ᵥ transformedForcing A B u s) i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [intervalIntegral.integral_finset_sum]
      · simp only [intervalIntegral.integral_const_mul]
      · exact fun j _ => (hi j).const_mul _
    _ = horizonDisplacement A B t u i := by
      rw [intervalIntegral.integral_of_le ht.1]
      unfold horizonDisplacement
      congr 1
      funext s
      rw [transformedForcing, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, exp_control_sub]

end

end MathLibrary.MathematicalControl

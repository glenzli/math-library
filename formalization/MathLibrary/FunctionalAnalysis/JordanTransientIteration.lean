-- Exercise 15.4: actual Euclidean complex 2x2 Jordan operator and iteration.
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

set_option autoImplicit false
noncomputable section
open Set Filter Matrix Polynomial
open scoped Topology Matrix ENNReal
namespace MathLibrary.FunctionalAnalysis
local notation "E" => EuclideanSpace ℂ (Fin 2)
local notation "Op" => E →L[ℂ] E
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "toOp" => Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Fin 2)

def jordanTransientMatrix : Mat := !![(1/2:ℂ),4;0,1/2]
def jordanTransientOperator : Op := toOp jordanTransientMatrix
def jordanTransientPair (a b:ℂ) : E := WithLp.toLp 2 (![a,b]:Fin 2→ℂ)
def jordanTransientRhs : E := jordanTransientPair 0 1
def jordanTransientLimit : E := jordanTransientPair 16 2

theorem jordanTransient_apply_pair (a b:ℂ) :
    jordanTransientOperator (jordanTransientPair a b)=
      jordanTransientPair ((1/2:ℂ)*a+4*b) ((1/2:ℂ)*b) := by
  rw [jordanTransientOperator,jordanTransientPair,Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;> simp [jordanTransientPair,jordanTransientMatrix,Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem jordanTransient_rhs_norm : ‖jordanTransientRhs‖=1 := by
  rw [jordanTransientRhs,jordanTransientPair,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  norm_num

theorem jordanTransient_norm_gt_one : 1<‖jordanTransientOperator‖ := by
  have h:=jordanTransientOperator.le_opNorm jordanTransientRhs
  rw [jordanTransient_rhs_norm,mul_one] at h
  have hcoord:=PiLp.norm_apply_le (jordanTransientOperator jordanTransientRhs) (0:Fin 2)
  rw [jordanTransientRhs,jordanTransient_apply_pair] at hcoord
  have hfour : (4:ℝ)≤‖jordanTransientOperator jordanTransientRhs‖ := by
    change ‖((1/2:ℂ)*0+4*1)‖≤_ at hcoord
    norm_num at hcoord
    rw [jordanTransientRhs,jordanTransient_apply_pair]
    simpa using hcoord
  linarith

theorem jordanTransient_spectrum : spectrum ℂ jordanTransientOperator={(1/2:ℂ)} := by
  rw [jordanTransientOperator,AlgEquiv.spectrum_eq toOp]
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Matrix.charpoly_fin_two,Polynomial.IsRoot.def]
  simp only [jordanTransientMatrix,Matrix.trace_fin_two_of,Matrix.det_fin_two_of]
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,Set.mem_singleton_iff]
  constructor
  · intro hz
    have hs : (z-(1/2:ℂ))^2=0 := by linear_combination hz
    rw [pow_two] at hs
    rcases mul_eq_zero.mp hs with h|h <;> exact sub_eq_zero.mp h
  · intro hz
    subst z
    norm_num

theorem jordanTransient_radius : (spectralRadius ℂ jordanTransientOperator).toReal=1/2 := by
  obtain ⟨z,hz,he⟩:=spectrum.exists_nnnorm_eq_spectralRadius jordanTransientOperator
  rw [jordanTransient_spectrum,Set.mem_singleton_iff] at hz
  subst z
  rw [←he,ENNReal.coe_toReal,coe_nnnorm]
  norm_num

def jordanTransientPowerMatrix (n:ℕ) : Mat :=
  !![(1/2:ℂ)^n, (1/2:ℂ)^n*(8*(n:ℂ));0,(1/2:ℂ)^n]

theorem jordanTransient_matrix_pow (n:ℕ) :
    jordanTransientMatrix^n=jordanTransientPowerMatrix n := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jordanTransientPowerMatrix,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordanTransientPowerMatrix,jordanTransientMatrix,Matrix.mul_apply,Fin.sum_univ_two,pow_succ,Nat.cast_succ]; ring

theorem jordanTransient_operator_pow (n:ℕ) :
    jordanTransientOperator^n=toOp (jordanTransientPowerMatrix n) := by
  rw [jordanTransientOperator,←map_pow,jordanTransient_matrix_pow]

def jordanTransientIter : ℕ→E
  | 0 => 0
  | n+1 => jordanTransientRhs+jordanTransientOperator (jordanTransientIter n)

theorem jordanTransient_fixed :
    jordanTransientLimit=jordanTransientRhs+jordanTransientOperator jordanTransientLimit := by
  rw [jordanTransientLimit,jordanTransientRhs,jordanTransient_apply_pair]
  ext i
  fin_cases i <;> norm_num [jordanTransientPair]

theorem jordanTransient_fixed_unique (u:E)
    (hu:u=jordanTransientRhs+jordanTransientOperator u) : u=jordanTransientLimit := by
  have hz : (1:ℂ)∉spectrum ℂ jordanTransientOperator := by
    rw [jordanTransient_spectrum,Set.mem_singleton_iff]
    norm_num
  rw [spectrum.mem_iff,Classical.not_not, map_one] at hz
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hz).1
  apply hinj
  change u-jordanTransientOperator u =
    jordanTransientLimit-jordanTransientOperator jordanTransientLimit
  have h1 : u-jordanTransientOperator u=jordanTransientRhs := by
    nth_rewrite 1 [hu]
    abel
  have h2 : jordanTransientLimit-jordanTransientOperator jordanTransientLimit=jordanTransientRhs := by
    nth_rewrite 1 [jordanTransient_fixed]
    abel
  rw [h1,h2]

theorem jordanTransient_error_pow (n:ℕ) :
    jordanTransientLimit-jordanTransientIter n=(jordanTransientOperator^n) jordanTransientLimit := by
  induction n with
  | zero => simp [jordanTransientIter,ContinuousLinearMap.one_apply]
  | succ n ih =>
    rw [jordanTransientIter,pow_succ',ContinuousLinearMap.mul_apply,←ih,map_sub]
    have h:=jordanTransient_fixed
    nth_rewrite 1 [h]
    abel

theorem jordanTransient_error (n:ℕ) :
    jordanTransientLimit-jordanTransientIter n=
      jordanTransientPair ((1/2:ℂ)^n*(16*(1+(n:ℂ)))) ((1/2:ℂ)^n*2) := by
  rw [jordanTransient_error_pow,jordanTransient_operator_pow,jordanTransientLimit,jordanTransientPair,Matrix.toEuclideanCLM_toLp]
  ext i
  fin_cases i <;>
    simp [jordanTransientPowerMatrix,jordanTransientPair,Matrix.mulVec,dotProduct,Fin.sum_univ_two]; ring

theorem jordanTransient_error_zero :
    Tendsto (fun n=>jordanTransientLimit-jordanTransientIter n) atTop (𝓝 0) := by
  have hp : Tendsto (fun n:ℕ=>(1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnp : Tendsto (fun n:ℕ=>(n:ℝ)*(1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_abs_lt_one (by norm_num)
  have h1 : Tendsto (fun n:ℕ=>(1/2:ℝ)^n*(16*(1+(n:ℝ)))) atTop (𝓝 0) := by
    have h := (hp.add hnp).const_mul 16
    convert h using 1
    · funext n; ring
    · norm_num
  have h2 : Tendsto (fun n:ℕ=>(1/2:ℝ)^n*2) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul (tendsto_const_nhds (x:=(2:ℝ)))
  have hc1 : Tendsto (fun n:ℕ=>(1/2:ℂ)^n*(16*(1+(n:ℂ)))) atTop (𝓝 0) := by
    simpa using (tendsto_ofReal_iff.mpr h1)
  have hc2 : Tendsto (fun n:ℕ=>(1/2:ℂ)^n*2) atTop (𝓝 0) := by
    simpa using (tendsto_ofReal_iff.mpr h2)
  have hvec : Tendsto (fun n:ℕ=>(![(1/2:ℂ)^n*(16*(1+(n:ℂ))), (1/2:ℂ)^n*2]:Fin 2→ℂ))
      atTop (𝓝 (0:Fin 2→ℂ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa using hc1
    · simpa using hc2
  have h:=((PiLp.continuous_toLp 2 (fun _ : Fin 2=>ℂ)).tendsto 0).comp hvec
  have hzero : WithLp.toLp 2 (0:Fin 2→ℂ)=0 := rfl
  rw [hzero] at h
  apply h.congr
  intro n
  rw [jordanTransient_error]
  rfl

theorem jordanTransient_iter_limit :
    Tendsto jordanTransientIter atTop (𝓝 jordanTransientLimit) := by
  have h := (tendsto_const_nhds (x:=jordanTransientLimit)).sub jordanTransient_error_zero
  simpa only [sub_sub_cancel,sub_zero] using h

theorem jordanTransient_exercise_15_4 :
    1<‖jordanTransientOperator‖ ∧
    spectrum ℂ jordanTransientOperator={(1/2:ℂ)} ∧
    (spectralRadius ℂ jordanTransientOperator).toReal=1/2 ∧
    (∀ n:ℕ,jordanTransientOperator^n=toOp (jordanTransientPowerMatrix n)) ∧
    jordanTransientLimit=jordanTransientRhs+jordanTransientOperator jordanTransientLimit ∧
    (∀ u:E,u=jordanTransientRhs+jordanTransientOperator u→u=jordanTransientLimit) ∧
    (∀ n:ℕ,jordanTransientLimit-jordanTransientIter n=
      jordanTransientPair ((1/2:ℂ)^n*(16*(1+(n:ℂ)))) ((1/2:ℂ)^n*2)) ∧
      Tendsto jordanTransientIter atTop (𝓝 jordanTransientLimit) :=
  ⟨jordanTransient_norm_gt_one,jordanTransient_spectrum,jordanTransient_radius,
    jordanTransient_operator_pow,jordanTransient_fixed,jordanTransient_fixed_unique,jordanTransient_error,jordanTransient_iter_limit⟩
end MathLibrary.FunctionalAnalysis

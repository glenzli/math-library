import MathLibrary.FunctionalAnalysis.LpSequenceDuality
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set
open scoped ENNReal
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
local notation "Lp" => lp (fun _ : ℕ => 𝕜) p
local notation "Lq" => lp (fun _ : ℕ => 𝕜) q

/-- The unnormalized explicit attaining vector belongs to the actual lp. -/
def lpMinimumUnscaled (hpq : p.toReal.HolderConjugate q.toReal) (a : Lq) : Lp :=
  ⟨fun j => lpNormingScalar q.toReal (a j), memℓp_gen (by
    simp_rw [lpNormingScalar_rpow hpq]
    exact (memℓp_gen_iff hpq.symm.pos).mp a.property)⟩

theorem lpMinimumUnscaled_apply (hpq : p.toReal.HolderConjugate q.toReal) (a : Lq) (j : ℕ) :
    lpMinimumUnscaled hpq a j = lpNormingScalar q.toReal (a j) := rfl

theorem lpMinimumUnscaled_norm (hpq : p.toReal.HolderConjugate q.toReal) (a : Lq) :
    ‖lpMinimumUnscaled hpq a‖ = ‖a‖ ^ (q.toReal-1) := by
  have h : ‖lpMinimumUnscaled hpq a‖ ^ p.toReal = (‖a‖ ^ (q.toReal-1)) ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hpq.pos, ← Real.rpow_mul (norm_nonneg _), hpq.symm.sub_one_mul_conj,
      lp.norm_rpow_eq_tsum hpq.symm.pos]
    simp_rw [lpMinimumUnscaled_apply, lpNormingScalar_rpow hpq]
  exact le_antisymm
    ((Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _) hpq.pos).mp h.le)
    ((Real.rpow_le_rpow_iff (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _) hpq.pos).mp h.ge)

theorem lpMinimumUnscaled_reading (hpq : p.toReal.HolderConjugate q.toReal) (a : Lq) :
    lpSequenceDualFunctional hpq a (lpMinimumUnscaled hpq a) = (‖a‖ ^ q.toReal : ℝ) := by
  rw [lpSequenceDualFunctional_apply, lp.norm_rpow_eq_tsum hpq.symm.pos]
  simp_rw [lpMinimumUnscaled_apply, lpNormingScalar_product hpq.symm.lt]
  exact ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).map_tsum
    ((memℓp_gen_iff hpq.symm.pos).mp a.property)).symm

/-- The source's explicit normalized attaining vector. -/
def lpMinimumVector (hpq : p.toReal.HolderConjugate q.toReal) (a : Lq) : Lp :=
  (((‖a‖ ^ q.toReal : ℝ) : 𝕜)⁻¹) • lpMinimumUnscaled hpq a

theorem lpMinimumVector_apply (hpq : p.toReal.HolderConjugate q.toReal) (a : Lq) (j : ℕ) :
    lpMinimumVector hpq a j =
      lpNormingScalar q.toReal (a j) / ((‖a‖ ^ q.toReal : ℝ) : 𝕜) := by
  change ((‖a‖ ^ q.toReal : ℝ) : 𝕜)⁻¹ * lpNormingScalar q.toReal (a j) = _
  rw [div_eq_mul_inv, mul_comm]

theorem lpMinimumVector_zero_coordinate (hpq : p.toReal.HolderConjugate q.toReal)
    (a : Lq) (j : ℕ) (hj : a j = 0) : lpMinimumVector hpq a j = 0 := by
  rw [lpMinimumVector_apply, hj, lpNormingScalar, norm_zero, Real.zero_rpow (sub_pos.mpr hpq.symm.lt).ne',
    RCLike.ofReal_zero, mul_zero, zero_div]

theorem lpMinimumVector_reading (hpq : p.toReal.HolderConjugate q.toReal) (a : Lq) (ha : a ≠ 0) :
    lpSequenceDualFunctional hpq a (lpMinimumVector hpq a) = 1 := by
  rw [lpMinimumVector, map_smul, smul_eq_mul, lpMinimumUnscaled_reading]
  exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _).ne')

theorem lpMinimumVector_norm (hpq : p.toReal.HolderConjugate q.toReal) (a : Lq) (ha : a ≠ 0) :
    ‖lpMinimumVector hpq a‖ = ‖a‖⁻¹ := by
  rw [lpMinimumVector, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), lpMinimumUnscaled_norm hpq]
  rw [← Real.rpow_neg (norm_nonneg _), ← Real.rpow_add (norm_pos_iff.mpr ha)]
  have e : -q.toReal + (q.toReal-1) = -1 := by ring
  rw [e, Real.rpow_neg_one]

theorem lpMinimumVector_lower (hpq : p.toReal.HolderConjugate q.toReal)
    (a : Lq) (ha : a ≠ 0) (u : Lp) (hu : lpSequenceDualFunctional hpq a u = 1) :
    ‖a‖⁻¹ ≤ ‖u‖ := by
  have h := (lpSequenceDualFunctional hpq a).le_opNorm u
  rw [hu, norm_one, lpSequenceDualFunctional_norm] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ha)
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha)]
  exact h

/-- Real-power strict midpoint convexity of actual real/complex scalar norms. -/
theorem lpScalar_midpoint_le (r : ℝ) (hr : 1 < r) (x y : 𝕜) :
    ‖(1/2 : ℝ) • (x+y)‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2 := by
  have ht : ‖(1/2 : ℝ) • (x+y)‖ ≤ (‖x‖+‖y‖)/2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    linarith [norm_add_le x y]
  have hc := (strictConvexOn_rpow hr).convexOn.2
    (show ‖x‖ ∈ Ici (0:ℝ) from norm_nonneg x) (show ‖y‖ ∈ Ici (0:ℝ) from norm_nonneg y)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at hc
  have h : (1/2:ℝ)*‖x‖+(1/2:ℝ)*‖y‖ = (‖x‖+‖y‖)/2 := by ring
  rw [h] at hc
  exact (Real.rpow_le_rpow (norm_nonneg _) ht (by linarith : 0 ≤ r)).trans (by linarith)

theorem lpScalar_midpoint_lt (r : ℝ) (hr : 1 < r) (x y : 𝕜) (hxy : x ≠ y) :
    ‖(1/2 : ℝ) • (x+y)‖ ^ r < (‖x‖ ^ r + ‖y‖ ^ r) / 2 := by
  by_cases he : ‖x‖ = ‖y‖
  · have h := (norm_midpoint_lt_iff he).mpr hxy
    have h' := Real.rpow_lt_rpow (norm_nonneg _) h (by linarith : 0 < r)
    rw [← he]
    linarith
  · have ht : ‖(1/2 : ℝ) • (x+y)‖ ≤ (‖x‖+‖y‖)/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
      linarith [norm_add_le x y]
    have hc := (strictConvexOn_rpow hr).2
      (show ‖x‖ ∈ Ici (0:ℝ) from norm_nonneg x) (show ‖y‖ ∈ Ici (0:ℝ) from norm_nonneg y)
      he (show 0 < (1/2:ℝ) by norm_num) (show 0 < (1/2:ℝ) by norm_num)
      (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at hc
    have h : (1/2:ℝ)*‖x‖+(1/2:ℝ)*‖y‖ = (‖x‖+‖y‖)/2 := by ring
    rw [h] at hc
    exact (Real.rpow_le_rpow (norm_nonneg _) ht (by linarith : 0 ≤ r)).trans_lt (by linarith)

/-- Actual lp power norm is strictly midpoint convex, by summing coordinate
inequalities with at least one strict inequality. -/
theorem lpMinimum_midpoint_lt (hp : 1 < p.toReal) (u v : Lp) (hne : u ≠ v) :
    ‖((1/2 : ℝ) : 𝕜) • (u+v)‖ ^ p.toReal < (‖u‖ ^ p.toReal + ‖v‖ ^ p.toReal)/2 := by
  have hj : ∃ j : ℕ, u j ≠ v j := by
    by_contra h
    push Not at h
    exact hne (lp.ext (funext h))
  obtain ⟨j,hj⟩ := hj
  let m : Lp := ((1/2 : ℝ) : 𝕜) • (u+v)
  let f : ℕ → ℝ := fun i => ‖m i‖ ^ p.toReal
  let g : ℕ → ℝ := fun i => (‖u i‖ ^ p.toReal+‖v i‖ ^ p.toReal)/2
  have hm (i : ℕ) : m i = (1/2 : ℝ) • (u i+v i) := by
    rw [RCLike.real_smul_eq_coe_mul]
    rfl
  have hg : Summable g := by
    exact (((memℓp_gen_iff (by linarith : 0 < p.toReal)).mp u.property).add
      ((memℓp_gen_iff (by linarith : 0 < p.toReal)).mp v.property)).div_const 2
  have hs := Summable.tsum_lt_tsum_of_nonneg (i := j)
    (f := f) (g := g) (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i => by dsimp [f,g]; rw [hm]; exact lpScalar_midpoint_le _ hp _ _)
    (by dsimp [f,g]; rw [hm]; exact lpScalar_midpoint_lt _ hp _ _ hj) hg
  change ‖m‖ ^ p.toReal < _
  rw [lp.norm_rpow_eq_tsum (by linarith : 0 < p.toReal),
      lp.norm_rpow_eq_tsum (by linarith : 0 < p.toReal) u,
      lp.norm_rpow_eq_tsum (by linarith : 0 < p.toReal) v]
  dsimp [f,g] at hs
  rw [tsum_div_const, ((memℓp_gen_iff (by linarith : 0 < p.toReal)).mp u.property).tsum_add
    ((memℓp_gen_iff (by linarith : 0 < p.toReal)).mp v.property)] at hs
  exact hs

/-- Exact answer: explicit feasible vector has minimal norm inverse of
the coefficient norm, and it is the unique feasible vector of that norm.
Math Workspace anchor: h-43c184c764adc9e6 给一个线性测量，找长度最短的向量
Math Workspace anchor: h-8d567c97df0b1187 给一个线性测量，找长度最短的向量的解 -/
theorem lpMinimumVector_exact (hpq : p.toReal.HolderConjugate q.toReal)
    (a : Lq) (ha : a ≠ 0) :
    lpSequenceDualFunctional hpq a (lpMinimumVector hpq a) = 1 ∧
    ‖lpMinimumVector hpq a‖ = ‖a‖⁻¹ ∧
    (∀ u : Lp, lpSequenceDualFunctional hpq a u = 1 → ‖a‖⁻¹ ≤ ‖u‖) ∧
    (∀ u : Lp, lpSequenceDualFunctional hpq a u = 1 → ‖u‖ = ‖a‖⁻¹ → u = lpMinimumVector hpq a) := by
  refine ⟨lpMinimumVector_reading hpq a ha,lpMinimumVector_norm hpq a ha,
    fun u hu => lpMinimumVector_lower hpq a ha u hu,?_⟩
  intro u hu hn
  let v := lpMinimumVector hpq a
  have hv : lpSequenceDualFunctional hpq a v = 1 := lpMinimumVector_reading hpq a ha
  have hvn : ‖v‖ = ‖a‖⁻¹ := lpMinimumVector_norm hpq a ha
  change u = v
  by_contra hne
  let m : Lp := ((1/2 : ℝ) : 𝕜) • (u+v)
  have hm : lpSequenceDualFunctional hpq a m = 1 := by
    dsimp [m]
    rw [map_smul,map_add,hu,hv,smul_eq_mul]
    norm_num [RCLike.ofReal_ofNat]
  have hl := lpMinimumVector_lower hpq a ha m hm
  have hs := lpMinimum_midpoint_lt hpq.lt u v hne
  change ‖m‖ ^ p.toReal < _ at hs
  rw [hn,hvn] at hs
  have hle := Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg a)) hl hpq.pos.le
  linarith

end MathLibrary.FunctionalAnalysis

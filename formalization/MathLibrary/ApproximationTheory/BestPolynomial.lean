import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

noncomputable section

open scoped Polynomial BigOperators Topology Matrix
open Polynomial Filter

namespace MathLibrary.ApproximationTheory

/-- The actual degree-constrained space of polynomial restrictions to a closed interval. -/
def poly_space (a b : ℝ) (n : ℕ) : Submodule ℝ C(Set.Icc a b, ℝ) :=
  (degreeLE ℝ n).map (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap

theorem mem_poly_space {a b : ℝ} {n : ℕ} {g : C(Set.Icc a b, ℝ)} :
    g ∈ poly_space a b n ↔ ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.toContinuousMapOn (Set.Icc a b) = g := by
  change (∃ p : ℝ[X], p ∈ degreeLE ℝ n ∧
    p.toContinuousMapOn (Set.Icc a b) = g) ↔ _
  simp only [mem_degreeLE, ← natDegree_le_iff_degree_le]

private theorem finite_poly_space (a b : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (poly_space a b n) := by
  haveI : FiniteDimensional ℝ (degreeLE ℝ n) := by
    rw [degreeLE_eq_span_X_pow]
    exact FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
  unfold poly_space
  infer_instance

/-- Distance to the actual degree-constrained space, a nonempty set. -/
def best_error (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) : ℝ :=
  Metric.infDist f (poly_space a b n : Set C(Set.Icc a b, ℝ))

theorem best_error_glb (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    IsGLB (Set.range fun g : poly_space a b n => ‖f - (g : C(Set.Icc a b, ℝ))‖)
      (best_error a b n f) := by
  unfold best_error
  have h := Metric.isGLB_infDist (x := f) (s := (poly_space a b n : Set _))
    ⟨0,(poly_space a b n).zero_mem⟩
  simpa only [dist_eq_norm, Set.image_eq_range] using h

/-- The zero polynomial is an admissible competitor. -/
theorem best_error_bounds (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    0 ≤ best_error a b n f ∧ best_error a b n f ≤ ‖f‖ := by
  refine ⟨Metric.infDist_nonneg, ?_⟩
  simpa only [best_error, dist_zero_right] using
    (Metric.infDist_le_dist_of_mem (x := f) (poly_space a b n).zero_mem)

/-- Math Workspace anchor: h-6d40e66a81d681bf
A genuine fixed-degree real polynomial attains the infimum and minimizes over all such polynomials. -/
theorem best_polynomial (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ)) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ‖f - p.toContinuousMapOn (Set.Icc a b)‖ = best_error a b n f ∧
      ∀ q : ℝ[X], q.natDegree ≤ n →
        ‖f - p.toContinuousMapOn (Set.Icc a b)‖ ≤ ‖f - q.toContinuousMapOn (Set.Icc a b)‖ := by
  let Y := poly_space a b n
  haveI : FiniteDimensional ℝ Y := finite_poly_space a b n
  let B := Metric.closedBall (0 : Y) (2 * ‖f‖)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hz : (0 : Y) ∈ B := by simp [B]
  let err (g : Y) := ‖f - (g : C(Set.Icc a b, ℝ))‖
  have hcont : Continuous err := (continuous_const.sub continuous_subtype_val).norm
  obtain ⟨g, hgB, hmin⟩ := hB.exists_isMinOn ⟨0,hz⟩ hcont.continuousOn
  have hgz := hmin hz
  change err g ≤ ‖f - (0 : C(Set.Icc a b, ℝ))‖ at hgz
  rw [sub_zero] at hgz
  have hall (u : Y) : err g ≤ err u := by
    by_cases hu : u ∈ B
    · exact hmin hu
    · have hu' : 2 * ‖f‖ < ‖(u : C(Set.Icc a b, ℝ))‖ := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le, Submodule.coe_norm] using hu
      have htri : ‖(u : C(Set.Icc a b, ℝ))‖ ≤ ‖f‖ + err u := by
        calc
          _ = ‖f - (f - (u : C(Set.Icc a b, ℝ)))‖ := by rw [sub_sub_cancel]
          _ ≤ ‖f‖ + ‖f - (u : C(Set.Icc a b, ℝ))‖ := norm_sub_le _ _
      linarith
  have heq : ‖f - (g : C(Set.Icc a b, ℝ))‖ = best_error a b n f := by
    unfold best_error
    refine le_antisymm ?_ ?_
    · apply (Metric.le_infDist ⟨0,Y.zero_mem⟩).mpr
      intro u hu
      simpa only [dist_eq_norm] using hall ⟨u, hu⟩
    · rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem g.property
  obtain ⟨p,hp,hp'⟩ := mem_poly_space.mp g.property
  refine ⟨p,hp,?_,?_⟩
  · simpa only [hp'] using heq
  · intro q hq
    rw [hp']
    exact hall ⟨_, mem_poly_space.mpr ⟨q,hq,rfl⟩⟩

/-- Math Workspace anchor: h-6d40e66a81d681bf
The restricted polynomial subspace is closed. -/
theorem poly_space_closed (a b : ℝ) (n : ℕ) :
    IsClosed (poly_space a b n : Set C(Set.Icc a b, ℝ)) := by
  haveI := finite_poly_space a b n
  exact Submodule.closed_of_finiteDimensional _

/-- Math Workspace anchor: h-6d40e66a81d681bf
For a singleton interval, the zero error condition is exactly the value-matching condition. -/
theorem best_singleton (a : ℝ) (n : ℕ) (f : C(Set.Icc a a, ℝ)) :
    best_error a a n f = 0 ∧
      ∀ p : ℝ[X], p.natDegree ≤ n →
        (‖f - p.toContinuousMapOn (Set.Icc a a)‖ = best_error a a n f ↔
          p.eval a = f ⟨a, le_rfl, le_rfl⟩) := by
  let x₀ : Set.Icc a a := ⟨a, le_rfl, le_rfl⟩
  have hs (x : Set.Icc a a) : x = x₀ := Subtype.ext (le_antisymm x.2.2 x.2.1)
  have hc : (Polynomial.C (f x₀)).toContinuousMapOn (Set.Icc a a) = f := by
    ext x
    rw [hs x]
    simp [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
  have hz : best_error a a n f = 0 :=
    Metric.infDist_zero_of_mem (mem_poly_space.mpr ⟨Polynomial.C (f x₀), by simp, hc⟩)
  refine ⟨hz, ?_⟩
  intro p _
  rw [hz, norm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    symm
    exact congrArg (fun g : C(Set.Icc a a, ℝ) => g x₀) h
  · intro h
    ext x
    rw [hs x]
    exact h.symm

private theorem constant_eval (a b c : ℝ) :
    (Polynomial.C c).toContinuousMapOn (Set.Icc a b) = ContinuousMap.const (Set.Icc a b) c := by
  ext x
  simp

private theorem constant_error_formula {a b : ℝ} (f : C(Set.Icc a b, ℝ))
    (lo hi : Set.Icc a b) (hlo : ∀ x, f lo ≤ f x) (hhi : ∀ x, f x ≤ f hi) (c : ℝ) :
    ‖f - ContinuousMap.const (Set.Icc a b) c‖ = max (f hi - c) (c - f lo) := by
  letI : Nonempty (Set.Icc a b) := ⟨lo⟩
  apply le_antisymm
  · apply (ContinuousMap.norm_le_of_nonempty _).mpr
    intro x
    rw [ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hlo x, le_max_right (f hi - c) (c - f lo)],
      (sub_le_sub_right (hhi x) c).trans (le_max_left _ _)⟩
  · have hi' := (f - ContinuousMap.const (Set.Icc a b) c).norm_coe_le_norm hi
    have lo' := (f - ContinuousMap.const (Set.Icc a b) c).norm_coe_le_norm lo
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs] at hi' lo'
    exact max_le (le_trans (le_abs_self _) hi') (by linarith [neg_le_abs (f lo - c)])

/-- Math Workspace anchor: h-99ef5c79c1fafd55
Actual extremizers of a continuous function determine the norm against every constant,
the minimum degree-zero error, and the unique minimizing constant. -/
theorem best_constant_exact {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    ∃ lo hi : Set.Icc a b, (∀ x, f lo ≤ f x ∧ f x ≤ f hi) ∧
      best_error a b 0 f = (f hi - f lo) / 2 ∧
      ∀ c : ℝ, ‖f - ContinuousMap.const (Set.Icc a b) c‖ = max (f hi - c) (c - f lo) ∧
        (‖f - ContinuousMap.const (Set.Icc a b) c‖ = best_error a b 0 f ↔
          c = (f lo + f hi) / 2) := by
  let x₀ : Set.Icc a b := ⟨a, le_rfl, hab.le⟩
  obtain ⟨lo, _, hlo⟩ := isCompact_univ.exists_isMinOn ⟨x₀, Set.mem_univ x₀⟩ (map_continuous f).continuousOn
  obtain ⟨hi, _, hhi⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, Set.mem_univ x₀⟩ (map_continuous f).continuousOn
  have hl (x : Set.Icc a b) : f lo ≤ f x := hlo (Set.mem_univ x)
  have hh (x : Set.Icc a b) : f x ≤ f hi := hhi (Set.mem_univ x)
  have hform (c : ℝ) := constant_error_formula f lo hi hl hh c
  have hmean : ‖f - ContinuousMap.const (Set.Icc a b) ((f lo + f hi)/2)‖ =
      (f hi - f lo)/2 := by
    rw [hform, show f hi - (f lo + f hi) / 2 = (f hi - f lo) / 2 by ring,
      show (f lo + f hi) / 2 - f lo = (f hi - f lo) / 2 by ring, max_self]
  obtain ⟨p,hp,heq,hopt⟩ := best_polynomial a b 0 f
  have hp' : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hp
  have h₁ := hopt (Polynomial.C ((f lo+f hi)/2)) (by simp)
  rw [constant_eval, hmean, heq] at h₁
  have h₂ : (f hi - f lo)/2 ≤ best_error a b 0 f := by
    rw [← heq, hp', constant_eval, hform]
    linarith [le_max_left (f hi - p.coeff 0) (p.coeff 0 - f lo),
      le_max_right (f hi - p.coeff 0) (p.coeff 0 - f lo)]
  have hE := le_antisymm h₁ h₂
  refine ⟨lo, hi, fun x => ⟨hl x, hh x⟩, hE, fun c => ⟨hform c, ?_⟩⟩
  rw [hform, hE]
  constructor
  · intro h
    have hL := le_max_left (f hi - c) (c - f lo)
    have hR := le_max_right (f hi - c) (c - f lo)
    linarith
  · intro h
    rw [h, show f hi - (f lo + f hi) / 2 = (f hi - f lo)/2 by ring,
      show (f lo + f hi)/2 - f lo = (f hi-f lo)/2 by ring, max_self]

/-- The finite maximum of real coordinates' absolute values. -/
def max_abs {n : ℕ} (v : Fin (n+1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|)

private theorem max_abs_le {n : ℕ} (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    |v i| ≤ max_abs v :=
  Finset.le_sup' (fun i => |v i|) (Finset.mem_univ i)

/-- The maximum absolute row sum of the actual inverse of the Vandermonde matrix. -/
def inverse_row_bound {n : ℕ} (x : Fin (n+1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun j => ∑ i : Fin (n+1), |(Matrix.vandermonde x)⁻¹ j i|)

/-- Math Workspace anchor: h-1d771cdee6f6df3a
The actual Vandermonde inverse yields the textbook's two coefficient estimates. -/
theorem fixed_node_coefficient_bound {a b : ℝ} {n : ℕ}
    (x : Fin (n+1) → Set.Icc a b) (hx : Function.Injective x) (p : ℝ[X])
    (hp : p.natDegree ≤ n) :
    let z : Fin (n+1) → ℝ := fun i => x i
    let V := Matrix.vandermonde z
    let c : Fin (n+1) → ℝ := fun j => p.coeff j
    let v : Fin (n+1) → ℝ := fun i => p.eval (z i)
    IsUnit V.det ∧ V⁻¹ * V = 1 ∧ V * V⁻¹ = 1 ∧
      V *ᵥ c = v ∧ max_abs c ≤ inverse_row_bound z * max_abs v ∧
      inverse_row_bound z * max_abs v ≤ inverse_row_bound z * ‖p.toContinuousMapOn (Set.Icc a b)‖ := by
  dsimp only
  let z : Fin (n+1) → ℝ := fun i => x i
  let V := Matrix.vandermonde z
  let c : Fin (n+1) → ℝ := fun j => p.coeff j
  let v : Fin (n+1) → ℝ := fun i => p.eval (z i)
  have hinj : Function.Injective z := fun _ _ h => hx (Subtype.ext h)
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  have hinv := Matrix.nonsing_inv_mul V hunit
  have hcoef : p ∈ degreeLT ℝ (n+1) := by
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]
    exact hp
  have hv : V *ᵥ c = v := by
    funext i
    change ∑ j : Fin (n+1), (z i) ^ (j : ℕ) * p.coeff j = p.eval (z i)
    rw [eval_eq_sum_degreeLTEquiv hcoef]
    simp only [degreeLTEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk]
    apply Finset.sum_congr rfl
    intro j _
    change z i ^ (j : ℕ) * p.coeff j = p.coeff j * z i ^ (j : ℕ)
    ring
  have hc : V⁻¹ *ᵥ v = c := by rw [← hv, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hrow (j : Fin (n+1)) :
      (∑ i : Fin (n+1), |V⁻¹ j i|) ≤ inverse_row_bound z :=
    Finset.le_sup' (fun j => ∑ i : Fin (n+1), |V⁻¹ j i|) (Finset.mem_univ j)
  have hnK : 0 ≤ inverse_row_bound z :=
    (Finset.sum_nonneg fun i _ => abs_nonneg (V⁻¹ 0 i)).trans (hrow 0)
  have hnV : 0 ≤ max_abs v := (abs_nonneg (v 0)).trans (max_abs_le v 0)
  have hpoint (j : Fin (n+1)) : |c j| ≤ inverse_row_bound z * max_abs v := by
    rw [← hc]
    change |∑ i : Fin (n+1), V⁻¹ j i * v i| ≤ _
    calc
      _ ≤ ∑ i : Fin (n+1), |V⁻¹ j i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n+1), |V⁻¹ j i| * max_abs v := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (max_abs_le v i) (abs_nonneg _)
      _ = (∑ i : Fin (n+1), |V⁻¹ j i|) * max_abs v := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow j) hnV
  have hmax : max_abs v ≤ ‖p.toContinuousMapOn (Set.Icc a b)‖ := by
    unfold max_abs
    apply Finset.sup'_le
    intro i _
    simpa [v,z,Real.norm_eq_abs] using (p.toContinuousMapOn (Set.Icc a b)).norm_coe_le_norm (x i)
  refine ⟨hunit, hinv, Matrix.mul_nonsing_inv V hunit, hv, ?_, mul_le_mul_of_nonneg_left hmax hnK⟩
  exact Finset.sup'_le _ _ fun j _ => hpoint j

/-- Math Workspace anchor: h-22d21ad958a0204d
The optimal error is 1-Lipschitz in the target and invariant under translation
by a polynomial from the candidate subspace. -/
theorem best_error_stability (a b : ℝ) (n : ℕ) (f g : C(Set.Icc a b, ℝ)) :
    |best_error a b n f - best_error a b n g| ≤ ‖f - g‖ ∧
      ∀ q ∈ poly_space a b n, best_error a b n (f+q) = best_error a b n f := by
  let Y := poly_space a b n
  constructor
  · unfold best_error
    have h₁ := Metric.infDist_le_infDist_add_dist (x:=f) (y:=g) (s := (Y : Set _))
    have h₂ := Metric.infDist_le_infDist_add_dist (x:=g) (y:=f) (s := (Y : Set _))
    rw [dist_eq_norm] at h₁ h₂
    rw [norm_sub_rev g f] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro q hq
    unfold best_error
    apply le_antisymm
    · apply (Metric.le_infDist ⟨0,Y.zero_mem⟩).mpr
      intro u hu
      have h := Metric.infDist_le_dist_of_mem (x := f+q) (Y.add_mem hu hq)
      simpa [dist_eq_norm, add_sub_add_right_eq_sub] using h
    · apply (Metric.le_infDist ⟨0,Y.zero_mem⟩).mpr
      intro u hu
      have h := Metric.infDist_le_dist_of_mem (x := f) (Y.sub_mem hu hq)
      simpa [dist_eq_norm, sub_sub_eq_add_sub] using h


/-- Math Workspace anchor: h-6d40e66a81d681bf
The errors decrease to zero when the degree restriction increases. -/
theorem best_error_tendsto (a b : ℝ) (f : C(Set.Icc a b, ℝ)) :
    (∀ n m : ℕ, n ≤ m → best_error a b m f ≤ best_error a b n f) ∧
      Tendsto (fun n => best_error a b n f) atTop (𝓝 0) := by
  constructor
  · intro n m hnm
    apply Metric.infDist_le_infDist_of_subset _ ⟨0,(poly_space a b n).zero_mem⟩
    intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_poly_space.mp hg
    exact mem_poly_space.mpr ⟨p,hp.trans hnm,rfl⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap a b f ε hε
    filter_upwards [eventually_ge_atTop p.natDegree] with n hn
    have hmem : p.toContinuousMapOn (Set.Icc a b) ∈ poly_space a b n :=
      mem_poly_space.mpr ⟨p,hn,rfl⟩
    have hle : best_error a b n f ≤ ‖f-p.toContinuousMapOn (Set.Icc a b)‖ := by
      simpa only [best_error, dist_eq_norm] using
        (Metric.infDist_le_dist_of_mem (x := f) (s := (poly_space a b n : Set C(Set.Icc a b, ℝ))) hmem)
    have hnon : 0 ≤ best_error a b n f := Metric.infDist_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
    rw [norm_sub_rev] at hle
    exact hle.trans_lt hp

/-- The actual quadratic continuous map used in the textbook example. -/
def quadratic_example : C(Set.Icc (0 : ℝ) 3, ℝ) :=
  ⟨fun x => (x : ℝ)^2 - 2*(x : ℝ),
    continuous_subtype_val.pow 2 |>.sub (continuous_const.mul continuous_subtype_val)⟩

/-- Math Workspace anchor: h-ebab24f3a442e76a
The concrete quadratic best-constant example, including the two attained extremes and the
failure of averaging only the endpoint values. -/
theorem quadratic_example_best :
    let x₁ : Set.Icc (0:ℝ) 3 := ⟨1, by norm_num, by norm_num⟩
    let x₃ : Set.Icc (0:ℝ) 3 := ⟨3, by norm_num, le_rfl⟩
    let x₀ : Set.Icc (0:ℝ) 3 := ⟨0, le_rfl, by norm_num⟩
    (∀ x, -1 ≤ quadratic_example x ∧ quadratic_example x ≤ 3) ∧
      quadratic_example x₁ = -1 ∧ quadratic_example x₃ = 3 ∧
      best_error 0 3 0 quadratic_example = 2 ∧
      (∀ c : ℝ, ‖quadratic_example-ContinuousMap.const _ c‖ = 2 ↔ c = 1) ∧
      quadratic_example x₁ - 1 = -2 ∧ quadratic_example x₃ - 1 = 2 ∧
      (quadratic_example x₀ + quadratic_example x₃)/2 = 3/2 ∧
      |quadratic_example x₁ - 3/2| = 5/2 := by
  let x₁ : Set.Icc (0:ℝ) 3 := ⟨1, by norm_num, by norm_num⟩
  let x₃ : Set.Icc (0:ℝ) 3 := ⟨3, by norm_num, le_rfl⟩
  let x₀ : Set.Icc (0:ℝ) 3 := ⟨0, le_rfl, by norm_num⟩
  have hf (x : Set.Icc (0:ℝ) 3) : -1 ≤ quadratic_example x ∧ quadratic_example x ≤ 3 := by
    change -1 ≤ (x : ℝ)^2-2*(x : ℝ) ∧ (x : ℝ)^2-2*(x : ℝ) ≤ 3
    constructor
    · nlinarith [sq_nonneg ((x : ℝ)-1)]
    · nlinarith [x.2.1, x.2.2, mul_nonneg (show 0 ≤ (x : ℝ)+1 by linarith [x.2.1])
        (show 0 ≤ 3-(x : ℝ) by linarith [x.2.2])]
  have h1 : quadratic_example x₁ = -1 := by norm_num [quadratic_example,x₁]
  have h3 : quadratic_example x₃ = 3 := by norm_num [quadratic_example,x₃]
  have h0 : quadratic_example x₀ = 0 := by norm_num [quadratic_example,x₀]
  obtain ⟨lo,hi,hbounds,hE,hopt⟩ := best_constant_exact (by norm_num : (0:ℝ)<3) quadratic_example
  have hLo : quadratic_example lo = -1 := by
    have h := (hbounds x₁).1
    rw [h1] at h
    exact le_antisymm h (hf lo).1
  have hHi : quadratic_example hi = 3 := by
    have h := (hbounds x₃).2
    rw [h3] at h
    exact le_antisymm (hf hi).2 h
  rw [hLo,hHi] at hE hopt
  norm_num at hE
  change (∀ x, -1 ≤ quadratic_example x ∧ quadratic_example x ≤ 3) ∧
      quadratic_example x₁ = -1 ∧ quadratic_example x₃ = 3 ∧
      best_error 0 3 0 quadratic_example = 2 ∧
      (∀ c : ℝ, ‖quadratic_example - ContinuousMap.const _ c‖ = 2 ↔ c = 1) ∧
      quadratic_example x₁ - 1 = -2 ∧ quadratic_example x₃ - 1 = 2 ∧
      (quadratic_example x₀ + quadratic_example x₃)/2 = 3/2 ∧
      |quadratic_example x₁ - 3/2| = 5/2
  refine ⟨hf,h1,h3,hE,?_,by norm_num [h1],by norm_num [h3],by norm_num [h0,h3],by norm_num [h1]⟩
  intro c
  have hc := (hopt c).2
  norm_num [hE] at hc
  exact hc

end MathLibrary.ApproximationTheory

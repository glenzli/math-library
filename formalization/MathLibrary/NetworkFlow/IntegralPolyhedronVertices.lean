import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Matrix Module
open scoped Topology

namespace MathLibrary.NetworkFlow.InequalityPolyhedron

variable {R C : Type*} [Fintype R] [Fintype C]

/-- The actual real solution set of A x ≤ b for an integer matrix and integer right-hand side.

Math Workspace anchor: h-9040b1a239162e2d -/
def feasibleSet (A : Matrix R C ℤ) (b : R → ℤ) : Set (C → ℝ) :=
  {x | ∀ i, (A.map (Int.castRingHom ℝ)).mulVec x i ≤ (b i : ℝ)}

/-- Every direction annihilated by every tight row at an extreme point is zero.

Math Workspace anchor: h-9040b1a239162e2d -/
theorem tight_direction_eq_zero (A : Matrix R C ℤ) (b : R → ℤ) {x d : C → ℝ}
    (hx : x ∈ (feasibleSet A b).extremePoints ℝ)
    (hd : ∀ i, (A.map (Int.castRingHom ℝ)).mulVec x i = (b i : ℝ) →
      (A.map (Int.castRingHom ℝ)).mulVec d i = 0) : d = 0 := by
  let B := A.map (Int.castRingHom ℝ)
  have hxle (i : R) : B.mulVec x i ≤ (b i : ℝ) := hx.1 i
  have hnear (i : R) : ∀ᶠ t : ℝ in 𝓝 0, B.mulVec (x + t • d) i ≤ (b i : ℝ) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le (hxle i) with hi | hi
    · have hzero : B.mulVec d i = 0 := hd i hi
      rw [hzero]
      exact Filter.Eventually.of_forall fun _ => by simpa using hxle i
    · have hc : ContinuousAt (fun t : ℝ => B.mulVec x i + t * B.mulVec d i) 0 := by fun_prop
      have hlt : (fun t : ℝ => B.mulVec x i + t * B.mulVec d i) 0 < (b i : ℝ) := by
        simpa using hi
      have hn : ∀ᶠ t : ℝ in 𝓝 0, B.mulVec x i + t * B.mulVec d i < (b i : ℝ) :=
        hc (Iio_mem_nhds hlt)
      exact hn.mono fun _ ht => ht.le
  have hnearAll : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ feasibleSet A b :=
    Filter.eventually_all.mpr hnear
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnearAll
  let t : ℝ := ε / 2
  have hpos : 0 < t := half_pos hε
  have hsmall : t < ε := half_lt_self hε
  have hplus : x + t • d ∈ feasibleSet A b := hball (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hpos] using hsmall)
  have hminus : x - t • d ∈ feasibleSet A b := by
    have h := hball (show -t ∈ Metric.ball (0 : ℝ) ε by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hpos] using hsmall)
    simpa [neg_smul, sub_eq_add_neg] using h
  letI := invertibleOfNonzero (show (2 : ℝ) ≠ 0 by norm_num)
  have heq : x + t • d = x := (mem_extremePoints_iff_left.mp hx).2
    (x + t • d) hplus (x - t • d) hminus (mem_openSegment_add_sub x (t • d))
  funext j
  have hj := congrFun heq j
  change x j + t * d j = x j at hj
  exact (mul_eq_zero.mp (by linarith : t * d j = 0)).resolve_left hpos.ne'

private theorem square_solution_integral [DecidableEq C] (D : Matrix C C ℤ)
    (rhs : C → ℤ) (x : C → ℝ)
    (hunit : D.det * D.det = 1)
    (hsys : (D.map (Int.castRingHom ℝ)).mulVec x = fun i => (rhs i : ℝ)) :
    ∃ z : C → ℤ, ∀ j, (z j : ℝ) = x j := by
  let B := D.map (Int.castRingHom ℝ)
  let w := D.adjugate.mulVec rhs
  have hmap :
      B.adjugate.mulVec (fun i => (rhs i : ℝ)) = fun j => (w j : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix D).adjugate.mulVec (fun i => (rhs i : ℝ)) = _
    rw [← RingHom.map_adjugate]
    funext i
    change (∑ j, (Int.castRingHom ℝ) (D.adjugate i j) * (Int.castRingHom ℝ) (rhs j)) =
      (Int.castRingHom ℝ) (∑ j, D.adjugate i j * rhs j)
    simp only [map_sum, map_mul]
  have hscaled : B.det • x = fun j => (w j : ℝ) := calc
    B.det • x = (B.det • (1 : Matrix C C ℝ)).mulVec x := by
      rw [smul_mulVec, one_mulVec]
    _ = (B.adjugate * B).mulVec x := by rw [adjugate_mul]
    _ = B.adjugate.mulVec (B.mulVec x) := by rw [mulVec_mulVec]
    _ = fun j => (w j : ℝ) := by rw [hsys, hmap]
  have hdet : B.det = (D.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) D).symm
  have hnorm : (D.det : ℝ) * (D.det : ℝ) = 1 := by exact_mod_cast hunit
  refine ⟨fun j => D.det * w j, fun j => ?_⟩
  have hj : B.det * x j = (w j : ℝ) := congrFun hscaled j
  rw [hdet] at hj
  rw [Int.cast_mul, ← hj, ← mul_assoc, hnorm, one_mul]

/-- All extreme points of a finite real inequality system with TU integer coefficients and
integer right-hand side have integer coordinates.

Math Workspace anchor: h-9040b1a239162e2d -/
theorem extreme_point_integral (A : Matrix R C ℤ) (b : R → ℤ)
    (hA : A.IsTotallyUnimodular) {x : C → ℝ}
    (hx : x ∈ (feasibleSet A b).extremePoints ℝ) :
    ∃ z : C → ℤ, ∀ j, (z j : ℝ) = x j := by
  classical
  let B := A.map (Int.castRingHom ℝ)
  let T := {i : R // B.mulVec x i = (b i : ℝ)}
  let active : Matrix T C ℝ := B.submatrix Subtype.val id
  have hker : LinearMap.ker active.mulVecLin = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun d hd => ?_
    refine tight_direction_eq_zero A b hx (d := d) fun i hi => ?_
    have hzero : active.mulVec d = 0 := hd
    exact congrFun hzero (⟨i, hi⟩ : T)
  have hdim : finrank ℝ (Submodule.span ℝ (Set.range active.row)) = Fintype.card C := by
    rw [← Matrix.rank_eq_finrank_span_row]
    have h := LinearMap.finrank_range_add_finrank_ker active.mulVecLin
    rw [hker, finrank_bot, add_zero] at h
    simpa [Matrix.rank] using h
  obtain ⟨v, hfrom, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range active.row)
  choose a ha using hfrom
  let indices := (Fintype.equivFin C).trans (finCongr hdim.symm)
  let selectRow : C → R := fun j => (a (indices j)).val
  let D : Matrix C C ℤ := A.submatrix selectRow id
  have hrows : (D.map (Int.castRingHom ℝ)).row = v ∘ indices := by
    funext i
    exact ha (indices i)
  have hdetReal : (D.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have hli' : LinearIndependent ℝ (D.map (Int.castRingHom ℝ)).row :=
      hrows ▸ hli.comp _ indices.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hli')).ne_zero
  have hdet : D.det ≠ 0 := by
    intro h0
    apply hdetReal
    change ((Int.castRingHom ℝ).mapMatrix D).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff_fintype A).mp hA C selectRow id
  change (s : ℤ) = D.det at hs
  have hunit : D.det * D.det = 1 := by
    have hs0 : (s : ℤ) ≠ 0 := hs ▸ hdet
    rw [← hs]
    cases s <;> (try norm_num at hs0) <;> norm_num
  have hsys : (D.map (Int.castRingHom ℝ)).mulVec x = fun i => (b (selectRow i) : ℝ) := by
    funext i
    exact (a (indices i)).property
  exact square_solution_integral D (b ∘ selectRow) x hunit hsys

end MathLibrary.NetworkFlow.InequalityPolyhedron

import MathLibrary.NetworkFlow.PfaffianVertexReversal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open SimpleGraph Matrix

namespace MathLibrary.NetworkFlow.DimerMarginals

open OrientedPfaffian

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
private theorem incident_matching_edge (M : PerfectMatchings G) (v : V) :
    ∃! e : Sym2 V, e ∈ M.val.edgeSet ∧ v ∈ e := by
  obtain ⟨u, hu, hOnly⟩ := M.property.1 (M.property.2 v)
  refine ⟨s(v, u), ⟨M.val.mem_edgeSet.mpr hu, by simp⟩, ?_⟩
  intro e he
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
  rw [hOnly w (M.val.mem_edgeSet.mp he.1)]

private noncomputable abbrev MatchedEdges (M : PerfectMatchings G) := ↥(M.val.edgeSet.toFinset)

private noncomputable def endpoint (M : PerfectMatchings G) (x : MatchedEdges M × Bool) : V :=
  if x.2 then x.1.val.out.2 else x.1.val.out.1

private theorem endpoint_mem (M : PerfectMatchings G) (x : MatchedEdges M × Bool) :
    endpoint M x ∈ x.1.val := by
  rcases x with ⟨e, b⟩
  cases b
  · exact Sym2.out_fst_mem _
  · exact Sym2.out_snd_mem _

private noncomputable def endpointEquiv (M : PerfectMatchings G) :
    MatchedEdges M × Bool ≃ V := by
  apply Equiv.ofBijective (endpoint M)
  constructor
  · intro x y hxy
    obtain ⟨e, he, hOnly⟩ := incident_matching_edge M (endpoint M x)
    have hx := hOnly x.1.val ⟨Set.mem_toFinset.mp x.1.property, endpoint_mem M x⟩
    have hyMem : endpoint M x ∈ y.1.val := by rw [hxy]; exact endpoint_mem M y
    have hy := hOnly y.1.val ⟨Set.mem_toFinset.mp y.1.property, hyMem⟩
    have hPair : x.1 = y.1 := Subtype.ext (hx.trans hy.symm)
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    change a = c at hPair
    subst c
    have hOut : s(a.val.out.1, a.val.out.2) = a.val := a.val.out_eq
    have hEdge : s(a.val.out.1, a.val.out.2) ∈ M.val.edgeSet := by
      rw [hOut]
      exact Set.mem_toFinset.mp a.property
    have hNe : a.val.out.1 ≠ a.val.out.2 := (M.val.adj_sub (M.val.mem_edgeSet.mp hEdge)).ne
    cases b <;> cases d
    · rfl
    · exact (hNe hxy).elim
    · exact (hNe hxy.symm).elim
    · rfl
  · intro v
    obtain ⟨e, he, _⟩ := incident_matching_edge M v
    let a : MatchedEdges M := ⟨e, Set.mem_toFinset.mpr he.1⟩
    have hOut : s(e.out.1, e.out.2) = e := e.out_eq
    have hMem : v ∈ s(e.out.1, e.out.2) := by rw [hOut]; exact he.2
    rcases Sym2.mem_iff.mp hMem with h | h
    · exact ⟨(a, false), h.symm⟩
    · exact ⟨(a, true), h.symm⟩

private theorem vertex_factors (M : PerfectMatchings G) (d : V → ℝ) :
    ∏ e ∈ M.val.edgeSet.toFinset, (d e.out.1 * d e.out.2) = ∏ v, d v := by
  calc
    _ = ∏ e : MatchedEdges M, d e.val.out.1 * d e.val.out.2 :=
      (Finset.prod_coe_sort M.val.edgeSet.toFinset (fun e : Sym2 V => d e.out.1 * d e.out.2)).symm
    _ = ∏ x : MatchedEdges M × Bool, d (endpoint M x) := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro e _
      simp [endpoint, mul_comm]
    _ = _ := (endpointEquiv M).prod_comp d

/-- Each matching's weight is the product over its actual unordered edges. -/
noncomputable def matchingWeight (w : Sym2 V → ℝ) (M : PerfectMatchings G) : ℝ :=
  ∏ e ∈ M.val.edgeSet.toFinset, w e

/-- The sum of the weights of all perfect matchings of a finite graph. -/
noncomputable def partition (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ := by
  letI : Fintype (PerfectMatchings G) := Fintype.ofFinite _
  exact ∑ M : PerfectMatchings G, matchingWeight w M

theorem partition_pos (w : Sym2 V → ℝ) (hM : Nonempty (PerfectMatchings G))
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) : 0 < partition G w := by
  letI : Fintype (PerfectMatchings G) := Fintype.ofFinite _
  letI : Nonempty (PerfectMatchings G) := hM
  unfold partition
  exact Finset.sum_pos (fun M _ => Finset.prod_pos (fun e he => hw e (M.val.edgeSet_subset (Set.mem_toFinset.mp he))))
    Finset.univ_nonempty

/-- Expectation under the normalized matching weights when the partition sum is positive. -/
noncomputable def expectation (w : Sym2 V → ℝ) (X : PerfectMatchings G → ℝ) : ℝ := by
  letI : Fintype (PerfectMatchings G) := Fintype.ofFinite _
  exact (∑ M : PerfectMatchings G, matchingWeight w M * X M) / partition G w

noncomputable def indicator (M : PerfectMatchings G) (e : Sym2 V) : ℝ :=
  if e ∈ M.val.edgeSet then 1 else 0

noncomputable def marginal (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  expectation w (fun M : PerfectMatchings G => indicator M e)

noncomputable def covariance (w : Sym2 V → ℝ) (X Y : PerfectMatchings G → ℝ) : ℝ :=
  expectation w (fun M => X M * Y M) - expectation w X * expectation w Y

/-- Scale each edge weight by the factors of both its endpoints. -/
noncomputable def scaleWeights (d : V → ℝ) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  (d e.out.1 * d e.out.2) * w e

theorem matchingWeight_scale (d : V → ℝ) (w : Sym2 V → ℝ) (M : PerfectMatchings G) :
    matchingWeight (scaleWeights d w) M = (∏ v, d v) * matchingWeight w M := by
  simp only [matchingWeight, scaleWeights]
  rw [Finset.prod_mul_distrib, vertex_factors]

theorem partition_scale (d : V → ℝ) (w : Sym2 V → ℝ) :
    partition G (scaleWeights d w) = (∏ v, d v) * partition G w := by
  simp only [partition, matchingWeight_scale, Finset.mul_sum]

theorem expectation_scale (d : V → ℝ) (hd : ∀ v, 0 < d v) (w : Sym2 V → ℝ) (X : PerfectMatchings G → ℝ) :
    expectation (scaleWeights d w) X = expectation w X := by
  letI : Fintype (PerfectMatchings G) := Fintype.ofFinite _
  let c := ∏ v, d v
  have hc : c ≠ 0 := ne_of_gt (Finset.prod_pos (fun v _ => hd v))
  have hNum : (∑ M : PerfectMatchings G, matchingWeight (scaleWeights d w) M * X M) =
      c * ∑ M : PerfectMatchings G, matchingWeight w M * X M := by
    simp only [matchingWeight_scale, Finset.mul_sum, mul_assoc, c]
  unfold expectation
  rw [hNum, partition_scale]
  exact mul_div_mul_left _ _ hc

/-- Vertex scaling leaves every marginal probability unchanged.

Math Workspace anchor: h-c64c29ec316a2848 -/
theorem marginal_scale (d : V → ℝ) (hd : ∀ v, 0 < d v) (w : Sym2 V → ℝ) (e : Sym2 V) :
    marginal G (scaleWeights d w) e = marginal G w e := expectation_scale d hd w _

/-- The same vertex factors act by a diagonal congruence on the signed matrix. -/
noncomputable def scaleMatrix (d : V → ℝ) (K : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal d * K * Matrix.diagonal d

theorem inverse_scaleMatrix (d : V → ℝ) (hd : ∀ v, 0 < d v) (K : Matrix V V ℝ) :
    (scaleMatrix d K)⁻¹ =
      Matrix.diagonal (fun v => (d v)⁻¹) * K⁻¹ * Matrix.diagonal (fun v => (d v)⁻¹) := by
  have hInv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun v => (d v)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [inv_mul_cancel₀ (ne_of_gt (hd i))]
    · simp [h, Matrix.one_apply_ne h]
  simp only [scaleMatrix, Matrix.mul_inv_rev, hInv, Matrix.mul_assoc]

theorem matrix_marginal_scale (d : V → ℝ) (hd : ∀ v, 0 < d v) (K : Matrix V V ℝ) (a b : V) :
    scaleMatrix d K a b * (scaleMatrix d K)⁻¹ b a = K a b * K⁻¹ b a := by
  rw [inverse_scaleMatrix d hd]
  simp only [scaleMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  calc
    _ = (d a * (d a)⁻¹) * (d b * (d b)⁻¹) * (K a b * K⁻¹ b a) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (ne_of_gt (hd a)), mul_inv_cancel₀ (ne_of_gt (hd b)), one_mul, one_mul]

/-- The diagonal entry of the matrix-inverse product sums the incidence marginals to one.

Math Workspace anchor: h-4c6bf46bd6038cf2 -/
theorem matrix_incident_sum (K : Matrix V V ℝ) (hK : IsUnit K.det)
    (hSupport : ∀ i j, ¬ G.Adj i j → K i j = 0) (v : V) :
    ∑ u ∈ (Finset.univ.filter (G.Adj v)), K v u * K⁻¹ u v = 1 := by
  calc
    _ = ∑ u, K v u * K⁻¹ u v := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro u _ hu
      have hn : ¬ G.Adj v u := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hSupport v u hn, zero_mul]
    _ = (K * K⁻¹) v v := rfl
    _ = 1 := by rw [Matrix.mul_nonsing_inv K hK, Matrix.one_apply_eq]

theorem matching_incident_sum (M : PerfectMatchings G) (v : V) :
    ∑ e ∈ (G.incidenceSet v).toFinset, indicator M e = 1 := by
  obtain ⟨e, he, hOnly⟩ := incident_matching_edge M v
  have heG : e ∈ G.incidenceSet v := ⟨M.val.edgeSet_subset he.1, he.2⟩
  rw [Finset.sum_eq_single_of_mem e (Set.mem_toFinset.mpr heG)]
  · simp [indicator, he.1]
  · intro f hf hne
    have hfV := (Set.mem_toFinset.mp hf).2
    have hfM : f ∉ M.val.edgeSet := fun h => hne (hOnly f ⟨h, hfV⟩)
    simp [indicator, hfM]

private theorem expectation_sum {L : Type*} (s : Finset L) (w : Sym2 V → ℝ)
    (X : L → PerfectMatchings G → ℝ) :
    expectation w (fun M => ∑ i ∈ s, X i M) = ∑ i ∈ s, expectation w (X i) := by
  simp only [expectation, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem expectation_one (w : Sym2 V → ℝ) (hZ : partition G w ≠ 0) :
    expectation w (fun _ : PerfectMatchings G => 1) = 1 := by
  simp only [expectation, mul_one]
  change partition G w / partition G w = 1
  exact div_self hZ

/-- The incidence covariances sum to zero for any fixed edge, including one in the incidence set. -/
theorem incident_covariance_sum (w : Sym2 V → ℝ) (hZ : partition G w ≠ 0) (v : V) (f : Sym2 V) :
    ∑ e ∈ (G.incidenceSet v).toFinset,
      covariance (G := G) w (fun M => indicator M e) (fun M => indicator M f) = 0 := by
  let s := (G.incidenceSet v).toFinset
  let X (e : Sym2 V) (M : PerfectMatchings G) := indicator M e
  let Y (M : PerfectMatchings G) := indicator M f
  change ∑ e ∈ s, covariance w (X e) Y = 0
  calc
    _ = expectation w (fun M => (∑ e ∈ s, X e M) * Y M) -
        expectation w (fun M => ∑ e ∈ s, X e M) * expectation w Y := by
      simp only [covariance, Finset.sum_sub_distrib, Finset.sum_mul, expectation_sum]
    _ = 0 := by
      have h (M : PerfectMatchings G) : ∑ e ∈ s, X e M = 1 := matching_incident_sum M v
      simp only [h, one_mul, expectation_one w hZ, sub_self]

theorem incident_covariance_with_variance (w : Sym2 V → ℝ) (hZ : partition G w ≠ 0) (v : V) {f : Sym2 V}
    (hf : f ∈ G.incidenceSet v) :
    (∑ e ∈ (G.incidenceSet v).toFinset.erase f,
      covariance (G := G) w (fun M => indicator M e) (fun M => indicator M f)) +
      covariance (G := G) w (fun M => indicator M f) (fun M => indicator M f) = 0 := by
  rw [Finset.sum_erase_add _ _ (Set.mem_toFinset.mpr hf)]
  exact incident_covariance_sum w hZ v f

end MathLibrary.NetworkFlow.DimerMarginals

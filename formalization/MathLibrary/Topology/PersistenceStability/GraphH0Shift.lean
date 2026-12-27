import MathLibrary.Topology.PersistenceStability.FixedBoundary
import MathLibrary.Topology.PersistenceStability.UniformIntervalShift
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Sum

/-!
# Ordinary zero-dimensional barcodes of finite connected graphs

The chain model has one column for each vertex and each simple edge.
An edge has the ordinary oriented boundary given by the difference of
its two vertex coordinates.
-/

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory Matrix

namespace MathLibrary.Topology.Persistence.Stability.ConnectedGraphH0

open MathLibrary.Topology.Persistence
open MathLibrary.Topology.Persistence.BoundaryIntervals
open MathLibrary.Topology.RipsStages
open MathLibrary.Topology.PersistenceStability

universe u v

variable {V : Type u} [Fintype V] [LinearOrder V]

noncomputable section

/-- A simple edge has a unique orientation from the smaller vertex to the larger. -/
abbrev GraphEdge (G : SimpleGraph V) := {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}

instance (G : SimpleGraph V) : Fintype (GraphEdge G) :=
  Fintype.ofFinite _

/-- The cells of the ordinary vertex and edge chain groups. -/
abbrev GraphCell (G : SimpleGraph V) := V ⊕ GraphEdge G

variable (G : SimpleGraph V) (F : Type v) [Field F]

def graph_degree : GraphCell G → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The signed incidence matrix placed in the combined vertex and edge coordinates.

Math Workspace anchor: h-a653e7952477513e -/
def graph_incidence : Matrix (GraphCell G) (GraphCell G) F :=
  fun row column => match column with
  | .inl _ => 0
  | .inr edge =>
      Pi.single (M := fun _ : GraphCell G => F) (Sum.inl edge.val.2) 1 row -
        Pi.single (M := fun _ : GraphCell G => F) (Sum.inl edge.val.1) 1 row

/-- The usual graph boundary with no augmentation term. -/
def graph_fixed_boundary : FixedBoundary (GraphCell G) F where
  matrix := graph_incidence G F
  degree := graph_degree G
  square_zero := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    cases k with
    | inl _ => simp [graph_incidence]
    | inr _ => cases j <;> simp [graph_incidence, Pi.single_apply]
  degree_step := by
    intro i j nonzero
    cases i <;> cases j <;> simp_all [graph_incidence, graph_degree, Pi.single_apply]

/-- Vertices are born at zero and each edge has the prescribed grade. -/
def graph_grade (grades : GraphEdge G → ℝ) : GraphCell G → ℝ
  | .inl _ => 0
  | .inr e => grades e

theorem graph_grade_admissible (grades : GraphEdge G → ℝ) (nonnegative : ∀ e, 0 ≤ grades e) :
    (graph_fixed_boundary G F).Admissible (graph_grade G grades) := by
  intro i j nonzero
  change graph_incidence G F i j ≠ 0 at nonzero
  cases j with
  | inl _ => exact (nonzero rfl).elim
  | inr e =>
      cases i with
      | inl _ => exact nonnegative e
      | inr _ => simp [graph_incidence] at nonzero

/-- The actual graph basis sorted by grade, with vertices first at ties with edges. -/
def graph_basis (grades : GraphEdge G → ℝ) (nonnegative : ∀ e, 0 ≤ grades e) :
    OrderedBasis (graph_incidence G F) := by
  letI : LinearOrder (GraphCell G) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact (graph_fixed_boundary G F).basisAt _ (graph_grade_admissible G F grades nonnegative)

/-- The graph boundary in any legal enumeration, before assigning real grades. -/
abbrev graph_boundary (basis : OrderedBasis (graph_incidence G F)) :
    FilteredBoundary F (Fintype.card (GraphCell G)) :=
  (graph_fixed_boundary G F).matrixIn basis

variable {G F}

private def vertex_index (basis : OrderedBasis (graph_incidence G F)) (v : V) :
    BasisIndex (GraphCell G) :=
  basis.enumerate.symm (Sum.inl v)

private def edge_index (basis : OrderedBasis (graph_incidence G F)) (e : GraphEdge G) :
    BasisIndex (GraphCell G) :=
  basis.enumerate.symm (Sum.inr e)

private theorem vertex_index_injective (basis : OrderedBasis (graph_incidence G F)) :
    Function.Injective (vertex_index basis) := by
  intro _ _ equal
  exact Sum.inl.inj (basis.enumerate.symm.injective equal)

private theorem ordered_edge_column (basis : OrderedBasis (graph_incidence G F)) (e : GraphEdge G) :
    (fun i => (graph_boundary G F basis).boundary i (edge_index basis e)) =
      Pi.single (vertex_index basis e.val.2) 1 - Pi.single (vertex_index basis e.val.1) 1 := by
  funext i
  change graph_incidence G F (basis.enumerate i) (basis.enumerate (edge_index basis e)) = _
  rw [edge_index, Equiv.apply_symm_apply]
  simp [graph_incidence, Pi.single_apply, vertex_index, basis.enumerate.apply_eq_iff_eq_symm_apply]

private theorem edge_difference_mem_range (basis : OrderedBasis (graph_incidence G F))
    (e : GraphEdge G) :
    Pi.single (vertex_index basis e.val.2) 1 - Pi.single (vertex_index basis e.val.1) 1 ∈
      (graph_boundary G F basis).boundary.mulVecLin.range := by
  refine ⟨Pi.single (edge_index basis e) 1, ?_⟩
  change (graph_boundary G F basis).boundary *ᵥ Pi.single (edge_index basis e) 1 = _
  rw [Matrix.mulVec_single_one]
  exact ordered_edge_column basis e

private theorem adjacent_difference_mem_range (basis : OrderedBasis (graph_incidence G F))
    {a b : V} (adjacent : G.Adj a b) :
    Pi.single (vertex_index basis b) 1 - Pi.single (vertex_index basis a) 1 ∈
      (graph_boundary G F basis).boundary.mulVecLin.range := by
  rcases lt_or_gt_of_ne adjacent.ne with ab | ba
  · exact edge_difference_mem_range basis ⟨(a, b), ab, adjacent⟩
  · have reverse := edge_difference_mem_range basis ⟨(b, a), ba, adjacent.symm⟩
    simpa only [neg_sub] using ((graph_boundary G F basis).boundary.mulVecLin.range.neg_mem reverse)

private theorem walk_difference_mem_range (basis : OrderedBasis (graph_incidence G F))
    {a b : V} (walk : G.Walk a b) :
    Pi.single (vertex_index basis b) 1 - Pi.single (vertex_index basis a) 1 ∈
      (graph_boundary G F basis).boundary.mulVecLin.range := by
  induction walk with
  | nil => simpa only [sub_self] using ((graph_boundary G F basis).boundary.mulVecLin.range.zero_mem)
  | cons adjacent _ ih =>
      have together := ((graph_boundary G F basis).boundary.mulVecLin.range).add_mem
        ih (adjacent_difference_mem_range basis adjacent)
      simpa only [sub_add_sub_cancel] using together

/-- In a connected graph every vertex difference is an actual one-chain boundary.

Math Workspace anchor: h-a653e7952477513e -/
theorem connected_difference_mem_range (basis : OrderedBasis (graph_incidence G F))
    (connected : G.Connected) (a b : V) :
    Pi.single (vertex_index basis b) 1 - Pi.single (vertex_index basis a) 1 ∈
      (graph_boundary G F basis).boundary.mulVecLin.range := by
  obtain ⟨walk⟩ := connected a b
  exact walk_difference_mem_range basis walk


private theorem leading_column_of_combination {n : ℕ} (R : Matrix (Fin n) (Fin n) F)
    (distinct : ∀ ⦃j k i⦄, LeadingAt (fun r => R r j) i →
      LeadingAt (fun r => R r k) i → j = k) (x : Fin n → F) {i : Fin n}
    (leading : LeadingAt (R *ᵥ x) i) : ∃ j, LeadingAt (fun r => R r j) i := by
  classical
  let live := Finset.univ.filter (fun j => (fun r => R r j) ≠ 0 ∧ x j ≠ 0)
  have inactive (row : Fin n) {j : Fin n} (absent : j ∉ live) : R row j * x j = 0 := by
    by_cases coefficient : x j = 0
    · simp [coefficient]
    · have column_zero : (fun r => R r j) = 0 := by
        by_contra nonzero
        exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ j, nonzero, coefficient⟩)
      have entry : R row j = 0 := congrFun column_zero row
      rw [entry, zero_mul]
  have exists_live : live.Nonempty := by
    by_contra absent
    apply leading.1
    change (∑ j, R i j * x j) = 0
    exact Finset.sum_eq_zero (fun j _ => inactive i (fun member => absent ⟨j, member⟩))
  let pivot (j : Fin n) : Fin n :=
    if h : (fun r => R r j) ≠ 0 then Classical.choose (exists_leadingAt h) else j
  have pivot_works (j : Fin n) (member : j ∈ live) : LeadingAt (fun r => R r j) (pivot j) := by
    have nonzero := (Finset.mem_filter.mp member).2.1
    simpa only [pivot, dif_pos nonzero] using Classical.choose_spec (exists_leadingAt nonzero)
  obtain ⟨j, member, maximal⟩ := live.exists_max_image pivot exists_live
  have leading_j := pivot_works j member
  have entry : (R *ᵥ x) (pivot j) = R (pivot j) j * x j := by
    change (∑ k, R (pivot j) k * x k) = _
    apply Finset.sum_eq_single j
    · intro k _ different
      by_cases active : k ∈ live
      · have leading_k := pivot_works k active
        have other_pivot : pivot k ≠ pivot j := by
          intro equal
          rw [equal] at leading_k
          exact different (distinct leading_k leading_j)
        have zero_at : R (pivot j) k = 0 :=
          leading_k.2 _ (lt_of_le_of_ne (maximal k active) other_pivot)
        rw [zero_at, zero_mul]
      · exact inactive (pivot j) active
    · simp
  have combined : LeadingAt (R *ᵥ x) (pivot j) := by
    constructor
    · rw [entry]
      exact mul_ne_zero leading_j.1 (Finset.mem_filter.mp member).2.2
    · intro row greater
      change (∑ k, R row k * x k) = 0
      apply Finset.sum_eq_zero
      intro k _
      by_cases active : k ∈ live
      · have zero_at : R row k = 0 :=
          (pivot_works k active).2 row ((maximal k active).trans_lt greater)
        rw [zero_at, zero_mul]
      · exact inactive row active
  rw [← leadingAt_unique combined leading]
  exact ⟨j, leading_j⟩

private theorem reduced_contains_original_range {n : ℕ} {C : FilteredBoundary F n}
    (output : C.Reduction) {z : Fin n → F} (boundary : z ∈ C.boundary.mulVecLin.range) :
    ∃ x, output.reduction.reduced *ᵥ x = z := by
  obtain ⟨y, image⟩ := boundary
  have onto := (LinearEquiv.ofInjectiveEndo output.reduction.basis.mulVecLin
    (unitriangular_mulVec_injective _ output.reduction.diag output.reduction.upper)).surjective
  obtain ⟨x, preimage⟩ := onto y
  change output.reduction.basis *ᵥ x = y at preimage
  refine ⟨x, ?_⟩
  rw [output.reduction.formula, ← Matrix.mulVec_mulVec, preimage]
  exact image

variable (basis : OrderedBasis (graph_incidence G F))

private theorem vertex_degree_zero (a : V) :
    (graph_boundary G F basis).degree (vertex_index basis a) = 0 := by
  change graph_degree G (basis.enumerate (vertex_index basis a)) = 0
  simp [vertex_index, graph_degree]

private theorem degree_zero_is_vertex {i : BasisIndex (GraphCell G)}
    (degree : (graph_boundary G F basis).degree i = 0) : ∃ a, vertex_index basis a = i := by
  cases side : basis.enumerate i with
  | inl a =>
      exact ⟨a, (basis.enumerate.apply_eq_iff_eq_symm_apply.mp side).symm⟩
  | inr edge =>
      change graph_degree G (basis.enumerate i) = 0 at degree
      simp [side, graph_degree] at degree

private theorem ordered_column_sum_zero (j : BasisIndex (GraphCell G)) :
    ∑ i, (graph_boundary G F basis).boundary i j = 0 := by
  change (∑ i, graph_incidence G F (basis.enumerate i) (basis.enumerate j)) = 0
  rw [Equiv.sum_comp basis.enumerate (fun row => graph_incidence G F row (basis.enumerate j))]
  cases basis.enumerate j with
  | inl a => simp [graph_incidence]
  | inr e => simp [graph_incidence, Finset.sum_sub_distrib]

variable (output : (graph_boundary G F basis).Reduction)

private theorem reduced_column_sum_zero (j : BasisIndex (GraphCell G)) :
    ∑ i, output.reduction.reduced i j = 0 := by
  rw [output.reduction.formula]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.sum_mul, ordered_column_sum_zero basis k, zero_mul]

private theorem earliest_has_no_pivot (a : V) (earliest : ∀ b, vertex_index basis a ≤ vertex_index basis b) :
    ¬∃ j, LeadingAt (fun i => output.reduction.reduced i j) (vertex_index basis a) := by
  rintro ⟨j, leading⟩
  have column_degree : (graph_boundary G F basis).degree j = 1 := by
    rw [output.reduction.reduced_degree _ _ leading.1, vertex_degree_zero basis a]
  have vanishes (i : BasisIndex (GraphCell G)) (other : i ≠ vertex_index basis a) :
      output.reduction.reduced i j = 0 := by
    by_contra nonzero
    have degree := output.reduction.reduced_degree i j nonzero
    rw [column_degree] at degree
    obtain ⟨v, equal⟩ := degree_zero_is_vertex basis (Nat.add_right_cancel degree.symm)
    have le : vertex_index basis a ≤ i := equal ▸ earliest v
    exact nonzero (leading.2 i (lt_of_le_of_ne le other.symm))
  have sum_only : (∑ i, output.reduction.reduced i j) = output.reduction.reduced (vertex_index basis a) j :=
    Finset.sum_eq_single _ (fun i _ other => vanishes i other) (by simp)
  exact leading.1 (sum_only.symm.trans (reduced_column_sum_zero basis output j))

private def vertex_birth (a : V) : output.Births 0 := by
  refine ⟨vertex_index basis a, ?_, vertex_degree_zero basis a⟩
  funext row
  change output.reduction.reduced row (vertex_index basis a) = 0
  by_contra nonzero
  have degree := output.reduction.reduced_degree row (vertex_index basis a) nonzero
  rw [vertex_degree_zero basis a] at degree
  exact Nat.succ_ne_zero _ degree.symm

/-- In the graph model every ordinary degree-zero birth is a vertex with real grade zero.

Math Workspace anchor: h-a653e7952477513e -/
theorem graph_real_h0_birth_zero (grades : GraphEdge G → ℝ) (i : output.Births 0) :
    realBirth output (graph_grade G grades ∘ basis.enumerate) 0 i = 0 := by
  obtain ⟨a, equal⟩ := degree_zero_is_vertex basis i.property.2
  change graph_grade G grades (basis.enumerate i.val) = 0
  rw [← equal]
  simp [vertex_index, graph_grade]

/-- Every legal reduction of a connected graph has exactly one infinite degree-zero birth.

Math Workspace anchor: h-a653e7952477513e -/
theorem graph_real_h0_unique_infinite (connected : G.Connected) (grades : GraphEdge G → ℝ) :
    ∃! i : output.Births 0, realDeath output (graph_grade G grades ∘ basis.enumerate) 0 i = ⊤ := by
  classical
  letI : Nonempty V := connected.nonempty
  obtain ⟨a, _, earliest_mem⟩ :=
    Finset.univ.exists_min_image (vertex_index basis) (Finset.univ_nonempty (α := V))
  have earliest (b : V) := earliest_mem b (Finset.mem_univ b)
  have no_pivot := earliest_has_no_pivot basis output a earliest
  refine ⟨vertex_birth basis output a, ?_, ?_⟩
  · have absent : ¬∃ j, LeadingAt (fun r => output.reduction.reduced r j)
        (vertex_birth basis output a).val := no_pivot
    simp only [realDeath, dif_neg absent]
  · intro i infinite
    apply Subtype.ext
    change i.val = vertex_index basis a
    by_contra different
    obtain ⟨b, equal⟩ := degree_zero_is_vertex basis i.property.2
    have later : vertex_index basis a < vertex_index basis b :=
      lt_of_le_of_ne (earliest b) (fun eq => different (equal.symm.trans eq.symm))
    have boundary := connected_difference_mem_range basis connected a b
    obtain ⟨x, combination⟩ := reduced_contains_original_range output boundary
    have leading :
        LeadingAt (Pi.single (M := fun _ : BasisIndex (GraphCell G) => F) (vertex_index basis b) 1 -
          Pi.single (M := fun _ : BasisIndex (GraphCell G) => F) (vertex_index basis a) 1)
          (vertex_index basis b) := by
      constructor
      · simp [ne_of_gt later]
      · intro row greater
        simp [ne_of_gt greater, ne_of_gt (later.trans greater)]
    rw [← combination] at leading
    obtain ⟨j, paired⟩ := leading_column_of_combination output.reduction.reduced
      (fun _ _ _ h h' => output.distinct h h') x leading
    have pivot : ∃ j, LeadingAt (fun r => output.reduction.reduced r j) i.val :=
      ⟨j, equal ▸ paired⟩
    simp [realDeath, pivot] at infinite

/-- Keeping the incidence matrix and its reduction, uniformly translating the graph grades gives
exactly the shift in the actual ordinary degree-zero bottleneck distance. -/
theorem graph_h0_bottleneck_shift_same_order (connected : G.Connected) (grades : GraphEdge G → ℝ)
    (δ : ℝ) (positive : 0 < δ) :
    bottleneck (realBarcode output (graph_grade G grades ∘ basis.enumerate) 0)
      (realBarcode output (fun j => graph_grade G grades (basis.enumerate j) + δ) 0) =
        (δ : WithTop ℝ) := by
  obtain ⟨i, infinite, _⟩ := graph_real_h0_unique_infinite basis output connected grades
  exact realBarcode_add_shift_bottleneck_eq_of_infinite output _ 0 δ positive.le ⟨i, infinite⟩

variable (G F)

theorem graph_basis_grade_monotone (grades : GraphEdge G → ℝ) (nonnegative : ∀ e, 0 ≤ grades e) :
    Monotone (graph_grade G grades ∘ (graph_basis G F grades nonnegative).enumerate) := by
  letI : LinearOrder (GraphCell G) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact (graph_fixed_boundary G F).basisAt_monotone _ (graph_grade_admissible G F grades nonnegative)

/-- The actual ordinary H0 filtration of the signed graph boundary has the intervals
read from its ordered reduction.

Math Workspace anchor: h-a653e7952477513e -/
def graph_ordinary_h0_interval_iso (grades : GraphEdge G → ℝ) (nonnegative : ∀ e, 0 ≤ grades e)
    (out : (graph_boundary G F (graph_basis G F grades nonnegative)).Reduction) :
    realFilteredHomology (graph_boundary G F (graph_basis G F grades nonnegative))
      (graph_grade G grades ∘ (graph_basis G F grades nonnegative).enumerate)
      (graph_basis_grade_monotone G F grades nonnegative) 0 ≅
      realIntervalDiagram F
        (realBirth out (graph_grade G grades ∘ (graph_basis G F grades nonnegative).enumerate) 0)
        (realDeath out (graph_grade G grades ∘ (graph_basis G F grades nonnegative).enumerate) 0) :=
  realFilteredBarcodeIso out _ (graph_basis_grade_monotone G F grades nonnegative) 0

/-- For any nonempty finite connected graph with vertex grade zero and arbitrary nonnegative
edge grades, the ordinary H0 bottleneck distance under a positive uniform shift is exact.

Math Workspace anchor: h-a653e7952477513e -/
theorem connected_graph_h0_uniform_shift_bottleneck (connected : G.Connected)
    (grades : GraphEdge G → ℝ) (nonnegative : ∀ e, 0 ≤ grades e) (δ : ℝ) (positive : 0 < δ)
    (out : (graph_boundary G F (graph_basis G F grades nonnegative)).Reduction) :
    bottleneck
      (realBarcode out (graph_grade G grades ∘ (graph_basis G F grades nonnegative).enumerate) 0)
      (realBarcode out (fun j => graph_grade G grades ((graph_basis G F grades nonnegative).enumerate j) + δ) 0) =
      (δ : WithTop ℝ) :=
  graph_h0_bottleneck_shift_same_order (graph_basis G F grades nonnegative) out connected grades δ positive

end

end MathLibrary.Topology.Persistence.Stability.ConnectedGraphH0

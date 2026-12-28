import MathLibrary.LinearAlgebra.BrauerSpectralInclusion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Polynomial Set
open scoped BigOperators

noncomputable section

private theorem roots_prod_tuple {n : ℕ} (a : Fin n → ℂ) :
    (∏ i, (X - C (a i))).roots = Finset.univ.val.map a := by
  have hProduct : ((Finset.univ.val.map a).map fun z => X - C z).prod =
      ∏ i, (X - C (a i)) := by
    simp only [Multiset.map_map, Finset.prod_map_val, Function.comp_def]
  rw [← hProduct, roots_multiset_prod_X_sub_C]

private theorem exists_root_tuple {n : ℕ} {m : Multiset ℂ} {K : Set ℂ}
    (hCard : m.card = n) (hK : ∀ z ∈ m, z ∈ K) :
    ∃ a : Fin n → K, Finset.univ.val.map (fun i => (a i : ℂ)) = m := by
  let l := m.toList
  have hRepr : (↑l : Multiset ℂ) = m := Multiset.coe_toList m
  have hLength : l.length = n := by
    change (↑l : Multiset ℂ).card = n
    rw [hRepr, hCard]
  rw [← hLength]
  let a (i : Fin l.length) : K := ⟨l.get i, hK _ (hRepr ▸ List.get_mem l i)⟩
  refine ⟨a, ?_⟩
  rw [Fin.univ_val_map]
  change (↑(List.ofFn l.get) : Multiset ℂ) = m
  rw [List.ofFn_get, hRepr]

/-- In a continuous monic polynomial family of fixed degree, the root multiplicity
count in an isolated compact part is continuous. -/
theorem continuous_root_count_of_disjoint_compacts {T : Type*} [TopologicalSpace T]
    {n : ℕ} {U V : Set ℂ} (hU : IsCompact U) (hV : IsCompact V) (hDis : Disjoint U V)
    (p : T → ℂ[X]) (hMonic : ∀ t, (p t).Monic) (hDegree : ∀ t, (p t).natDegree = n)
    (hEval : Continuous fun t => fun z => (p t).eval z)
    (hRoots : ∀ t z, z ∈ (p t).roots → z ∈ U ∪ V) :
    Continuous fun t => ((p t).roots.filter fun z => z ∈ U).card := by
  let K := U ∪ V
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (hU.union hV)
  let leftPart : Set K := Subtype.val ⁻¹' U
  have hComplement : leftPartᶜ = Subtype.val ⁻¹' V := by
    ext z
    change (¬ (z : ℂ) ∈ U) ↔ (z : ℂ) ∈ V
    exact ⟨fun h => z.property.resolve_left h, fun hv hu => Set.disjoint_left.mp hDis hu hv⟩
  have hClopen : IsClopen leftPart := by
    refine ⟨hU.isClosed.preimage continuous_subtype_val, ?_⟩
    apply isClosed_compl_iff.mp
    rw [hComplement]
    exact hV.isClosed.preimage continuous_subtype_val
  -- The compact root-tuple space retains repeated roots as separate coordinates.
  let tupleEval (a : Fin n → K) (z : ℂ) : ℂ := ∏ i, (z - (a i : ℂ))
  have hTupleEval : Continuous tupleEval :=
    continuous_pi fun z => continuous_finset_prod _ fun i _ =>
      continuous_const.sub (continuous_subtype_val.comp (continuous_apply i))
  let tupleCount (a : Fin n → K) : ℕ := (Finset.univ.filter fun i => (a i : ℂ) ∈ U).card
  have hTupleCount : Continuous tupleCount := by
    have hSum (a : Fin n → K) :
        tupleCount a = ∑ i, if (a i : ℂ) ∈ U then (1 : ℕ) else 0 :=
      (Finset.sum_boole (fun i : Fin n => (a i : ℂ) ∈ U) Finset.univ).symm
    rw [show tupleCount = (fun a => ∑ i, if (a i : ℂ) ∈ U then (1 : ℕ) else 0)
      from funext hSum]
    refine continuous_finset_sum _ fun i _ => ?_
    exact (hClopen.preimage (continuous_apply i)).continuous_indicator continuous_const
  let polynomialCount (t : T) : ℕ := ((p t).roots.filter fun z => z ∈ U).card
  have hLift (t : T) : ∃ a : Fin n → K, tupleEval a = fun z => (p t).eval z := by
    have hs := IsAlgClosed.splits (p t)
    obtain ⟨a, ha⟩ := exists_root_tuple (hs.natDegree_eq_card_roots.symm.trans (hDegree t))
      (fun z hz => hRoots t z hz)
    refine ⟨a, ?_⟩
    have hFactor : p t = ∏ i, (X - C (a i : ℂ)) := calc
      p t = ((p t).roots.map fun z => X - C z).prod := hs.eq_prod_roots_of_monic (hMonic t)
      _ = _ := by
        simp only [← ha, Multiset.map_map, Finset.prod_map_val, Function.comp_def]
    funext z
    rw [hFactor, Polynomial.eval_prod]
    simp [tupleEval]
  have hCountEq (t : T) (a : Fin n → K) (ha : tupleEval a = fun z => (p t).eval z) :
      polynomialCount t = tupleCount a := by
    have hFactor : p t = ∏ i, (X - C (a i : ℂ)) := by
      apply Polynomial.funext
      intro z
      simpa [tupleEval, Polynomial.eval_prod] using (congrFun ha z).symm
    unfold polynomialCount tupleCount
    rw [hFactor, roots_prod_tuple, Multiset.filter_map, Multiset.card_map]
    rfl
  change Continuous polynomialCount
  apply continuous_iff_isClosed.mpr
  intro s hs
  have hCompact : IsCompact (tupleCount ⁻¹' s) := (hs.preimage hTupleCount).isCompact
  -- A tuple and a monic polynomial with the same evaluations have the same roots.
  have hPreimage : polynomialCount ⁻¹' s =
      (fun t z => (p t).eval z) ⁻¹' (tupleEval '' (tupleCount ⁻¹' s)) := by
    ext t
    constructor
    · intro ht
      obtain ⟨a, ha⟩ := hLift t
      refine ⟨a, ?_, ha⟩
      change tupleCount a ∈ s
      rw [← hCountEq t a ha]
      exact ht
    · rintro ⟨a, ha, heval⟩
      change polynomialCount t ∈ s
      rw [hCountEq t a heval]
      exact ha
  rw [hPreimage]
  exact (hCompact.image hTupleEval).isClosed.preimage hEval

private def brauer_row_radius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖A i k‖

/-- The union of the Cassini ovals indexed by distinct pairs of rows of a complex matrix. -/
def brauer_cassini_union {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z | ∃ i j : Fin n, i < j ∧
    ‖z - A i i‖ * ‖z - A j j‖ ≤
      (∑ k ∈ Finset.univ.erase i, ‖A i k‖) * (∑ k ∈ Finset.univ.erase j, ‖A j k‖)}

private def brauer_diagonal_homotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ := diagonal A.diag + (t : ℂ) • (A - diagonal A.diag)

private theorem brauer_homotopy_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (i : Fin n) : brauer_diagonal_homotopy A t i i = A i i := by
  simp only [brauer_diagonal_homotopy, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply_eq, Matrix.diag_apply, sub_self, smul_zero, add_zero]

private theorem brauer_homotopy_radius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    brauer_row_radius (brauer_diagonal_homotopy A t) i = t * brauer_row_radius A i := by
  unfold brauer_row_radius
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.mem_erase.mp hj).1.symm
  simp only [brauer_diagonal_homotopy, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply_ne A.diag hij, sub_zero, zero_add, smul_eq_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ht]

/-- Math Workspace anchor: h-7c54d952af8db567
Brauer's count on an isolated compact part, including algebraic multiplicities. -/
theorem brauer_cassini_root_count {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) {U V : Set ℂ}
    (hU : IsCompact U) (hV : IsCompact V) (hDis : Disjoint U V)
    (hCover : brauer_cassini_union A = U ∪ V) :
    (A.charpoly.roots.filter fun z => z ∈ U).card =
      (Finset.univ.filter fun i : Fin n => A i i ∈ U).card := by
  let interval := Icc (0 : ℝ) 1
  letI : PreconnectedSpace interval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let p (t : interval) := (brauer_diagonal_homotopy A t).charpoly
  have hEval : Continuous fun t : interval => fun z => (p t).eval z := by
    refine continuous_pi fun z => ?_
    simp only [p, Matrix.eval_charpoly]
    have hPath : Continuous (brauer_diagonal_homotopy A) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    exact (continuous_const.sub (hPath.comp continuous_subtype_val)).matrix_det
  have hRoots (t : interval) (z : ℂ) (hz : z ∈ (p t).roots) : z ∈ U ∪ V := by
    have hRoot := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
    have hEigen : Module.End.HasEigenvalue (brauer_diagonal_homotopy A t).toLin' z := by
      apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      rw [Matrix.spectrum_toLin']
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hRoot
    obtain ⟨i, j, hij, hBound⟩ := brauer_spectral_inclusion hn hEigen
    change ‖z - brauer_diagonal_homotopy A t i i‖ * ‖z - brauer_diagonal_homotopy A t j j‖ ≤
      brauer_row_radius (brauer_diagonal_homotopy A t) i *
        brauer_row_radius (brauer_diagonal_homotopy A t) j at hBound
    rw [brauer_homotopy_diagonal, brauer_homotopy_diagonal,
      brauer_homotopy_radius A t.property.1, brauer_homotopy_radius A t.property.1] at hBound
    have hNonneg (k : Fin n) : 0 ≤ brauer_row_radius A k :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hUpper (k : Fin n) : (t : ℝ) * brauer_row_radius A k ≤ brauer_row_radius A k :=
      calc
        (t : ℝ) * brauer_row_radius A k ≤ 1 * brauer_row_radius A k :=
          mul_le_mul_of_nonneg_right t.property.2 (hNonneg k)
        _ = _ := one_mul _
    rw [← hCover]
    exact ⟨i, j, hij, hBound.trans (mul_le_mul (hUpper i) (hUpper j)
      (mul_nonneg t.property.1 (hNonneg j)) (hNonneg i))⟩
  have hContinuous := continuous_root_count_of_disjoint_compacts (n := n) hU hV hDis p
    (fun _ => Matrix.charpoly_monic _)
    (fun t => by simp [p, Matrix.charpoly_natDegree_eq_dim]) hEval hRoots
  have hEndpoints := PreconnectedSpace.constant (inferInstance : PreconnectedSpace interval)
    hContinuous (x := ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    (y := ⟨0, left_mem_Icc.mpr zero_le_one⟩)
  have hAtOne : brauer_diagonal_homotopy A 1 = A := by simp [brauer_diagonal_homotopy]
  have hAtZero : brauer_diagonal_homotopy A 0 = diagonal A.diag := by
    simp [brauer_diagonal_homotopy]
  change ((brauer_diagonal_homotopy A 1).charpoly.roots.filter fun z => z ∈ U).card =
    ((brauer_diagonal_homotopy A 0).charpoly.roots.filter fun z => z ∈ U).card at hEndpoints
  rw [hAtOne, hAtZero, Matrix.charpoly_diagonal, roots_prod_tuple, Multiset.filter_map,
    Multiset.card_map] at hEndpoints
  exact hEndpoints

end

end MathLibrary.LinearAlgebra

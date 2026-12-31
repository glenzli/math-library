import MathLibrary.NetworkFlow.AlternatingPrincipalRank
import MathLibrary.NetworkFlow.MatchingVertexDeletion
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph Matrix MvPolynomial
open scoped BigOperators

namespace MathLibrary.NetworkFlow.TutteMatrix

open AlternatingRank TutteDeficiency

variable {V K : Type*} [Fintype V] [Field K] {G : SimpleGraph V}

/-- A matrix respects the graph support if entries at nonedges are zero. -/
def SupportedBy (A : Matrix V V K) (G : SimpleGraph V) : Prop := ∀ i j, ¬ G.Adj i j → A i j = 0

private abbrev OddComponents (G : SimpleGraph V) (S : Set V) := (G.induce Sᶜ).oddComponents

open scoped Classical

private noncomputable instance componentSupportFintype {S : Set V} (Q : OddComponents G S) : Fintype Q.val.supp :=
  Fintype.ofFinite _

private def componentEmbedding {S : Set V} (Q : OddComponents G S) : Q.val.supp ↪ V :=
  ⟨fun x => x.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

private abbrev componentMatrix (A : Matrix V V K) {S : Set V} (Q : OddComponents G S) :=
  A.submatrix (componentEmbedding Q) (componentEmbedding Q)

private theorem component_kernel (A : Matrix V V K) (hA : IsAlternating A) {S : Set V} (Q : OddComponents G S) :
    ∃ z : Q.val.supp → K, z ≠ 0 ∧ componentMatrix A Q *ᵥ z = 0 := by
  classical
  have hBlock : IsAlternating (componentMatrix A Q) :=
    ⟨fun x y => hA.skew (componentEmbedding Q x) (componentEmbedding Q y), fun x => hA.diagonal (componentEmbedding Q x)⟩
  have hOdd : Odd (Fintype.card Q.val.supp) := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact Q.property
  exact Matrix.exists_mulVec_eq_zero_iff.mpr (odd_alternating_det_zero hBlock hOdd)

private noncomputable def extendFromComponent {S : Set V} (Q : OddComponents G S) (z : Q.val.supp → K) : V → K :=
  Function.extend (componentEmbedding Q) z 0

omit [Fintype V] in
private theorem extend_at_component {S : Set V} (Q : OddComponents G S) (z : Q.val.supp → K) (v : Q.val.supp) :
    extendFromComponent Q z (componentEmbedding Q v) = z v :=
  (componentEmbedding Q).injective.extend_apply z 0 v

omit [Fintype V] in
private theorem extend_outside_component {S : Set V} (Q : OddComponents G S) (z : Q.val.supp → K) (v : V)
    (hv : v ∉ Set.range (componentEmbedding Q)) : extendFromComponent Q z v = 0 :=
  Function.extend_apply' (f := componentEmbedding Q) z (0 : V → K) v hv

private theorem extend_mulVec_eq_zero_on_residual (A : Matrix V V K) (hSup : SupportedBy A G) {S : Set V}
    (Q : OddComponents G S) (z : Q.val.supp → K) (hz : componentMatrix A Q *ᵥ z = 0) (x : (Sᶜ : Set V)) :
    (A *ᵥ extendFromComponent Q z) x.val = 0 := by
  classical
  let e := componentEmbedding Q
  rw [Matrix.mulVec, dotProduct]
  calc
    ∑ y : V, A x.val y * extendFromComponent Q z y =
        ∑ y ∈ Finset.univ.map e, A x.val y * extendFromComponent Q z y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
      rw [extend_outside_component, mul_zero]
      rintro ⟨v, rfl⟩
      exact hy (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    _ = ∑ y : Q.val.supp, A x.val (e y) * z y := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl (fun y _ => congrArg (A x.val (e y) * ·) (extend_at_component Q z y))
    _ = 0 := by
      by_cases hx : x ∈ Q.val.supp
      · exact congrFun hz (⟨x, hx⟩ : Q.val.supp)
      · apply Finset.sum_eq_zero
        intro y _
        have hNo : ¬ G.Adj x.val (e y) := fun h =>
          hx ((Q.val.mem_supp_congr_adj (show (G.induce Sᶜ).Adj x y.val from h)).mpr y.property)
        rw [hSup x.val (e y) hNo, zero_mul]

omit [Fintype V] in
private theorem component_embeddings_separate {S : Set V} {P Q : OddComponents G S} (h : P ≠ Q)
    (x : P.val.supp) : componentEmbedding P x ∉ Set.range (componentEmbedding Q) := by
  rintro ⟨y, hy⟩
  have he : y.val = x.val := Subtype.ext hy
  exact h (Subtype.ext (x.property.symm.trans ((congrArg (G.induce Sᶜ).connectedComponentMk he).symm.trans y.property)))

/-- A nonsingular alternating matrix supported by a finite simple graph certifies a perfect matching. -/
theorem perfect_of_supported_injective {A : Matrix V V K} (hA : IsAlternating A)
    (hSup : SupportedBy A G) (hInv : Function.Injective A.mulVec) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  by_contra hNo
  have hViol := mt (exists_perfect_matching_iff G).mpr hNo
  push Not at hViol
  obtain ⟨S, hS⟩ := hViol
  let O := OddComponents G S
  letI : Fintype O := Fintype.ofFinite _
  letI : Fintype S := Fintype.ofFinite _
  choose z hz hzKer using fun Q : O => component_kernel A hA Q
  let form : (O → K) →ₗ[K] (V → K) :=
    { toFun := fun a => ∑ Q : O, a Q • extendFromComponent Q (z Q)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, smul_smul] }
  have hAt (a : O → K) (Q : O) (v : Q.val.supp) : form a (componentEmbedding Q v) = a Q * z Q v := by
    change (∑ P : O, a P • extendFromComponent P (z P)) (componentEmbedding Q v) = _
    rw [Finset.sum_apply, Finset.sum_eq_single Q]
    · simp [extend_at_component]
    · intro P _ hPQ
      rw [Pi.smul_apply, extend_outside_component P (z P) _ (component_embeddings_separate hPQ.symm v), smul_zero]
    · simp
  have hForm : Function.Injective form := by
    intro a b he
    funext Q
    have hNonzero : ∃ v, z Q v ≠ 0 := by
      by_contra! h
      exact hz Q (funext h)
    obtain ⟨v, hv⟩ := hNonzero
    have h := congrFun he (componentEmbedding Q v)
    rw [hAt, hAt] at h
    exact mul_right_cancel₀ hv h
  have hOutside (a : O → K) (x : (Sᶜ : Set V)) : (A.mulVecLin (form a)) x.val = 0 := by
    change (A.mulVecLin (∑ Q : O, a Q • extendFromComponent Q (z Q))) x.val = 0
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro Q _
    rw [map_smul, Pi.smul_apply]
    change a Q • (A *ᵥ extendFromComponent Q (z Q)) x.val = 0
    rw [extend_mulVec_eq_zero_on_residual A hSup Q (z Q) (hzKer Q) x, smul_zero]
  let project : (V → K) →ₗ[K] (S → K) :=
    { toFun := fun x s => x s.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let g := project.comp (A.mulVecLin.comp form)
  have hg : Function.Injective g := by
    intro x y he
    apply hForm
    apply hInv
    funext v
    by_cases hv : v ∈ S
    · exact congrFun he ⟨v, hv⟩
    · exact (hOutside x ⟨v, hv⟩).trans (hOutside y ⟨v, hv⟩).symm
  have hDim := LinearMap.finrank_le_finrank_of_injective (f := g) hg
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hDim
  exact (not_le_of_gt hS) hDim

section Symbolic

variable [LinearOrder V]

/-- The polynomial Tutte matrix has one independent coordinate for each actual unordered edge. -/
noncomputable def tuttePolynomial (K : Type*) [Field K] (G : SimpleGraph V) : Matrix V V (MvPolynomial G.edgeSet K) :=
  fun i j => if h : G.Adj i j then
    let x := (X ⟨s(i, j), G.mem_edgeSet.mpr h⟩ : MvPolynomial G.edgeSet K)
    if i < j then x else -x
  else 0

omit [Fintype V] in
theorem tuttePolynomial_alternating (G : SimpleGraph V) :
    (∀ i j, tuttePolynomial K G j i = -(tuttePolynomial K G i j)) ∧
      ∀ i, tuttePolynomial K G i i = 0 := by
  constructor
  · intro i j
    by_cases hij : G.Adj i j
    · have hji : G.Adj j i := G.symm hij
      have hEdge : (⟨s(j, i), G.mem_edgeSet.mpr hji⟩ : G.edgeSet) = ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ :=
        Subtype.ext Sym2.eq_swap
      by_cases ht : i < j
      · simp [tuttePolynomial, hij, hji, ht, not_lt_of_gt ht, hEdge]
      · have hs : j < i := lt_of_le_of_ne (le_of_not_gt ht) hij.ne.symm
        simp [tuttePolynomial, hij, hji, ht, hs, hEdge]
    · have hji : ¬ G.Adj j i := fun h => hij (G.symm h)
      simp [tuttePolynomial, hij, hji]
  · intro i
    simp [tuttePolynomial]

abbrev EdgeVariablesField (K : Type*) [Field K] (G : SimpleGraph V) := FractionRing (MvPolynomial G.edgeSet K)

/-- The Tutte matrix viewed over the rational function field of the edge variables. -/
noncomputable def tutteMatrix (K : Type*) [Field K] (G : SimpleGraph V) : Matrix V V (EdgeVariablesField K G) :=
  (tuttePolynomial K G).map (algebraMap (MvPolynomial G.edgeSet K) (EdgeVariablesField K G))

omit [Fintype V] in
theorem tutteMatrix_alternating (G : SimpleGraph V) : IsAlternating (tutteMatrix K G) where
  skew i j := by simp [tutteMatrix, (tuttePolynomial_alternating (K := K) G).1 i j]
  diagonal i := by simp [tutteMatrix, (tuttePolynomial_alternating (K := K) G).2 i]

omit [Fintype V] in
private theorem tutteMatrix_supported (G : SimpleGraph V) : SupportedBy (tutteMatrix K G) G := by
  intro i j hij
  simp [tutteMatrix, tuttePolynomial, hij]

private def liftInduced {U : Set V} (M : (G.induce U).Subgraph) : G.Subgraph :=
  M.map ⟨Subtype.val, fun h => h⟩

omit [Fintype V] [LinearOrder V] in
private theorem liftInduced_adj {U : Set V} (M : (G.induce U).Subgraph) (i j : U) :
    (liftInduced M).Adj i.val j.val ↔ M.Adj i j := by
  constructor
  · rintro ⟨x, y, h, hx, hy⟩
    have hxi : x = i := Subtype.ext hx
    have hyj : y = j := Subtype.ext hy
    exact hyj ▸ hxi ▸ h
  · intro h
    exact ⟨i, j, h, rfl, rfl⟩

omit [Fintype V] in
private theorem polynomial_principal_det_of_perfect (U : Finset V) (M : (G.induce (↑U : Set V)).Subgraph)
    (hM : M.IsPerfectMatching) : ((tuttePolynomial K G).submatrix (fun x : U => x.val) Subtype.val).det ≠ 0 := by
  classical
  let N := liftInduced M
  let weights (e : G.edgeSet) : K := if e.val ∈ N.edgeSet then 1 else 0
  let T : Matrix U U (MvPolynomial G.edgeSet K) := (tuttePolynomial K G).submatrix (fun x : U => x.val) Subtype.val
  let A := T.map (eval weights)
  have hEntry (i j : U) : A i j = if M.Adj i j then if i.val < j.val then 1 else -1 else 0 := by
    by_cases hij : G.Adj i.val j.val
    · have hEdge : s(i.val, j.val) ∈ N.edgeSet ↔ M.Adj i j := N.mem_edgeSet.trans (liftInduced_adj M i j)
      by_cases hg : M.Adj i j <;> by_cases hlt : i.val < j.val <;>
        simp [A, T, tuttePolynomial, hij, weights, hEdge, hg, hlt]
    · have hg : ¬ M.Adj i j := fun h => hij (M.adj_sub h)
      simp [A, T, tuttePolynomial, hij, hg]
  have hMulVec : Function.Injective A.mulVec := by
    intro x y he
    funext j
    obtain ⟨i, hji, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM j
    have hij := M.symm hji
    have hCoeff : A i j ≠ 0 := by
      by_cases h : i.val < j.val <;> simp [hEntry, hij, h]
    have hRow (v : U → K) : (A *ᵥ v) i = A i j * v j := by
      rw [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_single j
      · intro w _ hw
        have hn : ¬ M.Adj i w := fun h => hw (hM.1.eq_of_adj_left h hij)
        rw [hEntry, if_neg hn, zero_mul]
      · simp
    have h := congrFun he i
    rw [hRow x, hRow y] at h
    exact mul_left_cancel₀ hCoeff h
  have hA : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hMulVec))
  change T.det ≠ 0
  intro h
  apply hA
  have hEval := (eval weights).map_det T
  rw [h, map_zero] at hEval
  exact hEval.symm

omit [Fintype V] in
/-- Nonzero principal Tutte minors are exactly the induced graphs with a perfect matching. -/
theorem tutte_principal_det_iff (U : Finset V) :
    ((tutteMatrix K G).submatrix (fun x : U => x.val) Subtype.val).det ≠ 0 ↔
      ∃ M : (G.induce (↑U : Set V)).Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · intro h
    let B : Matrix U U (EdgeVariablesField K G) := (tutteMatrix K G).submatrix (fun x : U => x.val) Subtype.val
    change B.det ≠ 0 at h
    have hAlt := tutteMatrix_alternating (K := K) G
    have hSup := tutteMatrix_supported (K := K) G
    have hBA : IsAlternating B := ⟨fun i j => hAlt.skew i.val j.val, fun i => hAlt.diagonal i.val⟩
    have hBG : SupportedBy B (G.induce (↑U : Set V)) := fun i j hij => hSup i.val j.val hij
    have hUnit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr h)
    exact perfect_of_supported_injective (G := G.induce (↑U : Set V)) (A := B) hBA hBG
      (Matrix.mulVec_injective_of_isUnit hUnit)
  · rintro ⟨M, hM⟩
    let T : Matrix U U (MvPolynomial G.edgeSet K) := (tuttePolynomial K G).submatrix (fun x : U => x.val) Subtype.val
    have hn := polynomial_principal_det_of_perfect (K := K) U M hM
    let f := algebraMap (MvPolynomial G.edgeSet K) (EdgeVariablesField K G)
    have hf : Function.Injective f := IsFractionRing.injective _ _
    have hmap := f.map_det T
    change (f.mapMatrix T).det ≠ 0
    rw [← hmap]
    exact (map_ne_zero_iff f hf).mpr hn

end Symbolic

private theorem matching_number_twice (G : SimpleGraph V) :
    2 * TutteDeficiency.GallaiEdmonds.matchingNumber G = Nat.card V - deficiency G := by
  obtain ⟨M, hM, _, hOpt, _⟩ := tutte_berge (G := G)
  have hDef : deficiency G ≤ Nat.card V := hOpt.symm.trans_le (Set.ncard_le_card M.vertsᶜ)
  obtain ⟨S, hS⟩ := deficiency_attained G
  have hParity := odd_deficit_parity G S
  rw [← hS] at hParity
  unfold TutteDeficiency.GallaiEdmonds.matchingNumber
  omega

private theorem perfect_supported_order_bound (U : Finset V) {M : (G.induce (↑U : Set V)).Subgraph}
    (hM : M.IsPerfectMatching) : U.card ≤ 2 * TutteDeficiency.GallaiEdmonds.matchingNumber G := by
  let N := liftInduced M
  have hN : N.IsMatching := hM.1.map _ Subtype.val_injective
  have hVerts : N.verts = (U : Set V) := by
    ext v
    constructor
    · rintro ⟨x, _, rfl⟩
      exact x.property
    · intro hv
      exact ⟨⟨v, hv⟩, hM.2 _, rfl⟩
  have hc := Set.ncard_add_ncard_compl N.verts
  change N.verts.ncard + unmatched N = Nat.card V at hc
  rw [hVerts, Set.ncard_coe_finset] at hc
  have hDef := deficiency_le_unmatched hN
  rw [matching_number_twice]
  omega

/-- Rank never overestimates matching size for an alternating matrix supported by the graph. -/
theorem supported_rank_le_twice {A : Matrix V V K} (hA : IsAlternating A) (hSup : SupportedBy A G) :
    A.rank ≤ 2 * TutteDeficiency.GallaiEdmonds.matchingNumber G := by
  classical
  obtain ⟨_, U, hU, hDet⟩ := alternating_rank_principal hA
  let B : Matrix U U K := A.submatrix (fun x : U => x.val) Subtype.val
  change B.det ≠ 0 at hDet
  have hAlt : IsAlternating B := ⟨fun i j => hA.skew i.val j.val, fun i => hA.diagonal i.val⟩
  have hSupport : SupportedBy B (G.induce (↑U : Set V)) := fun i j h => hSup i.val j.val h
  have hUnit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hDet)
  obtain ⟨M, hM⟩ := perfect_of_supported_injective (G := G.induce (↑U : Set V)) (A := B) hAlt hSupport
    (Matrix.mulVec_injective_of_isUnit hUnit)
  exact hU.symm.trans_le (perfect_supported_order_bound (G := G) U (M := M) hM)

theorem square_minor_rank_le {W : Type*} [Fintype W] (A : Matrix V V K) (f : W → V) :
    (A.submatrix f f).rank ≤ A.rank := by
  let B := A.submatrix f (Equiv.refl V)
  have hB : B.rank ≤ A.rank := Matrix.rank_submatrix_le f (Equiv.refl V) A
  have h := Matrix.rank_submatrix_le f (Equiv.refl W) B.transpose
  change (A.submatrix f f).transpose.rank ≤ B.transpose.rank at h
  rw [Matrix.rank_transpose, Matrix.rank_transpose] at h
  exact h.trans hB

/-- Theorem 19.3, the rank of the Tutte matrix over the rational function field is two times the
maximum matching edge count, over any base field.

Math Workspace anchor: h-452f8b7dbf06d68f -/
theorem tutte_rank [LinearOrder V] (G : SimpleGraph V) :
    (tutteMatrix K G).rank = 2 * TutteDeficiency.GallaiEdmonds.matchingNumber G := by
  classical
  refine le_antisymm (supported_rank_le_twice (tutteMatrix_alternating G) (tutteMatrix_supported G)) ?_
  obtain ⟨M, hM, _, hu, _⟩ := tutte_berge (G := G)
  let U := M.verts.toFinset
  have hU : (U : Set V) = M.verts := Set.coe_toFinset _
  let N : (G.induce (↑U : Set V)).Subgraph :=
    { verts := Set.univ, Adj := fun i j => M.Adj i.val j.val,
      adj_sub := fun h => M.adj_sub h, edge_vert := fun _ => Set.mem_univ _, symm := fun _ _ h => M.symm h }
  have hN : N.IsPerfectMatching := by
    apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
    intro i
    have hi : i.val ∈ M.verts := by rw [← hU]; exact i.property
    obtain ⟨j, hj, huniq⟩ := hM hi
    have hjU : j ∈ U := by
      change j ∈ (U : Set V)
      rw [hU]
      exact M.edge_vert hj.symm
    exact ⟨⟨j, hjU⟩, hj, fun y hy => Subtype.ext (huniq y.val hy)⟩
  let B : Matrix U U (EdgeVariablesField K G) := (tutteMatrix K G).submatrix (fun x : U => x.val) Subtype.val
  have hDet : B.det ≠ 0 := (tutte_principal_det_iff (K := K) (G := G) U).mpr ⟨N, hN⟩
  have hUnit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hDet)
  have hRankMinor := Matrix.rank_of_isUnit B hUnit
  rw [Fintype.card_coe] at hRankMinor
  have hRank : B.rank ≤ (tutteMatrix K G).rank := square_minor_rank_le (tutteMatrix K G) (fun x : U => x.val)
  rw [hRankMinor] at hRank
  have hc := Set.ncard_add_ncard_compl M.verts
  change M.verts.ncard + unmatched M = Nat.card V at hc
  have hCard : U.card = M.verts.ncard := by rw [← hU, Set.ncard_coe_finset]
  rw [matching_number_twice, ← hu]
  omega

end MathLibrary.NetworkFlow.TutteMatrix

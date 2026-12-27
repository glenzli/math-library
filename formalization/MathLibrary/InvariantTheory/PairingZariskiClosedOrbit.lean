import MathLibrary.InvariantTheory.PairingDegeneration
import MathLibrary.InvariantTheory.PairingFactorization
import MathLibrary.InvariantTheory.PairingOrbits
import Mathlib.LinearAlgebra.Matrix.Rank

namespace MathLibrary.InvariantTheory

open Matrix Module

private theorem exists_independent_family_embedding {K ι M : Type*} [Field K] [Fintype ι]
    [AddCommGroup M] [Module K M] (v : ι → M) {k : ℕ}
    (hk : k ≤ finrank K (Submodule.span K (Set.range v))) :
    ∃ e : Fin k ↪ ι, LinearIndependent K (fun i => v (e i)) := by
  classical
  let h := linearIndepOn_empty K v
  let hs := Set.empty_subset (Set.univ : Set ι)
  let s := h.extend hs
  have hind : LinearIndependent K (s.restrict v) :=
    (h.linearIndepOn_extend hs).linearIndependent
  have hspan : Submodule.span K (Set.range (s.restrict v)) =
      Submodule.span K (Set.range v) := by
    rw [Set.range_restrict]
    simpa only [Set.image_univ] using h.span_image_extend_eq_span_image hs
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hind
  change Fintype.card s = finrank K (Submodule.span K (Set.range (s.restrict v))) at hcard
  rw [hspan] at hcard
  let e := (Fin.castLEEmb (hk.trans_eq hcard.symm)).trans (Fintype.equivFin s).symm.toEmbedding
  exact ⟨e.trans (Function.Embedding.subtype _), hind.comp e e.injective⟩

private theorem determinant_ne_zero_of_independent_rows {K : Type*} [Field K] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) K) (h : LinearIndependent K M.row) : M.det ≠ 0 := by
  have htop : (Matrix.toLin' M).range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact h.rank_matrix.trans (Module.finrank_pi K).symm
  obtain ⟨s, hs⟩ := (Matrix.toLin' M).exists_rightInverse_of_surjective htop
  apply Matrix.det_ne_zero_of_right_inverse (B := LinearMap.toMatrix' s)
  rw [← LinearMap.toMatrix'_toLin' M, ← LinearMap.toMatrix'_comp, hs, LinearMap.toMatrix'_id]

/-- Math Workspace anchor: h-51ed921ad74f0792

A matrix has rank at most `r` exactly when every square minor of size `r + 1` vanishes.
The row and column embeddings automatically exclude sizes exceeding either dimension. -/
theorem matrix_rank_le_iff_vanishing_minors {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (M : Matrix m n K) (r : ℕ) :
    M.rank ≤ r ↔ ∀ (rows : Fin (r + 1) ↪ m) (cols : Fin (r + 1) ↪ n),
      (M.submatrix rows cols).det = 0 := by
  constructor
  · intro h rows cols
    by_contra hdet
    have hMinor := (Matrix.linearIndependent_rows_of_det_ne_zero hdet).rank_matrix
    have hSub : (M.submatrix rows cols).rank ≤ M.rank := by
      simpa using Cardinal.toNat_le_toNat (M.lift_cRank_submatrix_le rows cols)
        (Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 K _))
    rw [Fintype.card_fin] at hMinor
    change (M.submatrix rows cols).rank = r + 1 at hMinor
    have hBound := hSub.trans h
    rw [hMinor] at hBound
    exact Nat.not_succ_le_self r hBound
  · intro h
    by_contra hRank
    have hLarge : r + 1 ≤ M.rank := Nat.succ_le_of_lt (Nat.lt_of_not_ge hRank)
    rw [Matrix.rank_eq_finrank_span_cols] at hLarge
    -- First select independent columns, then select independent rows of that rectangular block.
    obtain ⟨cols, hCols⟩ := exists_independent_family_embedding M.col hLarge
    let N := M.submatrix id cols
    have hN : LinearIndependent K N.col := hCols
    have hSize : N.rank = r + 1 := by
      have hCard := linearIndependent_iff_card_eq_finrank_span.mp hN
      change Fintype.card (Fin (r + 1)) =
        finrank K (Submodule.span K (Set.range N.col)) at hCard
      rw [Matrix.rank_eq_finrank_span_cols, ← hCard, Fintype.card_fin]
    have hRowsRank : r + 1 ≤ finrank K (Submodule.span K (Set.range N.row)) := by
      rw [← Matrix.rank_eq_finrank_span_row, hSize]
    obtain ⟨rows, hRows⟩ := exists_independent_family_embedding N.row hRowsRank
    have hSquare : LinearIndependent K (M.submatrix rows cols).row := hRows
    exact determinant_ne_zero_of_independent_rows _ hSquare (h rows cols)

/-- The Zariski topology on field-valued affine points, induced from the prime spectrum of
the polynomial coordinate ring. -/
noncomputable abbrev affine_zariski_topology (K σ : Type*) [Field K] : TopologicalSpace (σ → K) :=
  TopologicalSpace.induced (MvPolynomial.pointToPoint (k := K)) inferInstance

private theorem mem_affine_zariski_closure_iff {K σ : Type*} [Field K]
    {x : σ → K} {S : Set (σ → K)} :
    x ∈ @closure (σ → K) (affine_zariski_topology K σ) S ↔
      x ∈ MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K S) := by
  rw [closure_induced, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    MvPolynomial.vanishingIdeal_pointToPoint]
  constructor
  · intro hx
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mp
      ((PrimeSpectrum.mem_zeroLocus _ _).mp hx hp)
  · intro hx
    exact MvPolynomial.pointToPoint_zeroLocus_le _ ⟨x, hx, rfl⟩

private theorem isClosed_coordinate_matrix_rank_le {K σ m n : Type*}
    [Field K] [Fintype m] [Fintype n] (select : m → n → σ) (r : ℕ) :
    @IsClosed (σ → K) (affine_zariski_topology K σ)
      {x | (Matrix.of fun i j => x (select i j)).rank ≤ r} := by
  letI := affine_zariski_topology K σ
  apply closure_subset_iff_isClosed.mp
  intro x hx
  apply (matrix_rank_le_iff_vanishing_minors _ r).mpr
  intro rows cols
  let P : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial σ K) :=
    Matrix.of fun i j => MvPolynomial.X (select (rows i) (cols j))
  have evalMinor (z : σ → K) :
      MvPolynomial.eval z P.det = ((Matrix.of fun i j => z (select i j)).submatrix rows cols).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    exact MvPolynomial.eval_X _
  have hP : P.det ∈ MvPolynomial.vanishingIdeal K
      {x : σ → K | (Matrix.of fun i j => x (select i j)).rank ≤ r} := by
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [MvPolynomial.aeval_eq_eval, evalMinor]
    exact (matrix_rank_le_iff_vanishing_minors _ r).mp hz rows cols
  have h0 := MvPolynomial.mem_zeroLocus_iff.mp (mem_affine_zariski_closure_iff.mp hx) P.det hP
  rwa [MvPolynomial.aeval_eq_eval, evalMinor] at h0

/-- The matrix-pair fiber with fixed composite, in affine coordinates. -/
def pairing_matrix_fiber {K : Type*} [Field K] {p n q : ℕ} (C : Matrix (Fin q) (Fin p) K) :
    Set (((Fin n × Fin p) ⊕ (Fin q × Fin n)) → K) :=
  {x | let pair := pairing_matrix_coordinates.symm x
       pair.2 * pair.1 = C}

/-- The orbit under the internal change of basis, in the same affine coordinates. -/
def pairing_matrix_orbit {K : Type*} [Field K] {p n q : ℕ}
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K) :
    Set (((Fin n × Fin p) ⊕ (Fin q × Fin n)) → K) :=
  Set.range fun g : (Fin n → K) ≃ₗ[K] (Fin n → K) =>
    pairing_matrix_coordinates
      (LinearMap.toMatrix' g.toLinearMap * A, B * LinearMap.toMatrix' g.symm.toLinearMap)

/-- The fixed-composite fiber is Zariski closed, since each matrix entry of the
composition is a polynomial in the two factors. -/
theorem isClosed_pairing_matrix_fiber {K : Type*} [Field K] {p n q : ℕ}
    (C : Matrix (Fin q) (Fin p) K) :
    @IsClosed _ (affine_zariski_topology K _) (pairing_matrix_fiber (n := n) C) := by
  let σ := (Fin n × Fin p) ⊕ (Fin q × Fin n)
  letI := affine_zariski_topology K σ
  apply closure_subset_iff_isClosed.mp
  intro x hx
  change (pairing_matrix_coordinates.symm x).2 * (pairing_matrix_coordinates.symm x).1 = C
  ext i j
  let P : MvPolynomial σ K := (∑ d : Fin n, MvPolynomial.X (.inr (i, d)) *
    MvPolynomial.X (.inl (d, j))) - MvPolynomial.C (C i j)
  have evalEntry (z : σ → K) : MvPolynomial.eval z P =
      ((pairing_matrix_coordinates.symm z).2 * (pairing_matrix_coordinates.symm z).1) i j -
        C i j := by
    simp only [P, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.mul_apply]
    rfl
  have hP : P ∈ MvPolynomial.vanishingIdeal K (pairing_matrix_fiber (n := n) C) := by
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro z hz
    change (pairing_matrix_coordinates.symm z).2 * (pairing_matrix_coordinates.symm z).1 = C at hz
    rw [MvPolynomial.aeval_eq_eval, evalEntry, hz, sub_self]
  have h0 := MvPolynomial.mem_zeroLocus_iff.mp (mem_affine_zariski_closure_iff.mp hx) P hP
  rw [MvPolynomial.aeval_eq_eval, evalEntry, sub_eq_zero] at h0
  exact h0

variable {K : Type*} [Field K] {p n q : ℕ}

private theorem transformed_pair_preserves_composite_and_ranks
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    let G := LinearMap.toMatrix' g.toLinearMap
    let H := LinearMap.toMatrix' g.symm.toLinearMap
    (B * H) * (G * A) = B * A ∧ (G * A).rank = A.rank ∧ (B * H).rank = B.rank := by
  let G := LinearMap.toMatrix' g.toLinearMap
  let H := LinearMap.toMatrix' g.symm.toLinearMap
  have hHG : H * G = 1 := by
    dsimp only [H, G]
    rw [← LinearMap.toMatrix'_comp, g.symm_comp, LinearMap.toMatrix'_id]
  refine ⟨?_, Matrix.rank_mul_eq_right_of_isUnit_det G A (Matrix.isUnit_det_of_left_inverse hHG),
    Matrix.rank_mul_eq_left_of_isUnit_det H B (Matrix.isUnit_det_of_right_inverse hHG)⟩
  change (B * H) * (G * A) = B * A
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc H G A, hHG, Matrix.one_mul]

private theorem matrix_minimal_pair_mem_orbit
    (A A' : Matrix (Fin n) (Fin p) K) (B B' : Matrix (Fin q) (Fin n) K)
    (hComp : B' * A' = B * A)
    (hA : A.rank = (B * A).rank) (hB : B.rank = (B * A).rank)
    (hA' : A'.rank = (B * A).rank) (hB' : B'.rank = (B * A).rank) :
    pairing_matrix_coordinates (A', B') ∈ pairing_matrix_orbit A B := by
  obtain ⟨g, hgA, hgB⟩ := rank_minimal_pairings_same_orbit
    (Matrix.toLin' A) (Matrix.toLin' A') (Matrix.toLin' B) (Matrix.toLin' B')
    (Matrix.toLin' (B * A)) (Matrix.toLin'_mul B A).symm
    (by rw [← Matrix.toLin'_mul, hComp]) hA hA' hB hB'
  have hBinv : (Matrix.toLin' B).comp g.symm.toLinearMap = Matrix.toLin' B' := by
    rw [← hgB, LinearMap.comp_assoc, g.comp_symm, LinearMap.comp_id]
  have hGA : LinearMap.toMatrix' g.toLinearMap * A = A' := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hgA, LinearMap.toMatrix'_toLin']
  have hBH : B * LinearMap.toMatrix' g.symm.toLinearMap = B' := by
    rw [← LinearMap.toMatrix'_toLin' B, ← LinearMap.toMatrix'_comp, hBinv, LinearMap.toMatrix'_toLin']
  refine ⟨g, ?_⟩
  change pairing_matrix_coordinates
    (LinearMap.toMatrix' g.toLinearMap * A, B * LinearMap.toMatrix' g.symm.toLinearMap) = _
  rw [hGA, hBH]

/-- Math Workspace anchor: h-51ed921ad74f0792

The orbit of a minimal-rank pair is the fixed-composite fiber cut out by the two
rank upper bounds. -/
theorem pairing_minimal_orbit_eq_rank_locus
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    (hA : A.rank = (B * A).rank) (hB : B.rank = (B * A).rank) :
    pairing_matrix_orbit A B = pairing_matrix_fiber (n := n) (B * A) ∩
      {x | (pairing_matrix_coordinates.symm x).1.rank ≤ (B * A).rank ∧
        (pairing_matrix_coordinates.symm x).2.rank ≤ (B * A).rank} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    have ⟨hComp, hLeft, hRight⟩ := transformed_pair_preserves_composite_and_ranks A B g
    simp only [Set.mem_inter_iff, pairing_matrix_fiber, Set.mem_setOf_eq, Equiv.symm_apply_apply]
    exact ⟨hComp, (hLeft.trans hA).le, (hRight.trans hB).le⟩
  · rintro ⟨hComp, hLeft, hRight⟩
    let pair := pairing_matrix_coordinates.symm x
    change pair.2 * pair.1 = B * A at hComp
    change pair.1.rank ≤ (B * A).rank at hLeft
    change pair.2.rank ≤ (B * A).rank at hRight
    have hA' : pair.1.rank = (B * A).rank :=
      hLeft.antisymm (hComp ▸ Matrix.rank_mul_le_right pair.2 pair.1)
    have hB' : pair.2.rank = (B * A).rank :=
      hRight.antisymm (hComp ▸ Matrix.rank_mul_le_left pair.2 pair.1)
    have hMem := matrix_minimal_pair_mem_orbit A pair.1 B pair.2 hComp hA hB hA' hB'
    change pairing_matrix_coordinates pair ∈ pairing_matrix_orbit A B at hMem
    simpa only [pair, Equiv.apply_symm_apply] using hMem

/-- Math Workspace anchor: h-51ed921ad74f0792

The minimal-rank orbit in a fixed-composite fiber is Zariski closed. -/
theorem isClosed_rank_minimal_pairing_orbit
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    (hA : A.rank = (B * A).rank) (hB : B.rank = (B * A).rank) :
    @IsClosed _ (affine_zariski_topology K _) (pairing_matrix_orbit A B) := by
  letI := affine_zariski_topology K ((Fin n × Fin p) ⊕ (Fin q × Fin n))
  rw [pairing_minimal_orbit_eq_rank_locus A B hA hB]
  exact (isClosed_pairing_matrix_fiber (n := n) (B * A)).inter
    ((isClosed_coordinate_matrix_rank_le (fun (i : Fin n) (j : Fin p) =>
      Sum.inl (i, j) : Fin n → Fin p → (Fin n × Fin p) ⊕ (Fin q × Fin n)) (B * A).rank).inter
      (isClosed_coordinate_matrix_rank_le (fun (i : Fin q) (j : Fin n) =>
        Sum.inr (i, j) : Fin q → Fin n → (Fin n × Fin p) ⊕ (Fin q × Fin n)) (B * A).rank))

private theorem change_basis_preserves_pairing_orbit_closure
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) {x : ((Fin n × Fin p) ⊕ (Fin q × Fin n)) → K}
    (hx : x ∈ @closure _ (affine_zariski_topology K _) (pairing_matrix_orbit A B)) :
    pairing_matrix_coordinates (LinearMap.toMatrix' g.toLinearMap * (pairing_matrix_coordinates.symm x).1,
      (pairing_matrix_coordinates.symm x).2 * LinearMap.toMatrix' g.symm.toLinearMap) ∈
      @closure _ (affine_zariski_topology K _) (pairing_matrix_orbit A B) := by
  let σ := (Fin n × Fin p) ⊕ (Fin q × Fin n)
  let G := LinearMap.toMatrix' g.toLinearMap
  let H := LinearMap.toMatrix' g.symm.toLinearMap
  let T (z : σ → K) := pairing_matrix_coordinates
    (G * (pairing_matrix_coordinates.symm z).1, (pairing_matrix_coordinates.symm z).2 * H)
  change T x ∈ @closure _ (affine_zariski_topology K _) (pairing_matrix_orbit A B)
  have hMaps : Set.MapsTo T (pairing_matrix_orbit A B) (pairing_matrix_orbit A B) := by
    intro z hz
    obtain ⟨h, rfl⟩ := hz
    refine ⟨h.trans g, ?_⟩
    change pairing_matrix_coordinates
      (LinearMap.toMatrix' (g.toLinearMap.comp h.toLinearMap) * A,
        B * LinearMap.toMatrix' (h.symm.toLinearMap.comp g.symm.toLinearMap)) =
      T (pairing_matrix_coordinates
        (LinearMap.toMatrix' h.toLinearMap * A, B * LinearMap.toMatrix' h.symm.toLinearMap))
    simp only [T, Equiv.symm_apply_apply, LinearMap.toMatrix'_comp, Matrix.mul_assoc, G, H]
  -- Substitution of the transformed coordinates preserves the orbit’s vanishing ideal.
  let PA : Matrix (Fin n) (Fin p) (MvPolynomial σ K) := Matrix.of fun i j =>
    ∑ d : Fin n, MvPolynomial.C (G i d) * MvPolynomial.X (.inl (d, j))
  let PB : Matrix (Fin q) (Fin n) (MvPolynomial σ K) := Matrix.of fun i j =>
    ∑ d : Fin n, MvPolynomial.X (.inr (i, d)) * MvPolynomial.C (H d j)
  let pol := pairing_matrix_coordinates (PA, PB)
  have evalCoordinates (z : σ → K) : (fun i => MvPolynomial.eval z (pol i)) = T z := by
    funext ij
    rcases ij with ⟨i, j⟩ | ⟨i, j⟩
    · change MvPolynomial.eval z (PA i j) = (G * (pairing_matrix_coordinates.symm z).1) i j
      simp only [PA, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.mul_apply]
      rfl
    · change MvPolynomial.eval z (PB i j) = ((pairing_matrix_coordinates.symm z).2 * H) i j
      simp only [PB, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.mul_apply]
      rfl
  have evalSubstitution (z : σ → K) (f : MvPolynomial σ K) :
      MvPolynomial.aeval z (MvPolynomial.eval₂ MvPolynomial.C pol f) =
        MvPolynomial.aeval (T z) f := by
    have coeff : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id K := by
      ext k
      simp
    change MvPolynomial.eval z (MvPolynomial.eval₂ MvPolynomial.C pol f) = MvPolynomial.eval (T z) f
    rw [MvPolynomial.eval_eval₂, coeff, evalCoordinates]
    rfl
  apply mem_affine_zariski_closure_iff.mpr
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro f hf
  have hPic : MvPolynomial.eval₂ MvPolynomial.C pol f ∈
      MvPolynomial.vanishingIdeal K (pairing_matrix_orbit A B) := by
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [evalSubstitution]
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hf _ (hMaps hz)
  have h0 := MvPolynomial.mem_zeroLocus_iff.mp (mem_affine_zariski_closure_iff.mp hx) _ hPic
  rwa [evalSubstitution] at h0

private theorem exists_minimal_matrix_pair (C : Matrix (Fin q) (Fin p) K)
    (h : C.rank ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K),
      B * A = C ∧ A.rank = C.rank ∧ B.rank = C.rank := by
  have hC : finrank K (Matrix.toLin' C).range ≤ finrank K (Fin n → K) := by
    simpa only [Matrix.toLin'_apply', Matrix.rank, Module.finrank_pi, Fintype.card_fin] using h
  obtain ⟨A, B, hBA, hA, hB⟩ :=
    exists_rank_minimal_pairing_factorization (V := Fin n → K) (Matrix.toLin' C) hC
  have rankToMatrix {m n : ℕ} (f : (Fin n → K) →ₗ[K] (Fin m → K)) :
      (LinearMap.toMatrix' f).rank = finrank K f.range :=
    congrArg (fun g : (Fin n → K) →ₗ[K] (Fin m → K) => finrank K g.range)
      (Matrix.toLin'_toMatrix' f)
  refine ⟨LinearMap.toMatrix' A, LinearMap.toMatrix' B, ?_,
    (rankToMatrix A).trans hA, (rankToMatrix B).trans hB⟩
  rw [← LinearMap.toMatrix'_comp B A, hBA, LinearMap.toMatrix'_toLin']

/-- Math Workspace anchor: h-51ed921ad74f0792

In each feasible fiber the minimal-rank pairs form a closed orbit. This entire orbit
lies in the closure of every orbit in that fiber, and it is the unique closed one. -/
theorem pairing_fiber_has_unique_closed_orbit [Infinite K]
    (C : Matrix (Fin q) (Fin p) K) (h : C.rank ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K),
      B * A = C ∧ A.rank = C.rank ∧ B.rank = C.rank ∧
        @IsClosed _ (affine_zariski_topology K _) (pairing_matrix_orbit A B) ∧
        ∀ (A' : Matrix (Fin n) (Fin p) K) (B' : Matrix (Fin q) (Fin n) K), B' * A' = C →
          pairing_matrix_orbit A B ⊆ @closure _ (affine_zariski_topology K _) (pairing_matrix_orbit A' B') ∧
          (@IsClosed _ (affine_zariski_topology K _) (pairing_matrix_orbit A' B') ↔
            pairing_matrix_orbit A' B' = pairing_matrix_orbit A B) := by
  letI := affine_zariski_topology K ((Fin n × Fin p) ⊕ (Fin q × Fin n))
  obtain ⟨A, B, hComp, hA, hB⟩ := exists_minimal_matrix_pair C h
  have hAm : A.rank = (B * A).rank := by rwa [hComp]
  have hBm : B.rank = (B * A).rank := by rwa [hComp]
  have hClosed := isClosed_rank_minimal_pairing_orbit A B hAm hBm
  refine ⟨A, B, hComp, hA, hB, hClosed, ?_⟩
  intro A' B' hComp'
  obtain ⟨A₀, B₀, h0, h0A, h0B, hEndpoint⟩ := pairing_rank_minimal_in_zariski_orbit_closure A' B'
  have h0Am : A₀.rank = (B₀ * A₀).rank := by rwa [h0]
  have h0Bm : B₀.rank = (B₀ * A₀).rank := by rwa [h0]
  have same : pairing_matrix_orbit A₀ B₀ = pairing_matrix_orbit A B := by
    rw [pairing_minimal_orbit_eq_rank_locus _ _ h0Am h0Bm,
      pairing_minimal_orbit_eq_rank_locus _ _ hAm hBm, h0, hComp', hComp]
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [← same] at hy
    obtain ⟨g, rfl⟩ := hy
    simpa only [Equiv.symm_apply_apply] using
      change_basis_preserves_pairing_orbit_closure A' B' g hEndpoint
  · constructor
    · intro hClosed'
      have hm := (closure_subset_iff_isClosed.mpr hClosed') hEndpoint
      obtain ⟨g, hg⟩ := hm
      have ⟨_, left, right⟩ := transformed_pair_preserves_composite_and_ranks A' B' g
      have heq : (LinearMap.toMatrix' g.toLinearMap * A',
          B' * LinearMap.toMatrix' g.symm.toLinearMap) = (A₀, B₀) :=
        pairing_matrix_coordinates.injective hg
      have hA' := left.symm.trans ((congrArg (fun P =>
        Matrix.rank (Prod.fst P)) heq).trans h0A)
      have hB' := right.symm.trans ((congrArg (fun P =>
        Matrix.rank (Prod.snd P)) heq).trans h0B)
      rw [pairing_minimal_orbit_eq_rank_locus A' B' hA' hB',
        pairing_minimal_orbit_eq_rank_locus A B hAm hBm, hComp', hComp]
    · intro hs
      rw [hs]
      exact hClosed

private theorem pairing_matrix_orbit_subset_fiber
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K) :
    pairing_matrix_orbit A B ⊆ pairing_matrix_fiber (n := n) (B * A) := by
  rintro x ⟨g, rfl⟩
  have ⟨hc, _, _⟩ := transformed_pair_preserves_composite_and_ranks A B g
  simpa only [pairing_matrix_fiber, Set.mem_setOf_eq, Equiv.symm_apply_apply] using hc

/-- Math Workspace anchor: h-51ed921ad74f0792

The closed fiber has its induced topology, so an orbit is relatively closed precisely
when it is closed in the matrix-pair space. -/
theorem pairing_orbit_closed_in_fiber_iff
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K) :
    letI := affine_zariski_topology K ((Fin n × Fin p) ⊕ (Fin q × Fin n))
    IsClosed (Subtype.val ⁻¹' pairing_matrix_orbit A B :
      Set (pairing_matrix_fiber (n := n) (B * A))) ↔ IsClosed (pairing_matrix_orbit A B) := by
  letI := affine_zariski_topology K ((Fin n × Fin p) ⊕ (Fin q × Fin n))
  have hs := (isClosed_pairing_matrix_fiber (n := n) (B * A)).isClosedEmbedding_subtypeVal
  apply (hs.isClosed_iff_preimage_isClosed ?_).symm
  rw [Subtype.range_val]
  exact pairing_matrix_orbit_subset_fiber A B

end MathLibrary.InvariantTheory

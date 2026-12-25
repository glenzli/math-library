import MathLibrary.LinearAlgebra.Majorization
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Schur–Horn and projection traces

Chapter 26 of the linear algebra book. The weights in the projection gap are read in a
unit eigenbasis, and repeated eigenvalues contribute zero at the threshold.
-/

open BigOperators Matrix MathLibrary.LinearAlgebra.Majorization

namespace MathLibrary.LinearAlgebra.SchurHorn


/-- Symmetry and idempotence characterize real orthogonal projections. -/
def IsProjection {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P

private theorem prefix_sum_ones {n k : ℕ} (hk : k ≤ n) :
    prefix_sum (fun _ : Fin n => (1 : ℝ)) k = k := by
  simp [prefix_sum, Fin.card_filter_val_lt, Nat.min_eq_right hk]

/-- Subset formulation of majorization when the target `spectrum` is already nonincreasing. -/
def MajorizedBySorted {n : ℕ} (d spectrum : Fin n → ℝ) : Prop :=
  (∀ s : Finset (Fin n), ∑ i ∈ s, d i ≤ prefix_sum spectrum s.card) ∧
    (∑ i, d i) = ∑ i, spectrum i

private theorem weighted_gap_point {n k : ℕ} (spectrum a : Fin n → ℝ) (hspectrum : Antitone spectrum)
    (hk : 0 < k) (hkn : k ≤ n) (i : Fin n) :
    let t := spectrum ⟨k - 1, by omega⟩
    (spectrum i - t) * ((if i.val < k then 1 else 0) - a i) =
      (if t < spectrum i then (spectrum i - t) * (1 - a i) else 0) +
        if spectrum i < t then (t - spectrum i) * a i else 0 := by
  dsimp only
  let j : Fin n := ⟨k - 1, by omega⟩
  change (spectrum i - spectrum j) * ((if i.val < k then 1 else 0) - a i) = _
  by_cases hi : i.val < k
  · have hj : i ≤ j := by change i.val ≤ k - 1; omega
    have hle := hspectrum hj
    rw [if_pos hi, if_neg (not_lt_of_ge hle), add_zero]
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [if_pos hlt]
    · simp [show spectrum i = spectrum j from heq.symm, j]
  · have hj : j ≤ i := by change k - 1 ≤ i.val; omega
    have hle := hspectrum hj
    rw [if_neg hi, if_neg (not_lt_of_ge hle), zero_add]
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [if_pos hlt]
      ring
    · simp [show spectrum i = spectrum j from heq, j]

/-- The exact loss from assigning total weight `k` to a decreasing spectrum, as split at
`spectrum[k-1]` in the proof of Proposition 26.2. -/
theorem weighted_gap {n k : ℕ} (spectrum a : Fin n → ℝ) (hspectrum : Antitone spectrum)
    (hk : 0 < k) (hkn : k ≤ n) (ha : ∑ i, a i = (k : ℝ)) :
    let t := spectrum ⟨k - 1, by omega⟩
    prefix_sum spectrum k - ∑ i, spectrum i * a i =
      (∑ i ∈ Finset.univ.filter (fun i => t < spectrum i), (spectrum i - t) * (1 - a i)) +
        ∑ i ∈ Finset.univ.filter (fun i => spectrum i < t), (t - spectrum i) * a i := by
  dsimp only
  let t := spectrum ⟨k - 1, by omega⟩
  have hb : (∑ i : Fin n, if i.val < k then (1 : ℝ) else 0) = k := by
    simpa [prefix_sum, Finset.sum_filter] using (prefix_sum_ones (n := n) hkn)
  calc
    _ = ∑ i : Fin n, (spectrum i - t) * ((if i.val < k then 1 else 0) - a i) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, hb,
        prefix_sum, Finset.sum_filter]
      simp only [mul_ite, mul_one, mul_zero]
      ring
    _ = _ := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => weighted_gap_point spectrum a hspectrum hk hkn i)

/-- Weighted projection bound and equality conditions at the kth eigenvalue. -/
theorem weighted_bound_eq_iff {n k : ℕ} (spectrum a : Fin n → ℝ) (hspectrum : Antitone spectrum)
    (hk : 0 < k) (hkn : k ≤ n) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (ha : ∑ i, a i = (k : ℝ)) :
    let t := spectrum ⟨k - 1, by omega⟩
    (∑ i, spectrum i * a i) ≤ prefix_sum spectrum k ∧
      ((∑ i, spectrum i * a i) = prefix_sum spectrum k ↔
        (∀ i, t < spectrum i → a i = 1) ∧ (∀ i, spectrum i < t → a i = 0)) := by
  dsimp only
  let t := spectrum ⟨k - 1, by omega⟩
  let s := Finset.univ.filter (fun i => t < spectrum i)
  let r := Finset.univ.filter (fun i => spectrum i < t)
  have hs : ∀ i ∈ s, 0 ≤ (spectrum i - t) * (1 - a i) := by
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr ((Finset.mem_filter.mp hi).2.le)) (sub_nonneg.mpr (ha1 i))
  have hr : ∀ i ∈ r, 0 ≤ (t - spectrum i) * a i := by
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr ((Finset.mem_filter.mp hi).2.le)) (ha0 i)
  have hgap : prefix_sum spectrum k - ∑ i, spectrum i * a i =
      (∑ i ∈ s, (spectrum i - t) * (1 - a i)) + ∑ i ∈ r, (t - spectrum i) * a i :=
    weighted_gap spectrum a hspectrum hk hkn ha
  have hs0 := Finset.sum_nonneg hs
  have hr0 := Finset.sum_nonneg hr
  refine ⟨sub_nonneg.mp (hgap ▸ add_nonneg hs0 hr0), ?_⟩
  constructor
  · intro heq
    have hzero := hgap
    rw [heq, sub_self] at hzero
    have hs1 : ∑ i ∈ s, (spectrum i - t) * (1 - a i) = 0 := by linarith
    have hr1 : ∑ i ∈ r, (t - spectrum i) * a i = 0 := by linarith
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hc := (Finset.sum_eq_zero_iff_of_nonneg hs).mp hs1 i (by simpa [s] using hi)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hi.ne'))).symm
    · have hc := (Finset.sum_eq_zero_iff_of_nonneg hr).mp hr1 i (by simpa [r] using hi)
      exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hi.ne')
  · rintro ⟨hs1, hr1⟩
    have hs2 : ∑ i ∈ s, (spectrum i - t) * (1 - a i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hs1 i (Finset.mem_filter.mp hi).2]
    have hr2 : ∑ i ∈ r, (t - spectrum i) * a i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [hr1 i (Finset.mem_filter.mp hi).2]
    linarith

private theorem weighted_bound {n k : ℕ} (spectrum a : Fin n → ℝ) (hspectrum : Antitone spectrum)
    (hkn : k ≤ n) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (ha : ∑ i, a i = (k : ℝ)) : (∑ i, spectrum i * a i) ≤ prefix_sum spectrum k := by
  by_cases hk : 0 < k
  · exact (weighted_bound_eq_iff spectrum a hspectrum hk hkn ha0 ha1 ha).1
  · have hk0 : k = 0 := by omega
    subst k
    have hz (i : Fin n) : a i = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha0 j)).mp
        (show (∑ j : Fin n, a j) = 0 by simpa using ha) i (Finset.mem_univ i)
    simp [prefix_sum, hz]

/-- Entrywise squares of a real orthogonal matrix are doubly stochastic. -/
theorem squares_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup _ ℝ) :
    ((fun i j => Q i j ^ 2) : Matrix ι ι ℝ) ∈ doublyStochastic ℝ ι := by
  refine mem_doublyStochastic_iff_sum.mpr ?_
  refine ⟨fun i j => sq_nonneg _, fun i => ?_, fun j => ?_⟩
  · simpa [Matrix.mul_apply, pow_two] using congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ) i) i
  · simpa [Matrix.mul_apply, pow_two] using congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ) j) j

/-- Each diagonal entry of the conjugate is the weighted eigenvalue average in line 11. -/
theorem diag_orthogonal_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (spectrum : ι → ℝ) (i : ι) :
    (Q * Matrix.diagonal spectrum * Qᵀ) i i = ∑ j, Q i j ^ 2 * spectrum j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Matrix.mul_apply, Matrix.mul_diagonal]
    ring

/-- Necessity in the real Schur–Horn theorem, including the bound for every specified subset. -/
theorem majorized_of_orthogonal_diagonal {n : ℕ} (spectrum : Fin n → ℝ) (hspectrum : Antitone spectrum)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup _ ℝ) :
    MajorizedBySorted (Matrix.diag (Q * Matrix.diagonal spectrum * Qᵀ)) spectrum := by
  have hsq := mem_doublyStochastic_iff_sum.mp (squares_mem_doublyStochastic hQ)
  have hv (s : Finset (Fin n)) :
      ∑ j, spectrum j * (∑ i ∈ s, Q i j ^ 2) = ∑ i ∈ s, (Q * Matrix.diagonal spectrum * Qᵀ) i i := by
    simp_rw [diag_orthogonal_conjugate, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_comm]
  constructor
  · intro s
    let a (j : Fin n) : ℝ := ∑ i ∈ s, Q i j ^ 2
    have h0 (i : Fin n) : 0 ≤ a i := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 (i : Fin n) : a i ≤ 1 := by
      have hs : a i ≤ ∑ j, Q j i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => sq_nonneg _)
      exact hs.trans_eq (hsq.2.2 i)
    have ht : ∑ i, a i = (s.card : ℝ) := by
      change (∑ j, ∑ i ∈ s, Q i j ^ 2) = _
      rw [Finset.sum_comm]
      simp only [hsq.2.1, Finset.sum_const, nsmul_eq_mul, mul_one]
    change ∑ i ∈ s, (Q * Matrix.diagonal spectrum * Qᵀ) i i ≤ _
    rw [← hv s]
    exact weighted_bound spectrum a hspectrum (by simpa using Finset.card_le_univ s) h0 h1 ht
  · change ∑ i, (Q * Matrix.diagonal spectrum * Qᵀ) i i = _
    rw [← hv Finset.univ]
    simp only [hsq.2.2, mul_one]


/-- The columns of a real orthonormal eigenbasis supply the ordinary orthogonal diagonalization. -/
theorem exists_orthogonal_diagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ Q : Matrix ι ι ℝ, Q ∈ Matrix.orthogonalGroup ι ℝ ∧
      A = Q * Matrix.diagonal hA.eigenvalues * Qᵀ := by
  let Q : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hQ : Q ∈ Matrix.orthogonalGroup ι ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa [Q, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  refine ⟨Q, hQ, ?_⟩
  simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem

/-- An orthogonal basis change preserves the projection identities. -/
theorem projection_orthogonal_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q P : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (hP : IsProjection P) :
    IsProjection (Q * P * Qᵀ) := by
  have hleft := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.1, mul_assoc]
  · calc
      _ = Q * ((P * (Qᵀ * Q)) * P) * Qᵀ := by noncomm_ring
      _ = Q * P * Qᵀ := by rw [hleft, mul_one, hP.2]

private theorem one_sub_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) : IsProjection (1 - P) := by
  refine ⟨by simp [hP.1], ?_⟩
  rw [sub_mul, one_mul, mul_sub, mul_one, hP.2, sub_self, sub_zero]

/-- A projection diagonal is the squared length of the corresponding column. -/
theorem projection_diagonal_eq_sum_sq {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : IsProjection P) (i : ι) : P i i = ∑ j, P j i ^ 2 := by
  have h : Pᵀ * P = P := by rw [hP.1, hP.2]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
    (congr_fun (congr_fun h i) i).symm

/-- Every diagonal entry of a real orthogonal projection lies in `[0,1]`. -/
theorem projection_diagonal_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) (i : ι) : P i i ∈ Set.Icc 0 1 := by
  constructor
  · rw [projection_diagonal_eq_sum_sq hP]
    exact Finset.sum_nonneg fun j _ => sq_nonneg (P j i)
  · apply sub_nonneg.mp
    have hnon : 0 ≤ (1 - P : Matrix ι ι ℝ) i i := by
      rw [projection_diagonal_eq_sum_sq (one_sub_projection hP)]
      exact Finset.sum_nonneg fun j _ => sq_nonneg ((1 - P) j i)
    simpa using hnon

/-- A zero projection diagonal entry is equivalent to the entire corresponding column vanishing. -/
theorem projection_diagonal_zero_iff {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : IsProjection P) (i : ι) : P i i = 0 ↔ P.col i = 0 := by
  constructor
  · intro h
    rw [projection_diagonal_eq_sum_sq hP] at h
    ext j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (P j i))).mp
      h j (Finset.mem_univ j)
    simpa [Matrix.col, sq_eq_zero_iff] using hz
  · intro h
    exact congr_fun h i

/-- A unit projection diagonal entry is equivalent to fixing the coordinate vector. -/
theorem projection_diagonal_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) (i : ι) :
    P i i = 1 ↔ P.col i = Pi.single i 1 := by
  have h (j : ι) : (1 - P : Matrix ι ι ℝ).col i j = (Pi.single i (1 : ℝ) : ι → ℝ) j - P.col i j := by
    simp only [Matrix.col, Pi.single_apply]
    split_ifs <;> simp_all [eq_comm]
  constructor
  · intro hp
    have hz : (1 - P : Matrix ι ι ℝ) i i = 0 := by simp [hp]
    have hc := (projection_diagonal_zero_iff (one_sub_projection hP) i).mp hz
    ext j
    have hj := congr_fun hc j
    rw [h] at hj
    exact (sub_eq_zero.mp hj).symm
  · intro hc
    simpa [Matrix.col] using congr_fun hc i

private theorem conjugate_adjoint_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (A B : Matrix ι ι ℝ) :
    (Q * A * Qᵀ) * (Q * B * Qᵀ) = Q * (A * B) * Qᵀ := by
  calc
    _ = Q * ((A * (Qᵀ * Q)) * B) * Qᵀ := by noncomm_ring
    _ = _ := by rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp hQ, mul_one]

private theorem conj_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (A : Matrix ι ι ℝ) :
    Matrix.trace (Q * A * Qᵀ) = A.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ, one_mul]

private theorem conj_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (Q * A * Qᵀ).rank = A.rank := by
  have hp := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ)
  rw [Matrix.det_mul, Matrix.det_one] at hp
  have hnon : Q.det * Qᵀ.det ≠ 0 := by rw [hp]; exact one_ne_zero
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hnon
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr h₂),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr h₁)]

private theorem conj_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) :
    Function.Injective (fun A : Matrix ι ι ℝ => Q * A * Qᵀ) := by
  intro A B h
  have hQR := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hundo (C : Matrix ι ι ℝ) : Qᵀ * (Q * C * Qᵀ) * Q = C := by
    calc
      _ = (Qᵀ * Q) * C * (Qᵀ * Q) := by noncomm_ring
      _ = _ := by rw [hQR, one_mul, mul_one]
  simpa only [hundo] using congr_arg (fun C => Qᵀ * C * Q) h

private theorem projection_eigenvalues_01 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) (hh : P.IsHermitian) (i : ι) :
    hh.eigenvalues i = 0 ∨ hh.eigenvalues i = 1 := by
  obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diagonalization hh
  let f := hh.eigenvalues
  have heq : Matrix.diagonal f * Matrix.diagonal f = Matrix.diagonal f := by
    apply conj_injective hQ
    change Q * (Matrix.diagonal f * Matrix.diagonal f) * Qᵀ = Q * Matrix.diagonal f * Qᵀ
    change P = Q * Matrix.diagonal f * Qᵀ at hdiag
    rw [← conjugate_adjoint_product hQ, ← hdiag, hP.2]
  have hi : f i * f i = f i := by
    simpa [Matrix.diagonal_mul_diagonal] using congr_fun (congr_fun heq i) i
  have hz : f i * (f i - 1) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
  exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp

/-- A real orthogonal projection has trace equal to its rank, including zero rank. -/
theorem projection_trace_eq_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) : P.trace = P.rank := by
  have hh : P.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hP.1
  let f := hh.eigenvalues
  classical
  have hchar (i : ι) : f i = if f i ≠ 0 then 1 else 0 := by
    rcases projection_eigenvalues_01 hP hh i with h | h <;> simp [f, h]
  rw [hh.trace_eq_sum_eigenvalues, hh.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  change ∑ i, f i = ((Finset.univ.filter (fun i => f i ≠ 0)).card : ℝ)
  calc
    ∑ i, f i = ∑ i, if f i ≠ 0 then (1 : ℝ) else 0 := Finset.sum_congr rfl fun i _ => hchar i
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Span of the given coordinate axes, expressed using the ordinary `Pi` basis. -/
noncomputable def coordinateSpan {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Set ι) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (Pi.basisFun ℝ ι '' s)

private theorem mem_coordinateSpan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Set ι) (x : ι → ℝ) : x ∈ coordinateSpan s ↔ ∀ i, i ∉ s → x i = 0 := by
  rw [coordinateSpan, Module.Basis.mem_span_image]
  constructor
  · intro hs i hi
    by_contra h
    apply hi (hs ?_)
    simpa [Pi.basisFun_repr, Finsupp.mem_support_iff] using h
  · intro hs i hi
    by_contra h
    have hz := hs i h
    simp [Pi.basisFun_repr, Finsupp.mem_support_iff, hz] at hi

private theorem mulVec_fixes_iff_mem_range {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) (x : ι → ℝ) :
    P *ᵥ x = x ↔ x ∈ LinearMap.range P.mulVecLin := by
  constructor
  · exact fun h => ⟨x, h⟩
  · rintro ⟨y, rfl⟩
    change P *ᵥ (P *ᵥ y) = P *ᵥ y
    rw [Matrix.mulVec_mulVec, hP.2]

private theorem projection_range_lower_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) (s : Set ι) :
    coordinateSpan s ≤ LinearMap.range P.mulVecLin ↔ ∀ i ∈ s, P i i = 1 := by
  rw [coordinateSpan, Submodule.span_le, Set.image_subset_iff]
  simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [← mulVec_fixes_iff_mem_range hP, Pi.basisFun_apply, Matrix.mulVec_single_one,
    projection_diagonal_one_iff hP]

private theorem projection_range_upper_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) (s : Set ι) :
    LinearMap.range P.mulVecLin ≤ coordinateSpan s ↔ ∀ i, i ∉ s → P i i = 0 := by
  constructor
  · intro h i hi
    have hz := (mem_coordinateSpan s (P *ᵥ Pi.single i 1)).mp
      (h (LinearMap.mem_range_self _ _)) i hi
    simpa [Matrix.mulVec_single_one, Matrix.col] using hz
  · rintro h _ ⟨x, rfl⟩
    refine (mem_coordinateSpan s _).mpr fun i hi => ?_
    have hcol := (projection_diagonal_zero_iff hP i).mp (h i hi)
    change ∑ j, P i j * x j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    have hp := congr_fun (congr_fun hP.1 j) i
    simp only [Matrix.transpose_apply] at hp
    rw [hp, show P j i = 0 from congr_fun hcol j, zero_mul]

/-- Proposition 26.2 in an orthonormal eigenbasis. The two spans include exactly the axes above
and at least at the kth eigenvalue, so interior repetitions leave the entire equal-value freedom. -/
theorem projection_trace_bound_eq_iff {n k : ℕ} (spectrum : Fin n → ℝ) (hs : Antitone spectrum)
    (hk : 0 < k) (hkn : k ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsProjection P) (hrank : P.rank = k) :
    let t := spectrum ⟨k - 1, by omega⟩
    Matrix.trace (Matrix.diagonal spectrum * P) ≤ prefix_sum spectrum k ∧
      (Matrix.trace (Matrix.diagonal spectrum * P) = prefix_sum spectrum k ↔
        coordinateSpan {i | t < spectrum i} ≤ LinearMap.range P.mulVecLin ∧
          LinearMap.range P.mulVecLin ≤ coordinateSpan {i | t ≤ spectrum i}) := by
  have hsum : (∑ i, P i i) = (k : ℝ) := by
    change P.trace = _
    rw [projection_trace_eq_rank hP, hrank]
  have h := weighted_bound_eq_iff spectrum (fun i => P i i) hs hk hkn
    (fun i => (projection_diagonal_mem_Icc hP i).1) (fun i => (projection_diagonal_mem_Icc hP i).2) hsum
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, projection_range_lower_iff hP,
    projection_range_upper_iff hP, Set.mem_setOf_eq, not_le] using h




/-- The trace of the orthogonal compression to the specified coordinate axes equals the
sum of exactly those diagonal entries. -/
theorem compression_trace_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (s : Finset ι) :
    (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).trace = ∑ i ∈ s, A i i := by
  exact (Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => A i i)).symm

/-- The weak prefix bound for the trace of the compression to any designated coordinates. -/
theorem compression_trace_le_prefix {n : ℕ} (spectrum : Fin n → ℝ) (hs : Antitone spectrum)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (s : Finset (Fin n)) :
    ((Q * Matrix.diagonal spectrum * Qᵀ).submatrix (Subtype.val : s → Fin n)
      (Subtype.val : s → Fin n)).trace ≤ prefix_sum spectrum s.card := by
  rw [compression_trace_eq_sum]
  exact (majorized_of_orthogonal_diagonal spectrum hs hQ).1 s

/-- The projection diagonal is the squared Euclidean norm of the image of the unit
coordinate vector in Proposition 26.2. -/
theorem projection_diagonal_eq_sq_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : IsProjection P) (i : ι) :
    P i i = ‖(WithLp.toLp 2 (P *ᵥ Pi.single i 1) : EuclideanSpace ℝ ι)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Matrix.mulVec_single_one]
  exact projection_diagonal_eq_sum_sq hP i

/-- Project onto the first `k` coordinate axes. -/
def initialProjection (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if i.val < k then 1 else 0

private theorem initialProjection_isProjection (n k : ℕ) : IsProjection (initialProjection n k) := by
  refine ⟨Matrix.diagonal_transpose _, ?_⟩
  rw [initialProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h : i.val < k <;> simp [h]

private theorem initialProjection_rank {n k : ℕ} (hkn : k ≤ n) : (initialProjection n k).rank = k := by
  have htrace : (initialProjection n k).trace = (k : ℝ) := by
    rw [initialProjection, Matrix.trace_diagonal]
    simpa [prefix_sum, Finset.sum_filter] using prefix_sum_ones (n := n) hkn
  exact_mod_cast (projection_trace_eq_rank (initialProjection_isProjection n k)).symm.trans htrace

private theorem projection_range_eq_initial {n k : ℕ} :
    LinearMap.range (initialProjection n k).mulVecLin = coordinateSpan {i | i.val < k} := by
  apply le_antisymm
  · rw [projection_range_upper_iff (initialProjection_isProjection n k)]
    intro i hi
    simpa [initialProjection] using hi
  · rw [projection_range_lower_iff (initialProjection_isProjection n k)]
    intro i hi
    simpa [initialProjection] using hi

private theorem projection_eq_of_range_eq {ι : Type*} [Fintype ι]
    {P R : Matrix ι ι ℝ} (hP : IsProjection P) (hR : IsProjection R)
    (hr : LinearMap.range P.mulVecLin = LinearMap.range R.mulVecLin) : P = R := by
  have hmul {A B : Matrix ι ι ℝ} (hA : IsProjection A)
      (h : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) : A * B = B := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    rw [← Matrix.mulVec_mulVec]
    exact (mulVec_fixes_iff_mem_range hA (B *ᵥ x)).mpr (h (LinearMap.mem_range_self _ _))
  have h₁ := hmul hP hr.ge
  have h₂ := hmul hR hr.le
  have ht := congr_arg Matrix.transpose h₁
  rw [Matrix.transpose_mul, hR.1, hP.1] at ht
  exact h₂.symm.trans ht

/-- The largest rank-`k` projection trace is attained by the first `k` eigendirections. -/
theorem projection_trace_maximum {n k : ℕ} (spectrum : Fin n → ℝ) (hs : Antitone spectrum)
    (hk : 0 < k) (hkn : k ≤ n) :
    IsGreatest {r : ℝ | ∃ P : Matrix (Fin n) (Fin n) ℝ,
      IsProjection P ∧ P.rank = k ∧ r = Matrix.trace (Matrix.diagonal spectrum * P)}
      (prefix_sum spectrum k) := by
  refine ⟨⟨initialProjection n k, initialProjection_isProjection n k, initialProjection_rank hkn, ?_⟩,
    ?_⟩
  · rw [initialProjection, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [prefix_sum, Finset.sum_filter, mul_ite]
  · rintro r ⟨P, hP, hr, rfl⟩
    exact (projection_trace_bound_eq_iff spectrum hs hk hkn hP hr).1

/-- A strict spectral gap after the kth eigenvalue forces the maximizing range, and its
orthogonal projection, to be unique. -/
theorem projection_trace_eq_iff_of_gap {n k : ℕ} (spectrum : Fin n → ℝ)
    (hs : Antitone spectrum) (hk : 0 < k) (hkn : k < n)
    (hgap : spectrum ⟨k, hkn⟩ < spectrum ⟨k - 1, by omega⟩)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsProjection P) (hr : P.rank = k) :
    Matrix.trace (Matrix.diagonal spectrum * P) = prefix_sum spectrum k ↔
      P = initialProjection n k := by
  constructor
  · intro hmax
    let t := spectrum ⟨k - 1, by omega⟩
    have hthreshold : {i : Fin n | t ≤ spectrum i} = {i | i.val < k} := by
      ext i
      change t ≤ spectrum i ↔ i.val < k
      constructor
      · intro hi
        by_contra hn
        have hki : (⟨k, hkn⟩ : Fin n) ≤ i := Nat.le_of_not_gt hn
        exact (not_le_of_gt (lt_of_le_of_lt (hs hki) hgap)) hi
      · intro hi
        exact hs (show i ≤ (⟨k - 1, by omega⟩ : Fin n) from by change i.val ≤ k - 1; omega)
    have hle := ((projection_trace_bound_eq_iff spectrum hs hk hkn.le hP hr).2.mp hmax).2
    change LinearMap.range P.mulVecLin ≤ coordinateSpan {i | t ≤ spectrum i} at hle
    rw [hthreshold, ← projection_range_eq_initial] at hle
    refine projection_eq_of_range_eq hP (initialProjection_isProjection n k) ?_
    apply Submodule.eq_of_le_of_finrank_eq hle
    change P.rank = (initialProjection n k).rank
    rw [hr, initialProjection_rank hkn.le]
  · rintro rfl
    rw [initialProjection, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [prefix_sum, Finset.sum_filter, mul_ite]

private theorem transpose_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ

/-- Proposition 26.2 for any real symmetric matrix with a decreasing indexed eigenbasis.
The range conditions use coordinates in that basis, i.e. the range of `Qᵀ P Q`. -/
theorem projection_trace_bound_in_eigenbasis {n k : ℕ} (spectrum : Fin n → ℝ) (hs : Antitone spectrum)
    (hk : 0 < k) (hkn : k ≤ n) {Q A P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = Q * Matrix.diagonal spectrum * Qᵀ)
    (hP : IsProjection P) (hrank : P.rank = k) :
    let t := spectrum ⟨k - 1, by omega⟩
    let R := Qᵀ * P * Q
    Matrix.trace (A * P) ≤ prefix_sum spectrum k ∧
      (Matrix.trace (A * P) = prefix_sum spectrum k ↔
        coordinateSpan {i | t < spectrum i} ≤ LinearMap.range R.mulVecLin ∧
          LinearMap.range R.mulVecLin ≤ coordinateSpan {i | t ≤ spectrum i}) := by
  dsimp only
  have hR : IsProjection (Qᵀ * P * Q) := by
    simpa using projection_orthogonal_conjugate (transpose_orthogonal hQ) hP
  have hRrank : (Qᵀ * P * Q).rank = k := by
    simpa [hrank] using conj_rank (transpose_orthogonal hQ) P
  have ht : Matrix.trace (A * P) = Matrix.trace (Matrix.diagonal spectrum * (Qᵀ * P * Q)) := by
    rw [hA, mul_assoc, mul_assoc, Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  rw [ht]
  exact projection_trace_bound_eq_iff spectrum hs hk hkn hR hRrank



/-- Proposition 26.2 in the original coordinates. The two spaces are the actual spans of the
appropriate orthonormal eigenvectors, allowing any choice of basis inside a repeated eigenspace. -/
theorem projection_trace_bound_eigenspaces {n k : ℕ} (spectrum : Fin n → ℝ) (hs : Antitone spectrum)
    (hk : 0 < k) (hkn : k ≤ n) {Q A P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : A = Q * Matrix.diagonal spectrum * Qᵀ)
    (hP : IsProjection P) (hrank : P.rank = k) :
    let t := spectrum ⟨k - 1, by omega⟩
    Matrix.trace (A * P) ≤ prefix_sum spectrum k ∧
      (Matrix.trace (A * P) = prefix_sum spectrum k ↔
        Submodule.span ℝ (Q.col '' {i | t < spectrum i}) ≤ LinearMap.range P.mulVecLin ∧
          LinearMap.range P.mulVecLin ≤ Submodule.span ℝ (Q.col '' {i | t ≤ spectrum i})) := by
  let R := Qᵀ * P * Q
  have hleft := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hright := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hinj : Function.Injective Q.mulVecLin := by
    refine Function.LeftInverse.injective (g := Qᵀ.mulVecLin) ?_
    intro x
    change Qᵀ *ᵥ (Q *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  have hsurj : Function.Surjective Q.mulVecLin := by
    intro x
    refine ⟨Qᵀ *ᵥ x, ?_⟩
    change Q *ᵥ (Qᵀ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
  have hQR : Q * R = P * Q := by
    calc
      _ = (Q * Qᵀ) * P * Q := by dsimp only [R]; noncomm_ring
      _ = _ := by rw [hright, one_mul]
  have hrange : (LinearMap.range R.mulVecLin).map Q.mulVecLin = LinearMap.range P.mulVecLin := by
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, hQR, Matrix.mulVecLin_mul,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  have hspan (s : Set (Fin n)) :
      (coordinateSpan s).map Q.mulVecLin = Submodule.span ℝ (Q.col '' s) := by
    rw [coordinateSpan, Submodule.map_span, Set.image_image]
    change Submodule.span ℝ ((fun i => Q *ᵥ Pi.basisFun ℝ (Fin n) i) '' s) = _
    simp only [Pi.basisFun_apply, Matrix.mulVec_single_one]
  have h := projection_trace_bound_in_eigenbasis spectrum hs hk hkn hQ hA hP hrank
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← hspan, ← hspan, ← hrange]
  simp only [Submodule.map_le_map_iff_of_injective hinj, R]


section PlaneCompression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rows at `a` and `b` replace the two coordinate vectors by `(-s,c)` and `(c,s)`.
It fixes every other coordinate. The second row is the vector whose expectation is prescribed. -/
private def planeMix (a b : ι) (c s : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j =>
  if i = a then (if j = a then -s else 0) + (if j = b then c else 0)
  else if i = b then (if j = a then c else 0) + (if j = b then s else 0)
  else if i = j then 1 else 0

private theorem planeMix_row (a b : ι) (c s : ℝ) (x : ι → ℝ) (i : ι) :
    (∑ j, planeMix a b c s i j * x j) =
      if i = a then -s * x a + c * x b else if i = b then c * x a + s * x b else x i := by
  by_cases hi : i = a
  · subst i
    simp [planeMix, add_mul, Finset.sum_add_distrib, ite_mul]
  · by_cases hb : i = b
    · subst i
      simp [planeMix, hi, add_mul, Finset.sum_add_distrib, ite_mul]
    · simp [planeMix, hi, hb, ite_mul]

private theorem planeMix_orthogonal {a b : ι} {c s : ℝ} (hab : a ≠ b)
    (hcs : c ^ 2 + s ^ 2 = 1) : planeMix a b c s ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  rw [planeMix_row]
  rcases eq_or_ne i a with h | hia
  · subst i
    rcases eq_or_ne j a with h | hja
    · subst j
      simp [planeMix, hab, Ne.symm hab]
      nlinarith only [hcs]
    · rcases eq_or_ne j b with h | hjb
      · subst j
        simp [planeMix, hab, Ne.symm hab]
        ring
      · simp [planeMix, hja, hjb, Ne.symm hja]
  · rcases eq_or_ne i b with h | hib
    · subst i
      rcases eq_or_ne j a with h | hja
      · subst j
        simp [planeMix, hab, Ne.symm hab]
        ring
      · rcases eq_or_ne j b with h | hjb
        · subst j
          simp [planeMix, Ne.symm hab, hab]
          nlinarith only [hcs]
        · simp [planeMix, Ne.symm hab, hja, hjb, Ne.symm hjb]
    · rcases eq_or_ne j a with h | hja
      · subst j
        simp [planeMix, hib, hia]
      · rcases eq_or_ne j b with h | hjb
        · subst j
          simp [planeMix, hib, hia, Ne.symm hab]
        · by_cases hij : i = j <;> simp [planeMix, hia, hib, hja, hjb, hij, eq_comm (a := j) (b := i)]

private theorem planeMix_conjugate_apply (a b : ι) (c s : ℝ) (f : ι → ℝ) (i j : ι) :
    (planeMix a b c s * Matrix.diagonal f * (planeMix a b c s)ᵀ) i j =
      if i = a then -s * (f a * planeMix a b c s j a) + c * (f b * planeMix a b c s j b)
      else if i = b then c * (f a * planeMix a b c s j a) + s * (f b * planeMix a b c s j b)
      else f i * planeMix a b c s j i := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, mul_assoc]
  exact planeMix_row a b c s (fun k => f k * planeMix a b c s j k) i

private theorem planeMix_chosen_diagonal {a b : ι} (hab : a ≠ b) (c s : ℝ) (f : ι → ℝ) :
    (planeMix a b c s * Matrix.diagonal f * (planeMix a b c s)ᵀ) b b =
      c ^ 2 * f a + s ^ 2 * f b := by
  rw [planeMix_conjugate_apply]
  simp [planeMix, hab, Ne.symm hab]
  ring

private theorem planeMix_remaining_apply {a b : ι} (hab : a ≠ b) (c s : ℝ) (f : ι → ℝ)
    {i j : ι} (hi : i ≠ b) (hj : j ≠ b) :
    (planeMix a b c s * Matrix.diagonal f * (planeMix a b c s)ᵀ) i j =
      if i = j then if i = a then s ^ 2 * f a + c ^ 2 * f b else f i else 0 := by
  rw [planeMix_conjugate_apply]
  rcases eq_or_ne i a with h | hia
  · subst i
    rcases eq_or_ne j a with h | hja
    · subst j
      simp [planeMix, hab, Ne.symm hab]
      ring
    · simp [planeMix, hja, hj, Ne.symm hja]
  · rcases eq_or_ne j a with h | hja
    · subst j
      simp [planeMix, hi, hia]
    · by_cases hij : i = j <;> simp [planeMix, hi, hj, hia, hja, hij, eq_comm (a := j) (b := i)]

private theorem mix_coefficients {a b d : ℝ} (ha : d ≤ a) (hb : b ≤ d) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 * a + s ^ 2 * b = d ∧
      s ^ 2 * a + c ^ 2 * b = a + b - d := by
  by_cases hab : a = b
  · have hd : d = a := by linarith
    simp [hd, hab]
    exact ⟨1, 0, by norm_num⟩
  · have hpos : 0 < a - b := sub_pos.mpr (lt_of_le_of_ne (hb.trans ha) (Ne.symm hab))
    let t := (d - b) / (a - b)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hproduct : t * (a - b) = d - b := (div_mul_cancel₀ _ hpos.ne')
    refine ⟨Real.sqrt t, Real.sqrt (1 - t), ?_⟩
    rw [Real.sq_sqrt ht0, Real.sq_sqrt (sub_nonneg.mpr ht1)]
    refine ⟨by ring, ?_, ?_⟩ <;> nlinarith only [hproduct]

end PlaneCompression


private def splitIndex {n : ℕ} (b : Fin (n + 1)) : PUnit.{1} ⊕ Fin n ≃ Fin (n + 1) :=
  (Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv' b).symm)

@[simp] private theorem splitIndex_inl {n : ℕ} (b : Fin (n + 1)) (x : PUnit) :
    splitIndex b (Sum.inl x) = b := by cases x; rfl

@[simp] private theorem splitIndex_inr {n : ℕ} (b : Fin (n + 1)) (i : Fin n) :
    splitIndex b (Sum.inr i) = b.succAbove i := rfl

private theorem splitIndex_zero_symm_zero {n : ℕ} :
    (splitIndex (0 : Fin (n + 1))).symm 0 = Sum.inl PUnit.unit := by
  apply (splitIndex (0 : Fin (n + 1))).injective
  simp

private theorem splitIndex_zero_symm_succ {n : ℕ} (i : Fin n) :
    (splitIndex (0 : Fin (n + 1))).symm i.succ = Sum.inr i := by
  apply (splitIndex (0 : Fin (n + 1))).injective
  simp

/-- Changing the basis of the orthogonal complement leaves the chosen diagonal entry fixed,
and gives the other entries of the compression its prescribed diagonal. Off-block entries are
unrestricted. -/
private theorem extend_compression {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1)) {g : Fin n → ℝ}
    (hC : C.submatrix b.succAbove b.succAbove = Matrix.diagonal g)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      W ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ ∧
      (W * C * Wᵀ) 0 0 = C b b ∧
      ∀ i : Fin n, (W * C * Wᵀ) i.succ i.succ = (U * Matrix.diagonal g * Uᵀ) i i := by
  let e := splitIndex b
  let z := (splitIndex (0 : Fin (n + 1))).symm
  let M := Matrix.fromBlocks (1 : Matrix PUnit PUnit ℝ) 0 0 U
  let W := M.submatrix z e.symm
  have ht : Wᵀ = Mᵀ.submatrix e.symm z := rfl
  have hm : M * Mᵀ = 1 := by
    simp [M, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_one, (Matrix.mem_orthogonalGroup_iff _ _).mp hU]
  have hw : W ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, ht]
    change M.submatrix z e.symm * Mᵀ.submatrix e.symm z = 1
    rw [Matrix.submatrix_mul_equiv, hm, Matrix.submatrix_one_equiv]
  let D := C.submatrix e e
  have hD : D.submatrix e.symm e.symm = C := by
    simp [D, Matrix.submatrix_submatrix, Equiv.self_comp_symm]
  have hdouble : W * C * Wᵀ = (M * D * Mᵀ).submatrix z z := by
    rw [ht, ← hD]
    change M.submatrix z e.symm * D.submatrix e.symm e.symm * Mᵀ.submatrix e.symm z = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hD22 : D.toBlocks₂₂ = Matrix.diagonal g := by
    ext i j
    exact congr_fun (congr_fun hC i) j
  have hblock : M * D * Mᵀ = Matrix.fromBlocks (D.toBlocks₁₁) (D.toBlocks₁₂ * Uᵀ)
      (U * D.toBlocks₂₁) (U * Matrix.diagonal g * Uᵀ) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks D]
    simp [M, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hD22]
  refine ⟨W, hw, ?_, ?_⟩
  · rw [hdouble, hblock]
    rw [Matrix.submatrix_apply]
    rw [show z 0 = Sum.inl PUnit.unit from splitIndex_zero_symm_zero]
    rfl
  · intro i
    rw [hdouble, hblock]
    rw [Matrix.submatrix_apply]
    rw [show z i.succ = Sum.inr i from splitIndex_zero_symm_succ i]
    rfl

private theorem comp_orthogonal_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Q W : Matrix ι ι ℝ) :
    W * (Q * A * Qᵀ) * Wᵀ = (W * Q) * A * (W * Q)ᵀ := by
  rw [Matrix.transpose_mul]
  noncomm_ring



private theorem conjugate_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (A : Matrix ι ι ℝ) :
    (Q * A * Qᵀ).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ, one_mul]


/-- Diagonals obtainable from the specified spectrum by real orthogonal conjugation. -/
def IsRealizedDiagonal {n : ℕ} (d spectrum : Fin n → ℝ) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    (Q * Matrix.diagonal spectrum * Qᵀ).diag = d

private theorem realizes_sorted_diagonal {n : ℕ} (d spectrum : Fin n → ℝ)
    (hd : Antitone d) (hs : Antitone spectrum) (h : SortedMajorized d spectrum) :
    IsRealizedDiagonal d spectrum := by
  induction n with
  | zero =>
    refine ⟨1, one_mem _, ?_⟩
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨1, one_mem _, ?_⟩
      have heq : d 0 = spectrum 0 := by simpa [Fin.sum_univ_one] using h.2
      funext i
      fin_cases i
      simpa using heq.symm
    | succ n =>
      obtain ⟨k, hlo, hhi⟩ := exists_bracket_of_sorted_majorized hd hs h
      let a := k.castSucc
      let b := k.succ
      have hab : a ≠ b := by intro h; have ht := congr_arg Fin.val h; simp [a, b] at ht
      let g := merge_adjacent spectrum k (d 0)
      obtain ⟨hg, htail⟩ := sorted_majorized_tail_merge hd hs h k hlo hhi
      have hd_tail : Antitone (Fin.tail d) := fun i j hij => hd (Fin.succ_le_succ_iff.mpr hij)
      obtain ⟨U, hU, hUdiag⟩ := ih (Fin.tail d) g hd_tail hg htail
      obtain ⟨c, s, hcs, hv, hw⟩ := mix_coefficients hhi hlo
      let R := planeMix a b c s
      have hr : R ∈ Matrix.orthogonalGroup (Fin (n + 2)) ℝ := planeMix_orthogonal hab hcs
      let B := R * Matrix.diagonal spectrum * Rᵀ
      have hBb : B b b = d 0 := (planeMix_chosen_diagonal hab c s spectrum).trans hv
      have hB : B.submatrix b.succAbove b.succAbove = Matrix.diagonal g := by
        ext i j
        rw [Matrix.submatrix_apply]
        change (R * Matrix.diagonal spectrum * Rᵀ) (b.succAbove i) (b.succAbove j) = _
        rw [planeMix_remaining_apply hab c s spectrum (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)]
        by_cases hij : i = j
        · subst j
          simp only [if_true, Matrix.diagonal_apply_eq]
          by_cases hik : i = k
          · subst i
            simpa [a, b, g, merge_adjacent] using hw
          · have hx : b.succAbove i ≠ a := by
              intro heq
              have hbe : b.succAbove i = b.succAbove k := by simpa [a, b] using heq
              exact hik (Fin.succAbove_right_injective hbe)
            simp [g, merge_adjacent, hik, hx, b]
        · rw [Matrix.diagonal_apply_ne _ hij, if_neg (Fin.succAbove_right_injective.ne hij)]
      obtain ⟨W, hW, hW0, hWs⟩ := extend_compression B b hB hU
      refine ⟨W * R, mul_mem hW hr, ?_⟩
      funext i
      simp only [Matrix.diag_apply, ← comp_orthogonal_conjugate]
      change (W * B * Wᵀ) i i = d i
      refine Fin.cases (hW0.trans hBb) (fun j => (hWs j).trans (congr_fun hUdiag j)) i

private theorem conjugate_reindex {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] (Q : Matrix ι κ ℝ) (A : Matrix κ κ ℝ)
    (e : ι' ≃ ι) (f : κ' ≃ κ) :
    Q.submatrix e f * A.submatrix f f * (Q.submatrix e f)ᵀ =
      (Q * A * Qᵀ).submatrix e e := by
  change Q.submatrix e f * A.submatrix f f * Qᵀ.submatrix f e = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- Theorem 26.1. The diagonal of a real orthogonal conjugate of the given diagonal
matrix is characterized by majorization. Both coordinate orders are arbitrary. -/
theorem schur_horn_real {n : ℕ} (d spectrum : Fin n → ℝ) :
    IsRealizedDiagonal d spectrum ↔ Majorized d spectrum := by
  constructor
  · rintro ⟨Q, hQ, h⟩
    have hm := majorized_mulVec (squares_mem_doublyStochastic hQ) spectrum
    have hvec : d = ((fun i j => Q i j ^ 2) : Matrix (Fin n) (Fin n) ℝ) *ᵥ spectrum := by
      rw [← h]
      funext i
      exact diag_orthogonal_conjugate Q spectrum i
    rwa [← hvec] at hm
  · intro h
    have hanti (x : Fin n → ℝ) : Antitone (descending x) :=
      Tuple.monotone_sort (fun i => OrderDual.toDual (x i))
    obtain ⟨Q, hQ, hd⟩ := realizes_sorted_diagonal (descending d) (descending spectrum)
      (hanti d) (hanti spectrum) h
    let e := (decreasing_perm d).symm
    let f := (decreasing_perm spectrum).symm
    let R := Q.submatrix e f
    have hr : R ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      change Q.submatrix e f * Qᵀ.submatrix f e = _
      rw [Matrix.submatrix_mul_equiv, (Matrix.mem_orthogonalGroup_iff _ _).mp hQ,
        Matrix.submatrix_one_equiv]
    refine ⟨R, hr, ?_⟩
    have hperm : (Matrix.diagonal (descending spectrum)).submatrix f f = Matrix.diagonal spectrum := by
      rw [Matrix.submatrix_diagonal_equiv]
      congr 1
      funext i
      simp [descending, f]
    funext i
    change (R * Matrix.diagonal spectrum * Rᵀ) i i = d i
    rw [← hperm, conjugate_reindex, Matrix.submatrix_apply]
    have hi := congr_fun hd (e i)
    simpa [Matrix.diag_apply, descending, e] using hi

/-- Equal characteristic polynomials for two real symmetric matrices give orthogonal
similarity. Roots here count multiplicities. -/
theorem orthogonal_similarity_of_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hχ : A.charpoly = B.charpoly) :
    ∃ Q : Matrix ι ι ℝ, Q ∈ Matrix.orthogonalGroup ι ℝ ∧ A = Q * B * Qᵀ := by
  obtain ⟨U, hu, ha⟩ := exists_orthogonal_diagonalization hA
  obtain ⟨V, hv, hb⟩ := exists_orthogonal_diagonalization hB
  have he := (hA.eigenvalues_eq_eigenvalues_iff hB).2 hχ
  refine ⟨U * Vᵀ, mul_mem hu (transpose_orthogonal hv), ?_⟩
  rw [← comp_orthogonal_conjugate, hb, Matrix.transpose_transpose, ← he]
  have hv' := (Matrix.mem_orthogonalGroup_iff' _ _).mp hv
  have hcancel (D : Matrix ι ι ℝ) : Vᵀ * (V * D * Vᵀ) * V = D := by
    calc
      _ = (Vᵀ * V) * D * (Vᵀ * V) := by noncomm_ring
      _ = _ := by rw [hv', one_mul, mul_one]
  rw [hcancel]
  exact ha

/-- Theorem 26.1 as an existence statement for a symmetric matrix with the prescribed
characteristic polynomial and diagonal. -/
theorem schur_horn_spectrum {n : ℕ} (d spectrum : Fin n → ℝ) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian ∧
      A.charpoly = (Matrix.diagonal spectrum).charpoly ∧ A.diag = d) ↔ Majorized d spectrum := by
  rw [← schur_horn_real]
  have hD : (Matrix.diagonal spectrum).IsHermitian := isHermitian_diagonal_of_self_adjoint spectrum (by ext i; simp)
  constructor
  · rintro ⟨A, hA, hχ, hd⟩
    obtain ⟨Q, hQ, h⟩ := orthogonal_similarity_of_charpoly_eq hA hD hχ
    exact ⟨Q, hQ, h ▸ hd⟩
  · rintro ⟨Q, hQ, hd⟩
    refine ⟨Q * Matrix.diagonal spectrum * Qᵀ, ?_, conjugate_charpoly hQ _, hd⟩
    simp [Matrix.IsHermitian, Matrix.transpose_mul, mul_assoc,
      Matrix.diagonal_transpose]

/-- For any fixed real symmetric matrix, every achievable diagonal and only those diagonals
majorized by its spectrum arise through its orthogonal basis changes. -/
theorem schur_horn_fixed_matrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (d : Fin n → ℝ) :
    (∃ Q : Matrix (Fin n) (Fin n) ℝ, Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (Q * A * Qᵀ).diag = d) ↔ Majorized d hA.eigenvalues := by
  obtain ⟨U, hu, ha⟩ := exists_orthogonal_diagonalization hA
  rw [← schur_horn_real]
  constructor
  · rintro ⟨Q, hQ, hd⟩
    exact ⟨Q * U, mul_mem hQ hu, by rw [← comp_orthogonal_conjugate, ← ha]; exact hd⟩
  · rintro ⟨V, hv, hd⟩
    refine ⟨V * Uᵀ, mul_mem hv (transpose_orthogonal hu), ?_⟩
    rw [← comp_orthogonal_conjugate, ha, Matrix.transpose_transpose]
    have hu' := (Matrix.mem_orthogonalGroup_iff' _ _).mp hu
    have hcancel (D : Matrix (Fin n) (Fin n) ℝ) : Uᵀ * (U * D * Uᵀ) * U = D := by
      calc
        _ = (Uᵀ * U) * D * (Uᵀ * U) := by noncomm_ring
        _ = _ := by rw [hu', one_mul, mul_one]
    rw [hcancel]
    exact hd

/-- The convex hull of all coordinate permutations of the spectrum is precisely the set
of attainable diagonals, including spectra with repetitions. -/
theorem schur_horn_convex_hull {n : ℕ} (d spectrum : Fin n → ℝ) :
    IsRealizedDiagonal d spectrum ↔
      d ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => spectrum ∘ σ) := by
  rw [mem_convex_hull_permutations_iff_exists_doubly_stochastic]
  constructor
  · rintro ⟨Q, hQ, h⟩
    refine ⟨(fun i j => Q i j ^ 2), squares_mem_doublyStochastic hQ, ?_⟩
    rw [← h]
    exact funext fun i => (diag_orthogonal_conjugate Q spectrum i).symm
  · rintro ⟨D, hD, rfl⟩
    exact (schur_horn_real _ _).mpr (majorized_mulVec hD spectrum)

/-- The uniform three-by-three doubly stochastic matrix is not the entrywise square of any
real orthogonal matrix. It is the obstruction on line 15 of Chapter 26. -/
theorem uniform_three_not_orthogonal_squares :
    (Matrix.of fun (_ _ : Fin 3) => (1 / 3 : ℝ)) ∈ doublyStochastic ℝ (Fin 3) ∧
      ¬ ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        ∀ i j, Q i j ^ 2 = 1 / 3 := by
  refine ⟨?_, ?_⟩
  · refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => by norm_num, fun _ => ?_, fun _ => ?_⟩ <;>
      norm_num [Fin.sum_univ_three]
  · rintro ⟨Q, hQ, hs⟩
    let r (j : Fin 3) := Q 0 j * Q 1 j
    have hsum : r 0 + r 1 + r 2 = 0 := by
      have h := congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff _ _).mp hQ) 0) (1 : Fin 3)
      simpa [r, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using h
    have hsign (j : Fin 3) : r j = 1 / 3 ∨ r j = -(1 / 3) := by
      apply eq_or_eq_neg_of_sq_eq_sq
      change (Q 0 j * Q 1 j) ^ 2 = _
      rw [mul_pow, hs, hs]
      ring
    rcases hsign 0 with h₀ | h₀ <;> rcases hsign 1 with h₁ | h₁ <;> rcases hsign 2 with h₂ | h₂ <;>
      linarith

attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one Matrix.cons_val_two
  Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons


private theorem two_by_two_eigenvalues_five_one (a b u : ℝ) :
    (!![a, u; u, b] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Matrix.diagonal (![5, 1] : Fin 2 → ℝ)).charpoly ↔
    a + b = 6 ∧ a * b - u ^ 2 = 5 := by
  classical
  rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
  have htr : (!![a, u; u, b] : Matrix (Fin 2) (Fin 2) ℝ).trace = a + b := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hde : (!![a, u; u, b] : Matrix (Fin 2) (Fin 2) ℝ).det = a * b - u ^ 2 := by
    rw [Matrix.det_fin_two, pow_two]
    rfl
  rw [htr, hde, Matrix.trace_diagonal, Matrix.det_diagonal, Fin.sum_univ_two, Fin.prod_univ_two]
  norm_num
  constructor
  · intro heq
    have h₀ := congr_arg (Polynomial.eval 0) heq
    have h₁ := congr_arg (Polynomial.eval 1) heq
    simp at h₀ h₁
    exact ⟨by linarith, h₀⟩
  · rintro ⟨h₀, h₁⟩
    have h₀' := congr_arg Polynomial.C h₀
    have h₁' := congr_arg Polynomial.C h₁
    simp only [map_add, map_sub, map_mul, map_pow] at h₀' h₁'
    rw [h₀', h₁']

/-- Exercise 26.1. The first diagonal coordinate can range over exactly `[1,5]`. -/
theorem exercise01_first_diagonal_iff (a : ℝ) :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsHermitian ∧
      A.charpoly = (Matrix.diagonal (![5, 1] : Fin 2 → ℝ)).charpoly ∧ A 0 0 = a) ↔
    a ∈ Set.Icc 1 5 := by
  constructor
  · rintro ⟨A, hA, hχ, h0⟩
    have hsym : A 1 0 = A 0 1 := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA 0) 1
    have hs : A = !![a, A 0 1; A 0 1, A 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | exact h0 | exact hsym | rfl
    rw [hs] at hχ
    obtain ⟨ht, hp⟩ := (two_by_two_eigenvalues_five_one _ _ _).mp hχ
    have h11 : A 1 1 = 6 - a := by linarith only [ht]
    rw [h11] at hp
    have hprod : 0 ≤ (a - 1) * (5 - a) := by nlinarith only [hp, sq_nonneg (A 0 1)]
    constructor
    · by_contra! hl
      exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    · by_contra! hr
      exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  · rintro ⟨ha, hb⟩
    let u := Real.sqrt ((a - 1) * (5 - a))
    have hu : u ^ 2 = (a - 1) * (5 - a) :=
      Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    refine ⟨!![a, u; u, 6 - a], ?_, (two_by_two_eigenvalues_five_one _ _ _).mpr ⟨by ring, ?_⟩, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · rw [hu]; ring

/-- Exercise 26.1. With both diagonal entries equal to three, the off-diagonal entry is
exactly one of `2` and `-2`, and each choice gives the required spectrum. -/
theorem exercise01_off_diagonal_iff (u : ℝ) :
    (!![3, u; u, 3] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (Matrix.diagonal (![5, 1] : Fin 2 → ℝ)).charpoly ↔ u = 2 ∨ u = -2 := by
  rw [two_by_two_eigenvalues_five_one]
  constructor
  · rintro ⟨_, h⟩
    exact eq_or_eq_neg_of_sq_eq_sq u 2 (by nlinarith only [h])
  · rintro (rfl | rfl) <;> norm_num

/-- Exercise 26.2 and its answer, with the chosen first vector, the orthogonal complement
rotation, and the resulting concrete matrix. The columns of `Q` are the new basis. -/
theorem exercise02_compression_matrix :
    let c := Real.sqrt (1 / 3)
    let s := Real.sqrt (2 / 3)
    let t := Real.sqrt (1 / 2)
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s*t, -s*t; s, c*t, c*t; 0, t, -t]
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, -1; -1, 1, 2; -1, 2, 1]
    Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      Qᵀ * Matrix.diagonal (![4, 1, -1] : Fin 3 → ℝ) * Q = B ∧
      B.diag = ![2, 1, 1] ∧ B.IsHermitian ∧
      B.charpoly = (Matrix.diagonal (![4, 1, -1] : Fin 3 → ℝ)).charpoly := by
  dsimp only
  let c := Real.sqrt (1 / 3)
  let s := Real.sqrt (2 / 3)
  let t := Real.sqrt (1 / 2)
  let Q : Matrix (Fin 3) (Fin 3) ℝ := !![c, -s*t, -s*t; s, c*t, c*t; 0, t, -t]
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, -1; -1, 1, 2; -1, 2, 1]
  change Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      Qᵀ * Matrix.diagonal (![4, 1, -1] : Fin 3 → ℝ) * Q = B ∧ _
  have hc : c ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hmix : c * s * t = 1 / 3 := by
    have hsq : (c * s * t) ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [mul_pow, mul_pow, hc, hs, ht]; norm_num
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
    · exact h
    · have hnon : 0 ≤ c * s * t := by positivity
      linarith
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      norm_num <;> ring_nf <;> norm_num [hc, hs, ht]
  have hB : Qᵀ * Matrix.diagonal (![4, 1, -1] : Fin 3 → ℝ) * Q = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply] <;>
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three, Q, B,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      norm_num <;> ring_nf <;> norm_num [hc, hs, ht] <;> nlinarith only [hmix]
  refine ⟨hQ, hB, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.conjTranspose_apply]
  · change B.charpoly = _
    rw [← hB]
    simpa only [Matrix.transpose_transpose] using
      conjugate_charpoly (transpose_orthogonal hQ) (Matrix.diagonal (![4, 1, -1] : Fin 3 → ℝ))

/-- Exercise 26.3. The proposed diagonal passes the coordinate, trace and first-prefix tests,
but the second prefix is too large for any orthogonal similarity with the proposed spectrum. -/
theorem exercise03_second_prefix_obstruction :
    let spectrum : Fin 4 → ℝ := ![4, 1, 1, 0]
    let d : Fin 4 → ℝ := ![3, 3, 0, 0]
    (∀ i, d i ∈ Set.Icc 0 4) ∧ (∑ i, d i) = ∑ i, spectrum i ∧
    prefix_sum d 1 ≤ prefix_sum spectrum 1 ∧ prefix_sum spectrum 2 < prefix_sum d 2 ∧
    ¬ ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (Q * Matrix.diagonal spectrum * Qᵀ).diag = d := by
  dsimp only
  let spectrum : Fin 4 → ℝ := ![4, 1, 1, 0]
  let d : Fin 4 → ℝ := ![3, 3, 0, 0]
  have hs : Antitone spectrum := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [spectrum, Fin.le_def] at *
  have hp : prefix_sum spectrum 2 < prefix_sum d 2 := by
    norm_num [prefix_sum, Finset.sum_filter, Fin.sum_univ_four, spectrum, d]
  refine ⟨?_, ?_, ?_, hp, ?_⟩
  · intro i; fin_cases i <;> norm_num [d]
  · norm_num [Fin.sum_univ_four, spectrum, d]
  · norm_num [prefix_sum, Finset.sum_filter, Fin.sum_univ_four, spectrum, d]
  · rintro ⟨Q, hQ, hd⟩
    have hm := majorized_of_orthogonal_diagonal spectrum hs hQ
    rw [show (Q * Matrix.diagonal spectrum * Qᵀ).diag = d from hd] at hm
    have h₂ := hm.1 (Finset.univ.filter (fun i : Fin 4 => i.val < 2))
    rw [Fin.card_filter_val_lt] at h₂
    exact not_lt_of_ge h₂ hp

private theorem frame_matrix_isProjection {n k : ℕ} {U : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) : IsProjection (U * Uᵀ) := by
  refine ⟨by simp [Matrix.transpose_mul], ?_⟩
  calc
    _ = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hU]

private theorem frame_matrix_rank {n k : ℕ} {U : Matrix (Fin n) (Fin k) ℝ}
    (hU : Uᵀ * U = 1) : (U * Uᵀ).rank = k := by
  rw [Matrix.rank_self_mul_transpose, ← Matrix.rank_transpose_mul_self U, hU, Matrix.rank_one,
    Fintype.card_fin]


/-- The columns can be chosen as an orthonormal basis of the projection range. -/
theorem projection_eq_frame_matrix {n k : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsProjection P) (hr : P.rank = k) :
    ∃ U : Matrix (Fin n) (Fin k) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = P := by
  have hH : P.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hP.1
  obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diagonalization hH
  let f := hH.eigenvalues
  let I := {i // f i ≠ 0}
  classical
  have hcard : Fintype.card (Fin k) = Fintype.card I := by
    rw [Fintype.card_fin, ← hH.rank_eq_card_non_zero_eigs, hr]
  let e : Fin k ≃ I := Fintype.equivOfCardEq hcard
  let p (i : Fin k) : Fin n := (e i).1
  let U := Q.submatrix id p
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  have hUt : Uᵀ = Qᵀ.submatrix p id := rfl
  refine ⟨U, ?_, ?_⟩
  · rw [hUt]
    change Qᵀ.submatrix p (Equiv.refl _) * Q.submatrix (Equiv.refl _) p = _
    rw [Matrix.submatrix_mul_equiv, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ]
    ext i j
    simp [Matrix.one_apply, hp.eq_iff]
  · have hf (i : Fin n) : f i = if f i ≠ 0 then 1 else 0 := by
      rcases projection_eigenvalues_01 hP hH i with hi | hi <;> simp [f, hi]
    change P = Q * Matrix.diagonal f * Qᵀ at hdiag
    rw [hdiag]
    ext i j
    rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    change (∑ x : Fin k, Q i (p x) * Q j (p x)) = ∑ x : Fin n, Q i x * f x * Q j x
    calc
      _ = ∑ x : I, Q i x.1 * Q j x.1 := Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ x ∈ Finset.univ.filter (fun x => f x ≠ 0), Q i x * Q j x :=
        (Finset.sum_subtype (p := fun x : Fin n => f x ≠ 0)
          (Finset.univ.filter (fun x => f x ≠ 0)) Finset.mem_filter_univ
          (fun x => Q i x * Q j x)).symm
      _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : f x ≠ 0
        · have hfx : f x = 1 := by simpa [hx] using hf x
          rw [if_pos hx, hfx, mul_one]
        · rw [if_neg hx, not_ne_iff.mp hx, mul_zero, zero_mul]

private theorem prefix_indicator {n k m : ℕ} (hkn : k ≤ n) :
    prefix_sum (fun i : Fin n => if i.val < k then (1 : ℝ) else 0) m = (min m k : ℕ) := by
  rw [prefix_sum, ← Finset.sum_filter, Finset.filter_filter]
  simp only [← lt_min_iff, Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_filter_val_lt,
    Nat.min_eq_right ((Nat.min_le_right m k).trans hkn)]

/-- Corollary 26.3, including the complete range of boundary ranks `k = 0` and `k = n`. -/
theorem projection_diagonal_iff {n k : ℕ} (hkn : k ≤ n) (d : Fin n → ℝ) :
    (∃ P : Matrix (Fin n) (Fin n) ℝ, IsProjection P ∧ P.rank = k ∧ P.diag = d) ↔
      (∀ i, d i ∈ Set.Icc 0 1) ∧ (∑ i, d i) = (k : ℝ) := by
  constructor
  · rintro ⟨P, hP, hr, rfl⟩
    refine ⟨fun i => projection_diagonal_mem_Icc (P := P) hP i, ?_⟩
    change P.trace = _
    rw [projection_trace_eq_rank hP, hr]
  · rintro ⟨hd, ht⟩
    let f (i : Fin n) : ℝ := if i.val < k then 1 else 0
    let δ := descending d
    have hf : Antitone f := by
      intro i j hij
      change (if j.val < k then (1 : ℝ) else 0) ≤ if i.val < k then 1 else 0
      by_cases hj : j.val < k
      · rw [if_pos hj, if_pos (lt_of_le_of_lt (show i.val ≤ j.val from hij) hj)]
      · rw [if_neg hj]
        split_ifs <;> norm_num
    have hδ : Antitone δ := Tuple.monotone_sort (fun i => OrderDual.toDual (d i))
    have hδsum : (∑ i, δ i) = k := (Fintype.sum_equiv (decreasing_perm d) δ d (fun _ => rfl)).trans ht
    have hs : SortedMajorized δ f := by
      constructor
      · intro m hmn
        rw [show prefix_sum f m = (min m k : ℕ) from prefix_indicator hkn, Nat.cast_min]
        refine le_min ?_ ?_
        · exact (Finset.sum_le_sum fun i _ => (hd (decreasing_perm d i)).2).trans_eq (prefix_sum_ones hmn)
        · rw [← hδsum]
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          exact fun i _ _ => (hd (decreasing_perm d i)).1
      · rw [hδsum, ← prefix_sum_full, show prefix_sum f n = (min n k : ℕ) from prefix_indicator hkn]
        rw [Nat.min_eq_right hkn]
    have hm : Majorized δ f := (majorized_iff_of_antitone hδ hf).mpr hs
    have hm' : Majorized d f := by
      have hi : descending d = descending δ := by
        symm
        exact (Tuple.comp_sort_eq_comp_iff_monotone (f := fun i => OrderDual.toDual (δ i))
          (σ := Equiv.refl (Fin n))).2 hδ |>.symm
      change SortedMajorized (descending d) (descending f)
      rw [hi]
      exact hm
    obtain ⟨Q, hQ, hQdiag⟩ := (schur_horn_real d f).mpr hm'
    exact ⟨_, projection_orthogonal_conjugate hQ (initialProjection_isProjection n k),
      (conj_rank hQ _).trans (initialProjection_rank hkn), hQdiag⟩

/-- The frame formulation of Corollary 26.3. The outer products add to the identity and
row lengths give the projection diagonal. The zero-vector cases are included. -/
theorem projection_diagonal_iff_parseval {n k : ℕ} (d : Fin n → ℝ) :
    (∃ P : Matrix (Fin n) (Fin n) ℝ, IsProjection P ∧ P.rank = k ∧ P.diag = d) ↔
    ∃ v : Fin n → EuclideanSpace ℝ (Fin k), (∀ i, ‖v i‖ ^ 2 = d i) ∧
      (∑ i, Matrix.vecMulVec (v i : Fin k → ℝ) (v i : Fin k → ℝ)) = 1 := by
  constructor
  · rintro ⟨P, hP, hr, hdiag⟩
    obtain ⟨U, hU, hUU⟩ := projection_eq_frame_matrix hP hr
    let v (i : Fin n) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (U i)
    refine ⟨v, ?_, ?_⟩
    · intro i
      rw [EuclideanSpace.real_norm_sq_eq]
      have hi := congr_fun hdiag i
      rw [← hUU] at hi
      simpa only [v, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hi
    · ext i j
      simpa only [v, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.transpose_apply] using congr_fun (congr_fun hU i) j
  · rintro ⟨v, hv, hout⟩
    let U : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i => (v i : Fin k → ℝ)
    have hU : Uᵀ * U = 1 := by
      ext i j
      simpa only [U, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.transpose_apply] using congr_fun (congr_fun hout i) j
    refine ⟨U * Uᵀ, frame_matrix_isProjection hU, frame_matrix_rank hU, ?_⟩
    funext i
    have hi := hv i
    rw [EuclideanSpace.real_norm_sq_eq] at hi
    simpa only [U, Matrix.of_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      pow_two] using hi


private def repeatedSpectrum : Fin 4 → ℝ := ![4, 2, 2, 0]

private theorem repeatedSpectrum_antitone : Antitone repeatedSpectrum := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [repeatedSpectrum, Fin.le_def] at *

private theorem exercise04_rank_two_aux {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : IsProjection P) (hr : P.rank = 2) :
    Matrix.trace (Matrix.diagonal repeatedSpectrum * P) ≤ 6 ∧
      (Matrix.trace (Matrix.diagonal repeatedSpectrum * P) = 6 ↔ P 0 0 = 1 ∧ P 3 3 = 0) := by
  have ht : (∑ i, P i i) = (2 : ℝ) := by
    change P.trace = _
    rw [projection_trace_eq_rank hP, hr]
    norm_num
  have h := weighted_bound_eq_iff repeatedSpectrum (fun i => P i i) repeatedSpectrum_antitone
    (k := 2) (by decide) (by decide) (fun i => (projection_diagonal_mem_Icc hP i).1)
    (fun i => (projection_diagonal_mem_Icc hP i).2) ht
  have hp : prefix_sum repeatedSpectrum 2 = 6 := by
    norm_num [prefix_sum, Finset.sum_filter, Fin.sum_univ_four, repeatedSpectrum]
  have hhi : (∀ i, (2 : ℝ) < repeatedSpectrum i → P i i = 1) ↔ P 0 0 = 1 := by
    constructor
    · exact fun z => z 0 (by norm_num [repeatedSpectrum])
    · intro z i hi
      fin_cases i <;> norm_num [repeatedSpectrum] at hi
      exact z
  have hlo : (∀ i, repeatedSpectrum i < (2 : ℝ) → P i i = 0) ↔ P 3 3 = 0 := by
    constructor
    · exact fun z => z 3 (by norm_num [repeatedSpectrum])
    · intro z i hi
      fin_cases i <;> norm_num [repeatedSpectrum] at hi
      exact z
  have hn : repeatedSpectrum ⟨2 - 1, by decide⟩ = 2 := rfl
  dsimp only at h
  rw [hn, hp, hhi, hlo] at h
  simpa [Matrix.trace, Matrix.diagonal_mul] using h

/-- The projection onto the first axis and the vector `(0,x,y,0)` when it is a unit vector. -/
def repeatedSpectrumProjection (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, x^2, x*y, 0; 0, x*y, y^2, 0; 0, 0, 0, 0]

private theorem repeatedSpectrumProjection_spec (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    IsProjection (repeatedSpectrumProjection x y) ∧ (repeatedSpectrumProjection x y).rank = 2 := by
  let U : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, x; 0, y; 0, 0]
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.transpose_apply, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      norm_num
    all_goals nlinarith only [hxy]
  have h : U * Uᵀ = repeatedSpectrumProjection x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U, repeatedSpectrumProjection, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply] <;> norm_num <;> ring
  rw [← h]
  exact ⟨frame_matrix_isProjection hU, frame_matrix_rank hU⟩

private theorem one_dimensional_middle (a b c : ℝ) (ha : 0 ≤ a) (hs : a + c = 1)
    (hb : b ^ 2 = a * c) : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ x ^ 2 = a ∧ x*y = b ∧ y ^ 2 = c := by
  rcases eq_or_lt_of_le ha with h | h
  · have ha0 : a = 0 := h.symm
    have hc : c = 1 := by linarith
    have hb0 : b = 0 := by simpa [ha0, sq_eq_zero_iff] using hb
    refine ⟨0, 1, ?_, ?_, ?_, ?_⟩ <;> simp [ha0, hb0, hc]
  · let x := Real.sqrt a
    let y := b / x
    have hx : x ^ 2 = a := Real.sq_sqrt ha
    have hx0 : x ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    have hprod : x * y = b := mul_div_cancel₀ _ hx0
    have hy : y ^ 2 = c := by
      rw [show y ^ 2 = b ^ 2 / x ^ 2 by exact div_pow b x 2, hb, hx]
      exact mul_div_cancel_left₀ c h.ne'
    exact ⟨x, y, by rw [hx, hy, hs], hx, hprod, hy⟩

/-- Exercise 26.4. The rank-two maximum is six and its complete equality family is
`e₁e₁ᵀ + vvᵀ` for `v = (0,x,y,0)` of unit length. -/
theorem exercise04_rank_two_maximizers {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : IsProjection P) (hr : P.rank = 2) :
    Matrix.trace (Matrix.diagonal (![4, 2, 2, 0] : Fin 4 → ℝ) * P) ≤ 6 ∧
      (Matrix.trace (Matrix.diagonal (![4, 2, 2, 0] : Fin 4 → ℝ) * P) = 6 ↔
        ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ P = repeatedSpectrumProjection x y) := by
  refine ⟨(exercise04_rank_two_aux hP hr).1, (exercise04_rank_two_aux hP hr).2.trans ?_⟩
  constructor
  · rintro ⟨h0, h3⟩
    have hcol₀ := (projection_diagonal_one_iff hP 0).mp h0
    have hcol₃ := (projection_diagonal_zero_iff hP 3).mp h3
    have hsym (i j : Fin 4) : P i j = P j i := congr_fun (congr_fun hP.1 j) i
    have hz (i : Fin 4) : P i 0 = if i = 0 then 1 else 0 := by
      simpa [Matrix.col, Pi.single_apply, eq_comm] using congr_fun hcol₀ i
    have ht (i : Fin 4) : P i 3 = 0 := congr_fun hcol₃ i
    let a := P 1 1
    let b := P 1 2
    let c := P 2 2
    have hz' (i : Fin 4) (hi : i ≠ 0) : P i 0 = 0 := by rw [hz, if_neg hi]
    have hz'' (i : Fin 4) (hi : i ≠ 0) : P 0 i = 0 := (hsym 0 i).trans (hz' i hi)
    have ht' (i : Fin 4) : P 3 i = 0 := (hsym 3 i).trans (ht i)
    have hform : P = !![1, 0, 0, 0; 0, a, b, 0; 0, b, c, 0; 0, 0, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact h0 | exact ht _ | exact ht' _ | exact hsym 2 1 |
          exact hz' _ (by decide) | exact hz'' _ (by decide)
    have ha : 0 ≤ a := (projection_diagonal_mem_Icc hP 1).1
    have hsum : a + c = 1 := by
      have hn := projection_trace_eq_rank hP
      rw [hr] at hn
      change (∑ i : Fin 4, P i i) = (2 : ℝ) at hn
      rw [Fin.sum_univ_four, h0, h3] at hn
      change 1 + a + c + 0 = 2 at hn
      linarith
    have hpow : b ^ 2 = a * c := by
      have hh := congr_fun (congr_fun hP.2 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_four, hz, ht, hsym 2 1] at hh
      have hsum' : a * (a + c) = a := by rw [hsum, mul_one]
      norm_num at hh
      change a * a + b * b = a at hh
      nlinarith only [hh, hsum']
    obtain ⟨x, y, hxy, hx, hxy', hy⟩ := one_dimensional_middle a b c ha hsum hpow
    exact ⟨x, y, hxy, by rw [repeatedSpectrumProjection, hx, hxy', hy]; exact hform⟩
  · rintro ⟨x, y, _, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Exercise 26.4. A non-coordinate rank-two maximizer, and the unique rank-one maximizer. -/
theorem exercise04_examples :
    let A := Matrix.diagonal (![4, 2, 2, 0] : Fin 4 → ℝ)
    let x := Real.sqrt (1 / 2)
    let P := repeatedSpectrumProjection x x
    IsProjection P ∧ P.rank = 2 ∧ Matrix.trace (A * P) = 6 ∧ P 1 2 = 1 / 2 ∧
    IsGreatest {r : ℝ | ∃ R : Matrix (Fin 4) (Fin 4) ℝ,
      IsProjection R ∧ R.rank = 1 ∧ r = Matrix.trace (A * R)} 4 ∧
    ∀ R : Matrix (Fin 4) (Fin 4) ℝ, IsProjection R → R.rank = 1 →
      (Matrix.trace (A * R) = 4 ↔ R = initialProjection 4 1) := by
  dsimp only
  let x := Real.sqrt (1 / 2)
  let P := repeatedSpectrumProjection x x
  have hx : x ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hs : x ^ 2 + x ^ 2 = 1 := by rw [hx]; norm_num
  obtain ⟨hP, hr⟩ := repeatedSpectrumProjection_spec x x hs
  refine ⟨hP, hr, (exercise04_rank_two_maximizers hP hr).2.mpr ⟨x, x, hs, rfl⟩, ?_, ?_, ?_⟩
  · exact (pow_two x).symm.trans hx
  · have h := projection_trace_maximum repeatedSpectrum repeatedSpectrum_antitone (k := 1)
      (by decide) (by decide)
    have hp : prefix_sum repeatedSpectrum 1 = 4 := by
      norm_num [prefix_sum, Finset.sum_filter, Fin.sum_univ_four, repeatedSpectrum]
    rw [hp] at h
    exact h
  · intro R hR hRrank
    have h := projection_trace_eq_iff_of_gap repeatedSpectrum repeatedSpectrum_antitone (k := 1)
      (by decide) (by decide) (by norm_num [repeatedSpectrum]) hR hRrank
    have hp : prefix_sum repeatedSpectrum 1 = 4 := by
      norm_num [prefix_sum, Finset.sum_filter, Fin.sum_univ_four, repeatedSpectrum]
    rw [hp] at h
    exact h

/-- Exercise 26.5. These three rows are the triangle frame in the answer, with both Gram
identities, and its projection has the coordinate-sum-zero plane as its range. -/
theorem exercise05_triangle_frame :
    let a := Real.sqrt (2 / 3)
    let b := a * Real.sqrt 3 / 2
    let U : Matrix (Fin 3) (Fin 2) ℝ := !![a, 0; -a/2, b; -a/2, -b]
    let P := U * Uᵀ
    Uᵀ * U = 1 ∧ P = !![2/3, -1/3, -1/3; -1/3, 2/3, -1/3; -1/3, -1/3, 2/3] ∧
      IsProjection P ∧ P.rank = 2 ∧ (∀ i, ∑ j, U i j ^ 2 = 2 / 3) ∧
      (∀ x : Fin 3 → ℝ, x ∈ LinearMap.range P.mulVecLin ↔ ∑ i, x i = 0) := by
  dsimp only
  let a := Real.sqrt (2 / 3)
  let b := a * Real.sqrt 3 / 2
  let U : Matrix (Fin 3) (Fin 2) ℝ := !![a, 0; -a/2, b; -a/2, -b]
  let P := U * Uᵀ
  change Uᵀ * U = 1 ∧ P = _ ∧ _
  have ha : a ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hb : b ^ 2 = 1 / 2 := by
    rw [show b ^ 2 = a ^ 2 * Real.sqrt 3 ^ 2 / 4 by dsimp [b]; ring,
      ha, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;> norm_num <;>
      nlinarith only [ha, hb]
  have hP : P = !![2/3, -1/3, -1/3; -1/3, 2/3, -1/3; -1/3, -1/3, 2/3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [P, U, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply] <;>
      norm_num <;>
      nlinarith only [ha, hb]
  have hp := frame_matrix_isProjection hU
  refine ⟨hU, hP, hp, frame_matrix_rank hU, ?_, ?_⟩
  · intro i
    have hi := congr_fun (congr_fun hP i) i
    fin_cases i <;>
      simpa only [P, Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hi
  intro x
  rw [← mulVec_fixes_iff_mem_range hp, show U * Uᵀ = P from rfl, hP, funext_iff]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  norm_num
  constructor <;> intro h
  · linarith only [h.1]
  · exact ⟨by linarith only [h], by linarith only [h], by linarith only [h]⟩


end MathLibrary.LinearAlgebra.SchurHorn

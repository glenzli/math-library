import MathLibrary.InvariantTheory.PairingDegeneration
import MathLibrary.InvariantTheory.PairingOrbits
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace MathLibrary.InvariantTheory

open Matrix Module

/-- Coordinate polynomials on the two matrix factors, with their variables kept disjoint. -/
abbrev PairingPolynomial (K : Type*) [CommSemiring K] (p n q : ℕ) :=
  MvPolynomial ((Fin n × Fin p) ⊕ (Fin q × Fin n)) K

variable {K : Type*} [Field K] {p n q : ℕ}

private noncomputable abbrev pair_eval (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    (F : PairingPolynomial K p n q) : K :=
  MvPolynomial.eval (pairing_matrix_coordinates (A, B)) F

/-- Polynomial pullback by matrix composition, sending the `(i,j)` variable to the
`(i,j)` entry of `B * A`. -/
noncomputable def pairing_polynomial_pullback (K : Type*) [Field K] (p n q : ℕ) :
    MvPolynomial (Fin q × Fin p) K →+* PairingPolynomial K p n q :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun ij =>
    ∑ k : Fin n, MvPolynomial.X (.inr (ij.1, k)) * MvPolynomial.X (.inl (k, ij.2)))

private theorem eval_pairing_polynomial_pullback
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    (P : MvPolynomial (Fin q × Fin p) K) :
    pair_eval A B (pairing_polynomial_pullback K p n q P) =
      MvPolynomial.eval (fun ij => (B * A) ij.1 ij.2) P := by
  let z := pairing_matrix_coordinates (A, B)
  have hCoeff : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id K := by
    ext k
    simp
  change MvPolynomial.eval z (MvPolynomial.eval₂ MvPolynomial.C _ P) = _
  rw [MvPolynomial.eval_eval₂, hCoeff]
  congr 1
  funext ij
  simp only [map_sum, map_mul, MvPolynomial.eval_X, Matrix.mul_apply]
  rfl

/-- The subring of polynomials invariant under the actual internal general linear group. -/
noncomputable def pairing_polynomial_invariants (K : Type*) [Field K] (p n q : ℕ) :
    Subring (PairingPolynomial K p n q) where
  carrier := {F | ∀ (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
      (g : (Matrix (Fin n) (Fin n) K)ˣ),
      pair_eval ((g : Matrix (Fin n) (Fin n) K) * A)
        (B * (↑(g⁻¹) : Matrix (Fin n) (Fin n) K)) F = pair_eval A B F}
  zero_mem' _ _ _ := by simp
  one_mem' _ _ _ := by simp
  add_mem' hF hH A B g := by simp only [map_add, hF A B g, hH A B g]
  mul_mem' hF hH A B g := by simp only [map_mul, hF A B g, hH A B g]
  neg_mem' hF A B g := by simp only [map_neg, hF A B g]

theorem pairing_pullback_mem_polynomial_invariants (P : MvPolynomial (Fin q × Fin p) K) :
    pairing_polynomial_pullback K p n q P ∈ pairing_polynomial_invariants K p n q := by
  intro A B g
  rw [eval_pairing_polynomial_pullback, eval_pairing_polynomial_pullback]
  have hInv : (↑(g⁻¹) : Matrix (Fin n) (Fin n) K) * (↑g : Matrix (Fin n) (Fin n) K) = 1 := g.inv_val
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (↑(g⁻¹) : Matrix (Fin n) (Fin n) K),
    hInv, Matrix.one_mul]

private def coordinate_inclusion (K : Type*) [Field K] (h : p ≤ n) :
    Matrix (Fin n) (Fin p) K :=
  Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0

private def coordinate_projection (K : Type*) [Field K] (h : p ≤ n) :
    Matrix (Fin p) (Fin n) K :=
  (coordinate_inclusion K h)ᵀ

private theorem coordinate_projection_mul (h : p ≤ n) {m : ℕ}
    (A : Matrix (Fin n) (Fin m) K) :
    coordinate_projection K h * A = A.submatrix (Fin.castLE h) id := by
  ext i j
  simp [Matrix.mul_apply, coordinate_projection, coordinate_inclusion, ite_mul]

private theorem coordinate_projection_mul_inclusion (h : p ≤ n) :
    coordinate_projection K h * coordinate_inclusion K h = 1 := by
  rw [coordinate_projection_mul]
  ext i j
  simp [coordinate_inclusion, Matrix.one_apply, Fin.castLE_inj]

private theorem eval_affine_origin {σ : Type*} (F : MvPolynomial σ K) (z d : σ → K)
    {s : Set K} (hs : s.Infinite) (value : K)
    (hv : ∀ t ∈ s, MvPolynomial.eval (z + t • d) F = value) :
    MvPolynomial.eval z F = value := by
  let f := MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (d i)) F
  have heval (t : K) : f.eval t = MvPolynomial.eval (z + t • d) F := by
    change Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C _ F) = _
    rw [MvPolynomial.polynomial_eval_eval₂]
    have c : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      ext k
      simp
    rw [c]
    congr 1
    funext i
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hf : f = Polynomial.C value := Polynomial.eq_of_infinite_eval_eq _ _ <|
    hs.mono fun t ht => by simp only [Set.mem_setOf_eq, heval, Polynomial.eval_C, hv t ht]
  have hzero := heval 0
  rw [hf, Polynomial.eval_C, zero_smul, add_zero] at hzero
  exact hzero.symm

private noncomputable def left_polynomial_section (h : p ≤ n) (F : PairingPolynomial K p n q) :
    MvPolynomial (Fin q × Fin p) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun ij => MvPolynomial.C (coordinate_inclusion K h ij.1 ij.2))
      (fun ij => ∑ k : Fin p, MvPolynomial.X (ij.1, k) *
        MvPolynomial.C (coordinate_projection K h k ij.2))) F

private theorem eval_left_polynomial_section (h : p ≤ n) (F : PairingPolynomial K p n q)
    (C : Matrix (Fin q) (Fin p) K) :
    MvPolynomial.eval (fun ij => C ij.1 ij.2) (left_polynomial_section h F) =
      pair_eval (coordinate_inclusion K h) (C * coordinate_projection K h) F := by
  let z : Fin q × Fin p → K := fun ij => C ij.1 ij.2
  have hCoeff : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id K := by
    ext k
    simp
  change MvPolynomial.eval z (MvPolynomial.eval₂ MvPolynomial.C _ F) = _
  rw [MvPolynomial.eval_eval₂, hCoeff]
  congr 1
  funext ij
  rcases ij with ⟨i, j⟩ | ⟨i, j⟩
  · exact MvPolynomial.eval_C _
  · simp only [Sum.elim_inr, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    rfl

private theorem exists_basis_change_to_inclusion (h : p ≤ n)
    (A : Matrix (Fin n) (Fin p) K) (hA : Function.Injective (Matrix.toLin' A)) :
    ∃ g : (Matrix (Fin n) (Fin n) K)ˣ, (↑g : Matrix (Fin n) (Fin n) K) * A =
      coordinate_inclusion K h := by
  let a := Matrix.toLin' A
  let e := Matrix.toLin' (coordinate_inclusion K h)
  let pe := Matrix.toLin' (coordinate_projection K h)
  have hpe : pe.comp e = LinearMap.id := by
    dsimp only [pe, e]
    rw [← Matrix.toLin'_mul, coordinate_projection_mul_inclusion, Matrix.toLin'_one]
  have he : Function.Injective e :=
    (show Function.LeftInverse pe e from fun x => LinearMap.congr_fun hpe x).injective
  obtain ⟨ba, hba⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  have rankInj (f : (Fin p → K) →ₗ[K] (Fin n → K)) (hf : Function.Injective f) :
      finrank K f.range = finrank K (LinearMap.id : (Fin p → K) →ₗ[K] (Fin p → K)).range := by
    rw [LinearMap.finrank_range_of_inj hf, LinearMap.range_id, finrank_top]
  have rankInv (f : (Fin n → K) →ₗ[K] (Fin p → K)) (u : (Fin p → K) →ₗ[K] (Fin n → K))
      (hf : f.comp u = LinearMap.id) :
      finrank K f.range = finrank K (LinearMap.id : (Fin p → K) →ₗ[K] (Fin p → K)).range := by
    have hs : Function.Surjective f := fun x => ⟨u x, LinearMap.congr_fun hf x⟩
    rw [LinearMap.range_eq_top.mpr hs, LinearMap.range_id]
  obtain ⟨g, hg, _⟩ := rank_minimal_pairings_same_orbit a e ba pe LinearMap.id
    hba hpe (rankInj a hA) (rankInj e he) (rankInv ba a hba) (rankInv pe e hpe)
  let u : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨LinearMap.toMatrix' g.toLinearMap, LinearMap.toMatrix' g.symm.toLinearMap,
     by rw [← LinearMap.toMatrix'_comp, g.comp_symm, LinearMap.toMatrix'_id],
     by rw [← LinearMap.toMatrix'_comp, g.symm_comp, LinearMap.toMatrix'_id]⟩
  refine ⟨u, ?_⟩
  change LinearMap.toMatrix' g.toLinearMap * A = _
  rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, show Matrix.toLin' A = a from rfl,
    hg, show e = Matrix.toLin' (coordinate_inclusion K h) from rfl, LinearMap.toMatrix'_toLin']

private theorem evaluate_inclusion_padding [Infinite K] (h : p ≤ n)
    {F : PairingPolynomial K p n q} (hF : F ∈ pairing_polynomial_invariants K p n q)
    (B : Matrix (Fin q) (Fin n) K) :
    pair_eval (coordinate_inclusion K h) B F =
      pair_eval (coordinate_inclusion K h)
        ((B * coordinate_inclusion K h) * coordinate_projection K h) F := by
  let E := coordinate_inclusion K h
  let P := coordinate_projection K h
  have hPE : P * E = 1 := coordinate_projection_mul_inclusion h
  -- These complementary projections select the leading coordinates and the suffix.
  let D := E * P
  let R := 1 - D
  have hDD : D * D = D := by
    calc
      D * D = E * ((P * E) * P) := by simp only [D, Matrix.mul_assoc]
      _ = D := by rw [hPE, Matrix.one_mul]
  have hDR : D * R = 0 := by
    change D * (1 - D) = 0
    rw [mul_sub, mul_one, hDD, sub_self]
  have hRD : R * D = 0 := by
    change (1 - D) * D = 0
    rw [sub_mul, one_mul, hDD, sub_self]
  have hRR : R * R = R := by
    change (1 - D) * R = R
    rw [sub_mul, one_mul, hDR, sub_zero]
  have hDE : D * E = E := by
    change (E * P) * E = E
    rw [Matrix.mul_assoc, hPE, Matrix.mul_one]
  have hRE : R * E = 0 := by
    change (1 - D) * E = 0
    rw [Matrix.sub_mul, Matrix.one_mul, hDE, sub_self]
  have hsum : D + R = 1 := by simp [R]
  have hScale (s t : K) : (D + s • R) * (D + t • R) = D + (s * t) • R := by
    rw [add_mul, mul_add, mul_add]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hDD, hDR, hRD, hRR, smul_zero, add_zero,
      zero_add, smul_smul]
    rw [mul_comm t s]
  have hAffine (t : K) : pairing_matrix_coordinates (E, B * D) +
      t • pairing_matrix_coordinates ((0 : Matrix (Fin n) (Fin p) K), B * R) =
      pairing_matrix_coordinates (E, B * (D + t • R)) := by
    rw [Matrix.mul_add, Matrix.mul_smul]
    funext ij
    rcases ij with ⟨i, j⟩ | ⟨i, j⟩
    · change E i j + t • (0 : K) = E i j
      simp
    · rfl
  have hInf : Set.Infinite ({0}ᶜ : Set K) := (Set.finite_singleton (0 : K)).infinite_compl
  have hValue := eval_affine_origin F (pairing_matrix_coordinates (E, B * D))
    (pairing_matrix_coordinates ((0 : Matrix (Fin n) (Fin p) K), B * R)) hInf
    (pair_eval E B F) (fun t ht => by
      have ht0 : t ≠ 0 := by simpa using ht
      let g : (Matrix (Fin n) (Fin n) K)ˣ :=
        ⟨D + t⁻¹ • R, D + t • R,
          by rw [hScale, inv_mul_cancel₀ ht0, one_smul, hsum],
          by rw [hScale, mul_inv_cancel₀ ht0, one_smul, hsum]⟩
      have hFixed : (↑g : Matrix (Fin n) (Fin n) K) * E = E := by
        change (D + t⁻¹ • R) * E = E
        rw [Matrix.add_mul, Matrix.smul_mul, hDE, hRE, smul_zero, add_zero]
      have hChange := hF E B g
      rw [hFixed] at hChange
      rw [hAffine]
      exact hChange)
  change pair_eval E B F = pair_eval E ((B * E) * P) F
  rw [Matrix.mul_assoc]
  exact hValue.symm

private theorem evaluate_invariant_at_injective_factor [Infinite K] (h : p ≤ n)
    {F : PairingPolynomial K p n q} (hF : F ∈ pairing_polynomial_invariants K p n q)
    (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K)
    (hinj : Function.Injective (Matrix.toLin' A)) :
    pair_eval A B F =
      MvPolynomial.eval (fun ij => (B * A) ij.1 ij.2) (left_polynomial_section h F) := by
  obtain ⟨g, hg⟩ := exists_basis_change_to_inclusion h A hinj
  let H : Matrix (Fin n) (Fin n) K := ↑(g⁻¹)
  have hHE : (B * H) * coordinate_inclusion K h = B * A := by
    rw [← hg, Matrix.mul_assoc, ← Matrix.mul_assoc H (↑g : Matrix (Fin n) (Fin n) K)]
    have hInv : H * (↑g : Matrix (Fin n) (Fin n) K) = 1 := g.inv_val
    rw [hInv, Matrix.one_mul]
  calc
    pair_eval A B F = pair_eval (coordinate_inclusion K h) (B * H) F := by
      simpa only [hg] using (hF A B g).symm
    _ = pair_eval (coordinate_inclusion K h)
        (((B * H) * coordinate_inclusion K h) * coordinate_projection K h) F :=
      evaluate_inclusion_padding h hF (B * H)
    _ = MvPolynomial.eval (fun ij => (B * A) ij.1 ij.2) (left_polynomial_section h F) := by
      rw [hHE, eval_left_polynomial_section]

private theorem polynomial_pullback_eq_of_evaluations
    [Infinite K] {F : PairingPolynomial K p n q} {P : MvPolynomial (Fin q × Fin p) K}
    (h : ∀ (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K),
      pair_eval A B F = MvPolynomial.eval (fun ij => (B * A) ij.1 ij.2) P) :
    pairing_polynomial_pullback K p n q P = F := by
  apply MvPolynomial.funext
  intro x
  let pair := pairing_matrix_coordinates.symm x
  have hx : pairing_matrix_coordinates pair = x := Equiv.apply_symm_apply _ _
  rw [← hx]
  exact (eval_pairing_polynomial_pullback pair.1 pair.2 P).trans (h pair.1 pair.2).symm

/-- Math Workspace anchor: h-3924894153c95195

Polynomial identities on the full-column-rank locus extend to the entire matrix-pair
space. The line through a given first factor meets that locus outside finitely many roots
of its leading-block characteristic polynomial. -/
theorem pairing_polynomial_eq_of_full_column_rank [Infinite K] (h : p ≤ n)
    {F G : PairingPolynomial K p n q}
    (hFG : ∀ (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K),
      A.rank = p → MvPolynomial.eval (pairing_matrix_coordinates (A, B)) F =
        MvPolynomial.eval (pairing_matrix_coordinates (A, B)) G) : F = G := by
  apply MvPolynomial.funext
  intro x
  let A := (pairing_matrix_coordinates.symm x).1
  let B := (pairing_matrix_coordinates.symm x).2
  have hx : pairing_matrix_coordinates (A, B) = x :=
    Equiv.apply_symm_apply _ _
  rw [← hx]
  let E := coordinate_inclusion K h
  let Q := coordinate_projection K h
  -- The selected leading block of A + tE has this monic determinant polynomial.
  let f := (-(Q * A)).charpoly
  have evalTopMinor (t : K) : f.eval t = (Q * (A + t • E)).det := by
    have hScalar : Matrix.scalar (Fin p) t = t • (1 : Matrix (Fin p) (Fin p) K) := by
      rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    change (-(Q * A)).charpoly.eval t = _
    rw [Matrix.eval_charpoly, Matrix.mul_add, Matrix.mul_smul,
      show Q * E = 1 from coordinate_projection_mul_inclusion h, sub_neg_eq_add, hScalar]
    exact congrArg Matrix.det (add_comm _ _)
  have hGood : Set.Infinite {t | ¬ f.IsRoot t} :=
    (Polynomial.finite_setOf_isRoot ((Matrix.charpoly_monic _).ne_zero)).infinite_compl
  have hInjective (t : K) (ht : ¬ f.IsRoot t) : Function.Injective (Matrix.toLin' (A + t • E)) := by
    have hdet : (Q * (A + t • E)).det ≠ 0 := fun hzero => ht ((evalTopMinor t).trans hzero)
    have hUnit : IsUnit (Q * (A + t • E)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective (Matrix.toLin' (Q * (A + t • E))) :=
      Matrix.mulVec_injective_iff_isUnit.mpr hUnit
    intro x y hxy
    apply hinj
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, hxy]
  have path (t : K) : pairing_matrix_coordinates (A, B) +
      t • pairing_matrix_coordinates (E, (0 : Matrix (Fin q) (Fin n) K)) =
      pairing_matrix_coordinates (A + t • E, B) := by
    funext ij
    rcases ij with ⟨i, j⟩ | ⟨i, j⟩
    · rfl
    · change B i j + t • (0 : K) = B i j
      simp
  have hzero := eval_affine_origin (F - G) (pairing_matrix_coordinates (A, B))
    (pairing_matrix_coordinates (E, (0 : Matrix (Fin q) (Fin n) K))) hGood 0
    (fun t ht => by
      rw [path, map_sub, sub_eq_zero]
      apply hFG
      change finrank K (Matrix.toLin' (A + t • E)).range = p
      rw [LinearMap.finrank_range_of_inj (hInjective t ht), Module.finrank_pi, Fintype.card_fin])
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hzero

/-- Math Workspace anchor: h-3924894153c95195

Generation on the full-column-rank open set extends to every pair by polynomial
interpolation along a line with a monic leading-minor polynomial. -/
theorem pairing_polynomial_invariants_generated_left [Infinite K] (h : p ≤ n)
    {F : PairingPolynomial K p n q} (hF : F ∈ pairing_polynomial_invariants K p n q) :
    ∃ P, pairing_polynomial_pullback K p n q P = F := by
  refine ⟨left_polynomial_section h F, pairing_polynomial_eq_of_full_column_rank h ?_⟩
  intro A B hRank
  have hDim : finrank K (Fin p → K) = finrank K (Matrix.toLin' A).range := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact hRank.symm
  have hInj : Function.Injective (Matrix.toLin' A) :=
    (LinearMap.injective_rangeRestrict_iff (Matrix.toLin' A)).mp <|
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mpr
        (Matrix.toLin' A).surjective_rangeRestrict
  exact (eval_pairing_polynomial_pullback A B (left_polynomial_section h F)).trans
    (evaluate_invariant_at_injective_factor h hF A B hInj).symm

private theorem exists_unconstrained_matrix_composite (h : min p q ≤ n)
    (C : Matrix (Fin q) (Fin p) K) :
    ∃ (A : Matrix (Fin n) (Fin p) K) (B : Matrix (Fin q) (Fin n) K), B * A = C := by
  rcases min_le_iff.mp h with hp | hq
  · refine ⟨coordinate_inclusion K hp, C * coordinate_projection K hp, ?_⟩
    rw [Matrix.mul_assoc, coordinate_projection_mul_inclusion, Matrix.mul_one]
  · refine ⟨(Cᵀ * coordinate_projection K hq)ᵀ, (coordinate_inclusion K hq)ᵀ, ?_⟩
    rw [← Matrix.transpose_mul, Matrix.mul_assoc, coordinate_projection_mul_inclusion,
      Matrix.mul_one, Matrix.transpose_transpose]

/-- Math Workspace anchor: h-3924894153c95195

Pairing coordinates have no polynomial relations in the unconstrained dimension range. -/
theorem pairing_polynomial_pullback_injective [Infinite K] (h : min p q ≤ n) :
    Function.Injective (pairing_polynomial_pullback K p n q) := by
  intro P Q he
  apply MvPolynomial.funext
  intro x
  let C : Matrix (Fin q) (Fin p) K := Matrix.of fun i j => x (i, j)
  obtain ⟨A, B, hBA⟩ := exists_unconstrained_matrix_composite h C
  have heval := congrArg (pair_eval A B) he
  rw [eval_pairing_polynomial_pullback, eval_pairing_polynomial_pullback, hBA] at heval
  exact heval

/-- Math Workspace anchor: h-3924894153c95195

If the covector family fits, inverse transpose converts the action and transposing
the pairing coordinates reduces generation to the full-column-rank case. -/
theorem pairing_polynomial_invariants_generated_right [Infinite K] (h : q ≤ n)
    {F : PairingPolynomial K p n q} (hF : F ∈ pairing_polynomial_invariants K p n q) :
    ∃ P, pairing_polynomial_pullback K p n q P = F := by
  let flip : (Fin n × Fin p) ⊕ (Fin q × Fin n) → (Fin n × Fin q) ⊕ (Fin p × Fin n) :=
    Sum.elim (fun ij => .inr (ij.2, ij.1)) (fun ij => .inl (ij.2, ij.1))
  let F' : PairingPolynomial K q n p := MvPolynomial.rename flip F
  have evalTranspose (A : Matrix (Fin n) (Fin q) K) (B : Matrix (Fin p) (Fin n) K) :
      pair_eval A B F' = pair_eval Bᵀ Aᵀ F := by
    change MvPolynomial.eval (pairing_matrix_coordinates (A, B)) (MvPolynomial.rename flip F) =
      MvPolynomial.eval (pairing_matrix_coordinates (Bᵀ, Aᵀ)) F
    rw [MvPolynomial.eval_rename]
    have hCoords : pairing_matrix_coordinates (A, B) ∘ flip =
        pairing_matrix_coordinates (Bᵀ, Aᵀ) := by
      funext ij
      cases ij <;> rfl
    rw [hCoords]
  have hF' : F' ∈ pairing_polynomial_invariants K q n p := by
    intro A B g
    let G : Matrix (Fin n) (Fin n) K := ↑g
    let H : Matrix (Fin n) (Fin n) K := ↑(g⁻¹)
    let u : (Matrix (Fin n) (Fin n) K)ˣ :=
      ⟨Hᵀ, Gᵀ,
       by rw [← Matrix.transpose_mul, show G * H = 1 from g.val_inv, Matrix.transpose_one],
       by rw [← Matrix.transpose_mul, show H * G = 1 from g.inv_val, Matrix.transpose_one]⟩
    change pair_eval (G * A) (B * H) F' = pair_eval A B F'
    rw [evalTranspose, evalTranspose, Matrix.transpose_mul, Matrix.transpose_mul]
    exact hF Bᵀ Aᵀ u
  obtain ⟨P', hP'⟩ := pairing_polynomial_invariants_generated_left h hF'
  refine ⟨MvPolynomial.rename Prod.swap P', polynomial_pullback_eq_of_evaluations ?_⟩
  intro A B
  have he := congrArg (pair_eval Bᵀ Aᵀ) hP'
  rw [eval_pairing_polynomial_pullback, evalTranspose, Matrix.transpose_transpose,
    Matrix.transpose_transpose, ← Matrix.transpose_mul] at he
  rw [MvPolynomial.eval_rename]
  exact he.symm

/-- Math Workspace anchor: h-3924894153c95195

If at least one family fits in the intermediate space, the invariant subring is the
image of polynomial pullback along the matrix of pairings. -/
theorem pairing_polynomial_invariants_eq_range [Infinite K] (h : min p q ≤ n) :
    pairing_polynomial_invariants K p n q = (pairing_polynomial_pullback K p n q).range := by
  ext F
  constructor
  · intro hF
    rcases min_le_iff.mp h with hp | hq
    · exact pairing_polynomial_invariants_generated_left hp hF
    · exact pairing_polynomial_invariants_generated_right hq hF
  · rintro ⟨P, rfl⟩
    exact pairing_pullback_mem_polynomial_invariants P

/-- Math Workspace anchor: h-3924894153c95195

Every invariant polynomial is uniquely a polynomial in the entries of the composite,
when the smaller of the two families fits in the intermediate space. -/
theorem existsUnique_pairing_polynomial [Infinite K] (h : min p q ≤ n)
    {F : PairingPolynomial K p n q} (hF : F ∈ pairing_polynomial_invariants K p n q) :
    ∃! P, pairing_polynomial_pullback K p n q P = F := by
  rw [pairing_polynomial_invariants_eq_range h] at hF
  obtain ⟨P, hP⟩ := hF
  exact ⟨P, hP, fun Q hQ => pairing_polynomial_pullback_injective h (hQ.trans hP.symm)⟩

end MathLibrary.InvariantTheory

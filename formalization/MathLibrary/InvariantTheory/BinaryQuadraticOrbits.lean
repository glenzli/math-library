import MathLibrary.InvariantTheory.BinaryQuadraticConjugation
import MathLibrary.InvariantTheory.PairingZariskiClosedOrbit
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic

open scoped Matrix

namespace MathLibrary.InvariantTheory

open Matrix

noncomputable section

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Math Workspace anchor: h-9e47b56600040ad1

The actual orbit of a binary quadratic form under determinant-one right substitutions. -/
def binaryQuadraticOrbit (f : BinaryQuadraticForm K) : Set (BinaryQuadraticForm K) :=
  Set.range (binaryQuadraticSubstitute f)

/-- Math Workspace anchor: h-9e47b56600040ad1

The actual discriminant fibre in the space of binary quadratic forms. -/
def binaryQuadraticDiscriminantFiber (δ : K) : Set (BinaryQuadraticForm K) :=
  {f | binaryQuadraticDiscriminant f = δ}

/-- Math Workspace anchor: h-9e47b56600040ad1

The form t times xy. -/
def binaryQuadraticXY (t : K) : BinaryQuadraticForm K := binaryQuadraticOfCoefficients 0 t 0

/-- Math Workspace anchor: h-9e47b56600040ad1

The square of the first coordinate. -/
def binaryQuadraticSquareX : BinaryQuadraticForm K := binaryQuadraticOfCoefficients 1 0 0

omit [NeZero (2 : K)] in
private theorem binaryQuadraticSubstitute_one (f : BinaryQuadraticForm K) :
    binaryQuadraticSubstitute f (1 : SpecialLinearGroup (Fin 2) K) = f := by
  ext z
  simp [binaryQuadraticSubstitute_apply]

omit [NeZero (2 : K)] in
private theorem restore_from_binaryQuadraticSubstitute
    (f : BinaryQuadraticForm K) (g : SpecialLinearGroup (Fin 2) K) :
    binaryQuadraticSubstitute (binaryQuadraticSubstitute f g) g⁻¹ = f := by
  rw [binaryQuadraticSubstitute_mul, mul_inv_cancel, binaryQuadraticSubstitute_one]

private theorem binaryQuadraticSquareX_ne_zero : (binaryQuadraticSquareX : BinaryQuadraticForm K) ≠ 0 := by
  intro h
  have he := congrArg (fun f : BinaryQuadraticForm K => f ![1, 0]) h
  simp [binaryQuadraticSquareX, binaryQuadraticOfCoefficients_apply] at he

private theorem binaryQuadratic_factor_with_det (f : BinaryQuadraticForm K)
    {t : K} (ht : t ^ 2 = binaryQuadraticDiscriminant f) :
    ∃ L : Matrix (Fin 2) (Fin 2) K, L.det = t ∧
      ∀ z, f z = (L *ᵥ z) 0 * (L *ᵥ z) 1 := by
  let abc := binaryQuadraticCoefficients f
  let a := abc 0
  let b := abc 1
  let c := abc 2
  have hdisc : t ^ 2 = b ^ 2 - 4 * a * c := ht
  have heval (z : Fin 2 → K) : f z = a * z 0 ^ 2 + b * z 0 * z 1 + c * z 1 ^ 2 :=
    binaryQuadratic_eval_coefficients f z
  by_cases ha : a = 0
  · rw [ha, mul_zero, zero_mul, sub_zero] at hdisc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdisc with htb | htb
    · refine ⟨!![b, c; 0, 1], ?_, ?_⟩
      · simp [Matrix.det_fin_two, htb]
      · intro z
        rw [heval, ha]
        simp [dotProduct, Fin.sum_univ_two]
        ring
    · refine ⟨!![0, 1; b, c], ?_, ?_⟩
      · simp [Matrix.det_fin_two, htb]
      · intro z
        rw [heval, ha]
        simp [dotProduct, Fin.sum_univ_two]
        ring
  · let u := (b - t) / 2
    let v := (b + t) / (2 * a)
    have h2 : (2 : K) ≠ 0 := NeZero.ne _
    have huv : u * v = c := by
      dsimp [u, v]
      field_simp
      linear_combination -hdisc
    have hsum : a * v + u = b := by
      dsimp [u, v]
      field_simp
      ring
    have hd : a * v - u = t := by
      dsimp [u, v]
      field_simp
      ring
    refine ⟨!![a, u; 1, v], ?_, ?_⟩
    · simpa [Matrix.det_fin_two] using hd
    · intro z
      rw [heval]
      simp [dotProduct, Fin.sum_univ_two]
      calc
        a * z 0 ^ 2 + b * z 0 * z 1 + c * z 1 ^ 2 =
            a * z 0 ^ 2 + (a * v + u) * z 0 * z 1 + (u * v) * z 1 ^ 2 := by rw [hsum, huv]
        _ = (a * z 0 + u * z 1) * (z 0 + v * z 1) := by ring

private theorem nonzeroDiscriminant_substitutes_to_XY [IsAlgClosed K]
    (f : BinaryQuadraticForm K) {t : K} (ht0 : t ≠ 0)
    (ht : t ^ 2 = binaryQuadraticDiscriminant f) :
    ∃ g : SpecialLinearGroup (Fin 2) K,
      binaryQuadraticSubstitute f g = binaryQuadraticXY t := by
  obtain ⟨L, hL, hform⟩ := binaryQuadratic_factor_with_det f ht
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
  have hUnit : IsUnit L.det := isUnit_iff_ne_zero.mpr (hL.symm ▸ ht0)
  let U : Matrix (Fin 2) (Fin 2) K := r • L⁻¹
  have hdet : U.det = 1 := by
    change (r • L⁻¹).det = 1
    rw [Matrix.det_smul, Fintype.card_fin, hr, ← hL, mul_comm]
    exact Matrix.det_nonsing_inv_mul_det L hUnit
  have hLU : L * U = r • (1 : Matrix (Fin 2) (Fin 2) K) := by
    change L * (r • L⁻¹) = r • 1
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hUnit]
  let g : SpecialLinearGroup (Fin 2) K := ⟨U, hdet⟩
  refine ⟨g, ?_⟩
  ext z
  rw [binaryQuadraticSubstitute_apply, hform]
  change (L *ᵥ (U *ᵥ z)) 0 * (L *ᵥ (U *ᵥ z)) 1 = binaryQuadraticXY t z
  rw [Matrix.mulVec_mulVec, hLU, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, binaryQuadraticXY, binaryQuadraticOfCoefficients_apply,
    zero_mul, zero_add, add_zero]
  rw [← hr]
  ring

/-- Math Workspace anchor: h-9e47b56600040ad1

Each nonzero discriminant fibre is the actual orbit of txy for every square root t of its value. -/
theorem binaryQuadraticDiscriminantFiber_nonzero_eq_orbit [IsAlgClosed K]
    {δ t : K} (hδ : δ ≠ 0) (ht : t ^ 2 = δ) :
    binaryQuadraticDiscriminantFiber δ = binaryQuadraticOrbit (binaryQuadraticXY t) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hδ
    simpa using ht.symm
  ext f
  constructor
  · intro hf
    change binaryQuadraticDiscriminant f = δ at hf
    obtain ⟨g, hg⟩ := nonzeroDiscriminant_substitutes_to_XY f ht0 (ht.trans hf.symm)
    exact ⟨g⁻¹, hg ▸ restore_from_binaryQuadraticSubstitute f g⟩
  · rintro ⟨g, rfl⟩
    change binaryQuadraticDiscriminant (binaryQuadraticSubstitute (binaryQuadraticXY t) g) = δ
    rw [binaryQuadraticDiscriminant_substitute, binaryQuadraticXY, binaryQuadraticDiscriminant_ofCoefficients]
    simpa using ht

private theorem binaryQuadratic_is_square_of_discriminant_zero [IsAlgClosed K]
    (f : BinaryQuadraticForm K) (hf : f ≠ 0) (hδ : binaryQuadraticDiscriminant f = 0) :
    ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ z, f z = (u * z 0 + v * z 1) ^ 2 := by
  let abc := binaryQuadraticCoefficients f
  let a := abc 0
  let b := abc 1
  let c := abc 2
  have hbsq : b ^ 2 = 4 * a * c := sub_eq_zero.mp hδ
  have heval (z : Fin 2 → K) : f z = a * z 0 ^ 2 + b * z 0 * z 1 + c * z 1 ^ 2 :=
    binaryQuadratic_eval_coefficients f z
  by_cases ha : a = 0
  · have hb : b = 0 := by
      rw [ha, mul_zero, zero_mul] at hbsq
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hbsq
    have hc : c ≠ 0 := by
      intro hz
      apply hf
      ext z
      simp [heval, ha, hb, hz]
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    have hv0 : v ≠ 0 := by
      rintro rfl
      apply hc
      simpa using hv.symm
    refine ⟨0, v, Or.inr hv0, ?_⟩
    intro z
    rw [heval, ha, hb]
    simp [mul_pow, hv]
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply ha
      simpa using hu.symm
    let v := b / (2 * u)
    have hden : 2 * u ≠ 0 := mul_ne_zero (NeZero.ne _) hu0
    have huv : 2 * u * v = b := by
      dsimp [v]
      field_simp
    have hvsq : v ^ 2 = c := by
      change (b / (2 * u)) ^ 2 = c
      rw [div_pow]
      apply (div_eq_iff (pow_ne_zero _ hden)).mpr
      rw [mul_pow, hu, hbsq]
      ring
    refine ⟨u, v, Or.inl hu0, ?_⟩
    intro z
    rw [heval]
    calc
      a * z 0 ^ 2 + b * z 0 * z 1 + c * z 1 ^ 2 =
          u ^ 2 * z 0 ^ 2 + (2 * u * v) * z 0 * z 1 + v ^ 2 * z 1 ^ 2 := by rw [hu, huv, hvsq]
      _ = _ := by ring

omit [NeZero (2 : K)] in
private theorem exists_specialLinear_first_row {u v : K} (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ g : SpecialLinearGroup (Fin 2) K, (g : Matrix (Fin 2) (Fin 2) K) 0 = ![u, v] := by
  by_cases hu : u = 0
  · have hv := h.resolve_left (not_not.mpr hu)
    refine ⟨⟨!![u, v; -(v⁻¹), 0], ?_⟩, rfl⟩
    simp [Matrix.det_fin_two, hv]
  · refine ⟨⟨!![u, v; 0, u⁻¹], ?_⟩, rfl⟩
    simp [Matrix.det_fin_two, hu]

private theorem square_of_row_substitution (g : SpecialLinearGroup (Fin 2) K)
    {u v : K} (hg : (g : Matrix (Fin 2) (Fin 2) K) 0 = ![u, v]) :
    ∀ z, binaryQuadraticSubstitute binaryQuadraticSquareX g z = (u * z 0 + v * z 1) ^ 2 := by
  intro z
  rw [binaryQuadraticSubstitute_apply, binaryQuadraticSquareX, binaryQuadraticOfCoefficients_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg]

/-- Math Workspace anchor: h-9e47b56600040ad1

The zero orbit and the orbit of x² are disjoint. -/
theorem zero_notMem_binaryQuadraticOrbit_squareX :
    (0 : BinaryQuadraticForm K) ∉ binaryQuadraticOrbit binaryQuadraticSquareX := by
  rintro ⟨g, hg⟩
  apply (binaryQuadraticSquareX_ne_zero (K := K))
  rw [← restore_from_binaryQuadraticSubstitute binaryQuadraticSquareX g, hg]
  ext z
  rfl

/-- Math Workspace anchor: h-9e47b56600040ad1

The zero discriminant fibre consists of zero and the single actual orbit of x². -/
theorem binaryQuadraticDiscriminantFiber_zero_eq_insert_orbit [IsAlgClosed K] :
    binaryQuadraticDiscriminantFiber (0 : K) = insert 0 (binaryQuadraticOrbit binaryQuadraticSquareX) := by
  ext f
  constructor
  · intro hf
    by_cases hz : f = 0
    · exact Set.mem_insert_iff.mpr (Or.inl hz)
    have hδ : binaryQuadraticDiscriminant f = 0 := hf
    obtain ⟨u, v, h, hform⟩ := binaryQuadratic_is_square_of_discriminant_zero f hz hδ
    obtain ⟨g, hg⟩ := exists_specialLinear_first_row h
    exact Set.mem_insert_of_mem _ ⟨g, QuadraticMap.ext (fun z => (square_of_row_substitution g hg z).trans (hform z).symm)⟩
  · intro hf
    rcases hf with hz | ⟨g, hg⟩
    · have he : binaryQuadraticDiscriminant (0 : BinaryQuadraticForm K) = 0 := by
        simp [binaryQuadraticDiscriminant]
      exact (show f = 0 from hz).symm ▸ he
    · rw [← hg]
      change binaryQuadraticDiscriminant (binaryQuadraticSubstitute binaryQuadraticSquareX g) = 0
      rw [binaryQuadraticDiscriminant_substitute, binaryQuadraticSquareX, binaryQuadraticDiscriminant_ofCoefficients]
      simp

/-- Math Workspace anchor: h-9e47b56600040ad1

Zariski topology on actual binary quadratic forms, transported by the ordinary coefficient chart. -/
abbrev binaryQuadraticZariskiTopology (K : Type*) [Field K] [NeZero (2 : K)] :
    TopologicalSpace (BinaryQuadraticForm K) :=
  TopologicalSpace.induced binaryQuadraticCoefficients (affine_zariski_topology K (Fin 3))

private theorem mem_binaryQuadraticZariskiClosure_iff
    {f : BinaryQuadraticForm K} {S : Set (BinaryQuadraticForm K)} :
    f ∈ @closure _ (binaryQuadraticZariskiTopology K) S ↔
      binaryQuadraticCoefficients f ∈
        MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K (binaryQuadraticCoefficients '' S)) := by
  letI : TopologicalSpace (Fin 3 → K) := affine_zariski_topology K (Fin 3)
  let c := binaryQuadraticCoefficients (K := K)
  let T := c '' S
  let x := c f
  change f ∈ @closure _ (TopologicalSpace.induced c (affine_zariski_topology K (Fin 3))) S ↔
    x ∈ MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K T)
  rw [closure_induced]
  change x ∈ @closure _ (TopologicalSpace.induced (MvPolynomial.pointToPoint (k := K)) inferInstance) T ↔ _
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

/-- Math Workspace anchor: h-9e47b56600040ad1

Every discriminant fibre is Zariski closed in the ordinary coefficient chart. -/
theorem binaryQuadraticDiscriminantFiber_isClosed (δ : K) :
    @IsClosed _ (binaryQuadraticZariskiTopology K) (binaryQuadraticDiscriminantFiber δ) := by
  letI := binaryQuadraticZariskiTopology K
  apply closure_subset_iff_isClosed.mp
  intro f hf
  let p : MvPolynomial (Fin 3) K :=
    MvPolynomial.X 1 ^ 2 - MvPolynomial.C 4 * MvPolynomial.X 0 * MvPolynomial.X 2 -
      MvPolynomial.C δ
  have hp : p ∈ MvPolynomial.vanishingIdeal K (binaryQuadraticCoefficients '' binaryQuadraticDiscriminantFiber δ) := by
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro _ ⟨q, hq, rfl⟩
    rw [MvPolynomial.aeval_eq_eval]
    simp only [p, map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact sub_eq_zero.mpr hq
  have hzero := MvPolynomial.mem_zeroLocus_iff.mp
    (mem_binaryQuadraticZariskiClosure_iff.mp hf) p hp
  rw [MvPolynomial.aeval_eq_eval] at hzero
  simp only [p, map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at hzero
  exact sub_eq_zero.mp hzero

/-- Math Workspace anchor: h-9e47b56600040ad1

A nonzero discriminant fibre is one Zariski-closed actual orbit. -/
theorem binaryQuadraticXY_orbit_isClosed [IsAlgClosed K] {t : K} (ht : t ≠ 0) :
    @IsClosed _ (binaryQuadraticZariskiTopology K) (binaryQuadraticOrbit (binaryQuadraticXY t)) := by
  rw [← binaryQuadraticDiscriminantFiber_nonzero_eq_orbit (pow_ne_zero 2 ht) rfl]
  exact binaryQuadraticDiscriminantFiber_isClosed _

/-- Math Workspace anchor: h-9e47b56600040ad1

Every nonzero discriminant has a representative txy and the entire fibre is one closed orbit. -/
theorem binaryQuadraticDiscriminantFiber_nonzero_closed_orbit [IsAlgClosed K]
    (δ : K) (hδ : δ ≠ 0) :
    ∃ t, t ^ 2 = δ ∧ binaryQuadraticDiscriminantFiber δ = binaryQuadraticOrbit (binaryQuadraticXY t) ∧
      @IsClosed _ (binaryQuadraticZariskiTopology K) (binaryQuadraticOrbit (binaryQuadraticXY t)) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq δ (by decide : 0 < 2)
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hδ
    simpa using ht.symm
  exact ⟨t, ht, binaryQuadraticDiscriminantFiber_nonzero_eq_orbit hδ ht,
    binaryQuadraticXY_orbit_isClosed ht0⟩

omit [NeZero (2 : K)] in
/-- Math Workspace anchor: h-9e47b56600040ad1

The vertex is itself a singleton orbit. -/
theorem binaryQuadraticOrbit_zero :
    binaryQuadraticOrbit (0 : BinaryQuadraticForm K) = {0} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact Set.mem_singleton_iff.mpr (QuadraticMap.ext (fun _ => rfl))
  · rintro h
    have h0 : f = 0 := Set.mem_singleton_iff.mp h
    exact ⟨1, (binaryQuadraticSubstitute_one 0).trans h0.symm⟩

/-- Math Workspace anchor: h-9e47b56600040ad1

The vertex orbit is Zariski closed. -/
theorem binaryQuadraticOrbit_zero_isClosed :
    @IsClosed _ (binaryQuadraticZariskiTopology K) (binaryQuadraticOrbit (0 : BinaryQuadraticForm K)) := by
  rw [binaryQuadraticOrbit_zero]
  letI := binaryQuadraticZariskiTopology K
  apply closure_subset_iff_isClosed.mp
  intro f hf
  apply Set.mem_singleton_iff.mpr
  apply (binaryQuadraticCoefficients (K := K)).injective
  funext i
  have hp : MvPolynomial.X i ∈ MvPolynomial.vanishingIdeal K
      (binaryQuadraticCoefficients '' ({0} : Set (BinaryQuadraticForm K))) := by
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff.mp hx, map_zero, MvPolynomial.aeval_X]
    rfl
  have hzero := MvPolynomial.mem_zeroLocus_iff.mp
    (mem_binaryQuadraticZariskiClosure_iff.mp hf) (MvPolynomial.X i) hp
  simpa [MvPolynomial.aeval_X] using hzero

private theorem coordinate_square_on_diagonal_orbit {s : K} (hs : s ≠ 0) :
    (![s ^ 2, 0, 0] : Fin 3 → K) ∈
      binaryQuadraticCoefficients '' binaryQuadraticOrbit (binaryQuadraticSquareX (K := K)) := by
  let g : SpecialLinearGroup (Fin 2) K := ⟨!![s, 0; 0, s⁻¹], by simp [Matrix.det_fin_two, hs]⟩
  have hg : binaryQuadraticSubstitute binaryQuadraticSquareX g =
      binaryQuadraticOfCoefficients (s ^ 2) 0 0 := by
    ext z
    simp [binaryQuadraticSubstitute_apply, binaryQuadraticSquareX, binaryQuadraticOfCoefficients_apply,
      g, dotProduct, Fin.sum_univ_two, mul_pow]
  refine ⟨_, ⟨g, rfl⟩, ?_⟩
  rw [hg]
  exact (binaryQuadraticCoefficients (K := K)).apply_symm_apply ![s ^ 2, 0, 0]

/-- Math Workspace anchor: h-9e47b56600040ad1

The zero form belongs to the actual Zariski closure of the orbit of x². -/
theorem zero_mem_binaryQuadraticOrbit_squareX_closure [Infinite K] :
    (0 : BinaryQuadraticForm K) ∈ @closure _ (binaryQuadraticZariskiTopology K)
      (binaryQuadraticOrbit binaryQuadraticSquareX) := by
  apply mem_binaryQuadraticZariskiClosure_iff.mpr
  rw [MvPolynomial.mem_zeroLocus_iff]
  intro p hp
  rw [MvPolynomial.aeval_eq_eval, map_zero]
  let v : Fin 3 → Polynomial K := ![Polynomial.X ^ 2, 0, 0]
  let P : Polynomial K := MvPolynomial.aeval v p
  have hEval (s : K) : P.eval s = MvPolynomial.eval ![s ^ 2, 0, 0] p := by
    have h : (Polynomial.aeval s).comp (MvPolynomial.aeval v) =
        MvPolynomial.aeval ![s ^ 2, 0, 0] := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      fin_cases i <;> simp [v]
    exact DFunLike.congr_fun h p
  have hsRoot (s : K) (hs : s ≠ 0) : Polynomial.IsRoot P s := by
    change P.eval s = 0
    rw [hEval]
    exact MvPolynomial.mem_vanishingIdeal_iff.mp hp _ (coordinate_square_on_diagonal_orbit hs)
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.finite_singleton (0 : K)).infinite_compl.mono fun s hs => hsRoot s hs)
  have hz := hEval 0
  have hzero : (![0 ^ 2, 0, 0] : Fin 3 → K) = 0 := by
    funext i
    fin_cases i <;> simp
  rw [hzero, hP, Polynomial.eval_zero] at hz
  exact hz.symm

/-- Math Workspace anchor: h-9e47b56600040ad1

The Zariski closure of the nonzero orbit in the zero discriminant fibre is the whole fibre. -/
theorem binaryQuadraticOrbit_squareX_closure [IsAlgClosed K] :
    @closure _ (binaryQuadraticZariskiTopology K)
        (binaryQuadraticOrbit (binaryQuadraticSquareX : BinaryQuadraticForm K)) =
      binaryQuadraticDiscriminantFiber 0 := by
  letI := binaryQuadraticZariskiTopology K
  apply le_antisymm
  · apply (binaryQuadraticDiscriminantFiber_isClosed 0).closure_subset_iff.mpr
    rw [binaryQuadraticDiscriminantFiber_zero_eq_insert_orbit]
    exact Set.subset_insert _ _
  · rw [binaryQuadraticDiscriminantFiber_zero_eq_insert_orbit]
    intro f hf
    rcases hf with hz | hf
    · exact (show f = 0 from hz).symm ▸ zero_mem_binaryQuadraticOrbit_squareX_closure
    · exact subset_closure hf

/-- Math Workspace anchor: h-9e47b56600040ad1

The square-form orbit is not Zariski closed because its closure contains the disjoint vertex. -/
theorem binaryQuadraticOrbit_squareX_not_isClosed [Infinite K] :
    ¬ @IsClosed _ (binaryQuadraticZariskiTopology K) (binaryQuadraticOrbit (binaryQuadraticSquareX (K := K))) := by
  letI := binaryQuadraticZariskiTopology K
  intro h
  have h0 := zero_mem_binaryQuadraticOrbit_squareX_closure (K := K)
  rw [h.closure_eq] at h0
  exact zero_notMem_binaryQuadraticOrbit_squareX h0

end

end MathLibrary.InvariantTheory

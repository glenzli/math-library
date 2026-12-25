import MathLibrary.Topology.MetabolicSeifertNorm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Lagrangian of a metabolic Seifert matrix

For a given integral block form, the two off-diagonal Laurent blocks are invertible
in the fraction field. The image of the last columns in the actual Alexander module
is the kernel of the first-coordinate projection and is its own orthogonal complement.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix

local notation "Λ" => LaurentPolynomial ℤ
local notation "K" => FractionRing Λ
local notation "embed" => (algebraMap Λ K)
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "τ" => embed t
local notation "evalOne" => LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

private theorem metabolic_F_eval_one {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℤ) :
    (evalOne).mapMatrix (metabolic_seifert_F P Q) = P - Q.transpose := by
  funext i j
  change evalOne (LaurentPolynomial.C (P i j) - t * LaurentPolynomial.C (Q j i)) = _
  simp [LaurentPolynomial.eval₂_T]

private theorem metabolic_G_eval_one {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι ℤ) :
    (evalOne).mapMatrix (metabolic_seifert_G P Q) = -(P - Q.transpose).transpose := by
  change (evalOne).mapMatrix (metabolic_seifert_F Q P) = _
  rw [metabolic_F_eval_one, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]

/-- Both actual off-diagonal matrices evaluated at one are integral units. -/
theorem metabolic_seifert_blocks_eval_one_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    IsUnit ((evalOne).mapMatrix (metabolic_seifert_F P Q)) ∧
      IsUnit ((evalOne).mapMatrix (metabolic_seifert_G P Q)) := by
  rw [metabolic_F_eval_one, metabolic_G_eval_one]
  have hF := metabolic_seifert_intersection_block_isUnit P Q S h
  refine ⟨hF, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [Matrix.det_neg, Matrix.det_transpose]
  exact (isUnit_one.neg.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hF)

private theorem metabolic_eval_one_det_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    IsUnit (evalOne (metabolic_seifert_F P Q).det) ∧ IsUnit (evalOne (metabolic_seifert_G P Q).det) := by
  rw [RingHom.map_det, RingHom.map_det]
  obtain ⟨uF, uG⟩ := metabolic_seifert_blocks_eval_one_units P Q S h
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp uF, (Matrix.isUnit_iff_isUnit_det _).mp uG⟩

private theorem det_ne_zero_of_eval_one_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Λ) (h : IsUnit (evalOne A.det)) : A.det ≠ 0 := by
  intro hz
  rw [hz, map_zero] at h
  exact h.ne_zero rfl

private theorem fraction_det_unit_of_eval_one_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Λ) (h : IsUnit (evalOne A.det)) : IsUnit ((embed).mapMatrix A).det := by
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  intro hz
  have hzero := (IsFractionRing.injective Λ K) (hz.trans (map_zero embed).symm)
  exact det_ne_zero_of_eval_one_unit A h hzero

/-- The actual off-diagonal blocks are invertible in the fraction field. -/
theorem metabolic_seifert_fraction_block_det_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    IsUnit ((embed).mapMatrix (metabolic_seifert_F P Q)).det ∧
      IsUnit ((embed).mapMatrix (metabolic_seifert_G P Q)).det := by
  obtain ⟨uF, uG⟩ := metabolic_eval_one_det_units P Q S h
  exact ⟨fraction_det_unit_of_eval_one_unit _ uF, fraction_det_unit_of_eval_one_unit _ uG⟩

/-- Multiplication by t − 1 is invertible on a Laurent column quotient if its determinant at one is a unit. -/
def matrix_relation_t_sub_one_equiv_of_eval_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Λ) (h : IsUnit (evalOne A.det)) :
    matrix_column_relation_quotient A ≃ₗ[Λ] matrix_column_relation_quotient A := by
  let u := h.unit
  let d := LaurentPolynomial.C (↑u⁻¹ : ℤ) * A.det
  have hd : evalOne d = 1 := by
    change evalOne (LaurentPolynomial.C (↑u⁻¹ : ℤ) * A.det) = 1
    rw [map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply, ← h.unit_spec, Units.inv_mul]
  let b := (laurent_factor_of_eval_one hd).choose
  have hb : d = 1 + (t - 1) * b := (laurent_factor_of_eval_one hd).choose_spec
  have ann (x : matrix_column_relation_quotient A) : d • x = 0 := by
    change (LaurentPolynomial.C (↑u⁻¹ : ℤ) * A.det) • x = 0
    rw [mul_smul, matrix_relation_det_annihilates A, smul_zero]
  let f : matrix_column_relation_quotient A →ₗ[Λ] matrix_column_relation_quotient A :=
    (t - 1) • LinearMap.id
  have right (x : matrix_column_relation_quotient A) : (t - 1) • ((-b) • x) = x := by
    have product : (t - 1) * (-b) = 1 - d := by rw [hb]; ring
    rw [smul_smul, product, sub_smul, one_smul, ann, sub_zero]
  have left : Function.LeftInverse (fun x => (-b) • x) f := by
    intro x
    change (-b) • ((t - 1) • x) = x
    rw [smul_comm]
    exact right x
  exact LinearEquiv.ofBijective f ⟨left.injective, fun x => ⟨(-b) • x, right x⟩⟩

@[simp]
theorem matrix_relation_t_sub_one_equiv_of_eval_unit_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Λ) (h : IsUnit (evalOne A.det)) (x : matrix_column_relation_quotient A) :
    matrix_relation_t_sub_one_equiv_of_eval_unit A h x = (t - 1) • x := rfl

/-- Multiplication by t − 1 on both actual off-diagonal column quotients. -/
theorem metabolic_seifert_block_t_sub_one_equivs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    (∃ e : matrix_column_relation_quotient (metabolic_seifert_F P Q) ≃ₗ[Λ]
      matrix_column_relation_quotient (metabolic_seifert_F P Q), ∀ x, e x = (t - 1) • x) ∧
    (∃ e : matrix_column_relation_quotient (metabolic_seifert_G P Q) ≃ₗ[Λ]
      matrix_column_relation_quotient (metabolic_seifert_G P Q), ∀ x, e x = (t - 1) • x) := by
  obtain ⟨uF, uG⟩ := metabolic_eval_one_det_units P Q S h
  exact ⟨⟨matrix_relation_t_sub_one_equiv_of_eval_unit _ uF, fun _ => rfl⟩,
    ⟨matrix_relation_t_sub_one_equiv_of_eval_unit _ uG, fun _ => rfl⟩⟩

private theorem metabolic_seifert_fraction_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) :
    seifert_fraction_matrix (metabolic_seifert_matrix P Q S) =
      Matrix.fromBlocks 0 ((embed).mapMatrix (metabolic_seifert_F P Q))
        ((embed).mapMatrix (metabolic_seifert_G P Q)) (seifert_fraction_matrix S) := by
  unfold seifert_fraction_matrix
  rw [metabolic_seifert_laurent_blocks, Matrix.fromBlocks_map,
    Matrix.map_zero embed (map_zero embed)]
  rfl

/-- The actual inverse in the fraction field has the blocks in (40.4). -/
theorem metabolic_seifert_fraction_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    let F := (embed).mapMatrix (metabolic_seifert_F P Q)
    let G := (embed).mapMatrix (metabolic_seifert_G P Q)
    let C := seifert_fraction_matrix S
    (seifert_fraction_matrix (metabolic_seifert_matrix P Q S))⁻¹ =
      Matrix.fromBlocks (-(G⁻¹ * C * F⁻¹)) G⁻¹ F⁻¹ 0 := by
  intro F G C
  obtain ⟨uF, uG⟩ := metabolic_seifert_fraction_block_det_units P Q S h
  have hF : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv _ uF
  have hG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ uG
  have remove : G * (G⁻¹ * C * F⁻¹) = C * F⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  rw [metabolic_seifert_fraction_blocks]
  change (Matrix.fromBlocks 0 F G C)⁻¹ = _
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  simp only [zero_mul, zero_add, mul_zero, add_zero, hF, hG, mul_neg, remove, neg_add_cancel,
    neg_zero, Matrix.fromBlocks_one]

/-- The actual Laurent column quotient of the given metabolic form. -/
abbrev metabolic_seifert_column_module {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) :=
  matrix_column_relation_quotient (seifert_laurent_matrix (metabolic_seifert_matrix P Q S))

private def lower_column {ι : Type*} : (ι → Λ) →ₗ[Λ] (ι ⊕ ι → Λ) :=
  LinearMap.pi (Sum.elim (fun _ => 0) fun j => LinearMap.proj j)

private theorem lower_column_apply {ι : Type*} (y : ι → Λ) : lower_column y = Sum.elim (0 : ι → Λ) y := by
  funext j
  cases j <;> rfl

private def upper_column {ι : Type*} : (ι ⊕ ι → Λ) →ₗ[Λ] (ι → Λ) :=
  LinearMap.pi fun j => LinearMap.proj (Sum.inl j)

private theorem upper_column_apply {ι : Type*} (y : ι ⊕ ι → Λ) : upper_column y = y ∘ Sum.inl := rfl

private theorem metabolic_block_action {ι : Type*} [Fintype ι] (P Q S : Matrix ι ι ℤ)
    (x y : ι → Λ) :
    (seifert_laurent_matrix (metabolic_seifert_matrix P Q S)).mulVec (Sum.elim x y) =
      Sum.elim ((metabolic_seifert_F P Q).mulVec y)
        ((metabolic_seifert_G P Q).mulVec x + (seifert_laurent_matrix S).mulVec y) := by
  rw [metabolic_seifert_laurent_blocks, Matrix.fromBlocks_mulVec]
  change Sum.elim ((0 : Matrix ι ι Λ).mulVec x + (metabolic_seifert_F P Q).mulVec y) _ = _
  rw [Matrix.zero_mulVec, zero_add]
  rfl

/-- The first arrow of (40.5) sends the lower column class to the columns of the full form. -/
def metabolic_seifert_lower_map {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q S : Matrix ι ι ℤ) :
    matrix_column_relation_quotient (metabolic_seifert_G P Q) →ₗ[Λ]
      metabolic_seifert_column_module P Q S :=
  Submodule.mapQ _ _ lower_column (by
    rintro _ ⟨v, rfl⟩
    refine ⟨Sum.elim v 0, ?_⟩
    rw [Matrix.toLin'_apply, metabolic_block_action, lower_column_apply, Matrix.toLin'_apply]
    simp)

/-- The second arrow of (40.5) reads the class of the upper coordinates. -/
def metabolic_seifert_upper_map {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q S : Matrix ι ι ℤ) :
    metabolic_seifert_column_module P Q S →ₗ[Λ]
      matrix_column_relation_quotient (metabolic_seifert_F P Q) :=
  Submodule.mapQ _ _ upper_column (by
    rintro _ ⟨v, rfl⟩
    refine ⟨v ∘ Sum.inr, ?_⟩
    rw [Matrix.toLin'_apply, upper_column_apply, Matrix.toLin'_apply,
      metabolic_seifert_laurent_blocks, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add]
    rfl)

@[simp]
theorem metabolic_seifert_lower_map_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) (y : ι → Λ) :
    metabolic_seifert_lower_map P Q S (Submodule.Quotient.mk y) = Submodule.Quotient.mk (Sum.elim (0 : ι → Λ) y) := by
  change Submodule.Quotient.mk (lower_column y) = _
  rw [lower_column_apply]

@[simp]
theorem metabolic_seifert_upper_map_mk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) (y : ι ⊕ ι → Λ) :
    metabolic_seifert_upper_map P Q S (Submodule.Quotient.mk y) = Submodule.Quotient.mk (y ∘ Sum.inl) := rfl

/-- The lower column map is injective because the upper relation block has zero kernel. -/
theorem metabolic_seifert_lower_map_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    Function.Injective (metabolic_seifert_lower_map P Q S) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [LinearMap.mem_ker, metabolic_seifert_lower_map_mk, Submodule.Quotient.mk_eq_zero] at ha
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨w, hw⟩ := ha
  let x := w ∘ Sum.inl
  let z := w ∘ Sum.inr
  have split : w = Sum.elim x z := by
    funext j
    cases j <;> rfl
  rw [Matrix.toLin'_apply, split, metabolic_block_action] at hw
  have hz : (metabolic_seifert_F P Q).mulVec z = 0 := by
    funext i
    exact congrFun hw (Sum.inl i)
  have z_zero : z = 0 := by
    by_contra nonzero
    exact (det_ne_zero_of_eval_one_unit _ (metabolic_eval_one_det_units P Q S h).1)
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, nonzero, hz⟩)
  refine ⟨x, ?_⟩
  rw [Matrix.toLin'_apply]
  rw [z_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at hw
  funext i
  exact congrFun hw (Sum.inr i)

/-- Every upper column class lifts to a column with zero lower coordinates. -/
theorem metabolic_seifert_upper_map_surjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) : Function.Surjective (metabolic_seifert_upper_map P Q S) := by
  intro a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨Submodule.Quotient.mk (Sum.elim x 0), rfl⟩

/-- The actual two quotient maps are exact at the middle module. -/
theorem metabolic_seifert_lower_range_eq_upper_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ) :
    LinearMap.range (metabolic_seifert_lower_map P Q S) = LinearMap.ker (metabolic_seifert_upper_map P Q S) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [LinearMap.mem_ker, metabolic_seifert_lower_map_mk, metabolic_seifert_upper_map_mk]
    rfl
  · intro a ha
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [LinearMap.mem_ker, metabolic_seifert_upper_map_mk, Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨w, hw⟩ := ha
    rw [Matrix.toLin'_apply] at hw
    let y := v ∘ Sum.inr - (seifert_laurent_matrix S).mulVec w
    refine ⟨Submodule.Quotient.mk y, ?_⟩
    rw [metabolic_seifert_lower_map_mk, Submodule.Quotient.eq]
    refine ⟨Sum.elim 0 (-w), ?_⟩
    rw [Matrix.toLin'_apply, metabolic_block_action, Matrix.mulVec_neg, Matrix.mulVec_neg,
      Matrix.mulVec_zero, zero_add]
    funext j
    cases j with
    | inl i =>
      change -((metabolic_seifert_F P Q).mulVec w) i = 0 - v (Sum.inl i)
      rw [zero_sub]
      exact congrArg Neg.neg (congrFun hw i)
    | inr i =>
      change -((seifert_laurent_matrix S).mulVec w) i = y i - v (Sum.inr i)
      simp [y, sub_sub_cancel_left]

/-- The arrows in (40.5) give a short exact sequence of the actual Laurent column modules. -/
theorem metabolic_seifert_short_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    Function.Injective (metabolic_seifert_lower_map P Q S) ∧
      LinearMap.range (metabolic_seifert_lower_map P Q S) = LinearMap.ker (metabolic_seifert_upper_map P Q S) ∧
      Function.Surjective (metabolic_seifert_upper_map P Q S) :=
  ⟨metabolic_seifert_lower_map_injective P Q S h, metabolic_seifert_lower_range_eq_upper_ker P Q S,
    metabolic_seifert_upper_map_surjective P Q S⟩

/-- The submodule generated by the lower columns of the full form. -/
def metabolic_seifert_last_columns {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q S : Matrix ι ι ℤ) :
    Submodule Λ (metabolic_seifert_column_module P Q S) :=
  LinearMap.range (metabolic_seifert_lower_map P Q S)

/-- Reading the pairing from a lower column only uses the inverse of the upper block. -/
theorem metabolic_seifert_lower_pairing_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1)
    (z : ι → Λ) (w : ι ⊕ ι → Λ) :
    seifert_pairing_value (metabolic_seifert_matrix P Q S) (Sum.elim 0 z) w =
      (seifert_fraction_involution ∘ embed ∘ z) ⬝ᵥ
        ((τ - 1) • ((embed).mapMatrix (metabolic_seifert_F P Q))⁻¹.mulVec (embed ∘ (w ∘ Sum.inl))) := by
  change (seifert_fraction_involution ∘ embed ∘ Sum.elim 0 z) ⬝ᵥ
    (seifert_pairing_matrix (metabolic_seifert_matrix P Q S)).mulVec (embed ∘ w) = _
  rw [seifert_pairing_matrix, metabolic_seifert_fraction_inverse P Q S h,
    Matrix.smul_mulVec, Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add, Matrix.zero_mulVec, add_zero,
    Pi.smul_apply]
  rfl

private theorem conjugate_embedded_coordinate {ι : Type*} [DecidableEq ι] (i : ι) :
    seifert_fraction_involution ∘ embed ∘ Pi.single i (1 : Λ) = Pi.single i (1 : K) := by
  funext j
  by_cases hij : j = i
  · subst j
    simp
  · simp [hij]

/-- The last columns pair to zero in the actual fraction-modulo-Laurent value quotient. -/
theorem metabolic_seifert_last_columns_isotropic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1)
    (x y : metabolic_seifert_column_module P Q S)
    (hx : x ∈ metabolic_seifert_last_columns P Q S) (hy : y ∈ metabolic_seifert_last_columns P Q S) :
    seifert_blanchfield_pairing (metabolic_seifert_matrix P Q S) h x y = 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [metabolic_seifert_lower_map_mk, metabolic_seifert_lower_map_mk,
    seifert_blanchfield_pairing_apply_mk, metabolic_seifert_lower_pairing_value P Q S h]
  have first : embed ∘ (Sum.elim (0 : ι → Λ) w ∘ Sum.inl) = 0 := by
    funext i
    exact map_zero embed
  rw [first, Matrix.mulVec_zero, smul_zero, dotProduct_zero]
  rfl

/-- Right orthogonality to the last columns in the actual module. -/
def metabolic_seifert_orthogonal_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    Submodule Λ (metabolic_seifert_column_module P Q S) where
  carrier := { y | ∀ x ∈ metabolic_seifert_last_columns P Q S,
    seifert_blanchfield_pairing (metabolic_seifert_matrix P Q S) h x y = 0 }
  zero_mem' := by
    intro x _
    simpa using seifert_blanchfield_pairing_smul_right (metabolic_seifert_matrix P Q S) h (0 : Λ) x 0
  add_mem' := by
    intro y z hy hz x hx
    rw [seifert_blanchfield_pairing_add_right, hy x hx, hz x hx, add_zero]
  smul_mem' := by
    intro a y hy x hx
    rw [seifert_blanchfield_pairing_smul_right, hy x hx, smul_zero]

private theorem metabolic_orthogonal_class_projects_to_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1)
    (a : metabolic_seifert_column_module P Q S)
    (ha : a ∈ metabolic_seifert_orthogonal_complement P Q S h) :
    metabolic_seifert_upper_map P Q S a = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  let F := metabolic_seifert_F P Q
  let Fq := (embed).mapMatrix F
  let x := w ∘ Sum.inl
  let value := (τ - 1) • Fq⁻¹.mulVec (embed ∘ x)
  have integral (i : ι) : ∃ b : Λ, embed b = value i := by
    let standard : ι → Λ := Pi.single i 1
    let b := metabolic_seifert_lower_map P Q S (Submodule.Quotient.mk standard)
    have hb : b ∈ metabolic_seifert_last_columns P Q S := ⟨Submodule.Quotient.mk standard, rfl⟩
    have hi := ha b hb
    change seifert_blanchfield_pairing (metabolic_seifert_matrix P Q S) h
      (metabolic_seifert_lower_map P Q S (Submodule.Quotient.mk standard)) (Submodule.Quotient.mk w) = 0 at hi
    rw [metabolic_seifert_lower_map_mk, seifert_blanchfield_pairing_apply_mk,
      metabolic_seifert_lower_pairing_value P Q S h] at hi
    change (Submodule.Quotient.mk ((seifert_fraction_involution ∘ embed ∘ standard) ⬝ᵥ value) :
      seifert_fraction_value_quotient) = 0 at hi
    rw [show seifert_fraction_involution ∘ embed ∘ standard = Pi.single i (1 : K) from
      conjugate_embedded_coordinate i, single_dotProduct, one_mul, Submodule.Quotient.mk_eq_zero] at hi
    exact hi
  choose b hb using integral
  have he : embed ∘ b = value := funext hb
  have Funit := (metabolic_seifert_fraction_block_det_units P Q S h).1
  have action : Fq.mulVec value = (τ - 1) • (embed ∘ x) := by
    dsimp [value]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ Funit, Matrix.one_mulVec]
  have lifted : F.mulVec b = (t - 1) • x := by
    funext i
    apply IsFractionRing.injective Λ K
    calc
      embed (F.mulVec b i) = (Fq.mulVec (embed ∘ b)) i := (embed).map_mulVec F b i
      _ = ((τ - 1) • (embed ∘ x)) i := by rw [he, action]
      _ = embed (((t - 1) • x) i) := by
        change (τ - 1) * embed (x i) = embed ((t - 1) * x i)
        rw [map_mul, map_sub, map_one]
  have killed : (t - 1) • (Submodule.Quotient.mk x : matrix_column_relation_quotient F) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨b, lifted⟩
  obtain ⟨⟨e, he⟩, _⟩ := metabolic_seifert_block_t_sub_one_equivs P Q S h
  rw [metabolic_seifert_upper_map_mk]
  change (Submodule.Quotient.mk x : matrix_column_relation_quotient F) = 0
  apply e.injective
  rw [map_zero, he]
  exact killed

/-- In the actual Laurent column quotient, the last columns equal their orthogonal complement. -/
theorem metabolic_seifert_last_columns_eq_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q S : Matrix ι ι ℤ)
    (h : (metabolic_seifert_matrix P Q S - (metabolic_seifert_matrix P Q S).transpose).det = 1) :
    metabolic_seifert_last_columns P Q S = metabolic_seifert_orthogonal_complement P Q S h := by
  apply le_antisymm
  · intro y hy x hx
    exact metabolic_seifert_last_columns_isotropic P Q S h x y hx hy
  · intro a ha
    change a ∈ LinearMap.range (metabolic_seifert_lower_map P Q S)
    rw [metabolic_seifert_lower_range_eq_upper_ker, LinearMap.mem_ker]
    exact metabolic_orthogonal_class_projects_to_zero P Q S h a ha

end

end MathLibrary.Topology

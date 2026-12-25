import MathLibrary.Topology.SeifertPairingExamples
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Specializing the trefoil pairing at t = -1

The specialization uses the actual trefoil column quotient and then kills t + 1.
The relevant fraction representatives belong to the localization at powers of D.
Their values at t = -1 define a nondegenerate pairing into the rational numbers modulo integers.
-/

namespace MathLibrary.Topology

noncomputable section

open scoped Matrix Pointwise

local notation "Λ" => LaurentPolynomial ℤ
local notation "K" => FractionRing Λ
local notation "t" => (LaurentPolynomial.T 1 : Λ)
local notation "tInv" => (LaurentPolynomial.T (-1) : Λ)
local notation "D" => trefoil_seifert_relation
local notation "V" => trefoil_seifert_matrix

/-- Laurent evaluation at the integer unit minus one. -/
def seifert_laurent_at_minus_one : Λ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

local notation "ev" => seifert_laurent_at_minus_one

@[simp]
theorem seifert_laurent_at_minus_one_T : ev t = -1 := by
  simp [seifert_laurent_at_minus_one, LaurentPolynomial.eval₂_T]

private theorem eval_C (a : ℤ) : ev (LaurentPolynomial.C a) = a := by
  simp [seifert_laurent_at_minus_one]

private theorem eval_T_inverse : ev tInv = -1 := by
  simp [seifert_laurent_at_minus_one, LaurentPolynomial.eval₂_T]

@[simp]
theorem trefoil_specialization_denominator_value : ev D = 3 := by
  have h₂ : (LaurentPolynomial.T 2 : Λ) = t ^ 2 := by norm_num [LaurentPolynomial.T_pow]
  rw [trefoil_seifert_relation, h₂, map_add, map_sub, map_pow, map_one,
    seifert_laurent_at_minus_one_T]
  norm_num

private abbrev minusOneIdeal : Ideal Λ := Ideal.span {t + 1}

private theorem eval_kills_minusOne : minusOneIdeal ≤ RingHom.ker ev := by
  apply Ideal.span_le.mpr
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  change ev (t + 1) = 0
  simp

/-- Evaluation identifies the Laurent quotient by t + 1 with the actual integers. -/
def seifert_laurent_minus_one_equiv : Λ ⧸ minusOneIdeal ≃+* ℤ := by
  let q := Ideal.Quotient.mk minusOneIdeal
  let f := Ideal.Quotient.lift minusOneIdeal ev fun _ h => RingHom.mem_ker.mp (eval_kills_minusOne h)
  let g := q.comp LaurentPolynomial.C
  have qt_zero : q (t + 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have qt : q t = -1 := by
    rw [map_add, map_one] at qt_zero
    exact eq_neg_of_add_eq_zero_left qt_zero
  have qti : q tInv = -1 := by
    have mul_t : tInv * t = 1 := by
      rw [← LaurentPolynomial.T_add]
      norm_num [LaurentPolynomial.T_zero]
    have h := congrArg q mul_t
    rw [map_mul, map_one, qt] at h
    calc
      q tInv = -(q tInv * (-1)) := by ring
      _ = -1 := by rw [h]
  let h := g.comp ev
  have ht : h t = q t := by
    change q (LaurentPolynomial.C (ev t)) = q t
    rw [seifert_laurent_at_minus_one_T, qt]
    norm_num
  have hti : h tInv = q tInv := by
    change q (LaurentPolynomial.C (ev tInv)) = q tInv
    rw [eval_T_inverse, qti]
    norm_num
  have hT (n : ℤ) : h (LaurentPolynomial.T n) = q (LaurentPolynomial.T n) := by
    cases n with
    | ofNat n =>
      have he : (LaurentPolynomial.T (n : ℤ) : Λ) = t ^ n := by
        rw [LaurentPolynomial.T_pow, mul_one]
      change h (LaurentPolynomial.T (n : ℤ)) = q (LaurentPolynomial.T (n : ℤ))
      rw [he, map_pow, map_pow, ht]
    | negSucc n =>
      have he : (LaurentPolynomial.T (Int.negSucc n) : Λ) = tInv ^ (n + 1) := by
        rw [LaurentPolynomial.T_pow]
        congr 1
        omega
      rw [he, map_pow, map_pow, hti]
  apply RingEquiv.ofRingHom f g
  · apply RingHom.ext
    intro a
    change f (q (LaurentPolynomial.C a)) = a
    rw [Ideal.Quotient.lift_mk, eval_C]
  · apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change g (f (q a)) = q a
    rw [Ideal.Quotient.lift_mk]
    change h a = q a
    induction a using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | C_mul_T n a =>
      rw [map_mul, map_mul, hT]
      change q (LaurentPolynomial.C (ev (LaurentPolynomial.C a))) * q (LaurentPolynomial.T n) = _
      rw [eval_C]

@[simp]
theorem seifert_laurent_minus_one_equiv_mk (a : Λ) :
    seifert_laurent_minus_one_equiv (Ideal.Quotient.mk minusOneIdeal a) = ev a := rfl

private abbrev cyclicIdeal : Ideal Λ := Ideal.span {D}
private abbrev trefoilColumnModule := matrix_column_relation_quotient (seifert_laurent_matrix V)
private abbrev mappedMinusOneIdeal : Ideal (Λ ⧸ cyclicIdeal) :=
  minusOneIdeal.map (Ideal.Quotient.mk cyclicIdeal)
private abbrev mappedCyclicIdeal : Ideal (Λ ⧸ minusOneIdeal) :=
  cyclicIdeal.map (Ideal.Quotient.mk minusOneIdeal)

/-- The actual image of multiplication by t + 1 in the trefoil column module. -/
def trefoil_t_plus_one_submodule : Submodule Λ trefoilColumnModule :=
  (t + 1) • (⊤ : Submodule Λ trefoilColumnModule)

private theorem specialized_relation_correspondence :
    trefoil_t_plus_one_submodule.map trefoil_seifert_cyclic_equiv.toLinearMap =
      (mappedMinusOneIdeal : Submodule (Λ ⧸ cyclicIdeal) (Λ ⧸ cyclicIdeal)).restrictScalars Λ := by
  rw [trefoil_t_plus_one_submodule, Submodule.map_pointwise_smul, Submodule.map_top,
    LinearMap.range_eq_top.mpr trefoil_seifert_cyclic_equiv.surjective]
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  change (∃ y ∈ (⊤ : Submodule Λ (Λ ⧸ cyclicIdeal)), (t + 1) • y = x) ↔
    x ∈ Ideal.map (Ideal.Quotient.mk cyclicIdeal) (Ideal.span {t + 1})
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  simp only [Submodule.mem_top, true_and]
  constructor <;> rintro ⟨y, h⟩ <;> exact ⟨y, h.symm⟩

private def trefoil_specialization_cyclic_equiv :
    (trefoilColumnModule ⧸ trefoil_t_plus_one_submodule) ≃ₗ[Λ]
      (Λ ⧸ cyclicIdeal) ⧸ mappedMinusOneIdeal :=
  (Submodule.Quotient.equiv _ _ trefoil_seifert_cyclic_equiv specialized_relation_correspondence).trans
    (Submodule.Quotient.restrictScalarsEquiv Λ _)

private theorem mappedCyclicIdeal_eval :
    Ideal.span {(3 : ℤ)} = mappedCyclicIdeal.map (seifert_laurent_minus_one_equiv : _ →+* ℤ) := by
  rw [Ideal.map_map]
  change _ = (Ideal.span {D}).map _
  rw [Ideal.map_span, Set.image_singleton]
  change _ = Ideal.span {seifert_laurent_minus_one_equiv (Ideal.Quotient.mk minusOneIdeal D)}
  rw [seifert_laurent_minus_one_equiv_mk, trefoil_specialization_denominator_value]

/-- The actual trefoil Alexander module modulo (t+1) is the additive group ZMod 3. -/
def trefoil_specialization_equiv : (trefoilColumnModule ⧸ trefoil_t_plus_one_submodule) ≃+ ZMod 3 :=
  trefoil_specialization_cyclic_equiv.toAddEquiv.trans
    (((DoubleQuot.quotQuotEquivComm cyclicIdeal minusOneIdeal).trans
      (Ideal.quotientEquiv _ _ seifert_laurent_minus_one_equiv mappedCyclicIdeal_eval)).trans
        (Int.quotientSpanNatEquivZMod 3)).toAddEquiv

/-- Laurent conjugation is invisible at the unit minus one. -/
theorem seifert_laurent_minus_one_invert (a : Λ) : ev (LaurentPolynomial.invert a) = ev a := by
  have hT (n : ℤ) : ev (LaurentPolynomial.invert (LaurentPolynomial.T n)) =
      ev (LaurentPolynomial.T n) := by
    rw [LaurentPolynomial.invert_T]
    simp [seifert_laurent_at_minus_one, LaurentPolynomial.eval₂_T, zpow_neg, ← inv_zpow]
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | C_mul_T n a => rw [map_mul, map_mul, map_mul, LaurentPolynomial.invert_C, hT]

private theorem trefoil_D_ne_zero : D ≠ 0 := by
  intro h
  have evaluated := congrArg ev h
  rw [trefoil_specialization_denominator_value, map_zero] at evaluated
  norm_num at evaluated

local notation "L" => Localization.Away D
local notation "embed" => (algebraMap Λ K)
local notation "localize" => (algebraMap Λ L)

private theorem fraction_D_ne_zero : embed D ≠ 0 :=
  fun h => trefoil_D_ne_zero (IsFractionRing.injective Λ K (by simpa only [map_zero] using h))

private def rational_laurent_at_minus_one : Λ →+* ℚ := (Int.castRingHom ℚ).comp ev

private theorem rational_eval_D : rational_laurent_at_minus_one D = 3 := by
  simp [rational_laurent_at_minus_one]

/-- The fraction interpretation of the localization at powers of D. -/
def trefoil_local_fraction_embedding : L →+* K :=
  IsLocalization.Away.lift D (g := embed) (isUnit_iff_ne_zero.mpr fraction_D_ne_zero)

/-- Evaluation at minus one is defined on the localization at powers of D. -/
def trefoil_local_fraction_at_minus_one : L →+* ℚ :=
  IsLocalization.Away.lift D (g := rational_laurent_at_minus_one) (isUnit_iff_ne_zero.mpr (by
    rw [rational_eval_D]
    norm_num))

private theorem fraction_embedding_base (a : Λ) :
    trefoil_local_fraction_embedding (localize a) = embed a := IsLocalization.Away.lift_eq _ _ _

private theorem local_eval_base (a : Λ) :
    trefoil_local_fraction_at_minus_one (localize a) = (ev a : ℚ) := IsLocalization.Away.lift_eq _ _ _

/-- Elements evaluated at minus one form a subring of the actual fraction field. -/
theorem trefoil_local_fraction_embedding_injective : Function.Injective trefoil_local_fraction_embedding := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers D) _).mpr
  intro x y
  rw [fraction_embedding_base, fraction_embedding_base]
  have hregular : Submonoid.powers D ≤ nonZeroDivisors Λ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr trefoil_D_ne_zero)
  exact (IsLocalization.injective L hregular).eq_iff.trans (IsFractionRing.injective Λ K).eq_iff.symm

private theorem away_inverse {F : Type*} [Field F] (f : L →+* F)
    (hD : f (localize D) ≠ 0) : f (IsLocalization.Away.invSelf D) = (f (localize D))⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ hD).mp
  rw [mul_comm, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

/-- The localized representative of the pairing of a and b times the cyclic generator. -/
def trefoil_local_pairing_representative (a b : Λ) : L :=
  localize ((-t) * LaurentPolynomial.invert a * b) * IsLocalization.Away.invSelf D

/-- The localized representative evaluates by the product of two integral evaluations divided by 3. -/
theorem trefoil_local_pairing_representative_eval (a b : Λ) :
    trefoil_local_fraction_at_minus_one (trefoil_local_pairing_representative a b) =
      (ev a : ℚ) * (ev b : ℚ) / 3 := by
  have hD : trefoil_local_fraction_at_minus_one (localize D) ≠ 0 := by
    rw [local_eval_base, trefoil_specialization_denominator_value]
    norm_num
  rw [trefoil_local_pairing_representative, map_mul, local_eval_base,
    away_inverse _ hD, local_eval_base, trefoil_specialization_denominator_value,
    map_mul, map_mul, map_neg, seifert_laurent_at_minus_one_T, neg_neg,
    seifert_laurent_minus_one_invert, one_mul, Int.cast_mul]
  rfl

private abbrev trefoil_cyclic_generator : trefoilColumnModule :=
  Submodule.Quotient.mk (Pi.single (1 : Fin 2) 1)

local notation "τ" => embed t
local notation "Δ" => embed D

/-- In the true value quotient, the cyclic generator pairs with itself as in (39.4). -/
theorem trefoil_specialization_generator_pairing :
    seifert_blanchfield_pairing V trefoil_seifert_intersection_det trefoil_cyclic_generator
      trefoil_cyclic_generator = Submodule.Quotient.mk (-τ / Δ) := by
  rw [seifert_blanchfield_pairing_apply_mk, seifert_pairing_value_coordinate, trefoil_seifert_pairing_matrix]
  change (Submodule.Quotient.mk (((τ - 1) / Δ) * (τ - 1)) : seifert_fraction_value_quotient) = _
  have t_square : (LaurentPolynomial.T 2 : Λ) = t ^ 2 := by
    norm_num [LaurentPolynomial.T_pow]
  have hdelta : Δ = τ ^ 2 - τ + 1 := by
    rw [trefoil_seifert_relation, t_square, map_add, map_sub, map_pow, map_one]
  have hvalue : ((τ - 1) / Δ) * (τ - 1) = (-τ) / Δ + 1 := by
    calc
      _ = ((τ - 1) ^ 2) / Δ := by ring
      _ = (-τ + Δ) / Δ := by congr 1; rw [hdelta]; ring
      _ = _ := by rw [add_div, div_self fraction_D_ne_zero]
  rw [hvalue, Submodule.Quotient.eq]
  refine ⟨1, ?_⟩
  change embed 1 = (-τ / Δ + 1) - (-τ / Δ)
  rw [map_one]
  ring

/-- The chosen local representative gives the actual original Blanchfield value. -/
theorem trefoil_local_pairing_represents_blanchfield (a b : Λ) :
    (Submodule.Quotient.mk (trefoil_local_fraction_embedding (trefoil_local_pairing_representative a b)) :
      seifert_fraction_value_quotient) =
      seifert_blanchfield_pairing V trefoil_seifert_intersection_det (a • trefoil_cyclic_generator)
        (b • trefoil_cyclic_generator) := by
  have hD : trefoil_local_fraction_embedding (localize D) ≠ 0 := by
    rw [fraction_embedding_base]
    exact fraction_D_ne_zero
  rw [seifert_blanchfield_pairing_smul_left, seifert_blanchfield_pairing_smul_right,
    trefoil_specialization_generator_pairing, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, trefoil_local_pairing_representative, map_mul,
    fraction_embedding_base, away_inverse _ hD, fraction_embedding_base,
    map_mul, map_mul, map_neg]
  congr 1
  simp only [Algebra.smul_def, div_eq_mul_inv]
  ring

private theorem specialization_cyclic_mk (x : trefoilColumnModule) :
    trefoil_specialization_cyclic_equiv (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk mappedMinusOneIdeal (trefoil_seifert_cyclic_equiv x) := rfl

/-- On the actual iterated quotient, the isomorphism sends a column to its cyclic coefficient at -1. -/
theorem trefoil_specialization_on_column (x : Fin 2 → Λ) :
    trefoil_specialization_equiv (Submodule.Quotient.mk (Submodule.Quotient.mk x)) =
      (ev (x 1 - (t - 1) * x 0) : ZMod 3) := by
  change Int.quotientSpanNatEquivZMod 3 (Ideal.quotientEquiv _ _ seifert_laurent_minus_one_equiv
    mappedCyclicIdeal_eval (DoubleQuot.quotQuotEquivComm cyclicIdeal minusOneIdeal
      (trefoil_specialization_cyclic_equiv (Submodule.Quotient.mk (Submodule.Quotient.mk x))))) = _
  rw [specialization_cyclic_mk, trefoil_seifert_cyclic_equiv_apply_mk]
  change Int.quotientSpanNatEquivZMod 3 (Ideal.quotientEquiv _ _ seifert_laurent_minus_one_equiv
    mappedCyclicIdeal_eval (DoubleQuot.quotQuotEquivComm cyclicIdeal minusOneIdeal
      (DoubleQuot.quotQuotMk cyclicIdeal minusOneIdeal (x 1 - (t - 1) * x 0)))) = _
  rw [DoubleQuot.quotQuotEquivComm_quotQuotMk]
  unfold DoubleQuot.quotQuotMk
  rw [RingHom.comp_apply, Ideal.quotientEquiv_mk, seifert_laurent_minus_one_equiv_mk]
  exact RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 3) _

@[simp]
theorem trefoil_specialization_on_cyclic_multiple (a : Λ) :
    trefoil_specialization_equiv (Submodule.Quotient.mk (a • trefoil_cyclic_generator)) =
      (ev a : ZMod 3) := by
  have h : a • trefoil_cyclic_generator = Submodule.Quotient.mk (Pi.single (1 : Fin 2) a) := by
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    funext i
    by_cases hi : i = 1
    · subst i
      simp
    · simp [hi]
  rw [h, trefoil_specialization_on_column]
  simp

/-- Every actual specialized class has a cyclic Laurent representative. -/
theorem trefoil_specialization_has_cyclic_representative
    (x : trefoilColumnModule ⧸ trefoil_t_plus_one_submodule) :
    ∃ a : Λ, Submodule.Quotient.mk (a • trefoil_cyclic_generator) = x := by
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (trefoil_specialization_equiv x)
  refine ⟨LaurentPolynomial.C n, trefoil_specialization_equiv.injective ?_⟩
  rw [trefoil_specialization_on_cyclic_multiple, eval_C, hn]

local notation "QZ" => AddCircle (1 : ℚ)

private def integral_thirds : ℤ →+ QZ where
  toFun n := (((n : ℚ) / 3 : ℚ) : QZ)
  map_zero' := by simp
  map_add' a b := by
    change (((↑(a + b) : ℚ) / 3 : ℚ) : QZ) = _
    rw [Int.cast_add, add_div, AddCircle.coe_add]

private theorem integral_thirds_kills_three : integral_thirds 3 = 0 := by
  change (((3 : ℚ) / 3 : ℚ) : QZ) = 0
  rw [div_self (by norm_num : (3 : ℚ) ≠ 0), AddCircle.coe_period]

/-- The injection a ↦ a/3 modulo integers on the actual quotient ZMod 3. -/
def trefoil_specialized_thirds : ZMod 3 →+ QZ :=
  ZMod.lift 3 ⟨integral_thirds, integral_thirds_kills_three⟩

@[simp]
theorem trefoil_specialized_thirds_int (n : ℤ) :
    trefoil_specialized_thirds (n : ZMod 3) = (((n : ℚ) / 3 : ℚ) : QZ) :=
  ZMod.lift_coe 3 ⟨integral_thirds, integral_thirds_kills_three⟩ n

theorem trefoil_specialized_thirds_injective : Function.Injective trefoil_specialized_thirds := by
  unfold trefoil_specialized_thirds
  apply (ZMod.lift_injective 3).mpr
  intro n hn
  change (((n : ℚ) / 3 : ℚ) : QZ) = 0 at hn
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).mp hn
  have hq : (k : ℚ) = (n : ℚ) / 3 := by simpa [zsmul_eq_mul] using hk
  have hq' : (3 : ℚ) * (k : ℚ) = (n : ℚ) := by
    simpa only [mul_comm] using (eq_div_iff (by norm_num : (3 : ℚ) ≠ 0)).mp hq
  have hz : (3 : ℤ) * k = n := by exact_mod_cast hq'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mpr ⟨k, hz.symm⟩

/-- The specialized pairing is biadditive on the actual iterated quotient. -/
def trefoil_specialized_pairing :
    (trefoilColumnModule ⧸ trefoil_t_plus_one_submodule) →+
      ((trefoilColumnModule ⧸ trefoil_t_plus_one_submodule) →+ QZ) where
  toFun x := {
    toFun y := trefoil_specialized_thirds (trefoil_specialization_equiv x * trefoil_specialization_equiv y)
    map_zero' := by rw [map_zero, mul_zero, map_zero]
    map_add' y z := by rw [map_add, mul_add, map_add]
  }
  map_zero' := by ext; simp
  map_add' x z := by ext; simp [add_mul]

/-- Two localized representatives of the same original quotient value specialize to the same class. -/
theorem trefoil_specialization_respects_fraction_class (x y : L)
    (h : (Submodule.Quotient.mk (trefoil_local_fraction_embedding x) : seifert_fraction_value_quotient) =
      Submodule.Quotient.mk (trefoil_local_fraction_embedding y)) :
    (trefoil_local_fraction_at_minus_one x : QZ) = (trefoil_local_fraction_at_minus_one y : QZ) := by
  rw [Submodule.Quotient.eq] at h
  obtain ⟨a, ha⟩ := h
  change embed a = trefoil_local_fraction_embedding x - trefoil_local_fraction_embedding y at ha
  have hd : x - y = localize a := trefoil_local_fraction_embedding_injective (by
    rw [map_sub, fraction_embedding_base, ha])
  have hd' := congrArg trefoil_local_fraction_at_minus_one hd
  rw [map_sub, local_eval_base] at hd'
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, hd']
  exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨ev a, by simp [zsmul_eq_mul]⟩

/-- The actual specialized pairing equals the evaluation of the localized Blanchfield representative. -/
theorem trefoil_specialized_pairing_value (a b : Λ) :
    trefoil_specialized_pairing (Submodule.Quotient.mk (a • trefoil_cyclic_generator))
      (Submodule.Quotient.mk (b • trefoil_cyclic_generator)) =
      (trefoil_local_fraction_at_minus_one (trefoil_local_pairing_representative a b) : QZ) := by
  change trefoil_specialized_thirds
    (trefoil_specialization_equiv (Submodule.Quotient.mk (a • trefoil_cyclic_generator)) *
      trefoil_specialization_equiv (Submodule.Quotient.mk (b • trefoil_cyclic_generator))) = _
  rw [trefoil_specialization_on_cyclic_multiple, trefoil_specialization_on_cyclic_multiple,
    ← Int.cast_mul, trefoil_specialized_thirds_int, Int.cast_mul,
    trefoil_local_pairing_representative_eval]

/-- The specialized value is obtained from any localized representative of the original value class. -/
theorem trefoil_specialized_pairing_of_representative (a b : Λ) (x : L)
    (h : (Submodule.Quotient.mk (trefoil_local_fraction_embedding x) : seifert_fraction_value_quotient) =
      seifert_blanchfield_pairing V trefoil_seifert_intersection_det (a • trefoil_cyclic_generator)
        (b • trefoil_cyclic_generator)) :
    trefoil_specialized_pairing (Submodule.Quotient.mk (a • trefoil_cyclic_generator))
      (Submodule.Quotient.mk (b • trefoil_cyclic_generator)) =
      (trefoil_local_fraction_at_minus_one x : QZ) := by
  rw [trefoil_specialized_pairing_value]
  exact trefoil_specialization_respects_fraction_class _ _
    ((trefoil_local_pairing_represents_blanchfield a b).trans h.symm)

/-- In integer lifts of the specialized coordinates, the pairing is ab/3 modulo the integers. -/
theorem trefoil_specialized_pairing_in_zmod_coordinates (a b : ℤ) :
    trefoil_specialized_pairing (trefoil_specialization_equiv.symm (a : ZMod 3))
      (trefoil_specialization_equiv.symm (b : ZMod 3)) = (((a : ℚ) * (b : ℚ) / 3 : ℚ) : QZ) := by
  change trefoil_specialized_thirds
    (trefoil_specialization_equiv (trefoil_specialization_equiv.symm (a : ZMod 3)) *
      trefoil_specialization_equiv (trefoil_specialization_equiv.symm (b : ZMod 3))) = _
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← Int.cast_mul,
    trefoil_specialized_thirds_int, Int.cast_mul]

/-- The generator represents 1/3 modulo the integers. -/
theorem trefoil_specialized_pairing_generator :
    trefoil_specialized_pairing (Submodule.Quotient.mk trefoil_cyclic_generator)
      (Submodule.Quotient.mk trefoil_cyclic_generator) = ((1 / 3 : ℚ) : QZ) := by
  simpa [trefoil_local_pairing_representative_eval] using trefoil_specialized_pairing_value (1 : Λ) 1

/-- The specialized pairing has zero left and right radicals. -/
theorem trefoil_specialized_pairing_nondegenerate
    (x : trefoilColumnModule ⧸ trefoil_t_plus_one_submodule) :
    ((∀ y, trefoil_specialized_pairing x y = 0) → x = 0) ∧
    ((∀ y, trefoil_specialized_pairing y x = 0) → x = 0) := by
  constructor <;> intro h
  · have hx := h (trefoil_specialization_equiv.symm 1)
    change trefoil_specialized_thirds (trefoil_specialization_equiv x *
      trefoil_specialization_equiv (trefoil_specialization_equiv.symm 1)) = 0 at hx
    rw [AddEquiv.apply_symm_apply, mul_one] at hx
    apply trefoil_specialization_equiv.injective
    rw [map_zero]
    exact trefoil_specialized_thirds_injective (hx.trans (map_zero _).symm)
  · have hx := h (trefoil_specialization_equiv.symm 1)
    change trefoil_specialized_thirds (trefoil_specialization_equiv
      (trefoil_specialization_equiv.symm 1) * trefoil_specialization_equiv x) = 0 at hx
    rw [AddEquiv.apply_symm_apply, one_mul] at hx
    apply trefoil_specialization_equiv.injective
    rw [map_zero]
    exact trefoil_specialized_thirds_injective (hx.trans (map_zero _).symm)

end

end MathLibrary.Topology

import MathLibrary.Combinatorics.Singer.Construction.SingerDifferenceSet

namespace MathLibrary.Combinatorics.Singer.Relabeling

open DifferenceSets QuotientIntersection

noncomputable section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Residues modulo the order of Singer's unit quotient. -/
abbrev SingerLabels (F : Type*) := ZMod (Nat.card F ^ 2 + Nat.card F + 1)

/-- Replacing a representative by a base-unit multiple rescales the trace
after multiplication by any further extension unit. -/
theorem trace_mul_eq_smul_of_class_eq (a b x : Lˣ)
    (h : unit_class K L a = unit_class K L b) :
    ∃ k : Kˣ, (a : L) = (k : K) • (b : L) ∧
      Algebra.trace K L ((a * x : Lˣ) : L) =
        (k : K) • Algebra.trace K L ((b * x : Lˣ) : L) := by
  obtain ⟨k, hk⟩ := (unit_class_eq_iff_scalar K L b a).mp h.symm
  exact ⟨k, hk, by rw [Units.val_mul, hk, smul_mul_assoc, map_smul, Units.val_mul]⟩

/-- The original Singer coordinates, with the additive type tags resolved. -/
abbrev singer_coordinates [Finite K] [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) (γ : Lˣ) (generator : ∀ x, x ∈ Subgroup.zpowers γ) :
    SingerLabels K ≃+ Additive (SingerQuotient K L) :=
  (unit_quotient_coordinates K L degree γ generator).toAdditive

/-- The residues whose cosets have trace zero after multiplication by a. -/
def multiplied_trace_support {v : ℕ} [NeZero v]
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) (a : Lˣ) : Finset (ZMod v) := by
  classical
  exact Finset.univ.filter (fun i ↦
    unit_class K L a * Additive.toMul (coordinates i) ∈ trace_zero_cosets K L)

/-- A multiplier with coordinate t shifts the trace-zero support by -t. -/
theorem multiplied_trace_support_eq_translate [Finite L] {v : ℕ} [NeZero v]
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) (a : Lˣ) (t : ZMod v)
    (ha : unit_class K L a = Additive.toMul (coordinates t)) :
    multiplied_trace_support K L coordinates a =
      (indexed_trace_support K L coordinates).image (fun i ↦ i - t) := by
  classical
  ext i
  simp only [multiplied_trace_support, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  have hmul : unit_class K L a * Additive.toMul (coordinates i) =
      Additive.toMul (coordinates (i + t)) := by
    rw [ha, add_comm i t, map_add]
    rfl
  rw [hmul, ← mem_indexed_trace_support]
  constructor
  · intro hi
    exact ⟨i + t, hi, by simp⟩
  · rintro ⟨j, hj, hji⟩
    exact (sub_eq_iff_eq_add.mp hji) ▸ hj

/-- At each integer index the multiplied support tests the actual trace of aγ^i. -/
theorem mem_multiplied_singer_support_intCast [Finite K] [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) (γ : Lˣ) (generator : ∀ x, x ∈ Subgroup.zpowers γ)
    (a : Lˣ) (i : ℤ) :
    (i : SingerLabels K) ∈ multiplied_trace_support K L
      (singer_coordinates K L degree γ generator) a ↔
      Algebra.trace K L ((a * γ ^ i : Lˣ) : L) = 0 := by
  classical
  simp only [multiplied_trace_support, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcoordinate :
      Additive.toMul (singer_coordinates K L degree γ generator (i : SingerLabels K)) =
        unit_class K L (γ ^ i) :=
    unit_quotient_coordinates_intCast K L degree γ generator i
  rw [hcoordinate, ← map_mul (unit_class K L) a (γ ^ i), unit_class_mem_trace_zero_cosets_iff]

/-- Multiplication by a residue unit is an additive change of labels. -/
def unit_index_equiv {v : ℕ} (u : (ZMod v)ˣ) : ZMod v ≃+ ZMod v :=
  { toEquiv := u.mulLeft
    map_add' := mul_add (u : ZMod v) }

/-- The new residue i denotes the old residue ui. -/
def power_coordinates {v : ℕ}
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) (u : (ZMod v)ˣ) :
    ZMod v ≃+ Additive (SingerQuotient K L) :=
  (unit_index_equiv u).trans coordinates

/-- The power coordinates label integer powers of the new quotient generator. -/
theorem power_coordinates_intCast {v : ℕ}
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) (u : (ZMod v)ˣ) (i : ℤ) :
    Additive.toMul (power_coordinates K L coordinates u (i : ZMod v)) =
      (Additive.toMul (coordinates (u : ZMod v))) ^ i := by
  change Additive.toMul (coordinates ((u : ZMod v) * (i : ZMod v))) = _
  rw [show (u : ZMod v) * (i : ZMod v) = i • (u : ZMod v) by rw [zsmul_eq_mul, mul_comm],
    map_zsmul]
  rfl

/-- The unit-rescaled residue 1 generates the quotient group. -/
theorem power_coordinates_generator {v : ℕ}
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) (u : (ZMod v)ˣ) :
    ∀ g : SingerQuotient K L, g ∈ Subgroup.zpowers (Additive.toMul (coordinates (u : ZMod v))) := by
  intro g
  obtain ⟨x, hx⟩ := (power_coordinates K L coordinates u).surjective (Additive.ofMul g)
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective x
  exact Subgroup.mem_zpowers_iff.mpr ⟨i, by
    rw [← power_coordinates_intCast K L coordinates u i, hi, hx]
    rfl⟩

/-- Any unit representative of the new quotient generator gives the same
trace test for all integer labels. -/
theorem mem_power_indexed_trace_support_intCast [Finite L] {v : ℕ}
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) (u : (ZMod v)ˣ)
    (δ : Lˣ) (hδ : unit_class K L δ = Additive.toMul (coordinates (u : ZMod v))) (i : ℤ) :
    (i : ZMod v) ∈ indexed_trace_support K L (power_coordinates K L coordinates u) ↔
      Algebra.trace K L ((δ ^ i : Lˣ) : L) = 0 := by
  rw [mem_indexed_trace_support, power_coordinates_intCast, ← hδ, ← map_zpow (unit_class K L) δ i,
    unit_class_mem_trace_zero_cosets_iff]

/-- A coprime change of exponent tests the actual trace of (γ^u)^i. -/
theorem mem_coprime_power_singer_support_intCast [Finite L] [Finite K] [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) (γ : Lˣ) (generator : ∀ x, x ∈ Subgroup.zpowers γ)
    (u : ℕ) (hu : Nat.Coprime u (Nat.card K ^ 2 + Nat.card K + 1)) (i : ℤ) :
    (i : SingerLabels K) ∈ indexed_trace_support K L
      (power_coordinates K L (singer_coordinates K L degree γ generator)
        (ZMod.unitOfCoprime u hu)) ↔
      Algebra.trace K L (((γ ^ u) ^ i : Lˣ) : L) = 0 := by
  apply mem_power_indexed_trace_support_intCast
  rw [ZMod.coe_unitOfCoprime]
  have h := unit_quotient_coordinates_intCast K L degree γ generator (u : ℤ)
  simpa only [Int.cast_natCast, zpow_natCast] using h.symm

/-- Pulling back the support along multiplication by u is its image under multiplication
by the inverse residue unit. -/
theorem power_indexed_trace_support_eq_inverse_image [Finite L] {v : ℕ}
    (coordinates : ZMod v ≃+ Additive (SingerQuotient K L)) (u : (ZMod v)ˣ) :
    indexed_trace_support K L (power_coordinates K L coordinates u) =
      (indexed_trace_support K L coordinates).image (fun i ↦ ((u⁻¹ : (ZMod v)ˣ) : ZMod v) * i) := by
  ext i
  rw [mem_indexed_trace_support, Finset.mem_image]
  change Additive.toMul (coordinates (unit_index_equiv u i)) ∈ trace_zero_cosets K L ↔ _
  rw [← mem_indexed_trace_support]
  constructor
  · intro hi
    exact ⟨unit_index_equiv u i, hi, (unit_index_equiv u).symm_apply_apply i⟩
  · rintro ⟨j, hj, he⟩
    change (unit_index_equiv u).symm j = i at he
    rwa [← he, AddEquiv.apply_symm_apply]

/-- Both actual Singer trace sets are the specified affine images and have the
same difference-set parameters in the same residue group. -/
theorem singer_index_actions [Finite L] [Finite K] [FiniteDimensional K L]
    (degree : Module.finrank K L = 3) (γ : Lˣ) (generator : ∀ x, x ∈ Subgroup.zpowers γ)
    (a : Lˣ) (t : SingerLabels K)
    (ha : unit_class K L a =
      Additive.toMul ((singer_coordinates K L degree γ generator) t))
    (u : ℕ) (hu : Nat.Coprime u (Nat.card K ^ 2 + Nat.card K + 1)) :
    let e := singer_coordinates K L degree γ generator
    let w : (SingerLabels K)ˣ := ZMod.unitOfCoprime u hu
    let D := singer_difference_set K L degree γ generator
    let T := multiplied_trace_support K L e a
    let U := indexed_trace_support K L (power_coordinates K L e w)
    T = D.image (fun i ↦ i - t) ∧
      U = D.image (fun i ↦ ((w⁻¹ : (SingerLabels K)ˣ) : SingerLabels K) * i) ∧
      IsDifferenceSet T (Nat.card K + 1) 1 ∧
      IsDifferenceSet U (Nat.card K + 1) 1 := by
  let e := singer_coordinates K L degree γ generator
  let w : (SingerLabels K)ˣ := ZMod.unitOfCoprime u hu
  let D := singer_difference_set K L degree γ generator
  have hT : multiplied_trace_support K L e a = D.image (fun i ↦ i - t) :=
    multiplied_trace_support_eq_translate K L e a t ha
  have hU : indexed_trace_support K L (power_coordinates K L e w) =
      D.image (fun i ↦ ((w⁻¹ : (SingerLabels K)ˣ) : SingerLabels K) * i) :=
    power_indexed_trace_support_eq_inverse_image K L e w
  have hD : IsDifferenceSet D (Nat.card K + 1) 1 := singer_is_difference_set K L degree γ generator
  refine ⟨hT, hU, ?_, ?_⟩
  · rw [hT]
    simpa only [one_mul, sub_eq_add_neg] using
      cyclic_difference_set_mul_add hD 1 isUnit_one (-t)
  · rw [hU]
    simpa only [add_zero] using
      cyclic_difference_set_mul_add hD (w⁻¹ : (SingerLabels K)ˣ).val (w⁻¹).isUnit 0

end

end MathLibrary.Combinatorics.Singer.Relabeling

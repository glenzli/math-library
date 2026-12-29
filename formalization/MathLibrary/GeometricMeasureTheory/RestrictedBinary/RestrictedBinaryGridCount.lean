import MathLibrary.GeometricMeasureTheory.RestrictedBinary.RestrictedBinaryDigits
import MathLibrary.GeometricMeasureTheory.CantorMass.DyadicWordMass
import MathLibrary.GeometricMeasureTheory.GridProducts.GridBoundaryExample

namespace MathLibrary.GeometricMeasureTheory

open Set Metric
open scoped Topology

/-- The number of permitted positions among the first k positive positions.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
noncomputable def restrictedBinaryPositionCount (S : Set ℕ) (k : ℕ) : ℕ :=
  (S ∩ Icc 1 k).ncard

/-- All finite prefixes obey the same restrictions at positive positions. -/
def RestrictedBinaryPrefix (S : Set ℕ) (k : ℕ) :=
  {p : Fin k → Fin 2 // ∀ i, i.val + 1 ∉ S → p i = 0}

private def binaryDigitBit (d : Fin 2) : Bool :=
  decide (d.val = 1)

private theorem binaryDigitBit_toNat (d : Fin 2) : (binaryDigitBit d).toNat = d.val := by
  by_cases h : d.val = 1
  · simp [binaryDigitBit, h, Bool.toNat]
  · have hZero : d.val = 0 := by have := d.isLt; omega
    simp [binaryDigitBit, hZero, Bool.toNat]

private theorem binaryDigitBit_injective : Function.Injective binaryDigitBit := by
  intro a b h
  apply Fin.ext
  simpa only [binaryDigitBit_toNat] using congrArg Bool.toNat h

private def binaryPrefixList {k : ℕ} (p : Fin k → Fin 2) : List Bool :=
  List.ofFn (fun i => binaryDigitBit (p i))

/-- Each prefix index is the integer code of its actual binary word. -/
def restrictedBinaryPrefixCode {S : Set ℕ} {k : ℕ} (p : RestrictedBinaryPrefix S k) : ℤ :=
  (dyadicWordCode (binaryPrefixList p.val) : ℤ)

private theorem dyadicWordCode_inj_of_length {w v : List Bool} (hlen : w.length = v.length)
    (hCode : dyadicWordCode w = dyadicWordCode v) : w = v := by
  let u := (dyadicWordCode w : ℝ) / (2 : ℝ)^w.length
  have hDen : 0 < (2 : ℝ)^w.length := by positivity
  have hW : u ∈ cantorDyadicWordInterval w :=
    ⟨le_rfl, div_lt_div_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hDen⟩
  have hV : u ∈ cantorDyadicWordInterval v := by
    simpa only [cantorDyadicWordInterval, hlen, hCode] using hW
  rw [← cantorDyadicBits_prefix_preimage] at hW hV
  exact List.ext_get hlen fun i hi hj => (hW.1 ⟨i, hi⟩).symm.trans (hV.1 ⟨i, hj⟩)

/-- Equal grid indices force identical finite prefixes.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem restrictedBinaryPrefixCode_injective (S : Set ℕ) (k : ℕ) :
    Function.Injective (restrictedBinaryPrefixCode (S := S) (k := k)) := by
  intro p q h
  have hNat : dyadicWordCode (binaryPrefixList p.val) = dyadicWordCode (binaryPrefixList q.val) :=
    Int.ofNat_inj.1 h
  have hWord := dyadicWordCode_inj_of_length (by simp only [binaryPrefixList, List.length_ofFn]) hNat
  apply Subtype.ext
  funext i
  exact binaryDigitBit_injective (congrFun (List.ofFn_injective hWord) i)

/-- Every allowed prefix extends by taking all subsequent digits zero.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem restrictedBinaryPrefix_extends_by_zero {S : Set ℕ} {k : ℕ}
    (p : RestrictedBinaryPrefix S k) :
    ∃ a ∈ restrictedBinarySequences S, (∀ i : Fin k, a i.val = p.val i) ∧ (∀ i ≥ k, a i = 0) := by
  let a (i : ℕ) := if hi : i < k then p.val ⟨i, hi⟩ else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hik : i < k
    · exact (dif_pos hik).trans (p.property ⟨i, hik⟩ hi)
    · exact dif_neg hik
  · intro i
    exact dif_pos i.isLt
  · intro i hi
    exact dif_neg hi.not_gt

private theorem dyadicWord_prefix_sum (a : ℕ → Fin 2) (k : ℕ) :
    (dyadicWordCode (binaryPrefixList (fun i : Fin k => a i.val)) : ℝ) / (2 : ℝ)^k =
      ∑ i ∈ Finset.range k, Real.ofDigitsTerm a i := by
  rw [dyadicWordCode_eq_sum]
  simp only [binaryPrefixList, List.length_ofFn, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik := Finset.mem_range.1 hi
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hik),
    List.getElem_ofFn, Option.getD_some, binaryDigitBit_toNat]
  have hPower : (2 : ℝ)^k = (2 : ℝ)^(k - 1 - i) * (2 : ℝ)^(i + 1) := by
    rw [← pow_add, show k - 1 - i + (i + 1) = k by omega]
  rw [Real.ofDigitsTerm, Nat.cast_ofNat, hPower]
  field_simp

/-- The actual value belongs to the half-open dyadic cell of its prefix.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem restrictedBinary_ofDigits_mem_prefix_interval {S : Set ℕ} (hS : (Ioi 0 \ S).Infinite)
    {a : ℕ → Fin 2} (ha : a ∈ restrictedBinarySequences S) (k : ℕ) :
    Real.ofDigits a ∈ cantorDyadicWordInterval (binaryPrefixList (fun i : Fin k => a i.val)) := by
  let p := dyadicWordCode (binaryPrefixList (fun i : Fin k => a i.val))
  have hValue :
      Real.ofDigits a = ∑ i ∈ Finset.range k, Real.ofDigitsTerm a i +
        ∑' i, Real.ofDigitsTerm a (i + k) :=
    ((Real.summable_ofDigitsTerm (digits := a)).sum_add_tsum_nat_add k).symm
  have hTail := restrictedBinary_tail_nonneg_lt hS ha k
  unfold cantorDyadicWordInterval
  simp only [binaryPrefixList, List.length_ofFn]
  change Real.ofDigits a ∈ Ico ((p : ℝ) / (2 : ℝ)^k) (((p : ℝ) + 1) / (2 : ℝ)^k)
  rw [hValue, ← dyadicWord_prefix_sum a k, add_div]
  exact ⟨le_add_of_nonneg_right hTail.1, add_lt_add_right (by simpa only [one_div] using hTail.2) _⟩

private theorem restrictedBinary_floor_eq_prefixCode {S : Set ℕ} (hS : (Ioi 0 \ S).Infinite)
    {a : ℕ → Fin 2} (ha : a ∈ restrictedBinarySequences S) (k : ℕ) :
    ⌊Real.ofDigits a / (2⁻¹ : ℝ)^k⌋ =
      restrictedBinaryPrefixCode (S := S) (⟨fun i : Fin k => a i.val, fun i => ha i.val⟩ :
        RestrictedBinaryPrefix S k) := by
  let p := dyadicWordCode (binaryPrefixList (fun i : Fin k => a i.val))
  have hI := restrictedBinary_ofDigits_mem_prefix_interval hS ha k
  change Real.ofDigits a ∈ cantorDyadicWordInterval (binaryPrefixList (fun i : Fin k => a i.val)) at hI
  unfold cantorDyadicWordInterval at hI
  simp only [binaryPrefixList, List.length_ofFn] at hI
  change Real.ofDigits a ∈ Ico ((p : ℝ) / (2 : ℝ)^k) (((p : ℝ) + 1) / (2 : ℝ)^k) at hI
  change ⌊Real.ofDigits a / (2⁻¹ : ℝ)^k⌋ = (p : ℤ)
  rw [Int.floor_eq_iff, div_eq_mul_inv, inv_pow, inv_inv, Int.cast_natCast]
  have hDen : 0 < (2 : ℝ)^k := by positivity
  exact ⟨(div_le_iff₀ hDen).1 hI.1, (lt_div_iff₀ hDen).1 hI.2⟩

/-- The scalar integer indices of the actually occupied half-open cells
coincide with the codes of all allowed prefixes.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem restrictedBinary_occupiedGridIndex_image {S : Set ℕ} (hS : (Ioi 0 \ S).Infinite) (k : ℕ) :
    (fun x : ℝ => ⌊x / (2⁻¹ : ℝ)^k⌋) '' restrictedBinarySet S =
      range (restrictedBinaryPrefixCode (S := S) (k := k)) := by
  ext z
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨⟨fun i => a i.val, fun i => ha i.val⟩, (restrictedBinary_floor_eq_prefixCode hS ha k).symm⟩
  · rintro ⟨p, rfl⟩
    obtain ⟨a, ha, hp, _⟩ := restrictedBinaryPrefix_extends_by_zero p
    refine ⟨Real.ofDigits a, ⟨a, ha, rfl⟩, ?_⟩
    have hPrefix : (⟨fun i : Fin k => a i.val, fun i => ha i.val⟩ : RestrictedBinaryPrefix S k) = p :=
      Subtype.ext (funext hp)
    simpa only [hPrefix] using restrictedBinary_floor_eq_prefixCode hS ha k

private noncomputable def restrictedBinaryPrefix_equiv_choices (S : Set ℕ) (k : ℕ) :
    RestrictedBinaryPrefix S k ≃ ({i : Fin k // i.val + 1 ∈ S} → Fin 2) := by
  classical
  refine
    { toFun := fun p i => p.val i.val
      invFun := fun q => ⟨fun i => if hi : i.val + 1 ∈ S then q ⟨i, hi⟩ else 0, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i hi
    exact dif_neg hi
  · intro p
    apply Subtype.ext
    funext i
    by_cases hi : i.val + 1 ∈ S
    · exact dif_pos hi
    · exact (dif_neg hi).trans (p.property i hi).symm
  · intro q
    funext i
    exact dif_pos i.property

private def eligibleBinaryIndex_equiv_position (S : Set ℕ) (k : ℕ) :
    {i : Fin k // i.val + 1 ∈ S} ≃ ↥(S ∩ Icc 1 k) where
  toFun i := ⟨i.val.val + 1, i.property, by omega, Nat.succ_le_of_lt i.val.isLt⟩
  invFun j :=
    ⟨⟨j.val - 1, by have h₁ := j.property.2.1; have h₂ := j.property.2.2; omega⟩,
      by rw [Nat.sub_add_cancel j.property.2.1]; exact j.property.1⟩
  left_inv i := by apply Subtype.ext; apply Fin.ext; simp
  right_inv j := by apply Subtype.ext; exact Nat.sub_add_cancel j.property.2.1

/-- The count of all allowed finite words is exactly the power of two indexed
by the number of permitted positions.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem card_restrictedBinaryPrefix (S : Set ℕ) (k : ℕ) :
    Nat.card (RestrictedBinaryPrefix S k) = 2 ^ restrictedBinaryPositionCount S k := by
  classical
  letI : Finite (RestrictedBinaryPrefix S k) :=
    Finite.of_injective (fun p : RestrictedBinaryPrefix S k => p.val) Subtype.val_injective
  letI : Fintype (RestrictedBinaryPrefix S k) := Fintype.ofFinite _
  letI : Fintype {i : Fin k // i.val + 1 ∈ S} := Fintype.ofFinite _
  calc
    _ = Fintype.card (RestrictedBinaryPrefix S k) := Nat.card_eq_fintype_card
    _ = Fintype.card ({i : Fin k // i.val + 1 ∈ S} → Fin 2) :=
      Fintype.card_congr (restrictedBinaryPrefix_equiv_choices S k)
    _ = _ := by
      rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        Nat.card_congr (eligibleBinaryIndex_equiv_position S k), Nat.card_coe_set_eq]
      rfl

/-- The true occupied half-open grid count of the restricted binary set is
the exact number of permitted prefixes.

Math Workspace anchor: h-b486fbcb3fb0745f
-/
theorem restrictedBinary_gridCoverCount {S : Set ℕ} (hS : (Ioi 0 \ S).Infinite) (k : ℕ) :
    gridCoverCount ((2⁻¹ : ℝ)^k) (realGridSet (restrictedBinarySet S)) =
      2 ^ restrictedBinaryPositionCount S k := by
  rw [gridCoverCount_realGridSet (by positivity), restrictedBinary_occupiedGridIndex_image hS,
    Set.ncard_range_of_injective (restrictedBinaryPrefixCode_injective S k), card_restrictedBinaryPrefix]

end MathLibrary.GeometricMeasureTheory

import MathLibrary.Analysis.WhitneyCompatibility
import Mathlib.Topology.Instances.CantorSet

/-!
# The Cantor staircase and the first Whitney condition

On the standard ternary Cantor set, the staircase reads the ternary digits
`0` and `2` as the binary digits `0` and `1`. A retained interval is
specified by its common finite word of ternary digits.
-/

open Filter Real Set
open scoped Topology

namespace MathLibrary.Analysis.Whitney

/-- Prepend a finite word of the two extreme digits in the given base. -/
noncomputable def cantorPrefixValue (base : ℝ) : List Bool → ℝ → ℝ
  | [], t => t
  | d :: p, t => (cond d (base - 1) 0 + cantorPrefixValue base p t) / base

private theorem cantorPrefixValue_sub (base : ℝ) (p : List Bool) (x y : ℝ) :
    cantorPrefixValue base p y - cantorPrefixValue base p x = base⁻¹ ^ p.length * (y - x) := by
  induction p with
  | nil => simp [cantorPrefixValue]
  | cons d p ih =>
    simp only [cantorPrefixValue, List.length_cons]
    rw [← sub_div, add_sub_add_left_eq_sub, ih, div_eq_mul_inv, pow_succ]
    ring

private theorem cantorPrefixValue_continuous (base : ℝ) (p : List Bool) :
    Continuous (cantorPrefixValue base p) := by
  induction p with
  | nil => exact continuous_id
  | cons d p ih => exact (continuous_const.add ih).div_const base

private theorem cantorPrefixValue_image_Icc {base : ℝ} (hb : 0 < base) (p : List Bool) :
    cantorPrefixValue base p '' Icc 0 1 =
      Icc (cantorPrefixValue base p 0) (cantorPrefixValue base p 1) := by
  apply (cantorPrefixValue_continuous base p).continuousOn.image_Icc_of_monotoneOn zero_le_one
  intro x _ y _ hxy
  rw [← sub_nonneg, cantorPrefixValue_sub]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hxy)

/-- The closed ternary interval specified by a finite word. -/
noncomputable def cantorRetainedInterval (p : List Bool) : Set ℝ :=
  Icc (cantorPrefixValue 3 p 0) (cantorPrefixValue 3 p 1)

/-- The word-indexed intervals are exactly the retained intervals of
Mathlib's standard middle-third construction. -/
theorem preCantorSet_eq_word_intervals (n : ℕ) :
    preCantorSet n = {x | ∃ p : List Bool, p.length = n ∧ x ∈ cantorRetainedInterval p} := by
  have hImage (p : List Bool) : cantorPrefixValue 3 p '' Icc 0 1 = cantorRetainedInterval p :=
    cantorPrefixValue_image_Icc (by norm_num) p
  induction n with
  | zero =>
    ext x
    constructor
    · intro hx
      exact ⟨[], rfl, hx⟩
    · rintro ⟨p, hLength, hx⟩
      rwa [List.length_eq_zero_iff.mp hLength] at hx
  | succ n ih =>
    rw [preCantorSet_succ, ih]
    ext x
    constructor
    · rintro (⟨y, ⟨p, hp, hy⟩, rfl⟩ | ⟨y, ⟨p, hp, hy⟩, rfl⟩)
      · rw [← hImage] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        refine ⟨false :: p, congrArg Nat.succ hp, ?_⟩
        rw [← hImage]
        exact ⟨t, ht, by simp [cantorPrefixValue]⟩
      · rw [← hImage] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        refine ⟨true :: p, congrArg Nat.succ hp, ?_⟩
        rw [← hImage]
        exact ⟨t, ht, by norm_num [cantorPrefixValue]⟩
    · rintro ⟨_ | ⟨d, p⟩, hp, hx⟩
      · cases hp
      rw [← hImage] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have hTail : cantorPrefixValue 3 p t ∈ cantorRetainedInterval p := by
        rw [← hImage]
        exact mem_image_of_mem _ ht
      have hLength : p.length = n := Nat.succ.inj hp
      cases d
      · exact Or.inl ⟨cantorPrefixValue 3 p t, ⟨p, hLength, hTail⟩, by simp [cantorPrefixValue]⟩
      · exact Or.inr ⟨cantorPrefixValue 3 p t, ⟨p, hLength, hTail⟩, by norm_num [cantorPrefixValue]⟩

private theorem prefix_mem_unitInterval {base : ℝ} (hb : 1 ≤ base) (p : List Bool)
    {t : ℝ} (ht : t ∈ Icc 0 1) : cantorPrefixValue base p t ∈ Icc 0 1 := by
  induction p with
  | nil => exact ht
  | cons d p ih =>
    obtain ⟨h0, h1⟩ := ih
    have hbase : 0 < base := zero_lt_one.trans_le hb
    simp only [mem_Icc, cantorPrefixValue, le_div_iff₀ hbase, div_le_iff₀ hbase,
      zero_mul, one_mul]
    cases d <;> simp only [Bool.cond_false, Bool.cond_true] <;> constructor <;> linarith

private theorem cantor_third_mem_iff (d : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (cond d 2 0 + t) / 3 ∈ cantorSet ↔ t ∈ cantorSet := by
  constructor
  · intro h
    rw [cantorSet_eq_union_halves] at h
    rcases h with ⟨u, hu, hEq⟩ | ⟨u, hu, hEq⟩
    · cases d
      · rwa [show u = t by simp at hEq; exact hEq] at hu
      · exfalso
        simp only [Bool.cond_true] at hEq
        linarith [ht.1, (cantorSet_subset_unitInterval hu).2]
    · cases d
      · exfalso
        simp only [Bool.cond_false, zero_add] at hEq
        linarith [ht.2, (cantorSet_subset_unitInterval hu).1]
      · rwa [show u = t by simp at hEq; exact hEq] at hu
  · intro h
    rw [cantorSet_eq_union_halves]
    cases d
    · exact Or.inl ⟨t, h, by simp⟩
    · exact Or.inr ⟨t, h, rfl⟩

private theorem cantor_prefix_mem_iff (p : List Bool) {t : ℝ} (ht : t ∈ Icc 0 1) :
    cantorPrefixValue 3 p t ∈ cantorSet ↔ t ∈ cantorSet := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    rw [cantorPrefixValue, show (3 : ℝ) - 1 = 2 by norm_num,
      cantor_third_mem_iff d (prefix_mem_unitInterval (by norm_num) p ht), ih]

/-- The Cantor points in a retained interval are the corresponding affine
copy of the standard Cantor set. -/
theorem cantor_prefix_image (p : List Bool) :
    cantorPrefixValue 3 p '' cantorSet = cantorRetainedInterval p ∩ cantorSet := by
  have hImage : cantorPrefixValue 3 p '' Icc 0 1 = cantorRetainedInterval p :=
    cantorPrefixValue_image_Icc (by norm_num) p
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' := cantorSet_subset_unitInterval ht
    exact ⟨hImage ▸ mem_image_of_mem _ ht', (cantor_prefix_mem_iff p ht').mpr ht⟩
  · rintro ⟨hI, hC⟩
    rw [← hImage] at hI
    obtain ⟨t, ht, rfl⟩ := hI
    exact mem_image_of_mem _ ((cantor_prefix_mem_iff p ht).mp hC)

/-- On `cantorSet`, read the canonical ternary `0` and `2` digits as
binary `0` and `1`. Every use of this function below is on `cantorSet`. -/
noncomputable def cantorStaircaseValue (x : ℝ) : ℝ :=
  ofDigits (fun i => cond ((cantorToBinary x).get i) (1 : Fin 2) 0)

/-- The staircase uses the binary value of the actual ternary digits. -/
theorem cantor_staircase_value_of_digits (s : ℕ → Bool) :
    cantorStaircaseValue (ofDigits (fun i => cond (s i) (2 : Fin 3) 0)) =
      ofDigits (fun i => cond (s i) (1 : Fin 2) 0) := by
  have h := cantorSetEquivNatToBool.apply_symm_apply s
  change (cantorToBinary (ofDigits (fun i => cond (s i) (2 : Fin 3) 0))).get = s at h
  simp only [cantorStaircaseValue, h]

private theorem ofDigits_cons_bool {b : ℕ} (D : Bool → Fin b) (d : Bool) (s : ℕ → Bool) :
    ofDigits (fun n => D (Nat.casesOn n d s)) = ((D d : ℕ) + ofDigits (D ∘ s)) / (b : ℝ) := by
  rw [add_div]
  simpa [ofDigitsTerm, Function.comp_def, div_eq_mul_inv, mul_comm] using
    ofDigits_eq_sum_add_ofDigits (fun n => D (Nat.casesOn n d s)) 1

private theorem cantor_staircase_third (d : Bool) {t : ℝ} (ht : t ∈ cantorSet) :
    cantorStaircaseValue ((cond d 2 0 + t) / 3) = (cond d 1 0 + cantorStaircaseValue t) / 2 := by
  let s := (cantorToBinary t).get
  have hT : ofDigits (fun i => cond (s i) (2 : Fin 3) 0) = t := ofDigits_cantorToTernary ht
  let tail : ℕ → Bool := fun n => Nat.casesOn n d s
  have hThird : ofDigits (fun i => cond (tail i) (2 : Fin 3) 0) = (cond d 2 0 + t) / 3 := by
    dsimp only [tail]
    rw [ofDigits_cons_bool (fun b => cond b (2 : Fin 3) 0)]
    change (((cond d (2 : Fin 3) 0 : Fin 3) : ℕ) + ofDigits (fun i => cond (s i) (2 : Fin 3) 0)) /
      (↑(3 : ℕ) : ℝ) = (cond d 2 0 + t) / 3
    rw [hT]
    cases d <;> norm_num
  rw [← hThird, cantor_staircase_value_of_digits]
  dsimp only [tail]
  rw [ofDigits_cons_bool (fun b => cond b (1 : Fin 2) 0)]
  cases d <;> norm_num [cantorStaircaseValue, Function.comp_def, s]

private theorem cantor_staircase_prefix (p : List Bool) {t : ℝ} (ht : t ∈ cantorSet) :
    cantorStaircaseValue (cantorPrefixValue 3 p t) = cantorPrefixValue 2 p (cantorStaircaseValue t) := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    have hC := (cantor_prefix_mem_iff p (cantorSet_subset_unitInterval ht)).mpr ht
    simp only [cantorPrefixValue, show (3 : ℝ) - 1 = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, cantor_staircase_third d hC, ih]

private theorem cantor_staircase_image : cantorStaircaseValue '' cantorSet = Icc 0 1 := by
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    exact ⟨ofDigits_nonneg _, ofDigits_le_one _⟩
  · intro hy
    obtain ⟨a, _, ha⟩ := ofDigits_SurjOn (b := 2) (by decide) hy
    let s := fun i => decide (a i = 1)
    refine ⟨ofDigits (fun i => cond (s i) (2 : Fin 3) 0),
      ofDigits_bool_to_fin_three_mem_cantorSet s, ?_⟩
    rw [cantor_staircase_value_of_digits]
    have hDigit (e : Fin 2) : cond (decide (e = 1)) (1 : Fin 2) 0 = e := by
      fin_cases e <;> decide
    exact (congrArg ofDigits (funext fun i => hDigit (a i))).trans ha

/-- The Cantor points of each level interval map onto the corresponding
closed binary interval obtained by fixing the same word. -/
theorem cantor_staircase_image_retained (p : List Bool) :
    cantorStaircaseValue '' (cantorRetainedInterval p ∩ cantorSet) =
      Icc (cantorPrefixValue 2 p 0) (cantorPrefixValue 2 p 1) := by
  rw [← cantor_prefix_image]
  calc
    cantorStaircaseValue '' (cantorPrefixValue 3 p '' cantorSet) =
        cantorPrefixValue 2 p '' (cantorStaircaseValue '' cantorSet) := by
      rw [image_image, image_image]
      exact image_congr fun t ht => cantor_staircase_prefix p ht
    _ = _ := by rw [cantor_staircase_image, cantorPrefixValue_image_Icc (by norm_num)]

private theorem cantor_staircase_at_zero_one :
    (1 : ℝ) ∈ cantorSet ∧ cantorStaircaseValue 0 = 0 ∧ cantorStaircaseValue 1 = 1 := by
  have hT : ofDigits (fun _ => (2 : Fin 3)) = 1 := ofDigits_const_last_eq_one 2
  have hB : ofDigits (fun _ => (1 : Fin 2)) = 1 := ofDigits_const_last_eq_one 1
  have hZero {b : ℕ} [NeZero b] : ofDigits (fun _ => (0 : Fin b)) = 0 := by
    simp [ofDigits, ofDigitsTerm]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hT]
    exact ofDigits_bool_to_fin_three_mem_cantorSet (fun _ => true)
  · simpa [hZero] using cantor_staircase_value_of_digits (fun _ => false)
  · simpa only [Bool.cond_true, hT, hB] using cantor_staircase_value_of_digits (fun _ => true)

/-- Every retained interval has Cantor endpoints, the stated ternary length
and binary staircase increment, and the exact zero-slope remainder quotient. -/
theorem cantor_staircase_retained_endpoint_data (p : List Bool) :
    let x := cantorPrefixValue 3 p 0
    let y := cantorPrefixValue 3 p 1
    x ∈ cantorSet ∧ y ∈ cantorSet ∧ y - x = (3⁻¹ : ℝ) ^ p.length ∧
      cantorStaircaseValue y - cantorStaircaseValue x = (2⁻¹ : ℝ) ^ p.length ∧
      whitneyRemainderQuotient cantorStaircaseValue (fun _ => 0) x y = (3 / 2 : ℝ) ^ p.length := by
  intro x y
  obtain ⟨h1, hv0, hv1⟩ := cantor_staircase_at_zero_one
  have hx := (cantor_prefix_mem_iff p (by simp : (0 : ℝ) ∈ Icc 0 1)).mpr zero_mem_cantorSet
  have hy := (cantor_prefix_mem_iff p (by simp : (1 : ℝ) ∈ Icc 0 1)).mpr h1
  have hLength : y - x = (3⁻¹ : ℝ) ^ p.length := by
    simpa [x, y] using cantorPrefixValue_sub 3 p 0 1
  have hIncrement : cantorStaircaseValue y - cantorStaircaseValue x = (2⁻¹ : ℝ) ^ p.length := by
    dsimp only [x, y]
    rw [cantor_staircase_prefix p h1, cantor_staircase_prefix p zero_mem_cantorSet, hv1, hv0]
    simpa using cantorPrefixValue_sub 2 p 0 1
  refine ⟨hx, hy, hLength, hIncrement, ?_⟩
  have hPos : 0 < y - x := by rw [hLength]; positivity
  have hNonneg : 0 ≤ cantorStaircaseValue y - cantorStaircaseValue x := by
    rw [hIncrement]
    positivity
  unfold whitneyRemainderQuotient
  rw [zero_mul, sub_zero, abs_of_nonneg hNonneg, abs_of_pos hPos, hIncrement, hLength, ← div_pow]
  norm_num

/-- Zero prescribed slope on the Cantor set is incompatible with the
staircase values under the uniform first Whitney condition. -/
theorem cantor_staircase_zero_slope_incompatible :
    ¬ Tendsto (whitneyRemainderModulus cantorSet cantorStaircaseValue (fun _ => 0)) (𝓝[>] 0) (𝓝 0) := by
  intro h
  obtain ⟨δ, hδ, hUniform⟩ := tendsto_whitneyRemainderModulus_iff.mp h (1 / 2) (by norm_num)
  have hPow : Tendsto (fun n : ℕ => (3⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  obtain ⟨n, hn⟩ := (hPow.eventually (gt_mem_nhds hδ)).exists
  let p := List.replicate n false
  obtain ⟨hx, hy, hLength, _, hQuotient⟩ := cantor_staircase_retained_endpoint_data p
  have hp : p.length = n := List.length_replicate
  rw [hp] at hLength hQuotient
  have hPos : 0 < cantorPrefixValue 3 p 1 - cantorPrefixValue 3 p 0 := by
    rw [hLength]
    positivity
  have hDistance : |cantorPrefixValue 3 p 1 - cantorPrefixValue 3 p 0| ≤ δ := by
    rw [abs_of_pos hPos, hLength]
    exact hn.le
  have hBound := hUniform _ hx _ hy (abs_pos.mpr hPos.ne') hDistance
  rw [hQuotient] at hBound
  have hLower : 1 ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  linarith

/-- There is no true global `C¹` extension matching the staircase values
and zero derivatives on the standard Cantor set. -/
theorem cantor_staircase_zero_slope_no_extension {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hVal : EqOn F cantorStaircaseValue cantorSet) :
    ¬ EqOn (deriv F) (fun _ => 0) cantorSet := by
  intro hDer
  exact cantor_staircase_zero_slope_incompatible
    (whitney_compatibility_necessary isCompact_cantorSet hF hVal hDer)

end MathLibrary.Analysis.Whitney

import MathLibrary.InformationTheory.ChannelCoding.FiniteModel.InformationDensity
import MathLibrary.InformationTheory.BlockCoding.Converse.VectorEntropy

/-!
# Threshold decoding and independence of distinct random codewords
-/

open scoped BigOperators ENNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β ζ : Type*} {n M : ℕ}

theorem eventProb_singleton (p : PMF ζ) (z : ζ) : eventProb p {z} = (p z).toReal := by
  rw [eventProb, p.toOuterMeasure_apply_singleton]

theorem eventProb_map_event {δ : Type*} (p : PMF ζ) (f : ζ → δ) (s : Set δ) :
    eventProb (p.map f) s = eventProb p (f ⁻¹' s) := by
  rw [eventProb, eventProb, PMF.toOuterMeasure_map_apply]

theorem iidLaw_pair_of_distinct_indices [Fintype ζ] (p : PMF ζ) (i j : Fin M) (hij : i ≠ j) :
    (iidLaw p M).map (fun T => (T i, T j)) = productLaw p p := by
  let X := iidLaw p M
  let f := fun T : Fin M → ζ => (T i, T j)
  apply PMF.ext
  rintro ⟨a,b⟩
  have hshape : f ⁻¹' {(a,b)} = {T | ∀ k, T k ∈ (if k = i then {a} else if k = j then {b} else univ : Set ζ)} := by
    ext T
    constructor
    · intro hT k
      have hh : f T = (a,b) := by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hT
      have ha : T i = a := congrArg Prod.fst hh
      have hb : T j = b := congrArg Prod.snd hh
      by_cases hi : k = i
      · simp [hi, ha]
      · by_cases hj : k = j
        · simp [hj, Ne.symm hij, hb]
        · simp [hi, hj]
    · intro hT
      apply Set.mem_singleton_iff.mpr
      have ha : T i = a := by simpa using hT i
      have hb : T j = b := by simpa [Ne.symm hij] using hT j
      exact Prod.ext ha hb
  have hterm (k : Fin M) :
      eventProb p (if k = i then {a} else if k = j then {b} else univ) =
        (if k = i then (p a).toReal else 1) * (if k = j then (p b).toReal else 1) := by
    by_cases hi : k = i
    · subst k
      simp [hij, eventProb_singleton]
    · by_cases hj : k = j
      · simp [hj, Ne.symm hij, eventProb_singleton]
      · simp [hi, hj, eventProb_univ]
  have hmass : ((X.map f) (a,b)).toReal = (productLaw p p (a,b)).toReal := by
    rw [← eventProb_singleton (X.map f), eventProb_map_event, hshape, eventProb_iid_coordinates]
    simp only [hterm, Finset.prod_mul_distrib, productLaw_mass, ENNReal.toReal_mul]
    simp
  exact le_antisymm
    ((ENNReal.toReal_le_toReal ((X.map f).apply_ne_top _) ((productLaw p p).apply_ne_top _)).1 hmass.le)
    ((ENNReal.toReal_le_toReal ((productLaw p p).apply_ne_top _) ((X.map f).apply_ne_top _)).1 hmass.ge)

theorem eventProb_le_of_cover [Fintype ζ] {ι : Type*} (P : PMF ζ) (s miss : Set ζ)
    (t : Finset ι) (A : ι → Set ζ) (h : ∀ z ∈ s, z ∈ miss ∨ ∃ i ∈ t, z ∈ A i) :
    eventProb P s ≤ eventProb P miss + ∑ i ∈ t, eventProb P (A i) := by
  simp_rw [eventProb_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have hn (i : ι) : 0 ≤ if z ∈ A i then (P z).toReal else 0 := by
    split <;> positivity
  by_cases hz : z ∈ s
  · rw [if_pos hz]
    rcases h z hz with hm | ⟨i, hi, hA⟩
    · rw [if_pos hm]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hn _)
    · have hsum := Finset.single_le_sum (f := fun j => if z ∈ A j then (P z).toReal else 0)
        (fun j _ => hn j) hi
      simp only [if_pos hA] at hsum
      exact hsum.trans (le_add_of_nonneg_left (by split <;> positivity))
  · rw [if_neg hz]
    refine add_nonneg ?_ (Finset.sum_nonneg fun _ _ => hn _)
    split <;> positivity

variable [Fintype α] [Fintype β]

/-- Select the unique codeword whose information density passes the threshold.
A fixed valid message is used when no unique codeword passes. -/
def thresholdDecoder (p : PMF α) (W : α → PMF β) (a : ℝ)
    (T : Fin M → Fin n → α) (fallback : Fin M) (y : Fin n → β) : Fin M :=
  if h : ∃! j, (a : WithBot ℝ) < wordBitDensity p W (T j) y then Classical.choose h.exists else fallback

omit [Fintype α] [Fintype β] in
theorem thresholdDecoder_correct (p : PMF α) (W : α → PMF β) (a : ℝ)
    (T : Fin M → Fin n → α) (fallback m : Fin M) (y : Fin n → β)
    (hTrue : (a : WithBot ℝ) < wordBitDensity p W (T m) y)
    (hWrong : ∀ j, j ≠ m → ¬ (a : WithBot ℝ) < wordBitDensity p W (T j) y) :
    thresholdDecoder p W a T fallback y = m := by
  have hu : ∃! j, (a : WithBot ℝ) < wordBitDensity p W (T j) y :=
    ⟨m, hTrue, fun j hj => by_contra fun hne => hWrong j hne hj⟩
  rw [thresholdDecoder, dif_pos hu]
  by_contra hne
  exact hWrong (Classical.choose hu.exists) hne (Classical.choose_spec hu.exists)

def thresholdCode (p : PMF α) (W : α → PMF β) (a : ℝ)
    (T : Fin M → Fin n → α) (fallback : Fin M) : ChannelCode α β n M :=
  ⟨T, thresholdDecoder p W a T fallback⟩

end

end MathLibrary.InformationTheory.ChannelCoding

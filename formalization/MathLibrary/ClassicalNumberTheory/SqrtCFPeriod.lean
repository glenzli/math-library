import MathLibrary.ClassicalNumberTheory.SqrtCFReduced
import Mathlib.Data.Fintype.Pigeonhole

namespace MathLibrary.ClassicalNumberTheory

open Filter GenContFract
open scoped Topology

private theorem cfCompleteQuotient_shift (x : ℝ) (m n : ℕ) :
    cfCompleteQuotient (cfCompleteQuotient x m) n=cfCompleteQuotient x (m+n) := by
  induction n with
  | zero => simp [cfCompleteQuotient]
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient (cfCompleteQuotient x m) n))⁻¹ = (Int.fract (cfCompleteQuotient x (m+n)))⁻¹
    rw [ih]

/-- Entire identical integer-part sequences determine identical real values
via the actual convergent sequence and its proved limit.
Math Workspace anchor: h-bd8156e6fb5899aa -/
theorem cf_complete_same_digits_eq (x y : ℝ)
    (h : ∀ n : ℕ, ⌊cfCompleteQuotient x n⌋=⌊cfCompleteQuotient y n⌋) : x=y := by
  have hc : ∀ k : ℕ, ∀ u v : ℝ,
      (∀ n : ℕ, ⌊cfCompleteQuotient u n⌋=⌊cfCompleteQuotient v n⌋) →
      (GenContFract.of u).convs k=(GenContFract.of v).convs k := by
    intro k
    induction k with
    | zero =>
      intro u v h'
      rw [zeroth_conv_eq_h,zeroth_conv_eq_h,of_h_eq_floor,of_h_eq_floor]
      exact_mod_cast (h' 0)
    | succ k ih =>
      intro u v h'
      have hu : ⌊u⌋=⌊v⌋ := h' 0
      rw [GenContFract.convs_succ,GenContFract.convs_succ,hu]
      have hv := ih (Int.fract u)⁻¹ (Int.fract v)⁻¹ (fun n => by
        change ⌊cfCompleteQuotient (cfCompleteQuotient u 1) n⌋=
          ⌊cfCompleteQuotient (cfCompleteQuotient v 1) n⌋
        rw [cfCompleteQuotient_shift,cfCompleteQuotient_shift]
        exact h' (1+n))
      rw [hv]
  have hfun : (GenContFract.of x).convs=(GenContFract.of y).convs := funext fun k => hc k x y h
  apply tendsto_nhds_unique (GenContFract.of_convergence x)
  rw [hfun]
  exact GenContFract.of_convergence y

/-- The actual reduced positive-index predecessor is unique: equality of
successors forces equality of predecessors.
Math Workspace anchor: h-bd8156e6fb5899aa -/
theorem sqrtCF_reduced_predecessor (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) (m n : ℕ)
    (he : cfCompleteQuotient (Real.sqrt D) (m+2)=cfCompleteQuotient (Real.sqrt D) (n+2)) :
    cfCompleteQuotient (Real.sqrt D) (m+1)=cfCompleteQuotient (Real.sqrt D) (n+1) := by
  have hstate := (sqrtCFState_repeat_iff D hD (m+2) (n+2)).mp he
  have hc : sqrtCFConjugate D (m+2)=sqrtCFConjugate D (n+2) := by
    unfold sqrtCFConjugate
    rw [hstate]
  rw [show m+2=(m+1)+1 by omega,show n+2=(n+1)+1 by omega,
    sqrtCFConjugate_recurrence D hD (m+1), sqrtCFConjugate_recurrence D hD (n+1)] at hc
  have hc' := inv_injective hc
  obtain ⟨_,hm0,hm1⟩ := sqrtCFState_reduced D hD hD2 m
  obtain ⟨_,hn0,hn1⟩ := sqrtCFState_reduced D hD hD2 n
  let a := ⌊cfCompleteQuotient (Real.sqrt D) (m+1)⌋
  let b := ⌊cfCompleteQuotient (Real.sqrt D) (n+1)⌋
  have ha : (-1:ℝ)<(a:ℝ)-(b:ℝ) := by dsimp [a,b]; linarith
  have hb : (a:ℝ)-(b:ℝ)<1 := by dsimp [a,b]; linarith
  have ha' : (-1:ℤ)<a-b := by exact_mod_cast ha
  have hb' : a-b<(1:ℤ) := by exact_mod_cast hb
  have hab : a=b := by omega
  have hfr : Int.fract (cfCompleteQuotient (Real.sqrt D) (m+1))=
      Int.fract (cfCompleteQuotient (Real.sqrt D) (n+1)) := by
    apply inv_injective
    exact he
  rw [←Int.self_sub_floor,←Int.self_sub_floor] at hfr
  change cfCompleteQuotient (Real.sqrt D) (m+1)-(a:ℝ)=
    cfCompleteQuotient (Real.sqrt D) (n+1)-(b:ℝ) at hfr
  rw [hab] at hfr
  linarith

private theorem sqrtCF_cancel_repeat (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D)
    (m k : ℕ)
    (he : cfCompleteQuotient (Real.sqrt D) (m+1)=cfCompleteQuotient (Real.sqrt D) (m+k+1)) :
    cfCompleteQuotient (Real.sqrt D) 1=cfCompleteQuotient (Real.sqrt D) (k+1) := by
  induction m with
  | zero => simpa using he
  | succ m ih =>
    apply ih
    apply sqrtCF_reduced_predecessor D hD hD2 m (m+k)
    rw [show (m+1)+k+1=(m+k)+2 by omega] at he
    exact he

/-- Finite state repetition and uniqueness of the reduced predecessor imply
a positive return to the very first complete quotient.
Math Workspace anchor: h-bd8156e6fb5899aa -/
theorem sqrtCF_first_return_exists (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) :
    ∃ k : ℕ, 0<k ∧ cfCompleteQuotient (Real.sqrt D) 1=cfCompleteQuotient (Real.sqrt D) (k+1) := by
  let S := (Finset.Icc (1:ℤ) ⌊Real.sqrt D⌋) ×ˢ (Finset.Icc (1:ℤ) ⌊2*Real.sqrt D⌋)
  let f : ℕ → S := fun j => ⟨sqrtCFState D (j+1),sqrtCFState_finite_rectangle D hD hD2 j⟩
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hh : sqrtCFState D (m+1)=sqrtCFState D (n+1) := congrArg Subtype.val he
  have hq := (sqrtCFState_repeat_iff D hD (m+1) (n+1)).mpr hh
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · refine ⟨n-m,by omega,?_⟩
    apply sqrtCF_cancel_repeat D hD hD2 m (n-m)
    have hsum : m+(n-m)+1=n+1 := by omega
    rwa [hsum]
  · refine ⟨m-n,by omega,?_⟩
    apply sqrtCF_cancel_repeat D hD hD2 n (m-n)
    have hsum : n+(m-n)+1=m+1 := by omega
    rw [hsum]
    exact hq.symm

private theorem sqrtCF_propagate_return (D k : ℕ)
    (he : cfCompleteQuotient (Real.sqrt D) 1=cfCompleteQuotient (Real.sqrt D) (k+1)) :
    ∀ n : ℕ, cfCompleteQuotient (Real.sqrt D) (n+1)=
      cfCompleteQuotient (Real.sqrt D) (n+k+1) := by
  intro n
  induction n with
  | zero => simpa using he
  | succ n ih =>
    have h := congrArg (fun x : ℝ => (Int.fract x)⁻¹) ih
    change cfCompleteQuotient (Real.sqrt D) ((n+1)+1)=
      cfCompleteQuotient (Real.sqrt D) ((n+k+1)+1) at h
    rw [show (n+k+1)+1=(n+1)+k+1 by omega] at h
    exact h

/-- The actual sqrt continued fraction has a least positive period from
index 1, and the least digit period equals the least return of the complete
quotient. This records the actual Mathlib stream representation.
Math Workspace anchor: h-bd8156e6fb5899aa -/
theorem sqrtCF_minimal_period (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) :
    ∃ ell : ℕ, 0<ell ∧
      cfCompleteQuotient (Real.sqrt D) 1=cfCompleteQuotient (Real.sqrt D) (ell+1) ∧
      (∀ k : ℕ, 0<k → k<ell →
        cfCompleteQuotient (Real.sqrt D) 1≠cfCompleteQuotient (Real.sqrt D) (k+1)) ∧
      (∀ n : ℕ, cfCompleteQuotient (Real.sqrt D) (n+1)=cfCompleteQuotient (Real.sqrt D) (n+ell+1)) ∧
      (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt D) (n+1)⌋=⌊cfCompleteQuotient (Real.sqrt D) (n+ell+1)⌋) ∧
      (∀ k : ℕ, 0<k →
        (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt D) (n+1)⌋=⌊cfCompleteQuotient (Real.sqrt D) (n+k+1)⌋) → ell≤k) ∧
      (GenContFract.of (Real.sqrt D)).h=(⌊Real.sqrt D⌋:ℝ) ∧
      (∀ n : ℕ, (GenContFract.of (Real.sqrt D)).s.get? n=
        some ⟨1,(⌊cfCompleteQuotient (Real.sqrt D) (n+1)⌋:ℝ)⟩) := by
  classical
  let hex := sqrtCF_first_return_exists D hD hD2
  let ell := Nat.find hex
  obtain ⟨hp,he⟩ := Nat.find_spec hex
  have hreturn := sqrtCF_propagate_return D ell he
  have hleast : ∀ k : ℕ, 0<k → k<ell →
      cfCompleteQuotient (Real.sqrt D) 1≠cfCompleteQuotient (Real.sqrt D) (k+1) := by
    intro k hk hlt heq
    exact Nat.find_min hex hlt ⟨hk,heq⟩
  refine ⟨ell,hp,he,hleast,hreturn,fun n => congrArg Int.floor (hreturn n),?_,of_h_eq_floor,?_⟩
  · intro k hk hdigits
    apply Nat.find_min' hex
    refine ⟨hk,?_⟩
    apply cf_complete_same_digits_eq
    intro n
    rw [cfCompleteQuotient_shift,cfCompleteQuotient_shift]
    have h1 : 1+n=n+1 := by omega
    have h2 : k+1+n=n+k+1 := by omega
    rw [h1,h2]
    exact hdigits n
  · intro n
    exact get?_of_eq_some_of_succ_get?_intFractPair_stream
      (cfCompleteQuotient_stream (irrational_sqrt_natCast_iff.mpr hD) (n+1))

end MathLibrary.ClassicalNumberTheory

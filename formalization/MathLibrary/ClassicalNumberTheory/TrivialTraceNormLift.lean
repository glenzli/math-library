import MathLibrary.ClassicalNumberTheory.FiniteTraceNormLift
import Mathlib.NumberTheory.GaussSum
import Mathlib.RingTheory.Norm.Basic

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

/-- The actual nonzero sum of an additive character is the native Gauss
sum with the trivial multiplicative character (including zero convention).
Math Workspace anchor: h-a00458861f21fa0f -/
theorem trivialLift_native_erase {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (ψ : AddChar K ℂ) :
    gaussSum (1 : MulChar K ℂ) ψ =
      ∑ x ∈ (Finset.univ : Finset K).erase 0, ψ x := by
  unfold gaussSum
  have hs := Finset.sum_erase_add (Finset.univ : Finset K)
    (fun x => (1 : MulChar K ℂ) x * ψ x) (Finset.mem_univ (0 : K))
  change (∑ x ∈ (Finset.univ : Finset K).erase 0, (1 : MulChar K ℂ) x * ψ x) +
    (1 : MulChar K ℂ) 0 * ψ 0 = ∑ x : K, (1 : MulChar K ℂ) x * ψ x at hs
  rw [MulChar.map_zero,zero_mul,add_zero] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro x hx
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (Finset.ne_of_mem_erase hx)),one_mul]

/-- Native cancellation gives the true value −1 for the trivial Gauss sum
with any nontrivial additive character on a finite field.
Math Workspace anchor: h-a00458861f21fa0f -/
theorem trivialLift_native_value {K : Type*} [Field K] [Fintype K]
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) : gaussSum (1 : MulChar K ℂ) ψ = -1 := by
  classical
  have hz : (∑ x : K, ψ x)=0 := AddChar.sum_eq_zero_of_ne_one hψ
  have hs := Finset.sum_erase_add (Finset.univ : Finset K) ψ (Finset.mem_univ (0 : K))
  rw [AddChar.map_zero_eq_one,hz] at hs
  rw [trivialLift_native_erase]
  exact eq_neg_of_add_eq_zero_left hs

/-- The actual norm-lift of the trivial base character is pointwise the
trivial extension-field character, with the same convention at zero.
Math Workspace anchor: h-a00458861f21fa0f -/
theorem trivialLift_norm_character (p n : ℕ) [Fact (Nat.Prime p)]
    (x : GaloisField p n) :
    (1 : MulChar (ZMod p) ℂ) (Algebra.norm (ZMod p) x) =
      (1 : MulChar (GaloisField p n) ℂ) x := by
  by_cases hx : x=0
  · rw [hx,Algebra.norm_zero,MulChar.map_zero,MulChar.map_zero]
  · rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx)),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

/-- The textbook's actual Gauss sum over the extension field, with
the norm and trace composed with the real base-field characters.
Math Workspace anchor: h-a00458861f21fa0f -/
noncomputable def trivialTraceNormGauss (p n : ℕ) [Fact (Nat.Prime p)]
    (ψ : AddChar (ZMod p) ℂ) : ℂ :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  ∑ x : GaloisField p n, (1 : MulChar (ZMod p) ℂ) (Algebra.norm (ZMod p) x) *
    ψ (Algebra.trace (ZMod p) (GaloisField p n) x)

/-- The actual norm/trace composite sum agrees with the native Gauss sum
of the trivial extension character and the native trace lift.
Math Workspace anchor: h-a00458861f21fa0f -/
theorem trivialTraceNormGauss_native (p n : ℕ) [Fact (Nat.Prime p)]
    (ψ : AddChar (ZMod p) ℂ) :
    trivialTraceNormGauss p n ψ =
      (letI : Fintype (GaloisField p n) := Fintype.ofFinite _
       gaussSum (1 : MulChar (GaloisField p n) ℂ) (liftTraceCharacter p n ψ)) := by
  unfold trivialTraceNormGauss gaussSum
  apply Finset.sum_congr rfl
  intro x _
  rw [trivialLift_norm_character p n x]
  rfl

/-- The actual extension-field sum directly equals −1, for every positive
extension degree, by the already proved nontriviality of the trace lift.
Math Workspace anchor: h-a00458861f21fa0f -/
theorem trivialTraceNormGauss_value (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ≠1) :
    trivialTraceNormGauss p n ψ = -1 := by
  rw [trivialTraceNormGauss_native]
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  exact trivialLift_native_value _ (liftTraceCharacter_nontrivial p n hn ψ hψ)

/-- The exact original base and extension values, and hence the full
lifting identity for the trivial base multiplicative character only.
No nontrivial-character lifting result is used.
Math Workspace anchor: h-a00458861f21fa0f -/
theorem trivialTraceNormGauss_lifting (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ≠1) :
    gaussSum (1 : MulChar (ZMod p) ℂ) ψ = -1 ∧
    trivialTraceNormGauss p n ψ = -1 ∧
    trivialTraceNormGauss p n ψ =
      (-1 : ℂ)^(n-1) * (gaussSum (1 : MulChar (ZMod p) ℂ) ψ)^n := by
  have hb := trivialLift_native_value ψ hψ
  have he := trivialTraceNormGauss_value p n hn ψ hψ
  refine ⟨hb,he,?_⟩
  rw [hb,he]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_sub_one,pow_succ,←mul_assoc,←mul_pow]
  simp

#check trivialLift_native_erase
#print axioms trivialLift_native_erase
#check trivialLift_native_value
#print axioms trivialLift_native_value
#check trivialLift_norm_character
#print axioms trivialLift_norm_character
#check trivialTraceNormGauss
#print axioms trivialTraceNormGauss
#check trivialTraceNormGauss_native
#print axioms trivialTraceNormGauss_native
#check trivialTraceNormGauss_value
#print axioms trivialTraceNormGauss_value
#check trivialTraceNormGauss_lifting
#print axioms trivialTraceNormGauss_lifting

end MathLibrary.ClassicalNumberTheory

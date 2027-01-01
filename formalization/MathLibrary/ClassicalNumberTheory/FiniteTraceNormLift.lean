import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Complex.Basic

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators
open Polynomial

/-- Actual native cardinal and vector-space degree of the canonical
finite-field extension of the prime field, with positive degree.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTrace_field_size (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0) :
    Nat.card (GaloisField p n)=p^n ∧
    Module.finrank (ZMod p) (GaloisField p n)=n :=
  ⟨GaloisField.card p n hn,GaloisField.finrank p hn⟩

/-- The actual bottom-field Frobenius fixes every bottom-field element.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTrace_base_frobenius (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) :
    a^p=a := ZMod.pow_card a

/-- Actual native algebra trace and norm on the embedded base field:
trace n a and norm aⁿ, with the true extension degree n.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTrace_base_trace_norm (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0)
    (a : ZMod p) :
    Algebra.trace (ZMod p) (GaloisField p n) (algebraMap (ZMod p) (GaloisField p n) a)=
      (n:ZMod p)*a ∧
    Algebra.norm (ZMod p) (algebraMap (ZMod p) (GaloisField p n) a)=a^n := by
  constructor
  · rw [Algebra.trace_algebraMap,GaloisField.finrank p hn,nsmul_eq_mul]
  · rw [Algebra.norm_algebraMap,GaloisField.finrank p hn]

/-- When p divides n, the actual restriction of the native trace to the
embedded base field really vanishes on every base-field element.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTrace_base_zero (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0) (hd : p∣n)
    (a : ZMod p) :
    Algebra.trace (ZMod p) (GaloisField p n) (algebraMap (ZMod p) (GaloisField p n) a)=0 := by
  rw [(liftTrace_base_trace_norm p n hn a).1]
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.cast_mul,ZMod.natCast_self,zero_mul]
  exact zero_mul a

/-- The exact source trace polynomial X+Xᵖ+...+X^(p^(n−1))
over the actual extension field, not an uninterpreted trace symbol.
Math Workspace anchor: h-03c7e69895b9b41a -/
noncomputable def liftTracePolynomial (p n : ℕ) [Fact (Nat.Prime p)] :
    Polynomial (GaloisField p n) :=
  ∑ i ∈ Finset.range n, (Polynomial.X : Polynomial (GaloisField p n))^(p^i)

/-- The polynomial's actual highest coefficient is one: exponentiation
by the genuine prime p>1 has distinct natural exponents on the range.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTracePolynomial_top_coeff (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0) :
    (liftTracePolynomial p n).coeff (p^(n-1))=1 := by
  have hp : 1<p := (Fact.out : Nat.Prime p).one_lt
  have hi : n-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [liftTracePolynomial,Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single (n-1)]
  · exact Polynomial.coeff_X_pow_self _
  · intro i hi' hne
    rw [Polynomial.coeff_X_pow,if_neg]
    intro he
    exact hne (Nat.pow_right_injective hp he).symm
  · intro h
    exact (h hi).elim

/-- The exact native polynomial degree is p^(n−1), its leading
coefficient is nonzero, and therefore it cannot be the zero polynomial.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTracePolynomial_degree (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0) :
    liftTracePolynomial p n≠0 ∧ (liftTracePolynomial p n).natDegree=p^(n-1) := by
  have hp : 1<p := (Fact.out : Nat.Prime p).one_lt
  have hc := liftTracePolynomial_top_coeff p n hn
  have hnz : (liftTracePolynomial p n).coeff (p^(n-1))≠0 := by rw [hc]; exact one_ne_zero
  refine ⟨?_,le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hnz)⟩
  · intro hz
    rw [hz,Polynomial.coeff_zero] at hc
    exact zero_ne_one hc
  · unfold liftTracePolynomial
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    apply (Polynomial.natDegree_X_pow_le _).trans
    exact Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)

/-- The evaluation of the actual source polynomial agrees with the
embedded native algebra trace by the finite-field Frobenius-sum formula.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTracePolynomial_eval (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0)
    (x : GaloisField p n) :
    (liftTracePolynomial p n).eval x=
      algebraMap (ZMod p) (GaloisField p n) (Algebra.trace (ZMod p) (GaloisField p n) x) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) (GaloisField p n) x,
    GaloisField.finrank p hn,Nat.card_eq_fintype_card,ZMod.card]
  simp only [liftTracePolynomial,Polynomial.eval_finset_sum,Polynomial.eval_pow,Polynomial.eval_X]

/-- The genuine trace polynomial cannot vanish on the entire actual
extension field: its degree is strictly less than the native field
cardinality pⁿ. Thus the native algebra trace is nonzero, even if its
base-field restriction vanishes when p divides n.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTrace_nonzero (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0) :
    ∃ x : GaloisField p n, Algebra.trace (ZMod p) (GaloisField p n) x≠0 := by
  classical
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  obtain ⟨hf0,hdeg⟩ := liftTracePolynomial_degree p n hn
  by_contra! h
  have hall : ((Finset.univ : Finset (GaloisField p n)).val) ⊆ (liftTracePolynomial p n).roots := by
    intro x hx
    apply (Polynomial.mem_roots hf0).mpr
    change (liftTracePolynomial p n).eval x=0
    rw [liftTracePolynomial_eval p n hn,h x,map_zero]
  have hcard := Polynomial.card_le_degree_of_subset_roots hall
  rw [Finset.card_univ,←Nat.card_eq_fintype_card,GaloisField.card p n hn,hdeg] at hcard
  exact (not_le_of_gt (Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt (by omega))) hcard

/-- Actual surjectivity of the native trace follows by scaling one
nonzero-trace element, using genuine base-field linearity.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTrace_surjective (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0) :
    Function.Surjective (Algebra.trace (ZMod p) (GaloisField p n)) := by
  obtain ⟨x,hx⟩ := liftTrace_nonzero p n hn
  intro a
  refine ⟨(a/(Algebra.trace (ZMod p) (GaloisField p n) x)) • x,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]

/-- The actual source trace lift of a native additive character, defined
via the native trace linear map's additive homomorphism.
Math Workspace anchor: h-03c7e69895b9b41a -/
noncomputable def liftTraceCharacter (p n : ℕ) [Fact (Nat.Prime p)]
    (ψ : AddChar (ZMod p) ℂ) : AddChar (GaloisField p n) ℂ :=
  ψ.compAddMonoidHom (Algebra.trace (ZMod p) (GaloisField p n)).toAddMonoidHom

/-- Every nontrivial actual base-field additive character remains
nontrivial under the genuine trace lift, because the trace is surjective.
Math Workspace anchor: h-03c7e69895b9b41a -/
theorem liftTraceCharacter_nontrivial (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0)
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ≠1) : liftTraceCharacter p n ψ≠1 := by
  intro h
  apply hψ
  ext a
  obtain ⟨x,hx⟩ := liftTrace_surjective p n hn a
  have he := congrArg (fun η : AddChar (GaloisField p n) ℂ => η x) h
  change ψ (Algebra.trace (ZMod p) (GaloisField p n) x)=1 at he
  rw [hx] at he
  exact he

#check liftTrace_field_size
#print axioms liftTrace_field_size
#check liftTrace_base_frobenius
#print axioms liftTrace_base_frobenius
#check liftTrace_base_trace_norm
#print axioms liftTrace_base_trace_norm
#check liftTrace_base_zero
#print axioms liftTrace_base_zero
#check liftTracePolynomial
#print axioms liftTracePolynomial
#check liftTracePolynomial_top_coeff
#print axioms liftTracePolynomial_top_coeff
#check liftTracePolynomial_degree
#print axioms liftTracePolynomial_degree
#check liftTracePolynomial_eval
#print axioms liftTracePolynomial_eval
#check liftTrace_nonzero
#print axioms liftTrace_nonzero
#check liftTrace_surjective
#print axioms liftTrace_surjective
#check liftTraceCharacter
#print axioms liftTraceCharacter
#check liftTraceCharacter_nontrivial
#print axioms liftTraceCharacter_nontrivial

end MathLibrary.ClassicalNumberTheory

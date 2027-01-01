import MathLibrary.ClassicalNumberTheory.QuadraticLiftEulerWeights
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot

namespace MathLibrary.ClassicalNumberTheory
open Polynomial IntermediateField
open scoped BigOperators IntermediateField

/-- The literal nonzero elements of the actual canonical finite extension.
Math Workspace anchor: h-1dd6f463565f0f5a -/
noncomputable def hdLiftNonzero (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)] :
    Finset (GaloisField p n) := by
  classical
  exact Finset.univ.erase 0

private theorem hdLiftNonzero_mem (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (x : GaloisField p n) : x∈hdLiftNonzero p n ↔ x≠0 := by
  classical
  simp [hdLiftNonzero]

/-- The actual native finite set of minimal polynomials of all nonzero
extension elements; it will be shown to contain exactly the admissible
monic irreducibles with degree dividing the extension degree.
Math Workspace anchor: h-1dd6f463565f0f5a -/
noncomputable def hdLiftMinpolys (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)] :
    Finset (Polynomial (ZMod p)) := by
  classical
  exact (hdLiftNonzero p n).image (minpoly (ZMod p))

/-- The actual tower-law degree identity for a native extension element.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLift_minpoly_degree (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0)
    (x : GaloisField p n) :
    (minpoly (ZMod p) x).natDegree * Module.finrank (ZMod p)⟮x⟯ (GaloisField p n)=n := by
  have hi : IsIntegral (ZMod p) x := IsIntegral.of_finite _ _
  have h := Module.finrank_mul_finrank (ZMod p) (ZMod p)⟮x⟯ (GaloisField p n)
  rw [IntermediateField.adjoin.finrank hi,GaloisField.finrank p hn] at h
  exact h

/-- Exact membership of the native admissible irreducibles.
The reverse implication uses the actual field AdjoinRoot(f) and the
finite-field embedding theorem for extension degrees dividing n.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLiftMinpolys_mem (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (hn : n≠0) (f : Polynomial (ZMod p)) :
    f∈hdLiftMinpolys p n ↔ f.Monic ∧ Irreducible f ∧ f.coeff 0≠0 ∧ f.natDegree∣n := by
  classical
  unfold hdLiftMinpolys
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have hi : IsIntegral (ZMod p) x := IsIntegral.of_finite _ _
    refine ⟨minpoly.monic hi,minpoly.irreducible hi,
      minpoly.coeff_zero_ne_zero hi ((hdLiftNonzero_mem p n x).mp hx),?_⟩
    exact ⟨_,(hdLift_minpoly_degree p n hn x).symm⟩
  · rintro ⟨hm,hirr,h0,hd⟩
    letI : Fact (Irreducible f) := ⟨hirr⟩
    have hadj : Module.finrank (ZMod p) (AdjoinRoot f)=f.natDegree :=
      finrank_quotient_span_eq_natDegree
    have hdvd : Module.finrank (ZMod p) (AdjoinRoot f) ∣
      Module.finrank (ZMod p) (GaloisField p n) := by
      rw [hadj,GaloisField.finrank p hn]
      exact hd
    obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
    let x := φ (AdjoinRoot.root f)
    have hroot : minpoly (ZMod p) (AdjoinRoot.root f)=f := by
      rw [AdjoinRoot.minpoly_root hm.ne_zero,hm.leadingCoeff,inv_one,map_one,mul_one]
    have hmin : minpoly (ZMod p) x=f := by
      rw [show x=φ (AdjoinRoot.root f) from rfl,minpoly.algHom_eq φ φ.injective,hroot]
    have hx : x≠0 := by
      intro hz
      have hi : IsIntegral (ZMod p) x := IsIntegral.of_finite _ _
      have hh := (minpoly.coeff_zero_eq_zero hi).mpr hz
      rw [hmin] at hh
      exact h0 hh
    exact Finset.mem_image.mpr ⟨x,(hdLiftNonzero_mem p n x).mpr hx,hmin⟩

/-- The genuine minimal-polynomial fiber in the actual nonzero field.
Math Workspace anchor: h-1dd6f463565f0f5a -/
noncomputable def hdLiftFiber (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (f : Polynomial (ZMod p)) : Finset (GaloisField p n) := by
  classical
  exact (hdLiftNonzero p n).filter (fun x => minpoly (ZMod p) x=f)

/-- Each actual minimal-polynomial fiber contains exactly its degree many
elements: the actual root multiset in the normal separable extension
has precisely that cardinality and no repeated roots.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLiftFiber_card (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (hn : n≠0) (f : Polynomial (ZMod p)) (hf : f∈hdLiftMinpolys p n) :
    (hdLiftFiber p n f).card=f.natDegree := by
  classical
  obtain ⟨hm,hirr,h0,_⟩ := (hdLiftMinpolys_mem p n hn f).mp hf
  have hset : hdLiftFiber p n f=(f.aroots (GaloisField p n)).toFinset := by
    ext y
    rw [hdLiftFiber,Finset.mem_filter,hdLiftNonzero_mem,Multiset.mem_toFinset,Polynomial.mem_aroots]
    constructor
    · rintro ⟨_,rfl⟩
      exact ⟨hm.ne_zero,minpoly.aeval _ _⟩
    · rintro ⟨_,hy⟩
      have hmin := minpoly.eq_of_irreducible_of_monic hirr hy hm
      refine ⟨?_,hmin.symm⟩
      intro hz
      have hi : IsIntegral (ZMod p) y := IsIntegral.of_finite _ _
      have hh := (minpoly.coeff_zero_eq_zero hi).mpr hz
      rw [←hmin] at hh
      exact h0 hh
  have hf' : f∈(hdLiftNonzero p n).image (minpoly (ZMod p)) := hf
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hf'
  have hsep : (minpoly (ZMod p) x).Separable := Algebra.IsSeparable.isSeparable _ _
  have hs : Splits ((minpoly (ZMod p) x).map (algebraMap (ZMod p) (GaloisField p n))) :=
    Normal.splits (inferInstance : Normal (ZMod p) (GaloisField p n)) x
  rw [hset,Polynomial.aroots_def,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map),
    ←hs.natDegree_eq_card_roots,natDegree_map]

/-- The actual norm and trace have the source weight powers, because the
minimal polynomial's root product/sum occur once in the simple adjoin
and repeat exactly n/d times by the tower law.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLift_minpoly_weight (p n : ℕ) [Fact (Nat.Prime p)] (hn : n≠0)
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) (x : GaloisField p n) :
    χ (Algebra.norm (ZMod p) x)*ψ (Algebra.trace (ZMod p) (GaloisField p n) x) =
      (quadLift_poly_weight χ ψ (minpoly (ZMod p) x))^(n/(minpoly (ZMod p) x).natDegree) := by
  have hi : IsIntegral (ZMod p) x := IsIntegral.of_finite _ _
  let f := minpoly (ZMod p) x
  let r := Module.finrank (ZMod p)⟮x⟯ (GaloisField p n)
  have hd : 0<f.natDegree := (minpoly.irreducible hi).natDegree_pos
  have hmul : f.natDegree*r=n := hdLift_minpoly_degree p n hn x
  have hr : n/f.natDegree=r := calc
    _ = (f.natDegree*r)/f.natDegree := congrArg (fun k : ℕ => k/f.natDegree) hmul.symm
    _ = _ := Nat.mul_div_cancel_left r hd
  have hnorm : Algebra.norm (ZMod p) x=((-1)^f.natDegree*f.coeff 0)^r := by
    rw [Algebra.norm_eq_norm_adjoin (ZMod p) x]
    have hb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (IntermediateField.adjoin.powerBasis hi)
    simpa only [IntermediateField.adjoin.powerBasis_gen,IntermediateField.adjoin.powerBasis_dim,
      IntermediateField.minpoly_gen] using congrArg (fun z : ZMod p => z^r) hb
  have htrace : Algebra.trace (ZMod p) (GaloisField p n) x =
    (r : ZMod p)*(-f.coeff (f.natDegree-1)) := by
    have ht := trace_eq_finrank_mul_minpoly_nextCoeff (ZMod p) x
    rw [Polynomial.nextCoeff_of_natDegree_pos hd] at ht
    exact ht
  change χ (Algebra.norm (ZMod p) x)*ψ (Algebra.trace (ZMod p) (GaloisField p n) x) =
    (quadLift_poly_weight χ ψ f)^(n/f.natDegree)
  unfold quadLift_poly_weight
  rw [hnorm,htrace,←nsmul_eq_mul,map_pow,ψ.map_nsmul_eq_pow,←mul_pow,hr]

/-- The actual n-th lifted Gauss sum, over all and only nonzero field
elements with norm/trace composed with native base characters.
Math Workspace anchor: h-1dd6f463565f0f5a -/
noncomputable def hdLiftGauss (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) : ℂ :=
  ∑ x ∈ hdLiftNonzero p n, χ (Algebra.norm (ZMod p) x)*ψ (Algebra.trace (ZMod p) (GaloisField p n) x)

/-- At degree two the actual nonzero sum equals the earlier accepted
native lift sum: the omitted zero contributes exactly zero.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLiftGauss_two_native (p : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p 2)]
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    hdLiftGauss p 2 χ ψ=quadLift_gauss p χ ψ := by
  classical
  unfold hdLiftGauss hdLiftNonzero quadLift_gauss
  have h := Finset.sum_erase_add (Finset.univ : Finset (GaloisField p 2))
    (fun x => χ (Algebra.norm (ZMod p) x)*ψ (Algebra.trace (ZMod p) (GaloisField p 2) x))
    (Finset.mem_univ (0:GaloisField p 2))
  change (∑ x ∈ (Finset.univ : Finset (GaloisField p 2)).erase 0,
    χ (Algebra.norm (ZMod p) x)*ψ (Algebra.trace (ZMod p) (GaloisField p 2) x))+
    χ (Algebra.norm (ZMod p) (0:GaloisField p 2))*ψ (Algebra.trace (ZMod p) (GaloisField p 2) 0)=
    ∑ x : GaloisField p 2, χ (Algebra.norm (ZMod p) x)*ψ (Algebra.trace (ZMod p) (GaloisField p 2) x) at h
  rw [Algebra.norm_zero,χ.map_zero,zero_mul,add_zero] at h
  exact h

/-- Direct weighted partition of the actual extension field by native
minimal polynomials, yielding exactly the coefficient in the source
Euler logarithm, with actual multiplicity d rather than a postulated
degree weight.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLift_minpoly_sum (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (hn : n≠0) (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    hdLiftGauss p n χ ψ =
      ∑ f ∈ hdLiftMinpolys p n, (f.natDegree:ℂ)*(quadLift_poly_weight χ ψ f)^(n/f.natDegree) := by
  classical
  have hm : ∀ x ∈ hdLiftNonzero p n, minpoly (ZMod p) x∈hdLiftMinpolys p n :=
    fun x hx => Finset.mem_image_of_mem _ hx
  unfold hdLiftGauss
  rw [←Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro f hf
  calc
    _ = ∑ _x ∈ hdLiftFiber p n f, (quadLift_poly_weight χ ψ f)^(n/f.natDegree) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hfx := (Finset.mem_filter.mp hx).2
      rw [hdLift_minpoly_weight p n hn χ ψ x,hfx]
    _ = _ := by rw [Finset.sum_const,hdLiftFiber_card p n hn f hf,nsmul_eq_mul]

/-- The actual class of monic irreducibles of given admissible degree
among the native minimal polynomials, with nonzero constant.
Math Workspace anchor: h-1dd6f463565f0f5a -/
noncomputable def hdLiftIrreducibles (p n d : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)] :
    Finset (Polynomial (ZMod p)) := by
  classical
  exact (hdLiftMinpolys p n).filter (fun f => f.natDegree=d)

private theorem hdLiftIrreducibles_filter_mem (p n d : ℕ) [Fact (Nat.Prime p)]
    [Fintype (GaloisField p n)] (f : Polynomial (ZMod p)) :
    f∈hdLiftIrreducibles p n d ↔ f∈hdLiftMinpolys p n ∧ f.natDegree=d := by
  classical
  rw [hdLiftIrreducibles,Finset.mem_filter]

/-- The genuine index set consists of every admissible monic irreducible
of that exact degree, regardless of which extension with d | n was used.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLiftIrreducibles_mem (p n d : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (hn : n≠0) (hd : d∣n) (f : Polynomial (ZMod p)) :
    f∈hdLiftIrreducibles p n d ↔ f.Monic ∧ Irreducible f ∧ f.coeff 0≠0 ∧ f.natDegree=d := by
  classical
  rw [hdLiftIrreducibles,Finset.mem_filter,hdLiftMinpolys_mem p n hn]
  constructor
  · rintro ⟨⟨hm,hi,h0,_⟩,he⟩
    exact ⟨hm,hi,h0,he⟩
  · rintro ⟨hm,hi,h0,he⟩
    exact ⟨⟨hm,hi,h0,by rw [he]; exact hd⟩,he⟩

/-- Among monic irreducibles, the only polynomial with zero constant
is X itself. This exactly matches the source exclusion of X.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLift_irreducible_notX {K : Type*} [Field K] (f : Polynomial K)
    (hm : f.Monic) (hi : Irreducible f) : f.coeff 0≠0 ↔ f≠X := by
  constructor
  · intro h he
    apply h
    simp [he]
  · intro h hz
    apply h
    exact (Polynomial.eq_of_monic_of_associated monic_X hm
      (Irreducible.associated_of_dvd Polynomial.irreducible_X hi (Polynomial.X_dvd_iff.mpr hz))).symm

/-- Exact original index set using P≠X instead of a nonzero constant.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLiftIrreducibles_mem_notX (p n d : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (hn : n≠0) (hd : d∣n) (f : Polynomial (ZMod p)) :
    f∈hdLiftIrreducibles p n d ↔ f.Monic ∧ Irreducible f ∧ f≠X ∧ f.natDegree=d := by
  rw [hdLiftIrreducibles_mem p n d hn hd]
  constructor
  · rintro ⟨hm,hi,h0,he⟩
    exact ⟨hm,hi,(hdLift_irreducible_notX f hm hi).mp h0,he⟩
  · rintro ⟨hm,hi,h0,he⟩
    exact ⟨hm,hi,(hdLift_irreducible_notX f hm hi).mpr h0,he⟩

/-- For degree two or three the exclusion is automatic, so the index
really is every monic irreducible of that degree.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLiftIrreducibles_mem_high (p n d : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (hn : n≠0) (hd : d∣n) (h : 1<d) (f : Polynomial (ZMod p)) :
    f∈hdLiftIrreducibles p n d ↔ f.Monic ∧ Irreducible f ∧ f.natDegree=d := by
  rw [hdLiftIrreducibles_mem_notX p n d hn hd]
  constructor
  · rintro ⟨hm,hi,_,he⟩
    exact ⟨hm,hi,he⟩
  · rintro ⟨hm,hi,he⟩
    refine ⟨hm,hi,?_,he⟩
    intro hf
    rw [hf,natDegree_X] at he
    omega

/-- When the extension degree itself is prime, the only native minimal
polynomial degrees are one and n. The original weights are respectively
raised to n and counted n times; this is the exact source coefficient
identity for both n=2 and n=3, without assuming the global lift.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLift_prime_degree (p n : ℕ) [Fact (Nat.Prime p)] [Fintype (GaloisField p n)]
    (hn : Nat.Prime n) (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    hdLiftGauss p n χ ψ =
      (∑ f ∈ hdLiftIrreducibles p n 1, (quadLift_poly_weight χ ψ f)^n) +
      (n:ℂ)*(∑ f ∈ hdLiftIrreducibles p n n, quadLift_poly_weight χ ψ f) := by
  classical
  have hp : hdLiftMinpolys p n=hdLiftIrreducibles p n 1 ∪ hdLiftIrreducibles p n n := by
    ext f
    rw [Finset.mem_union]
    constructor
    · intro hf
      have hd := ((hdLiftMinpolys_mem p n hn.ne_zero f).mp hf).2.2.2
      rcases (Nat.dvd_prime hn).mp hd with he | he
      · exact Or.inl ((hdLiftIrreducibles_filter_mem p n 1 f).mpr ⟨hf,he⟩)
      · exact Or.inr ((hdLiftIrreducibles_filter_mem p n n f).mpr ⟨hf,he⟩)
    · rintro (hf|hf)
      · exact ((hdLiftIrreducibles_filter_mem p n 1 f).mp hf).1
      · exact ((hdLiftIrreducibles_filter_mem p n n f).mp hf).1
  have hdisj : Disjoint (hdLiftIrreducibles p n 1) (hdLiftIrreducibles p n n) := by
    apply Finset.disjoint_left.mpr
    intro f h1 h2
    exact hn.ne_one (((hdLiftIrreducibles_filter_mem p n n f).mp h2).2.symm.trans ((hdLiftIrreducibles_filter_mem p n 1 f).mp h1).2)
  rw [hdLift_minpoly_sum p n hn.ne_zero χ ψ,hp,Finset.sum_union hdisj,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro f hf
    have he := ((hdLiftIrreducibles_filter_mem p n 1 f).mp hf).2
    simp [he]
  · apply Finset.sum_congr rfl
    intro f hf
    have he := ((hdLiftIrreducibles_filter_mem p n n f).mp hf).2
    simp [he,Nat.div_self hn.pos]

/-- The exact two formulas requested in the source, each of the actual
native finite-field sums and actual irreducible polynomial families.
Math Workspace anchor: h-1dd6f463565f0f5a -/
theorem hdLift_two_three (p : ℕ) [Fact (Nat.Prime p)]
    [Fintype (GaloisField p 2)] [Fintype (GaloisField p 3)]
    (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    hdLiftGauss p 2 χ ψ =
      (∑ f ∈ hdLiftIrreducibles p 2 1, (quadLift_poly_weight χ ψ f)^2) +
      2*(∑ f ∈ hdLiftIrreducibles p 2 2, quadLift_poly_weight χ ψ f) ∧
    hdLiftGauss p 3 χ ψ =
      (∑ f ∈ hdLiftIrreducibles p 2 1, (quadLift_poly_weight χ ψ f)^3) +
      3*(∑ f ∈ hdLiftIrreducibles p 3 3, quadLift_poly_weight χ ψ f) := by
  have hsame : hdLiftIrreducibles p 2 1=hdLiftIrreducibles p 3 1 := by
    ext f
    rw [hdLiftIrreducibles_mem p 2 1 (by decide) (one_dvd _) f,
      hdLiftIrreducibles_mem p 3 1 (by decide) (one_dvd _) f]
  constructor
  · exact hdLift_prime_degree p 2 Nat.prime_two χ ψ
  · rw [hsame]
    exact hdLift_prime_degree p 3 Nat.prime_three χ ψ

#check hdLiftNonzero
#print axioms hdLiftNonzero
#check hdLiftMinpolys
#print axioms hdLiftMinpolys
#check hdLift_minpoly_degree
#print axioms hdLift_minpoly_degree
#check hdLiftMinpolys_mem
#print axioms hdLiftMinpolys_mem
#check hdLiftFiber
#print axioms hdLiftFiber
#check hdLiftFiber_card
#print axioms hdLiftFiber_card
#check hdLift_minpoly_weight
#print axioms hdLift_minpoly_weight
#check hdLiftGauss
#print axioms hdLiftGauss
#check hdLiftGauss_two_native
#print axioms hdLiftGauss_two_native
#check hdLift_minpoly_sum
#print axioms hdLift_minpoly_sum
#check hdLiftIrreducibles
#print axioms hdLiftIrreducibles
#check hdLiftIrreducibles_mem
#print axioms hdLiftIrreducibles_mem
#check hdLift_irreducible_notX
#print axioms hdLift_irreducible_notX
#check hdLiftIrreducibles_mem_notX
#print axioms hdLiftIrreducibles_mem_notX
#check hdLiftIrreducibles_mem_high
#print axioms hdLiftIrreducibles_mem_high
#check hdLift_prime_degree
#print axioms hdLift_prime_degree
#check hdLift_two_three
#print axioms hdLift_two_three

end MathLibrary.ClassicalNumberTheory

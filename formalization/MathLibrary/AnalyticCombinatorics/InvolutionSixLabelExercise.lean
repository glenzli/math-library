import MathLibrary.AnalyticCombinatorics.InvolutionMarkedEGF
import MathLibrary.AnalyticCombinatorics.FourLabelCycleDeletion

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- Actual involutions on an arbitrary label type with no fixed labels. Math Workspace anchor: h-235708eb3b8c68a7 -/
abbrev FixedFreeInvolution (α : Type*) :=
  {σ : Perm α // σ^2=1 ∧ ∀ a,σ a≠a}

/-- Actual involutions with precisely a specified set of fixed labels. Math Workspace anchor: h-235708eb3b8c68a7 -/
abbrev ExactlyFixedInvolution {α : Type*} (p : α→Prop) :=
  {σ : Perm α // σ^2=1 ∧ ∀ a,σ a=a ↔ p a}

/-- Extending a permutation on the complement by the identity preserves
the square-one condition exactly (all ambient labels are checked). Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem involution_fixedExtension_square_iff {α : Type*} (p : α→Prop)
    [DecidablePred p] (d : Perm {a//¬p a}) :
    ((1:Perm {a//p a}).subtypeCongr d)^2=1 ↔ d^2=1 := by
  let e := (1:Perm {a//p a}).subtypeCongr d
  have hleft (a : α) (ha : p a) : e a=a := by
    exact Perm.subtypeCongr.left_apply (1:Perm {a//p a}) d ha
  have hright (a : {a//¬p a}) : e a.val=(d a).val :=
    Perm.subtypeCongr.right_apply_subtype (1:Perm {a//p a}) d a
  change e^2=1 ↔ d^2=1
  constructor
  · intro he
    apply Equiv.ext
    intro a
    have hh := congrArg (fun σ : Perm α=>σ a.val) he
    change e (e a.val)=a.val at hh
    rw [hright a,hright (d a)] at hh
    apply Subtype.ext
    exact hh
  · intro hd
    apply Equiv.ext
    intro a
    change e (e a)=a
    by_cases ha : p a
    · rw [hleft a ha,hleft a ha]
    · let b : {a//¬p a} := ⟨a,ha⟩
      have hb := congrArg (fun σ : Perm {a//¬p a}=>σ b) hd
      change d (d b)=b at hb
      change e (e b.val)=b.val
      rw [hright b,hright (d b),hb]

/-- In the actual extension, exactly the specified labels are fixed iff
the remaining permutation has no fixed point. Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem involution_fixedExtension_fixed_iff {α : Type*} (p : α→Prop)
    [DecidablePred p] (d : Perm {a//¬p a}) :
    (∀ a,((1:Perm {a//p a}).subtypeCongr d) a=a ↔ p a) ↔
      ∀ a,d a≠a := by
  let e := (1:Perm {a//p a}).subtypeCongr d
  have hleft (a : α) (ha : p a) : e a=a :=
    Perm.subtypeCongr.left_apply (1:Perm {a//p a}) d ha
  have hright (a : {a//¬p a}) : e a.val=(d a).val :=
    Perm.subtypeCongr.right_apply_subtype (1:Perm {a//p a}) d a
  change (∀ a,e a=a ↔ p a) ↔ ∀ a,d a≠a
  constructor
  · intro he a hd
    have hf : e a.val=a.val := by rw [hright a,hd]
    exact a.prop ((he a.val).mp hf)
  · intro hd a
    constructor
    · intro he
      by_contra ha
      let b : {a//¬p a} := ⟨a,ha⟩
      have hh : (d b).val=b.val := (hright b).symm.trans he
      exact hd b (Subtype.ext hh)
    · exact hleft a

/-- Reuse the already proved complete-prefix/complement equivalence,
restricting it to the actual square-one and precisely-fixed-label
conditions. This is an actual bidirectional completion of permutations. Math Workspace anchor: h-235708eb3b8c68a7 -/
def involution_exactFixedComplementEquiv {α : Type*} (p : α→Prop)
    [DecidablePred p] :
    FixedFreeInvolution {a//¬p a} ≃ ExactlyFixedInvolution p := by
  let e := cycleCompletionEquiv p (1:Perm {a//p a})
  have he (d : Perm {a//¬p a}) :
      (d^2=1 ∧ ∀ a,d a≠a) ↔ ((e d).val^2=1 ∧
        ∀ a,(e d).val a=a ↔ p a) := by
    change (d^2=1 ∧ ∀ a,d a≠a) ↔
      (((1:Perm {a//p a}).subtypeCongr d)^2=1 ∧
        ∀ a,((1:Perm {a//p a}).subtypeCongr d) a=a ↔ p a)
    rw [involution_fixedExtension_square_iff,involution_fixedExtension_fixed_iff]
  refine (e.subtypeEquiv (q:=fun c : CycleCompletionFiber p (1:Perm {a//p a})=>
    c.val^2=1 ∧ ∀ a,c.val a=a ↔ p a) he).trans ?_
  exact
    { toFun := fun σ=>⟨σ.val.val,σ.prop⟩
      invFun := fun σ=>⟨⟨σ.val,fun a=>by exact (σ.prop.2 a.val).mpr a.prop⟩,σ.prop⟩
      left_inv := by intro σ; rfl
      right_inv := by intro σ; rfl }

/-- An actual fixed-point-free involution on any four labels has exactly
the cycle type consisting of two transpositions. Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem fixedFree_four_cycleType {α : Type} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α=4) (σ : Perm α) :
    (σ^2=1 ∧ ∀ a,σ a≠a) ↔ σ.cycleType=Multiset.replicate 2 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hi,hf⟩
    have hsup : σ.support=univ := by
      ext a
      simp [Perm.mem_support,hf]
    have hs : σ.cycleType.sum=4 := by rw [σ.sum_cycleType,hsup,card_univ,hα]
    have ht := Perm.cycleType_of_pow_prime_eq_one hi
    have hsum : σ.cycleType.sum=2*σ.cycleType.card := by
      conv_lhs => rw [ht]
      rw [Multiset.sum_replicate,nsmul_eq_mul,mul_comm]
      rfl
    have hcard : σ.cycleType.card=2 := by omega
    rw [ht,hcard]
  · intro ht
    have hs : σ.cycleType.sum=4 := by rw [ht]; decide
    have hcard : σ.support.card=Fintype.card α := by rw [←σ.sum_cycleType,hs,hα]
    have hsup : σ.support=univ := Finset.eq_univ_of_card σ.support hcard
    refine ⟨Perm.pow_prime_eq_one_iff.mpr ?_,?_⟩
    · intro j hj
      rw [ht] at hj
      exact Multiset.eq_of_mem_replicate hj
    · intro a
      exact Perm.mem_support.mp (by rw [hsup]; exact mem_univ _)

/-- Actual number of fixed-free involutions on a four-label complement,
reusing the standard true finite cycle-type cardinality theorem. Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem fixedFree_four_count {α : Type} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α=4) : Fintype.card (FixedFreeInvolution α)=3 := by
  classical
  have hB := Fintype.card_congr (Equiv.subtypeEquivRight (fixedFree_four_cycleType hα))
  rw [Fintype.card_subtype (fun σ : Perm α=>σ.cycleType=Multiset.replicate 2 2)] at hB
  let m := Multiset.replicate 2 (2:ℕ)
  have hsum : m.sum=4 := by decide
  have hprod : m.prod=4 := by decide
  have hfact : (∏ j∈m.toFinset,(m.count j).factorial)=2 := by decide
  have hg : m.sum≤Fintype.card α ∧ ∀ j∈m,2≤j := by
    refine ⟨by rw [hsum,hα],?_⟩
    intro j hj
    rw [Multiset.eq_of_mem_replicate hj]
  have hc := Perm.card_of_cycleType_mul_eq α m
  rw [if_pos hg,hα,hsum,hprod,hfact] at hc
  change Fintype.card (FixedFreeInvolution α)=
    (univ.filter (fun σ : Perm α=>σ.cycleType=m)).card at hB
  rw [hB]
  norm_num [Nat.factorial] at hc
  omega

/-- Textbook labels 1 and 2 are the zero-based labels 0 and 1 here. Math Workspace anchor: h-235708eb3b8c68a7 -/
def firstTwoSixLabels (a : Fin 6) : Prop := a.val<2

/-- Explicit complement relabelling: the four remaining actual labels are
exactly 2,3,4,5 in zero-based representation. Math Workspace anchor: h-235708eb3b8c68a7 -/
def sixRemainingFourEquiv : Fin 4 ≃ {a : Fin 6//¬firstTwoSixLabels a} where
  toFun i:=⟨⟨i.val+2,by have hi:=i.isLt; omega⟩,by change ¬(i.val+2<2); omega⟩
  invFun a:=⟨a.val.val-2,by have h:=a.val.isLt; have hp:=a.prop; unfold firstTwoSixLabels at hp; omega⟩
  left_inv i:=by apply Fin.ext; simp
  right_inv a:=by
    apply Subtype.ext
    apply Fin.ext
    have hp:=a.prop
    unfold firstTwoSixLabels at hp
    change a.val.val-2+2=a.val.val
    omega

/-- Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem sixExactlyFirstTwo_count : Fintype.card (ExactlyFixedInvolution firstTwoSixLabels)=3 := by
  rw [←Fintype.card_congr (involution_exactFixedComplementEquiv firstTwoSixLabels)]
  apply fixedFree_four_count
  rw [←Fintype.card_congr sixRemainingFourEquiv,Fintype.card_fin]

/-- The complete original polynomial, with all four nonzero terms and
the remaining coefficients implicitly zero in a true polynomial equality. Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem involutionZ_six : involutionZ 6=
    15+45*Polynomial.X^2+15*Polynomial.X^4+Polynomial.X^6 := by
  rw [involutionZ_recurrence 4,involutionZ_recurrence 3,involutionZ_four,
    involutionZ_recurrence 1,involutionZ_recurrence 0,involutionZ_zero,involutionZ_one]
  ring

/-- Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem involutionZ_at_one_count (n : ℕ) :
    (involutionZ n).eval 1=((involutionPerms n).card:ℚ) := by
  unfold involutionZ
  rw [Polynomial.eval_finset_sum]
  simp

/-- Sample space of all actual six-label involutions, not all six-label
permutations or a uniform choice of the number of fixed points. Math Workspace anchor: h-235708eb3b8c68a7 -/
abbrev SixInvolution := {σ : Perm (Fin 6)//σ^2=1}

/-- Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem sixInvolution_count : Fintype.card SixInvolution=76 := by
  have h := involutionZ_at_one_count 6
  rw [involutionZ_six] at h
  norm_num at h
  have hcard : Fintype.card SixInvolution=(involutionPerms 6).card := by
    exact Fintype.card_subtype (fun σ : Perm (Fin 6)=>σ^2=1)
  rw [hcard]
  exact_mod_cast h.symm

/-- Math Workspace anchor: h-235708eb3b8c68a7 -/
def sixExactFirstTwoEquiv :
    {σ : SixInvolution//∀ a,σ.val a=a ↔ firstTwoSixLabels a} ≃
      ExactlyFixedInvolution firstTwoSixLabels where
  toFun σ:=⟨σ.val.val,σ.val.prop,σ.prop⟩
  invFun σ:=⟨⟨σ.val,σ.prop.1⟩,σ.prop.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

/-- The true uniform probability of the two specified labels, and no
others, being fixed: 3/76, not the different exactly-two-count event. Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem sixExactlyFirstTwo_probability :
    letI : Nonempty SixInvolution := ⟨⟨1,by simp⟩⟩
    deletionUniformEvent (fun σ : SixInvolution=>∀ a,σ.val a=a ↔ firstTwoSixLabels a)=3/76 := by
  letI : Nonempty SixInvolution := ⟨⟨1,by simp⟩⟩
  rw [deletionUniformEvent_card,Fintype.card_congr sixExactFirstTwoEquiv,
    sixExactlyFirstTwo_count,sixInvolution_count]
  norm_num

/-- Contrast against the larger true event merely specifying the count
of fixed labels, rather than their identities. Math Workspace anchor: h-235708eb3b8c68a7 -/
def sixUnspecifiedTwoEquiv :
    {σ : SixInvolution//cycleProfile σ.val 1=2} ≃
      {σ : Perm (Fin 6)//σ^2=1 ∧ σ.cycleType.card=2} where
  toFun σ:=⟨σ.val.val,σ.val.prop,by
    have hb := involution_fixed_pair_balance 6 σ.val.val σ.val.prop
    have hf:=σ.prop
    change cycleProfile σ.val.val 1=2 at hf
    omega⟩
  invFun σ:=⟨⟨σ.val,σ.prop.1⟩,by
    have hb := involution_fixed_pair_balance 6 σ.val σ.prop.1
    have hp:=σ.prop.2
    change cycleProfile σ.val 1=2
    omega⟩
  left_inv _:=rfl
  right_inv _:=rfl

/-- Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem sixUnspecifiedTwo_count :
    Fintype.card {σ : SixInvolution//cycleProfile σ.val 1=2}=45 := by
  rw [Fintype.card_congr sixUnspecifiedTwoEquiv,Fintype.card_subtype]
  have he : univ.filter (fun σ : Perm (Fin 6)=>σ^2=1 ∧ σ.cycleType.card=2)
      =involutionPairFiber 6 2 := by
    ext σ
    simp [involutionPairFiber,involutionPerms]
  rw [he]
  have h:=involutionPairFiber_card_mul 6 2 (by decide)
  norm_num [Nat.factorial] at h
  omega

/-- Math Workspace anchor: h-235708eb3b8c68a7 -/
theorem sixUnspecifiedTwo_probability :
    letI : Nonempty SixInvolution := ⟨⟨1,by simp⟩⟩
    deletionUniformEvent (fun σ : SixInvolution=>cycleProfile σ.val 1=2)=45/76 := by
  letI : Nonempty SixInvolution := ⟨⟨1,by simp⟩⟩
  rw [deletionUniformEvent_card,sixUnspecifiedTwo_count,sixInvolution_count]
  norm_num

end
end MathLibrary.AnalyticCombinatorics

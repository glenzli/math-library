import MathLibrary.AnalyticCombinatorics.LagrangeApplications
import Mathlib.Data.Fintype.BigOperators

namespace MathLibrary.AnalyticCombinatorics
open Finset BigOperators PowerSeries
local notation "PS" => PowerSeries ℚ
local notation "x" => (PowerSeries.X : PS)

/-- A genuine finite ordered full d-ary tree; the d child positions are distinguished. 
Math Workspace anchor: h-07019f515f25ee73
-/
inductive FullAryTree (d : ℕ) : Type
  | leaf
  | branch (children : Fin d → FullAryTree d)

/-- Count internal vertices, not terminal leaves. 
Math Workspace anchor: h-07019f515f25ee73
-/
def FullAryTree.internal {d : ℕ} : FullAryTree d → ℕ
  | .leaf => 0
  | .branch cs => 1+∑ i, (cs i).internal

/-- Math Workspace anchor: h-07019f515f25ee73 -/
def SizedAryTree (d n : ℕ) := {t : FullAryTree d // t.internal=n}

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem fullAryLeaf_internal (d : ℕ) : (FullAryTree.leaf : FullAryTree d).internal=0 := rfl

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem fullAryBranch_internal (d : ℕ) (cs : Fin d → FullAryTree d) :
    (FullAryTree.branch cs).internal=1+∑ i, (cs i).internal := rfl

/-- Math Workspace anchor: h-07019f515f25ee73 -/
def ArySizeProfiles (d n : ℕ) := ↥(finsuppAntidiag (univ : Finset (Fin d)) n)

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem arySizeProfiles_sum (d n : ℕ) (p : ArySizeProfiles d n) :
    ∑ i, p.val i = n := (mem_finsuppAntidiag.mp p.property).1

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem arySizeProfiles_le (d n : ℕ) (p : ArySizeProfiles d n) (i : Fin d) :
    p.val i ≤ n := by
  calc
    p.val i ≤ ∑ j, p.val j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ = n := arySizeProfiles_sum d n p

/-- Math Workspace anchor: h-07019f515f25ee73 -/
def sizedAryTree_zero_equiv (d : ℕ) : SizedAryTree d 0 ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => ⟨.leaf,rfl⟩
  left_inv t := by
    rcases t with ⟨t,ht⟩
    cases t with
    | leaf => rfl
    | branch cs => change 1+∑ i, (cs i).internal=0 at ht
                   omega
  right_inv := fun _ => rfl

/-- Math Workspace anchor: h-07019f515f25ee73 -/
def AryBranchData (d n : ℕ) := Σ p : ArySizeProfiles d n, (i : Fin d) → SizedAryTree d (p.val i)

/-- Math Workspace anchor: h-07019f515f25ee73 -/
def AryChildTuple (d n : ℕ) := {cs : Fin d → FullAryTree d // ∑ i,(cs i).internal=n}

/-- Math Workspace anchor: h-07019f515f25ee73 -/
noncomputable def aryChildTupleProfile (d n : ℕ) (cs : AryChildTuple d n) :
    ArySizeProfiles d n :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i => (cs.val i).internal), by
    rw [mem_finsuppAntidiag]
    refine ⟨?_,subset_univ _⟩
    change (∑ i, (Finsupp.equivFunOnFinite.symm (fun i => (cs.val i).internal)) i)=n
    simpa using cs.property⟩

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryChildTupleProfile_apply (d n : ℕ) (cs : AryChildTuple d n) (i : Fin d) :
    (aryChildTupleProfile d n cs).val i=(cs.val i).internal := rfl

/-- Math Workspace anchor: h-07019f515f25ee73 -/
def aryBranchData_toTuple (d n : ℕ) (p : AryBranchData d n) : AryChildTuple d n :=
  ⟨fun i => (p.2 i).val, by
    calc
      _ = ∑ i, p.1.val i := sum_congr rfl fun i _ => (p.2 i).property
      _ = n := arySizeProfiles_sum d n p.1⟩

/-- Math Workspace anchor: h-07019f515f25ee73 -/
noncomputable def aryBranchData_equiv (d n : ℕ) : AryBranchData d n ≃ AryChildTuple d n :=
  Equiv.ofBijective (aryBranchData_toTuple d n) (by
    constructor
    · intro a b hab
      have hcs : ∀ i, (a.2 i).val=(b.2 i).val :=
        fun i => congrFun (congrArg Subtype.val hab) i
      have hp : a.1=b.1 := by
        apply Subtype.ext
        apply Finsupp.ext
        intro i
        rw [←(a.2 i).property,←(b.2 i).property,hcs i]
      rcases a with ⟨a,fa⟩
      rcases b with ⟨b,fb⟩
      change a=b at hp
      subst b
      congr 1
      funext i
      exact Subtype.ext (hcs i)
    · intro cs
      refine ⟨⟨aryChildTupleProfile d n cs, fun i => ⟨cs.val i, (aryChildTupleProfile_apply d n cs i).symm⟩⟩,?_⟩
      apply Subtype.ext
      rfl)

/-- Math Workspace anchor: h-07019f515f25ee73 -/
def arySizedTreeSucc_equiv (d n : ℕ) : SizedAryTree d (n+1) ≃ AryChildTuple d n where
  toFun t := by
    rcases t with ⟨t,ht⟩
    cases t with
    | leaf => exact False.elim (by change 0=n+1 at ht; omega)
    | branch cs => exact ⟨cs, by change 1+∑ i,(cs i).internal=n+1 at ht; omega⟩
  invFun cs := ⟨.branch cs.val, by rw [fullAryBranch_internal,cs.property]; omega⟩
  left_inv t := by
    rcases t with ⟨t,ht⟩
    cases t with
    | leaf => change 0=n+1 at ht; omega
    | branch cs => rfl
  right_inv cs := by rfl

/-- Math Workspace anchor: h-07019f515f25ee73 -/
noncomputable def arySizedTreeSucc_branchEquiv (d n : ℕ) :
    SizedAryTree d (n+1) ≃ AryBranchData d n :=
  (arySizedTreeSucc_equiv d n).trans (aryBranchData_equiv d n).symm

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem sizedAryTree_finite (d n : ℕ) : Finite (SizedAryTree d n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact Finite.of_equiv Unit (sizedAryTree_zero_equiv d).symm
    | succ n =>
      letI : (p : ArySizeProfiles d n) → (i : Fin d) → Fintype (SizedAryTree d (p.val i)) :=
        fun p i => @Fintype.ofFinite _ (ih _ (Nat.lt_succ_of_le (arySizeProfiles_le d n p i)))
      letI : Fintype (ArySizeProfiles d n) := inferInstanceAs (Fintype ↥(finsuppAntidiag (univ : Finset (Fin d)) n))
      letI : (p : ArySizeProfiles d n) → Fintype ((i : Fin d) → SizedAryTree d (p.val i)) := fun p => inferInstance
      letI : Fintype (AryBranchData d n) := inferInstanceAs (Fintype (Σ p : ArySizeProfiles d n,
        (i : Fin d) → SizedAryTree d (p.val i)))
      exact Finite.of_equiv (AryBranchData d n) (arySizedTreeSucc_branchEquiv d n).symm

/-- Math Workspace anchor: h-07019f515f25ee73 -/
noncomputable def aryTreeCount (d n : ℕ) : ℕ := Nat.card (SizedAryTree d n)

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTreeCount_zero (d : ℕ) : aryTreeCount d 0=1 := by
  rw [aryTreeCount,Nat.card_congr (sizedAryTree_zero_equiv d),Nat.card_unique]

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTreeCount_succ (d n : ℕ) : aryTreeCount d (n+1)=
    ∑ p ∈ finsuppAntidiag (univ : Finset (Fin d)) n, ∏ i, aryTreeCount d (p i) := by
  classical
  letI : ∀ j : ℕ, Fintype (SizedAryTree d j) := fun j => @Fintype.ofFinite _ (sizedAryTree_finite d j)
  letI : Fintype (ArySizeProfiles d n) := inferInstanceAs (Fintype ↥(finsuppAntidiag (univ : Finset (Fin d)) n))
  letI : Fintype (AryBranchData d n) := inferInstanceAs (Fintype (Σ p : ArySizeProfiles d n,
    (i : Fin d) → SizedAryTree d (p.val i)))
  rw [aryTreeCount,Nat.card_congr (arySizedTreeSucc_branchEquiv d n),Nat.card_eq_fintype_card]
  change Fintype.card (Σ p : ArySizeProfiles d n, (i : Fin d) → SizedAryTree d (p.val i))=_
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi,aryTreeCount,Nat.card_eq_fintype_card]
  exact sum_attach _ (fun (p : Fin d →₀ ℕ) => ∏ i, Fintype.card (SizedAryTree d (p i)))

/-- Math Workspace anchor: h-07019f515f25ee73 -/
noncomputable def aryTreeOGF (d : ℕ) : PS := PowerSeries.mk (fun n => (aryTreeCount d n:ℚ))

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTreeOGF_coeff (d n : ℕ) : coeff n (aryTreeOGF d)=(aryTreeCount d n:ℚ) :=
  PowerSeries.coeff_mk _ _

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTreeOGF_constant (d : ℕ) : (aryTreeOGF d).constantCoeff=1 := by
  rw [←coeff_zero_eq_constantCoeff,aryTreeOGF_coeff,aryTreeCount_zero,Nat.cast_one]

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTreeOGF_equation (d : ℕ) : aryTreeOGF d = 1+x*aryTreeOGF d^d := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff,aryTreeOGF_constant,map_add,map_one,map_mul,constantCoeff_X,zero_mul,add_zero]
  | succ n =>
    rw [aryTreeOGF_coeff,aryTreeCount_succ,Nat.cast_sum,map_add,coeff_one,if_neg (by omega),zero_add,
      coeff_succ_X_mul]
    have hpow : aryTreeOGF d^d = ∏ i : Fin d, aryTreeOGF d := by
      rw [prod_const,card_univ,Fintype.card_fin]
    rw [hpow,PowerSeries.coeff_prod]
    simp only [aryTreeOGF_coeff,Nat.cast_prod]

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTreeOGF_shift (d : ℕ) :
    (aryTreeOGF d-1).constantCoeff=0 ∧
      aryTreeOGF d-1=x*(((1+x)^d).subst (aryTreeOGF d-1)) := by
  have hW : (aryTreeOGF d-1).constantCoeff=0 := by rw [map_sub,aryTreeOGF_constant,map_one,sub_self]
  refine ⟨hW,?_⟩
  rw [lagrange_subst_one_add_X_pow _ hW,show 1+(aryTreeOGF d-1)=aryTreeOGF d by ring]
  calc
    _ = (1+x*aryTreeOGF d^d)-1 := congrArg (fun y : PS => y-1) (aryTreeOGF_equation d)
    _ = _ := by ring

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTree_count_lagrange (d n : ℕ) (hn : 0<n) :
    (aryTreeCount d n:ℚ)=(n:ℚ)⁻¹*((d*n).choose (n-1):ℚ) := by
  obtain ⟨hW,he⟩ := aryTreeOGF_shift d
  have hPhi : ((1+x)^d).constantCoeff≠0 := by
    rw [map_pow,map_add,map_one,constantCoeff_X,add_zero,one_pow]; norm_num
  have h := lagrange_inversion_powers ((1+x)^d) (aryTreeOGF d-1) hPhi hW he n 1 hn (by decide)
  rw [pow_one,if_pos (by omega),Nat.cast_one,one_div,←pow_mul,coeff_one_add_X_pow_rational,
    map_sub,coeff_one,if_neg (by omega),sub_zero,aryTreeOGF_coeff] at h
  exact h

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTree_binomial_ratio (d n : ℕ) (hd : 2≤d) (hn : 0<n) :
    (n:ℚ)⁻¹*((d*n).choose (n-1):ℚ) =
      ((((d-1)*n+1:ℕ):ℚ))⁻¹*((d*n).choose n:ℚ) := by
  have hdn : n≤d*n := by
    calc n=1*n := by simp
         _≤d*n := Nat.mul_le_mul_right _ (by omega)
  have hh := Nat.choose_succ_right_eq (d*n) (n-1)
  have hdiff : d*n-(n-1)=(d-1)*n+1 := by
    rw [Nat.sub_mul,one_mul]
    omega
  rw [show n-1+1=n by omega,hdiff] at hh
  have hc := congrArg (fun t : ℕ => (t:ℚ)) hh
  simp only [Nat.cast_mul] at hc
  field_simp
  linarith

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTree_fuss_catalan (d n : ℕ) (hd : 2≤d) (hn : 0<n) :
    (aryTreeCount d n:ℚ)=((((d-1)*n+1:ℕ):ℚ))⁻¹*((d*n).choose n:ℚ) :=
  (aryTree_count_lagrange d n hn).trans (aryTree_binomial_ratio d n hd hn)


/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryProfilesOne_card :
    (finsuppAntidiag (univ : Finset (Fin 3)) 1).card=3 := by decide

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryProfilesTwo_same_card :
    ((finsuppAntidiag (univ : Finset (Fin 3)) 2).filter (fun p => ∃ i, p i=2)).card=3 := by decide

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryProfilesTwo_different_card :
    ((finsuppAntidiag (univ : Finset (Fin 3)) 2).filter (fun p => ¬∃ i, p i=2)).card=3 := by decide


/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem aryTreeCount_one (d : ℕ) : aryTreeCount d 1=1 := by
  rw [show 1=0+1 by rfl,aryTreeCount_succ,finsuppAntidiag_zero,sum_singleton]
  simp [aryTreeCount_zero]

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryTreeCount_two : aryTreeCount 3 2=3 := by
  rw [show 2=1+1 by rfl,aryTreeCount_succ]
  calc
    _ = ∑ _p ∈ finsuppAntidiag (univ : Finset (Fin 3)) 1, (1:ℕ) := by
      apply sum_congr rfl
      intro p hp
      apply prod_eq_one
      intro i _
      have hpi : p i≤1 := arySizeProfiles_le 3 1 ⟨p,hp⟩ i
      have hh : p i=0 ∨ p i=1 := by omega
      rcases hh with h|h <;> simp [h,aryTreeCount_zero,aryTreeCount_one]
    _ = _ := by simp [ternaryProfilesOne_card]

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryProfileSame_support :
    ∀ p : ↥(finsuppAntidiag (univ : Finset (Fin 3)) 2),
      (∃ i, p.val i=2) → p.val.support.card=1 := by decide

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryProfileDifferent_support :
    ∀ p : ↥(finsuppAntidiag (univ : Finset (Fin 3)) 2),
      (¬∃ i, p.val i=2) → p.val.support.card=2 := by decide

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryProfileWeight_finite :
    ∀ p : ↥(finsuppAntidiag (univ : Finset (Fin 3)) 2),
      (∏ i : Fin 3, if p.val i=2 then (3:ℕ) else 1) =
        if ∃ i, p.val i=2 then (3:ℕ) else 1 := by decide

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryProfileWeight_actual (p : Fin 3 →₀ ℕ)
    (hp : p ∈ finsuppAntidiag (univ : Finset (Fin 3)) 2) :
    (∏ i : Fin 3, aryTreeCount 3 (p i)) = if ∃ i, p i=2 then 3 else 1 := by
  calc
    _ = ∏ i : Fin 3, if p i=2 then 3 else 1 := by
      apply prod_congr rfl
      intro i _
      have hpi : p i≤2 := arySizeProfiles_le 3 2 ⟨p,hp⟩ i
      have hh : p i=0 ∨ p i=1 ∨ p i=2 := by omega
      rcases hh with h|h|h <;> simp [h,aryTreeCount_zero,aryTreeCount_one,ternaryTreeCount_two]
    _ = _ := ternaryProfileWeight_finite ⟨p,hp⟩

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryTreeCount_three_same :
    (∑ p ∈ (finsuppAntidiag (univ : Finset (Fin 3)) 2).filter (fun p => ∃ i, p i=2),
      ∏ i : Fin 3, aryTreeCount 3 (p i)) = 9 := by
  calc
    _ = ∑ _p ∈ (finsuppAntidiag (univ : Finset (Fin 3)) 2).filter (fun p => ∃ i, p i=2), 3 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      rw [ternaryProfileWeight_actual p ha,if_pos hb]
    _ = _ := by simp [ternaryProfilesTwo_same_card]

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryTreeCount_three_different :
    (∑ p ∈ (finsuppAntidiag (univ : Finset (Fin 3)) 2).filter (fun p => ¬∃ i, p i=2),
      ∏ i : Fin 3, aryTreeCount 3 (p i)) = 3 := by
  calc
    _ = ∑ _p ∈ (finsuppAntidiag (univ : Finset (Fin 3)) 2).filter (fun p => ¬∃ i, p i=2), 1 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      rw [ternaryProfileWeight_actual p ha,if_neg hb]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,ternaryProfilesTwo_different_card]; rfl

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryTreeCount_three_direct : aryTreeCount 3 3=12 := by
  rw [show 3=2+1 by rfl,aryTreeCount_succ]
  rw [←sum_filter_add_sum_filter_not (p:=fun p : Fin 3 →₀ ℕ => ∃ i, p i=2),
    ternaryTreeCount_three_same,ternaryTreeCount_three_different]

/-- Math Workspace anchor: h-07019f515f25ee73 -/
theorem ternaryTreeCount_three_inversion : (aryTreeCount 3 3:ℚ)=12 := by
  rw [aryTree_fuss_catalan 3 3 (by decide) (by decide)]
  norm_num [Nat.choose]

end MathLibrary.AnalyticCombinatorics

import MathLibrary.OpticalCoherence.PrincipalMinorExpansion

open Matrix Finset
open scoped Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {ι:Type*} [DecidableEq ι]

/-- Math Workspace anchor: h-aa8b04337b8fc680。实际有限主子式行列式和系数恢复。 -/
def principalIndicator (B:Finset ι) (i:ι) : ℂ := if i∈B then 1 else 0

/-- Math Workspace anchor: h-aa8b04337b8fc680。实际有限主子式行列式和系数恢复。 -/
theorem principal_indicator_prod (A B:Finset ι) :
    (∏ i∈A,principalIndicator B i)=if A⊆B then 1 else 0 := by
  by_cases h:A⊆B
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i hi=>if_pos (h hi)
  · rw [if_neg h]
    obtain ⟨i,hi,hni⟩:=Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (if_neg hni)

/-- Math Workspace anchor: h-aa8b04337b8fc680。实际有限主子式行列式和系数恢复。 -/
theorem principal_det_indicator [Fintype ι] (K:Matrix ι ι ℂ) (B:Finset ι) :
    principalDetPolynomial K (principalIndicator B)=∑ C∈B.powerset,principalMinor K C := by
  rw [principal_det_expand]
  simp_rw [principal_indicator_prod,mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter]
  congr 1
  ext C
  simp

/-- Math Workspace anchor: h-aa8b04337b8fc680。实际有限主子式行列式和系数恢复。 -/
theorem principal_interval_alt (C A:Finset ι) (h:C⊆A) :
    (∑ B∈Finset.Icc C A,(-1:ℂ)^(A.card-B.card))=if C=A then 1 else 0 := by
  calc
    _=∑ D∈(A\C).powerset,(-1:ℂ)^D.card := by
      apply Finset.sum_bij (fun B _=>A\B)
      · intro B hB
        obtain ⟨hCB,hBA⟩:=Finset.mem_Icc.mp hB
        apply Finset.mem_powerset.mpr
        intro i hi
        obtain ⟨hiA,hinB⟩:=Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨hiA,fun hiC=>hinB (hCB hiC)⟩
      · intro B hB E hE hBE
        have hBA: B⊆A:=(Finset.mem_Icc.mp hB).2
        have hEA: E⊆A:=(Finset.mem_Icc.mp hE).2
        calc
          B=A\(A\B):=(Finset.sdiff_sdiff_eq_self hBA).symm
          _=A\(A\E):=congrArg (fun q=>A\q) hBE
          _=E:=Finset.sdiff_sdiff_eq_self hEA
      · intro D hD
        have hd:=Finset.mem_powerset.mp hD
        have hDA:D⊆A:=fun i hi=>(Finset.mem_sdiff.mp (hd hi)).1
        have hCD:C⊆A\D:=by
          intro i hi
          exact Finset.mem_sdiff.mpr ⟨h hi,fun hiD=>(Finset.mem_sdiff.mp (hd hiD)).2 hi⟩
        exact ⟨A\D,Finset.mem_Icc.mpr ⟨hCD,Finset.sdiff_subset⟩,Finset.sdiff_sdiff_eq_self hDA⟩
      · intro B hB
        have hBA:B⊆A:=(Finset.mem_Icc.mp hB).2
        rw [Finset.card_sdiff_of_subset hBA]
    _=if A\C=∅ then 1 else 0:=by
      exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x:=A\C))
    _=if C=A then 1 else 0:=by
      have he:(A\C=∅) ↔ C=A:=⟨fun h'=>Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.mp h'),fun e=>by subst C;simp⟩
      by_cases e:C=A
      · simp [e]
      · rw [if_neg (fun h=>e (he.mp h)),if_neg e]

/-- Math Workspace anchor: h-aa8b04337b8fc680。实际有限主子式行列式和系数恢复。 -/
theorem principal_powerset_invert (f:Finset ι→ℂ) (A:Finset ι) :
    (∑ B∈A.powerset,(-1:ℂ)^(A.card-B.card)*(∑ C∈B.powerset,f C))=f A := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t':=A.powerset) (s':=fun C=>Finset.Icc C A) (by
    intro B C
    simp only [Finset.mem_powerset,Finset.mem_Icc,Finset.le_eq_subset]
    constructor
    · rintro ⟨hBA,hCB⟩
      exact ⟨⟨hCB,hBA⟩,hCB.trans hBA⟩
    · rintro ⟨⟨hCB,hBA⟩,_⟩
      exact ⟨hBA,hCB⟩)]
  simp_rw [←Finset.sum_mul]
  calc
    _=∑ C∈A.powerset,(if C=A then 1 else 0)*f C:=by
      apply Finset.sum_congr rfl
      intro C hC
      rw [principal_interval_alt C A (Finset.mem_powerset.mp hC)]
    _=f A:=by
      simp_rw [ite_mul,one_mul,zero_mul]
      simp [Finset.sum_ite_eq']

/-- Math Workspace anchor: h-aa8b04337b8fc680。实际有限主子式行列式和系数恢复。 -/
theorem principal_minor_recovery [Fintype ι] (K:Matrix ι ι ℂ) (A:Finset ι) :
    principalMinor K A=∑ B∈A.powerset,(-1:ℂ)^(A.card-B.card)*principalDetPolynomial K (principalIndicator B) := by
  simp_rw [principal_det_indicator]
  exact (principal_powerset_invert (principalMinor K) A).symm

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
theorem principal_minor_empty [Fintype ι] (K:Matrix ι ι ℂ) : principalMinor K ∅=1 := by
  letI : Fintype {i:ι // i∈(∅:Finset ι)} := Subtype.fintype _
  unfold principalMinor
  exact Matrix.det_isEmpty

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
theorem principal_minor_singleton [Fintype ι] (K:Matrix ι ι ℂ) (i:ι) :
    principalMinor K {i}=K i i := by
  letI : Fintype {j:ι // j∈({i}:Finset ι)} := Subtype.fintype _
  letI : Subsingleton {j:ι // j∈({i}:Finset ι)} := ⟨fun a b=>Subtype.ext (by
    exact (Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  unfold principalMinor
  exact Matrix.det_eq_elem_of_subsingleton _ (⟨i,by simp⟩ : {j:ι // j∈({i}:Finset ι)})

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
def principalPairEquiv (i j:ι) (h:i≠j) : Fin 2 ≃ {k:ι//k∈({i,j}:Finset ι)} :=
  Equiv.ofBijective (fun k=>if k=0 then ⟨i,by simp⟩ else ⟨j,by simp⟩) (by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · rintro ⟨k,hk⟩
      rcases Finset.mem_insert.mp hk with hk|hk
      · subst k;exact ⟨0,by simp⟩
      · have hk':k=j:=Finset.mem_singleton.mp hk
        subst k;exact ⟨1,by simp⟩)

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
theorem principal_minor_pair [Fintype ι] (K:Matrix ι ι ℂ) (i j:ι) (h:i≠j) :
    principalMinor K {i,j}=K i i*K j j-K i j*K j i := by
  letI : Fintype {k:ι//k∈({i,j}:Finset ι)} := Subtype.fintype _
  let M:=Matrix.toSquareBlockProp K (fun k=>k∈({i,j}:Finset ι))
  let e:=principalPairEquiv i j h
  have hd:=Matrix.det_submatrix_equiv_self e M
  change (M.submatrix e e).det=principalMinor K {i,j} at hd
  rw [←hd,Matrix.det_fin_two]
  simp [M,e,principalPairEquiv,Matrix.toSquareBlockProp]

/-- Math Workspace anchor: h-97d36e73d057f388。实际有限主子式行列式和系数恢复。 -/
theorem principal_minor_pair_hermitian [Fintype ι] (K:Matrix ι ι ℂ) (hK:K.IsHermitian) (i j:ι) (h:i≠j) :
    principalMinor K {i,j}=K i i*K j j-(‖K i j‖^2:ℝ) := by
  rw [principal_minor_pair K i j h,←hK.apply j i]
  change K i i*K j j-K i j*(starRingEnd ℂ) (K i j)=_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Math Workspace anchor: h-aa8b04337b8fc680。实际有限主子式行列式和系数恢复。 -/
theorem principal_det_equal_iff_minors [Fintype ι] (K Q:Matrix ι ι ℂ) :
    (∀ t:ι→ℂ,principalDetPolynomial K t=principalDetPolynomial Q t) ↔
    (∀ A:Finset ι,principalMinor K A=principalMinor Q A) := by
  constructor
  · intro h A
    rw [principal_minor_recovery,principal_minor_recovery Q]
    simp_rw [h]
  · intro h t
    rw [principal_det_expand,principal_det_expand]
    simp_rw [h]

end MathLibrary.OpticalCoherence

import MathLibrary.OpticalCoherence.CactusCycleReversal
import Mathlib.GroupTheory.Perm.Cycle.Concrete

open Matrix Equiv Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Math Workspace anchor: h-6e6fb277dc3992b5。真实支撑图无弦及环乘积必要性。 -/
theorem perm_cycle_toList_support (c : Equiv.Perm ι) (hc : c.IsCycle)
    {i j : ι} (hi : i ∈ c.support) : j ∈ c.toList i ↔ j ∈ c.support := by
  rw [Equiv.Perm.mem_toList_iff]
  exact ⟨fun h => h.1.mem_support_iff.mp hi,
    fun hj => ⟨hc.sameCycle (Equiv.Perm.mem_support.mp hi) (Equiv.Perm.mem_support.mp hj),hi⟩⟩

/-- Math Workspace anchor: h-6e6fb277dc3992b5。真实支撑图无弦及环乘积必要性。 -/
theorem perm_cycle_toList_length (c : Equiv.Perm ι) (hc : c.IsCycle)
    {i : ι} (hi : i ∈ c.support) : (c.toList i).length = c.support.card := by
  rw [Equiv.Perm.length_toList,hc.cycleOf_eq (Equiv.Perm.mem_support.mp hi)]

/-- Math Workspace anchor: h-6e6fb277dc3992b5。真实支撑图无弦及环乘积必要性。 -/
theorem perm_cycle_toList_formPerm (c : Equiv.Perm ι) (hc : c.IsCycle)
    {i : ι} (hi : i ∈ c.support) : (c.toList i).formPerm = c := by
  rw [Equiv.Perm.formPerm_toList,hc.cycleOf_eq (Equiv.Perm.mem_support.mp hi)]

/-- Math Workspace anchor: h-6e6fb277dc3992b5。真实支撑图无弦及环乘积必要性。 -/
theorem perm_cycle_toList_succ (c : Equiv.Perm ι) (hc : c.IsCycle)
    {i : ι} (hi : i ∈ c.support) (n : ℕ)
    (hn : n+1 < (c.toList i).length) :
    c (c.toList i)[n] = (c.toList i)[n+1] := by
  calc
    _ = (c.toList i).formPerm (c.toList i)[n] := congrArg (fun σ : Equiv.Perm ι => σ (c.toList i)[n]) (perm_cycle_toList_formPerm c hc hi).symm
    _ = _ := List.formPerm_apply_lt_getElem _ (Equiv.Perm.nodup_toList c i) n hn

/-- Math Workspace anchor: h-6e6fb277dc3992b5。真实支撑图无弦及环乘积必要性。 -/
theorem supported_cycle_no_chord (K : Matrix ι ι ℂ) (hD : edgeDisjointCycleSystem K)
    (c : Equiv.Perm ι) (hc : supportedLongCycle K c)
    (i j : ι) (hi : i∈c.support) (hj : j∈c.support) (hij : i≠j) (he : K i j≠0) :
    cycleUsesEdge c i j := by
  by_contra! hno
  let l := c.toList i
  have hl : l.Nodup := Equiv.Perm.nodup_toList c i
  have hlen : l.length = c.support.card := perm_cycle_toList_length c hc.1 hi
  have hn3 : 3 ≤ l.length := hlen ▸ hc.2.1
  have hform : l.formPerm=c := perm_cycle_toList_formPerm c hc.1 hi
  have hl0 : l[0]'(by omega) = i := Equiv.Perm.toList_getElem_zero c i hi
  have hjl : j∈l := (perm_cycle_toList_support c hc.1 hi).mpr hj
  obtain ⟨k,hk,hkj⟩ := List.mem_iff_getElem.mp hjl
  have hk2 : 2 ≤ k := by
    by_contra! hn
    have hk01 : k=0 ∨ k=1 := by omega
    rcases hk01 with rfl|rfl
    · exact hij (hl0.symm.trans hkj)
    · have hs := perm_cycle_toList_succ c hc.1 hi 0 (by omega)
      change c l[0] = l[1] at hs
      rw [hl0,hkj] at hs
      exact hno (Or.inl ⟨hi,hs⟩)
  have hkLast : k+1 < l.length := by
    by_contra! hn
    have hlast : k+1=l.length := by omega
    have hh := List.formPerm_apply_getElem l hl k hk
    rw [hform,hkj] at hh
    have hmod : (k+1)%l.length=0 := by rw [hlast,Nat.mod_self]
    have hj0 : c j=i := by simpa only [hmod,hl0] using hh
    exact hno (Or.inr ⟨hj,hj0⟩)
  let t := l.take (k+1)
  let d := t.formPerm
  have htlen : t.length=k+1 := by rw [show t=l.take (k+1) from rfl,List.length_take,Nat.min_eq_left (by omega)]
  have ht : t.Nodup := hl.take
  have hds : d.support=t.toFinset := by
    apply List.support_formPerm_of_nodup _ ht
    intro x hx
    have h := congrArg List.length hx
    simp at h
    omega
  have hdcard : d.support.card=t.length := by rw [hds,List.toFinset_card_of_nodup ht]
  have hd : d.IsCycle := List.isCycle_formPerm ht (by omega)
  have htget (n : ℕ) (hn : n<t.length) :
      t[n] = l[n]'(by omega) := by simp [t]
  have hdnext (n : ℕ) (hn : n+1<t.length) :
      d t[n] = c t[n] := by
    rw [show d=t.formPerm from rfl,List.formPerm_apply_lt_getElem t ht n hn,
      htget n (by omega), htget (n+1) hn]
    have hs := perm_cycle_toList_succ c hc.1 hi n (by change n+1<l.length; omega)
    exact hs.symm
  have htzero : t[0]'(by omega) = i := by rw [htget 0 (by omega),hl0]
  have htk : t[k]'(by omega) = j := by rw [htget k (by omega),hkj]
  have hdvalid : supportedLongCycle K d := by
    refine ⟨hd,by omega,?_⟩
    intro x hx
    have hxt : x∈t := by simpa [hds] using hx
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hxt
    by_cases hn' : n+1<t.length
    · rw [hdnext n hn']
      apply hc.2.2
      apply (perm_cycle_toList_support c hc.1 hi).mp
      rw [htget n hn]
      exact List.getElem_mem _
    · have hnEq : n=k := by omega
      subst n
      rw [htk]
      have hwrap : d j=i := by
        have hh := List.formPerm_apply_getElem t ht k (by omega)
        rw [show t.formPerm=d from rfl,htk] at hh
        have hmod : (k+1)%t.length=0 := by rw [htlen,Nat.mod_self]
        simpa only [hmod,htzero] using hh
      rw [hwrap]
      exact he
  have hdclass : unorientedCycle c ≠ unorientedCycle d := by
    intro h
    have hh := (unoriented_cycle_eq_iff c d).mp h.symm
    rcases hh with heq|heq
    · rw [heq] at hdcard
      omega
    · rw [heq,Equiv.Perm.support_inv] at hdcard
      omega
  have hdi : i∈d.support := by rw [hds,List.mem_toFinset,←htzero];exact List.getElem_mem _
  have hdc : d i=c i := by
    have hh := hdnext 0 (by omega)
    rw [htzero] at hh
    exact hh
  exact (hD c d hc hdvalid hdclass i (c i) (Or.inl ⟨hi,rfl⟩)) (Or.inl ⟨hdi,hdc⟩)

/-- Math Workspace anchor: h-6e6fb277dc3992b5。真实支撑图无弦及环乘积必要性。 -/
theorem supported_cycle_induced_edges_iff (K : Matrix ι ι ℂ) (hK : K.IsHermitian)
    (hD : edgeDisjointCycleSystem K) (c : Equiv.Perm ι) (hc : supportedLongCycle K c)
    (i j : ι) (hi : i∈c.support) (hj : j∈c.support) :
    (coherenceSupportGraph K hK).Adj i j ↔ cycleUsesEdge c i j := by
  constructor
  · intro h
    exact supported_cycle_no_chord K hD c hc i j hi hj h.1 h.2
  · intro h
    refine ⟨cycle_uses_edge_ne c i j h,?_⟩
    rcases h with h|h
    · rw [← h.2,← hK.apply i (c i)]
      exact (map_ne_zero (starRingEnd ℂ)).mpr (hc.2.2 i h.1)
    · rw [← h.2]
      exact hc.2.2 j h.1

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem supported_cycle_within_same_unoriented (K : Matrix ι ι ℂ)
    (hD : edgeDisjointCycleSystem K) (c d : Equiv.Perm ι)
    (hc : supportedLongCycle K c) (hd : supportedLongCycle K d) (hle : d.support ⊆ c.support) :
    unorientedCycle d = unorientedCycle c := by
  by_contra! hn
  obtain ⟨i,hi⟩ := hd.1.nonempty_support
  have hj := d.apply_mem_support.mpr hi
  have he := supported_cycle_no_chord K hD c hc (d i) i (hle hj) (hle hi)
    (Equiv.Perm.mem_support.mp hi) (hd.2.2 i hi)
  exact (hD d c hd hc hn (d i) i (Or.inr ⟨hi,rfl⟩)) he

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem cycle_mean_eq_vanishing_or_swap (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian) (hnorm : ∀ i j, ‖K i j‖=‖Q i j‖)
    (c : Equiv.Perm ι) (hc : c.IsCycle) (hn : ¬supportedLongCycle K c) :
    meanCycleContribution K c = meanCycleContribution Q c := by
  have h2 := Equiv.Perm.two_le_card_support_of_ne_one hc.ne_one
  by_cases hm : 3 ≤ c.support.card
  · have h0 : ¬ ∀ i ∈ c.support, K (c i) i ≠ 0 := fun h => hn ⟨hc,hm,h⟩
    push Not at h0
    obtain ⟨i,hi,hz⟩ := h0
    have hzQ : Q (c i) i = 0 := norm_eq_zero.mp (by rw [← hnorm,hz,norm_zero])
    have hK0 : cycleMatrixProduct K c=0 := Finset.prod_eq_zero hi hz
    have hQ0 : cycleMatrixProduct Q c=0 := Finset.prod_eq_zero hi hzQ
    rw [meanCycleContribution,meanCycleContribution,cycle_long_pair_contribution K hK c hc hm,
      cycle_long_pair_contribution Q hQ c hc hm,hK0,hQ0]
  · have hc2 : c.support.card=2 := by omega
    obtain ⟨i,j,hij,rfl⟩ := Equiv.Perm.card_support_eq_two.mp hc2
    simp only [meanCycleContribution,Equiv.Perm.inv_def,Equiv.symm_swap]
    rw [cycle_swap_signed_contribution K hK i j hij,
      cycle_swap_signed_contribution Q hQ i j hij,hnorm]

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
def allMeanDetTerm (K : Matrix ι ι ℂ) (σ : Equiv.Perm ι) : ℂ :=
  (∏ i ∈ σ.supportᶜ, K i i) * ∏ d ∈ σ.cycleFactorsFinset, meanCycleContribution K d

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem all_mean_term_cycle_full (K : Matrix ι ι ℂ)
    (c : Equiv.Perm ι) (hc : c.IsCycle) (hfull : c.support=Finset.univ) :
    allMeanDetTerm K c = meanCycleContribution K c := by
  simp [allMeanDetTerm,hfull,hc.cycleFactorsFinset_eq_singleton]

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem all_mean_term_other_eq (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hdiag : ∀ i, K i i=Q i i) (hnorm : ∀ i j, ‖K i j‖=‖Q i j‖)
    (c : Equiv.Perm ι) (hfull : c.support=Finset.univ)
    (hu : ∀ d : Equiv.Perm ι, supportedLongCycle K d → unorientedCycle d=unorientedCycle c)
    (σ : Equiv.Perm ι) (h1 : σ≠c) (h2 : σ≠c⁻¹) :
    allMeanDetTerm K σ = allMeanDetTerm Q σ := by
  unfold allMeanDetTerm
  congr 1
  · exact Finset.prod_congr rfl fun i _=>hdiag i
  · apply Finset.prod_congr rfl
    intro d hd
    have hcycle := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hd
    apply cycle_mean_eq_vanishing_or_swap K Q hK hQ hnorm d hcycle.1
    intro h
    rcases (unoriented_cycle_eq_iff c d).mp (hu d h) with he|he
    · subst d
      apply h1
      ext x
      exact (hcycle.2 x (by simp [hfull])).symm
    · subst d
      apply h2
      ext x
      exact (hcycle.2 x (by simp [Equiv.Perm.support_inv,hfull])).symm

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem sole_full_supported_cycle_real_from_det (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hdiag : ∀ i, K i i=Q i i) (hnorm : ∀ i j, ‖K i j‖=‖Q i j‖)
    (hdet : K.det=Q.det)
    (c : Equiv.Perm ι) (hc : supportedLongCycle K c) (hfull : c.support=Finset.univ)
    (hu : ∀ d : Equiv.Perm ι, supportedLongCycle K d → unorientedCycle d=unorientedCycle c) :
    (cycleMatrixProduct K c).re = (cycleMatrixProduct Q c).re := by
  let S : Finset (Equiv.Perm ι) := {c,c⁻¹}
  have hsub : S ⊆ Finset.univ := Finset.subset_univ _
  have hsK : K.det = ∑ σ : Equiv.Perm ι, allMeanDetTerm K σ := cycle_mean_det_formula K
  have hsQ : Q.det = ∑ σ : Equiv.Perm ι, allMeanDetTerm Q σ := cycle_mean_det_formula Q
  have hrest : (∑ σ ∈ Finset.univ \ S, allMeanDetTerm K σ) =
      ∑ σ ∈ Finset.univ \ S, allMeanDetTerm Q σ := by
    apply Finset.sum_congr rfl
    intro σ hσ
    have hn := (Finset.mem_sdiff.mp hσ).2
    simp [S] at hn
    exact all_mean_term_other_eq K Q hK hQ hdiag hnorm c hfull hu σ hn.1 hn.2
  have ha := Finset.sum_sdiff (f:=allMeanDetTerm K) hsub
  have hb := Finset.sum_sdiff (f:=allMeanDetTerm Q) hsub
  rw [← hsK] at ha
  rw [← hsQ] at hb
  have hp : (∑ σ ∈ S, allMeanDetTerm K σ) = ∑ σ ∈ S, allMeanDetTerm Q σ := by
    rw [hrest,hdet] at ha
    exact add_left_cancel (ha.trans hb.symm)
  have hdistinct := cycle_long_distinct_inverse c hc.1 hc.2.1
  have hfullInv : c⁻¹.support=Finset.univ := by rw [Equiv.Perm.support_inv,hfull]
  rw [show S={c,c⁻¹} from rfl,Finset.sum_insert (by simpa using Ne.symm hdistinct),
    Finset.sum_singleton,Finset.sum_insert (by simpa using Ne.symm hdistinct),Finset.sum_singleton,
    all_mean_term_cycle_full K c hc.1 hfull,all_mean_term_cycle_full Q c hc.1 hfull,
    all_mean_term_cycle_full K c⁻¹ hc.1.inv hfullInv,
    all_mean_term_cycle_full Q c⁻¹ hc.1.inv hfullInv,mean_cycle_inv,mean_cycle_inv] at hp
  have he : meanCycleContribution K c = meanCycleContribution Q c := by linear_combination hp/2
  rw [meanCycleContribution,meanCycleContribution,cycle_long_pair_contribution K hK c hc.1 hc.2.1,
    cycle_long_pair_contribution Q hQ c hc.1 hc.2.1] at he
  have hfactor : (-1:ℂ)^(c.support.card-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hval : (2:ℂ)*((cycleMatrixProduct K c).re:ℂ) =
      (2:ℂ)*((cycleMatrixProduct Q c).re:ℂ) := by
    apply mul_left_cancel₀ hfactor
    linear_combination 2*he
  exact Complex.ofReal_inj.mp (mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) hval)

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem supported_cycle_real_from_principal_minors (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian) (hD : edgeDisjointCycleSystem K)
    (hminor : ∀ A : Finset ι, principalMinor K A=principalMinor Q A)
    (c : Equiv.Perm ι) (hc : supportedLongCycle K c) :
    (cycleMatrixProduct K c).re = (cycleMatrixProduct Q c).re := by
  obtain ⟨hdiag,hedge⟩ := hermitian_equal_minors_entries K Q hK hQ hminor
  have hnorm : ∀ i j, ‖K i j‖=‖Q i j‖ := by
    intro i j
    by_cases h : i=j
    · subst j;rw [hdiag]
    · exact hedge i j h
  let A := c.support
  letI : Fintype {i : ι // i∈A} := Subtype.fintype _
  let M := Matrix.toSquareBlockProp K (fun i => i∈A)
  let N := Matrix.toSquareBlockProp Q (fun i => i∈A)
  let r : Equiv.Perm {i : ι // i∈A} := c.subtypePermOfSupport
  have hrExt : Equiv.Perm.ofSubtype r = c := by
    exact Equiv.Perm.ofSubtype_subtypePerm (fun i=>c.apply_mem_support) (fun i h=>Equiv.Perm.mem_support.mpr h)
  have hrFull : r.support=Finset.univ := by
    ext i
    simp only [Finset.mem_univ,iff_true,Equiv.Perm.mem_support]
    intro he
    apply Equiv.Perm.mem_support.mp i.prop
    exact congrArg Subtype.val he
  have hcOn : c.IsCycleOn (A:Set ι) := by
    convert hc.1.isCycleOn using 1
    ext i
    exact Equiv.Perm.mem_support
  have hNon : (A:Set ι).Nontrivial := by
    obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (by exact lt_of_lt_of_le (by decide : 1<3) hc.2.1)
    exact ⟨i,hi,j,hj,hne⟩
  have hrCycle : r.IsCycle := hcOn.isCycle_subtypePerm hNon
  have hcard : r.support.card=c.support.card := by
    have h := congrArg Finset.card (Equiv.Perm.support_ofSubtype r)
    rw [hrExt,Finset.card_map] at h
    exact h.symm
  have hrSupported : supportedLongCycle M r := by
    refine ⟨hrCycle,hcard.symm ▸ hc.2.1,?_⟩
    intro i hi
    exact hc.2.2 i.val i.prop
  have hM : M.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact hK.apply i.val j.val
  have hN : N.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    exact hQ.apply i.val j.val
  have hu : ∀ d : Equiv.Perm {i : ι // i∈A}, supportedLongCycle M d →
      unorientedCycle d=unorientedCycle r := by
    intro d hd
    let e : Equiv.Perm ι := Equiv.Perm.ofSubtype d
    have heCycle : e.IsCycle := Equiv.Perm.IsCycle.extendDomain (Equiv.refl _) hd.1
    have hecard : e.support.card=d.support.card := by simp [e,Equiv.Perm.support_ofSubtype]
    have heSupport : supportedLongCycle K e := by
      refine ⟨heCycle,hecard.symm ▸ hd.2.1,?_⟩
      intro i hi
      obtain ⟨ha,hdi⟩ := (Equiv.Perm.mem_support_ofSubtype i d).mp hi
      rw [show e i=(d ⟨i,ha⟩).val from Equiv.Perm.ofSubtype_apply_of_mem d ha]
      exact hd.2.2 ⟨i,ha⟩ hdi
    have hle : e.support ⊆ c.support := by
      intro i hi
      obtain ⟨ha,_⟩ := (Equiv.Perm.mem_support_ofSubtype i d).mp hi
      exact ha
    have he := supported_cycle_within_same_unoriented K hD c e hc heSupport hle
    apply (unoriented_cycle_eq_iff r d).mpr
    rcases (unoriented_cycle_eq_iff c e).mp he with heq|heq
    · left
      apply Equiv.Perm.ofSubtype_injective
      rw [hrExt]
      exact heq
    · right
      apply Equiv.Perm.ofSubtype_injective
      rw [map_inv,hrExt]
      exact heq
  have hdet : M.det=N.det := hminor A
  have hreal := sole_full_supported_cycle_real_from_det M N hM hN
    (fun i=>hdiag i.val) (fun i j=>hnorm i.val j.val) hdet r hrSupported hrFull hu
  change (cycleMatrixProduct (Matrix.toSquareBlockProp K (fun i => i∈A)) r).re =
    (cycleMatrixProduct (Matrix.toSquareBlockProp Q (fun i => i∈A)) r).re at hreal
  rw [cycle_matrix_product_subtype K A r,cycle_matrix_product_subtype Q A r,hrExt] at hreal
  exact hreal

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem cycle_matrix_product_norm_eq (K Q : Matrix ι ι ℂ)
    (hn : ∀ i j, ‖K i j‖=‖Q i j‖) (c : Equiv.Perm ι) :
    ‖cycleMatrixProduct K c‖=‖cycleMatrixProduct Q c‖ := by
  simp_rw [cycleMatrixProduct,norm_prod,hn]

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem complex_eq_or_eq_conj_of_norm_re {z w : ℂ} (hn : ‖z‖=‖w‖)
    (hr : z.re=w.re) : w=z ∨ w=conj z := by
  have hs : Complex.normSq z=Complex.normSq w := by rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hn]
  rw [Complex.normSq_apply,Complex.normSq_apply,hr] at hs
  have hp : (w.im-z.im)*(w.im+z.im)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with he|he
  · left
    apply Complex.ext
    · exact hr.symm
    · linarith
  · right
    apply Complex.ext
    · simpa [Complex.conj_re] using hr.symm
    · simp [Complex.conj_im]
      linarith

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem supported_cycle_conjugate_alternative_of_principal_minors (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian) (hD : edgeDisjointCycleSystem K)
    (hminor : ∀ A : Finset ι, principalMinor K A=principalMinor Q A)
    (c : Equiv.Perm ι) (hc : supportedLongCycle K c) :
    cycleMatrixProduct Q c=cycleMatrixProduct K c ∨
      cycleMatrixProduct Q c=conj (cycleMatrixProduct K c) := by
  obtain ⟨hdiag,hedge⟩ := hermitian_equal_minors_entries K Q hK hQ hminor
  have hn : ∀ i j, ‖K i j‖=‖Q i j‖ := by
    intro i j
    by_cases h : i=j
    · subst j; rw [hdiag]
    · exact hedge i j h
  exact complex_eq_or_eq_conj_of_norm_re (cycle_matrix_product_norm_eq K Q hn c)
    (supported_cycle_real_from_principal_minors K Q hK hQ hD hminor c hc)

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem hermitian_support_graph_eq_of_equal_principal_minors (K Q : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (hQ : Q.IsHermitian)
    (hm : ∀ A : Finset ι, principalMinor K A=principalMinor Q A) :
    coherenceSupportGraph K hK = coherenceSupportGraph Q hQ := by
  have he := (hermitian_equal_minors_entries K Q hK hQ hm).2
  ext i j
  change (i≠j ∧ K i j≠0) ↔ (i≠j ∧ Q i j≠0)
  by_cases hij : i=j
  · simp [hij]
  · constructor <;> rintro ⟨h,hz⟩ <;> refine ⟨h,?_⟩
    · exact norm_ne_zero_iff.mp (by rw [← he i j hij]; exact norm_ne_zero_iff.mpr hz)
    · exact norm_ne_zero_iff.mp (by rw [he i j hij]; exact norm_ne_zero_iff.mpr hz)

/-- Math Workspace anchor: h-5caec1f6116b23f2。真实支撑图无弦及环乘积必要性。 -/
theorem cactus_actual_law_necessary_cycle_invariants {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Ω → EuclideanSpace ℂ ι) (B : Ω' → EuclideanSpace ℂ ι)
    (hA : ProperHilbertGaussian μ A) (hB : ProperHilbertGaussian ν B)
    (hD : edgeDisjointCycleSystem (finiteRowCovariance μ A))
    (hl : finiteIntensityLaw μ A=finiteIntensityLaw ν B) :
    (∀ i, finiteRowCovariance μ A i i=finiteRowCovariance ν B i i) ∧
    (∀ i j, i≠j→ ‖finiteRowCovariance μ A i j‖=‖finiteRowCovariance ν B i j‖) ∧
    coherenceSupportGraph (finiteRowCovariance μ A) (finite_row_cov_psd A hA.memLp).isHermitian =
      coherenceSupportGraph (finiteRowCovariance ν B) (finite_row_cov_psd B hB.memLp).isHermitian ∧
    ∀ c : Equiv.Perm ι, supportedLongCycle (finiteRowCovariance μ A) c →
      (cycleMatrixProduct (finiteRowCovariance μ A) c).re =
        (cycleMatrixProduct (finiteRowCovariance ν B) c).re ∧
      (cycleMatrixProduct (finiteRowCovariance ν B) c=cycleMatrixProduct (finiteRowCovariance μ A) c ∨
        cycleMatrixProduct (finiteRowCovariance ν B) c=conj (cycleMatrixProduct (finiteRowCovariance μ A) c)) := by
  let K := finiteRowCovariance μ A
  let Q := finiteRowCovariance ν B
  have hK : K.IsHermitian := (finite_row_cov_psd A hA.memLp).isHermitian
  have hQ : Q.IsHermitian := (finite_row_cov_psd B hB.memLp).isHermitian
  have hm := (finite_joint_gaussian_law_iff_minors A B hA hB).mp hl
  obtain ⟨hd,he⟩ := hermitian_equal_minors_entries K Q hK hQ hm
  refine ⟨hd,he,hermitian_support_graph_eq_of_equal_principal_minors K Q hK hQ hm,?_⟩
  intro c hc
  exact ⟨supported_cycle_real_from_principal_minors K Q hK hQ hD hm c hc,
    supported_cycle_conjugate_alternative_of_principal_minors K Q hK hQ hD hm c hc⟩

end MathLibrary.OpticalCoherence

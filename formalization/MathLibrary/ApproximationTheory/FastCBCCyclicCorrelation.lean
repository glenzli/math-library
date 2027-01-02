import MathLibrary.ApproximationTheory.FastCBCDirectCost
import Mathlib.FieldTheory.Finite.Basic

namespace MathLibrary.ApproximationTheory.FastCBCCyclicCorrelation
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.WeightedRankOneLatticeDecomposition
open MathLibrary.ApproximationTheory.FastCBCPeriodicKernel
open MathLibrary.ApproximationTheory.FastCBCKernelIncrement
open MathLibrary.ApproximationTheory.FastCBCDirectCost
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_prime_cyclic {p : ℕ} (hp : p.Prime) :
    IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ=p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card,ZMod.card_units]

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_generator_exists {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod p)ˣ,orderOf g=p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hc,hcard⟩ := l_cbc_prime_cyclic hp
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  exact ⟨g,hg.trans hcard⟩

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
def lCBCResidue {p : ℕ} (g : (ZMod p)ˣ) (a : ℕ) : ℕ :=
  ((g^a : (ZMod p)ˣ):ZMod p).val

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_residue_bounds {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (a : ℕ) :
    (0 < lCBCResidue g a) ∧ (lCBCResidue g a < p) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  unfold lCBCResidue
  exact ⟨ZMod.val_pos.mpr (Units.ne_zero _),ZMod.val_lt _⟩

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_residue_powmod {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (a : ℕ) :
    lCBCResidue g a=((g:ZMod p).val^a)%p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  simp only [lCBCResidue,Units.val_pow_eq_pow_val]
  calc
    _ = ((((g:ZMod p).val:ZMod p)^a)).val :=
      congrArg (fun x : ZMod p=>(x^a).val) (ZMod.natCast_zmod_val (g:ZMod p)).symm
    _ = _ := by rw [←Nat.cast_pow,ZMod.val_natCast]

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_residue_mulmod {p : ℕ} (g : (ZMod p)ˣ) (hg : orderOf g=p-1) (a b : ℕ) :
    (lCBCResidue g a*lCBCResidue g b)%p=lCBCResidue g ((a+b)%(p-1)) := by
  have hpow : g^((a+b)%(p-1))=g^a*g^b := by
    rw [←hg,pow_mod_orderOf,pow_add]
  unfold lCBCResidue
  rw [hpow,Units.val_mul,ZMod.val_mul]

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
def lCBCResidueIndex {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (a : Fin (p-1)) :
    Fin (p-1) :=
  ⟨lCBCResidue g a.val-1,by have h := l_cbc_residue_bounds hp g a.val; omega⟩

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_residue_index_val {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (a : Fin (p-1)) :
    (lCBCResidueIndex hp g a).val+1=lCBCResidue g a.val := by
  have h := (l_cbc_residue_bounds hp g a.val).1
  change lCBCResidue g a.val-1+1=lCBCResidue g a.val
  omega

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_residue_injective {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g=p-1) :
    Function.Injective (lCBCResidueIndex hp g) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro a b h
  have hres : lCBCResidue g a.val=lCBCResidue g b.val := by
    rw [←l_cbc_residue_index_val hp g a,←l_cbc_residue_index_val hp g b,h]
  have hu : g^a.val=g^b.val :=
    Units.val_injective ((ZMod.val_injective p) hres)
  have ha : a.val∈Set.Iio (orderOf g) := by
    change a.val<orderOf g
    rw [hg]
    exact a.isLt
  have hb : b.val∈Set.Iio (orderOf g) := by
    change b.val<orderOf g
    rw [hg]
    exact b.isLt
  exact Fin.ext (pow_injOn_Iio_orderOf ha hb hu)

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
def lCBCResiduePerm {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g=p-1) :
    Fin (p-1) ≃ Fin (p-1) :=
  Equiv.ofBijective (lCBCResidueIndex hp g)
    ⟨l_cbc_residue_injective hp g hg,Finite.surjective_of_injective (l_cbc_residue_injective hp g hg)⟩

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_residue_perm_val {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g=p-1)
    (a : Fin (p-1)) :
    (lCBCResiduePerm hp g hg a).val+1=lCBCResidue g a.val :=
  l_cbc_residue_index_val hp g a

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_residue_numbering {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g=p-1)
    (ℓ : ℕ) (hℓ0 : 0<ℓ) (hℓp : ℓ<p) :
    ∃! a : Fin (p-1),lCBCResidue g a.val=ℓ := by
  let t : Fin (p-1) := ⟨ℓ-1,by omega⟩
  obtain ⟨a,ha⟩ := (lCBCResiduePerm hp g hg).surjective t
  have hares : lCBCResidue g a.val=ℓ := by
    rw [←l_cbc_residue_perm_val hp g hg a,ha]
    change ℓ-1+1=ℓ
    omega
  refine ⟨a,hares,?_⟩
  intro b hb
  apply l_cbc_residue_injective hp g hg
  apply Fin.ext
  change lCBCResidue g b.val-1=lCBCResidue g a.val-1
  rw [hb,hares]

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_residue_sum {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g=p-1)
    (F : ℕ → ℝ) :
    (∑ ℓ∈Finset.range p,F ℓ)=F 0+(∑ a : Fin (p-1),F (lCBCResidue g a.val)) := by
  have hp1 : 1≤p := hp.pos
  calc
    _ = ∑ ℓ∈Finset.range ((p-1)+1),F ℓ := by rw [Nat.sub_add_cancel hp1]
    _ = (∑ ℓ∈Finset.range (p-1),F (ℓ+1))+F 0 := Finset.sum_range_succ' F (p-1)
    _ = F 0+(∑ a : Fin (p-1),F (a.val+1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun ℓ : ℕ=>F (ℓ+1)) (p-1),add_comm]
    _ = _ := by
      congr 1
      symm
      exact Fintype.sum_equiv (lCBCResiduePerm hp g hg) _ _
        (fun a=>by rw [l_cbc_residue_perm_val hp g hg a])

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
def lCBCCyclicV {p : ℕ} (g : (ZMod p)ˣ) (v : ℕ → ℝ) (a : ℕ) : ℝ :=
  v (lCBCResidue g a)

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
def lCBCCyclicU {p : ℕ} (g : (ZMod p)ˣ) (φ : ℕ → ℝ) (a : ℕ) : ℝ :=
  φ (lCBCResidue g a)-1

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
def lCBCCyclicCorr (L : ℕ) (V U : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ a∈Finset.range L,V a*U ((a+b)%L)

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_direct_sum_correlation {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ)
    (hg : orderOf g=p-1) (v φ : ℕ → ℝ) (b : ℕ) :
    (∑ ℓ∈Finset.range p,v ℓ*(φ ((ℓ*lCBCResidue g b)%p)-1))=
      v 0*(φ 0-1)+lCBCCyclicCorr (p-1) (lCBCCyclicV g v) (lCBCCyclicU g φ) b := by
  rw [l_cbc_residue_sum hp g hg (fun ℓ=>v ℓ*(φ ((ℓ*lCBCResidue g b)%p)-1))]
  simp only [zero_mul,Nat.zero_mod]
  unfold lCBCCyclicCorr
  rw [←Fin.sum_univ_eq_sum_range
    (fun a : ℕ=>lCBCCyclicV g v a*lCBCCyclicU g φ ((a+b)%(p-1))) (p-1)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [l_cbc_residue_mulmod g hg]
  rfl

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_native_correlation {d p : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hw : ∀ i,0<γ i) (hp : p.Prime)
    (u : lFrequency d) (g : (ZMod p)ˣ) (hg : orderOf g=p-1) (b : ℕ) :
    (p:ℝ)*lCBCDelta s γ p u (lCBCResidue g b:ℤ)=
      lCBCPrefixArray (Fin.init s) (Fin.init γ) p u 0*
        (lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) 0-1)+
      lCBCCyclicCorr (p-1)
        (lCBCCyclicV g (lCBCPrefixArray (Fin.init s) (Fin.init γ) p u))
        (lCBCCyclicU g (fun j=>lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((j:ℝ)/(p:ℝ)))) b := by
  let v := lCBCPrefixArray (Fin.init s) (Fin.init γ) p u
  let φ := fun j : ℕ=>lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) ((j:ℝ)/(p:ℝ))
  have h := l_cbc_direct_candidate_native hs hw hp.pos u (lCBCResidue g b)
  change (lCBCDirectCandidate p v φ (1/(p:ℝ)) (lCBCResidue g b)).1=
    lCBCDelta s γ p u (lCBCResidue g b:ℤ) at h
  rw [←h,l_cbc_direct_candidate_value_cost]
  change (p:ℝ)*((1/(p:ℝ))*(∑ ℓ∈Finset.range p,v ℓ*(φ ((ℓ*lCBCResidue g b)%p)-1)))=_
  have hpR : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  have hcancel : (p:ℝ)*(1/(p:ℝ))=1 := by field_simp [hpR]
  rw [←mul_assoc,hcancel,one_mul,l_cbc_direct_sum_correlation hp g hg v φ b]
  simp [v,φ]

/-- Math Workspace anchor: h-f649c2f7a47dfe7e -/
theorem l_cbc_native_correlation_expanded {d p : ℕ} {s γ : Fin (d+1) → ℝ}
    (hs : ∀ i,1/2<s i) (hw : ∀ i,0<γ i) (hp : p.Prime)
    (u : lFrequency d) (g : (ZMod p)ˣ) (hg : orderOf g=p-1) (b : ℕ) :
    (p:ℝ)*lCBCDelta s γ p u (lCBCResidue g b:ℤ)=
      lCBCPrefixArray (Fin.init s) (Fin.init γ) p u 0*
        (lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d)) 0-1)+
      (∑ a∈Finset.range (p-1),
        lCBCPrefixArray (Fin.init s) (Fin.init γ) p u (lCBCResidue g a)*
          (lCBCKernelCos (s (Fin.last d)) (γ (Fin.last d))
            ((lCBCResidue g ((a+b)%(p-1)):ℝ)/(p:ℝ))-1)) :=
  l_cbc_native_correlation hs hw hp u g hg b

end
end MathLibrary.ApproximationTheory.FastCBCCyclicCorrelation

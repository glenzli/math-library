import MathLibrary.AnalyticCombinatorics.SuccessiveCycleDeletion
import MathLibrary.AnalyticCombinatorics.FullCycleType

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A singleton orbit is exactly an actual fixed point. Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_length_one_iff (σ : Perm α) (a : α) :
    readCycleLength σ a=1 ↔ σ a=a := by
  constructor
  · intro h
    obtain ⟨b,hb⟩:=Finset.card_eq_one.mp h
    have ha:=readCycleSet_self σ a
    have ha' : σ a∈readCycleSet σ a := (readCycleSet_invariant σ a a).mpr ha
    rw [hb,mem_singleton] at ha ha'
    exact ha'.trans ha.symm
  · intro h
    have he : readCycleSet σ a={a} := by
      ext x
      rw [readCycleSet_mem,mem_singleton]
      constructor
      · intro hx
        exact (hx.eq_of_left h).symm
      · intro hx
        rw [hx]
    rw [readCycleLength,he,card_singleton]

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_orbit_eq_support (σ : Perm α) (a : α) (h : σ a≠a) :
    readCycleSet σ a=(σ.cycleOf a).support := by
  ext b
  rw [readCycleSet_mem,Perm.mem_support_cycleOf_iff' h]

/-- All genuine nontrivial cycles of precisely the specified length. Math Workspace anchor: h-d67969432db1985b -/
abbrev ActualLengthCycles (σ : Perm α) (l : ℕ) :=
  {c : σ.cycleFactorsFinset // (c.val.support).card=l}

/-- All genuine labels of a nontrivial specified orbit-length, in bijection
with a choice of the actual cycle and one of its support labels. Math Workspace anchor: h-d67969432db1985b -/
def sizeBiased_longLabelEquiv (σ : Perm α) (l : ℕ) (hl : 2≤l) :
    {a : α // readCycleLength σ a=l} ≃
      Σ c : ActualLengthCycles σ l, (c.val.val.support : Type) where
  toFun a:=by
    have ha : σ a.val≠a.val := fun hf=>by
      have hh := (sizeBiased_length_one_iff σ a.val).mpr hf
      omega
    have hc : σ.cycleOf a.val∈σ.cycleFactorsFinset :=
      Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr ha)
    have hc' : (σ.cycleOf a.val).support.card=l := by
      rw [←sizeBiased_orbit_eq_support σ a.val ha]
      exact a.prop
    exact ⟨⟨⟨σ.cycleOf a.val,hc⟩,hc'⟩,⟨a.val,(Perm.mem_support_cycleOf_iff' ha).mpr
      (Perm.SameCycle.refl σ a.val)⟩⟩
  invFun d:=by
    have ha : σ d.2.val≠d.2.val := Perm.mem_support.mp
      (Perm.mem_cycleFactorsFinset_support_le d.1.val.prop d.2.prop)
    have hc : d.1.val.val=σ.cycleOf d.2.val :=
      (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ d.1.val.prop _).mpr d.2.prop
    refine ⟨d.2.val,?_⟩
    rw [readCycleLength,sizeBiased_orbit_eq_support σ d.2.val ha,←hc]
    exact d.1.prop
  left_inv a:=by apply Subtype.ext; rfl
  right_inv d:=by
    obtain ⟨c,x⟩:=d
    have hc : c.val.val=σ.cycleOf x.val :=
      (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.val.prop _).mpr x.prop
    apply Sigma.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact hc.symm
    · apply (Subtype.heq_iff_coe_eq (fun y=>?_)).mpr
      · rfl
      · change y∈(σ.cycleOf x.val).support ↔ y∈c.val.val.support
        rw [←hc]

/-- Exactly l times the number of actual length-l cycles are labels in
length-l orbits, including genuine singleton cycles. Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_actualLabel_card (σ : Perm α) (l : ℕ) :
    Fintype.card {a : α // readCycleLength σ a=l}=l*(fullCycleType σ).count l := by
  by_cases h0 : l=0
  · subst l
    letI : IsEmpty {a : α // readCycleLength σ a=0} :=
      ⟨fun a=>Nat.ne_of_gt (readCycleLength_pos σ a.val) a.prop⟩
    simp
  by_cases h1 : l=1
  · subst l
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (sizeBiased_length_one_iff σ)),
      one_mul,fullCycleType_fixedPoints]
    rfl
  have hl : 2≤l := by omega
  rw [Fintype.card_congr (sizeBiased_longLabelEquiv σ l hl),Fintype.card_sigma]
  simp only [Fintype.card_coe]
  have h : ∀ c : ActualLengthCycles σ l, (c.val.val.support).card=l := fun c=>c.prop
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←Perm.CycleType.count_def,fullCycleType_nontrivial_count σ l hl,mul_comm]
  rfl

/-- The actual orbit is transported by any relabeling permutation. Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_orbit_conj (σ g : Perm α) (a : α) :
    readCycleSet (g*σ*g⁻¹) (g a)=(readCycleSet σ a).map g.toEmbedding := by
  ext b
  rw [readCycleSet_mem,mem_map,Perm.sameCycle_conj]
  change σ.SameCycle (g.symm (g a)) (g.symm b) ↔ _
  rw [g.symm_apply_apply]
  simp only [readCycleSet_mem,Equiv.toEmbedding_apply]
  constructor
  · intro h
    exact ⟨g.symm b,h,g.apply_symm_apply b⟩
  · rintro ⟨x,h,hx⟩
    rw [←hx]
    simpa using h

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_length_conj (σ g : Perm α) (a : α) :
    readCycleLength (g*σ*g⁻¹) (g a)=readCycleLength σ a := by
  rw [readCycleLength,sizeBiased_orbit_conj,card_map]
  rfl

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_fullType_conj (σ g : Perm α) :
    fullCycleType (g*σ*g⁻¹)=fullCycleType σ := by
  simp only [fullCycleType_decomposition,Perm.cycleType_conj]

/-- Actual finite uniform conditioning space at the specified full cycle type.
Its nonemptiness is precisely the feasibility of the conditioning event. Math Workspace anchor: h-d67969432db1985b -/
abbrev GivenFullCycleType (α : Type) [Fintype α] [DecidableEq α] (t : Multiset ℕ) :=
  {σ : Perm α // fullCycleType σ=t}

/-- Math Workspace anchor: h-d67969432db1985b -/
abbrev GivenFullTypeLength (t : Multiset ℕ) (a : α) (l : ℕ) :=
  {σ : GivenFullCycleType α t // readCycleLength σ.val a=l}

/-- Relabeling is a true bijection of the lengths' event fibers in the
fixed cycle type, so the label counts are all equal. Math Workspace anchor: h-d67969432db1985b -/
def sizeBiased_relabelEquiv (t : Multiset ℕ) (a b : α) (l : ℕ) :
    GivenFullTypeLength t a l ≃ GivenFullTypeLength t b l := by
  let g : Perm α := Equiv.swap a b
  have hab : g a=b := Equiv.swap_apply_left _ _
  have hba : g⁻¹ b=a := by rw [←hab]; simp
  refine {
    toFun:=fun σ=>⟨⟨g*σ.val.val*g⁻¹,(sizeBiased_fullType_conj σ.val.val g).trans σ.val.prop⟩,?_⟩
    invFun:=fun σ=>⟨⟨g⁻¹*σ.val.val*(g⁻¹)⁻¹,(sizeBiased_fullType_conj σ.val.val g⁻¹).trans σ.val.prop⟩,?_⟩
    left_inv:=?_
    right_inv:=?_ }
  · rw [←hab,sizeBiased_length_conj]
    exact σ.prop
  · rw [←hba,sizeBiased_length_conj]
    exact σ.prop
  · intro σ
    apply Subtype.ext
    apply Subtype.ext
    change g⁻¹*(g*σ.val.val*g⁻¹)*(g⁻¹)⁻¹=σ.val.val
    group
  · intro σ
    apply Subtype.ext
    apply Subtype.ext
    change g*(g⁻¹*σ.val.val*(g⁻¹)⁻¹)*g⁻¹=σ.val.val
    group

/-- Actual incidence pairs can be counted in two orders, without assuming
uniformity over cycle factors. Math Workspace anchor: h-d67969432db1985b -/
def sizeBiased_pairEquiv (t : Multiset ℕ) (l : ℕ) :
    (Σ a : α, GivenFullTypeLength t a l) ≃
      Σ σ : GivenFullCycleType α t, {a : α // readCycleLength σ.val a=l} where
  toFun d:=⟨d.2.val,⟨d.1,d.2.prop⟩⟩
  invFun d:=⟨d.2.val,⟨d.1,d.2.prop⟩⟩
  left_inv:=by rintro ⟨a,σ⟩; rfl
  right_inv:=by rintro ⟨σ,a⟩; rfl

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_double_count (t : Multiset ℕ) (a : α) (l : ℕ) :
    Fintype.card α * Fintype.card (GivenFullTypeLength t a l)=
      Fintype.card (GivenFullCycleType α t)*(l*t.count l) := by
  calc
    _ = Fintype.card (Σ b : α, GivenFullTypeLength t b l) := by
      rw [Fintype.card_sigma]
      have he : ∀ b : α,Fintype.card (GivenFullTypeLength t b l)=
          Fintype.card (GivenFullTypeLength t a l) := fun b=>Fintype.card_congr
            (sizeBiased_relabelEquiv t b a l)
      simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rfl
    _ = Fintype.card (Σ σ : GivenFullCycleType α t, {b : α // readCycleLength σ.val b=l}) :=
      Fintype.card_congr (sizeBiased_pairEquiv t l)
    _ = _ := by
      rw [Fintype.card_sigma]
      have he : ∀ σ : GivenFullCycleType α t,
          Fintype.card {b : α // readCycleLength σ.val b=l}=l*t.count l := fun σ=>by
        rw [sizeBiased_actualLabel_card,σ.prop]
      simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rfl

/-- The actual fixed-type conditional law in the true finite uniform
permutation space is the label-size-biased cycle length law. Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_givenType_probability (t : Multiset ℕ) [Nonempty (GivenFullCycleType α t)]
    (a : α) (l : ℕ) :
    deletionUniformEvent (fun σ : Perm α=>fullCycleType σ=t ∧ readCycleLength σ a=l)/
      deletionUniformEvent (fun σ : Perm α=>fullCycleType σ=t)=
      (l:ℝ)*(t.count l)/(Fintype.card α:ℝ) := by
  rw [deletionUniformConditional_eq_fiber,deletionUniformEvent_card]
  change (Fintype.card (GivenFullTypeLength t a l):ℝ)/(Fintype.card (GivenFullCycleType α t):ℝ)=_
  have ha : (Fintype.card α:ℝ)≠0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩ : 0<Fintype.card α).ne'
  have ht : (Fintype.card (GivenFullCycleType α t):ℝ)≠0 := by
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card (GivenFullCycleType α t)).ne'
  have h := congrArg (fun n : ℕ=>(n:ℝ)) (sizeBiased_double_count t a l)
  push_cast at h
  apply (div_eq_div_iff ht ha).mpr
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

/-- Genuine individual cycles: the real fixed labels (singleton cycles)
and Mathlib's actual nontrivial cycle factors. Math Workspace anchor: h-d67969432db1985b -/
abbrev ActualCycles (σ : Perm α) := Function.fixedPoints σ ⊕ σ.cycleFactorsFinset

/-- Math Workspace anchor: h-d67969432db1985b -/
def actualCycleLength (σ : Perm α) : ActualCycles σ→ℕ
  | .inl _=>1
  | .inr c=>c.val.support.card

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem actualCycleLength_card (σ : Perm α) (l : ℕ) :
    Fintype.card {c : ActualCycles σ // actualCycleLength σ c=l}=(fullCycleType σ).count l := by
  rw [Fintype.card_congr (Equiv.subtypeSum (p:=fun c : ActualCycles σ=>actualCycleLength σ c=l)),
    Fintype.card_sum]
  change Fintype.card {x : Function.fixedPoints σ // 1=l}+
    Fintype.card (ActualLengthCycles σ l)=_
  by_cases h1 : l=1
  · subst l
    letI : IsEmpty (ActualLengthCycles σ 1) := ⟨fun c=>by
      have h := (Perm.mem_cycleFactorsFinset_iff.mp c.val.prop).1.two_le_card_support
      have hc := c.prop
      omega⟩
    rw [show Fintype.card (ActualLengthCycles σ 1)=0 by exact Fintype.card_eq_zero,add_zero,fullCycleType_fixedPoints]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _=>rfl))
  letI : IsEmpty {x : Function.fixedPoints σ // 1=l} := ⟨fun x=>h1 x.prop.symm⟩
  rw [Fintype.card_eq_zero,zero_add,←Perm.CycleType.count_def]
  by_cases h0 : l=0
  · subst l
    have hA : 0∉fullCycleType σ := fun h=>Nat.lt_irrefl _ (fullCycleType_positive σ h)
    have hB : 0∉σ.cycleType := fun h=>by
      have hh:=Perm.two_le_of_mem_cycleType h
      omega
    rw [Multiset.count_eq_zero.mpr hA,Multiset.count_eq_zero.mpr hB]
  exact (fullCycleType_nontrivial_count σ l (by omega)).symm

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem actualCycle_card (σ : Perm α) :
    Fintype.card (ActualCycles σ)=(fullCycleType σ).card := by
  rw [Fintype.card_sum,Fintype.card_coe,fullCycleType_decomposition,Multiset.card_add,
    Multiset.card_replicate,Perm.card_fixedPoints,Perm.cycleType_def,Multiset.card_map]
  change Fintype.card α-σ.cycleType.sum+σ.cycleFactorsFinset.card=
    σ.cycleFactorsFinset.card+(Fintype.card α-σ.cycleType.sum)
  omega

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem actualCycle_uniform_probability (σ : Perm α) [Nonempty (ActualCycles σ)] (l : ℕ) :
    deletionUniformEvent (fun c : ActualCycles σ=>actualCycleLength σ c=l)=
      ((fullCycleType σ).count l:ℝ)/(fullCycleType σ).card := by
  rw [deletionUniformEvent_card,actualCycleLength_card,actualCycle_card]

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem actualCycle_count_sum (σ : Perm α) :
    ∑ l∈(fullCycleType σ).toFinset,(fullCycleType σ).count l=(fullCycleType σ).card :=
  Multiset.toFinset_sum_count_eq _

/-- The two formulas coincide at a positive-multiplicity length exactly
when it equals the mean cycle length. This explains the different sampling
weights even when the fixed type contains repeated lengths. Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_equalWeight_iff (σ : Perm α) (a : α) (l : ℕ)
    (hl : 0<(fullCycleType σ).count l) :
    (l:ℝ)*(fullCycleType σ).count l/(Fintype.card α:ℝ)=
      ((fullCycleType σ).count l:ℝ)/(fullCycleType σ).card ↔
        l*(fullCycleType σ).card=Fintype.card α := by
  have hn : (Fintype.card α:ℝ)≠0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩ : 0<Fintype.card α).ne'
  have hm : 0<(fullCycleType σ).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨l,Multiset.count_pos.mp hl⟩
  have hm' : ((fullCycleType σ).card:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hc : ((fullCycleType σ).count l:ℝ)≠0 := by exact_mod_cast hl.ne'
  rw [div_eq_div_iff hn hm']
  have heq : (l:ℝ)*(fullCycleType σ).count l*(fullCycleType σ).card=
      (fullCycleType σ).count l*(Fintype.card α) ↔
      (l:ℝ)*(fullCycleType σ).card=Fintype.card α := by
    rw [show (l:ℝ)*(fullCycleType σ).count l*(fullCycleType σ).card=
      ((fullCycleType σ).count l:ℝ)*((l:ℝ)*(fullCycleType σ).card) by ring]
    exact mul_right_inj' hc
  rw [heq]
  norm_cast

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_mixedType_differs (σ : Perm α) (a : α) (l k : ℕ) (hlk : l≠k)
    (hl : 0<(fullCycleType σ).count l) (hk : 0<(fullCycleType σ).count k) :
    (l:ℝ)*(fullCycleType σ).count l/(Fintype.card α:ℝ)≠
      ((fullCycleType σ).count l:ℝ)/(fullCycleType σ).card ∨
    (k:ℝ)*(fullCycleType σ).count k/(Fintype.card α:ℝ)≠
      ((fullCycleType σ).count k:ℝ)/(fullCycleType σ).card := by
  by_contra! h
  have h1 := (sizeBiased_equalWeight_iff σ a l hl).mp h.1
  have h2 := (sizeBiased_equalWeight_iff σ a k hk).mp h.2
  have hm : 0<(fullCycleType σ).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨l,Multiset.count_pos.mp hl⟩
  exact hlk (Nat.eq_of_mul_eq_mul_right hm (h1.trans h2.symm))

/-- Math Workspace anchor: h-d67969432db1985b -/
theorem sizeBiased_equalLengths_agree (σ : Perm α) (a : α) (l : ℕ)
    (hl : 0<(fullCycleType σ).count l)
    (hall : ∀ k∈fullCycleType σ,k=l) :
    (l:ℝ)*(fullCycleType σ).count l/(Fintype.card α:ℝ)=
      ((fullCycleType σ).count l:ℝ)/(fullCycleType σ).card := by
  apply (sizeBiased_equalWeight_iff σ a l hl).mpr
  have hh : fullCycleType σ=Multiset.replicate (fullCycleType σ).card l :=
    Multiset.eq_replicate.mpr ⟨rfl,hall⟩
  have h := fullCycleType_sum σ
  rw [hh,Multiset.sum_replicate,nsmul_eq_mul] at h
  exact (mul_comm _ _).trans h

end
end MathLibrary.AnalyticCombinatorics

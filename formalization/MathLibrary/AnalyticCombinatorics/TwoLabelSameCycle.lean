import MathLibrary.AnalyticCombinatorics.CycleTypeSizeBiased
import MathLibrary.AnalyticCombinatorics.StickBreakingMoments
import Mathlib.Algebra.BigOperators.Intervals

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

/-- The actual product sample picks a uniform permutation and two labels
independently, with no restriction against repeated labels. Math Workspace anchor: h-5369b3ca9e73e67a -/
abbrev TwoLabelSample (α : Type) := Perm α × α × α

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_product_law [Nonempty α] (P : Perm α→Prop) (Q R : α→Prop) :
    deletionUniformEvent (fun x : TwoLabelSample α=>P x.1 ∧ Q x.2.1 ∧ R x.2.2)=
      deletionUniformEvent P * deletionUniformEvent Q * deletionUniformEvent R := by
  let e : {x : TwoLabelSample α // P x.1 ∧ Q x.2.1 ∧ R x.2.2} ≃
      {σ // P σ} × {a // Q a} × {b // R b} := {
    toFun := fun d=>⟨⟨d.val.1,d.prop.1⟩,⟨d.val.2.1,d.prop.2.1⟩,⟨d.val.2.2,d.prop.2.2⟩⟩
    invFun := fun d=>⟨⟨d.1.val,d.2.1.val,d.2.2.val⟩,d.1.prop,d.2.1.prop,d.2.2.prop⟩
    left_inv := by rintro ⟨⟨σ,a,b⟩,h⟩; rfl
    right_inv := by rintro ⟨σ,a,b⟩; rfl }
  rw [deletionUniformEvent_card,deletionUniformEvent_card,deletionUniformEvent_card,
    deletionUniformEvent_card,Fintype.card_congr e]
  simp only [Fintype.card_prod,Nat.cast_mul]
  ring

/-- Number of eligible second labels for a fixed first label in a true
permutation is its actual orbit length; the first label is also eligible. Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_second_card (σ : Perm α) (a : α) :
    Fintype.card {b : α // σ.SameCycle a b}=readCycleLength σ a := by
  exact Fintype.card_of_subtype _ (fun b=>readCycleSet_mem σ a b)

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_second_probability [Nonempty α] (σ : Perm α) (a : α) :
    deletionUniformEvent (fun b : α=>σ.SameCycle a b)=
      (readCycleLength σ a:ℝ)/(Fintype.card α:ℝ) := by
  rw [deletionUniformEvent_card,twoLabel_second_card]

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
abbrev TwoLabelLengthFiber (α : Type) [Fintype α] [DecidableEq α] (l : ℕ) :=
  {x : TwoLabelSample α // readCycleLength x.1 x.2.1=l}

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
abbrev TwoLabelJointFiber (α : Type) [Fintype α] [DecidableEq α] (l : ℕ) :=
  {x : TwoLabelSample α // readCycleLength x.1 x.2.1=l ∧ x.1.SameCycle x.2.1 x.2.2}

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
def twoLabel_lengthFiberEquiv (l : ℕ) :
    TwoLabelLengthFiber α l ≃ Σ a : α, ReadCycleFiber a l × α where
  toFun d:=⟨d.val.2.1,⟨d.val.1,d.prop⟩,d.val.2.2⟩
  invFun d:=⟨⟨d.2.1.val,d.1,d.2.2⟩,d.2.1.prop⟩
  left_inv:=by rintro ⟨⟨σ,a,b⟩,h⟩; rfl
  right_inv:=by rintro ⟨a,σ,b⟩; rfl

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
def twoLabel_jointFiberEquiv (l : ℕ) :
    TwoLabelJointFiber α l ≃ Σ a : α, Σ σ : ReadCycleFiber a l,{b : α // σ.val.SameCycle a b} where
  toFun d:=⟨d.val.2.1,⟨d.val.1,d.prop.1⟩,⟨d.val.2.2,d.prop.2⟩⟩
  invFun d:=⟨⟨d.2.1.val,d.1,d.2.2.val⟩,d.2.1.prop,d.2.2.prop⟩
  left_inv:=by rintro ⟨⟨σ,a,b⟩,h⟩; rfl
  right_inv:=by rintro ⟨a,σ,b⟩; rfl

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_lengthFiber_card (l : ℕ) (hl : 0<l) (hm : l≤Fintype.card α) :
    Fintype.card (TwoLabelLengthFiber α l)=
      Fintype.card α*((Fintype.card α-1).factorial*Fintype.card α) := by
  rw [Fintype.card_congr (twoLabel_lengthFiberEquiv l),Fintype.card_sigma]
  simp only [Fintype.card_prod,readCycleFiber_card _ l hl hm,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  rfl

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_jointFiber_card (l : ℕ) (hl : 0<l) (hm : l≤Fintype.card α) :
    Fintype.card (TwoLabelJointFiber α l)=
      Fintype.card α*((Fintype.card α-1).factorial*l) := by
  rw [Fintype.card_congr (twoLabel_jointFiberEquiv l),Fintype.card_sigma]
  have h : ∀ a : α, Fintype.card (Σ σ : ReadCycleFiber a l,{b : α // σ.val.SameCycle a b})=
      (Fintype.card α-1).factorial*l := by
    intro a
    rw [Fintype.card_sigma]
    have h' : ∀ σ : ReadCycleFiber a l,
        Fintype.card {b : α // σ.val.SameCycle a b}=l := fun σ=>(twoLabel_second_card σ.val a).trans σ.prop
    simp only [h',Finset.sum_const,Finset.card_univ,nsmul_eq_mul,readCycleFiber_card _ l hl hm]
    rfl
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_firstLength_probability [Nonempty α] (l : ℕ) (hl : 0<l) (hm : l≤Fintype.card α) :
    deletionUniformEvent (fun x : TwoLabelSample α=>readCycleLength x.1 x.2.1=l)=
      1/(Fintype.card α:ℝ) := by
  rw [deletionUniformEvent_card]
  change (Fintype.card (TwoLabelLengthFiber α l):ℝ)/(Fintype.card (TwoLabelSample α):ℝ)=_
  rw [twoLabel_lengthFiber_card l hl hm,Fintype.card_prod,Fintype.card_prod,Fintype.card_perm]
  have hp : 0<Fintype.card α := by omega
  rw [←Nat.mul_factorial_pred hp.ne']
  push_cast
  have ha : (Fintype.card α:ℝ)≠0 := by exact_mod_cast hp.ne'
  have hf : (((Fintype.card α-1).factorial:ℕ):ℝ)≠0 := by positivity
  field_simp [ha,hf]

/-- The exact conditional probability given the random first cycle length,
with actual independent labels and repetitions allowed. Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_givenLength_probability [Nonempty α] (l : ℕ) (hl : 0<l) (hm : l≤Fintype.card α) :
    deletionUniformEvent (fun x : TwoLabelSample α=>
      readCycleLength x.1 x.2.1=l ∧ x.1.SameCycle x.2.1 x.2.2)/
      deletionUniformEvent (fun x : TwoLabelSample α=>readCycleLength x.1 x.2.1=l)=
        (l:ℝ)/(Fintype.card α:ℝ) := by
  rw [deletionUniformEvent_card,deletionUniformEvent_card]
  change ((Fintype.card (TwoLabelJointFiber α l):ℝ)/(Fintype.card (TwoLabelSample α):ℝ))/
    ((Fintype.card (TwoLabelLengthFiber α l):ℝ)/(Fintype.card (TwoLabelSample α):ℝ))=_
  rw [twoLabel_jointFiber_card l hl hm,twoLabel_lengthFiber_card l hl hm,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_perm]
  push_cast
  have ha : (Fintype.card α:ℝ)≠0 := by exact_mod_cast (show 0<Fintype.card α by omega).ne'
  have hf : (((Fintype.card α-1).factorial:ℕ):ℝ)≠0 := by positivity
  have hF : (((Fintype.card α).factorial:ℕ):ℝ)≠0 := by positivity
  field_simp [ha,hf,hF]

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
abbrev SameCycleSamples (α : Type) := {x : TwoLabelSample α // x.1.SameCycle x.2.1 x.2.2}
/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
abbrev SameCyclePairs (σ : Perm α) := {x : α×α // σ.SameCycle x.1 x.2}

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
def twoLabel_sampleEquiv :
    SameCycleSamples α ≃ Σ σ : Perm α, SameCyclePairs σ where
  toFun d:=⟨d.val.1,⟨d.val.2,d.prop⟩⟩
  invFun d:=⟨⟨d.1,d.2.val⟩,d.2.prop⟩
  left_inv:=by rintro ⟨⟨σ,a,b⟩,h⟩; rfl
  right_inv:=by rintro ⟨σ,d⟩; rfl

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
def twoLabel_pairEquiv (σ : Perm α) :
    SameCyclePairs σ ≃ Σ a : α,{b : α // σ.SameCycle a b} where
  toFun d:=⟨d.val.1,⟨d.val.2,d.prop⟩⟩
  invFun d:=⟨⟨d.1,d.2.val⟩,d.2.prop⟩
  left_inv:=by rintro ⟨⟨a,b⟩,h⟩; rfl
  right_inv:=by rintro ⟨a,d⟩; rfl

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_pair_card (σ : Perm α) :
    Fintype.card (SameCyclePairs σ)=∑ a : α, readCycleLength σ a := by
  rw [Fintype.card_congr (twoLabel_pairEquiv σ),Fintype.card_sigma]
  simp_rw [twoLabel_second_card]

/-- Sum of true first-cycle lengths over the uniform permutation space,
using the completely verified first-cycle length fiber count. Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_firstLength_total (a : α) :
    (∑ σ : Perm α, readCycleLength σ a)=
      (Fintype.card α-1).factorial*(∑ l∈range (Fintype.card α+1),l) := by
  rw [←sum_fiberwise_of_maps_to' (fun σ _=>mem_range.mpr (Nat.lt_succ_of_le
    (readCycleLength_le σ a))) (fun l : ℕ=>l),mul_sum]
  apply sum_congr rfl
  intro l hl
  rw [sum_const,nsmul_eq_mul]
  by_cases h0 : l=0
  · simp [h0]
  have hf : ((univ : Finset (Perm α)).filter (fun σ=>readCycleLength σ a=l)).card=
      Fintype.card (ReadCycleFiber a l) := by
    symm
    exact Fintype.card_of_subtype _ (fun σ=>by simp)
  rw [hf,readCycleFiber_card a l (by omega) (by have h:=mem_range.mp hl; omega)]
  rfl

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_sample_card :
    Fintype.card (SameCycleSamples α)=
      Fintype.card α*((Fintype.card α-1).factorial*
        (∑ l∈range (Fintype.card α+1),l)) := by
  rw [Fintype.card_congr (twoLabel_sampleEquiv (α:=α)),Fintype.card_sigma]
  simp_rw [twoLabel_pair_card]
  rw [sum_comm]
  simp only [twoLabel_firstLength_total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

/-- Genuine same-cycle probability from two independent uniform labels
and a uniform permutation. The two labels need not be distinct. Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_sameCycle_probability [Nonempty α] :
    deletionUniformEvent (fun x : TwoLabelSample α=>x.1.SameCycle x.2.1 x.2.2)=
      ((Fintype.card α:ℝ)+1)/(2*(Fintype.card α:ℝ)) := by
  rw [deletionUniformEvent_card]
  change (Fintype.card (SameCycleSamples α):ℝ)/(Fintype.card (TwoLabelSample α):ℝ)=_
  rw [twoLabel_sample_card,Fintype.card_prod,Fintype.card_prod,Fintype.card_perm]
  have hn : 0<Fintype.card α := Fintype.card_pos
  rw [←Nat.mul_factorial_pred hn.ne']
  have h := congrArg (fun n : ℕ=>(n:ℝ)) (Finset.sum_range_id_mul_two (Fintype.card α+1))
  rw [show Fintype.card α+1-1=Fintype.card α by omega] at h
  push_cast at h ⊢
  have hc : (Fintype.card α:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hf : (((Fintype.card α-1).factorial:ℕ):ℝ)≠0 := by positivity
  field_simp [hc,hf]
  nlinarith only [h]

/-- Real square sum of all actual normalized cycle lengths, counting
singletons and multiplicities in the actual full cycle type. Math Workspace anchor: h-5369b3ca9e73e67a -/
def twoLabel_cycleSquareSum (σ : Perm α) : ℝ :=
  ∑ l∈(fullCycleType σ).toFinset, ((fullCycleType σ).count l:ℝ)*
    ((l:ℝ)/(Fintype.card α:ℝ))^2

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_actual_length_mem (σ : Perm α) (a : α) :
    readCycleLength σ a∈(fullCycleType σ).toFinset := by
  have h : 0<Fintype.card {b : α // readCycleLength σ b=readCycleLength σ a} :=
    Fintype.card_pos_iff.mpr ⟨⟨a,rfl⟩⟩
  rw [sizeBiased_actualLabel_card] at h
  exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero (fun hz=>by simp [hz] at h)))

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_pair_card_squares (σ : Perm α) :
    Fintype.card (SameCyclePairs σ)=
      ∑ l∈(fullCycleType σ).toFinset,(fullCycleType σ).count l*l^2 := by
  rw [twoLabel_pair_card,←sum_fiberwise_of_maps_to' (fun a _=>twoLabel_actual_length_mem σ a)
    (fun l : ℕ=>l)]
  apply sum_congr rfl
  intro l _
  rw [sum_const,nsmul_eq_mul]
  have hf : ((univ : Finset α).filter (fun a=>readCycleLength σ a=l)).card=
      Fintype.card {a : α // readCycleLength σ a=l} := by
    symm
    exact Fintype.card_of_subtype _ (fun a=>by simp)
  rw [hf,sizeBiased_actualLabel_card]
  change (l*(fullCycleType σ).count l)*l=(fullCycleType σ).count l*l^2
  ring

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_cycleSquareSum_eq_card (σ : Perm α) :
    twoLabel_cycleSquareSum σ=(Fintype.card (SameCyclePairs σ):ℝ)/(Fintype.card α:ℝ)^2 := by
  rw [twoLabel_cycleSquareSum,twoLabel_pair_card_squares,Nat.cast_sum,Finset.sum_div]
  apply sum_congr rfl
  intro l _
  push_cast
  rw [div_pow]
  ring

/-- Exact conditional law when the complete permutation, hence its complete
cycle type, is given. It is exactly the sum of squared normalized lengths. Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_pair_givenPermutation [Nonempty α] (σ : Perm α) :
    deletionUniformEvent (fun x : α×α=>σ.SameCycle x.1 x.2)=twoLabel_cycleSquareSum σ := by
  rw [deletionUniformEvent_card,twoLabel_cycleSquareSum_eq_card,Fintype.card_prod,Nat.cast_mul,pow_two]

/-- The original conditional probability given the complete feasible
multiset of lengths, not merely the (stronger) full permutation information. Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_pair_givenType [Nonempty α] (t : Multiset ℕ)
    [Nonempty (GivenFullCycleType α t)] :
    deletionUniformEvent (fun x : TwoLabelSample α=>
      fullCycleType x.1=t ∧ x.1.SameCycle x.2.1 x.2.2)/
      deletionUniformEvent (fun x : TwoLabelSample α=>fullCycleType x.1=t)=
      ∑ l∈t.toFinset,(t.count l:ℝ)*((l:ℝ)/(Fintype.card α:ℝ))^2 := by
  let e : {x : TwoLabelSample α // fullCycleType x.1=t ∧ x.1.SameCycle x.2.1 x.2.2} ≃
      Σ σ : GivenFullCycleType α t,SameCyclePairs σ.val := {
    toFun:=fun x=>⟨⟨x.val.1,x.prop.1⟩,⟨x.val.2,x.prop.2⟩⟩
    invFun:=fun d=>⟨⟨d.1.val,d.2.val⟩,d.1.prop,d.2.prop⟩
    left_inv:=by rintro ⟨⟨σ,a,b⟩,h⟩; rfl
    right_inv:=by rintro ⟨σ,d⟩; rfl }
  let e' : {x : TwoLabelSample α // fullCycleType x.1=t} ≃
      GivenFullCycleType α t × α × α := {
    toFun:=fun x=>⟨⟨x.val.1,x.prop⟩,x.val.2⟩
    invFun:=fun d=>⟨⟨d.1.val,d.2⟩,d.1.prop⟩
    left_inv:=by rintro ⟨⟨σ,a,b⟩,h⟩; rfl
    right_inv:=by rintro ⟨σ,a,b⟩; rfl }
  rw [deletionUniformEvent_card,deletionUniformEvent_card,Fintype.card_congr e,Fintype.card_congr e',
    Fintype.card_sigma,Fintype.card_prod,Fintype.card_prod]
  have h : ∀ σ : GivenFullCycleType α t,
      Fintype.card (SameCyclePairs σ.val)=∑ l∈t.toFinset,t.count l*l^2 := fun σ=>by
    rw [twoLabel_pair_card_squares,σ.prop]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  let σ : GivenFullCycleType α t := Classical.choice inferInstance
  have hsq := twoLabel_cycleSquareSum_eq_card σ.val
  rw [twoLabel_cycleSquareSum,σ.prop,h σ] at hsq
  rw [hsq]
  push_cast
  have ha : (Fintype.card α:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card α).ne'
  have ht : (Fintype.card (GivenFullCycleType α t):ℝ)≠0 := by
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card (GivenFullCycleType α t)).ne'
  have hs : (Fintype.card (TwoLabelSample α):ℝ)≠0 := by
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card (TwoLabelSample α)).ne'
  field_simp [ha,ht,hs]
  rw [Fintype.card_prod,Fintype.card_prod]
  push_cast
  ring

/-- True expectation under uniform permutation sampling, as its finite
uniform average, of the actual full cycle-type square sum. Math Workspace anchor: h-5369b3ca9e73e67a -/
def twoLabel_cycleSquareExpectation (n : ℕ) : ℝ :=
  (∑ σ : Perm (Fin n),twoLabel_cycleSquareSum σ)/(Fintype.card (Perm (Fin n)):ℝ)

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_cycleSquareExpectation_eq (n : ℕ) (hn : 0<n) :
    twoLabel_cycleSquareExpectation n=((n:ℝ)+1)/(2*(n:ℝ)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := twoLabel_sameCycle_probability (α:=Fin n)
  rw [deletionUniformEvent_card] at h
  change (Fintype.card (SameCycleSamples (Fin n)):ℝ)/(Fintype.card (TwoLabelSample (Fin n)):ℝ)=_ at h
  rw [Fintype.card_congr (twoLabel_sampleEquiv (α:=Fin n)),Fintype.card_sigma,Nat.cast_sum,
    Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,Fintype.card_fin] at h
  unfold twoLabel_cycleSquareExpectation
  simp_rw [twoLabel_cycleSquareSum_eq_card,Fintype.card_fin]
  rw [←Finset.sum_div]
  rw [←div_mul_eq_div_div]
  simpa only [pow_two,mul_comm,mul_left_comm,mul_assoc] using h

/-- Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_cycleSquareExpectation_limit :
    Tendsto twoLabel_cycleSquareExpectation atTop (𝓝 (1/2:ℝ)) := by
  have h0 : Tendsto (fun n : ℕ=>((n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h1 : Tendsto (fun n : ℕ=>(1/2:ℝ)+(1/2)*(n:ℝ)⁻¹) atTop (𝓝 (1/2)) := by
    simpa using (tendsto_const_nhds (x:=(1/2:ℝ))).add (h0.const_mul (1/2:ℝ))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [twoLabel_cycleSquareExpectation_eq n hn]
  have hc : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hc]

/-- The continuous actual iid uniform stick construction has the same
square-sum expectation 1/2, exactly as the finite expectations converge. Math Workspace anchor: h-5369b3ca9e73e67a -/
theorem twoLabel_continuousSquares {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U : ℕ→Ω→ℝ) (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    ∫ ω, ∑' j, (stickBlock U j ω)^2 ∂μ=1/2 := by
  have h := stickBreaking_power_sum U hU hLaw hInd (2:ℝ) (by norm_num)
  simpa only [Real.rpow_two] using h

end
end MathLibrary.AnalyticCombinatorics

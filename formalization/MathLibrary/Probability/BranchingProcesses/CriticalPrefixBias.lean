import MathLibrary.Probability.BranchingProcesses.CriticalJointForest
import MathLibrary.Probability.BranchingProcesses.TotalProgeny

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Actual generation decomposition at any fixed depth, with distinct
present ancestors as labels, not an assumed branching Markov identity. -/
theorem generation_size_cut (l n : ℕ) (x : Label → ℕ) :
    generation_size (l+n) x =
      ∑ v ∈ generation_labels l x,generation_size n (fun w => x (v++w)) := by
  induction l generalizing x with
  | zero => simp [generation_labels]
  | succ l ih =>
    rw [show l+1+n = (l+n)+1 by omega,generation_size,generation_labels,Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [ih,Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
      rfl
    · intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro v hvi hvj
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hvi
      obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hvj
      exact hij (List.cons.inj hw).1.symm

/-- Population frontier depends only on offspring labels strictly above
its depth. The count and identities of realized depth-l vertices are
known without revealing their own offspring. -/
theorem generation_labels_congr_below (l : ℕ) (x y : Label → ℕ)
    (h : ∀ v, v.length < l → x v = y v) :
    generation_labels l x = generation_labels l y := by
  induction l generalizing x y with
  | zero => rfl
  | succ l ih =>
    rw [generation_labels,generation_labels,h [] (by simp)]
    apply Finset.biUnion_congr rfl
    intro i hi
    rw [ih (child_family x i) (child_family y i)]
    intro v hv
    apply h (i::v)
    simpa using Nat.succ_lt_succ hv

/-- Measurability of presence of a specific finite vertex. -/
theorem measurableSet_label_present (v : Label) :
    MeasurableSet {x : Label → ℕ | label_present v x} := by
  induction v with
  | nil => simp [label_present]
  | cons i v ih =>
    have he : {x : Label → ℕ | label_present (i::v) x} =
        ((fun x : Label → ℕ => x []) ⁻¹' {j : ℕ | i<j}) ∩
        ((fun x : Label → ℕ => child_family x i) ⁻¹' {y | label_present v y}) := rfl
    rw [he]
    exact ((Set.Countable.measurableSet (Set.to_countable _)).preimage (measurable_pi_apply [])).inter
      (ih.preimage (measurable_pi_lambda _ fun w => measurable_pi_apply (i::w)))

/-- All possible labels at exactly depth l form a countable type. -/
abbrev LevelLabel (l : ℕ) := {v : Label // v.length=l}

/-- Actual finite frontier, as a set of level-typed labels. -/
def typed_frontier (l : ℕ) (x : Label → ℕ) : Finset (LevelLabel l) :=
  (generation_labels l x).subtype (fun v => v.length=l)

theorem typed_frontier_card (l : ℕ) (x : Label → ℕ) :
    (typed_frontier l x).card = generation_size l x := by
  rw [typed_frontier,Finset.card_subtype,Finset.filter_true_of_mem,card_generation_labels]
  intro v hv
  exact (mem_generation_labels l x v).mp hv |>.1

theorem generation_size_typed_cut (l n : ℕ) (x : Label → ℕ) :
    generation_size (l+n) x =
      ∑ v ∈ typed_frontier l x,generation_size n (fun w => x (v.val++w)) := by
  rw [generation_size_cut,typed_frontier]
  symm
  exact Finset.sum_subtype_of_mem (fun v => generation_size n (fun w => x (v++w)))
    (fun v hv => (mem_generation_labels l x v).mp hv |>.1)

theorem measurableSet_typed_frontier_eq (l : ℕ) (T : Finset (LevelLabel l)) :
    MeasurableSet {x : Label → ℕ | typed_frontier l x=T} := by
  classical
  have he : {x : Label → ℕ | typed_frontier l x=T} =
      ⋂ v : LevelLabel l, if v∈T then {x | label_present v.val x}
        else {x | label_present v.val x}ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro h v
      by_cases hv : v∈T
      · rw [if_pos hv]
        have h' : v∈typed_frontier l x := h ▸ hv
        exact ((mem_generation_labels l x v.val).mp (Finset.mem_subtype.mp h')).2
      · rw [if_neg hv]
        intro hp
        apply hv
        rw [← h]
        exact Finset.mem_subtype.mpr ((mem_generation_labels l x v.val).mpr ⟨v.2,hp⟩)
    · intro h
      ext v
      rw [show v∈typed_frontier l x ↔ label_present v.val x by
        simp [typed_frontier,Finset.mem_subtype,mem_generation_labels,v.2]]
      by_cases hv : v∈T
      · have h' := h v
        rw [if_pos hv] at h'
        exact iff_of_true h' hv
      · have h' := h v
        rw [if_neg hv] at h'
        exact iff_of_false h' hv
  rw [he]
  apply MeasurableSet.iInter
  intro v
  by_cases hv : v∈T
  · rw [if_pos hv]
    exact measurableSet_label_present v.val
  · rw [if_neg hv]
    exact (measurableSet_label_present v.val).compl

/-- Potential offspring labels of depth strictly less than l. Their
coordinate block contains the complete actual prefix (including all
realized vertices at depth l), plus unused potential coordinates. -/
abbrev EarlyLabel (l : ℕ) := {v : Label // v.length<l}

def early_coordinates {Ω : Type*} (X : Label → Ω → ℕ) (l : ℕ) (ω : Ω) :
    EarlyLabel l → ℕ := fun v => X v.val ω

theorem measurable_early_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) (l : ℕ) :
    Measurable (early_coordinates X l) := measurable_pi_lambda _ fun v => hm v.val

/-- An extension of early coordinates, used only to evaluate actual
frontiers known to depend on these coordinates. Values outside the early
block are irrelevant to these frontiers. -/
def early_extension (l : ℕ) (y : EarlyLabel l → ℕ) (v : Label) : ℕ :=
  if h : v.length<l then y ⟨v,h⟩ else 0

theorem measurable_early_extension (l : ℕ) : Measurable (early_extension l) := by
  apply measurable_pi_lambda
  intro v
  unfold early_extension
  split
  · exact measurable_pi_apply _
  · exact measurable_const

theorem typed_frontier_early_extension {Ω : Type*} (X : Label → Ω → ℕ)
    (l : ℕ) (ω : Ω) :
    typed_frontier l (early_extension l (early_coordinates X l ω)) =
      typed_frontier l (fun v => X v ω) := by
  unfold typed_frontier
  exact congrArg (Finset.subtype (fun v => v.length=l))
    (generation_labels_congr_below l (early_extension l (early_coordinates X l ω)) (fun v => X v ω)
      (fun v hv => by simp [early_extension,hv,early_coordinates]))

/-- Exact observed ordered tree prefix: all present labels at depths
0,…,l. Parent-child edges are recovered uniquely by deleting the final
child index, so this records the entire finite ordered tree shape and
does not record the unrevealed offspring of its boundary vertices. -/
abbrev ObservedPrefix (l : ℕ) := (j : Fin (l+1)) → Finset (LevelLabel j.val)

def observed_prefix (l : ℕ) (x : Label → ℕ) : ObservedPrefix l :=
  fun j => typed_frontier j.val x

/-- Any set of actual finite prefix shapes has a measurable cylinder. -/
theorem measurableSet_observed_prefix (l : ℕ) (B : Set (ObservedPrefix l)) :
    MeasurableSet ((observed_prefix l) ⁻¹' B) := by
  have hf (T : ObservedPrefix l) : MeasurableSet {x | observed_prefix l x=T} := by
    have he : {x | observed_prefix l x=T} =
      ⋂ j : Fin (l+1), {x | typed_frontier j.val x=T j} := by
      ext x
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
      constructor
      · intro h j
        exact congrFun h j
      · intro h
        exact funext h
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_typed_frontier_eq j.val (T j)
  have hU : observed_prefix l ⁻¹' B =
      ⋃ T : B, {x | observed_prefix l x=T.val} := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_preimage,Set.mem_setOf_eq]
    exact ⟨fun hx => ⟨⟨observed_prefix l x,hx⟩,rfl⟩,
      fun ⟨T,hT⟩ => hT.symm ▸ T.2⟩
  rw [hU]
  exact MeasurableSet.iUnion fun T => hf T.val

/-- Actual observed shape is already determined from early coordinates. -/
theorem observed_prefix_early_extension {Ω : Type*} (X : Label → Ω → ℕ)
    (l : ℕ) (ω : Ω) :
    observed_prefix l (early_extension l (early_coordinates X l ω)) =
      observed_prefix l (fun v => X v ω) := by
  funext j
  change typed_frontier j.val (early_extension l (early_coordinates X l ω)) =
    typed_frontier j.val (fun v => X v ω)
  unfold typed_frontier
  apply congrArg (Finset.subtype (fun v : Label => v.length=j.val))
  apply generation_labels_congr_below
  intro v hv
  have hvl : v.length<l := by have := j.isLt; omega
  simp [early_extension,early_coordinates,hvl]

/-- Every event in the true observed prefix sigma algebra is an early
label event. The latter includes unused potential-label coordinates,
so the uniform result on the larger class is stronger. -/
theorem observed_prefix_event_factors {Ω : Type*} (X : Label → Ω → ℕ)
    (l : ℕ) (B : Set (ObservedPrefix l)) :
    ∃ C : Set (EarlyLabel l → ℕ), MeasurableSet C ∧
      (fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B =
        (early_coordinates X l) ⁻¹' C := by
  let C := early_extension l ⁻¹' (observed_prefix l ⁻¹' B)
  refine ⟨C,(measurableSet_observed_prefix l B).preimage (measurable_early_extension l),?_⟩
  ext ω
  simp only [Set.mem_preimage,C,observed_prefix_early_extension]

/-- Split all relevant offspring labels into the early block and
countably many disjoint descendant blocks rooted at level l. -/
abbrev DepthBlock (l : ℕ) : Option (LevelLabel l) → Type
  | none => EarlyLabel l
  | some _ => Label

def depth_block_label (l : ℕ) : (b : Option (LevelLabel l)) → DepthBlock l b → Label
  | none, v => v.val
  | some v, w => v.val++w

theorem depth_block_label_injective (l : ℕ) :
    Function.Injective (fun z : Sigma (DepthBlock l) => depth_block_label l z.1 z.2) := by
  intro ⟨b,w⟩ ⟨c,w'⟩ h
  cases b with
  | none =>
    cases c with
    | none =>
      have hw : w=w' := Subtype.ext h
      subst w'
      rfl
    | some c =>
      have hlen := congrArg List.length h
      simp [depth_block_label,c.2] at hlen
      exact False.elim (by have := w.property; omega)
  | some b =>
    cases c with
    | none =>
      have hlen := congrArg List.length h
      simp [depth_block_label,b.2] at hlen
      exact False.elim (by have := w'.property; omega)
    | some c =>
      have h' : b.val++w = c.val++w' := h
      obtain ⟨hbc,hww⟩ := List.append_inj h' (b.2.trans c.2.symm)
      have hb : b=c := Subtype.ext hbc
      subst c
      subst w'
      rfl

def depth_block_coordinates {Ω : Type*} (X : Label → Ω → ℕ) (l : ℕ)
    (b : Option (LevelLabel l)) (ω : Ω) : DepthBlock l b → ℕ :=
  fun w => X (depth_block_label l b w) ω

theorem depth_block_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v)=ν)
    (l : ℕ) (b : Option (LevelLabel l)) :
    μ.map (depth_block_coordinates X l b) = infinitePi (fun _ : DepthBlock l b => ν) := by
  have hi' : Function.Injective (depth_block_label l b) := by
    cases b with
    | none => intro v w h; exact Subtype.ext h
    | some v => intro a b h; exact List.append_cancel_left h
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun w => hm (depth_block_label l b w))).mp
    (hi.precomp hi')
  simpa only [depth_block_coordinates,Function.comp_apply,hlaw] using h

/-- Early data and all depth-l descendant families are independent
because they are disjoint blocks of the original IID labels. -/
theorem independent_depth_blocks {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v)=ν) (l : ℕ) :
    iIndepFun (depth_block_coordinates X l) μ := by
  let Y : Sigma (DepthBlock l) → Ω → ℕ := fun z => X (depth_block_label l z.1 z.2)
  have hY : iIndepFun Y μ := hi.precomp (depth_block_label_injective l)
  have hf : μ.map (fun ω z => Y z ω) = infinitePi (fun _ : Sigma (DepthBlock l) => ν) := by
    simpa only [Y,hlaw] using
      (iIndepFun_iff_map_fun_eq_infinitePi_map (fun z : Sigma (DepthBlock l) =>
        hm (depth_block_label l z.1 z.2))).mp hY
  have hmB : ∀ b, Measurable (depth_block_coordinates X l b) :=
    fun b => measurable_pi_lambda _ fun w => hm (depth_block_label l b w)
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hmB).2
  have he : (fun ω b w => depth_block_coordinates X l b ω w) =
      (MeasurableEquiv.piCurry (fun (_ : Option (LevelLabel l)) (_ : DepthBlock l _) => ℕ)) ∘
      (fun ω z => Y z ω) := rfl
  have hmY : Measurable (fun ω z => Y z ω) := measurable_pi_lambda _ fun z => hm (depth_block_label l z.1 z.2)
  rw [he,← Measure.map_map (MeasurableEquiv.measurable _) hmY,hf,
    infinitePi_map_piCurry (fun (_ : Option (LevelLabel l)) (_ : DepthBlock l _) => ν)]
  congr 1
  funext b
  exact (depth_block_law μ ν X hm hi hlaw l b).symm

section PrefixProbability

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v)=ν)

private def depth_test_set (l n : ℕ) (B : Set (EarlyLabel l → ℕ))
    (b : Option (LevelLabel l)) : Set (DepthBlock l b → ℕ) :=
  match b with
  | none => B
  | some _ => empty_generation n

private theorem measurable_depth_test_set (l n : ℕ) (B : Set (EarlyLabel l → ℕ))
    (hB : MeasurableSet B) (b : Option (LevelLabel l)) :
    MeasurableSet (depth_test_set l n B b) := by
  cases b with
  | none => exact hB
  | some _ => exact measurableSet_empty_generation n

include hm hi hlaw in
/-- All descendant empty-generation probabilities on any given finite
frontier factor after specifying an arbitrary measurable early-data
event. The frontier here is deterministic; random-frontier
conditioning is obtained below by a measurable disjoint partition. -/
theorem measure_early_and_empty_descendants (l n : ℕ)
    (B : Set (EarlyLabel l → ℕ)) (hB : MeasurableSet B) (T : Finset (LevelLabel l)) :
    μ ((early_coordinates X l) ⁻¹' B ∩
      ⋂ v ∈ T, (fun ω w => X (v.val++w) ω) ⁻¹' empty_generation n) =
      μ ((early_coordinates X l) ⁻¹' B) * μ (branching_empty_event X n)^T.card := by
  let I := insert none (T.image some)
  have he : (⋂ b ∈ I,depth_block_coordinates X l b ⁻¹' depth_test_set l n B b) =
      (early_coordinates X l) ⁻¹' B ∩
      ⋂ v ∈ T, (fun ω w => X (v.val++w) ω) ⁻¹' empty_generation n := by
    ext ω
    simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨h none (Finset.mem_insert_self _ _),?_⟩
      intro v hv
      exact h (some v) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v,hv,rfl⟩))
    · rintro ⟨hB',hT⟩ b hb
      rcases Finset.mem_insert.mp hb with h | h
      · subst b
        exact hB'
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
        exact hT v hv
  rw [← he,(independent_depth_blocks μ ν X hm hi hlaw l).measure_inter_preimage_eq_mul
    I (fun b _ => measurable_depth_test_set l n B hB b)]
  unfold I
  rw [Finset.prod_insert (by simp),Finset.prod_image (by
    intro i _ j _ h
    exact Option.some.inj h)]
  have hchild (v : LevelLabel l) :
      μ (depth_block_coordinates X l (some v) ⁻¹' depth_test_set l n B (some v)) =
        μ (branching_empty_event X n) := by
    have hmv : Measurable (depth_block_coordinates X l (some v)) :=
      measurable_pi_lambda _ fun w => hm (depth_block_label l (some v) w)
    have hmwhole : Measurable (fun ω w => X w ω) :=
      measurable_pi_lambda _ hm
    change μ (depth_block_coordinates X l (some v) ⁻¹' empty_generation n) =
      μ ((fun ω w => X w ω) ⁻¹' empty_generation n)
    rw [← Measure.map_apply hmv (measurableSet_empty_generation n),
      ← Measure.map_apply hmwhole (measurableSet_empty_generation n),
      depth_block_law μ ν X hm hi hlaw l (some v),whole_family_law μ ν X hm hi hlaw]
  simp_rw [hchild]
  change μ (early_coordinates X l ⁻¹' B) *
    (∏ _v ∈ T,μ (branching_empty_event X n)) = _
  simp

include hm hi hlaw in
/-- Actual fixed-depth extinction event density on the whole early
coordinate sigma algebra. In particular this holds on the smaller
observed tree-prefix sigma algebra. -/
theorem early_empty_density (l n : ℕ) (B : Set (EarlyLabel l → ℕ)) (hB : MeasurableSet B) :
    μ ((early_coordinates X l) ⁻¹' B ∩ branching_empty_event X (l+n)) =
      ∫⁻ ω in (early_coordinates X l) ⁻¹' B,
        μ (branching_empty_event X n) ^ generation_size l (fun v => X v ω) ∂μ := by
  let A := (early_coordinates X l) ⁻¹' B
  let E := branching_empty_event X (l+n)
  let C := fun T : Finset (LevelLabel l) => A ∩ {ω | typed_frontier l (fun v => X v ω)=T}
  have hmA : MeasurableSet A := hB.preimage (measurable_early_coordinates X hm l)
  have hmE : MeasurableSet E := measurableSet_branching_empty_event X hm (l+n)
  have hmC (T : Finset (LevelLabel l)) : MeasurableSet (C T) :=
    hmA.inter ((measurableSet_typed_frontier_eq l T).preimage (measurable_pi_lambda _ hm))
  have hCd : Pairwise (Function.onFun Disjoint C) := by
    intro T S hTS
    apply Set.disjoint_left.mpr
    intro ω hT hS
    exact hTS (hT.2.symm.trans hS.2)
  have hCU : (⋃ T,C T) = A := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq,C]
    exact ⟨fun ⟨T,h,_⟩ => h,fun h => ⟨typed_frontier l (fun v => X v ω),h,rfl⟩⟩
  have hCEU : (⋃ T,C T ∩ E) = A∩E := by rw [← Set.iUnion_inter,hCU]
  have hCEd : Pairwise (Function.onFun Disjoint (fun T => C T ∩ E)) := by
    intro T S hTS
    apply Set.disjoint_left.mpr
    intro ω hT hS
    exact Set.disjoint_left.mp (hCd hTS) hT.1 hS.1
  change μ (A∩E) = ∫⁻ ω in A, (μ (branching_empty_event X n))^generation_size l (fun v => X v ω) ∂μ
  rw [← hCEU,measure_iUnion hCEd (fun T => (hmC T).inter hmE),
    ← hCU,lintegral_iUnion hmC hCd]
  congr 1
  funext T
  let D : Set (EarlyLabel l → ℕ) := B ∩ {y | typed_frontier l (early_extension l y)=T}
  have hD : MeasurableSet D := hB.inter ((measurableSet_typed_frontier_eq l T).preimage
    (measurable_early_extension l))
  have hC : C T = early_coordinates X l ⁻¹' D := by
    ext ω
    simp only [C,A,D,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_preimage,
      typed_frontier_early_extension]
  have he : C T ∩ E = C T ∩
      ⋂ v ∈ T, (fun ω w => X (v.val++w) ω) ⁻¹' empty_generation n := by
    ext ω
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage]
    constructor
    · rintro ⟨hc,he⟩
      refine ⟨hc,?_⟩
      have hz : generation_size (l+n) (fun v => X v ω)=0 := he
      rw [generation_size_typed_cut,hc.2] at hz
      exact Finset.sum_eq_zero_iff.mp hz
    · rintro ⟨hc,h⟩
      refine ⟨hc,?_⟩
      change generation_size (l+n) (fun v => X v ω)=0
      rw [generation_size_typed_cut,hc.2]
      exact Finset.sum_eq_zero h
  rw [he,hC,measure_early_and_empty_descendants μ ν X hm hi hlaw l n D hD T,← hC]
  have he' (ω : Ω) (hω : ω ∈ C T) :
      generation_size l (fun v => X v ω)=T.card := by
    rw [← typed_frontier_card, hω.2]
  rw [setLIntegral_congr_fun (hmC T) (g := fun _ => μ (branching_empty_event X n)^T.card)
    (fun ω hω => by rw [he' ω hω]),setLIntegral_const,mul_comm]

/-- Density of survival-conditioned early data at depth l, with n
remaining generations. Defined through the real survival probability. -/
noncomputable def prefix_survival_density (X : Label → Ω → ℕ) (l n : ℕ) (ω : Ω) : ℝ :=
  (1-(1-branching_survival_probability μ X n)^generation_size l (fun v => X v ω)) /
    branching_survival_probability μ X (l+n)

include hm in
omit [IsProbabilityMeasure μ] in
theorem measurable_prefix_survival_density (l n : ℕ) :
    Measurable (prefix_survival_density μ X l n) :=
  (measurable_of_countable fun z : ℕ =>
    (1-(1-branching_survival_probability μ X n)^z)/branching_survival_probability μ X (l+n)).comp
      ((measurable_generation_size l).comp (measurable_pi_lambda _ hm))

include hm hi hlaw in
/-- Exact density formula (7.2), on every measurable early-coordinate
event; it follows from actual independent subtrees and the
random-frontier partition, not from assuming a Markov property. -/
theorem early_conditional_survival_density (l n : ℕ)
    (B : Set (EarlyLabel l → ℕ)) (hB : MeasurableSet B) :
    (generation_survival_measure μ X (l+n)).real (early_coordinates X l ⁻¹' B) =
      ∫ ω in early_coordinates X l ⁻¹' B,prefix_survival_density μ X l n ω ∂μ := by
  let A := early_coordinates X l ⁻¹' B
  let E := branching_empty_event X n
  let F := branching_empty_event X (l+n)
  let g := fun ω => (μ E)^generation_size l (fun v => X v ω)
  have hmA : MeasurableSet A := hB.preimage (measurable_early_coordinates X hm l)
  have hmF : MeasurableSet F := measurableSet_branching_empty_event X hm _
  have hme : Measurable g :=
    (measurable_of_countable fun z : ℕ => (μ E)^z).comp
      ((measurable_generation_size l).comp (measurable_pi_lambda _ hm))
  have hμ : μ E ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _)
  have hgfin : ∀ ω, g ω ≠ ∞ := fun ω => ENNReal.pow_ne_top ((measure_ne_top μ E))
  have hreal : ∫ ω in A,(μ.real E)^generation_size l (fun v => X v ω) ∂μ = μ.real (A∩F) := by
    have h := congrArg ENNReal.toReal (early_empty_density μ ν X hm hi hlaw l n B hB)
    change (μ (A∩F)).toReal = (∫⁻ ω in A,g ω ∂μ).toReal at h
    rw [← integral_toReal hme.aemeasurable (ae_of_all _ fun ω => lt_top_iff_ne_top.mpr (hgfin ω))] at h
    simp_rw [g,ENNReal.toReal_pow] at h
    exact h.symm
  have hgi : Integrable (fun ω => (μ.real E)^generation_size l (fun v => X v ω))
      (μ.restrict A) :=
    Integrable.of_bound ((measurable_of_countable fun z : ℕ => (μ.real E)^z).comp
      ((measurable_generation_size l).comp (measurable_pi_lambda _ hm))).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        change ‖(μ.real E)^generation_size l (fun v => X v ω)‖ ≤ 1
        rw [Real.norm_of_nonneg (pow_nonneg measureReal_nonneg _)]
        exact pow_le_one₀ measureReal_nonneg measureReal_le_one)
  have hcompl := measureReal_inter_add_diff (μ := μ) (s := A) hmF
  have heq : μ.real (A∩Fᶜ) =
      ∫ ω in A,1-(μ.real E)^generation_size l (fun v => X v ω) ∂μ := by
    rw [integral_sub (integrable_const _) hgi,hreal,setIntegral_const,smul_eq_mul,mul_one]
    rw [← Set.diff_eq]
    linarith
  change (ProbabilityTheory.cond μ Fᶜ).real A = _
  rw [Measure.real,ProbabilityTheory.cond_apply hmF.compl,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (μ.real Fᶜ)⁻¹*μ.real (Fᶜ∩A) = _
  rw [Set.inter_comm,heq]
  change (branching_survival_probability μ X (l+n))⁻¹ *
    (∫ ω in A,1-(μ.real E)^generation_size l (fun v => X v ω) ∂μ) =
      ∫ ω in A,prefix_survival_density μ X l n ω ∂μ
  have hu := branching_survival_probability_eq μ X hm n
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ω
  unfold prefix_survival_density
  change (branching_survival_probability μ X (l+n))⁻¹ *
    (1-(μ.real E)^generation_size l (fun v => X v ω)) =
      (1-(1-branching_survival_probability μ X n)^generation_size l (fun v => X v ω)) /
        branching_survival_probability μ X (l+n)
  have hE : μ.real E=1-branching_survival_probability μ X n := by dsimp [E]; linarith
  rw [hE,div_eq_mul_inv,mul_comm]

/-- Actual size-biased probability measure defined by density Z_l.
Only its restriction to depth-l observed data will be identified with
remote survival conditioning. -/
noncomputable def generation_size_biased_measure (X : Label → Ω → ℕ) (l : ℕ) : Measure Ω :=
  μ.withDensity (fun ω => (generation_size l (fun v => X v ω):ℝ≥0∞))

include hm in
omit [IsProbabilityMeasure μ] in
theorem generation_size_biased_real_apply (l : ℕ) (A : Set Ω) (hA : MeasurableSet A) :
    (generation_size_biased_measure μ X l).real A =
      ∫ ω in A,(generation_size l (fun v => X v ω):ℝ) ∂μ := by
  have hf : Measurable (fun ω => (generation_size l (fun v => X v ω):ℝ≥0∞)) :=
    (measurable_of_countable fun z : ℕ => (z:ℝ≥0∞)).comp
      ((measurable_generation_size l).comp (measurable_pi_lambda _ hm))
  rw [Measure.real,generation_size_biased_measure,withDensity_apply _ hA,
    ← integral_toReal hf.aemeasurable (ae_of_all _ fun ω => ENNReal.natCast_lt_top _)]
  simp

include hm in
omit [IsProbabilityMeasure μ] in
theorem generation_size_biased_indicator_apply (l : ℕ) (A : Set Ω) (hA : MeasurableSet A) :
    (generation_size_biased_measure μ X l).real A =
      ∫ ω,A.indicator (fun ω => (generation_size l (fun v => X v ω):ℝ)) ω ∂μ := by
  rw [integral_indicator hA,generation_size_biased_real_apply μ X hm l A hA]

include hm hi hlaw in
theorem generation_size_biased_probability (hmean : offspring_mean ν=1) (l : ℕ) :
    IsProbabilityMeasure (generation_size_biased_measure μ X l) := by
  rw [isProbabilityMeasure_iff,generation_size_biased_measure,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  change generation_extended_mean μ X l=1
  rw [generation_extended_mean_eq_pow μ ν X hm hi hlaw,hmean,one_pow]

include hm hi hlaw in
theorem critical_generation_count_integrable (hmean : offspring_mean ν=1) (l : ℕ) :
    Integrable (fun ω => (generation_size l (fun v => X v ω):ℝ)) μ := by
  have h : generation_extended_mean μ X l=1 := by
    rw [generation_extended_mean_eq_pow μ ν X hm hi hlaw,hmean,one_pow]
  have hfin : (∫⁻ ω, (generation_size l (fun v => X v ω):ℝ≥0∞) ∂μ) ≠ ∞ := by
    change generation_extended_mean μ X l ≠ ∞
    rw [h]
    exact ENNReal.one_ne_top
  simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top
    (((measurable_of_countable fun z : ℕ => (z:ℝ≥0∞)).comp
      ((measurable_generation_size l).comp (measurable_pi_lambda _ hm))).aemeasurable) hfin

/-- Entire geometric survival factor, including the empty z=0 sum. -/
noncomputable def prefix_geometric_factor (u : ℝ) (z : ℕ) : ℝ :=
  ∑ j ∈ Finset.range z,(1-u)^j

theorem prefix_geometric_identity (u : ℝ) (z : ℕ) :
    u*prefix_geometric_factor u z = 1-(1-u)^z := by
  induction z with
  | zero => simp [prefix_geometric_factor]
  | succ z ih =>
    rw [prefix_geometric_factor,Finset.sum_range_succ,mul_add,pow_succ]
    unfold prefix_geometric_factor at ih
    rw [ih]
    ring

theorem prefix_geometric_bounds {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (z : ℕ) :
    0 ≤ prefix_geometric_factor u z ∧ prefix_geometric_factor u z ≤ z := by
  have h0 : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  have h1 : 1-u ≤ 1 := by linarith [hu.1]
  unfold prefix_geometric_factor
  constructor
  · exact Finset.sum_nonneg fun j _ => pow_nonneg h0 j
  · calc
      _ ≤ ∑ j ∈ Finset.range z,(1:ℝ) := Finset.sum_le_sum fun j _ => pow_le_one₀ h0 h1
      _ = _ := by simp

theorem prefix_geometric_continuous (z : ℕ) : Continuous (fun u => prefix_geometric_factor u z) :=
  continuous_finset_sum _ fun j _ => (continuous_const.sub continuous_id).pow j

omit [IsProbabilityMeasure μ] in
theorem prefix_survival_density_geometric (l n : ℕ) (ω : Ω) :
    prefix_survival_density μ X l n ω =
      (branching_survival_probability μ X n / branching_survival_probability μ X (l+n)) *
        prefix_geometric_factor (branching_survival_probability μ X n)
          (generation_size l (fun v => X v ω)) := by
  unfold prefix_survival_density
  rw [← prefix_geometric_identity]
  ring

section Critical

variable (hmean : offspring_mean ν=1)
    (hvar : 0 < ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν)
include hm hi hlaw hmean hvar

private theorem critical_survival_positive (n : ℕ) :
    branching_survival_probability μ X n ∈ Set.Ioc (0:ℝ) 1 :=
  (branching_critical_survival_controls μ ν X hm hi hlaw hmean
    (positive_count_variance_second_moment_finite ν hvar) hvar).1 n

/-- Fixed additive time shift of the actual survival probabilities. -/
theorem critical_survival_ratio_fixed_depth (l : ℕ) :
    Tendsto (fun n => branching_survival_probability μ X n /
      branching_survival_probability μ X (l+n)) atTop (𝓝 1) := by
  let u := branching_survival_probability μ X
  let c := 2/ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν
  have hc : c≠0 := (div_pos (by norm_num) hvar).ne'
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*u n) atTop (𝓝 c) :=
    branching_critical_survival_limit μ ν X hm hi hlaw hmean hvar
  have hshift : Tendsto (fun n : ℕ => l+n) atTop atTop := by
    simpa [add_comm] using tendsto_add_atTop_nat l
  have hratio := ht.div (ht.comp hshift) hc
  have hi0 : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hidx0 := (hi0.const_mul (l:ℝ)).const_add 1
  have hidx : Tendsto (fun n : ℕ => ((l+n:ℕ):ℝ)/n) atTop (𝓝 1) := by
    simp only [mul_zero,add_zero] at hidx0
    refine hidx0.congr' ?_
    filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
    have hnr : (n:ℝ)≠0 := by exact_mod_cast hn
    push_cast
    field_simp
    ring
  have h := hratio.mul hidx
  rw [div_self hc,one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  have hnr : (n:ℝ)≠0 := by exact_mod_cast hn
  have hln : (((l+n:ℕ):ℝ))≠0 := by positivity
  have hu : u (l+n)≠0 := (critical_survival_positive μ ν X hm hi hlaw hmean hvar (l+n)).1.ne'
  change ((n:ℝ)*u n/(((l+n:ℕ):ℝ)*u (l+n)))*(((l+n:ℕ):ℝ)/n) = u n/u (l+n)
  field_simp

/-- Density tends pointwise to the actual depth-l population. -/
theorem critical_prefix_density_pointwise (l : ℕ) (ω : Ω) :
    Tendsto (fun n => prefix_survival_density μ X l n ω) atTop
      (𝓝 (generation_size l (fun v => X v ω):ℝ)) := by
  let z := generation_size l (fun v => X v ω)
  have hu := (branching_critical_survival_controls μ ν X hm hi hlaw hmean
    (positive_count_variance_second_moment_finite ν hvar) hvar).2.2
  have hf := (prefix_geometric_continuous z).continuousAt.tendsto.comp hu
  have h0 : prefix_geometric_factor 0 z = (z:ℝ) := by simp [prefix_geometric_factor]
  rw [h0] at hf
  have h := (critical_survival_ratio_fixed_depth μ ν X hm hi hlaw hmean hvar l).mul hf
  rw [one_mul] at h
  refine h.congr ?_
  intro n
  exact (prefix_survival_density_geometric μ X l n ω).symm

/-- Actual conditional density integrability for each finite remote
conditioning event, using its positive probability. -/
theorem critical_prefix_density_integrable (l n : ℕ) :
    Integrable (prefix_survival_density μ X l n) μ := by
  have hu := critical_survival_positive μ ν X hm hi hlaw hmean hvar n
  have hv := (critical_survival_positive μ ν X hm hi hlaw hmean hvar (l+n)).1
  apply Integrable.of_bound (measurable_prefix_survival_density μ X hm l n).aestronglyMeasurable
    (branching_survival_probability μ X (l+n))⁻¹
  filter_upwards [] with ω
  have h0 : 0 ≤ 1-branching_survival_probability μ X n := sub_nonneg.mpr hu.2
  have h1 : 1-branching_survival_probability μ X n ≤ 1 := by linarith [hu.1]
  have hp0 := pow_nonneg h0 (generation_size l (fun v => X v ω))
  have hp1 := pow_le_one₀ h0 h1 (n := generation_size l (fun v => X v ω))
  unfold prefix_survival_density
  rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hp1) hv.le),div_eq_mul_inv]
  simpa using mul_le_mul_of_nonneg_right (show 1-(1-branching_survival_probability μ X n)^generation_size l (fun v => X v ω) ≤ 1 by linarith)
    (inv_nonneg.mpr hv.le)

/-- The actual density error converges to zero in L¹, not just
pointwise. The integrable dominating function is three times Z_l. -/
theorem critical_prefix_density_L1 (l : ℕ) :
    Tendsto (fun n => ∫ ω,|prefix_survival_density μ X l n ω -
      (generation_size l (fun v => X v ω):ℝ)| ∂μ) atTop (𝓝 0) := by
  have hZ := critical_generation_count_integrable μ ν X hm hi hlaw hmean l
  let z := fun ω : Ω => (generation_size l (fun v => X v ω):ℝ)
  have hZme : Measurable z := (measurable_of_countable fun j : ℕ => (j:ℝ)).comp
    ((measurable_generation_size l).comp (measurable_pi_lambda _ hm))
  let f := fun (n : ℕ) (ω : Ω) => |prefix_survival_density μ X l n ω-z ω|
  have hme (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    (continuous_abs.measurable.comp ((measurable_prefix_survival_density μ X hm l n).sub hZme)).aestronglyMeasurable
  have hdom : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ 3*z ω := by
    filter_upwards [(critical_survival_ratio_fixed_depth μ ν X hm hi hlaw hmean hvar l).eventually_lt_const
      (by norm_num : (1:ℝ)<2)] with n hn
    filter_upwards [] with ω
    have hu := critical_survival_positive μ ν X hm hi hlaw hmean hvar n
    have hv := critical_survival_positive μ ν X hm hi hlaw hmean hvar (l+n)
    have hr : 0 ≤ branching_survival_probability μ X n/branching_survival_probability μ X (l+n) :=
      div_nonneg hu.1.le hv.1.le
    have hg := prefix_geometric_bounds ⟨hu.1.le,hu.2⟩ (generation_size l (fun v => X v ω))
    have hD : 0 ≤ prefix_survival_density μ X l n ω ∧ prefix_survival_density μ X l n ω ≤ 2*z ω := by
      rw [prefix_survival_density_geometric]
      constructor
      · exact mul_nonneg hr hg.1
      · exact (mul_le_mul_of_nonneg_left hg.2 hr).trans (mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg _))
    have hz : 0 ≤ z ω := Nat.cast_nonneg _
    change ‖|prefix_survival_density μ X l n ω-z ω|‖ ≤ _
    rw [Real.norm_of_nonneg (abs_nonneg _),abs_le]
    constructor <;> linarith [hD.1,hD.2,hz]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
    filter_upwards [] with ω
    simpa only [f,z,sub_self,abs_zero] using
      (continuous_abs.continuousAt.tendsto.comp
        ((critical_prefix_density_pointwise μ ν X hm hi hlaw hmean hvar l ω).sub_const (z ω)))
  have h := tendsto_integral_filter_of_dominated_convergence (f := fun _ : Ω => (0:ℝ))
    (fun ω => 3*z ω) (Eventually.of_forall hme) hdom (hZ.const_mul 3) hlim
  simpa [f,z] using h

/-- Uniform bound over the entire earlier-coordinate sigma algebra,
and therefore over the observed tree-prefix events. -/
theorem critical_prefix_bias_uniform_error (l n : ℕ)
    (B : Set (EarlyLabel l → ℕ)) (hB : MeasurableSet B) :
    |(generation_survival_measure μ X (l+n)).real (early_coordinates X l ⁻¹' B) -
      (generation_size_biased_measure μ X l).real (early_coordinates X l ⁻¹' B)| ≤
      ∫ ω,|prefix_survival_density μ X l n ω-(generation_size l (fun v => X v ω):ℝ)| ∂μ := by
  let A := early_coordinates X l ⁻¹' B
  have hA : MeasurableSet A := hB.preimage (measurable_early_coordinates X hm l)
  have hD := critical_prefix_density_integrable μ ν X hm hi hlaw hmean hvar l n
  have hZ := critical_generation_count_integrable μ ν X hm hi hlaw hmean l
  rw [early_conditional_survival_density μ ν X hm hi hlaw l n B hB,
    generation_size_biased_real_apply μ X hm l A hA,← integral_sub hD.restrict hZ.restrict,
    ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω in (univ : Set Ω), |prefix_survival_density μ X l n ω -
        (generation_size l (fun v => X v ω):ℝ)| ∂μ :=
      setIntegral_mono_set ((hD.sub hZ).abs.integrableOn)
        (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun ω _ => Set.mem_univ ω)
    _ = _ := setIntegral_univ

/-- Uniform total variation convergence of the actual remote-survival
conditional distribution on all measurable early-block events. -/
theorem critical_early_size_bias_tv (l : ℕ) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ (B : Set (EarlyLabel l → ℕ)), MeasurableSet B →
      |(generation_survival_measure μ X (l+n)).real (early_coordinates X l ⁻¹' B) -
        (generation_size_biased_measure μ X l).real (early_coordinates X l ⁻¹' B)| < ε := by
  intro ε hε
  filter_upwards [(critical_prefix_density_L1 μ ν X hm hi hlaw hmean hvar l).eventually_lt_const hε] with n hn
  intro B hB
  exact (critical_prefix_bias_uniform_error μ ν X hm hi hlaw hmean hvar l n B hB).trans_lt hn

omit hmean hvar in
/-- Actual observed ordered tree-prefix version of equation (7.2). -/
theorem observed_prefix_conditional_survival_density (l n : ℕ)
    (B : Set (ObservedPrefix l)) :
    (generation_survival_measure μ X (l+n)).real
      ((fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B) =
      ∫ ω in (fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B,
        prefix_survival_density μ X l n ω ∂μ := by
  obtain ⟨C,hC,he⟩ := observed_prefix_event_factors X l B
  rw [he]
  exact early_conditional_survival_density μ ν X hm hi hlaw l n C hC

/-- Complete fixed-depth total variation theorem for the real observed
ordered-tree prefix; uniform over all its measurable events. -/
theorem critical_observed_prefix_size_bias_tv (l : ℕ) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ B : Set (ObservedPrefix l),
      |(generation_survival_measure μ X (l+n)).real
          ((fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B) -
        (generation_size_biased_measure μ X l).real
          ((fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B)| < ε := by
  intro ε hε
  filter_upwards [critical_early_size_bias_tv μ ν X hm hi hlaw hmean hvar l ε hε] with n hn
  intro B
  obtain ⟨C,hC,he⟩ := observed_prefix_event_factors X l B
  rw [he]
  exact hn C hC

/-- The manuscript's original time indexing n→∞, rather than the
equivalent remaining-generation parameter. Uniformity is over every
event of the actual fixed-depth tree prefix. -/
theorem critical_observed_prefix_tv_at_generation (l : ℕ) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ B : Set (ObservedPrefix l),
      |(generation_survival_measure μ X n).real
          ((fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B) -
        (generation_size_biased_measure μ X l).real
          ((fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B)| < ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := (critical_observed_prefix_size_bias_tv μ ν X hm hi hlaw hmean hvar l ε hε).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (l+N)] with n hn
  intro B
  have hk : N≤n-l := by omega
  have h := hN (n-l) hk B
  rwa [show l+(n-l)=n by omega] at h

private theorem early_size_bias_tendsto (l : ℕ) (B : Set (EarlyLabel l → ℕ))
    (hB : MeasurableSet B) :
    Tendsto (fun n => (generation_survival_measure μ X (l+n)).real (early_coordinates X l ⁻¹' B)) atTop
      (𝓝 ((generation_size_biased_measure μ X l).real (early_coordinates X l ⁻¹' B))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [critical_early_size_bias_tv μ ν X hm hi hlaw hmean hvar l ε hε] with n hn
  rw [Real.dist_eq]
  exact hn B hB

/-- Size-biased measures at consecutive depths are compatible on the
earlier coordinate events. The same remote-survival conditioning
sequence converges to both restrictions, giving equality, in the
actual critical finite-variance setting. -/
theorem critical_size_bias_compatible_early (l : ℕ) (B : Set (EarlyLabel l → ℕ))
    (hB : MeasurableSet B) :
    (generation_size_biased_measure μ X (l+1)).real (early_coordinates X l ⁻¹' B) =
      (generation_size_biased_measure μ X l).real (early_coordinates X l ⁻¹' B) := by
  let R := fun y : EarlyLabel (l+1) → ℕ => fun v : EarlyLabel l =>
    y ⟨v.val,lt_trans v.property (Nat.lt_succ_self l)⟩
  let C := R ⁻¹' B
  have hR : Measurable R := measurable_pi_lambda _ fun v => measurable_pi_apply _
  have hC : MeasurableSet C := hB.preimage hR
  have he : early_coordinates X (l+1) ⁻¹' C = early_coordinates X l ⁻¹' B := rfl
  have h1 := (early_size_bias_tendsto μ ν X hm hi hlaw hmean hvar l B hB).comp
    (tendsto_add_atTop_nat 1)
  have h2 := early_size_bias_tendsto μ ν X hm hi hlaw hmean hvar (l+1) C hC
  rw [he] at h2
  have h1' : Tendsto (fun n => (generation_survival_measure μ X (l+1+n)).real
      (early_coordinates X l ⁻¹' B)) atTop
      (𝓝 ((generation_size_biased_measure μ X l).real (early_coordinates X l ⁻¹' B))) := by
    refine h1.congr ?_
    intro n
    change (generation_survival_measure μ X (l+(n+1))).real _ =
      (generation_survival_measure μ X (l+1+n)).real _
    rw [show l+(n+1)=l+1+n by omega]
  exact tendsto_nhds_unique h2 h1'

/-- Definition 7.1: weighting by the actual depth-l population gives
consistent probability distributions on all actual observed ordered
prefix events. -/
theorem critical_size_bias_compatible_prefix (l : ℕ) (B : Set (ObservedPrefix l)) :
    (generation_size_biased_measure μ X (l+1)).real
        ((fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B) =
      (generation_size_biased_measure μ X l).real
        ((fun ω => observed_prefix l (fun v => X v ω)) ⁻¹' B) := by
  obtain ⟨C,hC,he⟩ := observed_prefix_event_factors X l B
  rw [he]
  exact critical_size_bias_compatible_early μ ν X hm hi hlaw hmean hvar l C hC

end Critical
end PrefixProbability
end MathLibrary.Probability.BranchingProcesses

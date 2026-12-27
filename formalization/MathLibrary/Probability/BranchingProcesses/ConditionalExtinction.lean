import MathLibrary.Probability.BranchingProcesses.LabeledGeneration
import Mathlib.Probability.ConditionalProbability

open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Eventual extinction on the count-label space. -/
def eventual_empty_family : Set (Label → ℕ) := ⋃ n, empty_generation n

theorem measurableSet_eventual_empty_family :
    MeasurableSet eventual_empty_family :=
  MeasurableSet.iUnion measurableSet_empty_generation

private theorem finite_common_generation (x : Label → ℕ) (s : Finset ℕ)
    (h : ∀ i ∈ s, ∃ n, child_family x i ∈ empty_generation n) :
    ∃ n, ∀ i ∈ s, child_family x i ∈ empty_generation n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨n, hn⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨m, hm⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨max n m, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact empty_generation_mono (le_max_left _ _) hn
    · exact empty_generation_mono (le_max_right _ _) (hm j hj)

/-- Eventual extinction of a finite-root family occurs exactly when every
present immediate child subtree eventually becomes empty. In the reverse
direction, finitely many individual extinction generations have a common
upper bound; this includes an ancestor with no children. -/
theorem eventual_empty_family_iff (x : Label → ℕ) :
    x ∈ eventual_empty_family ↔
      ∀ i ∈ Finset.range (x []), child_family x i ∈ eventual_empty_family := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    cases n with
    | zero => rw [empty_generation_zero] at hn; exact hn.elim
    | succ n =>
      rw [empty_generation_succ] at hn
      obtain ⟨k, hk, he⟩ := mem_iUnion.mp hn
      have hk' : x [] = k := hk
      intro i hi
      exact mem_iUnion.mpr ⟨n, (mem_iInter.mp (mem_iInter.mp he i) (hk' ▸ hi))⟩
  · intro h
    obtain ⟨n, hn⟩ := finite_common_generation x (Finset.range (x []))
      (fun i hi => mem_iUnion.mp (h i hi))
    refine mem_iUnion.mpr ⟨n+1, ?_⟩
    rw [empty_generation_succ]
    exact mem_iUnion.mpr ⟨x [], rfl, mem_iInter.mpr fun i => mem_iInter.mpr (hn i)⟩

section IndependentLabels
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The whole event in the original probability space, and the events in each
of its (possibly hypothetical) immediate child subtrees. -/
def eventual_extinction_event (X : Label → Ω → ℕ) : Set Ω :=
  (fun ω v => X v ω) ⁻¹' eventual_empty_family

def child_extinction_event (X : Label → Ω → ℕ) (i : ℕ) : Set Ω :=
  (fun ω v => X (i :: v) ω) ⁻¹' eventual_empty_family

omit [MeasurableSpace Ω] in
theorem eventual_extinction_event_eq_union (X : Label → Ω → ℕ) :
    eventual_extinction_event X = ⋃ n, branching_empty_event X n := by
  ext ω
  simp [eventual_extinction_event, eventual_empty_family, branching_empty_event]

theorem measurableSet_eventual_extinction_event (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) :
    MeasurableSet (eventual_extinction_event X) :=
  measurableSet_eventual_empty_family.preimage (measurable_pi_lambda _ hm)

theorem measurableSet_child_extinction_event (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (i : ℕ) :
    MeasurableSet (child_extinction_event X i) :=
  measurableSet_eventual_empty_family.preimage
    (measurable_pi_lambda _ fun v => hm (i :: v))

omit [MeasurableSpace Ω] in
/-- On the event of k children, global extinction is precisely extinction
in each of those k subtrees. -/
theorem root_and_eventual_extinction_eq (X : Label → Ω → ℕ) (k : ℕ) :
    {ω | X [] ω = k} ∩ eventual_extinction_event X =
      {ω | X [] ω = k} ∩ ⋂ i ∈ Finset.range k, child_extinction_event X i := by
  ext ω
  simp only [mem_inter_iff, mem_setOf_eq, eventual_extinction_event, child_extinction_event,
    mem_preimage, mem_iInter]
  constructor
  · rintro ⟨hk,hA⟩
    refine ⟨hk, ?_⟩
    have h := (eventual_empty_family_iff (fun v => X v ω)).1 hA
    rw [hk] at h
    exact h
  · rintro ⟨hk,hA⟩
    refine ⟨hk, (eventual_empty_family_iff (fun v => X v ω)).2 ?_⟩
    rw [hk]
    exact hA

private def conditional_test_set (k : ℕ) (C : ℕ → Set (Label → ℕ))
    (i : Option ℕ) : Set (BlockIndex i → ℕ) :=
  match i with
  | none => {f : Unit → ℕ | f () = k}
  | some i => C i

private theorem measurableSet_conditional_test_set {C : ℕ → Set (Label → ℕ)}
    (hC : ∀ i, MeasurableSet (C i)) (k : ℕ) (i : Option ℕ) :
    MeasurableSet (conditional_test_set k C i) := by
  cases i with
  | none => exact (MeasurableSet.singleton k).preimage (measurable_pi_apply ())
  | some i => exact hC i

/-- Joint law of the root count and arbitrary measurable subtree events,
from the actual independent count-label model. -/
theorem root_and_subtree_event_product
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (C : ℕ → Set (Label → ℕ)) (hC : ∀ i, MeasurableSet (C i)) (k : ℕ) :
    μ ({ω | X [] ω = k} ∩
      ⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' C i) =
      ν {k} * ∏ i ∈ Finset.range k, μ ((fun ω v => X (i :: v) ω) ⁻¹' C i) := by
  let s := insert (none : Option ℕ) ((Finset.range k).image some)
  have hs :
      (⋂ i ∈ s, offspring_block X i ⁻¹' conditional_test_set k C i) =
        {ω | X [] ω = k} ∩
        ⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' C i := by
    ext ω
    simp [s, conditional_test_set]
    rfl
  rw [← hs, (independent_offspring_blocks μ ν X hm hi hlaw).measure_inter_preimage_eq_mul
    s (fun i _ => measurableSet_conditional_test_set hC k i)]
  dsimp [s]
  rw [Finset.prod_insert (by simp), Finset.prod_image (by
    intro i _ j _ h
    exact Option.some.inj h)]
  have hroot : μ (offspring_block X none ⁻¹' conditional_test_set k C none) = ν {k} := by
    rw [← hlaw [], map_apply (hm []) (MeasurableSet.singleton k)]
    rfl
  rw [hroot]
  rfl

/-- Each child's whole label-law is the original whole label-law, so equality
holds for every measurable event in that label space, not only extinction. -/
theorem child_event_measure_eq_whole
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (C : Set (Label → ℕ)) (hC : MeasurableSet C) (i : ℕ) :
    μ ((fun ω v => X (i :: v) ω) ⁻¹' C) =
      μ ((fun ω v => X v ω) ⁻¹' C) := by
  rw [← map_apply (measurable_pi_lambda _ fun v => hm (i :: v)) hC,
      ← map_apply (measurable_pi_lambda _ hm) hC]
  change μ.map (offspring_block X (some i)) C = μ.map (fun ω v => X v ω) C
  rw [offspring_block_law μ ν X hm hi hlaw, whole_family_law μ ν X hm hi hlaw]
  rfl

theorem root_and_eventual_extinction_mass
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (k : ℕ) :
    μ ({ω | X [] ω = k} ∩ eventual_extinction_event X) =
      ν {k} * μ (eventual_extinction_event X)^k := by
  rw [root_and_eventual_extinction_eq]
  change μ ({ω | X [] ω = k} ∩
      ⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' eventual_empty_family) = _
  rw [root_and_subtree_event_product μ ν X hm hi hlaw
    (fun _ => eventual_empty_family) (fun _ => measurableSet_eventual_empty_family)]
  simp_rw [child_event_measure_eq_whole μ ν X hm hi hlaw _ measurableSet_eventual_empty_family]
  simp [eventual_extinction_event]

private theorem toReal_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∏ i ∈ s, f i).toReal = ∏ i ∈ s, (f i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.prod_insert hi, ENNReal.toReal_mul, ih]

omit [IsProbabilityMeasure μ] in
private theorem conditional_real_eq_div (s t : Set Ω) (hs : MeasurableSet s) :
    (ProbabilityTheory.cond μ s).real t = μ.real (s ∩ t) / μ.real s := by
  rw [Measure.real, ProbabilityTheory.cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [Measure.real, div_eq_mul_inv, mul_comm]

/-- Conditioning the branching law on eventual extinction tilts each root
mass p_k by q^(k-1). This version uses division of q^k by q so k=0 remains
covered, without truncated natural subtraction. -/
theorem conditional_root_offspring_mass
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (k : ℕ) :
    (ProbabilityTheory.cond μ (eventual_extinction_event X)).real {ω | X [] ω = k} =
      ν.real {k} * μ.real (eventual_extinction_event X)^k /
        μ.real (eventual_extinction_event X) := by
  rw [conditional_real_eq_div μ _ _ (measurableSet_eventual_extinction_event X hm),
    Set.inter_comm]
  unfold Measure.real
  rw [root_and_eventual_extinction_mass μ ν X hm hi hlaw,
    ENNReal.toReal_mul, ENNReal.toReal_pow]


/-- Joint conditional distribution of all the present child subtrees.
Under positive-probability conditioning on the root count and extinction,
the entire family of subtree events factors into the individual laws
conditioned on extinction. Arbitrary measurable events are allowed; taking
all except one to be the full space yields each conditional marginal.
This also covers k=0 (the trivial empty family). -/
theorem conditioned_subtree_event_product
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hpos : 0 < μ.real (eventual_extinction_event X))
    (k : ℕ) (hkpos : 0 < ν.real {k})
    (B : ℕ → Set (Label → ℕ)) (hB : ∀ i, MeasurableSet (B i)) :
    (ProbabilityTheory.cond μ ({ω | X [] ω = k} ∩ eventual_extinction_event X)).real
      (⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' B i) =
    ∏ i ∈ Finset.range k,
      (ProbabilityTheory.cond μ (child_extinction_event X i)).real
        ((fun ω v => X (i :: v) ω) ⁻¹' B i) := by
  let R : Set Ω := {ω | X [] ω = k}
  let A := eventual_extinction_event X
  let Ai := child_extinction_event X
  let Bi := fun i => (fun ω v => X (i :: v) ω) ⁻¹' B i
  have hR : MeasurableSet R := (MeasurableSet.singleton k).preimage (hm [])
  have hA : MeasurableSet A := measurableSet_eventual_extinction_event X hm
  have he : R ∩ A ∩ (⋂ i ∈ Finset.range k, Bi i) =
      R ∩ ⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹'
        (eventual_empty_family ∩ B i) := by
    rw [show R ∩ A = R ∩ ⋂ i ∈ Finset.range k, Ai i from root_and_eventual_extinction_eq X k]
    ext ω
    simp only [mem_inter_iff, mem_iInter, Ai, Bi, child_extinction_event, mem_preimage]
    exact ⟨fun ⟨⟨hr,ha⟩,hb⟩ => ⟨hr,fun i hi => ⟨ha i hi,hb i hi⟩⟩,
      fun ⟨hr,h⟩ => ⟨⟨hr,fun i hi => (h i hi).1⟩,fun i hi => (h i hi).2⟩⟩
  have hnum : μ.real (R ∩ A ∩ (⋂ i ∈ Finset.range k, Bi i)) =
      ν.real {k} * ∏ i ∈ Finset.range k, μ.real (Ai i ∩ Bi i) := by
    rw [he]
    unfold Measure.real
    rw [root_and_subtree_event_product μ ν X hm hi hlaw
      (fun i => eventual_empty_family ∩ B i)
      (fun i => measurableSet_eventual_empty_family.inter (hB i)), ENNReal.toReal_mul,
      toReal_finset_prod]
    rfl
  have hden : μ.real (R ∩ A) = ν.real {k} * (μ.real A)^k := by
    unfold Measure.real
    rw [root_and_eventual_extinction_mass μ ν X hm hi hlaw k,
      ENNReal.toReal_mul, ENNReal.toReal_pow]
  have hchild : ∀ i, μ.real (Ai i) = μ.real A := by
    intro i
    unfold Ai A child_extinction_event eventual_extinction_event Measure.real
    rw [child_event_measure_eq_whole μ ν X hm hi hlaw _ measurableSet_eventual_empty_family]
  change (ProbabilityTheory.cond μ (R ∩ A)).real (⋂ i ∈ Finset.range k, Bi i) =
    ∏ i ∈ Finset.range k, (ProbabilityTheory.cond μ (Ai i)).real (Bi i)
  rw [conditional_real_eq_div μ _ _ (hR.inter hA), hnum, hden]
  have hdiv : ∀ i, (ProbabilityTheory.cond μ (Ai i)).real (Bi i) =
      μ.real (Ai i ∩ Bi i) / μ.real A := by
    intro i
    rw [conditional_real_eq_div μ _ _ (measurableSet_child_extinction_event X hm i), hchild i]
  simp_rw [hdiv]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have hp : ν.real {k} ≠ 0 := ne_of_gt hkpos
  have hq : μ.real A ≠ 0 := ne_of_gt hpos
  field_simp

/-- Each subtree conditioned on its own extinction has the law of the whole
single-ancestor process conditioned on extinction. -/
theorem child_conditioned_event_eq_whole
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (C : Set (Label → ℕ)) (hC : MeasurableSet C) (i : ℕ) :
    (ProbabilityTheory.cond μ (child_extinction_event X i)).real
        ((fun ω v => X (i :: v) ω) ⁻¹' C) =
      (ProbabilityTheory.cond μ (eventual_extinction_event X)).real
        ((fun ω v => X v ω) ⁻¹' C) := by
  rw [conditional_real_eq_div μ _ _ (measurableSet_child_extinction_event X hm i),
      conditional_real_eq_div μ _ _ (measurableSet_eventual_extinction_event X hm)]
  unfold child_extinction_event eventual_extinction_event Measure.real
  rw [← preimage_inter, ← preimage_inter,
      child_event_measure_eq_whole μ ν X hm hi hlaw _
        (measurableSet_eventual_empty_family.inter hC),
      child_event_measure_eq_whole μ ν X hm hi hlaw _ measurableSet_eventual_empty_family]

/-- The exponent k-1 is an integer exponent, including the root with
zero children, and positivity makes the conditioning well-defined. -/
theorem conditional_root_offspring_mass_zpow
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hpos : 0 < μ.real (eventual_extinction_event X)) (k : ℕ) :
    (ProbabilityTheory.cond μ (eventual_extinction_event X)).real {ω | X [] ω = k} =
      ν.real {k} * μ.real (eventual_extinction_event X)^((k : ℤ)-1) := by
  rw [conditional_root_offspring_mass μ ν X hm hi hlaw k,
    zpow_sub₀ hpos.ne', zpow_natCast, zpow_one]
  ring

/-- As a joint law of the k full infinite child-label families, the conditioned
law is the product of k copies of the original single-ancestor law conditioned
on extinction. In particular the conditioned subtrees really are independent
with the required marginal, not merely satisfying a statement on their
extinction probabilities. -/
theorem conditioned_subtrees_joint_law
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hpos : 0 < μ.real (eventual_extinction_event X))
    (k : ℕ) (hkpos : 0 < ν.real {k}) :
    (ProbabilityTheory.cond μ ({ω | X [] ω = k} ∩ eventual_extinction_event X)).map
      (fun (ω : Ω) (i : Fin k) (v : Label) => X (i.val :: v) ω) =
      Measure.pi (fun _ : Fin k => (ProbabilityTheory.cond μ (eventual_extinction_event X)).map
        (fun ω v => X v ω)) := by
  let R := {ω | X [] ω = k}
  let A := eventual_extinction_event X
  let μA := ProbabilityTheory.cond μ A
  let μRA := ProbabilityTheory.cond μ (R ∩ A)
  haveI : IsProbabilityMeasure μA := cond_isProbabilityMeasure
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp hpos.ne')
  haveI : IsProbabilityMeasure μRA := by
    apply cond_isProbabilityMeasure
    have h : μ.real (R ∩ A) = ν.real {k} * μ.real A ^ k := by
      unfold Measure.real
      rw [root_and_eventual_extinction_mass μ ν X hm hi hlaw k,
        ENNReal.toReal_mul, ENNReal.toReal_pow]
    exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mp (by rw [h]; exact (mul_pos hkpos (pow_pos hpos k)).ne')
  have hmW : Measurable (fun ω v => X v ω) := measurable_pi_lambda _ hm
  let ρ := μA.map (fun ω v => X v ω)
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hmW.aemeasurable
  change μRA.map (fun ω (i : Fin k) v => X (i.val :: v) ω) =
    Measure.pi (fun _ : Fin k => ρ)
  symm
  apply Measure.pi_eq
  intro B hB
  let C := fun i : ℕ => if h : i < k then B ⟨i,h⟩ else univ
  have hC : ∀ i, MeasurableSet (C i) := by
    intro i
    simp only [C]
    split_ifs with h
    · exact hB _
    · exact MeasurableSet.univ
  rw [map_apply (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun v =>
    hm (i.val :: v)) (.univ_pi hB)]
  have he : (fun ω (i : Fin k) v => X (i.val :: v) ω) ⁻¹' (univ.pi B) =
      ⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' C i := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_iInter, Finset.mem_range]
    constructor
    · intro h i hi
      simpa [C, hi] using h (⟨i,hi⟩ : Fin k)
    · intro h i
      simpa [C, i.isLt] using h i i.isLt
  rw [he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _)).mp
  rw [toReal_finset_prod]
  change μRA.real (⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' C i) =
    ∏ i : Fin k, ρ.real (B i)
  rw [conditioned_subtree_event_product μ ν X hm hi hlaw hpos k hkpos C hC]
  simp_rw [child_conditioned_event_eq_whole μ ν X hm hi hlaw _ (hC _)]
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  change μA.real ((fun ω v => X v ω) ⁻¹' C i) = ρ.real (B i)
  rw [show C i = B i from dif_pos i.isLt]
  unfold ρ Measure.real
  rw [map_apply hmW (hB i)]

/-- In the zero-or-two example p0=1/3, p2=2/3, conditioning on extinction
gives masses 2/3 and 1/3. The conditional offspring mean is 2/3. -/
theorem conditional_zero_or_two_mean
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmass : ∀ k, ν.real {k} = zero_or_count_mass (1/3) 2 k) :
    (∀ k, (ProbabilityTheory.cond μ (eventual_extinction_event X)).real
      {ω | X [] ω = k} = zero_or_count_mass (2/3) 2 k) ∧
    (∫⁻ ω, (X [] ω : ℝ≥0∞) ∂(ProbabilityTheory.cond μ (eventual_extinction_event X))) = 2/3 := by
  have hq : μ.real (eventual_extinction_event X) = 1/2 := by
    rw [eventual_extinction_event_eq_union]
    exact (branching_zero_or_two_example μ ν X hm hi hlaw hmass).1
  let μA := ProbabilityTheory.cond μ (eventual_extinction_event X)
  haveI : IsProbabilityMeasure μA := cond_isProbabilityMeasure
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp (by rw [hq]; norm_num))
  have hpost : ∀ k, μA.real {ω | X [] ω = k} = zero_or_count_mass (2/3) 2 k := by
    intro k
    unfold μA
    rw [conditional_root_offspring_mass μ ν X hm hi hlaw k, hq, hmass]
    by_cases h0 : k = 0
    · subst k; norm_num [zero_or_count_mass]
    by_cases h2 : k = 2
    · subst k; norm_num [zero_or_count_mass]
    simp [zero_or_count_mass, h0, h2]
  refine ⟨hpost, ?_⟩
  change (∫⁻ ω, (X [] ω : ℝ≥0∞) ∂μA) = _
  rw [← lintegral_map (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))) (hm []),
    lintegral_countable']
  have hs : ∀ k, (μA.map (X []) {k}) = ENNReal.ofReal (zero_or_count_mass (2/3) 2 k) := by
    intro k
    rw [map_apply (hm []) (MeasurableSet.singleton _), ← hpost]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [hs]
  rw [tsum_eq_single 2]
  · norm_num [zero_or_count_mass, ENNReal.ofReal_div_of_pos, div_eq_mul_inv]
  · intro k hk
    by_cases h0 : k = 0
    · subst k; simp
    · simp [zero_or_count_mass, h0, hk]

end IndependentLabels
end MathLibrary.Probability.BranchingProcesses

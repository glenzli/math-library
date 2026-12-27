import MathLibrary.Probability.BranchingProcesses.ProbabilityGeneratingFunction
import Mathlib.Probability.Independence.InfinitePi

open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Labels are finite lists of child indices, starting with 0 rather than 1.
This is merely a reindexing of the textbook labels by subtracting one. -/
abbrev Label := List ℕ

/-- Retain the root in a singleton block and separate the labels of the
subtrees descending from each immediate child into disjoint blocks. -/
def BlockIndex : Option ℕ → Type
  | none => Unit
  | some _ => Label

def label_in_block : (i : Option ℕ) → BlockIndex i → Label
  | none, _ => []
  | some i, v => i :: v

private def split_label : Label → Sigma BlockIndex
  | [] => ⟨none, ()⟩
  | i :: v => ⟨some i, v⟩

private theorem label_in_block_injective :
    Function.Injective (fun v : Sigma BlockIndex => label_in_block v.1 v.2) := by
  apply Function.LeftInverse.injective (g := split_label)
  intro ⟨i,v⟩
  cases i with
  | none => cases v; rfl
  | some i => rfl

/-- The restriction to child labels with prefix i is itself a countable family
of offspring counts. -/
def child_family (x : Label → ℕ) (i : ℕ) : Label → ℕ :=
  fun v => x (i :: v)

/-- Actual generation size in a labeled family: one ancestor, and at the next
generation the sum of sizes of the finitely many child subtrees. -/
def generation_size : ℕ → (Label → ℕ) → ℕ
  | 0, _ => 1
  | n+1, x => ∑ i ∈ Finset.range (x []), generation_size n (child_family x i)


/-- The actual finite set of labels present at generation n. Every nonempty
label is uniquely distinguished by its first child index. -/
def generation_labels : ℕ → (Label → ℕ) → Finset Label
  | 0, _ => {[]}
  | n+1, x => (Finset.range (x [])).biUnion
      fun i => (generation_labels n (child_family x i)).image (List.cons i)

/-- Membership in the branching family: a prefix must be present and the
next child index must lie below the offspring count at that prefix. -/
def label_present : Label → (Label → ℕ) → Prop
  | [], _ => True
  | i :: v, x => i < x [] ∧ label_present v (child_family x i)

theorem mem_generation_labels (n : ℕ) (x : Label → ℕ) (v : Label) :
    v ∈ generation_labels n x ↔ v.length = n ∧ label_present v x := by
  induction n generalizing x v with
  | zero =>
    cases v <;> simp [generation_labels, label_present]
  | succ n ih =>
    cases v with
    | nil => simp [generation_labels]
    | cons i v =>
      simp [generation_labels, label_present, ih, and_comm, and_left_comm]

/-- The generation-size recursion is precisely the number of actual
length-n labels in the tree, not an independently assumed population law. -/
theorem card_generation_labels (n : ℕ) (x : Label → ℕ) :
    (generation_labels n x).card = generation_size n x := by
  induction n generalizing x with
  | zero => simp [generation_labels, generation_size]
  | succ n ih =>
    rw [generation_labels, generation_size, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro v hvi hvj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvi
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hvj
      exact hij (List.cons.inj hw).1.symm


/-- The presence definition agrees with appending one child index to a
present parent's label. -/
theorem label_present_append_child (v : Label) (i : ℕ) (x : Label → ℕ) :
    label_present (v ++ [i]) x ↔ label_present v x ∧ i < x v := by
  induction v generalizing x with
  | nil => simp [label_present]
  | cons j v ih => simp [label_present, ih, child_family, and_assoc]

/-- Population count is a genuine measurable random quantity on the space of
count labels. The variable number of child summands is handled by partitioning
into the measurable events of each possible root count. -/
theorem measurable_generation_size (n : ℕ) : Measurable (generation_size n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let f := fun k (x : Label → ℕ) =>
      ∑ i ∈ Finset.range k, generation_size n (child_family x i)
    have hf : ∀ k, Measurable (f k) := fun k =>
      Finset.measurable_sum _ fun i _ => ih.comp
        (measurable_pi_lambda _ fun v => measurable_pi_apply (i :: v))
    apply measurable_to_nat
    intro y
    have heq : generation_size (n+1) ⁻¹' {generation_size (n+1) y} =
        ⋃ k : ℕ, ({x : Label → ℕ | x [] = k} ∩
          (f k) ⁻¹' {generation_size (n+1) y}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      constructor
      · intro h
        exact ⟨x [], rfl, h⟩
      · rintro ⟨k, hk, h⟩
        change f (x []) x = _
        rw [hk]
        exact h
    rw [heq]
    refine MeasurableSet.iUnion fun k => ?_
    have heq : MeasurableSet {x : Label → ℕ | x [] = k} := by
      change MeasurableSet ((fun x : Label → ℕ => x []) ⁻¹' ({k} : Set ℕ))
      exact (MeasurableSet.singleton k).preimage (measurable_pi_apply ([] : Label))
    exact heq.inter ((MeasurableSet.singleton _).preimage (hf k))

def empty_generation (n : ℕ) : Set (Label → ℕ) :=
  {x | generation_size n x = 0}

theorem empty_generation_zero : empty_generation 0 = ∅ := by
  ext x
  simp [empty_generation, generation_size]

/-- The empty generation equals the disjoint union over the actual root count
of the events that every present child has an empty generation. -/
theorem empty_generation_succ (n : ℕ) :
    empty_generation (n+1) =
      ⋃ k : ℕ, ({x : Label → ℕ | x [] = k} ∩
        ⋂ i ∈ Finset.range k, (fun x => child_family x i) ⁻¹' empty_generation n) := by
  ext x
  simp only [empty_generation, mem_setOf_eq, generation_size, mem_iUnion, mem_inter_iff,
    mem_iInter, mem_preimage]
  constructor
  · intro h
    refine ⟨x [], rfl, ?_⟩
    exact Finset.sum_eq_zero_iff.mp h
  · rintro ⟨k, rfl, hk⟩
    exact Finset.sum_eq_zero hk

/-- At every finite generation, the extinction event is measurable in the
countable product of natural-number coordinates. -/
theorem measurableSet_empty_generation (n : ℕ) :
    MeasurableSet (empty_generation n) := by
  induction n with
  | zero => rw [empty_generation_zero]; exact MeasurableSet.empty
  | succ n ih =>
    rw [empty_generation_succ]
    apply MeasurableSet.iUnion
    intro k
    have heq : MeasurableSet {x : Label → ℕ | x [] = k} :=
      by
        change MeasurableSet ((fun x : Label → ℕ => x []) ⁻¹' ({k} : Set ℕ))
        exact (MeasurableSet.singleton k).preimage (measurable_pi_apply ([] : Label))
    refine heq.inter ?_
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact ih.preimage (measurable_pi_lambda _ fun v => measurable_pi_apply (i :: v))

theorem empty_generation_mono : Monotone empty_generation := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [empty_generation_zero]; exact empty_subset _
  | succ n ih =>
    rw [empty_generation_succ, empty_generation_succ]
    exact iUnion_mono fun k => inter_subset_inter_right _ <|
      iInter_mono fun i => iInter_mono fun _ => preimage_mono ih

section IndependentLabels

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def offspring_block (X : Label → Ω → ℕ) (i : Option ℕ) (ω : Ω) :
    BlockIndex i → ℕ :=
  fun j => X (label_in_block i j) ω

/-- The law of every block equals the product of the common coordinate law.
The assertion follows from independence of the original labels, not from
assuming independence of the random subtrees. -/
theorem offspring_block_law
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (i : Option ℕ) :
    μ.map (offspring_block X i) = infinitePi (fun _ : BlockIndex i => ν) := by
  have hinj : Function.Injective (label_in_block i) := by
    cases i with
    | none => intro x y _; cases x; cases y; rfl
    | some i => intro x y h; simpa [label_in_block] using h
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => hm (label_in_block i j))).mp
      (hi.precomp hinj)
  simpa only [offspring_block, Function.comp_apply, hlaw] using h

/-- All of the root and child blocks are independent because the coordinate
families are disjoint; dependent product currying turns the flat IID law into
the independent family of block laws. -/
theorem independent_offspring_blocks
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) :
    iIndepFun (offspring_block X) μ := by
  let Y : Sigma BlockIndex → Ω → ℕ := fun v => X (label_in_block v.1 v.2)
  have hy : iIndepFun Y μ := hi.precomp label_in_block_injective
  have hflat := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun v : Sigma BlockIndex => hm (label_in_block v.1 v.2))).mp hy
  have hflat' : μ.map (fun ω (v : Sigma BlockIndex) => Y v ω) =
      infinitePi (fun _ : Sigma BlockIndex => ν) := by
    simpa only [Y, hlaw] using hflat
  have hmB : ∀ i, Measurable (offspring_block X i) :=
    fun i => measurable_pi_lambda _ fun j => hm (label_in_block i j)
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hmB).2
  have hfun : (fun ω i j => offspring_block X i ω j) =
      (MeasurableEquiv.piCurry (fun (_ : Option ℕ) (_ : BlockIndex _) => ℕ)) ∘
      (fun ω (v : Sigma BlockIndex) => Y v ω) := rfl
  have hmY : Measurable (fun ω (v : Sigma BlockIndex) => Y v ω) :=
    measurable_pi_lambda _ fun v => hm (label_in_block v.1 v.2)
  rw [hfun, ← Measure.map_map (MeasurableEquiv.measurable _) hmY, hflat',
    infinitePi_map_piCurry (fun (_ : Option ℕ) (_ : BlockIndex _) => ν)]
  congr 1
  funext i
  exact (offspring_block_law μ ν X hm hi hlaw i).symm

/-- The offspring counts of a whole labeled family have the stated IID
product distribution. -/
theorem whole_family_law
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) :
    μ.map (fun ω v => X v ω) = infinitePi (fun _ : Label => ν) := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hi]
  congr 1
  funext v
  exact hlaw v


/-- The finite-generation event of the actual offspring family. -/
def branching_empty_event (X : Label → Ω → ℕ) (n : ℕ) : Set Ω :=
    (fun ω v => X v ω) ⁻¹' empty_generation n

theorem measurableSet_branching_empty_event (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (n : ℕ) :
    MeasurableSet (branching_empty_event X n) :=
  (measurableSet_empty_generation n).preimage (measurable_pi_lambda _ hm)

omit [MeasurableSpace Ω] in
theorem branching_empty_event_mono (X : Label → Ω → ℕ) :
    Monotone (branching_empty_event X) :=
  fun _ _ h => preimage_mono (empty_generation_mono h)

omit [MeasurableSpace Ω] in
theorem branching_empty_event_zero (X : Label → Ω → ℕ) :
    branching_empty_event X 0 = ∅ := by
  simp [branching_empty_event, empty_generation_zero]

private def block_test_set (n k : ℕ) (i : Option ℕ) : Set (BlockIndex i → ℕ) :=
  match i with
  | none => {f : Unit → ℕ | f () = k}
  | some _ => empty_generation n

private theorem measurableSet_block_test_set (n k : ℕ) (i : Option ℕ) :
    MeasurableSet (block_test_set n k i) := by
  cases i with
  | none =>
    change MeasurableSet ((fun x : Unit → ℕ => x ()) ⁻¹' ({k} : Set ℕ))
    exact (MeasurableSet.singleton k).preimage (measurable_pi_apply ())
  | some i => exact measurableSet_empty_generation n

private def block_test_indices (k : ℕ) : Finset (Option ℕ) :=
  insert none ((Finset.range k).image some)

omit [MeasurableSpace Ω] in
private theorem block_test_inter (X : Label → Ω → ℕ) (n k : ℕ) :
    (⋂ i ∈ block_test_indices k, offspring_block X i ⁻¹' block_test_set n k i) =
      {ω | X [] ω = k} ∩
        ⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' empty_generation n := by
  ext ω
  simp [block_test_indices, block_test_set]
  rfl

private theorem child_empty_measure
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n i : ℕ) :
    μ ((fun ω v => X (i :: v) ω) ⁻¹' empty_generation n) =
      μ (branching_empty_event X n) := by
  have hmch : Measurable (fun ω v => X (i :: v) ω) :=
    measurable_pi_lambda _ fun v => hm (i :: v)
  have hmwhole : Measurable (fun ω v => X v ω) := measurable_pi_lambda _ hm
  rw [branching_empty_event, ← map_apply hmch (measurableSet_empty_generation n),
    ← map_apply hmwhole (measurableSet_empty_generation n)]
  change μ.map (offspring_block X (some i)) (empty_generation n)
    = μ.map (fun ω v => X v ω) (empty_generation n)
  rw [offspring_block_law μ ν X hm hi hlaw, whole_family_law μ ν X hm hi hlaw]
  rfl

/-- The mass of the disjoint event with k children at the root and every
child subtree extinct at generation n is ν{k} times the k-th power of
one-subtree extinction mass. Both the independent groups and the identical
subtree law are derived from the IID original label family. -/
theorem measure_root_count_and_empty_children
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n k : ℕ) :
    μ ({ω | X [] ω = k} ∩
        ⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' empty_generation n) =
      ν {k} * μ (branching_empty_event X n)^k := by
  rw [← block_test_inter X n k,
    (independent_offspring_blocks μ ν X hm hi hlaw).measure_inter_preimage_eq_mul
      (block_test_indices k) (fun i _ => measurableSet_block_test_set n k i)]
  unfold block_test_indices
  rw [Finset.prod_insert (by simp), Finset.prod_image (by
    intro i _ j _ h
    exact Option.some.inj h)]
  have hroot : μ (offspring_block X none ⁻¹' block_test_set n k none) = ν {k} := by
    rw [← hlaw [], map_apply (hm []) (MeasurableSet.singleton k)]
    rfl
  rw [hroot]
  congr 1
  calc
    ∏ i ∈ Finset.range k, μ (offspring_block X (some i) ⁻¹' block_test_set n k (some i))
        = ∏ _i ∈ Finset.range k, μ (branching_empty_event X n) := by
          apply Finset.prod_congr rfl
          intro i hi'
          exact child_empty_measure μ ν X hm hi hlaw n i
    _ = _ := by simp

omit [MeasurableSpace Ω] in
private theorem branching_empty_event_succ_union (X : Label → Ω → ℕ) (n : ℕ) :
    branching_empty_event X (n+1) =
      ⋃ k : ℕ, ({ω | X [] ω = k} ∩
        ⋂ i ∈ Finset.range k, (fun ω v => X (i :: v) ω) ⁻¹' empty_generation n) := by
  rw [branching_empty_event, empty_generation_succ]
  ext ω
  simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_iInter]
  rfl

/-- The exact extinction probability recursion in ENNReal. The partition
ranges over every finite root count, with no common finite bound on counts. -/
theorem branching_extinction_mass_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (n : ℕ) :
    μ (branching_empty_event X (n+1)) =
      ∑' k : ℕ, ν {k} * μ (branching_empty_event X n)^k := by
  rw [branching_empty_event_succ_union]
  rw [measure_iUnion]
  · congr 1
    funext k
    exact measure_root_count_and_empty_children μ ν X hm hi hlaw n k
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hωi hωj
    exact hij (hωi.1.symm.trans hωj.1)
  · intro k
    refine ((MeasurableSet.singleton k).preimage (hm [])).inter ?_
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (measurableSet_empty_generation n).preimage
        (measurable_pi_lambda _ fun v => hm (i :: v))

/-- Convert the derived measure recursion to the real count-law generating
function of the preceding module. -/
theorem branching_extinction_probability_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (n : ℕ) :
    μ.real (branching_empty_event X (n+1)) =
      pgf (fun k => ν.real {k}) (μ.real (branching_empty_event X n)) := by
  unfold Measure.real pgf
  rw [branching_extinction_mass_succ μ ν X hm hi hlaw]
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (measure_ne_top ν {k})
    (ENNReal.pow_ne_top (measure_ne_top μ (branching_empty_event X n))))]
  congr 1
  funext k
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]

/-- The offspring-law mass sequence is genuinely normalized. -/
theorem offspring_mass_hasSum (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    HasSum (fun k => ν.real {k}) 1 := by
  let p := ν.toPMF
  have hnorm := ENNReal.hasSum_toReal p.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at hnorm
  exact hnorm


/-- Iteration at one stays at one for any offspring count law. The initial
extinction probability of a single ancestor is instead zero. -/
theorem pgf_iterate_one (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    (pgf (fun k => ν.real {k}))^[n] 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (pgf_properties (fun k => ENNReal.toReal_nonneg) (offspring_mass_hasSum ν)).2.2.2.2

/-- The actual branching-family probabilities equal the iterated generating
function applied to zero. No branching recurrence is assumed. -/
theorem branching_extinction_probability_iterate
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (n : ℕ) :
    μ.real (branching_empty_event X n) = (pgf (fun k => ν.real {k}))^[n] 0 := by
  rw [← extinction_iterates_eq_iterate]
  exact extinction_event_probability_eq_iterates μ _ _
    (by rw [branching_empty_event_zero]; simp)
    (branching_extinction_probability_succ μ ν X hm hi hlaw) n

/-- For the actual count-label family, eventual extinction has the least
fixed point of the offspring generating function as its probability. -/
theorem branching_eventual_extinction_least_fixed_point
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) :
    IsLeast {a : ℝ | a ∈ Icc 0 1 ∧ pgf (fun k => ν.real {k}) a = a}
      (μ.real (⋃ n, branching_empty_event X n)) := by
  exact (extinction_probability_least_fixed_point μ
    (fun k => ENNReal.toReal_nonneg) (offspring_mass_hasSum ν)
    (branching_empty_event X) (branching_empty_event_mono X)
    (by rw [branching_empty_event_zero]; simp)
    (branching_extinction_probability_succ μ ν X hm hi hlaw)).1


/-- Upper bounds satisfying f(a) ≤ a bound finite-generation probabilities and
eventual extinction in the actual, not merely recursively specified, family. -/
theorem branching_extinction_le_of_pgf_le
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    {a : ℝ} (ha : a ∈ Icc 0 1) (hle : pgf (fun k => ν.real {k}) a ≤ a) :
    (∀ n, μ.real (branching_empty_event X n) ≤ a) ∧
      μ.real (⋃ n, branching_empty_event X n) ≤ a := by
  exact extinction_event_probability_le_of_pgf_le μ
    (fun k => ENNReal.toReal_nonneg) (offspring_mass_hasSum ν) _
    (branching_empty_event_mono X) (by rw [branching_empty_event_zero]; simp)
    (branching_extinction_probability_succ μ ν X hm hi hlaw) ha hle

/-- The two strict bounds for the cubic generating function in the textbook
exercise, with the required method (iteration and monotone upper bound)
in the actual IID label model. -/
theorem branching_zero_or_three_extinction_bounds
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmass : ∀ k, ν.real {k} = zero_or_count_mass (1/5) 3 k) :
    1/5 < μ.real (⋃ n, branching_empty_event X n) ∧
      μ.real (⋃ n, branching_empty_event X n) < 1/4 := by
  apply zero_or_three_extinction_bounds μ _ (branching_empty_event_mono X)
    (by rw [branching_empty_event_zero]; simp)
  have heq : (fun k => ν.real {k}) = zero_or_count_mass (1/5) 3 := funext hmass
  have hrec := branching_extinction_probability_succ μ ν X hm hi hlaw
  rwa [heq] at hrec

/-- All numerical event probabilities in the zero-or-two example. The count
mass hypothesis specifies exactly the two stated masses and zero otherwise. -/
theorem branching_zero_or_two_example
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmass : ∀ k, ν.real {k} = zero_or_count_mass (1/3) 2 k) :
    μ.real (⋃ n, branching_empty_event X n) = 1/2 ∧
    μ.real ((⋃ n, branching_empty_event X n)ᶜ) = 1/2 ∧
    μ.real (branching_empty_event X 2) = 11/27 ∧
    μ.real ((⋃ n, branching_empty_event X n) \ branching_empty_event X 2) = 5/54 := by
  let A := branching_empty_event X
  have heq : (fun k => ν.real {k}) = zero_or_count_mass (1/3) 2 := funext hmass
  have hrec := branching_extinction_probability_succ μ ν X hm hi hlaw
  rw [heq] at hrec
  have hzero : μ.real (A 0) = 0 := by simp [A, branching_empty_event_zero]
  have hq := zero_or_two_extinction_probability μ A (branching_empty_event_mono X) hzero hrec
  have hA1 : μ.real (A 1) = 1/3 := by
    change μ.real (A (0+1)) = 1/3
    rw [hrec 0, hzero, pgf_zero_or_count_mass (hm := by decide)]
    norm_num
  have hA2 : μ.real (A 2) = 11/27 := by
    change μ.real (A (1+1)) = 11/27
    rw [hrec 1, hA1, pgf_zero_or_count_mass (hm := by decide)]
    norm_num
  change μ.real (⋃ n, A n) = 1/2 ∧ μ.real ((⋃ n, A n)ᶜ) = 1/2 ∧
    μ.real (A 2) = 11/27 ∧ μ.real ((⋃ n, A n) \ A 2) = 5/54
  refine ⟨hq, ?_, hA2, ?_⟩
  · rw [measureReal_compl (MeasurableSet.iUnion fun n => measurableSet_branching_empty_event X hm n),
      probReal_univ, hq]
    norm_num
  · rw [measureReal_diff (subset_iUnion A 2) (measurableSet_branching_empty_event X hm 2),
      hq, hA2]
    norm_num

end IndependentLabels
end MathLibrary.Probability.BranchingProcesses

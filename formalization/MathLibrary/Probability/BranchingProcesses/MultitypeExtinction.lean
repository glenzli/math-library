import MathLibrary.Probability.BranchingProcesses.LabeledGeneration
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- A typed count vector may have arbitrary dependence across types.
For each original label, the entire vector is sampled jointly. -/
abbrev TypeCounts (d : ℕ) := Fin d → ℕ
abbrev TypedChild (d : ℕ) := Σ _ : Fin d, ℕ
abbrev TypedLabel (d : ℕ) := List (TypedChild d)

/-- The realized type of a label is the last child's type, or the
specified ancestor type for the empty label. -/
def label_type {d : ℕ} (i : Fin d) : TypedLabel d → Fin d
  | [] => i
  | c::v => label_type c.1 v

/-- The children of a parent with offspring vector k, indexed by
type and child number within that type. -/
def typed_children {d : ℕ} (k : TypeCounts d) : Finset (TypedChild d) :=
  Finset.univ.sigma (fun j => Finset.range (k j))

def typed_child_family {d : ℕ} (x : TypedLabel d → TypeCounts d) (c : TypedChild d) :
    TypedLabel d → TypeCounts d := fun v => x (c::v)

/-- Actual total population at a generation, independent of the names of
the types. Branches use their own child-label restrictions. -/
def typed_generation_size {d : ℕ} : ℕ → (TypedLabel d → TypeCounts d) → ℕ
  | 0, _ => 1
  | n+1, x => ∑ c ∈ typed_children (x []), typed_generation_size n (typed_child_family x c)

/-- Actual population of type j at generation n from one ancestor of
type i. The recursion counts every present child under its own type. -/
def typed_generation_count {d : ℕ} : ℕ → Fin d →
    (TypedLabel d → TypeCounts d) → Fin d → ℕ
  | 0, i, _, j => if i=j then 1 else 0
  | n+1, _, x, j => ∑ c ∈ typed_children (x []),
      typed_generation_count n c.1 (typed_child_family x c) j

theorem typed_generation_count_sum {d : ℕ} (n : ℕ) (i : Fin d)
    (x : TypedLabel d → TypeCounts d) :
    (∑ j : Fin d, typed_generation_count n i x j) = typed_generation_size n x := by
  induction n generalizing i x with
  | zero => simp [typed_generation_count,typed_generation_size]
  | succ n ih =>
    simp only [typed_generation_count,typed_generation_size]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => ih c.1 _

def typed_empty_generation {d : ℕ} (n : ℕ) : Set (TypedLabel d → TypeCounts d) :=
  {x | typed_generation_size n x = 0}

theorem typed_empty_generation_iff_all_zero {d : ℕ} (n : ℕ) (i : Fin d)
    (x : TypedLabel d → TypeCounts d) :
    x ∈ typed_empty_generation n ↔ ∀ j, typed_generation_count n i x j = 0 := by
  rw [typed_empty_generation,Set.mem_setOf_eq,← typed_generation_count_sum n i x]
  simp [Finset.sum_eq_zero_iff]

theorem typed_empty_generation_zero {d : ℕ} : typed_empty_generation (d:=d) 0 = ∅ := by
  ext x
  simp [typed_empty_generation,typed_generation_size]

/-- Empty generation in the actual typed tree is a disjoint root-vector
partition of simultaneous empty subtrees. -/
theorem typed_empty_generation_succ {d : ℕ} (n : ℕ) :
    typed_empty_generation (d:=d) (n+1) =
      ⋃ k : TypeCounts d, ({x : TypedLabel d → TypeCounts d | x [] = k} ∩
        ⋂ c ∈ typed_children k, (fun x => typed_child_family x c) ⁻¹' typed_empty_generation n) := by
  ext x
  simp only [typed_empty_generation,Set.mem_setOf_eq,typed_generation_size,Set.mem_iUnion,
    Set.mem_inter_iff,Set.mem_iInter,Set.mem_preimage]
  constructor
  · intro h
    exact ⟨x [],rfl,Finset.sum_eq_zero_iff.mp h⟩
  · rintro ⟨k,rfl,h⟩
    exact Finset.sum_eq_zero h

theorem measurableSet_typed_empty_generation {d : ℕ} (n : ℕ) :
    MeasurableSet (typed_empty_generation (d:=d) n) := by
  induction n with
  | zero => rw [typed_empty_generation_zero]; exact MeasurableSet.empty
  | succ n ih =>
    rw [typed_empty_generation_succ]
    refine MeasurableSet.iUnion fun k : TypeCounts d => ?_
    refine ((MeasurableSet.singleton k).preimage (measurable_pi_apply ([] : TypedLabel d))).inter ?_
    refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ => ?_
    exact ih.preimage (measurable_pi_lambda _ fun v => measurable_pi_apply (c::v))

theorem typed_empty_generation_mono {d : ℕ} :
    Monotone (typed_empty_generation (d:=d)) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [typed_empty_generation_zero]; exact empty_subset _
  | succ n ih =>
    rw [typed_empty_generation_succ,typed_empty_generation_succ]
    exact iUnion_mono fun k => inter_subset_inter_right _ <|
      iInter_mono fun c => iInter_mono fun _ => preimage_mono ih

/-- Canonical labeled probability model for a single type-i ancestor.
The offspring vector at each potential vertex has its type's full law.
Only independence across vertices is imposed, never across vector entries. -/
noncomputable def typed_tree_measure {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d) :
    Measure (TypedLabel d → TypeCounts d) :=
  infinitePi (fun v => ν (label_type i v))

instance typed_tree_probability {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d) :
    IsProbabilityMeasure (typed_tree_measure ν i) := by unfold typed_tree_measure; infer_instance

theorem typed_tree_coordinate_law {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d) (v : TypedLabel d) :
    (typed_tree_measure ν i).map (fun x => x v) = ν (label_type i v) :=
  infinitePi_map_eval _ v

theorem typed_tree_independent_coordinates {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d) :
    iIndepFun (fun v : TypedLabel d => fun x : TypedLabel d → TypeCounts d => x v)
      (typed_tree_measure ν i) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun v => measurable_pi_apply v)).mpr
  change (typed_tree_measure ν i).map (fun x => x) =
    infinitePi (fun v => (typed_tree_measure ν i).map (fun x => x v))
  rw [Measure.map_id']
  simp_rw [typed_tree_coordinate_law]
  rfl

/-- The countably many coordinates of each subtree and the one root
coordinate occupy disjoint blocks of labels. -/
def TypedBlockIndex {d : ℕ} : Option (TypedChild d) → Type
  | none => Unit
  | some _ => TypedLabel d

def typed_label_in_block {d : ℕ} (b : Option (TypedChild d)) : TypedBlockIndex b → TypedLabel d :=
  match b with
  | none => fun _ => []
  | some c => fun v => c::v

private def typed_split_label {d : ℕ} : TypedLabel d → Sigma (TypedBlockIndex (d:=d))
  | [] => ⟨none,()⟩
  | c::v => ⟨some c,v⟩

private theorem typed_label_in_block_injective {d : ℕ} :
    Function.Injective (fun v : Sigma (TypedBlockIndex (d:=d)) =>
      typed_label_in_block v.1 v.2) := by
  apply Function.LeftInverse.injective (g := typed_split_label)
  intro ⟨b,v⟩
  cases b with
  | none => cases v; rfl
  | some c => rfl

section IndependentTypedLabels

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {d : ℕ}

def typed_offspring_block (X : TypedLabel d → Ω → TypeCounts d)
    (b : Option (TypedChild d)) (ω : Ω) : TypedBlockIndex b → TypeCounts d :=
  fun v => X (typed_label_in_block b v) ω

theorem typed_offspring_block_law
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v))
    (b : Option (TypedChild d)) :
    μ.map (typed_offspring_block X b) =
      infinitePi (fun v : TypedBlockIndex b => ν (label_type i (typed_label_in_block b v))) := by
  have hinj : Function.Injective (typed_label_in_block b) := by
    cases b with
    | none => intro x y _; cases x; cases y; rfl
    | some c => intro x y h; simpa [typed_label_in_block] using h
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun v => hm (typed_label_in_block b v))).mp
    (hi.precomp hinj)
  simpa only [typed_offspring_block,Function.comp_apply,hlaw] using h

/-- Root and all possible child-subtree coordinate blocks are independent,
derived from the original type-specific vertex laws. -/
theorem independent_typed_offspring_blocks
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v)) :
    iIndepFun (typed_offspring_block X) μ := by
  let Y : Sigma (TypedBlockIndex (d:=d)) → Ω → TypeCounts d :=
    fun v => X (typed_label_in_block v.1 v.2)
  have hy : iIndepFun Y μ := hi.precomp typed_label_in_block_injective
  have hflat := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun v : Sigma (TypedBlockIndex (d:=d)) => hm (typed_label_in_block v.1 v.2))).mp hy
  have hflat' : μ.map (fun ω v => Y v ω) =
      infinitePi (fun v : Sigma (TypedBlockIndex (d:=d)) =>
        ν (label_type i (typed_label_in_block v.1 v.2))) := by
    simpa only [Y,hlaw] using hflat
  have hmB : ∀ b, Measurable (typed_offspring_block X b) :=
    fun b => measurable_pi_lambda _ fun v => hm (typed_label_in_block b v)
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hmB).2
  have hfun : (fun ω b v => typed_offspring_block X b ω v) =
      (MeasurableEquiv.piCurry (fun (_ : Option (TypedChild d)) (_ : TypedBlockIndex _) => TypeCounts d)) ∘
        (fun ω (v : Sigma (TypedBlockIndex (d:=d))) => Y v ω) := rfl
  have hmY : Measurable (fun ω (v : Sigma (TypedBlockIndex (d:=d))) => Y v ω) :=
    measurable_pi_lambda _ fun v => hm (typed_label_in_block v.1 v.2)
  rw [hfun,← Measure.map_map (MeasurableEquiv.measurable _) hmY,hflat',
    infinitePi_map_piCurry (fun (b : Option (TypedChild d)) (v : TypedBlockIndex b) =>
      ν (label_type i (typed_label_in_block b v)))]
  congr 1
  funext b
  exact (typed_offspring_block_law μ ν i X hm hi hlaw b).symm

/-- Every actual child block has its own type-rooted canonical tree law. -/
theorem typed_child_block_law
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v))
    (c : TypedChild d) :
    μ.map (fun ω v => X (c::v) ω) = typed_tree_measure ν c.1 :=
  typed_offspring_block_law μ ν i X hm hi hlaw (some c)

end IndependentTypedLabels

/-- Actual finite-generation extinction vector for the type-dependent
single-ancestor canonical models. -/
noncomputable def typed_extinction_at {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (n : ℕ) (i : Fin d) : ℝ≥0∞ :=
  typed_tree_measure ν i (typed_empty_generation n)

/-- Probability vector of actual eventual extinction. -/
noncomputable def typed_eventual_extinction {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d) : ℝ≥0∞ :=
  typed_tree_measure ν i (⋃ n, typed_empty_generation n)

/-- Multivariate generating function of a type-i offspring count vector.
All entries of that vector are integrated jointly. In particular it is
not the product of the separate marginal generating functions. -/
noncomputable def typed_offspring_pgf {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (s : Fin d → ℝ≥0∞) (i : Fin d) : ℝ≥0∞ :=
  ∫⁻ k, ∏ j : Fin d, s j ^ k j ∂ν i

theorem typed_offspring_pgf_eq_tsum {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (s : Fin d → ℝ≥0∞) (i : Fin d) :
    typed_offspring_pgf ν s i = ∑' k : TypeCounts d, ν i {k} * ∏ j : Fin d, s j ^ k j := by
  rw [typed_offspring_pgf,lintegral_countable']
  simp_rw [mul_comm]

theorem typed_extinction_at_zero {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] : typed_extinction_at ν 0 = 0 := by
  funext i
  simp [typed_extinction_at,typed_empty_generation_zero]

theorem typed_extinction_at_mono {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] : Monotone (typed_extinction_at ν) :=
  fun _ _ h _i => measure_mono (typed_empty_generation_mono h)

theorem typed_extinction_at_le_one {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (n : ℕ) : typed_extinction_at ν n ≤ 1 :=
  fun _i => prob_le_one

section TypedRootPartition

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {d : ℕ}

private def typed_block_test_set (n : ℕ) (k : TypeCounts d)
    (b : Option (TypedChild d)) : Set (TypedBlockIndex b → TypeCounts d) :=
  match b with
  | none => {f : Unit → TypeCounts d | f () = k}
  | some _ => typed_empty_generation n

private theorem measurableSet_typed_block_test_set (n : ℕ) (k : TypeCounts d)
    (b : Option (TypedChild d)) :
    MeasurableSet (typed_block_test_set n k b) := by
  cases b with
  | none => exact (MeasurableSet.singleton k).preimage (measurable_pi_apply ())
  | some c => exact measurableSet_typed_empty_generation n

private def typed_block_test_indices (k : TypeCounts d) : Finset (Option (TypedChild d)) :=
  insert none ((typed_children k).image some)

omit [MeasurableSpace Ω] in
private theorem typed_block_test_inter (X : TypedLabel d → Ω → TypeCounts d)
    (n : ℕ) (k : TypeCounts d) :
    (⋂ b ∈ typed_block_test_indices k,
      typed_offspring_block X b ⁻¹' typed_block_test_set n k b) =
      {ω | X [] ω = k} ∩
      ⋂ c ∈ typed_children k, (fun ω v => X (c::v) ω) ⁻¹' typed_empty_generation n := by
  ext ω
  simp [typed_block_test_indices,typed_block_test_set]
  constructor
  · rintro ⟨hr,hch⟩
    refine ⟨hr,?_⟩
    rintro ⟨j,l⟩ hc
    exact hch (some ⟨j,l⟩) j l hc rfl
  · rintro ⟨hr,hch⟩
    refine ⟨hr,?_⟩
    rintro b j l hc rfl
    exact hch ⟨j,l⟩ hc

private theorem typed_child_empty_measure
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v))
    (n : ℕ) (c : TypedChild d) :
    μ ((fun ω v => X (c::v) ω) ⁻¹' typed_empty_generation n) =
      typed_extinction_at ν n c.1 := by
  rw [← map_apply (measurable_pi_lambda _ fun v => hm (c::v)) (measurableSet_typed_empty_generation n),
    typed_child_block_law μ ν i X hm hi hlaw c]
  rfl

/-- Root offspring vector k and all its realized child trees empty at
generation n have the joint product probability with type-specific masses.
The product is over present children, not over independent coordinates
of the root's offspring vector. -/
theorem measure_typed_root_and_empty_children
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v))
    (n : ℕ) (k : TypeCounts d) :
    μ ({ω | X [] ω = k} ∩
        ⋂ c ∈ typed_children k, (fun ω v => X (c::v) ω) ⁻¹' typed_empty_generation n) =
      ν i {k} * ∏ j : Fin d, typed_extinction_at ν n j ^ k j := by
  rw [← typed_block_test_inter X n k,
    (independent_typed_offspring_blocks μ ν i X hm hi hlaw).measure_inter_preimage_eq_mul
      (typed_block_test_indices k) (fun b _ => measurableSet_typed_block_test_set n k b)]
  unfold typed_block_test_indices
  rw [Finset.prod_insert (by simp),Finset.prod_image (by intro a _ b _ h; exact Option.some.inj h)]
  have hroot : μ (typed_offspring_block X none ⁻¹' typed_block_test_set n k none) = ν i {k} := by
    have hl := hlaw []
    change μ.map (X []) = ν i at hl
    rw [← hl,map_apply (hm []) (MeasurableSet.singleton k)]
    rfl
  rw [hroot]
  congr 1
  calc
    ∏ c ∈ typed_children k, μ (typed_offspring_block X (some c) ⁻¹' typed_block_test_set n k (some c))
        = ∏ c ∈ typed_children k, typed_extinction_at ν n c.1 := by
          apply Finset.prod_congr rfl
          intro c _
          exact typed_child_empty_measure μ ν i X hm hi hlaw n c
    _ = _ := by
      rw [typed_children,Finset.prod_sigma]
      simp

/-- On any probability space with independent original typed label
vectors of the right laws, the actual root partition gives the exact
next-generation extinction probability. -/
theorem typed_empty_probability_succ
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v)) (n : ℕ) :
    μ ((fun ω v => X v ω) ⁻¹' typed_empty_generation (n+1)) =
      typed_offspring_pgf ν (typed_extinction_at ν n) i := by
  rw [typed_empty_generation_succ]
  have he : (fun ω v => X v ω) ⁻¹'
      (⋃ k : TypeCounts d, ({x : TypedLabel d → TypeCounts d | x [] = k} ∩
        ⋂ c ∈ typed_children k, (fun x => typed_child_family x c) ⁻¹' typed_empty_generation n)) =
      ⋃ k : TypeCounts d, ({ω | X [] ω = k} ∩
        ⋂ c ∈ typed_children k, (fun ω v => X (c::v) ω) ⁻¹' typed_empty_generation n) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_iInter]
    rfl
  rw [he,measure_iUnion,typed_offspring_pgf_eq_tsum]
  · congr 1
    funext k
    exact measure_typed_root_and_empty_children μ ν i X hm hi hlaw n k
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro ω hk hl
    exact hkl (hk.1.symm.trans hl.1)
  · intro k
    refine ((MeasurableSet.singleton k).preimage (hm [])).inter ?_
    exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
      (measurableSet_typed_empty_generation n).preimage (measurable_pi_lambda _ fun v => hm (c::v))

end TypedRootPartition

/-- True multitype extinction recursion, not an assumed recursion. -/
theorem typed_extinction_at_succ {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (n : ℕ) :
    typed_extinction_at ν (n+1) = typed_offspring_pgf ν (typed_extinction_at ν n) := by
  funext i
  exact typed_empty_probability_succ (typed_tree_measure ν i) ν i
    (fun v x => x v) (fun v => measurable_pi_apply v) (typed_tree_independent_coordinates ν i)
    (typed_tree_coordinate_law ν i) n

theorem typed_extinction_at_iterate {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (n : ℕ) :
    typed_extinction_at ν n = (typed_offspring_pgf ν)^[n] 0 := by
  induction n with
  | zero => simp [typed_extinction_at_zero]
  | succ n ih => rw [typed_extinction_at_succ,ih,Function.iterate_succ_apply']

/-- Monotonicity of the joint offspring PGF uses the entire offspring
vector and is coordinatewise on the nonnegative extended cube. -/
theorem typed_offspring_pgf_mono {d : ℕ} (ν : Fin d → Measure (TypeCounts d)) :
    Monotone (typed_offspring_pgf ν) := by
  intro s t h i
  apply lintegral_mono
  intro k
  exact Finset.prod_le_prod (fun _ _ => zero_le _) (fun j _ => pow_le_pow_left' (h j) (k j))

theorem typed_offspring_pgf_le_one {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] {s : Fin d → ℝ≥0∞} (hs : s ≤ 1) :
    typed_offspring_pgf ν s ≤ 1 := by
  have h := typed_offspring_pgf_mono ν hs
  have h1 : typed_offspring_pgf ν 1 = 1 := by
    funext i
    simp [typed_offspring_pgf]
  rw [h1] at h
  exact h

private theorem iSup_mul_synchronized (a b : ℕ → ℝ≥0∞)
    (ha : Monotone a) (hb : Monotone b) :
    (⨆ n,a n)*(⨆ n,b n) = ⨆ n,a n*b n := by
  apply le_antisymm
  · rw [ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    refine iSup_le fun m => iSup_le fun n => ?_
    have h : a m*b n ≤ a (max m n)*b (max m n) :=
      mul_le_mul' (ha (le_max_left _ _)) (hb (le_max_right _ _))
    exact h.trans (le_iSup (fun k => a k*b k) (max m n))
  · exact iSup_le fun n => mul_le_mul' (le_iSup a n) (le_iSup b n)

private theorem iSup_finset_prod_synchronized {ι : Type*} (s : Finset ι)
    (a : ι → ℕ → ℝ≥0∞) (ha : ∀ i, Monotone (a i)) :
    (∏ i ∈ s, ⨆ n,a i n) = ⨆ n, ∏ i ∈ s, a i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    rw [ih,iSup_mul_synchronized _ _ (ha i)]
    exact fun m n h => Finset.prod_le_prod (fun _ _ => zero_le _) (fun j _ => ha j h)

/-- The joint PGF preserves increasing suprema by synchronized finite
powers and products followed by monotone convergence. This suffices
for the fixed-point argument and requires no finite-moment estimate. -/
theorem typed_offspring_pgf_iSup {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (s : ℕ → Fin d → ℝ≥0∞) (hs : Monotone s) (i : Fin d) :
    typed_offspring_pgf ν (fun j => ⨆ n,s n j) i =
      ⨆ n,typed_offspring_pgf ν (s n) i := by
  unfold typed_offspring_pgf
  have he (k : TypeCounts d) :
      (∏ j : Fin d, (⨆ n,s n j)^k j) = ⨆ n, ∏ j : Fin d, s n j ^ k j := by
    simp_rw [ENNReal.iSup_pow]
    exact iSup_finset_prod_synchronized Finset.univ (fun j n => s n j ^ k j)
      (fun j m n h => pow_le_pow_left' (hs h j) _)
  simp_rw [he]
  exact lintegral_iSup (fun n => measurable_of_countable fun k : TypeCounts d =>
    ∏ j : Fin d, s n j ^ k j) (fun m n h k =>
    Finset.prod_le_prod (fun _ _ => zero_le _) (fun j _ => pow_le_pow_left' (hs h j) _))

/-- Continuity of measure from below identifies the supremum of true
finite-generation extinction masses with actual eventual extinction. -/
theorem typed_eventual_extinction_eq_iSup {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d) :
    typed_eventual_extinction ν i = ⨆ n, typed_extinction_at ν n i := by
  exact typed_empty_generation_mono.measure_iUnion

theorem typed_extinction_at_tendsto {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d) :
    Tendsto (fun n => typed_extinction_at ν n i) atTop (𝓝 (typed_eventual_extinction ν i)) := by
  rw [typed_eventual_extinction_eq_iSup]
  exact tendsto_atTop_iSup (fun _ _ h => typed_extinction_at_mono ν h i)

theorem typed_eventual_extinction_fixed {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] :
    typed_offspring_pgf ν (typed_eventual_extinction ν) = typed_eventual_extinction ν := by
  funext i
  have he : typed_eventual_extinction ν = fun j => ⨆ n, typed_extinction_at ν n j :=
    funext (typed_eventual_extinction_eq_iSup ν)
  rw [he,typed_offspring_pgf_iSup ν _ (typed_extinction_at_mono ν)]
  simp_rw [← typed_extinction_at_succ]
  apply le_antisymm
  · exact iSup_le fun n => le_iSup (fun n => typed_extinction_at ν n i) (n+1)
  · refine iSup_le fun n => ?_
    exact (typed_extinction_at_mono ν (Nat.le_succ n) i).trans
      (le_iSup (fun n => typed_extinction_at ν (n+1) i) n)

/-- The actual extinction vector is the coordinatewise least fixed point
of the joint multitype PGF in the unit cube. No irreducibility, finite
mean, or independence within a single parent's count vector is needed. -/
theorem typed_eventual_extinction_least_fixed_point {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] :
    IsLeast {s : Fin d → ℝ≥0∞ | s ≤ 1 ∧ typed_offspring_pgf ν s = s}
      (typed_eventual_extinction ν) := by
  refine ⟨⟨fun i => prob_le_one, typed_eventual_extinction_fixed ν⟩,?_⟩
  intro s hs
  change s ≤ 1 ∧ typed_offspring_pgf ν s = s at hs
  have hiter : ∀ n, typed_extinction_at ν n ≤ s := by
    intro n
    induction n with
    | zero => rw [typed_extinction_at_zero]; exact fun i => zero_le _
    | succ n ih => rw [typed_extinction_at_succ,← hs.2]; exact typed_offspring_pgf_mono ν ih
  intro i
  rw [typed_eventual_extinction_eq_iSup]
  exact iSup_le fun n => hiter n i

/-- The canonical model is the full law of any independent typed count
label realization with the correct type-specific vector marginals. -/
theorem typed_whole_family_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v)) :
    μ.map (fun ω v => X v ω) = typed_tree_measure ν i := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hi]
  simp_rw [hlaw]
  rfl

theorem typed_empty_probability_eq_canonical {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v)) (n : ℕ) :
    μ ((fun ω v => X v ω) ⁻¹' typed_empty_generation n) = typed_extinction_at ν n i := by
  rw [← map_apply (measurable_pi_lambda _ hm) (measurableSet_typed_empty_generation n),
    typed_whole_family_law μ ν i X hm hi hlaw]
  rfl

theorem typed_eventual_probability_eq_canonical {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d)
    (X : TypedLabel d → Ω → TypeCounts d) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν (label_type i v)) :
    μ ((fun ω v => X v ω) ⁻¹' (⋃ n,typed_empty_generation n)) = typed_eventual_extinction ν i := by
  rw [← map_apply (measurable_pi_lambda _ hm)
    (MeasurableSet.iUnion fun n => measurableSet_typed_empty_generation n),
    typed_whole_family_law μ ν i X hm hi hlaw]
  rfl

/-- The ordinary real-valued multivariate PGF in the textbook. -/
noncomputable def typed_real_offspring_pgf {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (s : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑' k : TypeCounts d, (ν i {k}).toReal * ∏ j : Fin d, s j ^ k j

theorem typed_real_offspring_pgf_eq_toReal {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)]
    {s : Fin d → ℝ} (hs : 0 ≤ s) (i : Fin d) :
    typed_real_offspring_pgf ν s i =
      (typed_offspring_pgf ν (fun j => ENNReal.ofReal (s j)) i).toReal := by
  rw [typed_offspring_pgf_eq_tsum,ENNReal.tsum_toReal_eq]
  · unfold typed_real_offspring_pgf
    congr 1
    funext k
    rw [ENNReal.toReal_mul,ENNReal.toReal_prod]
    simp_rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (hs _)]
  · intro k
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.prod_ne_top fun j _ =>
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- The multivariate real PGF is continuous on the full closed unit
cube, including a coordinate equal to zero. The dominating mass
sequence is the normalized joint count-vector law. -/
theorem typed_real_offspring_pgf_continuousOn {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] :
    ContinuousOn (typed_real_offspring_pgf ν) (Set.Icc 0 1) := by
  apply continuousOn_pi.mpr
  intro i
  unfold typed_real_offspring_pgf
  apply continuousOn_tsum (u := fun k : TypeCounts d => (ν i {k}).toReal)
    (f := fun k (s : Fin d → ℝ) => (ν i {k}).toReal * ∏ j : Fin d, s j ^ k j)
  · intro k
    exact (continuous_const.mul (continuous_finset_prod Finset.univ
      (fun j _ => (continuous_apply j).pow (k j)))).continuousOn
  · have h := ENNReal.hasSum_toReal (ν i).toPMF.tsum_coe_ne_top
    exact (by simpa only [Measure.toPMF_apply] using h.summable)
  · intro k s hs
    have hp : 0 ≤ ∏ j : Fin d,s j ^ k j :=
      Finset.prod_nonneg fun j _ => pow_nonneg (hs.1 j) _
    have hle : (∏ j : Fin d,s j ^ k j) ≤ 1 :=
      Finset.prod_le_one (fun j _ => pow_nonneg (hs.1 j) _) (fun j _ => pow_le_one₀ (hs.1 j) (hs.2 j))
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hp)]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle

/-- Actual ordinary real extinction probabilities. -/
noncomputable def typed_real_extinction_at {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)]
    (n : ℕ) (i : Fin d) : ℝ := (typed_extinction_at ν n i).toReal

noncomputable def typed_real_eventual_extinction {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)]
    (i : Fin d) : ℝ := (typed_eventual_extinction ν i).toReal

private theorem typed_extinction_at_ne_top {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)]
    (n : ℕ) (i : Fin d) : typed_extinction_at ν n i ≠ ∞ :=
  ne_of_lt ((typed_extinction_at_le_one ν n i).trans_lt ENNReal.one_lt_top)

theorem typed_real_extinction_at_iterate {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ j, IsProbabilityMeasure (ν j)] (n : ℕ) :
    typed_real_extinction_at ν n = (typed_real_offspring_pgf ν)^[n] 0 := by
  induction n with
  | zero =>
    funext i
    have h := congrFun (typed_extinction_at_zero ν) i
    simp [typed_real_extinction_at,h]
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    funext i
    change (typed_extinction_at ν (n+1) i).toReal = typed_real_offspring_pgf ν
      (fun j => (typed_extinction_at ν n j).toReal) i
    rw [typed_real_offspring_pgf_eq_toReal ν (fun _ => ENNReal.toReal_nonneg)]
    simp_rw [ENNReal.ofReal_toReal (typed_extinction_at_ne_top ν n _)]
    rw [typed_extinction_at_succ]

private theorem typed_eventual_extinction_le_one {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] :
    typed_eventual_extinction ν ≤ 1 := fun _i => prob_le_one

private theorem typed_eventual_extinction_ne_top {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] (i : Fin d) :
    typed_eventual_extinction ν i ≠ ∞ :=
  ne_of_lt ((typed_eventual_extinction_le_one ν i).trans_lt ENNReal.one_lt_top)

/-- Real unit-cube formulation of the exact textbook least-fixed-point
result, obtained from the genuine probability measures. -/
theorem typed_real_eventual_extinction_least_fixed_point {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] :
    IsLeast {s : Fin d → ℝ | s ∈ Set.Icc 0 1 ∧ typed_real_offspring_pgf ν s = s}
      (typed_real_eventual_extinction ν) := by
  have hq := typed_eventual_extinction_least_fixed_point ν
  refine ⟨⟨⟨fun _ => ENNReal.toReal_nonneg,fun i => ?_⟩,?_⟩,?_⟩
  · change (typed_eventual_extinction ν i).toReal ≤ 1
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (typed_eventual_extinction_le_one ν i)).trans (by simp)
  · funext i
    change typed_real_offspring_pgf ν (fun j => (typed_eventual_extinction ν j).toReal) i =
      (typed_eventual_extinction ν i).toReal
    rw [typed_real_offspring_pgf_eq_toReal ν (fun _ => ENNReal.toReal_nonneg)]
    simp_rw [ENNReal.ofReal_toReal (typed_eventual_extinction_ne_top ν _)]
    rw [typed_eventual_extinction_fixed]
  · intro s hs
    change s ∈ Set.Icc 0 1 ∧ typed_real_offspring_pgf ν s = s at hs
    let t : Fin d → ℝ≥0∞ := fun j => ENNReal.ofReal (s j)
    have ht : t ≤ 1 := fun j => ENNReal.ofReal_le_one.mpr (hs.1.2 j)
    have hF : typed_offspring_pgf ν t = t := by
      funext i
      have he := congrFun hs.2 i
      rw [typed_real_offspring_pgf_eq_toReal ν hs.1.1] at he
      change (typed_offspring_pgf ν t i).toReal = s i at he
      have hh : typed_offspring_pgf ν t i ≠ ∞ :=
        ne_of_lt ((typed_offspring_pgf_le_one ν ht i).trans_lt ENNReal.one_lt_top)
      rw [← ENNReal.ofReal_toReal hh,he]
    have hle := hq.2 (show t ∈ {s : Fin d → ℝ≥0∞ | s ≤ 1 ∧ typed_offspring_pgf ν s = s} from ⟨ht,hF⟩)
    intro i
    change (typed_eventual_extinction ν i).toReal ≤ s i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle i)).trans_eq
      (ENNReal.toReal_ofReal (hs.1.1 i))

theorem typed_real_extinction_at_tendsto {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ j, IsProbabilityMeasure (ν j)] :
    Tendsto (typed_real_extinction_at ν) atTop (𝓝 (typed_real_eventual_extinction ν)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact (ENNReal.tendsto_toReal (typed_eventual_extinction_ne_top ν i)).comp
    (typed_extinction_at_tendsto ν i)

end MathLibrary.Probability.BranchingProcesses

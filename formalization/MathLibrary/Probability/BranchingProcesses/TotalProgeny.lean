import MathLibrary.Probability.BranchingProcesses.CriticalYaglom
import MathLibrary.Probability.BranchingProcesses.ConditionalExtinction

open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- The total number of present vertices up to and including generation r. -/
def cumulative_size (r : ℕ) (x : Label → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (r+1), generation_size j x

theorem cumulative_size_zero (x : Label → ℕ) : cumulative_size 0 x = 1 := by
  simp [cumulative_size, generation_size]

theorem cumulative_size_succ (r : ℕ) (x : Label → ℕ) :
    cumulative_size (r+1) x =
      1 + ∑ i ∈ Finset.range (x []), cumulative_size r (child_family x i) := by
  rw [cumulative_size, Finset.sum_range_succ']
  simp only [generation_size]
  rw [Finset.sum_comm]
  simp [cumulative_size, add_comm]

theorem cumulative_size_mono (x : Label → ℕ) : Monotone (fun r => cumulative_size r x) := by
  apply monotone_nat_of_le_succ
  intro r
  change cumulative_size r x ≤ cumulative_size (r+1) x
  unfold cumulative_size
  rw [Finset.sum_range_succ (fun j => generation_size j x) (r+1)]
  exact Nat.le_add_right _ _

theorem measurable_cumulative_size (r : ℕ) : Measurable (cumulative_size r) :=
  Finset.measurable_sum _ fun j _ => measurable_generation_size j

/-- The extended total population includes all generations, and is infinite
exactly on paths of nonextinction. -/
noncomputable def total_progeny (x : Label → ℕ) : ℝ≥0∞ :=
  ⨆ r, (cumulative_size r x : ℝ≥0∞)

theorem measurable_total_progeny : Measurable total_progeny :=
  Measurable.iSup fun r => (measurable_of_countable fun n : ℕ => (n:ℝ≥0∞)).comp
    (measurable_cumulative_size r)

theorem total_progeny_ge_one (x : Label → ℕ) : 1 ≤ total_progeny x := by
  have h := le_iSup (fun r => (cumulative_size r x : ℝ≥0∞)) 0
  simpa [total_progeny,cumulative_size_zero] using h

private theorem cumulative_size_stable (x : Label → ℕ) {r j : ℕ}
    (h : x ∈ empty_generation r) (hrj : r ≤ j) :
    cumulative_size j x = cumulative_size r x := by
  symm
  unfold cumulative_size
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i hi hn
  have hri : r ≤ i := by
    simp only [Finset.mem_range, not_lt] at hn
    omega
  exact empty_generation_mono hri h

/-- Once an empty generation is reached, the actual extended total size is
exactly that finite cumulative count. -/
theorem total_progeny_eq_cumulative_of_empty (x : Label → ℕ) (r : ℕ)
    (h : x ∈ empty_generation r) :
    total_progeny x = (cumulative_size r x : ℝ≥0∞) := by
  unfold total_progeny
  apply le_antisymm _ (le_iSup _ r)
  apply iSup_le
  intro j
  by_cases hj : j ≤ r
  · exact_mod_cast (cumulative_size_mono x hj)
  · rw [cumulative_size_stable x h (by omega)]

/-- Extinction iff finite total population. This uses the actual finite
generation counts and rejects the convention of summing an infinite size
as a finite real number. -/
theorem total_progeny_finite_iff_eventual_empty (x : Label → ℕ) :
    total_progeny x ≠ ∞ ↔ x ∈ eventual_empty_family := by
  constructor
  · intro h
    by_contra hx
    have hpos : ∀ j, 1 ≤ generation_size j x := by
      intro j
      by_contra! hz
      exact hx (mem_iUnion.mpr ⟨j, show generation_size j x = 0 by omega⟩)
    have hge : ∀ r, r+1 ≤ cumulative_size r x := by
      intro r
      calc
        r+1 = ∑ _j ∈ Finset.range (r+1), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hpos j
    apply h
    apply le_antisymm le_top
    rw [← ENNReal.iSup_natCast]
    apply iSup_le
    intro n
    have hn : (n:ℝ≥0∞) ≤ (cumulative_size n x : ℝ≥0∞) := by exact_mod_cast
      (show n ≤ cumulative_size n x from (Nat.le_succ n).trans (hge n))
    unfold total_progeny
    exact hn.trans (le_iSup (fun r : ℕ => (cumulative_size r x : ℝ≥0∞)) n)
  · intro h
    obtain ⟨r,hr⟩ := mem_iUnion.mp h
    rw [total_progeny_eq_cumulative_of_empty x r hr]
    exact ENNReal.natCast_ne_top _

/-- Contribution of a tree whose generation r is already empty.
The power is evaluated only on a finite cumulative size. No numerical
convention for z to an infinite exponent is needed. -/
noncomputable def cut_total_weight (r : ℕ) (z : ℝ≥0∞) (x : Label → ℕ) : ℝ≥0∞ :=
  (empty_generation r).indicator (fun y => z ^ cumulative_size r y) x

theorem measurable_cut_total_weight (r : ℕ) (z : ℝ≥0∞) :
    Measurable (cut_total_weight r z) :=
  ((measurable_of_countable fun n : ℕ => z^n).comp (measurable_cumulative_size r)).indicator
    (measurableSet_empty_generation r)

theorem cut_total_weight_zero (z : ℝ≥0∞) :
    cut_total_weight 0 z = 0 := by
  funext x
  simp [cut_total_weight,empty_generation_zero]

theorem cut_total_weight_mono (z : ℝ≥0∞) :
    Monotone (fun r => cut_total_weight r z) := by
  intro r j hrj x
  change cut_total_weight r z x ≤ cut_total_weight j z x
  unfold cut_total_weight
  by_cases h : x ∈ empty_generation r
  · rw [Set.indicator_of_mem h,
      Set.indicator_of_mem (empty_generation_mono hrj h),
      cumulative_size_stable x h hrj]
  · rw [Set.indicator_of_notMem h]
    exact zero_le _

theorem cut_total_weight_le_one (r : ℕ) {z : ℝ≥0∞} (hz : z ≤ 1) (x : Label → ℕ) :
    cut_total_weight r z x ≤ 1 := by
  by_cases h : x ∈ empty_generation r
  · rw [cut_total_weight, Set.indicator_of_mem h]
    exact pow_le_one₀ (zero_le z) hz
  · rw [cut_total_weight, Set.indicator_of_notMem h]; exact zero_le _

private theorem empty_succ_iff_children_empty (r : ℕ) (x : Label → ℕ) :
    x ∈ empty_generation (r+1) ↔
      ∀ i ∈ Finset.range (x []), child_family x i ∈ empty_generation r := by
  change generation_size (r+1) x = 0 ↔
    ∀ i ∈ Finset.range (x []), generation_size r (child_family x i) = 0
  rw [generation_size]
  exact Finset.sum_eq_zero_iff

/-- Finite cutoff weight factors over all actual root children. The
ancestor supplies one factor z. -/
theorem cut_total_weight_succ (r : ℕ) (z : ℝ≥0∞) (x : Label → ℕ) :
    cut_total_weight (r+1) z x =
      z * ∏ i ∈ Finset.range (x []), cut_total_weight r z (child_family x i) := by
  by_cases h : x ∈ empty_generation (r+1)
  · have hc := (empty_succ_iff_children_empty r x).mp h
    rw [cut_total_weight, Set.indicator_of_mem h, cumulative_size_succ,pow_add,pow_one]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [cut_total_weight,Set.indicator_of_mem (hc i hi)]
  · have hc := mt (empty_succ_iff_children_empty r x).mpr h
    push Not at hc
    obtain ⟨i,hi,hn⟩ := hc
    have hz : cut_total_weight r z (child_family x i) = 0 := by
      rw [cut_total_weight,Set.indicator_of_notMem hn]
    rw [cut_total_weight, Set.indicator_of_notMem h, Finset.prod_eq_zero hi hz, mul_zero]

/-- The weight of the finite part of an entire tree. This is the increasing
limit of the cutoff weights and is zero for infinite total progeny. -/
noncomputable def finite_total_weight (z : ℝ≥0∞) (x : Label → ℕ) : ℝ≥0∞ :=
  ⨆ r, cut_total_weight r z x

theorem finite_total_weight_of_infinite (z : ℝ≥0∞) (x : Label → ℕ)
    (h : total_progeny x = ∞) : finite_total_weight z x = 0 := by
  have hn : x ∉ eventual_empty_family := by
    intro hx
    exact ((total_progeny_finite_iff_eventual_empty x).mpr hx) h
  unfold finite_total_weight
  have he : ∀ r, cut_total_weight r z x = 0 := by
    intro r
    rw [cut_total_weight,Set.indicator_of_notMem]
    exact fun hr => hn (mem_iUnion.mpr ⟨r,hr⟩)
  simp [he]

theorem finite_total_weight_of_count (z : ℝ≥0∞) (x : Label → ℕ) (n : ℕ)
    (h : total_progeny x = n) : finite_total_weight z x = z^n := by
  have hfin : total_progeny x ≠ ∞ := by rw [h]; exact ENNReal.natCast_ne_top _
  obtain ⟨r,hr⟩ := mem_iUnion.mp ((total_progeny_finite_iff_eventual_empty x).mp hfin)
  have hn : cumulative_size r x = n := by
    have he := (total_progeny_eq_cumulative_of_empty x r hr).symm.trans h
    exact_mod_cast he
  have hval : cut_total_weight r z x = z^n := by
    rw [cut_total_weight,Set.indicator_of_mem hr,hn]
  unfold finite_total_weight
  apply le_antisymm _ (hval ▸ le_iSup (fun j => cut_total_weight j z x) r)
  apply iSup_le
  intro j
  by_cases hj : j ≤ r
  · rw [← hval]
    exact cut_total_weight_mono z hj x
  · have hle : r ≤ j := by omega
    rw [cut_total_weight,Set.indicator_of_mem (empty_generation_mono hle hr),
      cumulative_size_stable x hr hle,hn]

/-- A finite tree receives its finite power regardless of when it became
empty, and an infinite tree contributes zero. -/
theorem finite_total_weight_as_count_sum (z : ℝ≥0∞) (x : Label → ℕ) :
    finite_total_weight z x =
      ∑' n : ℕ, if total_progeny x = n then z^n else 0 := by
  by_cases h : total_progeny x = ∞
  · rw [finite_total_weight_of_infinite z x h]
    have hz : ∀ n : ℕ, (if total_progeny x = (n:ℝ≥0∞) then z^n else 0) = 0 :=
      fun n => if_neg (by rw [h]; exact (ENNReal.natCast_ne_top n).symm)
    simp [hz]
  · obtain ⟨r,hr⟩ := mem_iUnion.mp ((total_progeny_finite_iff_eventual_empty x).mp h)
    let n := cumulative_size r x
    have he : total_progeny x = (n:ℝ≥0∞) := total_progeny_eq_cumulative_of_empty x r hr
    rw [finite_total_weight_of_count z x n he,tsum_eq_single n]
    · simp [he]
    · intro k hk
      apply if_neg
      rw [he]
      intro hnk
      exact hk ((by exact_mod_cast hnk) : n = k).symm

private noncomputable def root_product_test (k : ℕ)
    (C : ℕ → (Label → ℕ) → ℝ≥0∞) (i : Option ℕ) :
    (BlockIndex i → ℕ) → ℝ≥0∞ :=
  match i with
  | none => fun f => if f () = k then 1 else 0
  | some i => C i

private theorem measurable_root_product_test (k : ℕ)
    {C : ℕ → (Label → ℕ) → ℝ≥0∞} (hC : ∀ i, Measurable (C i)) (i : Option ℕ) :
    Measurable (root_product_test k C i) := by
  cases i with
  | none =>
    change Measurable (fun f : Unit → ℕ => if f () = k then (1:ℝ≥0∞) else 0)
    exact measurable_const.ite ((MeasurableSet.singleton k).preimage (measurable_pi_apply ())) measurable_const
  | some i => exact hC i

section IndependentLabels
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The actual full cumulative count random quantity on the original
probability space, with infinite values retained. -/
noncomputable def total_progeny_random (X : Label → Ω → ℕ) (ω : Ω) : ℝ≥0∞ :=
  total_progeny (fun v => X v ω)

omit [IsProbabilityMeasure μ] in
theorem measurable_total_progeny_random (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) : Measurable (total_progeny_random X) :=
  measurable_total_progeny.comp (measurable_pi_lambda _ hm)

omit [MeasurableSpace Ω] in
theorem finite_total_progeny_event_eq (X : Label → Ω → ℕ) :
    {ω | total_progeny_random X ω ≠ ∞} = ⋃ r, branching_empty_event X r := by
  ext ω
  simp only [mem_setOf_eq,mem_iUnion, total_progeny_random,
    total_progeny_finite_iff_eventual_empty,eventual_empty_family,branching_empty_event,mem_preimage]

/-- Extended expectation restricted to trees empty by generation r. -/
noncomputable def cut_total_pgf (X : Label → Ω → ℕ) (r : ℕ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, cut_total_weight r z (fun v => X v ω) ∂μ

omit [IsProbabilityMeasure μ] in
theorem cut_total_pgf_monotone (X : Label → Ω → ℕ) (z : ℝ≥0∞) :
    Monotone (fun r => cut_total_pgf μ X r z) :=
  fun _ _ h => lintegral_mono fun ω => cut_total_weight_mono z h (fun v => X v ω)

theorem cut_total_pgf_le_one (X : Label → Ω → ℕ) (r : ℕ) {z : ℝ≥0∞} (hz : z ≤ 1) :
    cut_total_pgf μ X r z ≤ 1 := by
  calc
    cut_total_pgf μ X r z ≤ ∫⁻ _ : Ω, 1 ∂μ :=
      lintegral_mono fun ω => cut_total_weight_le_one r hz (fun v => X v ω)
    _ = 1 := by simp

theorem cut_total_pgf_zero (X : Label → Ω → ℕ) (z : ℝ≥0∞) :
    cut_total_pgf μ X 0 z = 0 := by
  simp [cut_total_pgf,cut_total_weight_zero]

private theorem child_lintegral_eq_whole
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (F : (Label → ℕ) → ℝ≥0∞) (hF : Measurable F) (i : ℕ) :
    (∫⁻ ω, F (fun v => X (i :: v) ω) ∂μ) =
      ∫⁻ ω, F (fun v => X v ω) ∂μ := by
  rw [← lintegral_map hF (measurable_pi_lambda _ fun v => hm (i :: v)),
      ← lintegral_map hF (measurable_pi_lambda _ hm)]
  change (∫⁻ f, F f ∂μ.map (offspring_block X (some i))) =
    ∫⁻ f, F f ∂μ.map (fun ω v => X v ω)
  rw [offspring_block_law μ ν X hm hi hlaw,whole_family_law μ ν X hm hi hlaw]
  rfl

/-- Integrating any finite product of distinct, nonnegative measurable
child-subtree observables with the root-count event gives the root mass
times the product of whole-family expectations. -/
theorem root_subtree_product_lintegral
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (C : ℕ → (Label → ℕ) → ℝ≥0∞) (hC : ∀ i, Measurable (C i))
    (k : ℕ) (s : Finset ℕ) :
    (∫⁻ ω in {ω | X [] ω = k}, ∏ i ∈ s, C i (fun v => X (i :: v) ω) ∂μ) =
      ν {k} * ∏ i ∈ s, ∫⁻ ω, C i (fun v => X v ω) ∂μ := by
  let K := insert (none : Option ℕ) (s.image some)
  let Y := fun i ω => root_product_test k C i (offspring_block X i ω)
  have hmY : ∀ i, Measurable (Y i) :=
    fun i => (measurable_root_product_test k hC i).comp
      (measurable_pi_lambda _ fun j => hm (label_in_block i j))
  have hiY : iIndepFun Y μ :=
    (independent_offspring_blocks μ ν X hm hi hlaw).comp _ (measurable_root_product_test k hC)
  have hroot : MeasurableSet {ω | X [] ω = k} :=
    (MeasurableSet.singleton k).preimage (hm [])
  rw [← lintegral_indicator hroot]
  have he : ({ω | X [] ω = k} : Set Ω).indicator
      (fun ω => ∏ i ∈ s, C i (fun v => X (i :: v) ω)) =
        (fun ω => ∏ i ∈ K, Y i ω) := by
    funext ω
    dsimp only [K]
    rw [Finset.prod_insert (by simp),Finset.prod_image (by
      intro i _ j _ h; exact Option.some.inj h)]
    change _ = (if X [] ω = k then 1 else 0) *
      ∏ i ∈ s, C i (fun v => X (i :: v) ω)
    by_cases h : X [] ω = k
    · rw [Set.indicator_of_mem (show ω ∈ {ω | X [] ω = k} from h),if_pos h,one_mul]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | X [] ω = k} from h),if_neg h,zero_mul]
  rw [he,lintegral_prod_eq_prod_lintegral_of_indepFun K Y hiY hmY]
  dsimp only [K]
  rw [Finset.prod_insert (by simp),Finset.prod_image (by
    intro i _ j _ h; exact Option.some.inj h)]
  have hR : (∫⁻ ω,Y none ω ∂μ) = ν {k} := by
    have he' : Y none = ({ω | X [] ω = k} : Set Ω).indicator 1 := by
      funext ω
      by_cases hh : X [] ω = k <;> simp [Y,root_product_test,offspring_block,label_in_block,hh]
    rw [he',lintegral_indicator hroot]
    simp only [Pi.one_apply,lintegral_const,Measure.restrict_apply_univ,one_mul]
    change μ ((X []) ⁻¹' {k}) = ν {k}
    rw [← map_apply (hm []) (MeasurableSet.singleton k),hlaw]
  rw [hR]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact child_lintegral_eq_whole μ ν X hm hi hlaw (C i) (hC i) i

private theorem root_partition_cut_total_pgf
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (r k : ℕ) (z : ℝ≥0∞) :
    (∫⁻ ω in {ω | X [] ω = k}, cut_total_weight (r+1) z (fun v => X v ω) ∂μ) =
      z * (ν {k} * (cut_total_pgf μ X r z)^k) := by
  have hroot : MeasurableSet {ω | X [] ω = k} :=
    (MeasurableSet.singleton k).preimage (hm [])
  rw [setLIntegral_congr_fun hroot (g := fun ω => z *
      ∏ i ∈ Finset.range k, cut_total_weight r z (fun v => X (i :: v) ω)) (fun ω h => by
        change X [] ω = k at h
        rw [cut_total_weight_succ,h]
        rfl)]
  have hmP : Measurable (fun ω => ∏ i ∈ Finset.range k, cut_total_weight r z (fun v => X (i :: v) ω)) :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_cut_total_weight r z).comp (measurable_pi_lambda _ fun v => hm (i :: v))
  rw [lintegral_const_mul z hmP]
  rw [root_subtree_product_lintegral μ ν X hm hi hlaw (fun _ => cut_total_weight r z)
    (fun _ => measurable_cut_total_weight r z)]
  simp [cut_total_pgf]

/-- True cutoff recursion for finite total progeny, with its extra factor z. -/
theorem cut_total_pgf_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (r : ℕ) (z : ℝ≥0∞) :
    cut_total_pgf μ X (r+1) z = z * ∑' k : ℕ, ν {k} * (cut_total_pgf μ X r z)^k := by
  let E := fun k : ℕ => {ω | X [] ω = k}
  have hU : (⋃ k : ℕ,E k) = univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true,E,mem_setOf_eq]
    exact ⟨X [] ω,rfl⟩
  have hme : ∀ k, MeasurableSet (E k) :=
    fun k => (MeasurableSet.singleton k).preimage (hm [])
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) :=
    fun i j hij => Set.disjoint_left.mpr fun ω hi' hj' => hij (hi'.symm.trans hj')
  unfold cut_total_pgf
  rw [← setLIntegral_univ,← hU,lintegral_iUnion hme hd,← ENNReal.tsum_mul_left]
  exact congrArg tsum (funext fun k => root_partition_cut_total_pgf μ ν X hm hi hlaw r k z)

/-- Finite-part PGF on the extended nonnegative unit interval. -/
noncomputable def total_extended_pgf (X : Label → Ω → ℕ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, finite_total_weight z (fun v => X v ω) ∂μ

omit [IsProbabilityMeasure μ] in
theorem total_extended_pgf_eq_iSup (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (z : ℝ≥0∞) : total_extended_pgf μ X z = ⨆ r, cut_total_pgf μ X r z := by
  unfold total_extended_pgf finite_total_weight
  rw [lintegral_iSup (f := fun r ω => cut_total_weight r z (fun v => X v ω)) (fun r => (measurable_cut_total_weight r z).comp (measurable_pi_lambda _ hm))
    (fun _ _ h ω => cut_total_weight_mono z h (fun v => X v ω))]
  rfl

omit [IsProbabilityMeasure μ] in
/-- The total PGF really sums only finite count masses; infinite families
contribute zero. -/
theorem total_extended_pgf_eq_count_sum (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) (z : ℝ≥0∞) :
    total_extended_pgf μ X z =
      ∑' n : ℕ, μ {ω | total_progeny_random X ω = n} * z^n := by
  unfold total_extended_pgf
  simp_rw [finite_total_weight_as_count_sum]
  have hme : ∀ n : ℕ, MeasurableSet {ω | total_progeny_random X ω = n} :=
    fun n => (MeasurableSet.singleton _).preimage (measurable_total_progeny_random X hm)
  have he : ∀ (ω : Ω) (n : ℕ), (if total_progeny (fun v => X v ω) = (n:ℝ≥0∞) then z^n else 0) =
    ({ω | total_progeny_random X ω = n} : Set Ω).indicator (fun _ => z^n) ω := by
    intro ω n
    by_cases h : total_progeny_random X ω = (n:ℝ≥0∞)
    · rw [if_pos (show total_progeny (fun v => X v ω) = n from h),Set.indicator_of_mem
        (show ω ∈ {ω | total_progeny_random X ω = n} from h)]
    · rw [if_neg (show total_progeny (fun v => X v ω) ≠ n from h),Set.indicator_of_notMem
        (show ω ∉ {ω | total_progeny_random X ω = n} from h)]
  simp_rw [he]
  rw [lintegral_tsum (fun n => (measurable_const.indicator (hme n)).aemeasurable)]
  have hh : ∀ n : ℕ, (∫⁻ ω, ({ω | total_progeny_random X ω = n} : Set Ω).indicator
    (fun _ => z^n) ω ∂μ) = μ {ω | total_progeny_random X ω = n} * z^n :=
    fun n => (lintegral_indicator_const (hme n) _).trans (mul_comm _ _)
  simp_rw [hh]

theorem total_extended_pgf_le_one (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    {z : ℝ≥0∞} (hz : z ≤ 1) : total_extended_pgf μ X z ≤ 1 := by
  rw [total_extended_pgf_eq_iSup μ X hm]
  exact iSup_le fun r => cut_total_pgf_le_one μ X r hz

/-- Real restriction of the finite-part total progeny generating function. -/
noncomputable def total_pgf (X : Label → Ω → ℕ) (z : ℝ) : ℝ :=
  (total_extended_pgf μ X (ENNReal.ofReal z)).toReal

theorem total_pgf_mem_Icc (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    {z : ℝ} (hz : z ∈ Icc 0 1) : total_pgf μ X z ∈ Icc 0 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa [total_pgf] using ENNReal.toReal_mono ENNReal.one_ne_top
    (total_extended_pgf_le_one μ X hm (ENNReal.ofReal_le_one.mpr hz.2))

/-- Count zero has no mass because the ancestor is included.
This exact series ranges over strictly positive finite totals n+1. -/
theorem total_pgf_eq_positive_count_sum (X : Label → Ω → ℕ)
    (hm : ∀ v, Measurable (X v)) {z : ℝ} (hz : z ∈ Icc 0 1) :
    total_pgf μ X z =
      ∑' n : ℕ, μ.real {ω | total_progeny_random X ω = (n+1:ℕ)} * z^(n+1) := by
  rw [total_pgf,total_extended_pgf_eq_count_sum μ X hm,
    tsum_eq_zero_add' ENNReal.summable]
  have hzero : {ω | total_progeny_random X ω = (0:ℝ≥0∞)} = ∅ := by
    ext ω
    simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
    intro h
    have h1 := total_progeny_ge_one (fun v => X v ω)
    change 1 ≤ total_progeny_random X ω at h1
    rw [h] at h1
    exact not_le_of_gt zero_lt_one h1
  simp only [Nat.cast_zero]
  rw [hzero,measure_empty,zero_mul,zero_add]
  have hf : ∀ n : ℕ, μ {ω | total_progeny_random X ω = (n+1:ℕ)} *
      ENNReal.ofReal z^(n+1) ≠ ∞ :=
    fun n => ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [ENNReal.tsum_toReal_eq (f := fun n : ℕ =>
      μ {ω | total_progeny_random X ω = (n+1:ℕ)}*ENNReal.ofReal z^(n+1)) hf]
  simp [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hz.1,Measure.real]

omit [IsProbabilityMeasure μ] in
/-- At z=1, the finite-total generating function equals actual probability
of eventual extinction. This holds in the supercritical case too. -/
theorem total_pgf_at_one (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) :
    total_pgf μ X 1 = μ.real (⋃ r, branching_empty_event X r) := by
  have he : finite_total_weight 1 = (eventual_empty_family).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    by_cases h : x ∈ eventual_empty_family
    · obtain ⟨r,hr⟩ := mem_iUnion.mp h
      rw [finite_total_weight_of_count 1 x (cumulative_size r x)
        (total_progeny_eq_cumulative_of_empty x r hr),Set.indicator_of_mem h]
      simp
    · have htop : total_progeny x = ∞ := by
        by_contra! hfin
        exact h ((total_progeny_finite_iff_eventual_empty x).mp hfin)
      rw [finite_total_weight_of_infinite 1 x htop,Set.indicator_of_notMem h]
  rw [total_pgf,ENNReal.ofReal_one,total_extended_pgf,he]
  change (∫⁻ ω, (eventual_empty_family).indicator (fun _ => (1:ℝ≥0∞)) (fun v => X v ω) ∂μ).toReal = _
  have he' : (fun ω => eventual_empty_family.indicator (fun _ => (1:ℝ≥0∞)) (fun v => X v ω)) =
    (⋃ r, branching_empty_event X r).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext ω
    by_cases h : ω ∈ ⋃ r, branching_empty_event X r
    · have hh : (fun v => X v ω) ∈ eventual_empty_family := by
        simpa [eventual_empty_family,branching_empty_event] using h
      rw [Set.indicator_of_mem hh,Set.indicator_of_mem h]
    · have hh : (fun v => X v ω) ∉ eventual_empty_family := fun hh =>
        h (by simpa [eventual_empty_family,branching_empty_event] using hh)
      rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem h]
  rw [he',lintegral_indicator (MeasurableSet.iUnion fun r => measurableSet_branching_empty_event X hm r)]
  simp [Measure.real]

private noncomputable def cut_real_pgf (X : Label → Ω → ℕ) (r : ℕ) (z : ℝ) : ℝ :=
  (cut_total_pgf μ X r (ENNReal.ofReal z)).toReal

private theorem cut_real_pgf_mem (X : Label → Ω → ℕ) (r : ℕ)
    {z : ℝ} (hz : z ∈ Icc 0 1) : cut_real_pgf μ X r z ∈ Icc 0 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa [cut_real_pgf] using ENNReal.toReal_mono ENNReal.one_ne_top
    (cut_total_pgf_le_one μ X r (ENNReal.ofReal_le_one.mpr hz.2))

private theorem cut_real_pgf_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (r : ℕ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    cut_real_pgf μ X (r+1) z = z * pgf (fun k => ν.real {k}) (cut_real_pgf μ X r z) := by
  unfold cut_real_pgf
  rw [cut_total_pgf_succ μ ν X hm hi hlaw,ENNReal.toReal_mul,ENNReal.toReal_ofReal hz.1,pgf]
  congr 1
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (measure_ne_top ν {k})
    (ENNReal.pow_ne_top (ne_of_lt ((cut_total_pgf_le_one μ X r
      (ENNReal.ofReal_le_one.mpr hz.2)).trans_lt ENNReal.one_lt_top))))]
  simp [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_pow]

private theorem cut_real_pgf_tendsto (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    {z : ℝ} (hz : z ∈ Icc 0 1) :
    Tendsto (fun r => cut_real_pgf μ X r z) atTop (𝓝 (total_pgf μ X z)) := by
  have h := tendsto_atTop_iSup (cut_total_pgf_monotone μ X (ENNReal.ofReal z))
  rw [← total_extended_pgf_eq_iSup μ X hm] at h
  exact (ENNReal.tendsto_toReal (ne_of_lt ((total_extended_pgf_le_one μ X hm
    (ENNReal.ofReal_le_one.mpr hz.2)).trans_lt ENNReal.one_lt_top))).comp h

/-- The true total-progeny PGF is the least fixed point of y↦z f(y)
on [0,1], and iteration from zero converges to it. This does not presume
almost sure extinction; the finite contribution has already been isolated. -/
theorem total_pgf_least_fixed_point
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    {z : ℝ} (hz : z ∈ Icc 0 1) :
    IsLeast {y : ℝ | y ∈ Icc 0 1 ∧ z * pgf (fun k => ν.real {k}) y = y}
      (total_pgf μ X z) ∧
    Tendsto (fun r => (fun y => z * pgf (fun k => ν.real {k}) y)^[r] 0)
      atTop (𝓝 (total_pgf μ X z)) := by
  let p := fun k => ν.real {k}
  let g := fun y => z * pgf p y
  let h := fun r => cut_real_pgf μ X r z
  let H := total_pgf μ X z
  have hg : MapsTo g (Icc 0 1) (Icc 0 1) := by
    intro y hy
    have hh := (pgf_properties (fun _ => measureReal_nonneg) (offspring_mass_hasSum ν)).1 hy
    exact ⟨mul_nonneg hz.1 hh.1, mul_le_one₀ hz.2 hh.1 hh.2⟩
  have hmono : MonotoneOn g (Icc 0 1) := by
    intro y hy t ht hyt
    exact mul_le_mul_of_nonneg_left
      ((pgf_properties (fun _ => measureReal_nonneg) (offspring_mass_hasSum ν)).2.1 hy ht hyt) hz.1
  have hcont : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.mul (pgf_properties (fun _ => measureReal_nonneg)
      (offspring_mass_hasSum ν)).2.2.1
  have hlim : Tendsto h atTop (𝓝 H) := cut_real_pgf_tendsto μ X hm hz
  have hrec : ∀ r, h (r+1) = g (h r) :=
    fun r => cut_real_pgf_succ μ ν X hm hi hlaw r hz
  have h0 : h 0 = 0 := by simp [h,cut_real_pgf,cut_total_pgf_zero]
  have hmem : ∀ r, h r ∈ Icc 0 1 := fun r => cut_real_pgf_mem μ X r hz
  have hH : H ∈ Icc 0 1 := total_pgf_mem_Icc μ X hm hz
  have hfixed : g H = H := by
    have hwithin : Tendsto h atTop (𝓝[Icc 0 1] H) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hmem⟩
    have hgH := (hcont H hH).tendsto.comp hwithin
    have hnext := hlim.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (hgH.congr fun r => (hrec r).symm) hnext
  refine ⟨⟨⟨hH,hfixed⟩, ?_⟩, ?_⟩
  · intro y hy
    have hbound : ∀ r, h r ≤ y := by
      intro r
      induction r with
      | zero => rw [h0]; exact hy.1.1
      | succ r ih =>
        rw [hrec]
        exact (hmono (hmem r) hy.1 ih).trans hy.2.le
    exact le_of_tendsto' hlim hbound
  · refine hlim.congr fun r => ?_
    induction r with
    | zero => exact h0
    | succ r ih => rw [hrec,ih,Function.iterate_succ_apply']

private theorem power_difference_le_count {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (k : ℕ) :
    y^k-x^k ≤ (k:ℝ)*(y-x) := by
  have hy0 := hx.trans hxy
  induction k with
  | zero => simp
  | succ k ih =>
    have hD : 0 ≤ y^k-x^k := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy k)
    have hyg := mul_le_mul_of_nonneg_right hy hD
    have hxg := mul_le_mul_of_nonneg_left (pow_le_one₀ hx (hxy.trans hy) (n:=k))
      (sub_nonneg.mpr hxy)
    calc
      y^(k+1)-x^(k+1) = y*(y^k-x^k)+(y-x)*x^k := by rw [pow_succ,pow_succ]; ring
      _ ≤ (k:ℝ)*(y-x)+(y-x) := by linarith
      _ = _ := by push_cast; ring

private theorem total_mean_real_hasSum (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hfin : offspring_mean ν ≠ ∞) :
    HasSum (fun k : ℕ => ν.real {k} * (k:ℝ)) (offspring_mean ν).toReal := by
  have h := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (f := fun k : ℕ => (k:ℝ≥0∞)*ν {k})
    (fun k => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top ν {k}))] at h
  change HasSum (fun k : ℕ => ((k:ℝ≥0∞)*ν {k}).toReal) (offspring_mean ν).toReal at h
  simpa [ENNReal.toReal_mul,Measure.real,mul_comm] using h

/-- On the unit interval a finite-mean offspring PGF has the genuine mean
as a Lipschitz constant for increasing pairs. -/
theorem pgf_difference_le_mean
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hfin : offspring_mean ν ≠ ∞)
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x ≤ y) :
    pgf (fun k => ν.real {k}) y - pgf (fun k => ν.real {k}) x ≤
      (offspring_mean ν).toReal * (y-x) := by
  let p := fun k => ν.real {k}
  have hX := (pgf_summable (p := p) (fun _ => measureReal_nonneg)
    (offspring_mass_hasSum ν).summable hx).hasSum
  have hY := (pgf_summable (p := p) (fun _ => measureReal_nonneg)
    (offspring_mass_hasSum ν).summable hy).hasSum
  have hd := hY.sub hX
  have hm := (total_mean_real_hasSum ν hfin).mul_left (y-x)
  unfold pgf
  rw [← hd.tsum_eq]
  rw [mul_comm (offspring_mean ν).toReal, ← hm.tsum_eq]
  exact Summable.tsum_le_tsum (fun k => by
    rw [← mul_sub, mul_comm (y-x),mul_assoc]
    exact mul_le_mul_of_nonneg_left (power_difference_le_count hx.1 hxy hy.2 k)
      measureReal_nonneg) hd.summable hm.summable

/-- The finite-total PGF is the unique fixed point in [0,1] for a strictly
subcritical law; the contraction bound is the actual offspring mean. -/
theorem total_pgf_unique_subcritical
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν < 1) {z : ℝ} (hz : z ∈ Icc 0 1) :
    {y : ℝ | y ∈ Icc 0 1 ∧ z * pgf (fun k => ν.real {k}) y = y} =
      {total_pgf μ X z} := by
  have hleast := (total_pgf_least_fixed_point μ ν X hm hi hlaw hz).1
  have hfin := ne_of_lt (hmean.trans ENNReal.one_lt_top)
  have hm' : (offspring_mean ν).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hmean
  ext y
  constructor
  · intro hy
    let H := total_pgf μ X z
    have hH : H ∈ Icc 0 1 := hleast.1.1
    have hfixed : z*pgf (fun k => ν.real {k}) H = H := hleast.1.2
    have hle : H ≤ y := hleast.2 hy
    change y ∈ ({H} : Set ℝ)
    apply mem_singleton_iff.mpr
    by_contra hne
    have hlt : H < y := lt_of_le_of_ne hle (fun h => hne h.symm)
    have hL := pgf_difference_le_mean ν hfin hH hy.1 hle
    have hmult := mul_le_mul_of_nonneg_left hL hz.1
    rw [mul_sub,hy.2,hfixed] at hmult
    have hzm : z*(offspring_mean ν).toReal < 1 := by
      have h : z*(offspring_mean ν).toReal ≤ 1*(offspring_mean ν).toReal :=
        mul_le_mul_of_nonneg_right hz.2 ENNReal.toReal_nonneg
      linarith
    have hbad := mul_lt_mul_of_pos_right hzm (sub_pos.mpr hlt)
    nlinarith
  · intro hy
    rw [mem_singleton_iff.mp hy]
    exact hleast.1

/-- Mean of the actual finite-generation size, including possible ∞ for
offspring laws with infinite first moment. -/
noncomputable def generation_extended_mean (X : Label → Ω → ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (generation_size n (fun v => X v ω) : ℝ≥0∞) ∂μ

private theorem root_partition_generation_mean
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n k : ℕ) :
    (∫⁻ ω in {ω | X [] ω = k},
      (generation_size (n+1) (fun v => X v ω) : ℝ≥0∞) ∂μ) =
      ν {k} * (k:ℝ≥0∞) * generation_extended_mean μ X n := by
  have hroot : MeasurableSet {ω | X [] ω = k} :=
    (MeasurableSet.singleton k).preimage (hm [])
  let F := fun f : Label → ℕ => (generation_size n f : ℝ≥0∞)
  have hF : Measurable F := (measurable_of_countable fun a : ℕ => (a:ℝ≥0∞)).comp
    (measurable_generation_size n)
  rw [setLIntegral_congr_fun hroot (g := fun ω =>
    ∑ i ∈ Finset.range k, F (fun v => X (i::v) ω)) (fun ω h => by
      change X [] ω = k at h
      rw [generation_size,h,Nat.cast_sum]
      rfl)]
  rw [lintegral_finset_sum (Finset.range k) (f := fun i ω => F (fun v => X (i::v) ω))
    (fun i _ => hF.comp (measurable_pi_lambda _ fun v => hm (i::v)))]
  have hchild : ∀ i : ℕ, (∫⁻ ω in {ω | X [] ω = k}, F (fun v => X (i::v) ω) ∂μ) =
      ν {k} * generation_extended_mean μ X n := by
    intro i
    simpa [generation_extended_mean,F] using
      root_subtree_product_lintegral μ ν X hm hi hlaw (fun _ => F) (fun _ => hF) k {i}
  simp_rw [hchild]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

theorem generation_extended_mean_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n : ℕ) :
    generation_extended_mean μ X (n+1) =
      offspring_mean ν * generation_extended_mean μ X n := by
  let E := fun k : ℕ => {ω | X [] ω = k}
  have hU : (⋃ k : ℕ,E k) = univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true,E,mem_setOf_eq]
    exact ⟨X [] ω,rfl⟩
  have hme : ∀ k, MeasurableSet (E k) :=
    fun k => (MeasurableSet.singleton k).preimage (hm [])
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) :=
    fun i j hij => Set.disjoint_left.mpr fun ω hi' hj' => hij (hi'.symm.trans hj')
  unfold generation_extended_mean
  rw [← setLIntegral_univ,← hU,lintegral_iUnion hme hd]
  have he : ∀ k, (∫⁻ ω in E k, (generation_size (n+1) (fun v => X v ω):ℝ≥0∞) ∂μ) =
      ν {k} * (k:ℝ≥0∞) * generation_extended_mean μ X n :=
    fun k => root_partition_generation_mean μ ν X hm hi hlaw n k
  simp_rw [he]
  rw [offspring_mean,← ENNReal.tsum_mul_right]
  congr 1
  funext k
  rw [mul_comm (ν {k})]
  rfl

/-- The genuine generation mean is m^n for every n, from the IID model
rather than an imposed first-moment recursion. -/
theorem generation_extended_mean_eq_pow
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (n : ℕ) :
    generation_extended_mean μ X n = (offspring_mean ν)^n := by
  induction n with
  | zero => simp [generation_extended_mean,generation_size]
  | succ n ih => rw [generation_extended_mean_succ μ ν X hm hi hlaw,ih,pow_succ']

theorem total_progeny_eq_tsum_generation (x : Label → ℕ) :
    total_progeny x = ∑' n : ℕ, (generation_size n x : ℝ≥0∞) := by
  rw [total_progeny,ENNReal.tsum_eq_iSup_nat]
  have he : ∀ r, (cumulative_size r x : ℝ≥0∞) =
      ∑ j ∈ Finset.range (r+1), (generation_size j x : ℝ≥0∞) := by
    intro r
    simp [cumulative_size,Nat.cast_sum]
  simp_rw [he]
  apply le_antisymm
  · apply iSup_le; intro r
    exact le_iSup (fun n : ℕ => ∑ j ∈ Finset.range n, (generation_size j x : ℝ≥0∞)) (r+1)
  · apply iSup_le; intro r
    apply le_trans _ (le_iSup (fun n : ℕ => ∑ j ∈ Finset.range (n+1),
      (generation_size j x : ℝ≥0∞)) r)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ r))
      (fun i _ _ => zero_le _)

/-- Extended expectation of the full progeny. Nonnegative Tonelli justifies
summing the true generation expectations even before finiteness is known. -/
theorem total_progeny_extended_mean
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) :
    (∫⁻ ω, total_progeny_random X ω ∂μ) = (1-offspring_mean ν)⁻¹ := by
  simp_rw [total_progeny_random,total_progeny_eq_tsum_generation]
  rw [lintegral_tsum (f := fun n ω => (generation_size n (fun v => X v ω):ℝ≥0∞)) (fun n => ((measurable_of_countable fun k : ℕ => (k:ℝ≥0∞)).comp
    ((measurable_generation_size n).comp (measurable_pi_lambda _ hm))).aemeasurable)]
  change (∑' n, generation_extended_mean μ X n) = _
  simp_rw [generation_extended_mean_eq_pow μ ν X hm hi hlaw]
  exact ENNReal.tsum_geometric _

/-- In the subcritical case the actual total progeny is finite almost
surely, and its real expectation is precisely 1/(1-m). -/
theorem subcritical_total_progeny_mean
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν < 1) :
    (∀ᵐ ω ∂μ, total_progeny_random X ω ≠ ∞) ∧
    (∫ ω, (total_progeny_random X ω).toReal ∂μ) = 1/(1-(offspring_mean ν).toReal) := by
  have hlin := total_progeny_extended_mean μ ν X hm hi hlaw
  have hne : (∫⁻ ω, total_progeny_random X ω ∂μ) ≠ ∞ := by
    rw [hlin, ENNReal.inv_ne_top]
    exact (tsub_pos_iff_lt.mpr hmean).ne'
  have hAE := ae_lt_top' (measurable_total_progeny_random X hm).aemeasurable hne
  refine ⟨hAE.mono fun _ h => h.ne, ?_⟩
  have hF : AEMeasurable (total_progeny_random X) μ := (measurable_total_progeny_random X hm).aemeasurable
  rw [integral_toReal hF hAE,hlin,ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le hmean.le ENNReal.one_ne_top,ENNReal.toReal_one,one_div]

/-- First and second extended moments at finite depth. The full progeny
does not have to be square-integrable at the outset. -/
noncomputable def cumulative_extended_mean (X : Label → Ω → ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (cumulative_size n (fun v => X v ω) : ℝ≥0∞) ∂μ

noncomputable def cumulative_extended_second (X : Label → Ω → ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (cumulative_size n (fun v => X v ω) : ℝ≥0∞)^2 ∂μ

theorem cumulative_extended_mean_eq_sum
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (n : ℕ) :
    cumulative_extended_mean μ X n =
      ∑ j ∈ Finset.range (n+1), (offspring_mean ν)^j := by
  unfold cumulative_extended_mean cumulative_size
  simp only [Nat.cast_sum]
  rw [lintegral_finset_sum _ (f := fun j ω => (generation_size j (fun v => X v ω):ℝ≥0∞))
    (fun j _ => ((measurable_of_countable fun k : ℕ => (k:ℝ≥0∞)).comp
      ((measurable_generation_size j).comp (measurable_pi_lambda _ hm))))]
  change (∑ j ∈ Finset.range (n+1), generation_extended_mean μ X j) = _
  simp_rw [generation_extended_mean_eq_pow μ ν X hm hi hlaw]

omit [IsProbabilityMeasure μ] in
theorem cumulative_extended_mean_le_total (X : Label → Ω → ℕ) (n : ℕ) :
    cumulative_extended_mean μ X n ≤ ∫⁻ ω,total_progeny_random X ω ∂μ :=
  lintegral_mono fun ω => le_iSup
    (fun r : ℕ => (cumulative_size r (fun v => X v ω):ℝ≥0∞)) n

omit [IsProbabilityMeasure μ] in
/-- Monotone convergence of the actual cumulative counts and their squares. -/
theorem cumulative_moments_iSup (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v)) :
    (⨆ n, cumulative_extended_mean μ X n) = (∫⁻ ω,total_progeny_random X ω ∂μ) ∧
    (⨆ n, cumulative_extended_second μ X n) =
      (∫⁻ ω,(total_progeny_random X ω)^2 ∂μ) := by
  have hmV : ∀ n, Measurable (fun ω => (cumulative_size n (fun v => X v ω):ℝ≥0∞)) :=
    fun n => (measurable_of_countable fun k : ℕ => (k:ℝ≥0∞)).comp
      ((measurable_cumulative_size n).comp (measurable_pi_lambda _ hm))
  constructor
  · unfold total_progeny_random total_progeny
    rw [lintegral_iSup hmV (fun i j h ω => by exact_mod_cast cumulative_size_mono _ h)]
    rfl
  · unfold total_progeny_random total_progeny
    simp_rw [ENNReal.iSup_pow]
    rw [lintegral_iSup (fun n => (hmV n).pow_const 2) (fun i j h ω =>
      pow_le_pow_left' (by exact_mod_cast cumulative_size_mono (fun v => X v ω) h) 2)]
    rfl

/-- The extended second factorial moment E[ξ(ξ−1)] of the offspring law,
with the natural subtraction k−1 giving zero at k=0. -/
noncomputable def offspring_factorial_second (ν : Measure ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (k:ℝ≥0∞) * ((k-1:ℕ):ℝ≥0∞) * ν {k}

private theorem root_partition_cumulative_second
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (n k : ℕ) :
    (∫⁻ ω in {ω | X [] ω = k},
      (cumulative_size (n+1) (fun v => X v ω):ℝ≥0∞)^2 ∂μ) =
      ν {k} * (1+2*(k:ℝ≥0∞)*cumulative_extended_mean μ X n+
        (k:ℝ≥0∞)*cumulative_extended_second μ X n+
        (k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(cumulative_extended_mean μ X n)^2) := by
  let R := {ω | X [] ω = k}
  let s := Finset.range k
  let F := fun f : Label → ℕ => (cumulative_size n f:ℝ≥0∞)
  let Y := fun i ω => F (fun v => X (i::v) ω)
  let a := cumulative_extended_mean μ X n
  let b := cumulative_extended_second μ X n
  have hroot : MeasurableSet R := (MeasurableSet.singleton k).preimage (hm [])
  have hF : Measurable F := (measurable_of_countable fun l : ℕ => (l:ℝ≥0∞)).comp
    (measurable_cumulative_size n)
  have hY : ∀ i, Measurable (Y i) :=
    fun i => hF.comp (measurable_pi_lambda _ fun v => hm (i::v))
  have hS : Measurable (fun ω => ∑ i ∈ s,Y i ω) :=
    Finset.measurable_sum _ fun i _ => hY i
  change (∫⁻ ω in R, (cumulative_size (n+1) (fun v => X v ω):ℝ≥0∞)^2 ∂μ) = _
  rw [setLIntegral_congr_fun hroot (g := fun ω =>
    (1+2*(∑ i ∈ s,Y i ω)+(∑ i ∈ s,Y i ω)^2)) (fun ω h => by
      change X [] ω = k at h
      rw [cumulative_size_succ,h,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
      change (1+(∑ i ∈ s,Y i ω))^2 = 1+2*(∑ i ∈ s,Y i ω)+(∑ i ∈ s,Y i ω)^2
      ring)]
  rw [lintegral_add_left (measurable_const.add (measurable_const.mul hS)),
    lintegral_add_left measurable_const,lintegral_const_mul 2 hS]
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul]
  have hA : (∫⁻ ω in R, ∑ i ∈ s,Y i ω ∂μ) = (k:ℝ≥0∞)*(ν {k}*a) := by
    rw [lintegral_finset_sum s (f := Y) (fun i _ => hY i)]
    have hO : ∀ i, (∫⁻ ω in R,Y i ω ∂μ) = ν {k}*a := fun i => by
      simpa [Y,F,a,R,cumulative_extended_mean] using
        root_subtree_product_lintegral μ ν X hm hi hlaw (fun _ => F) (fun _ => hF) k {i}
    simp_rw [hO]
    simp [s,nsmul_eq_mul]
  rw [hA]
  have hB : (∫⁻ ω in R, (∑ i ∈ s,Y i ω)^2 ∂μ) =
      (k:ℝ≥0∞)*(ν {k}*b) +
      (k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(ν {k}*a^2) := by
    have hexp : (fun ω => (∑ i ∈ s,Y i ω)^2) =
      (fun ω => ∑ i ∈ s, ∑ j ∈ s, Y i ω*Y j ω) := by
      funext ω
      rw [pow_two,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hexp,lintegral_finset_sum s (f := fun i ω => ∑ j ∈ s,Y i ω*Y j ω)
      (fun i _ => Finset.measurable_sum _ fun j _ => (hY i).mul (hY j))]
    have hinner : ∀ i, (∫⁻ ω in R, ∑ j ∈ s,Y i ω*Y j ω ∂μ) =
        ∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂μ :=
      fun i => lintegral_finset_sum s (fun j _ => (hY i).mul (hY j))
    simp_rw [hinner]
    have hdiag : ∀ i, (∫⁻ ω in R,Y i ω*Y i ω ∂μ) = ν {k}*b := by
      intro i
      simpa [Y,F,b,R,cumulative_extended_second,pow_two] using
        root_subtree_product_lintegral μ ν X hm hi hlaw (fun _ f => F f * F f)
          (fun _ => hF.mul hF) k {i}
    have hoff : ∀ i j, i ≠ j → (∫⁻ ω in R,Y i ω*Y j ω ∂μ) = ν {k}*a^2 := by
      intro i j hij
      have h := root_subtree_product_lintegral μ ν X hm hi hlaw (fun _ => F)
        (fun _ => hF) k ({i,j}:Finset ℕ)
      simp_rw [Finset.prod_pair hij] at h
      simpa [Y,R,pow_two,a,cumulative_extended_mean,F] using h
    have hsrow : ∀ i ∈ s, (∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂μ) =
          ν {k}*b + ((k-1:ℕ):ℝ≥0∞)*(ν {k}*a^2) := by
      intro i hi'
      rw [← Finset.add_sum_erase s _ hi',hdiag]
      have hsum : (∑ j ∈ s.erase i, ∫⁻ ω in R,Y i ω*Y j ω ∂μ) =
          ∑ _j ∈ s.erase i, ν {k}*a^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hoff i j (Ne.symm (Finset.mem_erase.mp hj).1)
      rw [hsum,Finset.sum_const,Finset.card_erase_of_mem hi',nsmul_eq_mul]
      simp [s]
    calc
      ∑ i ∈ s, ∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂μ =
        ∑ _i ∈ s, (ν {k}*b + ((k-1:ℕ):ℝ≥0∞)*(ν {k}*a^2)) :=
          Finset.sum_congr rfl hsrow
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; simp [s]; ring
  rw [hB]
  have hRmass : μ R = ν {k} := by
    change μ ((X []) ⁻¹' {k}) = _
    rw [← map_apply (hm []) (MeasurableSet.singleton k),hlaw]
  rw [hRmass]
  change ν {k} + 2*((k:ℝ≥0∞)*(ν {k}*a)) +
    ((k:ℝ≥0∞)*(ν {k}*b)+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(ν {k}*a^2)) = _
  ring

/-- Exact finite-depth second-moment recursion derived from the actual root
partition and IID child products; no assumption that the full second
moment is finite. The diagonal child-square and off-diagonal products are
separated by the precise count of ordered child pairs. -/
theorem cumulative_extended_second_succ
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν) (n : ℕ) :
    cumulative_extended_second μ X (n+1) =
      1 + 2*offspring_mean ν*cumulative_extended_mean μ X n +
      offspring_mean ν*cumulative_extended_second μ X n +
      offspring_factorial_second ν*(cumulative_extended_mean μ X n)^2 := by
  let E := fun k : ℕ => {ω | X [] ω = k}
  let a := cumulative_extended_mean μ X n
  let b := cumulative_extended_second μ X n
  have hU : (⋃ k : ℕ,E k) = univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true,E,mem_setOf_eq]
    exact ⟨X [] ω,rfl⟩
  have hme : ∀ k, MeasurableSet (E k) :=
    fun k => (MeasurableSet.singleton k).preimage (hm [])
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) :=
    fun i j hij => Set.disjoint_left.mpr fun ω hi' hj' => hij (hi'.symm.trans hj')
  change (∫⁻ ω,(cumulative_size (n+1) (fun v => X v ω):ℝ≥0∞)^2 ∂μ) = _
  rw [← setLIntegral_univ,← hU,lintegral_iUnion hme hd]
  have he : ∀ k, (∫⁻ ω in E k,(cumulative_size (n+1) (fun v => X v ω):ℝ≥0∞)^2 ∂μ) =
      ν {k}*(1+2*(k:ℝ≥0∞)*a+(k:ℝ≥0∞)*b+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*a^2) :=
    fun k => root_partition_cumulative_second μ ν X hm hi hlaw n k
  simp_rw [he]
  have hnorm : (∑' k : ℕ,ν {k}) = 1 := ν.toPMF.tsum_coe
  have hsplit : (fun k : ℕ => ν {k}*
      (1+2*(k:ℝ≥0∞)*a+(k:ℝ≥0∞)*b+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*a^2)) =
      (fun k : ℕ => ν {k} + 2*((k:ℝ≥0∞)*ν {k})*a +
        ((k:ℝ≥0∞)*ν {k})*b + ((k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*ν {k})*a^2) := by
    funext k
    ring
  rw [hsplit,ENNReal.tsum_add,ENNReal.tsum_add,ENNReal.tsum_add,hnorm,
    ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ENNReal.tsum_mul_right]
  rfl

end IndependentLabels

/-- Exact extended second-moment decomposition, including divergent
moments: E ξ² = E[ξ(ξ−1)] + E ξ. -/
theorem offspring_second_moment_decomposition (ν : Measure ℕ) :
    offspring_second_moment ν = offspring_factorial_second ν + offspring_mean ν := by
  rw [offspring_second_moment,offspring_factorial_second,offspring_mean,← ENNReal.tsum_add]
  congr 1
  funext k
  rw [← add_mul]
  have h : (k:ℝ≥0∞)^2 = (k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)+k := by
    have hk : k^2 = k*(k-1)+k := by
      cases k with
      | zero => simp
      | succ k => simp; ring
    exact_mod_cast hk
  rw [h]

/-- Finite extended variance of a count distribution is exactly the finite
second-moment condition needed for the total-progeny variance argument. -/
theorem offspring_evariance_finite_iff_second_moment_finite
    (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ProbabilityTheory.evariance (fun k : ℕ => (k:ℝ)) ν ≠ ∞ ↔
      offspring_second_moment ν ≠ ∞ := by
  have hm : AEStronglyMeasurable (fun k : ℕ => (k:ℝ)) ν :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [← lt_top_iff_ne_top, evariance_lt_top_iff_memLp hm, memLp_two_iff_integrable_sq hm,
    offspring_second_moment_eq_lintegral]
  have hme : AEMeasurable (fun k : ℕ => (k:ℝ≥0∞)^2) ν :=
    (measurable_of_countable _).aemeasurable
  have hn : ∀ᵐ k : ℕ ∂ν, (k:ℝ≥0∞)^2 ≠ ∞ :=
    ae_of_all _ fun k => ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
  simpa [ENNReal.toReal_pow] using integrable_toReal_iff hme hn

private theorem offspring_variance_formula
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hvar : ProbabilityTheory.evariance (fun k : ℕ => (k:ℝ)) ν ≠ ∞) :
    ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν =
      (offspring_factorial_second ν).toReal + (offspring_mean ν).toReal -
        (offspring_mean ν).toReal^2 := by
  have hfin := (offspring_evariance_finite_iff_second_moment_finite ν).mp hvar
  rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at hfin
  have hm : AEStronglyMeasurable (fun k : ℕ => (k:ℝ)) ν :=
    (measurable_of_countable _).aestronglyMeasurable
  have hLp := (evariance_lt_top_iff_memLp hm).mp (lt_of_le_of_ne le_top hvar)
  have h1 : (∫ k : ℕ, (k:ℝ) ∂ν) = (offspring_mean ν).toReal := by
    have hme : AEMeasurable (fun k : ℕ => (k:ℝ≥0∞)) ν := (measurable_of_countable _).aemeasurable
    have ht : ∀ᵐ k : ℕ ∂ν, (k:ℝ≥0∞) < ∞ :=
      ae_of_all _ fun k => ENNReal.natCast_lt_top k
    simpa [← offspring_mean_eq_lintegral] using integral_toReal hme ht
  have h2 : (∫ k : ℕ, (k : ℝ)^2 ∂ν) = (offspring_second_moment ν).toReal := by
    have hme : AEMeasurable (fun k : ℕ => (k:ℝ≥0∞)^2) ν :=
      (measurable_of_countable _).aemeasurable
    have ht : ∀ᵐ k : ℕ ∂ν, (k:ℝ≥0∞)^2 < ∞ :=
      ae_of_all _ fun k => ENNReal.pow_lt_top (ENNReal.natCast_lt_top k)
    simpa [ENNReal.toReal_pow,← offspring_second_moment_eq_lintegral] using integral_toReal hme ht
  rw [ProbabilityTheory.variance_eq_sub hLp]
  change (∫ k : ℕ, (k:ℝ)^2 ∂ν) - (∫ k : ℕ, (k:ℝ) ∂ν)^2 = _
  rw [h1,h2,offspring_second_moment_decomposition,ENNReal.toReal_add hfin.1 hfin.2]

section IndependentLabels

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Uniform finite-depth second-moment bound in the subcritical regime, then
monotone convergence and the solved limiting second-moment equation.
The bound is derived, never assumed for the full tree. -/
private theorem subcritical_total_second_equation
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν < 1)
    (hvar : ProbabilityTheory.evariance (fun k : ℕ => (k:ℝ)) ν ≠ ∞) :
    let m := (offspring_mean ν).toReal
    let c := (offspring_factorial_second ν).toReal
    let A := 1/(1-m)
    let B := (∫⁻ ω,(total_progeny_random X ω)^2 ∂μ)
    B ≠ ∞ ∧ B.toReal = 1+2*m*A+m*B.toReal+c*A^2 := by
  dsimp only
  let M := offspring_mean ν
  let C := offspring_factorial_second ν
  let m := M.toReal
  let c := C.toReal
  let A := 1/(1-m)
  let a := fun n => (cumulative_extended_mean μ X n).toReal
  let b := fun n => (cumulative_extended_second μ X n).toReal
  let B := ∫⁻ ω,(total_progeny_random X ω)^2 ∂μ
  let Aext := ∫⁻ ω,total_progeny_random X ω ∂μ
  have hMf : M ≠ ∞ := ne_of_lt (hmean.trans ENNReal.one_lt_top)
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hMf ENNReal.one_ne_top).mpr hmean
  have hden : 0 < 1-m := sub_pos.mpr hm1
  have hnz := hden.ne'
  have hCfin : C ≠ ∞ := by
    have h := (offspring_evariance_finite_iff_second_moment_finite ν).mp hvar
    rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at h
    exact h.1
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hApos : 0 < A := div_pos zero_lt_one hden
  have hAext : Aext = (1-M)⁻¹ := total_progeny_extended_mean μ ν X hm hi hlaw
  have hAfinite : Aext ≠ ∞ := by
    rw [hAext,ENNReal.inv_ne_top]
    exact (tsub_pos_iff_lt.mpr hmean).ne'
  have hAreal : Aext.toReal = A := by
    rw [hAext,ENNReal.toReal_inv,ENNReal.toReal_sub_of_le hmean.le ENNReal.one_ne_top,
      ENNReal.toReal_one]
    exact (one_div _).symm
  have haFin : ∀ n, cumulative_extended_mean μ X n ≠ ∞ := fun n =>
    ne_of_lt ((cumulative_extended_mean_le_total μ X n).trans_lt (lt_of_le_of_ne le_top hAfinite))
  have haLe : ∀ n, a n ≤ A := fun n => hAreal ▸ ENNReal.toReal_mono hAfinite
    (cumulative_extended_mean_le_total μ X n)
  have hb0 : cumulative_extended_second μ X 0 = 1 := by simp [cumulative_extended_second,cumulative_size_zero]
  have hbFin : ∀ n, cumulative_extended_second μ X n ≠ ∞ := by
    intro n
    induction n with
    | zero => rw [hb0]; exact ENNReal.one_ne_top
    | succ n ih =>
      rw [cumulative_extended_second_succ μ ν X hm hi hlaw]
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMf) (haFin n)⟩,
        ENNReal.mul_ne_top hMf ih⟩, ENNReal.mul_ne_top hCfin (ENNReal.pow_ne_top (haFin n))⟩
  have hrec : ∀ n, b (n+1) = 1+2*m*a n+m*b n+c*(a n)^2 := by
    intro n
    change (cumulative_extended_second μ X (n+1)).toReal = _
    rw [cumulative_extended_second_succ μ ν X hm hi hlaw]
    have h1 : (2 * M * cumulative_extended_mean μ X n) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hMf) (haFin n)
    have h2 : (M * cumulative_extended_second μ X n) ≠ ∞ := ENNReal.mul_ne_top hMf (hbFin n)
    have h3 : (C * (cumulative_extended_mean μ X n)^2) ≠ ∞ :=
      ENNReal.mul_ne_top hCfin (ENNReal.pow_ne_top (haFin n))
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,h1⟩,h2⟩) h3,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,h1⟩) h2,
      ENNReal.toReal_add ENNReal.one_ne_top h1]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
    rfl
  let D : ℝ := (1+2*m*A+c*A^2)/(1-m)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hD : D = 1 + 2*m*A + m*D + c*A^2 := by
    dsimp [D]
    field_simp [hnz]
    ring
  have hD1 : (1:ℝ) ≤ D := by
    have h := mul_nonneg hm0 hDpos.le
    nlinarith [mul_nonneg hm0 hApos.le, mul_nonneg hc0 (sq_nonneg A)]
  have hbLe : ∀ n, b n ≤ D := by
    intro n
    induction n with
    | zero => simpa [b,hb0] using hD1
    | succ n ih =>
      rw [hrec]
      calc
        _ ≤ 1+2*m*A+m*D+c*A^2 := by gcongr <;> exact haLe n
        _ = D := hD.symm
  have hBfinite : B ≠ ∞ := by
    change (∫⁻ ω,(total_progeny_random X ω)^2 ∂μ) ≠ ∞
    rw [← (cumulative_moments_iSup μ X hm).2]
    apply ne_of_lt
    apply lt_of_le_of_lt _ (show ENNReal.ofReal D < ∞ from ENNReal.ofReal_lt_top)
    apply iSup_le
    intro n
    apply (ENNReal.toReal_le_toReal (hbFin n) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hDpos.le]
    exact hbLe n
  have hamono : Monotone (fun n => cumulative_extended_mean μ X n) :=
    fun i j hij => lintegral_mono fun ω => by exact_mod_cast cumulative_size_mono _ hij
  have hbmono : Monotone (fun n => cumulative_extended_second μ X n) :=
    fun i j hij => lintegral_mono fun ω =>
      pow_le_pow_left' (by exact_mod_cast cumulative_size_mono (fun v => X v ω) hij) 2
  have haLim : Tendsto a atTop (𝓝 A) := by
    have h := tendsto_atTop_iSup hamono
    rw [(cumulative_moments_iSup μ X hm).1] at h
    rw [← hAreal]
    exact (ENNReal.tendsto_toReal hAfinite).comp h
  have hbLim : Tendsto b atTop (𝓝 B.toReal) := by
    have h := tendsto_atTop_iSup hbmono
    rw [(cumulative_moments_iSup μ X hm).2] at h
    exact (ENNReal.tendsto_toReal hBfinite).comp h
  have hcst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hrecLim := ((hcst.add (haLim.const_mul (2*m))).add (hbLim.const_mul m)).add
    ((haLim.pow 2).const_mul c)
  have hshift := hbLim.comp (tendsto_add_atTop_nat 1)
  have hEq : B.toReal = 1+2*m*A+m*B.toReal+c*A^2 :=
    tendsto_nhds_unique hshift (hrecLim.congr fun n => (hrec n).symm)
  exact ⟨hBfinite,hEq⟩

/-- Full subcritical variance theorem for the true total progeny. Its
square integrability follows from finite-depth estimates, not an a priori
second-moment assumption on the total. -/
theorem subcritical_total_progeny_variance
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hmean : offspring_mean ν < 1)
    (hvar : ProbabilityTheory.evariance (fun k : ℕ => (k:ℝ)) ν ≠ ∞) :
    (∫⁻ ω,(total_progeny_random X ω)^2 ∂μ) ≠ ∞ ∧
    ProbabilityTheory.variance (fun ω => (total_progeny_random X ω).toReal) μ =
      ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν /
      (1-(offspring_mean ν).toReal)^3 := by
  obtain ⟨hBfinite,hB⟩ := subcritical_total_second_equation μ ν X hm hi hlaw hmean hvar
  obtain ⟨hAE,hA⟩ := subcritical_total_progeny_mean μ ν X hm hi hlaw hmean
  let m := (offspring_mean ν).toReal
  let A := 1/(1-m)
  let c := (offspring_factorial_second ν).toReal
  let B := ∫⁻ ω,(total_progeny_random X ω)^2 ∂μ
  have hm1 : m < 1 := by
    simpa [m] using (ENNReal.toReal_lt_toReal (ne_of_lt (hmean.trans ENNReal.one_lt_top))
      ENNReal.one_ne_top).mpr hmean
  have hnz := (sub_pos.mpr hm1).ne'
  have hme : Measurable (total_progeny_random X) := measurable_total_progeny_random X hm
  have h2me : AEMeasurable (fun ω => (total_progeny_random X ω)^2) μ :=
    (hme.pow_const 2).aemeasurable
  have hhi := integrable_toReal_of_lintegral_ne_top h2me hBfinite
  have hLp : MemLp (fun ω => (total_progeny_random X ω).toReal) 2 μ :=
    (memLp_two_iff_integrable_sq hme.ennreal_toReal.aestronglyMeasurable).mpr
      (by simpa [ENNReal.toReal_pow] using hhi)
  have hBreal : (∫ ω,(total_progeny_random X ω).toReal^2 ∂μ) = B.toReal := by
    have ht : ∀ᵐ ω ∂μ,(total_progeny_random X ω)^2 < ∞ :=
      hAE.mono fun ω h => ENNReal.pow_lt_top (lt_top_iff_ne_top.mpr h)
    simpa [ENNReal.toReal_pow,B] using integral_toReal h2me ht
  refine ⟨hBfinite, ?_⟩
  rw [ProbabilityTheory.variance_eq_sub hLp]
  change (∫ ω,(total_progeny_random X ω).toReal^2 ∂μ) -
    (∫ ω,(total_progeny_random X ω).toReal ∂μ)^2 = _
  rw [hA,hBreal,offspring_variance_formula ν hvar]
  change B.toReal - A^2 = (c+m-m^2)/(1-m)^3
  change B.toReal = 1+2*m*A+m*B.toReal+c*A^2 at hB
  have hAeq : A*(1-m) = 1 := by dsimp [A]; field_simp [hnz]
  have hB' : B.toReal*(1-m) = 1+2*m*A+c*A^2 := by linarith
  apply (eq_div_iff (pow_ne_zero _ hnz)).2
  calc
    (B.toReal-A^2)*(1-m)^3 =
      (B.toReal*(1-m))*(1-m)^2 - (A*(1-m))^2*(1-m) := by ring
    _ = _ := by
      rw [hB',hAeq]
      dsimp [A]
      field_simp [hnz]
      ring

omit [IsProbabilityMeasure μ] in
/-- If the offspring variance is infinite, the true total progeny has
infinite second moment: its first two levels already contain the root
and all of its immediate children. This applies even in the strictly
subcritical case, where the mean and total are finite almost surely. -/
theorem total_progeny_second_infinite_of_offspring_variance_infinite
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hlaw : μ.map (X []) = ν)
    (hvar : ProbabilityTheory.evariance (fun k : ℕ => (k:ℝ)) ν = ∞) :
    (∫⁻ ω,(total_progeny_random X ω)^2 ∂μ) = ∞ := by
  have hm2 : offspring_second_moment ν = ∞ := by
    by_contra h
    exact ((offspring_evariance_finite_iff_second_moment_finite ν).mpr h) hvar
  have hle : ∀ ω, (X [] ω:ℝ≥0∞) ≤ total_progeny_random X ω := by
    intro ω
    have hc : cumulative_size 1 (fun v => X v ω) = 1+X [] ω := by
      change cumulative_size (0+1) (fun v => X v ω) = _
      rw [cumulative_size_succ]
      simp [cumulative_size_zero]
    have h : (X [] ω:ℝ≥0∞) ≤ (cumulative_size 1 (fun v => X v ω):ℝ≥0∞) := by
      rw [hc,Nat.cast_add,Nat.cast_one]
      exact le_add_left le_rfl
    exact h.trans (le_iSup (fun n : ℕ => (cumulative_size n (fun v => X v ω):ℝ≥0∞)) 1)
  have hmoment : (∫⁻ ω,(X [] ω:ℝ≥0∞)^2 ∂μ) = ∞ := by
    rw [← lintegral_map (measurable_of_countable fun k : ℕ => (k:ℝ≥0∞)^2) (hm []),
      hlaw,← offspring_second_moment_eq_lintegral,hm2]
  apply le_antisymm le_top
  rw [← hmoment]
  exact lintegral_mono fun ω => pow_le_pow_left' (hle ω) 2

end IndependentLabels
end MathLibrary.Probability.BranchingProcesses

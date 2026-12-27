import MathLibrary.Probability.BranchingProcesses.FiniteMeanMarkedSpine
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Actual side children of the marked individual at depth k. -/
def spine_side_children (S : ℕ → SpinePick) (k : ℕ) : Finset ℕ :=
  (Finset.range (S k).val.1).erase (S k).val.2

theorem spine_side_children_card (S : ℕ → SpinePick) (k : ℕ) :
    (spine_side_children S k).card=(S k).val.1-1 := by
  rw [spine_side_children,Finset.card_erase_of_mem (Finset.mem_range.mpr (S k).2),Finset.card_range]

/-- A side child's descendants use the original ordinary label family,
not any further spine-modified offspring counts. -/
theorem spine_side_subtree_family_eq (S : ℕ → SpinePick) (O : Label → ℕ)
    (k j : ℕ) (hj : j∈spine_side_children S k) :
    (fun w=>marked_spine_family S O (marked_spine_label S k++[j]++w)) =
      fun w=>O (marked_spine_label S k++[j]++w) := by
  have hn : j≠(S k).val.2 := (Finset.mem_erase.mp hj).1
  apply off_spine_descendant_family_eq
  have hlen : (marked_spine_label S k++[j]).length=k+1 := by simp [marked_spine_length]
  rw [hlen,marked_spine_label]
  intro he
  exact hn (List.cons.inj (List.append_cancel_left he)).1

/-- Actual population r levels below the depth-k marked individual. -/
def spine_subtree_generation (S : ℕ → SpinePick) (O : Label → ℕ)
    (k r : ℕ) : ℕ :=
  generation_size r (fun w=>marked_spine_family S O (marked_spine_label S k++w))

/-- Ordinary descendants of all genuine side children at depth k,
r further levels below the side-child roots. -/
def spine_side_generation (S : ℕ → SpinePick) (O : Label → ℕ)
    (k r : ℕ) : ℕ :=
  ∑ j ∈ spine_side_children S k,generation_size r (fun w=>O (marked_spine_label S k++[j]++w))

/-- Splitting one marked individual's true children separates the next
marked subtree from all ordinary side subtrees, with no double counting. -/
theorem spine_subtree_generation_succ (S : ℕ → SpinePick) (O : Label → ℕ)
    (k r : ℕ) :
    spine_subtree_generation S O k (r+1) =
      spine_subtree_generation S O (k+1) r + spine_side_generation S O k r := by
  let f := fun j=>generation_size r (fun w=>marked_spine_family S O (marked_spine_label S k++[j]++w))
  have hroot : marked_spine_family S O (marked_spine_label S k)=(S k).val.1 := by
    simp [marked_spine_family,marked_spine_length]
  have hsum : spine_subtree_generation S O k (r+1)=∑ j ∈ Finset.range (S k).val.1,f j := by
    unfold spine_subtree_generation
    rw [generation_size,List.append_nil,hroot]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    funext w
    dsimp only [child_family,f]
    rw [List.append_assoc]
    rfl
  rw [hsum,← Finset.add_sum_erase _ f (Finset.mem_range.mpr (S k).2)]
  have hsp : f (S k).val.2=spine_subtree_generation S O (k+1) r := by
    unfold spine_subtree_generation
    rw [marked_spine_label]
  rw [hsp]
  change _+∑ j ∈ spine_side_children S k,f j = _
  congr 1
  unfold spine_side_generation
  exact Finset.sum_congr rfl fun j hj=>congrArg (generation_size r) (spine_side_subtree_family_eq S O k j hj)

/-- A deterministic pathwise decomposition of every marked subtree into
the final marked individual and its side subtrees at every intermediate depth. -/
theorem spine_subtree_generation_decomposition (S : ℕ → SpinePick) (O : Label → ℕ)
    (k r : ℕ) :
    spine_subtree_generation S O k r =
      1+∑ t ∈ Finset.range r,spine_side_generation S O (k+t) (r-t-1) := by
  induction r generalizing k with
  | zero => simp [spine_subtree_generation,generation_size]
  | succ r ih =>
    rw [spine_subtree_generation_succ,ih,Finset.sum_range_succ']
    have hs : (∑ t ∈ Finset.range r,spine_side_generation S O (k+1+t) (r-t-1))=
        ∑ t ∈ Finset.range r,spine_side_generation S O (k+(t+1)) (r+1-(t+1)-1) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [show k+1+t=k+(t+1) by omega,show r-t-1=r+1-(t+1)-1 by omega]
    rw [hs]
    simp only [Nat.add_zero,Nat.sub_zero,Nat.add_sub_cancel]
    omega

/-- The actual complete marked generation is the marked individual plus
the ordinary descendants of every side root born before that generation. -/
theorem marked_generation_side_decomposition (S : ℕ → SpinePick) (O : Label → ℕ) (n : ℕ) :
    generation_size n (marked_spine_family S O)=
      1+∑ k ∈ Finset.range n,spine_side_generation S O k (n-k-1) := by
  simpa [spine_subtree_generation,marked_spine_label] using
    spine_subtree_generation_decomposition S O 0 n

/-- Any specified prefix-label subtree of the original ordinary family
has exactly the same expected generation counts, because concatenation
is injective and preserves the actual independent offspring law. -/
theorem spine_ordinary_subtree_generation_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (u : Label) (r : ℕ) :
    (∫⁻ O : Label → ℕ,(generation_size r (fun w=>O (u++w)):ℝ≥0∞)
      ∂infinitePi (fun _ : Label=>ν))=(offspring_mean ν)^r := by
  let P := infinitePi (fun _ : Label=>ν)
  let X := fun w : Label=>fun O : Label→ℕ=>O (u++w)
  have hbase : iIndepFun (fun w : Label=>fun O : Label→ℕ=>O w) P :=
    iIndepFun_infinitePi (P:=fun _ : Label=>ν) (fun _=>measurable_id)
  have hX : iIndepFun X P := hbase.precomp (show Function.Injective (fun w : Label=>u++w) from
    fun _ _ h=>List.append_cancel_left h)
  have hm (w : Label) : Measurable (X w) := measurable_pi_apply _
  have hlaw (w : Label) : P.map (X w)=ν := infinitePi_map_eval _ _
  exact generation_extended_mean_eq_pow P ν X hm hX hlaw r

private theorem measurable_spine_ordinary_subtree_generation (u : Label) (r : ℕ) :
    Measurable (fun O : Label → ℕ=>(generation_size r (fun w=>O (u++w)):ℝ≥0∞)) :=
  (measurable_of_countable fun k : ℕ=>(k:ℝ≥0∞)).comp
    ((measurable_generation_size r).comp (measurable_pi_lambda _ fun _=>measurable_pi_apply _))

/-- For fixed entire marked stream, the exact ordinary expectation of all
side-subtree counts at depth k is (ξ_k−1)m^r. It only uses the finite
mean, not the second moment or independence of the side counts. -/
theorem spine_side_generation_slice_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (S : ℕ → SpinePick) (k r : ℕ) :
    (∫⁻ O : Label→ℕ,(spine_side_generation S O k r:ℝ≥0∞) ∂infinitePi (fun _ : Label=>ν))=
      ((S k).val.1-1:ℕ)*(offspring_mean ν)^r := by
  simp only [spine_side_generation,Nat.cast_sum]
  rw [lintegral_finset_sum (spine_side_children S k)
    (fun j _=>measurable_spine_ordinary_subtree_generation (marked_spine_label S k++[j]) r)]
  simp_rw [spine_ordinary_subtree_generation_mean ν]
  rw [Finset.sum_const,spine_side_children_card,nsmul_eq_mul]

/-- Fixed-marked-stream slice mean: all marked generations have exactly
one marked individual and the actual sum of ordinary side-subtree means. -/
theorem marked_generation_slice_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (S : ℕ → SpinePick) (n : ℕ) :
    (∫⁻ O : Label→ℕ,(generation_size n (marked_spine_family S O):ℝ≥0∞)
      ∂infinitePi (fun _ : Label=>ν))=
      1+∑ k ∈ Finset.range n,((S k).val.1-1:ℕ)*(offspring_mean ν)^(n-k-1) := by
  simp_rw [marked_generation_side_decomposition,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  rw [lintegral_finset_sum (Finset.range n)]
  · exact congrArg (1+·) (Finset.sum_congr rfl fun k _=>spine_side_generation_slice_mean ν S k (n-k-1))
  · intro k _
    simp only [spine_side_generation,Nat.cast_sum]
    exact Finset.measurable_sum _ fun j _=>measurable_spine_ordinary_subtree_generation
      (marked_spine_label S k++[j]) (n-k-1)


abbrev FiniteMeanMarkedSpace := (ℕ → SpinePick) × (Label → ℕ)

/-- Nonnegative extended normalized population of the actual marked tree.
This representation is essential where the marked measure itself has an
infinite population expectation. -/
noncomputable def marked_normalized_generation (ν : Measure ℕ) (n : ℕ)
    (z : FiniteMeanMarkedSpace) : ℝ≥0∞ :=
  (generation_size n (marked_spine_family z.1 z.2):ℝ≥0∞)*(offspring_mean ν)⁻¹^n

theorem measurable_marked_normalized_generation (ν : Measure ℕ) (n : ℕ) :
    Measurable (marked_normalized_generation ν n) :=
  ((measurable_of_countable fun k : ℕ=>(k:ℝ≥0∞)).comp
    ((measurable_generation_size n).comp measurable_marked_spine_family)).mul_const _

theorem marked_normalized_generation_toReal (ν : Measure ℕ) (n : ℕ)
    (z : FiniteMeanMarkedSpace) :
    (marked_normalized_generation ν n z).toReal =
      finite_mean_growth_weight ν n (marked_spine_family z.1 z.2) := by
  simp [marked_normalized_generation,finite_mean_growth_weight,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_pow,ENNReal.toReal_inv,div_eq_mul_inv,inv_pow]

/-- The candidate conditional mean depends only on the marked counts,
and includes actual contribution m^-n from the marked endpoint. -/
noncomputable def spine_side_conditional_mean (ν : Measure ℕ) (n : ℕ)
    (S : ℕ → SpinePick) : ℝ≥0∞ :=
  (offspring_mean ν)⁻¹^n+
    ∑ k ∈ Finset.range n,((S k).val.1-1:ℕ)*(offspring_mean ν)⁻¹^(k+1)

theorem measurable_spine_side_conditional_mean (ν : Measure ℕ) (n : ℕ) :
    Measurable (spine_side_conditional_mean ν n) := by
  apply measurable_const.add
  exact Finset.measurable_sum _ fun k _=>
    ((measurable_of_countable (fun p : SpinePick=>((p.val.1-1:ℕ):ℝ≥0∞))).comp
      (measurable_pi_apply k)).mul_const _

/-- The conditional mass is finite at every marked stream for every finite
generation, even when its unconditional expectation is infinite. -/
theorem spine_side_conditional_mean_ne_top (ν : Measure ℕ) (hm0 : offspring_mean ν≠0)
    (n : ℕ) (S : ℕ → SpinePick) :
    spine_side_conditional_mean ν n S≠∞ := by
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0),?_⟩
  exact ENNReal.sum_ne_top.mpr fun k _=>ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0))

private theorem spine_mean_scale_cancel (m : ℝ≥0∞) (hm0 : m≠0) (hmfin : m≠∞)
    (n k : ℕ) (hk : k<n) : m^(n-k-1)*m⁻¹^n=m⁻¹^(k+1) := by
  have h : n=n-k-1+(k+1) := by omega
  have hcancel : m^(n-k-1)*m⁻¹^(n-k-1)=1 := by rw [← mul_pow,ENNReal.mul_inv_cancel hm0 hmfin,one_pow]
  calc
    _ = m^(n-k-1)*(m⁻¹^(n-k-1)*m⁻¹^(k+1)) := by
      rw [← pow_add,← h]
    _ = _ := by rw [← mul_assoc,hcancel,one_mul]

/-- The true conditional slice integral of the normalized population over
all ordinary labels, with the marked stream held fixed, equals (12.1). -/
theorem marked_normalized_generation_slice_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (n : ℕ) (S : ℕ → SpinePick) :
    (∫⁻ O : Label→ℕ,marked_normalized_generation ν n (S,O) ∂infinitePi (fun _ : Label=>ν))=
      spine_side_conditional_mean ν n S := by
  let m := offspring_mean ν
  change (∫⁻ O : Label→ℕ,(generation_size n (marked_spine_family S O):ℝ≥0∞)*m⁻¹^n
    ∂infinitePi (fun _ : Label=>ν))=_
  have hf : Measurable (fun O : Label→ℕ=>(generation_size n (marked_spine_family S O):ℝ≥0∞)) :=
    (measurable_of_countable fun k : ℕ=>(k:ℝ≥0∞)).comp
      ((measurable_generation_size n).comp (measurable_marked_spine_family.comp
      (measurable_const.prodMk measurable_id)))
  rw [lintegral_mul_const _ hf,marked_generation_slice_mean ν S n,add_mul,one_mul,Finset.sum_mul]
  unfold spine_side_conditional_mean
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  change ((S k).val.1-1:ℕ)*m^(n-k-1)*m⁻¹^n=((S k).val.1-1:ℕ)*m⁻¹^(k+1)
  rw [mul_assoc,spine_mean_scale_cancel m hm0 hmfin n k (Finset.mem_range.mp hk)]

/-- The σ-algebra of the complete marked stream in the actual product
space, including all marked offspring counts and their chosen positions. -/
abbrev finite_mean_spine_information : MeasurableSpace FiniteMeanMarkedSpace :=
  MeasurableSpace.comap Prod.fst inferInstance

theorem finite_mean_spine_information_le :
    finite_mean_spine_information ≤ (inferInstance : MeasurableSpace FiniteMeanMarkedSpace) :=
  measurable_fst.comap_le

theorem measurable_spine_side_conditional_mean_information (ν : Measure ℕ) (n : ℕ) :
    Measurable[finite_mean_spine_information] (fun z : FiniteMeanMarkedSpace=>
      spine_side_conditional_mean ν n z.1) :=
  (measurable_spine_side_conditional_mean ν n).comp
    (show Measurable[finite_mean_spine_information] (Prod.fst : FiniteMeanMarkedSpace→(ℕ→SpinePick))
      from measurable_iff_comap_le.mpr le_rfl)

/-- Authentic conditional expectation in the nonnegative extended sense:
for every event determined by the complete marked stream, the normalized
population integral equals the integral of the explicit conditional mean.
The outer integrals may be infinite. -/
theorem spine_side_conditional_setLIntegral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (n : ℕ) (A : Set FiniteMeanMarkedSpace) (hA : MeasurableSet[finite_mean_spine_information] A) :
    (∫⁻ z in A,marked_normalized_generation ν n z ∂finite_mean_marked_spine_space ν hm0 hmfin)=
      ∫⁻ z in A,spine_side_conditional_mean ν n z.1 ∂finite_mean_marked_spine_space ν hm0 hmfin := by
  obtain ⟨B,hB,rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hA
  have he : (Prod.fst : FiniteMeanMarkedSpace→ℕ→SpinePick) ⁻¹' B =
      B ×ˢ (Set.univ : Set (Label→ℕ)) := by ext z;simp
  rw [he,finite_mean_marked_spine_space]
  rw [setLIntegral_prod (marked_normalized_generation ν n)
    (measurable_marked_normalized_generation ν n).aemeasurable,
    setLIntegral_prod (fun z : FiniteMeanMarkedSpace=>spine_side_conditional_mean ν n z.1)
      ((measurable_spine_side_conditional_mean ν n).comp measurable_fst).aemeasurable]
  simp only [Measure.restrict_univ]
  apply lintegral_congr
  intro S
  rw [marked_normalized_generation_slice_mean ν hm0 hmfin n S,lintegral_const,measure_univ,mul_one]

/-- Formula (12.1), as the actual nonnegative conditional expectation
given the entire marked-stream information. This remains valid without
a second moment, so avoids imposing spurious integrability requirements
on the marked probability space. -/
theorem spine_side_conditional_lExpectation (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    (finite_mean_marked_spine_space ν hm0 hmfin)⁻[
      marked_normalized_generation ν n|finite_mean_spine_information] =ᵐ[finite_mean_marked_spine_space ν hm0 hmfin]
      fun z=>spine_side_conditional_mean ν n z.1 := by
  let P := finite_mean_marked_spine_space ν hm0 hmfin
  exact (ae_eq_condLExp finite_mean_spine_information_le P
    (marked_normalized_generation ν n) (measurable_spine_side_conditional_mean_information ν n)
    (fun A hA=>(spine_side_conditional_setLIntegral ν hm0 hmfin n A hA).symm)).symm


/-- Exact real expression in the textbook; nonzero finite mean ensures
every term is indeed finite. -/
theorem spine_side_conditional_mean_toReal (ν : Measure ℕ) (hm0 : offspring_mean ν≠0)
    (n : ℕ) (S : ℕ → SpinePick) :
    (spine_side_conditional_mean ν n S).toReal =
      1/(offspring_mean ν).toReal^n+
        ∑ k ∈ Finset.range n,(((S k).val.1:ℝ)-1)/(offspring_mean ν).toReal^(k+1) := by
  have ht (k : ℕ) : (((S k).val.1-1:ℕ):ℝ≥0∞)*(offspring_mean ν)⁻¹^(k+1)≠∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0))
  rw [spine_side_conditional_mean,ENNReal.toReal_add
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0)) (ENNReal.sum_ne_top.mpr fun k _=>ht k),
    ENNReal.toReal_pow,ENNReal.toReal_inv,inv_pow,← one_div,
    ENNReal.toReal_sum (fun k _=>ht k)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_sub (Nat.zero_lt_of_lt (S k).2),
    Nat.cast_one,ENNReal.toReal_pow,ENNReal.toReal_inv,inv_pow,← div_eq_mul_inv]

/-- The ordinary-label kernel, for each fixed complete marked stream,
has finite normalized-population mean precisely the real rhs of (12.1).
Unlike a global real condExp, this is defined even when variation under
the marked law has infinite expectation. -/
theorem marked_normalized_generation_real_slice_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (n : ℕ) (S : ℕ → SpinePick) :
    (∫ O : Label→ℕ,finite_mean_growth_weight ν n (marked_spine_family S O)
      ∂infinitePi (fun _ : Label=>ν)) =
      1/(offspring_mean ν).toReal^n+
        ∑ k ∈ Finset.range n,(((S k).val.1:ℝ)-1)/(offspring_mean ν).toReal^(k+1) := by
  have hf : Measurable (fun O : Label→ℕ=>marked_normalized_generation ν n (S,O)) :=
    (measurable_marked_normalized_generation ν n).comp (measurable_const.prodMk measurable_id)
  have hfin (O : Label→ℕ) : marked_normalized_generation ν n (S,O)<∞ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lt_top_iff_ne_top.mpr
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0)))
  simp_rw [← marked_normalized_generation_toReal ν n (S,_)]
  rw [integral_toReal hf.aemeasurable (ae_of_all _ hfin),
    marked_normalized_generation_slice_mean ν hm0 hmfin n S,
    spine_side_conditional_mean_toReal ν hm0 n S]

/-- Formula (12.1) in its exact real-valued form, interpreted as the finite
a.e. real representative of the true nonnegative conditional expectation
given the entire marked spine information. -/
theorem spine_side_conditional_mean_formula (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    ∀ᵐ z ∂finite_mean_marked_spine_space ν hm0 hmfin,
      ((finite_mean_marked_spine_space ν hm0 hmfin)⁻[
        marked_normalized_generation ν n|finite_mean_spine_information] z).toReal =
        1/(offspring_mean ν).toReal^n+
          ∑ k ∈ Finset.range n,(((z.1 k).val.1:ℝ)-1)/(offspring_mean ν).toReal^(k+1) := by
  filter_upwards [spine_side_conditional_lExpectation ν hm0 hmfin n] with z hz
  rw [hz,spine_side_conditional_mean_toReal ν hm0 n z.1]

end MathLibrary.Probability.BranchingProcesses

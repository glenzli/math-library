import MathLibrary.Probability.BranchingProcesses.CriticalSpineGeneration
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- The actual quenched count family: a single shared environment fixes
the law of all vertices at a given depth; labels are then independent. -/
noncomputable def depth_offspring_measure (ν : ℕ → Measure ℕ) : Measure (Label → ℕ) :=
  infinitePi (fun v : Label => ν v.length)

instance depth_offspring_probability (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (depth_offspring_measure ν) := by
  unfold depth_offspring_measure
  infer_instance

theorem depth_offspring_eval (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (v : Label) : (depth_offspring_measure ν).map (fun x => x v)=ν v.length :=
  infinitePi_map_eval _ _

theorem depth_offspring_indep (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] :
    iIndepFun (fun v : Label => fun x : Label → ℕ => x v) (depth_offspring_measure ν) :=
  iIndepFun_infinitePi (P:=fun v : Label => ν v.length) (fun _ => measurable_id)

private abbrev depth_X (v : Label) (x : Label → ℕ) := x v

private def depth_split_label : Label → Sigma BlockIndex
  | [] => ⟨none,()⟩
  | i::v => ⟨some i,v⟩

private theorem depth_block_injective :
    Function.Injective (fun v : Sigma BlockIndex => label_in_block v.1 v.2) := by
  apply Function.LeftInverse.injective (g:=depth_split_label)
  intro ⟨i,v⟩
  cases i with
  | none => cases v; rfl
  | some i => rfl

private theorem quenched_block_law (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (i : Option ℕ) :
    (depth_offspring_measure ν).map (offspring_block depth_X i) =
      infinitePi (fun j : BlockIndex i => ν (label_in_block i j).length) := by
  have hinj : Function.Injective (label_in_block i) := by
    cases i with
    | none => intro x y _; cases x; cases y; rfl
    | some i => intro x y h; simpa [label_in_block] using h
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun j => measurable_pi_apply (label_in_block i j))).mp
      ((depth_offspring_indep ν).precomp hinj)
  simpa only [offspring_block,Function.comp_apply,depth_offspring_eval] using h

theorem depth_independent_offspring_blocks (ν : ℕ → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)] :
    iIndepFun (offspring_block depth_X) (depth_offspring_measure ν) := by
  let μ := depth_offspring_measure ν
  let Y : Sigma BlockIndex → (Label → ℕ) → ℕ := fun v x => x (label_in_block v.1 v.2)
  have hy : iIndepFun Y μ := (depth_offspring_indep ν).precomp depth_block_injective
  have hflat := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun v : Sigma BlockIndex => measurable_pi_apply (label_in_block v.1 v.2))).mp hy
  have hflat' : μ.map (fun x (v : Sigma BlockIndex) => Y v x) =
      infinitePi (fun v : Sigma BlockIndex => ν (label_in_block v.1 v.2).length) := by
    simpa only [Y,μ,depth_offspring_eval] using hflat
  have hmB : ∀ i,Measurable (offspring_block depth_X i) :=
    fun i => measurable_pi_lambda _ fun j => measurable_pi_apply (label_in_block i j)
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hmB).2
  have hfun : (fun x i j => offspring_block depth_X i x j) =
      (MeasurableEquiv.piCurry (fun (_ : Option ℕ) (_ : BlockIndex _) => ℕ)) ∘
      (fun x (v : Sigma BlockIndex) => Y v x) := rfl
  have hmY : Measurable (fun x (v : Sigma BlockIndex) => Y v x) :=
    measurable_pi_lambda _ fun v => measurable_pi_apply (label_in_block v.1 v.2)
  rw [hfun,← Measure.map_map (MeasurableEquiv.measurable _) hmY,hflat',
    infinitePi_map_piCurry (fun (i : Option ℕ) (j : BlockIndex i) => ν (label_in_block i j).length)]
  congr 1
  funext i
  exact (quenched_block_law ν i).symm

theorem depth_child_law (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (i : ℕ) :
    (depth_offspring_measure ν).map (fun x => child_family x i) =
      depth_offspring_measure (fun j => ν (j+1)) := by
  have h := quenched_block_law ν (some i)
  simpa [offspring_block,label_in_block,child_family,depth_offspring_measure,Nat.add_comm] using h

private noncomputable def depth_root_product_test (k : ℕ)
    (C : ℕ → (Label → ℕ) → ℝ≥0∞) (i : Option ℕ) :
    (BlockIndex i → ℕ) → ℝ≥0∞ :=
  match i with
  | none => fun f => if f ()=k then 1 else 0
  | some i => C i

private theorem measurable_depth_root_test (k : ℕ)
    {C : ℕ → (Label → ℕ) → ℝ≥0∞} (hC : ∀ i,Measurable (C i)) (i : Option ℕ) :
    Measurable (depth_root_product_test k C i) := by
  cases i with
  | none =>
    change Measurable (fun f : Unit → ℕ => if f ()=k then (1:ℝ≥0∞) else 0)
    exact measurable_const.ite ((MeasurableSet.singleton k).preimage (measurable_pi_apply ())) measurable_const
  | some i => exact hC i

/-- Conditional root-count product integration, with actual shifted
quenched subtree laws. This is not IID over all depth levels. -/
theorem depth_root_subtree_product (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (C : ℕ → (Label → ℕ) → ℝ≥0∞) (hC : ∀ i,Measurable (C i))
    (k : ℕ) (s : Finset ℕ) :
    (∫⁻ x in {x : Label → ℕ | x []=k},∏ i ∈ s,C i (child_family x i)
      ∂depth_offspring_measure ν) =
      ν 0 {k} * ∏ i ∈ s,∫⁻ x,C i x ∂depth_offspring_measure (fun j => ν (j+1)) := by
  let μ := depth_offspring_measure ν
  let K := insert (none : Option ℕ) (s.image some)
  let Y := fun i x => depth_root_product_test k C i (offspring_block depth_X i x)
  have hmY : ∀ i,Measurable (Y i) :=
    fun i => (measurable_depth_root_test k hC i).comp
      (measurable_pi_lambda _ fun j => measurable_pi_apply (label_in_block i j))
  have hiY : iIndepFun Y μ :=
    (depth_independent_offspring_blocks ν).comp _ (measurable_depth_root_test k hC)
  have hroot : MeasurableSet {x : Label → ℕ | x []=k} :=
    (MeasurableSet.singleton k).preimage (measurable_pi_apply [])
  rw [← lintegral_indicator hroot]
  have he : ({x : Label → ℕ | x []=k} : Set (Label → ℕ)).indicator
      (fun x => ∏ i ∈ s,C i (child_family x i)) = fun x => ∏ i ∈ K,Y i x := by
    funext x
    dsimp only [K]
    rw [Finset.prod_insert (by simp),Finset.prod_image (by
      intro i _ j _ h; exact Option.some.inj h)]
    change _ = (if x []=k then 1 else 0)*∏ i ∈ s,C i (child_family x i)
    by_cases h : x []=k
    · rw [Set.indicator_of_mem (show x∈{x : Label → ℕ | x []=k} from h),if_pos h,one_mul]
    · rw [Set.indicator_of_notMem (show x∉{x : Label → ℕ | x []=k} from h),if_neg h,zero_mul]
  rw [he,lintegral_prod_eq_prod_lintegral_of_indepFun K Y hiY hmY]
  dsimp only [K]
  rw [Finset.prod_insert (by simp),Finset.prod_image (by
    intro i _ j _ h; exact Option.some.inj h)]
  have hR : (∫⁻ x,Y none x ∂μ)=ν 0 {k} := by
    have he' : Y none = ({x : Label → ℕ | x []=k}:Set (Label → ℕ)).indicator 1 := by
      funext x
      by_cases hh : x []=k <;> simp [Y,depth_root_product_test,offspring_block,label_in_block,hh]
    rw [he',lintegral_indicator hroot]
    simp only [Pi.one_apply,lintegral_const,Measure.restrict_apply_univ,one_mul]
    change μ ((fun x : Label → ℕ => x []) ⁻¹' {k})=_
    rw [← map_apply (measurable_pi_apply []) (MeasurableSet.singleton k),depth_offspring_eval]
    rfl
  rw [hR]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (∫⁻ x,C i (child_family x i) ∂μ) = _
  rw [← lintegral_map (hC i) (measurable_pi_lambda _ fun v => measurable_pi_apply (i::v)),
    depth_child_law]



noncomputable def depth_generation_mean (ν : ℕ → Measure ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x,(generation_size n x:ℝ≥0∞) ∂depth_offspring_measure ν

noncomputable def depth_generation_second (ν : ℕ → Measure ℕ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x,(generation_size n x:ℝ≥0∞)^2 ∂depth_offspring_measure ν

private theorem depth_root_partition_mean
    (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (n k : ℕ) :
    (∫⁻ ω in {ω | ω [] = k},
      (generation_size (n+1) (ω) : ℝ≥0∞) ∂depth_offspring_measure ν) =
      ν 0 {k} * (k:ℝ≥0∞) * depth_generation_mean (fun j => ν (j+1)) n := by
  have hroot : MeasurableSet {ω : Label → ℕ | ω [] = k} :=
    (MeasurableSet.singleton k).preimage (measurable_pi_apply [])
  let F := fun f : Label → ℕ => (generation_size n f : ℝ≥0∞)
  have hF : Measurable F := (measurable_of_countable fun a : ℕ => (a:ℝ≥0∞)).comp
    (measurable_generation_size n)
  rw [setLIntegral_congr_fun hroot (g := fun ω =>
    ∑ i ∈ Finset.range k, F (child_family ω i)) (fun ω h => by
      change ω [] = k at h
      rw [generation_size,h,Nat.cast_sum])]
  rw [lintegral_finset_sum (Finset.range k) (f := fun i ω => F (child_family ω i))
    (fun i _ => hF.comp (measurable_pi_lambda _ fun v => measurable_pi_apply (i::v)))]
  have hchild : ∀ i : ℕ, (∫⁻ ω in {ω | ω [] = k}, F (child_family ω i) ∂depth_offspring_measure ν) =
      ν 0 {k} * depth_generation_mean (fun j => ν (j+1)) n := by
    intro i
    simpa [depth_generation_mean,F] using
      depth_root_subtree_product ν (fun _ => F) (fun _ => hF) k {i}
  simp_rw [hchild]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

theorem depth_generation_mean_succ
    (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (n : ℕ) :
    depth_generation_mean ν (n+1) =
      offspring_mean (ν 0) * depth_generation_mean (fun j => ν (j+1)) n := by
  let E := fun k : ℕ => {ω : Label → ℕ | ω [] = k}
  have hU : (⋃ k : ℕ,E k) = univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true,E,mem_setOf_eq]
    exact ⟨ω [],rfl⟩
  have hme : ∀ k, MeasurableSet (E k) :=
    fun k => (MeasurableSet.singleton k).preimage (measurable_pi_apply [])
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) :=
    fun i j hij => Set.disjoint_left.mpr fun ω hi' hj' => hij (hi'.symm.trans hj')
  unfold depth_generation_mean
  rw [← setLIntegral_univ,← hU,lintegral_iUnion hme hd]
  have he : ∀ k, (∫⁻ ω in E k, (generation_size (n+1) (ω):ℝ≥0∞) ∂depth_offspring_measure ν) =
      ν 0 {k} * (k:ℝ≥0∞) * depth_generation_mean (fun j => ν (j+1)) n :=
    fun k => depth_root_partition_mean ν n k
  simp_rw [he]
  rw [offspring_mean,← ENNReal.tsum_mul_right]
  congr 1
  funext k
  rw [mul_comm (ν 0 {k})]
  rfl

private theorem depth_root_partition_second
    (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (n k : ℕ) :
    (∫⁻ ω in {ω | ω [] = k},
      (generation_size (n+1) (ω):ℝ≥0∞)^2 ∂depth_offspring_measure ν) =
      ν 0 {k} * ((k:ℝ≥0∞)*depth_generation_second (fun j => ν (j+1)) n+
        (k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(depth_generation_mean (fun j => ν (j+1)) n)^2) := by
  let R := {ω : Label → ℕ | ω [] = k}
  let s := Finset.range k
  let F := fun f : Label → ℕ => (generation_size n f:ℝ≥0∞)
  let Y := fun i ω => F (child_family ω i)
  let a := depth_generation_mean (fun j => ν (j+1)) n
  let b := depth_generation_second (fun j => ν (j+1)) n
  have hroot : MeasurableSet R := (MeasurableSet.singleton k).preimage (measurable_pi_apply [])
  have hF : Measurable F := (measurable_of_countable fun l : ℕ => (l:ℝ≥0∞)).comp
    (measurable_generation_size n)
  have hY : ∀ i, Measurable (Y i) :=
    fun i => hF.comp (measurable_pi_lambda _ fun v => measurable_pi_apply (i::v))
  change (∫⁻ ω in R, (generation_size (n+1) (ω):ℝ≥0∞)^2 ∂depth_offspring_measure ν) = _
  rw [setLIntegral_congr_fun hroot (g := fun ω =>
    (∑ i ∈ s,Y i ω)^2) (fun ω h => by
      change ω [] = k at h
      rw [generation_size,h,Nat.cast_sum])]
  have hB : (∫⁻ ω in R, (∑ i ∈ s,Y i ω)^2 ∂depth_offspring_measure ν) =
      (k:ℝ≥0∞)*(ν 0 {k}*b) +
      (k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(ν 0 {k}*a^2) := by
    have hexp : (fun ω => (∑ i ∈ s,Y i ω)^2) =
      (fun ω => ∑ i ∈ s, ∑ j ∈ s, Y i ω*Y j ω) := by
      funext ω
      rw [pow_two,Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hexp,lintegral_finset_sum s (f := fun i ω => ∑ j ∈ s,Y i ω*Y j ω)
      (fun i _ => Finset.measurable_sum _ fun j _ => (hY i).mul (hY j))]
    have hinner : ∀ i, (∫⁻ ω in R, ∑ j ∈ s,Y i ω*Y j ω ∂depth_offspring_measure ν) =
        ∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂depth_offspring_measure ν :=
      fun i => lintegral_finset_sum s (fun j _ => (hY i).mul (hY j))
    simp_rw [hinner]
    have hdiag : ∀ i, (∫⁻ ω in R,Y i ω*Y i ω ∂depth_offspring_measure ν) = ν 0 {k}*b := by
      intro i
      simpa [Y,F,b,R,depth_generation_second,pow_two] using
        depth_root_subtree_product ν (fun _ f => F f * F f)
          (fun _ => hF.mul hF) k {i}
    have hoff : ∀ i j, i ≠ j → (∫⁻ ω in R,Y i ω*Y j ω ∂depth_offspring_measure ν) = ν 0 {k}*a^2 := by
      intro i j hij
      have h := depth_root_subtree_product ν (fun _ => F)
        (fun _ => hF) k ({i,j}:Finset ℕ)
      simp_rw [Finset.prod_pair hij] at h
      simpa [Y,R,pow_two,a,depth_generation_mean,F] using h
    have hsrow : ∀ i ∈ s, (∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂depth_offspring_measure ν) =
          ν 0 {k}*b + ((k-1:ℕ):ℝ≥0∞)*(ν 0 {k}*a^2) := by
      intro i hi'
      rw [← Finset.add_sum_erase s _ hi',hdiag]
      have hsum : (∑ j ∈ s.erase i, ∫⁻ ω in R,Y i ω*Y j ω ∂depth_offspring_measure ν) =
          ∑ _j ∈ s.erase i, ν 0 {k}*a^2 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hoff i j (Ne.symm (Finset.mem_erase.mp hj).1)
      rw [hsum,Finset.sum_const,Finset.card_erase_of_mem hi',nsmul_eq_mul]
      simp [s]
    calc
      ∑ i ∈ s, ∑ j ∈ s, ∫⁻ ω in R,Y i ω*Y j ω ∂depth_offspring_measure ν =
        ∑ _i ∈ s, (ν 0 {k}*b + ((k-1:ℕ):ℝ≥0∞)*(ν 0 {k}*a^2)) :=
          Finset.sum_congr rfl hsrow
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; simp [s]; ring
  rw [hB]
  change (k:ℝ≥0∞)*(ν 0 {k}*b)+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*(ν 0 {k}*a^2) = _
  ring

theorem depth_generation_second_succ
    (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] (n : ℕ) :
    depth_generation_second ν (n+1) =
      offspring_mean (ν 0)*depth_generation_second (fun j => ν (j+1)) n +
      offspring_factorial_second (ν 0)*(depth_generation_mean (fun j => ν (j+1)) n)^2 := by
  let E := fun k : ℕ => {ω : Label → ℕ | ω [] = k}
  let a := depth_generation_mean (fun j => ν (j+1)) n
  let b := depth_generation_second (fun j => ν (j+1)) n
  have hU : (⋃ k : ℕ,E k) = univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true,E,mem_setOf_eq]
    exact ⟨ω [],rfl⟩
  have hme : ∀ k, MeasurableSet (E k) :=
    fun k => (MeasurableSet.singleton k).preimage (measurable_pi_apply [])
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) :=
    fun i j hij => Set.disjoint_left.mpr fun ω hi' hj' => hij (hi'.symm.trans hj')
  change (∫⁻ ω,(generation_size (n+1) (ω):ℝ≥0∞)^2 ∂depth_offspring_measure ν) = _
  rw [← setLIntegral_univ,← hU,lintegral_iUnion hme hd]
  have he : ∀ k, (∫⁻ ω in E k,(generation_size (n+1) (ω):ℝ≥0∞)^2 ∂depth_offspring_measure ν) =
      ν 0 {k}*((k:ℝ≥0∞)*b+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*a^2) :=
    fun k => depth_root_partition_second ν n k
  simp_rw [he]
  have hsplit : (fun k : ℕ => ν 0 {k}*
      ((k:ℝ≥0∞)*b+(k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*a^2)) =
      (fun k : ℕ => ((k:ℝ≥0∞)*ν 0 {k})*b + ((k:ℝ≥0∞)*((k-1:ℕ):ℝ≥0∞)*ν 0 {k})*a^2) := by
    funext k
    ring
  rw [hsplit,ENNReal.tsum_add,ENNReal.tsum_mul_right,ENNReal.tsum_mul_right]
  rfl



/-- The true quenched generation first moment is the product of the
successive environment means (including the initial empty product). -/
theorem depth_generation_mean_product (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (n : ℕ) : depth_generation_mean ν n = ∏ j ∈ Finset.range n,offspring_mean (ν j) := by
  induction n generalizing ν with
  | zero => simp [depth_generation_mean,generation_size]
  | succ n ih =>
    rw [depth_generation_mean_succ,ih,Finset.prod_range_succ',mul_comm]

/-- Real offspring mean and actual variance; all functions retain the
dependence on the shared depth environment. -/
noncomputable def depth_mean_real (ν : ℕ → Measure ℕ) (j : ℕ) : ℝ :=
  (offspring_mean (ν j)).toReal

noncomputable def depth_variance (ν : ℕ → Measure ℕ) (j : ℕ) : ℝ :=
  ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) (ν j)

noncomputable def depth_mean_product (ν : ℕ → Measure ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n,depth_mean_real ν j

theorem depth_mean_product_succ (ν : ℕ → Measure ℕ) (n : ℕ) :
    depth_mean_product ν (n+1) =
      depth_mean_real ν 0*depth_mean_product (fun j => ν (j+1)) n := by
  unfold depth_mean_product depth_mean_real
  rw [Finset.prod_range_succ',mul_comm]

theorem depth_mean_product_pos (ν : ℕ → Measure ℕ)
    (hm : ∀ j,0<depth_mean_real ν j) (n : ℕ) : 0<depth_mean_product ν n :=
  Finset.prod_pos fun j _ => hm j

theorem depth_generation_mean_real (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (n : ℕ) : (depth_generation_mean ν n).toReal=depth_mean_product ν n := by
  rw [depth_generation_mean_product,ENNReal.toReal_prod]
  rfl

private theorem depth_factorial_moment_identity (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hfin : offspring_second_moment ν≠∞) :
    (offspring_factorial_second ν).toReal =
      ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) ν + (offspring_mean ν).toReal^2-
        (offspring_mean ν).toReal := by
  have hvar := (offspring_evariance_finite_iff_second_moment_finite ν).mpr hfin
  rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at hfin
  have hm : AEStronglyMeasurable (fun k : ℕ => (k:ℝ)) ν :=
    (measurable_of_countable _).aestronglyMeasurable
  have hLp := (evariance_lt_top_iff_memLp hm).mp (lt_of_le_of_ne le_top hvar)
  have h1 : (∫ k : ℕ,(k:ℝ) ∂ν)=(offspring_mean ν).toReal := by
    have hme : AEMeasurable (fun k : ℕ => (k:ℝ≥0∞)) ν := (measurable_of_countable _).aemeasurable
    have ht : ∀ᵐ k : ℕ ∂ν,(k:ℝ≥0∞)<∞ := ae_of_all _ fun k => ENNReal.natCast_lt_top k
    simpa [← offspring_mean_eq_lintegral] using integral_toReal hme ht
  have h2 : (∫ k : ℕ,(k:ℝ)^2 ∂ν)=(offspring_second_moment ν).toReal := by
    have hme : AEMeasurable (fun k : ℕ => (k:ℝ≥0∞)^2) ν :=
      (measurable_of_countable _).aemeasurable
    have ht : ∀ᵐ k : ℕ ∂ν,(k:ℝ≥0∞)^2<∞ :=
      ae_of_all _ fun k => ENNReal.pow_lt_top (ENNReal.natCast_lt_top k)
    simpa [ENNReal.toReal_pow,← offspring_second_moment_eq_lintegral] using integral_toReal hme ht
  rw [ProbabilityTheory.variance_eq_sub hLp]
  change _=(∫ k : ℕ,(k:ℝ)^2 ∂ν)-(∫ k : ℕ,(k:ℝ) ∂ν)^2+_ - _
  rw [h1,h2,offspring_second_moment_decomposition,ENNReal.toReal_add hfin.1 hfin.2]
  ring

private theorem depth_mean_ne_top (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞) (n : ℕ) :
    depth_generation_mean ν n≠∞ := by
  rw [depth_generation_mean_product]
  apply ENNReal.prod_ne_top
  intro j _
  have h := hfin j
  rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at h
  exact h.2

theorem depth_second_ne_top (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞) (n : ℕ) :
    depth_generation_second ν n≠∞ := by
  induction n generalizing ν with
  | zero => simp [depth_generation_second,generation_size]
  | succ n ih =>
    rw [depth_generation_second_succ,ENNReal.add_ne_top]
    have h0 := hfin 0
    rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at h0
    exact ⟨ENNReal.mul_ne_top h0.2 (ih _ (fun j => hfin (j+1))),
      ENNReal.mul_ne_top h0.1 (ENNReal.pow_ne_top (depth_mean_ne_top _ (fun j => hfin (j+1)) n))⟩

theorem depth_second_real_succ (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞) (n : ℕ) :
    (depth_generation_second ν (n+1)).toReal =
      depth_mean_real ν 0*(depth_generation_second (fun j => ν (j+1)) n).toReal+
      (depth_variance ν 0+(depth_mean_real ν 0)^2-depth_mean_real ν 0)*
        (depth_mean_product (fun j => ν (j+1)) n)^2 := by
  have h0 := hfin 0
  rw [offspring_second_moment_decomposition,ENNReal.add_ne_top] at h0
  rw [depth_generation_second_succ,ENNReal.toReal_add
    (ENNReal.mul_ne_top h0.2 (depth_second_ne_top _ (fun j => hfin (j+1)) n))
    (ENNReal.mul_ne_top h0.1 (ENNReal.pow_ne_top (depth_mean_ne_top _ (fun j => hfin (j+1)) n))),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,depth_generation_mean_real,
    depth_factorial_moment_identity (ν 0) (hfin 0)]
  rfl

/-- Exact first statement of Proposition 9.1: the true normalized
second generation moment for every fixed sequence of environments. -/
theorem depth_normalized_second_moment (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞)
    (hm : ∀ j,0<depth_mean_real ν j) (n : ℕ) :
    (depth_generation_second ν n).toReal/(depth_mean_product ν n)^2 =
      1+∑ j ∈ Finset.range n,depth_variance ν j/
        ((depth_mean_real ν j)^2*depth_mean_product ν j) := by
  induction n generalizing ν with
  | zero => simp [depth_generation_second,generation_size,depth_mean_product]
  | succ n ih =>
    let ν' := fun j => ν (j+1)
    have hm0 := hm 0
    have hprod := depth_mean_product_pos ν' (fun j => hm (j+1)) n
    have hrec := depth_second_real_succ ν hfin n
    rw [hrec,depth_mean_product_succ]
    have hshift := ih ν' (fun j => hfin (j+1)) (fun j => hm (j+1))
    have hterm (j : ℕ) :
        depth_variance ν (j+1)/((depth_mean_real ν (j+1))^2*depth_mean_product ν (j+1)) =
          (depth_mean_real ν 0)⁻¹*(depth_variance ν' j/
            ((depth_mean_real ν' j)^2*depth_mean_product ν' j)) := by
      rw [depth_mean_product_succ]
      have hp := depth_mean_product_pos ν' (fun j => hm (j+1)) j
      change _ = _
      dsimp [ν',depth_mean_real,depth_variance] at *
      field_simp [(hm (j+1)).ne',hm0.ne',hp.ne']
    rw [Finset.sum_range_succ' (f:=fun j => depth_variance ν j/
        ((depth_mean_real ν j)^2*depth_mean_product ν j))]
    simp_rw [hterm,← Finset.mul_sum]
    rw [← sub_eq_iff_eq_add] at hshift
    have hs : (∑ j ∈ Finset.range n,depth_variance ν' j/
        ((depth_mean_real ν' j)^2*depth_mean_product ν' j)) =
        (depth_generation_second ν' n).toReal/(depth_mean_product ν' n)^2-1 := by linarith
    rw [hs,show depth_mean_product ν 0=1 by simp [depth_mean_product]]
    change (depth_mean_real ν 0*(depth_generation_second ν' n).toReal+
      (depth_variance ν 0+(depth_mean_real ν 0)^2-depth_mean_real ν 0)*
        (depth_mean_product ν' n)^2)/(depth_mean_real ν 0*depth_mean_product ν' n)^2 = _
    field_simp [hm0.ne',hprod.ne']
    ring


theorem depth_generation_real_mean (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (n : ℕ) :
    (∫ x,(generation_size n x:ℝ) ∂depth_offspring_measure ν)=depth_mean_product ν n := by
  have h := integral_toReal (μ:=depth_offspring_measure ν)
    ((measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp
      (measurable_generation_size n)).aemeasurable
    (ae_of_all _ fun x => ENNReal.natCast_lt_top (generation_size n x))
  rw [← depth_generation_mean_real ν n]
  simpa [depth_generation_mean] using h

theorem depth_generation_real_second (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (n : ℕ) :
    (∫ x,(generation_size n x:ℝ)^2 ∂depth_offspring_measure ν)=
      (depth_generation_second ν n).toReal := by
  have h := integral_toReal (μ:=depth_offspring_measure ν)
    (((measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp
      (measurable_generation_size n)).pow_const 2).aemeasurable
    (ae_of_all _ fun x => ENNReal.pow_lt_top (ENNReal.natCast_lt_top (generation_size n x)))
  simpa [depth_generation_second,ENNReal.toReal_pow] using h

theorem depth_normalized_actual_second (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞)
    (hm : ∀ j,0<depth_mean_real ν j) (n : ℕ) :
    (∫ x,((generation_size n x:ℝ)/depth_mean_product ν n)^2 ∂depth_offspring_measure ν) =
      1+∑ j ∈ Finset.range n,depth_variance ν j/
        ((depth_mean_real ν j)^2*depth_mean_product ν j) := by
  simp_rw [div_pow]
  rw [integral_div,depth_generation_real_second,depth_normalized_second_moment ν hfin hm n]

/-- Cauchy--Schwarz for the actual positive-generation event. -/
theorem depth_survival_lower_bound (ν : ℕ → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞)
    (hm : ∀ j,0<depth_mean_real ν j) (n : ℕ) :
    1 ≤ ((depth_generation_second ν n).toReal/(depth_mean_product ν n)^2)*
      (depth_offspring_measure ν).real (empty_generation n)ᶜ := by
  let μ := depth_offspring_measure ν
  let A := (empty_generation n)ᶜ
  let f := fun x : Label → ℕ => (generation_size n x:ℝ)
  let g := A.indicator (fun _ : Label → ℕ => (1:ℝ))
  let M := depth_mean_product ν n
  let B := (depth_generation_second ν n).toReal
  have hM : 0<M := depth_mean_product_pos ν hm n
  have hB : 0≤B := ENNReal.toReal_nonneg
  have hA : MeasurableSet A := (measurableSet_empty_generation n).compl
  have hmf : Measurable f := (measurable_of_countable _).comp (measurable_generation_size n)
  have hmg : Measurable g := measurable_const.indicator hA
  have hf2 : Integrable (fun x => (f x)^2) μ := by
    have h := integrable_toReal_of_lintegral_ne_top (μ:=μ)
      (((measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp
        (measurable_generation_size n)).pow_const 2).aemeasurable
      (depth_second_ne_top ν hfin n)
    simpa [f,ENNReal.toReal_pow] using h
  have hg2 : Integrable (fun x => (g x)^2) μ := by
    apply Integrable.of_bound (hmg.pow_const 2).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by by_cases hx : x∈A <;> simp [g,hx]
  have hfp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hmf.aestronglyMeasurable).mpr hf2
  have hgp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hmg.aestronglyMeasurable).mpr hg2
  have hg0 (x : Label → ℕ) : 0≤g x := by by_cases hx : x∈A <;> simp [g,hx]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun x => Nat.cast_nonneg (generation_size n x))
    (ae_of_all μ hg0) (by simpa using hfp) (by simpa using hgp)
  have hfG : (fun x => f x*g x)=f := by
    funext x
    by_cases hx : x∈A
    · simp [g,hx]
    · have hz : generation_size n x=0 := by
        have h := Set.notMem_compl_iff.mp hx
        exact h
      simp [f,g,hx,hz]
  have hgG : (fun x => g x^2)=g := by
    funext x
    by_cases hx : x∈A <;> simp [g,hx]
  have hG : (∫ x,g x ∂μ)=μ.real A := by
    rw [integral_indicator hA,integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ]
    rfl
  have hCS' : (∫ x,f x*g x ∂μ) ≤
      (∫ x,(f x)^2 ∂μ)^(1/2:ℝ)*(∫ x,(g x)^2 ∂μ)^(1/2:ℝ) := by
    simpa [Real.rpow_natCast] using hCS
  rw [hfG,hgG,hG,depth_generation_real_mean ν n,depth_generation_real_second ν n] at hCS'
  change M≤B^(1/2:ℝ)*(μ.real A)^(1/2:ℝ) at hCS'
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hCS'
  have hsq := pow_le_pow_left₀ hM.le hCS' 2
  rw [mul_pow,Real.sq_sqrt hB,Real.sq_sqrt measureReal_nonneg] at hsq
  change 1≤(B/M^2)*μ.real A
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hM 2)).mpr
  simpa using hsq

/-- Quenched survival has positive probability whenever the variance
series is summable. No martingale variance recursion is imposed. -/
theorem depth_positive_survival_of_summable (ν : ℕ → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : ∀ j,offspring_second_moment (ν j)≠∞)
    (hm : ∀ j,0<depth_mean_real ν j)
    (hsum : Summable (fun j => depth_variance ν j/
      ((depth_mean_real ν j)^2*depth_mean_product ν j))) :
    0<(depth_offspring_measure ν).real (⋂ n, (empty_generation n)ᶜ) := by
  let μ := depth_offspring_measure ν
  let A := fun n => (empty_generation n)ᶜ
  let r := fun j => depth_variance ν j/((depth_mean_real ν j)^2*depth_mean_product ν j)
  let C := 1+∑' j,r j
  have hr (j : ℕ) : 0≤r j := div_nonneg (ProbabilityTheory.variance_nonneg _ _)
    (mul_nonneg (sq_nonneg _) (depth_mean_product_pos ν hm j).le)
  have hC : 0<C := by
    dsimp [C]; exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hr)
  have hlow (n : ℕ) : C⁻¹≤μ.real (A n) := by
    have h := depth_survival_lower_bound ν hfin hm n
    rw [depth_normalized_second_moment ν hfin hm n] at h
    change 1≤(1+∑ j ∈ Finset.range n,r j)*μ.real (A n) at h
    have hC' : 1+∑ j ∈ Finset.range n,r j ≤ C :=
      add_le_add_right (hsum.sum_le_tsum _ fun i _ => hr i) 1 |> (by simpa [C,add_comm] using ·)
    have h' : 1≤C*μ.real (A n) := h.trans (mul_le_mul_of_nonneg_right hC' measureReal_nonneg)
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hC).mpr (by simpa [mul_comm] using h')
  have hanti : Antitone A := fun i j hij => compl_subset_compl.mpr (empty_generation_mono hij)
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ n,A n))).comp
    (tendsto_measure_iInter_atTop (μ:=μ) (fun n => (measurableSet_empty_generation n).compl.nullMeasurableSet)
      hanti ⟨0,measure_ne_top _ _⟩)
  have hbound : C⁻¹≤μ.real (⋂ n,A n) := ge_of_tendsto hlim (Eventually.of_forall hlow)
  exact (inv_pos.mpr hC).trans_le hbound


/-- A genuine IID environment path, shared by each whole generation. The
conditional family for a deterministic path is depth_offspring_measure. -/
noncomputable def environment_path_measure {E : Type*} [MeasurableSpace E]
    (π : Measure E) : Measure (ℕ → E) := infinitePi (fun _ : ℕ => π)

instance environment_path_probability {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsProbabilityMeasure π] : IsProbabilityMeasure (environment_path_measure π) := by
  unfold environment_path_measure
  infer_instance

noncomputable def environment_mean {E : Type*} (ν : E → Measure ℕ) (e : E) : ℝ :=
  (offspring_mean (ν e)).toReal

noncomputable def environment_log_mean {E : Type*} [MeasurableSpace E]
    (π : Measure E) (ν : E → Measure ℕ) : ℝ :=
  ∫ e,Real.log (environment_mean ν e) ∂π

/-- The actual product of successive means, under an IID finite
environment, obeys the logarithmic strong law. -/
theorem environment_log_product_limit {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (π : Measure E) [IsProbabilityMeasure π]
    (ν : E → Measure ℕ) (hm : ∀ e,0<environment_mean ν e) :
    ∀ᵐ ω ∂environment_path_measure π,
      Tendsto (fun n : ℕ => Real.log (depth_mean_product (fun j => ν (ω j)) n)/(n:ℝ))
        atTop (𝓝 (environment_log_mean π ν)) := by
  let P := environment_path_measure π
  let a := fun e => Real.log (environment_mean ν e)
  let X := fun i : ℕ => fun ω : ℕ → E => a (ω i)
  have ha : Measurable a := measurable_of_countable _
  have hX (i : ℕ) : Measurable (X i) := ha.comp (measurable_pi_apply i)
  have hXlaw (i : ℕ) : P.map (X i)=π.map a := by
    change P.map (a ∘ fun ω => ω i)=_
    rw [← Measure.map_map ha (measurable_pi_apply i)]
    change ((infinitePi (fun _ : ℕ => π)).map (fun ω => ω i)).map a = _
    rw [infinitePi_map_eval]
  have hI : iIndepFun X P :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => π) (fun _ => ha)
  have hindep : Pairwise (fun i j => IndepFun (X i) (X j) P) :=
    fun _ _ hij => hI.indepFun hij
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hX i).aemeasurable,(hX 0).aemeasurable,(hXlaw i).trans (hXlaw 0).symm⟩
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun e : E => ‖a e‖)
  have hint : Integrable (X 0) P :=
    Integrable.of_bound (hX 0).aestronglyMeasurable C
      (ae_of_all _ fun ω => hC (Set.mem_range_self (ω 0)))
  have hE : (∫ ω,X 0 ω ∂P)=environment_log_mean π ν := by
    unfold environment_log_mean
    change (∫ ω,a (ω 0) ∂P)=∫ e,a e ∂π
    rw [← integral_map (measurable_pi_apply 0).aemeasurable ha.aestronglyMeasurable]
    change (∫ e,a e ∂(infinitePi (fun _ : ℕ => π)).map (fun ω => ω 0))=_
    rw [infinitePi_map_eval]
  have h := strong_law_ae_real X hint hindep hid
  rw [hE] at h
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  unfold depth_mean_product
  change (∑ i ∈ Finset.range n, X i ω)/(n:ℝ) = Real.log (∏ j ∈ Finset.range n,environment_mean ν (ω j))/(n:ℝ)
  rw [Real.log_prod (fun j _ => (hm (ω j)).ne')]

private theorem depth_variance_series_of_exponential_growth (ν : ℕ → Measure ℕ)
    [∀ i,IsProbabilityMeasure (ν i)]
    (hm : ∀ j,0<depth_mean_real ν j) {C δ : ℝ} (hδ : 0<δ) (hC : 0≤C)
    (hB : ∀ j,depth_variance ν j/(depth_mean_real ν j)^2≤C)
    (hg : ∀ᶠ n : ℕ in atTop,Real.exp (δ*(n:ℝ))≤depth_mean_product ν n) :
    Summable (fun j => depth_variance ν j/((depth_mean_real ν j)^2*depth_mean_product ν j)) := by
  let r := fun j => depth_variance ν j/((depth_mean_real ν j)^2*depth_mean_product ν j)
  have hr (j : ℕ) : 0≤r j := div_nonneg (ProbabilityTheory.variance_nonneg _ _)
    (mul_nonneg (sq_nonneg _) (depth_mean_product_pos ν hm j).le)
  have hgeo : Summable (fun n : ℕ => C*(Real.exp (-δ))^n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))).mul_left C
  apply hgeo.of_norm_bounded_eventually_nat
  filter_upwards [hg] with n hn
  rw [Real.norm_of_nonneg (hr n)]
  have hMn := depth_mean_product_pos ν hm n
  change depth_variance ν n/((depth_mean_real ν n)^2*depth_mean_product ν n) ≤ _
  rw [← div_div]
  calc
    depth_variance ν n/(depth_mean_real ν n)^2/depth_mean_product ν n ≤
        C/depth_mean_product ν n := div_le_div_of_nonneg_right (hB n) hMn.le
    _ ≤ C/Real.exp (δ*(n:ℝ)) := div_le_div_of_nonneg_left hC (Real.exp_pos _) hn
    _ = C*Real.exp (-δ)^n := by
      rw [div_eq_mul_inv,← Real.exp_neg,← Real.exp_nat_mul]
      congr 2
      ring

/-- Positive logarithmic environmental mean entails positive quenched
probability of never going extinct, for almost every actual IID finite
environment path. Together with depth_normalized_actual_second this
is the entire proposition 9.1. -/
theorem positive_random_environment_survival {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (π : Measure E) [IsProbabilityMeasure π]
    (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)]
    (hm : ∀ e,0<environment_mean ν e)
    (hfin : ∀ e,offspring_second_moment (ν e)≠∞)
    (hγ : 0<environment_log_mean π ν) :
    ∀ᵐ ω ∂environment_path_measure π,
      0<(depth_offspring_measure (fun j => ν (ω j))).real (⋂ n,(empty_generation n)ᶜ) := by
  let γ := environment_log_mean π ν
  obtain ⟨C,hC⟩ := Finite.bddAbove_range
    (fun e => ProbabilityTheory.variance (fun k : ℕ => (k:ℝ)) (ν e)/(environment_mean ν e)^2)
  let C' := max C 0
  have hC' : 0≤C' := le_max_right _ _
  have h := environment_log_product_limit π ν hm
  filter_upwards [h] with ω hω
  let ρ := fun j => ν (ω j)
  have hm' (j : ℕ) : 0<depth_mean_real ρ j := hm (ω j)
  have hg : ∀ᶠ n : ℕ in atTop,Real.exp ((γ/2)*(n:ℝ))≤depth_mean_product ρ n := by
    have he : ∀ᶠ n : ℕ in atTop,γ/2<Real.log (depth_mean_product ρ n)/(n:ℝ) :=
      hω.eventually (lt_mem_nhds (show γ/2<γ by dsimp [γ]; linarith))
    filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
    have hn'' : 0<(n:ℝ) := Nat.cast_pos.mpr hn'
    have hlt := (lt_div_iff₀ hn'').mp hn
    have hle := Real.exp_le_exp.mpr hlt.le
    rw [Real.exp_log (depth_mean_product_pos ρ hm' n)] at hle
    exact hle
  have hB (j : ℕ) : depth_variance ρ j/(depth_mean_real ρ j)^2≤C' :=
    (hC (Set.mem_range_self (ω j))).trans (le_max_left C 0)
  have hsum := depth_variance_series_of_exponential_growth ρ hm'
    (div_pos hγ (by norm_num)) hC' hB hg
  exact depth_positive_survival_of_summable ρ (fun j => hfin (ω j)) hm' hsum


/-- The measurable quenched probability kernel on the entire countable
labeled tree. Finite cylinder values depend only on finitely many
environment coordinates, and a π-system extends measurability. -/
theorem measurable_environment_quenched {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)] :
    Measurable (fun ω : ℕ → E => depth_offspring_measure (fun j => ν (ω j))) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (generateFrom_measurableCylinders (α:=fun _ : Label => ℕ)).symm
    isPiSystem_measurableCylinders
  intro S hS
  obtain ⟨s,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hS
  have he (ω : ℕ → E) : depth_offspring_measure (fun j => ν (ω j)) (cylinder s B) =
      Measure.pi (fun v : s => ν (ω v.val.length)) B :=
    infinitePi_cylinder (fun v : Label => ν (ω v.length)) hB
  simp_rw [he]
  let G := fun e : s → E => Measure.pi (fun v : s => ν (e v)) B
  have hG : Measurable G := measurable_of_countable _
  have hR : Measurable (fun ω : ℕ → E => fun v : s => ω v.val.length) :=
    measurable_pi_lambda _ fun v => measurable_pi_apply _
  exact hG.comp hR

noncomputable def environment_quenched_kernel {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)] :
    Kernel (ℕ → E) (Label → ℕ) :=
  ⟨fun ω => depth_offspring_measure (fun j => ν (ω j)),measurable_environment_quenched ν⟩

instance environment_quenched_markov {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)] :
    IsMarkovKernel (environment_quenched_kernel ν) :=
  ⟨fun ω => by
    change IsProbabilityMeasure (depth_offspring_measure (fun j => ν (ω j)))
    infer_instance⟩

/-- The genuine joint experiment samples a shared IID environment
and then the environment-indexed independent offspring family. -/
noncomputable def environment_joint_measure {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (π : Measure E) [IsProbabilityMeasure π]
    (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)] :
    Measure ((ℕ → E) × (Label → ℕ)) :=
  (environment_path_measure π).compProd (environment_quenched_kernel ν)

/-- This exact joint rectangle identity realizes the stated family as
the conditional probability of the tree given its whole environment. -/
theorem environment_joint_rectangle {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (π : Measure E) [IsProbabilityMeasure π]
    (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)]
    (A : Set (ℕ → E)) (B : Set (Label → ℕ)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    environment_joint_measure π ν (A×ˢB) =
      ∫⁻ ω in A,depth_offspring_measure (fun j => ν (ω j)) B ∂environment_path_measure π := by
  rw [environment_joint_measure,Measure.compProd_apply_prod hA hB]
  rfl

/-- Proposition 9.1 in the genuine shared-environment kernel model:
every deterministic environment has the exact normalized second
moment and positive log mean yields positive quenched survival a.s. -/
theorem random_environment_second_moment_survival {E : Type*} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (π : Measure E) [IsProbabilityMeasure π]
    (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)]
    (hm : ∀ e,0<environment_mean ν e)
    (hfin : ∀ e,offspring_second_moment (ν e)≠∞) :
    (∀ ω : ℕ → E,∀ n : ℕ,
      (∫ x,((generation_size n x:ℝ)/depth_mean_product (fun j => ν (ω j)) n)^2
        ∂environment_quenched_kernel ν ω) =
      1+∑ j ∈ Finset.range n,depth_variance (fun k => ν (ω k)) j/
        ((environment_mean ν (ω j))^2*depth_mean_product (fun k => ν (ω k)) j)) ∧
    (0<environment_log_mean π ν →
      ∀ᵐ ω ∂environment_path_measure π,
        0<(environment_quenched_kernel ν ω).real (⋂ n,(empty_generation n)ᶜ)) := by
  refine ⟨?_,?_⟩
  · intro ω n
    exact depth_normalized_actual_second (fun j => ν (ω j)) (fun j => hfin (ω j))
      (fun j => hm (ω j)) n
  · intro hγ
    exact positive_random_environment_survival π ν hm hfin hγ


instance environment_joint_probability {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (π : Measure E) [IsProbabilityMeasure π]
    (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)] :
    IsProbabilityMeasure (environment_joint_measure π ν) := by
  constructor
  rw [← Set.univ_prod_univ,environment_joint_rectangle π ν _ _ MeasurableSet.univ MeasurableSet.univ]
  simp

theorem environment_joint_fst {E : Type*} [Fintype E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (π : Measure E) [IsProbabilityMeasure π]
    (ν : E → Measure ℕ) [∀ e,IsProbabilityMeasure (ν e)] :
    (environment_joint_measure π ν).fst=environment_path_measure π := by
  rw [environment_joint_measure,Measure.fst_compProd]

end MathLibrary.Probability.BranchingProcesses

import MathLibrary.Probability.BranchingProcesses.ImmigrationGammaFixedTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

abbrev ImmigrationAgeSpace := ℕ→ImmigrationBatchSpace

/-- Independent past cohorts, indexed by age. -/
noncomputable def immigration_age_measure (ν ι : Measure ℕ) : Measure ImmigrationAgeSpace :=
  infinitePi fun _ : ℕ=>immigration_batch_measure ν ι

instance immigration_age_probability (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] :
    IsProbabilityMeasure (immigration_age_measure ν ι) := by
  unfold immigration_age_measure
  infer_instance

theorem immigration_age_root_extended_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (j : ℕ) :
    (∫⁻ x : Label→ℕ,(generation_size j x:ℝ≥0∞) ∂immigration_root_tree_measure ν) =
      (offspring_mean ν)^j := by
  let P := immigration_root_tree_measure ν
  let X := fun v : Label=>fun x : Label→ℕ=>x v
  exact generation_extended_mean_eq_pow P ν X (fun _=>measurable_pi_apply _)
    (iIndepFun_infinitePi (P:=fun _ : Label=>ν) (fun _=>measurable_id))
    (fun _=>infinitePi_map_eval _ _) j

theorem immigration_age_root_count_extended_mean (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (d j : ℕ) :
    (∫⁻ S,(immigration_root_count d j S:ℝ≥0∞) ∂immigration_root_stream_measure ν) =
      (d:ℝ≥0∞)*(offspring_mean ν)^j := by
  let F := fun i : ℕ=>fun S : ImmigrationRootStream=>(generation_size j (S i):ℝ≥0∞)
  have hme (i : ℕ) : Measurable (F i) :=
    (measurable_of_countable _).comp ((measurable_generation_size j).comp (measurable_pi_apply i))
  have he : (fun S=>(immigration_root_count d j S:ℝ≥0∞)) =
      (fun S=>∑ i∈Finset.range d,F i S) := funext fun S=>by simp [immigration_root_count,F]
  rw [he,lintegral_finset_sum _ fun i _=>hme i]
  have h (i : ℕ) : (∫⁻ S,F i S ∂immigration_root_stream_measure ν)=(offspring_mean ν)^j := by
    dsimp [F]
    rw [← lintegral_map (f:=fun x : Label→ℕ=>(generation_size j x:ℝ≥0∞)) (g:=fun S : ImmigrationRootStream=>S i)
        ((measurable_of_countable _).comp (measurable_generation_size j)) (measurable_pi_apply i), immigration_root_stream_measure,infinitePi_map_eval,
      immigration_age_root_extended_mean]
  simp_rw [h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem immigration_age_batch_extended_mean (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (j : ℕ) :
    (∫⁻ z,(immigration_batch_count j z:ℝ≥0∞) ∂immigration_batch_measure ν ι) =
      offspring_mean ι*(offspring_mean ν)^j := by
  unfold immigration_batch_measure
  rw [lintegral_prod (fun z : ImmigrationBatchSpace=>(immigration_batch_count j z:ℝ≥0∞))
    (show Measurable (fun z : ImmigrationBatchSpace=>(immigration_batch_count j z:ℝ≥0∞)) from
      (measurable_of_countable _).comp (measurable_immigration_batch_count j)).aemeasurable]
  simp_rw [immigration_batch_count,immigration_age_root_count_extended_mean]
  rw [lintegral_mul_const _ (measurable_of_countable _),← offspring_mean_eq_lintegral]

def immigration_age_count (j : ℕ) (S : ImmigrationAgeSpace) : ℕ :=
  immigration_batch_count j (S j)

theorem measurable_immigration_age_count (j : ℕ) : Measurable (immigration_age_count j) :=
  (measurable_immigration_batch_count j).comp (measurable_pi_apply j)

theorem immigration_age_count_extended_mean (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (j : ℕ) :
    (∫⁻ S,(immigration_age_count j S:ℝ≥0∞) ∂immigration_age_measure ν ι) =
      offspring_mean ι*(offspring_mean ν)^j := by
  unfold immigration_age_count
  rw [← lintegral_map (f:=fun z : ImmigrationBatchSpace=>(immigration_batch_count j z:ℝ≥0∞))
    (g:=fun S : ImmigrationAgeSpace=>S j)
    ((measurable_of_countable _).comp (measurable_immigration_batch_count j)) (measurable_pi_apply j),
    immigration_age_measure,infinitePi_map_eval,immigration_age_batch_extended_mean]

def immigration_age_partial (k : ℕ) (S : ImmigrationAgeSpace) : ℕ :=
  ∑ j∈Finset.range k,immigration_age_count j S

theorem measurable_immigration_age_partial (k : ℕ) : Measurable (immigration_age_partial k) :=
  Finset.measurable_sum _ fun j _=>measurable_immigration_age_count j

noncomputable def immigration_age_total (S : ImmigrationAgeSpace) : ℝ≥0∞ :=
  ∑' j : ℕ,(immigration_age_count j S:ℝ≥0∞)

theorem measurable_immigration_age_total : Measurable immigration_age_total :=
  Measurable.ennreal_tsum fun j=>(measurable_of_countable _).comp (measurable_immigration_age_count j)

theorem immigration_age_total_mean (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (_hm : offspring_mean ν<1) :
    (∫⁻ S,immigration_age_total S ∂immigration_age_measure ν ι)=
      offspring_mean ι/(1-offspring_mean ν) := by
  unfold immigration_age_total
  rw [lintegral_tsum (f:=fun j S=>(immigration_age_count j S:ℝ≥0∞)) fun j=>
    ((measurable_of_countable _).comp (measurable_immigration_age_count j)).aemeasurable]
  simp_rw [immigration_age_count_extended_mean]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,div_eq_mul_inv]

theorem immigration_age_total_ae_finite (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (hm : offspring_mean ν<1)
    (hβ : offspring_mean ι≠⊤) :
    ∀ᵐ S ∂immigration_age_measure ν ι,immigration_age_total S<⊤ := by
  apply ae_lt_top measurable_immigration_age_total
  rw [immigration_age_total_mean ν ι hm]
  exact ENNReal.div_ne_top hβ (ne_of_gt (tsub_pos_of_lt hm))

/-- Natural-valued version of the sum, equal to the genuine sum almost
surely under the finite-mean subcritical law. -/
noncomputable def immigration_stationary_count (S : ImmigrationAgeSpace) : ℕ :=
  ⌊(immigration_age_total S).toReal⌋₊

theorem measurable_immigration_stationary_count : Measurable immigration_stationary_count :=
  Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp measurable_immigration_age_total)

theorem immigration_age_partial_ae_eventually_eq (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (hm : offspring_mean ν<1)
    (hβ : offspring_mean ι≠⊤) :
    ∀ᵐ S ∂immigration_age_measure ν ι,
      ∀ᶠ k : ℕ in atTop,immigration_age_partial k S=immigration_stationary_count S := by
  filter_upwards [immigration_age_total_ae_finite ν ι hm hβ] with S hS
  have hmono : Monotone (fun k=>immigration_age_partial k S) := by
    apply monotone_nat_of_le_succ
    intro k
    simp [immigration_age_partial,Finset.sum_range_succ]
  have hsum : immigration_age_total S=⨆ k : ℕ,(immigration_age_partial k S:ℝ≥0∞) := by
    rw [immigration_age_total,ENNReal.tsum_eq_iSup_nat]
    simp [immigration_age_partial]
  have hb (k : ℕ) : immigration_age_partial k S≤ immigration_stationary_count S := by
    have hle : (immigration_age_partial k S:ℝ≥0∞)≤ immigration_age_total S :=
      hsum.symm ▸ le_iSup (fun k : ℕ=>(immigration_age_partial k S:ℝ≥0∞)) k
    rw [immigration_stationary_count,Nat.le_floor_iff (ENNReal.toReal_nonneg)]
    simpa using ENNReal.toReal_mono hS.ne hle
  have hbdd : BddAbove (Set.range (fun k=>immigration_age_partial k S)) :=
    ⟨immigration_stationary_count S,by rintro _ ⟨k,rfl⟩; exact hb k⟩
  obtain ⟨N,hN⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  have hmax (k : ℕ) : immigration_age_partial k S≤ immigration_age_partial N S := by
    change immigration_age_partial N S=_ at hN
    rw [hN]
    exact le_csSup hbdd (Set.mem_range_self k)
  have htotal : immigration_age_total S=(immigration_age_partial N S:ℝ≥0∞) := by
    rw [hsum]
    exact le_antisymm (iSup_le fun k=>by exact_mod_cast hmax k) (le_iSup (fun k : ℕ=>(immigration_age_partial k S:ℝ≥0∞)) N)
  refine (eventually_ge_atTop N).mono fun k hk=>?_
  have he := le_antisymm (hmax k) (hmono hk)
  simpa [immigration_stationary_count,htotal] using he

private theorem stationary_stream_integral_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ) (f : ℕ→Ω→ℝ)
    (hf : ∀ i,Measurable (f i)) :
    (∫ S : ℕ→Ω,∏ i∈Finset.range d,f i (S i) ∂infinitePi (fun _ : ℕ=>P)) =
      ∏ i∈Finset.range d,∫ x,f i x ∂P := by
  let μ := infinitePi fun _ : ℕ=>P
  let X := fun (i : Fin d) (S : ℕ→Ω)=>S i.val
  have hme (i : Fin d) : Measurable (X i) := measurable_pi_apply _
  have hX : iIndepFun X μ :=
    (iIndepFun_infinitePi (P:=fun _ : ℕ=>P) (fun _=>measurable_id)).precomp
      (show Function.Injective (fun i : Fin d=>i.val) from Fin.val_injective)
  have h := hX.integral_fun_prod_comp (f:=fun i : Fin d=>f i.val)
    (fun i=>(hme i).aemeasurable) (fun i=>(hf i).aestronglyMeasurable)
  simp only [X] at h
  have hprod : (fun S : ℕ→Ω=>∏ i : Fin d,f i.val (S i.val))=
      (fun S : ℕ→Ω=>∏ i∈Finset.range d,f i (S i)) :=
    funext fun S=>Fin.prod_univ_eq_prod_range (fun i=>f i (S i)) d
  rw [hprod] at h
  have he (i : ℕ) : (∫ S : ℕ→Ω,f i (S i) ∂μ) = ∫ x,f i x ∂P := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable (hf i).aestronglyMeasurable,
      infinitePi_map_eval]
  simp_rw [he] at h
  rw [Fin.prod_univ_eq_prod_range (fun i=>∫ x,f i x ∂P) d] at h
  exact h

private theorem stationary_pgf_mem_Icc (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (j : ℕ) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    (pgf (fun i=>ν.real {i}))^[j] s∈Set.Icc 0 1 :=
  ((pgf_properties (fun _=>measureReal_nonneg) (offspring_mass_hasSum ν)).1.iterate j) hs


noncomputable def immigration_stationary_pgf (ν ι : Measure ℕ) (s : ℝ) : ℝ :=
  ∫ S,s^(immigration_stationary_count S) ∂immigration_age_measure ν ι

theorem immigration_age_partial_pgf (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (k : ℕ)
    {s : ℝ} (hs : s∈Set.Icc 0 1) :
    (∫ S,s^(immigration_age_partial k S) ∂immigration_age_measure ν ι)=
      ∏ j∈Finset.range k,pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s) := by
  let g := fun j : ℕ=>fun z : ImmigrationBatchSpace=>s^(immigration_batch_count j z)
  have hme (j : ℕ) : Measurable (g j) :=
    (measurable_of_countable _).comp (measurable_immigration_batch_count j)
  have he : (fun S : ImmigrationAgeSpace=>s^(immigration_age_partial k S))=
      (fun S=>∏ j∈Finset.range k,g j (S j)) :=
    funext fun S=>by rw [immigration_age_partial,← Finset.prod_pow_eq_pow_sum]; rfl
  rw [he,immigration_age_measure,stationary_stream_integral_prod _ _ g hme]
  exact Finset.prod_congr rfl fun j _=>immigration_batch_pgf ν ι j hs

theorem immigration_stationary_pgf_product_tendsto (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (hm : offspring_mean ν<1)
    (hβ : offspring_mean ι≠⊤) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    Tendsto (fun k=>∏ j∈Finset.range k,pgf (fun i=>ι.real {i})
      ((pgf (fun i=>ν.real {i}))^[j] s)) atTop
      (𝓝 (immigration_stationary_pgf ν ι s)) := by
  simp_rw [← immigration_age_partial_pgf ν ι _ hs]
  apply tendsto_integral_of_dominated_convergence (bound:=fun _=>(1:ℝ))
  · intro k
    exact ((measurable_of_countable _).comp (measurable_immigration_age_partial k)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun k=>ae_of_all _ fun S=>by
      rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]
      exact pow_le_one₀ hs.1 hs.2
  · filter_upwards [immigration_age_partial_ae_eventually_eq ν ι hm hβ] with S he
    exact tendsto_const_nhds.congr' (he.mono fun k hk=>by simp [hk])

theorem immigration_stationary_pgf_hasProd (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (hm : offspring_mean ν<1)
    (hβ : offspring_mean ι≠⊤) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    HasProd (fun j=>pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s))
      (immigration_stationary_pgf ν ι s) := by
  let f := fun j : ℕ=>pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s)
  have hf (j : ℕ) : f j∈Set.Icc 0 1 :=
    (stationary_pgf_mem_Icc ι 1 (stationary_pgf_mem_Icc ν j hs))
  let g := fun j=>Real.toNNReal (f j)
  have hg (j : ℕ) : g j≤1 := by
    exact mod_cast (show (g j:ℝ)≤1 by simpa [g,Real.coe_toNNReal _ (hf j).1] using (hf j).2)
  have hp : Multipliable g := by
    let A := Set.range (fun t : Finset ℕ=>∏ j∈t,g j)
    have hn : A.Nonempty := Set.range_nonempty _
    have hb : BddBelow A := OrderBot.bddBelow A
    exact ⟨sInf A,hasProd_of_isGLB_of_le_one _ hg (isGLB_csInf hn hb)⟩
  have hprod : HasProd f ((∏' j,g j : ℝ≥0):ℝ) := by
    have h := (hp.hasProd.map (NNReal.toRealHom) NNReal.continuous_coe)
    change HasProd (NNReal.toReal ∘ g) ((∏' j,g j : ℝ≥0):ℝ) at h
    have he : NNReal.toReal ∘ g=f := funext fun j=>Real.coe_toNNReal _ (hf j).1
    exact he ▸ h
  have hlimit := immigration_stationary_pgf_product_tendsto ν ι hm hβ hs
  have he := tendsto_nhds_unique hprod.tendsto_prod_nat hlimit
  exact he ▸ hprod

theorem immigration_stationary_pgf_eq_tprod (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (hm : offspring_mean ν<1)
    (hβ : offspring_mean ι≠⊤) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    immigration_stationary_pgf ν ι s =
      ∏' j,pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s) :=
  (immigration_stationary_pgf_hasProd ν ι hm hβ hs).tprod_eq.symm

theorem immigration_stationary_pgf_fixed (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (hm : offspring_mean ν<1)
    (hβ : offspring_mean ι≠⊤) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    pgf (fun i=>ι.real {i}) s *
      immigration_stationary_pgf ν ι (pgf (fun i=>ν.real {i}) s)=
      immigration_stationary_pgf ν ι s := by
  let f := fun j : ℕ=>pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s)
  have htail : HasProd (fun j=>f (j+1))
      (immigration_stationary_pgf ν ι (pgf (fun i=>ν.real {i}) s)) := by
    have h := immigration_stationary_pgf_hasProd ν ι hm hβ (stationary_pgf_mem_Icc ν 1 hs)
    simpa [f,Function.iterate_succ_apply] using h
  have hp := htail.zero_mul
  exact hp.unique (immigration_stationary_pgf_hasProd ν ι hm hβ hs)


private theorem offspring_mean_eq_ofReal_integral (ν : Measure ℕ)
    (hi : Integrable (fun k : ℕ=>(k:ℝ)) ν) :
    offspring_mean ν=ENNReal.ofReal (∫ k : ℕ,(k:ℝ) ∂ν) := by
  rw [offspring_mean_eq_lintegral,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun k=>Nat.cast_nonneg k)]
  simp_rw [ENNReal.ofReal_natCast]

private theorem stationary_pgf_factor_defect (ν : ℕ→Measure ℕ) (ι : Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ι]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n))
    (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι) {n : ℕ} (hn : 0<n)
    {θ : ℝ} (hθ : 0≤θ) (j : ℕ) :
    1-pgf (fun k=>ι.real {k}) ((pgf (fun k=>(ν n).real {k}))^[j] (Real.exp (-θ/(n:ℝ)))) ≤
      (immigration_count_mean ι*θ/n)*(near_critical_mean (ν n))^j := by
  let s := Real.exp (-θ/(n:ℝ))
  let q := (pgf (fun k=>(ν n).real {k}))^[j] s
  have hs : s∈Set.Icc 0 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (Nat.cast_nonneg _))⟩
  have hq := stationary_pgf_mem_Icc (ν n) j hs
  have hy : 1-q∈Set.Icc 0 1 := ⟨by linarith [hq.2],by linarith [hq.1]⟩
  have he := immigration_pgf_exact_first_defect ι hι hy
  have hB := immigration_defect_coefficient_bounds ι hι hy
  have hW := near_critical_weight_geometric_bound ν hi hθ hn j
  change (n:ℝ)*(1-q)≤ θ*(near_critical_mean (ν n))^j at hW
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hdef := (le_div_iff₀ hnR).mpr (show (1-q)*(n:ℝ)≤ θ*(near_critical_mean (ν n))^j by
    simpa [mul_comm] using hW)
  have hf := mul_le_mul_of_nonneg_left hB.2 hy.1
  have hg := mul_le_mul_of_nonneg_left hdef (immigration_count_mean_nonneg ι)
  change 1-pgf (fun k=>ι.real {k}) q≤_
  rw [show q=1-(1-q) by ring,he]
  calc
    _=(1-q)*immigration_defect_coefficient ι (1-q) := by ring
    _≤ (1-q)*immigration_count_mean ι := hf
    _≤ _ := by
      calc
        _ = immigration_count_mean ι*(1-q) := by ring
        _ ≤ immigration_count_mean ι*(θ*(near_critical_mean (ν n))^j/n) := hg
        _ = _ := by ring

private theorem stationary_finite_product_tail_bound (f : ℕ→ℝ)
    (hf : ∀ j,f j∈Set.Icc 0 1) {B r : ℝ}
    (_hB : 0≤ B) (_hr0 : 0≤r) (hr1 : r<1)
    (hdef : ∀ j,1-f j≤ B*r^j) (m k : ℕ) (hmk : m≤k) :
    (∏ j∈Finset.range m,f j)-(∏ j∈Finset.range k,f j) ≤
      B/(1-r)*(r^m-r^k) := by
  induction k,hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hp0 := Finset.prod_nonneg (s:=Finset.range k) (fun j _=>(hf j).1)
    have hp1 := Finset.prod_le_one (s:=Finset.range k) (fun j _=>(hf j).1) (fun j _=>(hf j).2)
    have hd : 0≤1-f k := by linarith [(hf k).2]
    have hk : (∏ j∈Finset.range k,f j)*(1-f k)≤ B*r^k :=
      (mul_le_mul_of_nonneg_right hp1 hd).trans (by simpa using hdef k)
    rw [Finset.prod_range_succ]
    have he : B/(1-r)*(r^m-r^(k+1)) = B/(1-r)*(r^m-r^k)+B*r^k := by
      rw [pow_succ]
      field_simp [ne_of_gt (sub_pos.mpr hr1)]
      ring
    rw [he]
    linarith

theorem immigration_stationary_tail_bound (ν : ℕ→Measure ℕ) (ι : Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ι]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι)
    {n : ℕ} (hn : 0<n) (hm : near_critical_mean (ν n)<1) {θ : ℝ} (hθ : 0≤θ)
    (k : ℕ) :
    abs ((∏ j∈Finset.range k,pgf (fun i=>ι.real {i})
      ((pgf (fun i=>(ν n).real {i}))^[j] (Real.exp (-θ/(n:ℝ))))) -
      immigration_stationary_pgf (ν n) ι (Real.exp (-θ/(n:ℝ)))) ≤
      (immigration_count_mean ι*θ/((n:ℝ)*(1-near_critical_mean (ν n))))*
      (near_critical_mean (ν n))^k := by
  let s := Real.exp (-θ/(n:ℝ))
  let r := near_critical_mean (ν n)
  let B := immigration_count_mean ι*θ/n
  let f := fun j : ℕ=>pgf (fun i=>ι.real {i}) ((pgf (fun i=>(ν n).real {i}))^[j] s)
  have hβ : offspring_mean ι≠⊤ := by rw [offspring_mean_eq_ofReal_integral ι hι]; exact ENNReal.ofReal_ne_top
  have hr : offspring_mean (ν n)<1 := by
    rw [offspring_mean_eq_ofReal_integral _ (hi n).1,ENNReal.ofReal_lt_one]
    exact hm
  have hs : s∈Set.Icc 0 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (Nat.cast_nonneg _))⟩
  have hf (j : ℕ) : f j∈Set.Icc 0 1 :=
    stationary_pgf_mem_Icc ι 1 (stationary_pgf_mem_Icc (ν n) j hs)
  have hlim := immigration_stationary_pgf_product_tendsto (ν n) ι hr hβ hs
  have hdiff := hlim.const_sub (∏ j∈Finset.range k,f j)
  have hB : 0≤ B := div_nonneg (mul_nonneg (immigration_count_mean_nonneg _) hθ) (Nat.cast_nonneg _)
  have hr0 : 0≤r := near_critical_mean_nonneg _
  have hnonneg : 0≤(∏ j∈Finset.range k,f j)-immigration_stationary_pgf (ν n) ι s := by
    apply ge_of_tendsto hdiff
    filter_upwards [eventually_ge_atTop k] with l hl
    apply sub_nonneg.mpr
    exact Finset.prod_anti_set_of_le_one
      (fun j=>(hf j).1) (fun j=>(hf j).2) (Finset.range_mono hl)
  have hbound : (∏ j∈Finset.range k,f j)-immigration_stationary_pgf (ν n) ι s ≤
      B/(1-r)*r^k := by
    apply le_of_tendsto hdiff
    filter_upwards [eventually_ge_atTop k] with l hl
    refine (stationary_finite_product_tail_bound f hf hB hr0 hm
      (fun j=>stationary_pgf_factor_defect ν ι hi hι hn hθ j) k l hl).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hr0 _)) (div_nonneg hB (sub_nonneg.mpr hm.le))
  change abs ((∏ j∈Finset.range k,f j)-immigration_stationary_pgf (ν n) ι s) ≤ _
  rw [abs_of_nonneg hnonneg]
  convert hbound using 1
  dsimp [B,r]
  rw [div_div]

/-- Actual pushforward of the age sum, with the count scaled by n. -/
noncomputable def immigration_stationary_scaled_law (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (n : ℕ) : ProbabilityMeasure ℝ≥0 :=
  ⟨(immigration_age_measure ν ι).map
      (fun S=>(immigration_stationary_count S:ℝ≥0)/(n:ℝ≥0)),
    Measure.isProbabilityMeasure_map ((measurable_of_countable (fun k : ℕ=>(k:ℝ≥0)/(n:ℝ≥0))).comp
      measurable_immigration_stationary_count).aemeasurable⟩

theorem immigration_stationary_scaled_laplace (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (n : ℕ) (ell : ℝ≥0) :
    (∫ y,nn_laplace_test ell y ∂(immigration_stationary_scaled_law ν ι n:Measure ℝ≥0))=
      immigration_stationary_pgf ν ι (Real.exp (-(ell:ℝ)/(n:ℝ))) := by
  change (∫ y,nn_laplace_test ell y ∂(immigration_age_measure ν ι).map
      (fun S=>(immigration_stationary_count S:ℝ≥0)/(n:ℝ≥0)))=_
  rw [integral_map (φ:=fun S : ImmigrationAgeSpace=>(immigration_stationary_count S:ℝ≥0)/(n:ℝ≥0))
    ((measurable_of_countable (fun k : ℕ=>(k:ℝ≥0)/(n:ℝ≥0))).comp
      measurable_immigration_stationary_count).aemeasurable
      (continuous_nn_laplace_test ell).aestronglyMeasurable]
  unfold immigration_stationary_pgf
  apply integral_congr_ae
  exact ae_of_all _ fun S=>by
    simp only [nn_laplace_test,NNReal.coe_div,NNReal.coe_natCast,← Real.exp_nat_mul]
    congr 1
    ring


private theorem near_critical_subcritical_eventually (ν : ℕ→Measure ℕ)
    {a : ℝ} (ha : a<0)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a)) :
    ∀ᶠ n in atTop,near_critical_mean (ν n)<1 := by
  filter_upwards [hma.eventually (gt_mem_nhds ha),eventually_gt_atTop (0:ℕ)] with n h hn
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  by_contra! he
  have hnn := mul_nonneg hnR.le (sub_nonneg.mpr he)
  linarith

private theorem near_critical_mean_tendsto_one (ν : ℕ→Measure ℕ)
    {a : ℝ}
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a)) :
    Tendsto (fun n=>near_critical_mean (ν n)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (hma.mul hi).const_add 1
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp
  ring

private theorem near_critical_subcritical_scale_limit {a b : ℝ} (ha : a<0) :
    Tendsto (fun T : ℝ=>near_critical_time_scale a b T) atTop (𝓝 (b/(-a))) := by
  have hneg : Tendsto (fun T : ℝ=>a*T) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (neg_pos.mpr ha))
    exact h.congr fun T=>by simp [Function.comp_apply]
  have he := Real.tendsto_exp_atBot.comp hneg
  have h := ((he.sub_const 1).div_const a).const_mul b
  convert h using 1
  · funext T
    simp [near_critical_time_scale,near_critical_exp_integral,ne_of_lt ha]
  · field_simp [ne_of_lt ha]
    ring

/-- Truncate at a macroscopic past age, then let that age increase, with
a geometric tail bound uniform in the near-critical regime. -/
theorem immigration_stationary_laplace_limit (ν : ℕ→Measure ℕ) (ι : Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ι]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι)
    {a b K : ℝ} (ha : a<0) (hb : 0<b) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) (ell : ℝ≥0) :
    Tendsto (fun n=>∫ y,nn_laplace_test ell y
      ∂(immigration_stationary_scaled_law (ν n) ι n:Measure ℝ≥0)) atTop
      (𝓝 ((1+(b/(-a))*(ell:ℝ))^(-immigration_count_mean ι/b))) := by
  let θ := (ell:ℝ)
  let β := immigration_count_mean ι
  let A := fun n : ℕ=>immigration_stationary_pgf (ν n) ι (Real.exp (-θ/(n:ℝ)))
  let Q := fun T : ℝ=>(1+near_critical_time_scale a b T*θ)^(-β/b)
  let q := (1+(b/(-a))*θ)^(-β/b)
  let C := β*θ/(-a)
  have hθ : 0≤θ := ell.2
  have hr0 (n : ℕ) : 0≤near_critical_mean (ν n) := near_critical_mean_nonneg _
  have hbase : 0<1+(b/(-a))*θ := by
    have := mul_nonneg (div_nonneg hb.le (neg_nonneg.mpr ha.le)) hθ
    linarith
  have hQ : Tendsto Q atTop (𝓝 q) := by
    exact (((near_critical_subcritical_scale_limit (b:=b) ha).mul_const θ).const_add 1).rpow_const
      (Or.inl hbase.ne')
  have hdecay : Tendsto (fun T : ℝ=>C*Real.exp (T*a)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun T : ℝ=>T*a) atTop atBot := by
      have h := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (neg_pos.mpr ha))
      exact h.congr fun T=>by simp [Function.comp_apply]; ring
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C
  simp_rw [immigration_stationary_scaled_laplace]
  change Tendsto A atTop (𝓝 q)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hT1 : ∀ᶠ T in atTop,dist (Q T) q<ε/3 :=
    hQ.eventually (Metric.ball_mem_nhds _ (by linarith))
  have hT2 : ∀ᶠ T in atTop,C*Real.exp (T*a)<ε/6 :=
    hdecay.eventually (gt_mem_nhds (by linarith))
  obtain ⟨T,hT,hQT,hCT⟩ : ∃ T : ℝ,0≤T ∧ dist (Q T) q<ε/3 ∧ C*Real.exp (T*a)<ε/6 :=
    (show ∀ᶠ T : ℝ in atTop,0≤T ∧ dist (Q T) q<ε/3 ∧ C*Real.exp (T*a)<ε/6 from by
      filter_upwards [eventually_ge_atTop (0:ℝ),hT1,hT2] with T h0 hq hc
      exact ⟨h0,hq,hc⟩).exists
  let m := fun n : ℕ=>⌊(n:ℝ)*T⌋₊
  let P := fun n : ℕ=>∏ j∈Finset.range (m n),pgf (fun i=>ι.real {i})
    ((pgf (fun i=>(ν n).real {i}))^[j] (Real.exp (-θ/(n:ℝ))))
  let E := fun n : ℕ=>(β*θ/((n:ℝ)*(1-near_critical_mean (ν n))))*
    (near_critical_mean (ν n))^(m n)
  have hm : Tendsto (fun n : ℕ=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 T) := by
    have h := (tendsto_nat_floor_mul_div_atTop hT).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    exact h.congr fun n=>by simp [m,Function.comp_apply,mul_comm]
  have hP : Tendsto P atTop (𝓝 (Q T)) :=
    immigration_age_product_tendsto ν ι hi hι hb hθ hT hK0 hma hqb hK m hm
  have hm1 := near_critical_mean_tendsto_one ν hma
  have hpos : ∀ᶠ n : ℕ in atTop,0<1+(near_critical_mean (ν n)-1) := by
    filter_upwards [hm1.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
    linarith
  have hpow : Tendsto (fun n=>(near_critical_mean (ν n))^(m n)) atTop (𝓝 (Real.exp (T*a))) := by
    have h := many_ancestor_power_limit m (fun n=>near_critical_mean (ν n)-1) T a hm hma hpos
    exact h.congr fun n=>by congr 1; ring
  have hdenom : Tendsto (fun n : ℕ=>(n:ℝ)*(1-near_critical_mean (ν n))) atTop (𝓝 (-a)) :=
    hma.neg.congr fun n=>by ring
  have hE : Tendsto E atTop (𝓝 (C*Real.exp (T*a))) :=
    ((tendsto_const_nhds.div hdenom (neg_ne_zero.mpr ha.ne)).mul hpow)
  have hsmallE : ∀ᶠ n in atTop,E n<ε/3 :=
    hE.eventually (gt_mem_nhds (by linarith))
  have hsmallP : ∀ᶠ n in atTop,dist (P n) (Q T)<ε/3 :=
    hP.eventually (Metric.ball_mem_nhds _ (by linarith))
  have hbound : ∀ᶠ n in atTop,dist (A n) (P n)≤ E n := by
    filter_upwards [eventually_gt_atTop (0:ℕ),near_critical_subcritical_eventually ν ha hma] with n hn hr
    rw [dist_comm,Real.dist_eq]
    exact immigration_stationary_tail_bound ν ι hi hι hn hr hθ (m n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop,dist (A n) q<ε from by
    filter_upwards [hsmallE,hsmallP,hbound] with n hEn hPn hbn
    have htri := dist_triangle (A n) (P n) q
    have htri' := dist_triangle (P n) (Q T) q
    linarith)
  exact ⟨N,hN⟩

/-- The actual stationary near-critical Gamma target; zero immigration
mean gives a point mass rather than a singular Gamma parameter. -/
noncomputable def immigration_stationary_gamma_law (a b β : ℝ)
    (ha : a<0) (hb : 0<b) (_hβ : 0≤β) : ProbabilityMeasure ℝ≥0 :=
  if h : 0<β then
    ⟨immigration_nn_gamma (β/b) ((-a)/b),
      immigration_nn_gamma_probability _ _ (div_pos h hb) (div_pos (neg_pos.mpr ha) hb)⟩
  else ⟨Measure.dirac 0,inferInstance⟩

theorem immigration_stationary_gamma_laplace (a b β : ℝ)
    (ha : a<0) (hb : 0<b) (hβ : 0≤β) (ell : ℝ≥0) :
    (∫ y,nn_laplace_test ell y ∂(immigration_stationary_gamma_law a b β ha hb hβ:Measure ℝ≥0))=
      (1+(b/(-a))*(ell:ℝ))^(-β/b) := by
  unfold immigration_stationary_gamma_law
  split_ifs with h
  · change (∫ y,nn_laplace_test ell y ∂immigration_nn_gamma (β/b) ((-a)/b))=_
    rw [immigration_nn_gamma_laplace _ _ (div_pos h hb) (div_pos (neg_pos.mpr ha) hb)]
    have hbase : 0<1+b/(-a)*(ell:ℝ) :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg hb.le (neg_nonneg.mpr ha.le)) ell.2)
    have he : (-a/b)/(-a/b+(ell:ℝ))=(1+b/(-a)*(ell:ℝ))⁻¹ := by
      have hd : 0 < -a/b+(ell:ℝ) :=
        add_pos_of_pos_of_nonneg (div_pos (neg_pos.mpr ha) hb) ell.2
      apply (div_eq_iff hd.ne').mpr
      apply (eq_inv_mul_iff_mul_eq₀ hbase.ne').mpr
      field_simp [ne_of_lt ha, hb.ne']
      ring
    rw [he,Real.inv_rpow hbase.le,neg_div,Real.rpow_neg hbase.le]
  · have he : β=0 := le_antisymm (le_of_not_gt h) hβ
    simp [he,nn_laplace_test,integral_dirac]

theorem near_critical_immigration_stationary_gamma_limit (ν : ℕ→Measure ℕ) (ι : Measure ℕ)
    [∀ n,IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ι]
    (hi : ∀ n,NearCriticalFiniteMoments (ν n)) (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι)
    {a b K : ℝ} (ha : a<0) (hb : 0<b) (hK0 : 0≤K)
    (hma : Tendsto (fun n : ℕ=>(n:ℝ)*(near_critical_mean (ν n)-1)) atTop (𝓝 a))
    (hqb : Tendsto (fun n : ℕ=>near_critical_quadratic (ν n)) atTop (𝓝 b))
    (hK : ∀ n,near_critical_cubic (ν n)≤K) :
    Tendsto (fun n=>immigration_stationary_scaled_law (ν n) ι n) atTop
      (𝓝 (immigration_stationary_gamma_law a b (immigration_count_mean ι)
        ha hb (immigration_count_mean_nonneg ι))) := by
  apply nn_probability_tendsto_of_laplace
  intro ell
  rw [immigration_stationary_gamma_laplace]
  exact immigration_stationary_laplace_limit ν ι hi hι ha hb hK0 hma hqb hK ell


theorem immigration_stationary_zero_mean_ae (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (hι : Integrable (fun k : ℕ=>(k:ℝ)) ι)
    (hzero : immigration_count_mean ι=0) :
    ∀ᵐ S ∂immigration_age_measure ν ι,immigration_stationary_count S=0 := by
  have hβ : offspring_mean ι=0 := by
    rw [offspring_mean_eq_ofReal_integral ι hι]
    change ENNReal.ofReal (immigration_count_mean ι)=0
    rw [hzero,ENNReal.ofReal_zero]
  have hZ : (∫⁻ S,immigration_age_total S ∂immigration_age_measure ν ι)=0 := by
    unfold immigration_age_total
    rw [lintegral_tsum (f:=fun j S=>(immigration_age_count j S:ℝ≥0∞)) fun j=>
      ((measurable_of_countable _).comp (measurable_immigration_age_count j)).aemeasurable]
    simp_rw [immigration_age_count_extended_mean,hβ,zero_mul,tsum_zero]
  have h := (lintegral_eq_zero_iff measurable_immigration_age_total).mp hZ
  filter_upwards [h] with S hS
  simp [immigration_stationary_count,hS]

noncomputable def immigration_stationary_law (ν ι : Measure ℕ) : Measure ℕ :=
  (immigration_age_measure ν ι).map immigration_stationary_count

instance immigration_stationary_probability (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] :
    IsProbabilityMeasure (immigration_stationary_law ν ι) :=
  Measure.isProbabilityMeasure_map measurable_immigration_stationary_count.aemeasurable

private theorem stationary_pgf_eq_integral (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : s∈Set.Icc 0 1) :
    pgf (fun i=>μ.real {i}) s=∫ d : ℕ,s^d ∂μ := by
  have hi : Integrable (fun d : ℕ=>s^d) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun d=>by rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]; exact pow_le_one₀ hs.1 hs.2)
  rw [integral_countable hi]
  rfl

theorem immigration_stationary_law_pgf (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] {s : ℝ} (hs : s∈Set.Icc 0 1) :
    pgf (fun i=>(immigration_stationary_law ν ι).real {i}) s=
      immigration_stationary_pgf ν ι s := by
  rw [stationary_pgf_eq_integral _ hs,immigration_stationary_law,
    integral_map measurable_immigration_stationary_count.aemeasurable
      (measurable_of_countable (fun d : ℕ=>s^d)).aestronglyMeasurable]
  rfl

/-- Generating functions determine actual count-valued probability laws:
embed counts injectively into the nonnegative real line and reuse the
proved Laplace uniqueness theorem. -/
theorem immigration_count_probability_eq_of_pgf (μ η : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (h : ∀ s∈Set.Icc (0:ℝ) 1,pgf (fun i=>μ.real {i}) s=pgf (fun i=>η.real {i}) s) :
    μ=η := by
  let g := fun k : ℕ=>(k:ℝ≥0)
  have hg : Measurable g := measurable_of_countable _
  have he : MeasurableEmbedding g := by
    refine ⟨?_,hg,?_⟩
    · intro i j hij
      dsimp [g] at hij
      exact_mod_cast hij
    · intro A hA
      exact (Set.to_countable A).image _ |>.measurableSet
  apply he.map_injective
  letI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  letI : IsProbabilityMeasure (η.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  apply nn_probability_eq_of_laplace_eq
  intro ell
  have hs : Real.exp (-(ell:ℝ))∈Set.Icc 0 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ell.2)⟩
  rw [nn_laplace_eq_ofReal_integral,nn_laplace_eq_ofReal_integral]
  apply congrArg ENNReal.ofReal
  rw [integral_map hg.aemeasurable (continuous_nn_laplace_test ell).aestronglyMeasurable,
    integral_map hg.aemeasurable (continuous_nn_laplace_test ell).aestronglyMeasurable]
  have hh : (fun d : ℕ=>nn_laplace_test ell (g d))=(fun d=>Real.exp (-(ell:ℝ))^d) := by
    funext d
    simp [nn_laplace_test,g,← Real.exp_nat_mul,mul_comm]
  rw [hh,← stationary_pgf_eq_integral μ hs,← stationary_pgf_eq_integral η hs]
  exact h _ hs

/-- A genuinely random initial count, independent of all descendant and
immigration genealogies. The actual chronological count is pushed forward. -/
noncomputable def immigration_random_start_law (μ ν ι : Measure ℕ)
    (k : ℕ) : Measure ℕ :=
  (μ.prod (immigration_chronological_measure ν ι)).map
    (fun z : ℕ×ImmigrationChronologicalSpace=>immigration_population z.1 k z.2)

theorem measurable_immigration_random_start (k : ℕ) :
    Measurable (fun z : ℕ×ImmigrationChronologicalSpace=>immigration_population z.1 k z.2) := by
  intro A hA
  have h : (fun z : ℕ×ImmigrationChronologicalSpace=>immigration_population z.1 k z.2) ⁻¹' A=
      ⋃ d : ℕ,({d}:Set ℕ) ×ˢ (immigration_population d k ⁻¹' A) := by
    ext z
    simp only [Set.mem_iUnion,Set.mem_preimage,Set.mem_prod,Set.mem_singleton_iff]
    exact ⟨fun hz=>⟨z.1,rfl,hz⟩,fun ⟨d,hd,hz⟩=>hd.symm ▸ hz⟩
  rw [h]
  exact MeasurableSet.iUnion fun d=>(MeasurableSet.singleton d).prod
    (hA.preimage (measurable_immigration_population d k))

instance immigration_random_start_probability (μ ν ι : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (k : ℕ) : IsProbabilityMeasure (immigration_random_start_law μ ν ι k) :=
  Measure.isProbabilityMeasure_map (measurable_immigration_random_start k).aemeasurable

theorem immigration_random_start_pgf (μ ν ι : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (k : ℕ) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    pgf (fun i=>(immigration_random_start_law μ ν ι k).real {i}) s=
      (pgf (fun i=>μ.real {i}) ((pgf (fun i=>ν.real {i}))^[k] s))*
      ∏ j∈Finset.range k,pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s) := by
  let f := fun z : ℕ×ImmigrationChronologicalSpace=>s^(immigration_population z.1 k z.2)
  have hf : Integrable f (μ.prod (immigration_chronological_measure ν ι)) :=
    Integrable.of_bound ((measurable_of_countable (fun i : ℕ=>s^i)).comp
      (measurable_immigration_random_start k)).aestronglyMeasurable 1
      (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]; exact pow_le_one₀ hs.1 hs.2)
  rw [stationary_pgf_eq_integral _ hs,immigration_random_start_law,integral_map
    (measurable_immigration_random_start k).aemeasurable
    (measurable_of_countable (fun i : ℕ=>s^i)).aestronglyMeasurable]
  change (∫ z,f z ∂μ.prod (immigration_chronological_measure ν ι))=_
  rw [integral_prod f hf]
  have he (d : ℕ) : (∫ z,f (d,z) ∂immigration_chronological_measure ν ι)=
      ((pgf (fun i=>ν.real {i}))^[k] s)^d*
      ∏ j∈Finset.range k,pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s) :=
    immigration_chronological_pgf ν ι d k hs
  simp_rw [he]
  rw [integral_mul_const,← stationary_pgf_eq_integral μ (stationary_pgf_mem_Icc ν k hs)]

theorem immigration_stationary_law_invariant (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (hm : offspring_mean ν<1) (hβ : offspring_mean ι≠⊤) :
    immigration_random_start_law (immigration_stationary_law ν ι) ν ι 1=
      immigration_stationary_law ν ι := by
  apply immigration_count_probability_eq_of_pgf
  intro s hs
  rw [immigration_random_start_pgf _ _ _ 1 hs]
  simp only [Function.iterate_one,Finset.prod_range_one,Function.iterate_zero,id_eq]
  have hfs : pgf (fun i=>ν.real {i}) s∈Set.Icc 0 1 := by simpa using stationary_pgf_mem_Icc ν 1 hs
  rw [immigration_stationary_law_pgf ν ι hfs,
      immigration_stationary_law_pgf ν ι hs,mul_comm]
  exact immigration_stationary_pgf_fixed ν ι hm hβ hs

/-- Subcritical survival vanishes for the actual ordinary root count;
the argument needs only the first moment. -/
theorem immigration_subcritical_iterate_tendsto_one (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hi : Integrable (fun k : ℕ=>(k:ℝ)) ν)
    (hm : offspring_mean ν<1) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    Tendsto (fun k=>(pgf (fun i=>ν.real {i}))^[k] s) atTop (𝓝 1) := by
  let f := pgf (fun i=>ν.real {i})
  let r := immigration_count_mean ν
  have hr0 : 0≤r := immigration_count_mean_nonneg _
  have hr1 : r<1 := by
    rw [offspring_mean_eq_ofReal_integral ν hi,ENNReal.ofReal_lt_one] at hm
    exact hm
  have he (k : ℕ) : 1-f^[k] s≤ r^k*(1-s) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hq := stationary_pgf_mem_Icc ν k hs
      let y := 1-f^[k] s
      have hy : y∈Set.Icc 0 1 := ⟨by dsimp [y]; linarith [hq.2],by dsimp [y]; linarith [hq.1]⟩
      have h := immigration_pgf_exact_first_defect ν hi hy
      have hB := immigration_defect_coefficient_bounds ν hi hy
      have h1 : 1-f (f^[k] s)≤y*r := by
        have hx : 1-y=f^[k] s := by dsimp [y]; ring
        change pgf (fun i=>ν.real {i}) (1-y)=_ at h
        rw [hx] at h
        change f (f^[k] s)=_ at h
        rw [h]
        linarith [mul_le_mul_of_nonneg_left hB.2 hy.1]
      rw [Function.iterate_succ_apply',pow_succ]
      calc
        _≤y*r := h1
        _≤(r^k*(1-s))*r := mul_le_mul_of_nonneg_right ih hr0
        _=_ := by ring
  have hlim : Tendsto (fun k=>r^k*(1-s)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (1-s)
  have hd : Tendsto (fun k=>1-f^[k] s) atTop (𝓝 0) :=
    squeeze_zero (fun k=>sub_nonneg.mpr (stationary_pgf_mem_Icc ν k hs).2) he hlim
  simpa using hd.const_sub 1

theorem immigration_random_start_pgf_tendsto (μ ν ι : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (hi : Integrable (fun k : ℕ=>(k:ℝ)) ν) (hm : offspring_mean ν<1)
    (hβ : offspring_mean ι≠⊤) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    Tendsto (fun k=>pgf (fun i=>(immigration_random_start_law μ ν ι k).real {i}) s)
      atTop (𝓝 (immigration_stationary_pgf ν ι s)) := by
  simp_rw [immigration_random_start_pgf _ _ _ _ hs]
  have h := immigration_subcritical_iterate_tendsto_one ν hi hm hs
  have hroot : Tendsto (fun k=>pgf (fun i=>μ.real {i}) ((pgf (fun i=>ν.real {i}))^[k] s))
      atTop (𝓝 1) := by
    have hh := pgf_properties (fun _=>measureReal_nonneg (μ:=μ)) (offspring_mass_hasSum μ)
    have hcont := hh.2.2.1 1 (by simp : (1:ℝ)∈Set.Icc 0 1)
    have ht : Tendsto (fun k=>(pgf (fun i=>ν.real {i}))^[k] s) atTop (𝓝[Set.Icc 0 1] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun k=>stationary_pgf_mem_Icc ν k hs⟩
    have h1 := hh.2.2.2.2
    exact h1 ▸ hcont.tendsto.comp ht
  simpa only [one_mul] using hroot.mul (immigration_stationary_pgf_product_tendsto ν ι hm hβ hs)

theorem immigration_stationary_law_unique (μ ν ι : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (hi : Integrable (fun k : ℕ=>(k:ℝ)) ν)
    (hm : offspring_mean ν<1) (hβ : offspring_mean ι≠⊤)
    (hμ : immigration_random_start_law μ ν ι 1=μ) :
    μ=immigration_stationary_law ν ι := by
  apply immigration_count_probability_eq_of_pgf
  intro s hs
  let f := pgf (fun i=>ν.real {i})
  let G := pgf (fun i=>ι.real {i})
  let H := pgf (fun i=>μ.real {i})
  have hfix {x : ℝ} (hx : x∈Set.Icc 0 1) : H (f x)*G x=H x := by
    have h := immigration_random_start_pgf μ ν ι 1 hx
    simpa [hμ,f,G,H] using h.symm
  have he (k : ℕ) : H (f^[k] s)*(∏ j∈Finset.range k,G (f^[j] s))=H s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',Finset.prod_range_succ]
      rw [← mul_assoc, mul_comm (H (f (f^[k] s))) _, mul_assoc]
      rw [hfix (stationary_pgf_mem_Icc ν k hs)]
      simpa [mul_comm] using ih
  have ht := immigration_random_start_pgf_tendsto μ ν ι hi hm hβ hs
  have hconst : Tendsto (fun _ : ℕ=>H s) atTop (𝓝 (immigration_stationary_pgf ν ι s)) :=
    ht.congr fun k=>by rw [immigration_random_start_pgf μ ν ι k hs]; exact he k
  rw [immigration_stationary_law_pgf ν ι hs]
  exact tendsto_nhds_unique tendsto_const_nhds hconst


theorem immigration_initial_root_survival_bound (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (d k : ℕ) :
    immigration_root_stream_measure ν {S | 0< immigration_root_count d k S}≤
      (d:ℝ≥0∞)*(offspring_mean ν)^k := by
  have hf : Measurable (fun S=>(immigration_root_count d k S:ℝ≥0∞)) :=
    (measurable_of_countable _).comp (measurable_immigration_root_count d k)
  have h := mul_meas_ge_le_lintegral (μ:=immigration_root_stream_measure ν) hf 1
  rw [one_mul,immigration_age_root_count_extended_mean] at h
  have he : {S : ImmigrationRootStream | (1:ℝ≥0∞)≤(immigration_root_count d k S:ℝ≥0∞)} =
      {S | 0< immigration_root_count d k S} := by
    ext S
    simp only [Set.mem_setOf_eq]
    have h1 : (1:ℝ≥0∞) ≤ (immigration_root_count d k S:ℝ≥0∞) ↔
        (1:ℕ) ≤ immigration_root_count d k S := by exact_mod_cast Iff.rfl
    rw [h1]
    omega
  rw [he] at h
  exact h

theorem immigration_initial_root_ae_eventual_zero (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : offspring_mean ν<1) (d : ℕ) :
    ∀ᵐ S ∂immigration_root_stream_measure ν,
      ∀ᶠ k : ℕ in atTop,immigration_root_count d k S=0 := by
  let E := fun k : ℕ=>{S : ImmigrationRootStream | 0< immigration_root_count d k S}
  have hsum : (∑' k,immigration_root_stream_measure ν (E k))≠⊤ := by
    have hle := ENNReal.tsum_le_tsum (fun k=>immigration_initial_root_survival_bound ν d k)
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hm)))) hle
  filter_upwards [ae_eventually_notMem hsum] with S hS
  filter_upwards [hS] with k hk
  change ¬0< immigration_root_count d k S at hk
  omega

theorem immigration_random_initial_ae_eventual_zero (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hm : offspring_mean ν<1) :
    ∀ᵐ z ∂immigration_batch_measure ν μ,
      ∀ᶠ k : ℕ in atTop,immigration_batch_count k z=0 := by
  have hme : MeasurableSet {z : ImmigrationBatchSpace | ∀ᶠ k : ℕ in atTop,immigration_batch_count k z=0} := by
    have he : {z : ImmigrationBatchSpace | ∀ᶠ k : ℕ in atTop,immigration_batch_count k z=0}=
      ⋃ N : ℕ,⋂ k : ℕ, {z | N≤k → immigration_batch_count k z=0} := by
      ext z
      simp [eventually_atTop]
    rw [he]
    apply MeasurableSet.iUnion; intro N
    apply MeasurableSet.iInter; intro k
    by_cases h : N≤k
    · simp only [h,true_implies]
      exact measurableSet_eq_fun (measurable_immigration_batch_count k) measurable_const
    · simp [h]
  unfold immigration_batch_measure
  apply (ae_prod_iff_ae_ae hme).mpr
  exact ae_of_all _ fun d=>immigration_initial_root_ae_eventual_zero ν hm d

/-- Common age-indexed past and independent random initial genealogy.
The initial family and the past age cutoff use the same coordinates
for all k. Its kth law agrees with the actual chronological process. -/
abbrev ImmigrationStationaryCouplingSpace := ImmigrationBatchSpace×ImmigrationAgeSpace

noncomputable def immigration_stationary_coupling_measure (μ ν ι : Measure ℕ) :
    Measure ImmigrationStationaryCouplingSpace :=
  (immigration_batch_measure ν μ).prod (immigration_age_measure ν ι)

def immigration_coupled_population (k : ℕ) (z : ImmigrationStationaryCouplingSpace) : ℕ :=
  immigration_batch_count k z.1+immigration_age_partial k z.2

theorem measurable_immigration_coupled_population (k : ℕ) : Measurable (immigration_coupled_population k) :=
  ((measurable_immigration_batch_count k).comp measurable_fst).add
    ((measurable_immigration_age_partial k).comp measurable_snd)

theorem immigration_coupled_population_law (μ ν ι : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (k : ℕ) :
    (immigration_stationary_coupling_measure μ ν ι).map (immigration_coupled_population k)=
      immigration_random_start_law μ ν ι k := by
  let P := immigration_stationary_coupling_measure μ ν ι
  letI : IsProbabilityMeasure P := by unfold P immigration_stationary_coupling_measure; infer_instance
  letI : IsProbabilityMeasure (P.map (immigration_coupled_population k)) :=
    Measure.isProbabilityMeasure_map (measurable_immigration_coupled_population k).aemeasurable
  apply immigration_count_probability_eq_of_pgf
  intro s hs
  rw [stationary_pgf_eq_integral _ hs,integral_map (measurable_immigration_coupled_population k).aemeasurable
    (measurable_of_countable (fun d : ℕ=>s^d)).aestronglyMeasurable,
    immigration_random_start_pgf μ ν ι k hs]
  change (∫ z,s^(immigration_coupled_population k z) ∂immigration_stationary_coupling_measure μ ν ι)=_
  simp_rw [immigration_coupled_population,pow_add]
  rw [immigration_stationary_coupling_measure,integral_prod_mul
      (fun z : ImmigrationBatchSpace=>s^(immigration_batch_count k z))
      (fun S : ImmigrationAgeSpace=>s^(immigration_age_partial k S)),
    immigration_batch_pgf ν μ k hs,immigration_age_partial_pgf ν ι k hs]

theorem immigration_coupled_stationary_law (μ ν ι : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] :
    (immigration_stationary_coupling_measure μ ν ι).map
      (fun z=>immigration_stationary_count z.2)=immigration_stationary_law ν ι := by
  change (immigration_stationary_coupling_measure μ ν ι).map
    (immigration_stationary_count ∘ Prod.snd)=_
  rw [← Measure.map_map measurable_immigration_stationary_count measurable_snd,
    immigration_stationary_coupling_measure,Measure.map_snd_prod,measure_univ,one_smul,
    immigration_stationary_law]

theorem immigration_stationary_coupling_eventual_equality (μ ν ι : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (hm : offspring_mean ν<1) (hβ : offspring_mean ι≠⊤) :
    ∀ᵐ z ∂immigration_stationary_coupling_measure μ ν ι,
      ∀ᶠ k : ℕ in atTop,immigration_coupled_population k z=immigration_stationary_count z.2 := by
  have hr := immigration_random_initial_ae_eventual_zero μ ν hm
  have ha := immigration_age_partial_ae_eventually_eq ν ι hm hβ
  have hrme : MeasurableSet {z : ImmigrationBatchSpace | ∀ᶠ k : ℕ in atTop,immigration_batch_count k z=0} := by
    have he : {z : ImmigrationBatchSpace | ∀ᶠ k : ℕ in atTop,immigration_batch_count k z=0}=
      ⋃ N : ℕ,⋂ k : ℕ,{z | N≤k → immigration_batch_count k z=0} := by
      ext z
      simp [eventually_atTop]
    rw [he]
    apply MeasurableSet.iUnion; intro N
    apply MeasurableSet.iInter; intro k
    by_cases h : N≤k
    · simp only [h,true_implies]
      exact measurableSet_eq_fun (measurable_immigration_batch_count k) measurable_const
    · simp [h]
  have hame : MeasurableSet {S : ImmigrationAgeSpace | ∀ᶠ k : ℕ in atTop,
      immigration_age_partial k S=immigration_stationary_count S} := by
    have he : {S : ImmigrationAgeSpace | ∀ᶠ k : ℕ in atTop,immigration_age_partial k S=immigration_stationary_count S}=
      ⋃ N : ℕ,⋂ k : ℕ,{S | N≤k → immigration_age_partial k S=immigration_stationary_count S} := by
      ext S
      simp [eventually_atTop]
    rw [he]
    apply MeasurableSet.iUnion; intro N
    apply MeasurableSet.iInter; intro k
    by_cases h : N≤k
    · simpa [h] using measurableSet_eq_fun (measurable_immigration_age_partial k) measurable_immigration_stationary_count
    · simp [h]
  have hrlift : ∀ᵐ z ∂immigration_stationary_coupling_measure μ ν ι,
      ∀ᶠ k : ℕ in atTop,immigration_batch_count k z.1=0 := by
    unfold immigration_stationary_coupling_measure
    apply (ae_prod_iff_ae_ae (hrme.preimage measurable_fst)).mpr
    exact hr.mono fun z hz=>ae_of_all _ fun _=>hz
  have halift : ∀ᵐ z ∂immigration_stationary_coupling_measure μ ν ι,
      ∀ᶠ k : ℕ in atTop,immigration_age_partial k z.2=immigration_stationary_count z.2 := by
    unfold immigration_stationary_coupling_measure
    apply (ae_prod_iff_ae_ae (hame.preimage measurable_snd)).mpr
    exact ae_of_all _ fun _=>ha
  filter_upwards [hrlift,halift] with z hrz haz
  filter_upwards [hrz,haz] with k hk1 hk2
  simp [immigration_coupled_population,hk1,hk2]

end MathLibrary.Probability.BranchingProcesses

import MathLibrary.Probability.BranchingProcesses.LabeledGeneration

open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

/-- Extended nonnegative offspring mean. The extended sum does not turn a
divergent mean into zero, as a real-valued tsum would. -/
noncomputable def offspring_mean (ν : Measure ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, (k : ℝ≥0∞) * ν {k}

theorem offspring_mean_eq_lintegral (ν : Measure ℕ) :
    offspring_mean ν = ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν := by
  rw [offspring_mean, lintegral_countable']

/-- The finite geometric sum for one possible offspring count. -/
noncomputable def geom_count (s : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, s ^ j

private theorem geom_count_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ geom_count s k :=
  Finset.sum_nonneg fun j _ => pow_nonneg hs j

private theorem geom_count_le_count {s : ℝ} (hs : s ∈ Icc 0 1) (k : ℕ) :
    geom_count s k ≤ k := by
  calc
    geom_count s k ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => pow_le_one₀ hs.1 hs.2)
    _ = k := by simp

private theorem geom_count_lt_count {s : ℝ} (hs : s ∈ Ico 0 1) {k : ℕ}
    (hk : 2 ≤ k) : geom_count s k < k := by
  calc
    geom_count s k < ∑ _j ∈ Finset.range k, (1 : ℝ) := by
      apply Finset.sum_lt_sum (fun j _ => pow_le_one₀ hs.1 hs.2.le)
      exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hs.2⟩
    _ = k := by simp

private theorem geom_count_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (k : ℕ) :
    geom_count s k ≤ geom_count t k :=
  Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hs hst j

private theorem geom_count_increment {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {k : ℕ} (hk : 2 ≤ k) : t - s ≤ geom_count t k - geom_count s k := by
  unfold geom_count
  rw [← Finset.sum_sub_distrib]
  simpa using (Finset.single_le_sum
    (f := fun j : ℕ => t ^ j - s ^ j)
    (fun j _ => sub_nonneg.mpr (pow_le_pow_left₀ hs hst j))
    (show 1 ∈ Finset.range k from Finset.mem_range.mpr (by omega)))

/-- The secant defect D(s) used in the textbook. Its series representation
below still converges even when the offspring mean itself is infinite. -/
noncomputable def extinction_defect (p : ℕ → ℝ) (s : ℝ) : ℝ :=
  (1 - pgf p s) / (1 - s)

theorem extinction_defect_hasSum
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    {s : ℝ} (hs : s ∈ Ico 0 1) :
    HasSum (fun k => p k * geom_count s k) (extinction_defect p s) := by
  have hd : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
  have hsub := hsum.sub (pgf_summable hp hsum.summable ⟨hs.1,hs.2.le⟩).hasSum
  have hscaled := hsub.mul_left (1 - s)⁻¹
  change HasSum (fun k => (1 - s)⁻¹ * (p k - p k * s ^ k))
    ((1 - s)⁻¹ * (1 - pgf p s)) at hscaled
  have he : (fun k => (1 - s)⁻¹ * (p k - p k * s ^ k)) =
      (fun k => p k * geom_count s k) := by
    funext k
    have hg : geom_count s k * (1 - s) = 1 - s ^ k :=
      geom_sum_mul_neg s k
    apply (eq_div_iff hd).2 at hg
    rw [hg]
    field_simp
  rw [he] at hscaled
  simpa [extinction_defect, div_eq_mul_inv, mul_comm] using hscaled

theorem pgf_sub_self_eq_defect
    (p : ℕ → ℝ) {s : ℝ} (hs : s ∈ Ico 0 1) :
    pgf p s - s = (1 - s) * (1 - extinction_defect p s) := by
  unfold extinction_defect
  field_simp [sub_ne_zero.mpr hs.2.ne']
  ring

/-- Quantitative strictness: if the mass at a count k≥2 is p_k, the
defect increment is at least p_k times the interval increment. This does
not require a finite mean. -/
theorem extinction_defect_increment
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1) (hst : s ≤ t)
    {k : ℕ} (hk : 2 ≤ k) :
    p k * (t-s) ≤ extinction_defect p t - extinction_defect p s := by
  have hdiff := (extinction_defect_hasSum hp hsum ht).sub
      (extinction_defect_hasSum hp hsum hs)
  rw [← hdiff.tsum_eq]
  calc
    p k * (t-s) ≤ p k * geom_count t k - p k * geom_count s k := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (geom_count_increment hs.1 hst hk) (hp k)
    _ ≤ _ := hdiff.summable.le_tsum k fun j _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (geom_count_mono hs.1 hst j) (hp j))

/-- With positive mass at a count at least two, D is strictly increasing
throughout the half-open unit interval, even for an infinite mean. -/
theorem extinction_defect_strictMonoOn
    {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    {k : ℕ} (hk : 2 ≤ k) (hpk : 0 < p k) :
    StrictMonoOn (extinction_defect p) (Ico 0 1) := by
  intro s hs t ht hst
  have hinc := extinction_defect_increment hp hsum hs ht hst.le hk
  have hpos : 0 < p k * (t-s) := mul_pos hpk (sub_pos.mpr hst)
  linarith

private theorem mean_real_hasSum (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hfinite : offspring_mean ν ≠ ∞) :
    HasSum (fun k : ℕ => ν.real {k} * (k : ℝ)) (offspring_mean ν).toReal := by
  have h := ENNReal.hasSum_toReal hfinite
  rw [← ENNReal.tsum_toReal_eq (f := fun k : ℕ => (k : ℝ≥0∞) * ν {k}) (fun k : ℕ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top ν {k}))] at h
  simpa [offspring_mean, ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.real,
    mul_comm] using h

private theorem mean_finite_of_le_one (ν : Measure ℕ) (h : offspring_mean ν ≤ 1) :
    offspring_mean ν ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt h ENNReal.one_lt_top)

/-- Finite mean bounds the secant defect; a positive mass at a count at
least two gives a strict bound for every point below one. -/
theorem extinction_defect_le_mean
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hfinite : offspring_mean ν ≠ ∞) {s : ℝ} (hs : s ∈ Ico 0 1) :
    extinction_defect (fun k => ν.real {k}) s ≤ (offspring_mean ν).toReal := by
  have hd := extinction_defect_hasSum (fun _ => measureReal_nonneg)
    (offspring_mass_hasSum ν) hs
  have hm := mean_real_hasSum ν hfinite
  rw [← hd.tsum_eq, ← hm.tsum_eq]
  exact Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
    (geom_count_le_count ⟨hs.1,hs.2.le⟩ k) measureReal_nonneg) hd.summable hm.summable

theorem extinction_defect_lt_mean
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hfinite : offspring_mean ν ≠ ∞) {s : ℝ} (hs : s ∈ Ico 0 1)
    {k : ℕ} (hk : 2 ≤ k) (hp : 0 < ν.real {k}) :
    extinction_defect (fun k => ν.real {k}) s < (offspring_mean ν).toReal := by
  have hd := extinction_defect_hasSum (fun _ => measureReal_nonneg)
    (offspring_mass_hasSum ν) hs
  have hm := mean_real_hasSum ν hfinite
  rw [← hd.tsum_eq, ← hm.tsum_eq]
  exact Summable.tsum_lt_tsum (fun l => mul_le_mul_of_nonneg_left
    (geom_count_le_count ⟨hs.1,hs.2.le⟩ l) measureReal_nonneg)
    (mul_lt_mul_of_pos_left (geom_count_lt_count hs hk) hp) hd.summable hm.summable

/-- If counts of two or greater have no mass, the defect is exactly p₁.
This includes the degenerate case p₁=1. -/
theorem extinction_defect_binary_support
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h : ∀ k ≥ 2, ν.real {k} = 0) {s : ℝ} (hs : s ∈ Ico 0 1) :
    extinction_defect (fun k => ν.real {k}) s = ν.real {1} := by
  have hd := extinction_defect_hasSum (fun _ => measureReal_nonneg)
    (offspring_mass_hasSum ν) hs
  rw [← hd.tsum_eq, tsum_eq_single 1]
  · simp [geom_count]
  · intro k hk
    by_cases h0 : k = 0
    · subst k; simp [geom_count]
    rw [h k (by omega), zero_mul]

/-- If no count ≥2 occurs, the two masses are complementary and the
PGF-minus-identity has the linear formula from the textbook solution. -/
theorem pgf_sub_self_binary_support
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h : ∀ k ≥ 2, ν.real {k} = 0) {s : ℝ} (hs : s ∈ Ico 0 1) :
    ν.real {0} = 1 - ν.real {1} ∧
    pgf (fun k => ν.real {k}) s - s = (1 - ν.real {1}) * (1-s) := by
  constructor
  · have hsum := (offspring_mass_hasSum ν).tsum_eq
    rw [tsum_eq_sum (s := ({0,1} : Finset ℕ)) (fun k hk =>
      h k (by simp at hk; omega))] at hsum
    simp at hsum
    linarith
  · rw [pgf_sub_self_eq_defect _ hs, extinction_defect_binary_support ν h hs]
    ring

/-- At finite mean at most one, a non-deterministic law has f(s)>s
on the whole half-open unit interval. -/
theorem pgf_strictly_above_self_of_mean_le_one
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : offspring_mean ν ≤ 1) (hne : ν.real {1} ≠ 1)
    {s : ℝ} (hs : s ∈ Ico 0 1) :
    s < pgf (fun k => ν.real {k}) s := by
  have hdef : extinction_defect (fun k => ν.real {k}) s < 1 := by
    by_cases h : ∃ k ≥ 2, 0 < ν.real {k}
    · obtain ⟨k, hk, hpk⟩ := h
      have hstrict := extinction_defect_lt_mean ν (mean_finite_of_le_one ν hmean) hs hk hpk
      have hle : (offspring_mean ν).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hmean
      exact hstrict.trans_le hle
    · have hzero : ∀ k ≥ 2, ν.real {k} = 0 := by
        intro k hk
        exact le_antisymm (le_of_not_gt fun hp => h ⟨k,hk,hp⟩) measureReal_nonneg
      rw [extinction_defect_binary_support ν hzero hs]
      exact lt_of_le_of_ne measureReal_le_one hne
  have h := pgf_sub_self_eq_defect (fun k => ν.real {k}) hs
  have hpos : 0 < (1-s) * (1-extinction_defect (fun k => ν.real {k}) s) :=
    mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hdef)
  linarith

private theorem mean_large_has_finite_witness
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : 1 < offspring_mean ν) :
    ∃ K, 1 < ∑ k ∈ Finset.range K, ν.real {k} * (k : ℝ) := by
  rw [offspring_mean, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hmean
  obtain ⟨K,hK⟩ := hmean
  refine ⟨K, ?_⟩
  have hfinite : (∑ k ∈ Finset.range K, (k : ℝ≥0∞) * ν {k}) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun k _ => ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top k) (measure_ne_top ν {k})
  have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hfinite).2 hK
  rw [ENNReal.toReal_sum (fun k _ => ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top k) (measure_ne_top ν {k}))] at h
  simpa [ENNReal.toReal_mul, Measure.real, mul_comm] using h

private theorem continuous_geom_count (k : ℕ) : Continuous (fun s : ℝ => geom_count s k) :=
  continuous_finset_sum _ fun j _ => continuous_id.pow j

/-- Supercriticality, allowing an infinite mean, forces f(t)<t somewhere
strictly between zero and one. A finite partial mean above one suffices;
continuity is used only on its finite polynomial, not on the mean. -/
theorem pgf_below_self_of_mean_gt_one
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hmean : 1 < offspring_mean ν) :
    ∃ t ∈ Ioo (0 : ℝ) 1, pgf (fun k => ν.real {k}) t < t := by
  obtain ⟨K,hK⟩ := mean_large_has_finite_witness ν hmean
  let g := fun s : ℝ => ∑ k ∈ Finset.range K, ν.real {k} * geom_count s k
  have hg : 1 < g 1 := by
    simpa [g, geom_count] using hK
  have hc : Continuous g := continuous_finset_sum _ fun k _ =>
    continuous_const.mul (continuous_geom_count k)
  have hn : g ⁻¹' Ioi 1 ∈ 𝓝 (1 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hg)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  let d : ℝ := min (ε/2) (1/2)
  let t : ℝ := 1-d
  have hdpos : 0 < d := lt_min (by linarith) (by norm_num)
  have hdsmall : d ≤ ε/2 := min_le_left _ _
  have hdhalf : d ≤ 1/2 := min_le_right _ _
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hgt : 1 < g t := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [t]
    rw [show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hdpos]
    linarith
  have hgeom := extinction_defect_hasSum (fun _ => measureReal_nonneg)
    (offspring_mass_hasSum ν) (show t ∈ Ico 0 1 from ⟨ht.1.le,ht.2⟩)
  have hle : g t ≤ extinction_defect (fun k => ν.real {k}) t := by
    rw [← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum _ (fun k _ =>
      mul_nonneg measureReal_nonneg (geom_count_nonneg ht.1.le k))
  have hdef : 1 < extinction_defect (fun k => ν.real {k}) t := hgt.trans_le hle
  have heq := pgf_sub_self_eq_defect (fun k => ν.real {k}) ⟨ht.1.le,ht.2⟩
  have hneg : (1-t) * (1-extinction_defect (fun k => ν.real {k}) t) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) (sub_neg.mpr hdef)
  exact ⟨t,ht,by linarith⟩

private theorem deterministic_one_mass
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (h : ν.real {1} = 1) :
    ν {1} = 1 ∧ ∀ k : ℕ, k ≠ 1 → ν {k} = 0 := by
  have h1 : ν {1} = 1 := (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top ν {1}) ENNReal.one_ne_top).mp (by simpa [Measure.real] using h)
  have hc : ν ({1} : Set ℕ)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (MeasurableSet.singleton 1), h1]
    simp
  refine ⟨h1, fun k hk => ?_⟩
  apply le_antisymm _ (zero_le _)
  rw [← hc]
  apply measure_mono
  intro x hx
  have hx' : x = k := hx
  simp [hx', hk]

private theorem deterministic_generation (x : Label → ℕ) (h : ∀ v, x v = 1)
    (n : ℕ) : generation_size n x = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [generation_size, h []]
    simp [ih (child_family x 0) (fun v => h (0 :: v))]

theorem deterministic_one_mean_pgf
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (h : ν.real {1} = 1) :
    offspring_mean ν = 1 ∧ ∀ s : ℝ, pgf (fun k => ν.real {k}) s = s := by
  obtain ⟨h1,hzero⟩ := deterministic_one_mass ν h
  constructor
  · unfold offspring_mean
    rw [tsum_eq_single 1]
    · simp [h1]
    · intro k hk
      rw [hzero k hk, mul_zero]
  · intro s
    unfold pgf
    rw [tsum_eq_single 1]
    · simp [h]
    · intro k hk
      simp [Measure.real, hzero k hk]

section IndependentLabels

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Deterministic one-child exception: simultaneously every actual
generation has size one almost surely. All points of the unit interval
are fixed, the mean is one, and eventual extinction probability is zero. -/
theorem branching_deterministic_one_example
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (h : ν.real {1} = 1) :
    (∀ᵐ ω ∂μ, ∀ n, generation_size n (fun v => X v ω) = 1) ∧
    offspring_mean ν = 1 ∧ μ.real (⋃ n, branching_empty_event X n) = 0 ∧
    {s : ℝ | s ∈ Icc 0 1 ∧ pgf (fun k => ν.real {k}) s = s} = Icc 0 1 := by
  obtain ⟨h1,hzero⟩ := deterministic_one_mass ν h
  obtain ⟨hmean,hpgf⟩ := deterministic_one_mean_pgf ν h
  have hlabel : ∀ᵐ ω ∂μ, ∀ v, X v ω = 1 := by
    rw [ae_all_iff]
    intro v
    have he : μ {ω | X v ω = 1} = 1 := by
      change μ ((X v) ⁻¹' ({1} : Set ℕ)) = 1
      rw [← map_apply (hm v) (MeasurableSet.singleton 1), hlaw, h1]
    rw [ae_iff]
    change μ ({ω | X v ω = 1}ᶜ) = 0
    have hmeas : MeasurableSet {ω | X v ω = 1} := (MeasurableSet.singleton 1).preimage (hm v)
    rw [prob_compl_eq_one_sub hmeas, he]
    simp
  refine ⟨hlabel.mono (fun ω hω n => deterministic_generation _ hω n),
    hmean, ?_, ?_⟩
  · apply le_antisymm _ measureReal_nonneg
    exact (branching_eventual_extinction_least_fixed_point μ ν X hm hi hlaw).2
      ⟨⟨le_rfl,zero_le_one⟩, hpgf 0⟩
  · ext s
    simp [hpgf]

/-- Complete one-ancestor mean criterion, with the deterministic exception
separate and the extended mean allowed to be infinite. -/
theorem branching_mean_extinction_criterion
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hne : ν.real {1} ≠ 1) :
    μ.real (⋃ n, branching_empty_event X n) = 1 ↔ offspring_mean ν ≤ 1 := by
  let q := μ.real (⋃ n, branching_empty_event X n)
  have hleast := branching_eventual_extinction_least_fixed_point μ ν X hm hi hlaw
  have hq : q ∈ Icc 0 1 := hleast.1.1
  have hfixed : pgf (fun k => ν.real {k}) q = q := hleast.1.2
  constructor
  · intro heq
    by_contra! hgt
    obtain ⟨t,ht,hbelow⟩ := pgf_below_self_of_mean_gt_one ν hgt
    have hbound := (branching_extinction_le_of_pgf_le μ ν X hm hi hlaw
      ⟨ht.1.le,ht.2.le⟩ hbelow.le).2
    change q ≤ t at hbound
    change q = 1 at heq
    linarith [ht.2]
  · intro hmean
    by_contra! hne'
    have hlt : q < 1 := lt_of_le_of_ne hq.2 hne'
    have h := pgf_strictly_above_self_of_mean_le_one ν hmean hne ⟨hq.1,hlt⟩
    rw [hfixed] at h
    exact (lt_irrefl _) h

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- The half-open interval contains at most one fixed point of the offspring
PGF for a non-deterministic law. For support in {0,1} the defect is p₁<1;
otherwise its strict monotonicity rules out two such fixed points. -/
theorem pgf_subunit_fixed_point_unique
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hne : ν.real {1} ≠ 1) {s t : ℝ}
    (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (hfs : pgf (fun k => ν.real {k}) s = s)
    (hft : pgf (fun k => ν.real {k}) t = t) : s = t := by
  have hdef : ∀ a ∈ Ico (0 : ℝ) 1, pgf (fun k => ν.real {k}) a = a →
      extinction_defect (fun k => ν.real {k}) a = 1 := by
    intro a ha heq
    unfold extinction_defect
    rw [heq, div_self (sub_ne_zero.mpr ha.2.ne')]
  have hds := hdef s hs hfs
  have hdt := hdef t ht hft
  by_cases h : ∃ k ≥ 2, 0 < ν.real {k}
  · obtain ⟨k,hk,hpk⟩ := h
    have hm := extinction_defect_strictMonoOn (fun _ => measureReal_nonneg)
      (offspring_mass_hasSum ν) hk hpk
    exact hm.injOn hs ht (hds.trans hdt.symm)
  · have hzero : ∀ k ≥ 2, ν.real {k} = 0 := by
      intro k hk
      exact le_antisymm (le_of_not_gt fun hp => h ⟨k,hk,hp⟩) measureReal_nonneg
    rw [extinction_defect_binary_support ν hzero hs] at hds
    exact (hne hds).elim

/-- Full fixed-point classification of a non-deterministic labeled family.
In the subcritical/critical case the fixed set is {1}. Otherwise it contains
exactly the genuine extinction probability q<1 and the point 1. -/
theorem branching_pgf_fixed_point_classification
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hne : ν.real {1} ≠ 1) :
    let q := μ.real (⋃ n, branching_empty_event X n)
    let F := {s : ℝ | s ∈ Icc 0 1 ∧ pgf (fun k => ν.real {k}) s = s}
    (offspring_mean ν ≤ 1 → q = 1 ∧ F = {1}) ∧
    (1 < offspring_mean ν → q < 1 ∧ F = {q,1}) := by
  dsimp only
  let q := μ.real (⋃ n, branching_empty_event X n)
  let F := {s : ℝ | s ∈ Icc 0 1 ∧ pgf (fun k => ν.real {k}) s = s}
  change (offspring_mean ν ≤ 1 → q = 1 ∧ F = {1}) ∧
    (1 < offspring_mean ν → q < 1 ∧ F = {q,1})
  have hcriterion := branching_mean_extinction_criterion μ ν X hm hi hlaw hne
  change q = 1 ↔ offspring_mean ν ≤ 1 at hcriterion
  have hleast := branching_eventual_extinction_least_fixed_point μ ν X hm hi hlaw
  change IsLeast F q at hleast
  have hq : q ∈ Icc 0 1 := hleast.1.1
  have hqfixed : pgf (fun k => ν.real {k}) q = q := hleast.1.2
  have hone : (1 : ℝ) ∈ F := ⟨⟨zero_le_one,le_rfl⟩,
    (pgf_properties (fun _ => measureReal_nonneg) (offspring_mass_hasSum ν)).2.2.2.2⟩
  constructor
  · intro hmean
    have heq := hcriterion.mpr hmean
    refine ⟨heq, ?_⟩
    ext s
    constructor
    · intro hs
      exact mem_singleton_iff.mpr (le_antisymm hs.1.2 (heq ▸ hleast.2 hs))
    · intro hs
      rw [mem_singleton_iff.mp hs]
      exact hone
  · intro hmean
    have hqne : q ≠ 1 := fun heq => not_le_of_gt hmean (hcriterion.mp heq)
    have hqlt := lt_of_le_of_ne hq.2 hqne
    refine ⟨hqlt, ?_⟩
    ext s
    constructor
    · intro hs
      by_cases h1 : s = 1
      · exact mem_insert_of_mem _ (mem_singleton_iff.mpr h1)
      · have hslt := lt_of_le_of_ne hs.1.2 h1
        have he := pgf_subunit_fixed_point_unique ν hne
          ⟨hs.1.1,hslt⟩ ⟨hq.1,hqlt⟩ hs.2 hqfixed
        exact he ▸ mem_insert q ({1} : Set ℝ)
    · intro hs
      rcases mem_insert_iff.mp hs with h | h
      · rw [h]; exact hleast.1
      · rw [mem_singleton_iff.mp h]; exact hone

/-- The offspring law has two distinct fixed points in the closed unit
interval exactly when the (extended) mean exceeds one. The preceding
classification also identifies those two points and excludes any others. -/
theorem branching_two_fixed_points_iff
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (X : Label → Ω → ℕ) (hm : ∀ v, Measurable (X v))
    (hi : iIndepFun X μ) (hlaw : ∀ v, μ.map (X v) = ν)
    (hne : ν.real {1} ≠ 1) :
    (∃ s t : ℝ, s ≠ t ∧ s ∈ Icc 0 1 ∧ t ∈ Icc 0 1 ∧
      pgf (fun k => ν.real {k}) s = s ∧ pgf (fun k => ν.real {k}) t = t) ↔
      1 < offspring_mean ν := by
  let q := μ.real (⋃ n, branching_empty_event X n)
  let F := {s : ℝ | s ∈ Icc 0 1 ∧ pgf (fun k => ν.real {k}) s = s}
  have hc := branching_pgf_fixed_point_classification μ ν X hm hi hlaw hne
  change (offspring_mean ν ≤ 1 → q = 1 ∧ F = {1}) ∧
    (1 < offspring_mean ν → q < 1 ∧ F = {q,1}) at hc
  constructor
  · rintro ⟨s,t,hne',hs,ht,hfs,hft⟩
    by_contra! hmean
    have hsF : s ∈ F := ⟨hs,hfs⟩
    have htF : t ∈ F := ⟨ht,hft⟩
    rw [(hc.1 hmean).2] at hsF htF
    exact hne' ((mem_singleton_iff.mp hsF).trans (mem_singleton_iff.mp htF).symm)
  · intro hmean
    obtain ⟨hq,hF⟩ := hc.2 hmean
    have h1F : (1 : ℝ) ∈ F := by rw [hF]; simp
    have hqF : q ∈ F := by rw [hF]; simp
    exact ⟨q,1,hq.ne,hqF.1,h1F.1,hqF.2,h1F.2⟩

end IndependentLabels
end MathLibrary.Probability.BranchingProcesses

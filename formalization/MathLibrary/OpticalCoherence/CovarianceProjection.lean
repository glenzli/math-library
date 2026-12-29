import MathLibrary.OpticalCoherence.CovarianceSpectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

-- The index set can be infinite. Summability makes each positive superlevel set finite.
theorem maximal_positive_outside {ι : Type*} (lam : ι → ℝ) (hs : Summable lam)
    (s : Finset ι) {j : ι} (hj : j ∉ s) (hjpos : 0 < lam j) :
    ∃ k ∉ s, 0 < lam k ∧ ∀ i ∉ s, lam i ≤ lam k := by
  have hv : ∀ᶠ i in Filter.cofinite, lam i < lam j :=
    hs.tendsto_cofinite_zero.eventually (eventually_lt_nhds hjpos)
  have hh : {i | lam j ≤ lam i}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hv
  let T := hh.toFinset.filter (fun i => i ∉ s)
  have hmem : j ∈ T := by simp [T, hj]
  obtain ⟨k,hk,hmax⟩ := T.exists_max_image lam ⟨j,hmem⟩
  have hks : k ∉ s := (Finset.mem_filter.mp hk).2
  have hkj := hmax j hmem
  refine ⟨k,hks,hjpos.trans_le hkj,?_⟩
  intro i hi
  by_cases hji : lam j ≤ lam i
  · exact hmax i (by simp [T, hi, hji])
  · exact (le_of_lt (lt_of_not_ge hji)).trans hkj

/-- Math Workspace anchor: h-4db286e725cc060f。真实可和正谱的最大有限集合存在。 -/
theorem leading_positive_set {ι : Type*} (lam : ι → ℝ) (hn : ∀ i, 0 ≤ lam i)
    (hs : Summable lam) (m : ℕ) :
    ∃ s : Finset ι, s.card ≤ m ∧ (∀ i ∈ s, 0 < lam i) ∧
      (∀ i ∈ s, ∀ j ∉ s, lam j ≤ lam i) ∧
      (s.card < m → ∀ j ∉ s, lam j = 0) := by
  induction m with
  | zero => exact ⟨∅,by simp,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨s,hcard,hpos,hle,hfull⟩ := ih
    by_cases he : ∃ j ∉ s, 0 < lam j
    · obtain ⟨j,hj,hjp⟩ := he
      have hcardeq : s.card = m := by
        by_contra! hh
        have hc : s.card < m := lt_of_le_of_ne hcard hh
        linarith [hfull hc j hj]
      obtain ⟨k,hk,hkp,hm⟩ := maximal_positive_outside lam hs s hj hjp
      refine ⟨insert k s,by simp [hk,hcardeq],?_,?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact hkp
        · exact hpos i hi
      · intro i hi z hz
        have hzs : z ∉ s := fun hh => hz (Finset.mem_insert_of_mem hh)
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact hm z hzs
        · exact hle i hi z hzs
      · simp [hk,hcardeq]
    · refine ⟨s,hcard.trans (Nat.le_succ m),hpos,hle,?_⟩
      intro _ j hj
      exact le_antisymm (le_of_not_gt fun hp => he ⟨j,hj,hp⟩) (hn j)

/-- Math Workspace anchor: h-4db286e725cc060f。任意无限可和投影权重的谱和上界。 -/
theorem leading_weight_bound {ι : Type*} (lam a : ι → ℝ) (hn : ∀ i, 0 ≤ lam i)
    (hs : Summable lam) (ha : Summable a) (ha01 : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (m : ℕ) (hma : (∑' i, a i) ≤ (m : ℝ))
    (s : Finset ι) (hcard : s.card ≤ m) (hpos : ∀ i ∈ s, 0 < lam i)
    (hle : ∀ i ∈ s, ∀ j ∉ s, lam j ≤ lam i)
    (hfull : s.card < m → ∀ j ∉ s, lam j = 0) :
    Summable (fun i => lam i * a i) ∧ (∑' i, lam i * a i) ≤ ∑ i ∈ s, lam i := by
  have hsa : Summable (fun i => lam i * a i) :=
    hs.of_nonneg_of_le (fun i => mul_nonneg (hn i) (ha01 i).1)
      (fun i => mul_le_of_le_one_right (hn i) (ha01 i).2)
  refine ⟨hsa,?_⟩
  by_cases hm : m = 0
  · subst m
    have haz : ∀ i, a i = 0 := fun i =>
      le_antisymm (by simpa using (ha.le_tsum i fun j _ => (ha01 j).1).trans hma) (ha01 i).1
    simp [haz, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
  · let Is (i : ι) : ℝ := if i ∈ s then 1 else 0
    let Ls (i : ι) : ℝ := if i ∈ s then lam i else 0
    have hIs : Summable Is := summable_of_ne_finset_zero (s:=s) fun i hi => by simp [Is,hi]
    have hLs : Summable Ls := summable_of_ne_finset_zero (s:=s) fun i hi => by simp [Ls,hi]
    have hIsum : (∑' i, Is i) = s.card := by rw [tsum_eq_sum (s:=s) (fun i hi => by simp [Is,hi])]; simp [Is]
    have hLsum : (∑' i, Ls i) = ∑ i ∈ s, lam i := by
      rw [tsum_eq_sum (s:=s) (fun i hi => by simp [Ls,hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [Ls,hi]
    have ht : ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ s, t ≤ lam i) ∧
        (∀ i ∉ s, lam i ≤ t) ∧ t * ((m:ℝ) - s.card) = 0 := by
      by_cases hc : s.card = m
      · have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨k,hk,hmin⟩ := s.exists_min_image lam hne
        exact ⟨lam k,(hpos k hk).le,hmin,hle k hk,by simp [hc]⟩
      · exact ⟨0,le_rfl,fun i _ => hn i,fun i hi => by
          rw [hfull (lt_of_le_of_ne hcard hc) i hi],by simp⟩
    obtain ⟨t,ht,hinside,houtside,hzero⟩ := ht
    have hp (i : ι) : lam i * a i ≤ Ls i + t * (a i - Is i) := by
      by_cases hi : i ∈ s
      · simp only [Ls,Is,if_pos hi]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hinside i hi)) (sub_nonneg.mpr (ha01 i).2)]
      · simp only [Ls,Is,if_neg hi,zero_add,sub_zero]
        exact mul_le_mul_of_nonneg_right (houtside i hi) (ha01 i).1
    calc
      _ ≤ (∑' i, (Ls i + t * (a i - Is i))) :=
        hsa.tsum_le_tsum hp (hLs.add ((ha.sub hIs).mul_left t))
      _ = (∑ i ∈ s, lam i) + t * ((∑' i, a i) - s.card) := by
        rw [hLs.tsum_add ((ha.sub hIs).mul_left t), hLsum,
          (ha.sub hIs).tsum_mul_left t, ha.tsum_sub hIs, hIsum]
      _ ≤ _ := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hma)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem eigen_quadratic_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H)
    (K : H →L[ℂ] H) (lam : ι → ℝ) (he : ∀ i, K (b i) = (lam i : ℂ) • b i) (x : H) :
    HasSum (fun i => lam i * ‖inner ℂ (b i) x‖ ^ 2) (inner ℂ x (K x)).re := by
  have hh := ((b.hasSum_repr x).mapL K).mapL (innerSL ℂ x)
  have hr := hh.mapL Complex.reCLM
  apply hr.congr_fun
  intro i
  simp only [Complex.reCLM_apply, innerSL_apply_apply, map_smul, he, HilbertBasis.repr_apply_apply]
  change _ = (inner ℂ (b i) x * ((lam i : ℂ) * inner ℂ x (b i))).re
  rw [← inner_conj_symm x (b i)]
  have ht : inner ℂ (b i) x * ((lam i : ℂ) * conj (inner ℂ (b i) x)) =
      (lam i : ℂ) * (inner ℂ (b i) x * conj (inner ℂ (b i) x)) := by ring
  rw [ht,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

omit [CompleteSpace H] in
theorem projection_basis_coeff {ι : Type*} [Fintype ι] (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (d : OrthonormalBasis ι ℂ S) (j : ι) (x : H) :
    inner ℂ (d j) (S.orthogonalProjection x) = inner ℂ ((d j : S) : H) x := by
  rw [Submodule.coe_inner]
  change inner ℂ ((d j : S) : H) (S.starProjection x) = _
  rw [← S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr (d j).2]

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-4db286e725cc060f。任意有限维子空间的真实投影权重。 -/
theorem projection_energy_weights {ι : Type*} (b : HilbertBasis ι ℂ H)
    (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    (∀ i, 0 ≤ ‖S.starProjection (b i)‖ ^ 2 ∧ ‖S.starProjection (b i)‖ ^ 2 ≤ 1) ∧
      HasSum (fun i => ‖S.starProjection (b i)‖ ^ 2) (Module.finrank ℂ S : ℝ) := by
  let d := stdOrthonormalBasis ℂ S
  have hd (i : ι) : ‖S.starProjection (b i)‖ ^ 2 =
      ∑ j, ‖inner ℂ (b i) ((d j : S) : H)‖ ^ 2 := by
    change ‖S.orthogonalProjection (b i)‖ ^ 2 = _
    rw [← d.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [projection_basis_coeff S d j, norm_inner_symm]
  refine ⟨fun i => ⟨sq_nonneg _,?_⟩,?_⟩
  · have h := S.norm_starProjection_apply_le (b i)
    rw [b.orthonormal.1] at h
    nlinarith [norm_nonneg (S.starProjection (b i))]
  · have hh (j : Fin (Module.finrank ℂ S)) :
        HasSum (fun i => ‖inner ℂ (b i) ((d j : S) : H)‖ ^ 2) (1 : ℝ) := by
      have h := hilbert_parseval_hasSum b ((d j : S) : H)
      change HasSum _ (‖d j‖ ^ 2) at h
      simpa [d.orthonormal.1] using h
    have hsum := hasSum_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hh j)
    simpa [← hd] using hsum

/-- Math Workspace anchor: h-4db286e725cc060f。实际平均投影能量的可和谱表示。 -/
theorem projected_energy_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : Ω → H} (hA : MemLp A 2 μ) (lam : ι → ℝ)
    (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i)
    (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    HasSum (fun i => lam i * ‖S.starProjection (b i)‖ ^ 2)
      (meanEnergy μ (fun t => S.starProjection (A t))) := by
  let d := stdOrthonormalBasis ℂ S
  have hg (j : Fin (Module.finrank ℂ S)) :
      HasSum (fun i => lam i * ‖inner ℂ (b i) ((d j : S) : H)‖ ^ 2)
        (∫ t, ‖inner ℂ ((d j : S) : H) (A t)‖ ^ 2 ∂μ) := by
    have hh := eigen_quadratic_hasSum b (covariance μ A) lam he ((d j : S) : H)
    rw [(covariance_quadratic hA ((d j : S) : H)).2] at hh
    simpa only [Complex.ofReal_re] using hh
  have hd (i : ι) : ‖S.starProjection (b i)‖ ^ 2 =
      ∑ j, ‖inner ℂ (b i) ((d j : S) : H)‖ ^ 2 := by
    change ‖S.orthogonalProjection (b i)‖ ^ 2 = _
    rw [← d.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [projection_basis_coeff S d j, norm_inner_symm]
  have hsum := hasSum_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hg j)
  have hstep : (∑ j : Fin (Module.finrank ℂ S),
      ∫ t, ‖inner ℂ ((d j : S) : H) (A t)‖ ^ 2 ∂μ) =
      meanEnergy μ (fun t => S.starProjection (A t)) := by
    rw [← integral_finset_sum Finset.univ (fun j _ =>
      (covariance_quadratic hA ((d j : S) : H)).1)]
    unfold meanEnergy
    apply integral_congr_ae
    filter_upwards with t
    change (∑ j, ‖inner ℂ ((d j : S) : H) (A t)‖ ^ 2) = ‖S.orthogonalProjection (A t)‖ ^ 2
    rw [← d.sum_sq_norm_inner_right]
    exact Finset.sum_congr rfl (fun j _ => by rw [projection_basis_coeff S d j])
  have hpoint (i : ι) :
      (∑ j : Fin (Module.finrank ℂ S), lam i * ‖inner ℂ (b i) ((d j : S) : H)‖ ^ 2) =
        lam i * ‖S.starProjection (b i)‖ ^ 2 := by rw [← Finset.mul_sum, ← hd]
  simpa only [hpoint,hstep] using hsum

omit [CompleteSpace H] in
def selectedSubspace {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun i : s => b i)

instance selectedSubspace_finite {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    FiniteDimensional ℂ (selectedSubspace b s) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i : s => b i)

omit [CompleteSpace H] in
theorem selectedSubspace_finrank {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    Module.finrank ℂ (selectedSubspace b s) = s.card := by
  have h := (b.orthonormal.comp (fun i : s => (i : ι)) Subtype.val_injective).linearIndependent
  unfold selectedSubspace
  exact (finrank_span_eq_card h).trans (by simp)

omit [CompleteSpace H] in
theorem selectedSubspace_projection {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) (i : ι) :
    ‖(selectedSubspace b s).starProjection (b i)‖ ^ 2 = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [if_pos hi, (selectedSubspace b s).starProjection_eq_self_iff.mpr
      (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩), b.orthonormal.1]
    norm_num
  · rw [if_neg hi]
    have hz : (selectedSubspace b s).starProjection (b i) = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff (selectedSubspace b s)).mpr
      rw [Submodule.mem_orthogonal']
      intro w hw
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal)]
      have hj : i ≠ (j : ι) := fun he => hi (he ▸ j.2)
      simp [hj]
    simp [hz]

omit [CompleteSpace H] in
theorem meanEnergy_residual {A : Ω → H} (hA : MemLp A 2 μ)
    (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    meanEnergy μ (fun t => A t - S.starProjection (A t)) =
      meanEnergy μ A - meanEnergy μ (fun t => S.starProjection (A t)) := by
  have hp := transformed_field_memLp hA S.starProjection
  unfold meanEnergy
  rw [← integral_sub (meanEnergy_integrable hA) (meanEnergy_integrable hp)]
  apply integral_congr_ae
  filter_upwards with t
  have h := S.norm_sq_eq_add_norm_sq_starProjection (A t)
  rw [S.starProjection_orthogonal] at h
  change ‖A t‖ ^ 2 = ‖S.starProjection (A t)‖ ^ 2 + ‖A t - S.starProjection (A t)‖ ^ 2 at h
  linarith

/-- Math Workspace anchor: h-4db286e725cc060f。实际任意谱基上最优残差界及取到。 -/
theorem optimal_projection_eigenbasis {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ H) {A : Ω → H} (hA : MemLp A 2 μ)
    (lam : ι → ℝ) (he : ∀ i, covariance μ A (b i) = (lam i : ℂ) • b i)
    (m : ℕ) :
    ∃ s : Finset ι, s.card ≤ m ∧ (∀ i ∈ s, 0 < lam i) ∧
      (∀ i ∈ s, ∀ j ∉ s, lam j ≤ lam i) ∧
      (s.card < m → ∀ j ∉ s, lam j = 0) ∧
      Module.finrank ℂ (selectedSubspace b s) = s.card ∧
      (meanEnergy μ (fun t => A t - (selectedSubspace b s).starProjection (A t)) =
        ∑' j : {i // i ∉ s}, lam j) ∧
      (∀ (S : Submodule ℂ H) [FiniteDimensional ℂ S], Module.finrank ℂ S ≤ m →
        (∑' j : {i // i ∉ s}, lam j) ≤
          meanEnergy μ (fun t => A t - S.starProjection (A t))) := by
  obtain ⟨hn,hs,htrace⟩ := covariance_eigen_trace b hA lam he
  obtain ⟨s,hcard,hpos,hle,hfull⟩ := leading_positive_set lam hn hs m
  have hsum := hs.sum_add_tsum_subtype_compl s
  rw [htrace] at hsum
  refine ⟨s,hcard,hpos,hle,hfull,selectedSubspace_finrank b s,?_,?_⟩
  · have hproj := projected_energy_hasSum b hA lam he (selectedSubspace b s)
    simp_rw [selectedSubspace_projection] at hproj
    have hsum' : (∑' i, lam i * (if i ∈ s then 1 else 0)) = ∑ i ∈ s, lam i := by
      rw [tsum_eq_sum (s:=s) (fun i hi => by simp [hi])]
      exact Finset.sum_congr rfl (fun i hi => by simp [hi])
    rw [meanEnergy_residual hA, ← hproj.tsum_eq, hsum']
    linarith
  · intro S _ hS
    obtain ⟨ha01, ha⟩ := projection_energy_weights b S
    have hma : (∑' i, ‖S.starProjection (b i)‖ ^ 2) ≤ (m:ℝ) := by
      rw [ha.tsum_eq]
      exact_mod_cast hS
    have hb := (leading_weight_bound lam (fun i => ‖S.starProjection (b i)‖ ^ 2)
      hn hs ha.summable ha01 m hma s hcard hpos hle hfull).2
    rw [(projected_energy_hasSum b hA lam he S).tsum_eq] at hb
    rw [meanEnergy_residual hA]
    linarith

/-- Math Workspace anchor: h-4db286e725cc060f。由实际谱定理构造最优有限维子空间。 -/
theorem finite_mode_optimal_residual [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace H]
    {A : Ω → H} (hA : MemLp A 2 μ) (m : ℕ) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (s : Finset ι),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) ∧
      Summable lam ∧ (∑' i, lam i) = meanEnergy μ A ∧
      s.card ≤ m ∧ (∀ i ∈ s, 0 < lam i) ∧
      (∀ i ∈ s, ∀ j ∉ s, lam j ≤ lam i) ∧
      (s.card < m → ∀ j ∉ s, lam j = 0) ∧
      Module.finrank ℂ (selectedSubspace b s) = s.card ∧
      meanEnergy μ (fun t => A t - (selectedSubspace b s).starProjection (A t)) =
        (∑' j : {i // i ∉ s}, lam j) ∧
      (∀ (S : Submodule ℂ H) [FiniteDimensional ℂ S], Module.finrank ℂ S ≤ m →
        (∑' j : {i // i ∉ s}, lam j) ≤
          meanEnergy μ (fun t => A t - S.starProjection (A t))) := by
  obtain ⟨ι, hcount, b, lam, hn, he⟩ := covariance_complete_eigenbasis hA
  letI := hcount
  obtain ⟨_, hs, htrace⟩ := covariance_eigen_trace b hA lam he
  obtain ⟨s, hcard, hpos, hle, hfull, hdim, hatt, hopt⟩ :=
    optimal_projection_eigenbasis b hA lam he m
  exact ⟨ι, hcount, b, lam, s, hn, he, hs, htrace, hcard, hpos, hle, hfull, hdim, hatt, hopt⟩


section ContinuousSource
universe w
variable {X : Type w} [MeasurableSpace X] {ν : Measure X} [SFinite ν] [IsSeparable ν]
variable [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-4db286e725cc060f。原连续随机场的真实最优模态投影及谱尾残差。 -/
theorem continuous_mode_optimal_residual {F : Ω × X → ℂ} (hFm : Measurable F)
    (hF : MemLp F 2 (μ.prod ν)) (m : ℕ) :
    let A := sectionField ν F
    ∃ (ι : Type w) (_ : Countable ι) (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (lam : ι → ℝ)
      (s : Finset ι), (∀ i, 0 ≤ lam i) ∧ (∀ i, covariance μ A (b i) = (lam i : ℂ) • b i) ∧
      Summable lam ∧ (∑' i, lam i) = (∫ x, pointIntensity μ F x ∂ν) ∧
      s.card ≤ m ∧ (∀ i ∈ s, 0 < lam i) ∧ (∀ i ∈ s, ∀ j ∉ s, lam j ≤ lam i) ∧
      (s.card < m → ∀ j ∉ s, lam j = 0) ∧ Module.finrank ℂ (selectedSubspace b s) = s.card ∧
      meanEnergy μ (fun t => A t - (selectedSubspace b s).starProjection (A t)) =
        (∑' j : {i // i ∉ s}, lam j) ∧
      (∀ (S : Submodule ℂ (Lp ℂ 2 ν)) [FiniteDimensional ℂ S], Module.finrank ℂ S ≤ m →
        (∑' j : {i // i ∉ s}, lam j) ≤ meanEnergy μ (fun t => A t - S.starProjection (A t))) := by
  dsimp only
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Lp ℂ 2 ν) := inferInstance
  obtain ⟨ι, hcount, b, lam, s, hn, he, hs, htrace, hcard, hpos, hle, hfull, hdim, hatt, hopt⟩ :=
    finite_mode_optimal_residual (sectionField_memLp_rep hFm hF).1 m
  exact ⟨ι, hcount, b, lam, s, hn, he, hs, htrace.trans (sectionField_meanEnergy hF),
    hcard, hpos, hle, hfull, hdim, hatt, hopt⟩

end ContinuousSource
end MathLibrary.OpticalCoherence

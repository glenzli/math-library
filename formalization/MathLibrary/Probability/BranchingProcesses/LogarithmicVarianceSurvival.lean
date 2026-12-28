import MathLibrary.Probability.BranchingProcesses.RegularVariationSurvivalClock
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.NumberTheory.Harmonic.Bounds

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

private theorem log_tail_pseries_summable (p : ℕ) (hp : 1<p) (N : ℕ) :
    Summable (fun j : ℕ=>(((j+N:ℕ):ℝ)^p)⁻¹) := by
  exact (summable_nat_add_iff N).mpr (Real.summable_nat_pow_inv.mpr hp)

private theorem log_tail_inv_sq_bound (N : ℕ) (hN : 0<N) :
    (∑' j : ℕ,(((j+N+1:ℕ):ℝ)^2)⁻¹) ≤ (N:ℝ)⁻¹ := by
  have hS : Summable (fun j : ℕ=>(((j+N+1:ℕ):ℝ)^2)⁻¹) := by
    simpa [Nat.add_assoc] using log_tail_pseries_summable 2 (by norm_num) (N+1)
  have htel (k : ℕ) :
      (∑ j∈Finset.range k,(((j+N+1:ℕ):ℝ)^2)⁻¹)≤(N:ℝ)⁻¹-((k+N:ℕ):ℝ)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hp : 0<((k+N:ℕ):ℝ) := by exact_mod_cast (show 0<k+N by omega)
      have hstep : (((k+N+1:ℕ):ℝ)^2)⁻¹≤((k+N:ℕ):ℝ)⁻¹-((k+N+1:ℕ):ℝ)⁻¹ := by
        push_cast
        have hpos : 0<(k:ℝ)+(N:ℝ) := by simpa using hp
        have hpos1 : 0<(k:ℝ)+(N:ℝ)+1 := by linarith
        field_simp [hpos.ne',hpos1.ne']
        nlinarith
      have hcast : (↑(k+1+N) : ℝ)=↑(k+N+1) := by congr 1; omega
      rw [hcast]
      linarith
  apply le_of_tendsto hS.hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun k=>(htel k).trans (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _)))

noncomputable def log_tail_A : ℝ :=
  ∑' j : ℕ,(((j+2:ℕ):ℝ)^2)⁻¹

noncomputable def log_tail_B : ℝ :=
  ∑' j : ℕ,(((j+2:ℕ):ℝ)^3)⁻¹

theorem log_tail_sums_bounds : 0≤ log_tail_B ∧ log_tail_B≤ log_tail_A ∧ log_tail_A≤1 := by
  refine ⟨tsum_nonneg fun _=>by positivity,?_,?_⟩
  · exact Summable.tsum_le_tsum (fun j=>by
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      have h : (1:ℝ)≤(j+2:ℕ) := by exact_mod_cast (show 1≤j+2 by omega)
      exact pow_le_pow_right₀ h (by norm_num))
      (log_tail_pseries_summable 3 (by norm_num) 2) (log_tail_pseries_summable 2 (by norm_num) 2)
  · simpa [log_tail_A,show ∀ j : ℕ,j+1+1=j+2 by omega] using log_tail_inv_sq_bound 1 (by norm_num)

noncomputable def log_tail_mass (C : ℝ) : ℕ→ℝ
  | 0 => C*(log_tail_A-log_tail_B)
  | 1 => 1-C*log_tail_A
  | k+2 => C/((k+2:ℕ):ℝ)^3

theorem log_tail_mass_nonneg {C : ℝ} (hC : 0<C) (hC1 : C≤1) (k : ℕ) :
    0≤ log_tail_mass C k := by
  obtain ⟨hB,hBA,hA⟩ := log_tail_sums_bounds
  rcases k with _|_|k
  · exact mul_nonneg hC.le (sub_nonneg.mpr hBA)
  · change 0≤1-C*log_tail_A
    have h := mul_le_mul hC1 hA (hB.trans hBA) zero_le_one
    linarith
  · exact div_nonneg hC.le (by positivity)

theorem log_tail_mass_hasSum (C : ℝ) : HasSum (log_tail_mass C) 1 := by
  have h := (log_tail_pseries_summable 3 (by norm_num) 2).hasSum.mul_left C
  change HasSum (fun j : ℕ=>C*(((j+2:ℕ):ℝ)^3)⁻¹) (C*log_tail_B) at h
  have ht : HasSum (fun j : ℕ=>log_tail_mass C (j+2)) (C*log_tail_B) := by
    exact h
  have hh := (hasSum_nat_add_iff 2).mp ht
  convert hh using 1
  norm_num [Finset.sum_range_succ,log_tail_mass]
  ring

theorem log_tail_mean_hasSum (C : ℝ) : HasSum (fun k : ℕ=>log_tail_mass C k*(k:ℝ)) 1 := by
  have h := (log_tail_pseries_summable 2 (by norm_num) 2).hasSum.mul_left C
  change HasSum (fun j : ℕ=>C*(((j+2:ℕ):ℝ)^2)⁻¹) (C*log_tail_A) at h
  have ht : HasSum (fun j : ℕ=>log_tail_mass C (j+2)*((j+2:ℕ):ℝ)) (C*log_tail_A) := by
    have he : (fun j : ℕ=>log_tail_mass C (j+2)*((j+2:ℕ):ℝ))=
        (fun j : ℕ=>C*(((j+2:ℕ):ℝ)^2)⁻¹) := by
      funext j
      simp only [log_tail_mass]
      have hj : (((j+2:ℕ):ℝ))≠0 := by positivity
      field_simp [hj]
    rw [he]
    exact h
  have hh := (hasSum_nat_add_iff (f:=fun k : ℕ=>log_tail_mass C k*(k:ℝ)) 2).mp ht
  have he : C*log_tail_A+(∑ i∈Finset.range 2,log_tail_mass C i*(i:ℝ))=1 := by
    norm_num [Finset.sum_range_succ,log_tail_mass]
  rw [he] at hh
  exact hh

noncomputable def log_tail_offspring (C : ℝ) (hC : 0<C) (hC1 : C≤1) : PMF ℕ :=
  ⟨fun k=>ENNReal.ofReal (log_tail_mass C k),by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (log_tail_mass_nonneg hC hC1)
      (log_tail_mass_hasSum C).summable,(log_tail_mass_hasSum C).tsum_eq,ENNReal.ofReal_one]⟩

theorem log_tail_offspring_mass (C : ℝ) (hC : 0<C) (hC1 : C≤1) (k : ℕ) :
    (log_tail_offspring C hC hC1).toMeasure.real {k}=log_tail_mass C k := by
  rw [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (log_tail_mass_nonneg hC hC1 k)

theorem log_tail_offspring_critical_mean (C : ℝ) (hC : 0<C) (hC1 : C≤1) :
    offspring_mean (log_tail_offspring C hC hC1).toMeasure=1 := by
  unfold offspring_mean
  have he (k : ℕ) : (k:ℝ≥0∞)*(log_tail_offspring C hC hC1).toMeasure {k}=
      ENNReal.ofReal (log_tail_mass C k*(k:ℝ)) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),log_tail_offspring]
    change (k:ℝ≥0∞)*ENNReal.ofReal (log_tail_mass C k)=_
    rw [ENNReal.ofReal_mul (log_tail_mass_nonneg hC hC1 k),ENNReal.ofReal_natCast,mul_comm]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k=>mul_nonneg (log_tail_mass_nonneg hC hC1 k) (Nat.cast_nonneg _))
    (log_tail_mean_hasSum C).summable,(log_tail_mean_hasSum C).tsum_eq,ENNReal.ofReal_one]

theorem log_tail_offspring_nondegenerate (C : ℝ) (hC : 0<C) (hC1 : C≤1) :
    (log_tail_offspring C hC hC1).toMeasure.real {1}≠1 := by
  have hA : 0< log_tail_A := by
    unfold log_tail_A
    refine lt_of_lt_of_le (show 0<(((0+2:ℕ):ℝ)^2)⁻¹ by norm_num) ?_
    exact (log_tail_pseries_summable 2 (by norm_num) 2).le_tsum 0 (fun _ _=>by positivity)
  rw [log_tail_offspring_mass,log_tail_mass]
  have h := mul_pos hC hA
  linarith

theorem log_tail_offspring_second_moment_infinite (C : ℝ) (hC : 0<C) (hC1 : C≤1) :
    offspring_second_moment (log_tail_offspring C hC hC1).toMeasure=⊤ := by
  let ν := (log_tail_offspring C hC hC1).toMeasure
  by_contra hfinite
  unfold offspring_second_moment at hfinite
  have h := ENNReal.summable_toReal hfinite
  have ht : Summable (fun k : ℕ=>C*((k+2:ℕ):ℝ)⁻¹) := by
    have htail := (summable_nat_add_iff 2).mpr h
    convert htail using 1
    funext k
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,
      show (ν {k+2}).toReal=log_tail_mass C (k+2) from log_tail_offspring_mass C hC hC1 _]
    simp only [log_tail_mass]
    field_simp
  have hharm : Summable (fun k : ℕ=>((k+2:ℕ):ℝ)⁻¹) := by
    have hh := ht.mul_left C⁻¹
    convert hh using 1
    funext k
    rw [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp hharm)


/-- Every k-child defect is the actual finite PGF polynomial. -/
noncomputable def log_tail_single_defect (u : ℝ) (k : ℕ) : ℝ :=
  (1-u)^k-1+(k:ℝ)*u

noncomputable def log_tail_defect_term (C u : ℝ) (j : ℕ) : ℝ :=
  C/((j+2:ℕ):ℝ)^3*log_tail_single_defect u (j+2)

theorem log_tail_defect_hasSum (C : ℝ) (hC : 0<C) (hC1 : C≤1)
    {u : ℝ} (hu : u∈Set.Icc 0 1) :
    HasSum (log_tail_defect_term C u)
      (branching_regular_defect (log_tail_offspring C hC hC1).toMeasure u) := by
  let ν := (log_tail_offspring C hC hC1).toMeasure
  let p := log_tail_mass C
  have hs : 1-u∈Set.Icc 0 1 := ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩
  have hpg := (pgf_summable (log_tail_mass_nonneg hC hC1) (log_tail_mass_hasSum C).summable hs).hasSum
  change HasSum (fun k=>p k*(1-u)^k) (pgf p (1-u)) at hpg
  have h := (hpg.sub (log_tail_mass_hasSum C)).add ((log_tail_mean_hasSum C).mul_right u)
  have he : (fun k : ℕ=>p k*(1-u)^k-p k+(p k*(k:ℝ))*u)=
      (fun k : ℕ=>p k*log_tail_single_defect u k) := by
    funext k
    unfold log_tail_single_defect
    ring
  rw [he] at h
  simp only [one_mul] at h
  have hnorm : branching_regular_defect ν u=pgf p (1-u)-1+u := by
    rw [branching_regular_defect_eq ν hu]
    simp only [ν,p,log_tail_offspring_mass]
  have hfinite : (∑ k∈Finset.range 2,p k*log_tail_single_defect u k)=0 := by
    norm_num [Finset.sum_range_succ,log_tail_single_defect]
  rw [← hnorm,← add_zero (branching_regular_defect ν u),← hfinite] at h
  have htail := (hasSum_nat_add_iff (f:=fun k : ℕ=>p k*log_tail_single_defect u k) 2).mpr h
  exact htail

private theorem log_tail_single_defect_bounds {u : ℝ} (hu : u∈Set.Icc 0 1) (k : ℕ) :
    0≤ log_tail_single_defect u k ∧ log_tail_single_defect u k≤(k:ℝ)*u ∧
    (k:ℝ)*((k:ℝ)-1)/2*u^2-(k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2)/6*u^3≤ log_tail_single_defect u k ∧
    log_tail_single_defect u k≤(k:ℝ)*((k:ℝ)-1)/2*u^2 := by
  have hs : 1-u∈Set.Icc 0 1 := ⟨sub_nonneg.mpr hu.2,by linarith [hu.1]⟩
  have h := third_count_remainder_identity (1-u) k
  have hb := third_count_remainder_bounds hs k
  have h2 := second_count_remainder_identity (1-u) k
  have hb2 := second_count_remainder_bounds hs k
  have he : 1-(1-u)=u := by ring
  rw [he] at h h2
  have hdiff : log_tail_single_defect u k=
      (k:ℝ)*((k:ℝ)-1)/2*u^2-third_count_remainder (1-u) k*u^3 := by
    unfold log_tail_single_defect
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · change 0≤(1-u)^k-1+(k:ℝ)*u
    rw [← h2]
    exact mul_nonneg hb2.1 (sq_nonneg _)
  · unfold log_tail_single_defect
    linarith [pow_le_one₀ hs.1 hs.2 (n:=k)]
  · rw [hdiff]
    have hh := mul_le_mul_of_nonneg_right hb.2 (pow_nonneg hu.1 3)
    linarith
  · rw [hdiff]
    exact sub_le_self _ (mul_nonneg hb.1 (pow_nonneg hu.1 3))

private theorem log_tail_defect_term_bounds {C u : ℝ} (hC : 0<C) (hu : u∈Set.Icc 0 1) (j : ℕ) :
    let k := ((j+2:ℕ):ℝ)
    0≤ log_tail_defect_term C u j ∧
    log_tail_defect_term C u j≤ C*u/k^2 ∧
    C/2*u^2*(1/k)-C/2*u^2*(1/k^2)-C/6*u^3≤ log_tail_defect_term C u j ∧
    log_tail_defect_term C u j≤ C/2*u^2*(1/k) := by
  let k := ((j+2:ℕ):ℝ)
  have hk : 2≤k := by dsimp [k]; norm_cast; omega
  have hk0 : 0<k := by linarith
  have hcoef : 0≤ C/k^3 := div_nonneg hC.le (pow_nonneg hk0.le _)
  obtain ⟨h0,h1,h2,h3⟩ := log_tail_single_defect_bounds hu (j+2)
  refine ⟨mul_nonneg hcoef h0,?_,?_,?_⟩
  · change C/k^3*log_tail_single_defect u (j+2)≤_
    calc
      _≤ C/k^3*(k*u) := mul_le_mul_of_nonneg_left h1 hcoef
      _=_ := by change _=C*u/k^2; field_simp [hk0.ne']
  · change _≤ C/k^3*log_tail_single_defect u (j+2)
    have hh := mul_le_mul_of_nonneg_left h2 hcoef
    have hkbound : k*(k-1)*(k-2)≤k^3 := by
      calc
        _≤ k*k*k := by gcongr <;> linarith
        _=_ := by ring
    have hsmall : C/k^3*(k*(k-1)*(k-2)/6*u^3)≤ C/6*u^3 := by
      convert mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkbound hcoef) (div_nonneg (pow_nonneg hu.1 3) (by norm_num : (0:ℝ)≤6)) using 1
      · ring
      · field_simp
    have he : C/k^3*(k*(k-1)/2*u^2)=C/2*u^2*(1/k)-C/2*u^2*(1/k^2) := by field_simp [hk0.ne']
    change C/k^3*(k*(k-1)/2*u^2-k*(k-1)*(k-2)/6*u^3)≤_ at hh
    rw [mul_sub,he] at hh
    linarith
  · change C/k^3*log_tail_single_defect u (j+2)≤_
    have hh := mul_le_mul_of_nonneg_left h3 hcoef
    have he : C/k^3*(k*(k-1)/2*u^2)=C/2*u^2*(1/k)-C/2*u^2*(1/k^2) := by field_simp [hk0.ne']
    change _≤ C/k^3*(k*(k-1)/2*u^2) at hh
    rw [he] at hh
    exact hh.trans (sub_le_self _ (by positivity))

private theorem log_tail_harmonic_range (N : ℕ) :
    (∑ j∈Finset.range N,1/((j+2:ℕ):ℝ))=(harmonic (N+1):ℝ)-1 := by
  induction N with
  | zero => norm_num [harmonic]
  | succ N ih =>
    change (∑ j∈Finset.range (N+1),1/((j+2:ℕ):ℝ))=(harmonic ((N+1)+1):ℝ)-1
    rw [Finset.sum_range_succ,ih,harmonic_succ (N+1),Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    rw [show N+1+1=N+2 by omega]
    ring

/-- The logarithmic PGF defect with an explicit uniform O(u²) error,
proved by truncating the exact polynomial defect at floor(1/u). -/
theorem log_tail_defect_error (C : ℝ) (hC : 0<C) (hC1 : C≤1)
    {u : ℝ} (hu : u∈Set.Ioc 0 (1/2)) :
    |branching_regular_defect (log_tail_offspring C hC hC1).toMeasure u-
      C/2*u^2*Real.log (1/u)|≤ 3*C*u^2 := by
  let ν := (log_tail_offspring C hC hC1).toMeasure
  let F := log_tail_defect_term C u
  let N := ⌊1/u⌋₊
  let m := N-1
  have hu1 : u∈Set.Icc 0 1 := ⟨hu.1.le,hu.2.trans (by norm_num)⟩
  have hNu : (N:ℝ)≤1/u := Nat.floor_le (one_div_nonneg.mpr hu.1.le)
  have hN2 : 2≤N := (Nat.le_floor_iff (one_div_nonneg.mpr hu.1.le)).mpr
    (by push_cast; exact (le_div_iff₀ hu.1).mpr (by linarith [hu.2]))
  have hN : 0<N := by omega
  have hmeq : m+1=N := by dsimp [m]; omega
  have hm : (m:ℝ)*u≤1 := by
    have mm : m≤N := Nat.sub_le _ _
    have hmN : (m:ℝ)≤(N:ℝ) := by exact_mod_cast mm
    exact (le_div_iff₀ hu.1).mp (hmN.trans hNu)
  have hNlo : 1/(2*u)≤(N:ℝ) := by
    have hfrac : 2≤1/u := by exact (le_div_iff₀ hu.1).mpr (by linarith [hu.2])
    have hfloor := Nat.lt_floor_add_one (1/u)
    change 1/u < (N:ℝ)+1 at hfloor
    have he : 1/(2*u)=(1/u)/2 := by ring
    rw [he]
    linarith
  let H := (harmonic N:ℝ)-1
  have hH : (∑ j∈Finset.range m,1/((j+2:ℕ):ℝ))=H := by
    rw [log_tail_harmonic_range, hmeq]
  obtain ⟨hHlo,hHhi⟩ : Real.log (1/u)-1≤ H ∧ H≤ Real.log (1/u) := by
    have h1 := log_le_harmonic_floor (1/u) (one_div_nonneg.mpr hu.1.le)
    have h2 := harmonic_floor_le_one_add_log (1/u) (by
      exact (le_div_iff₀ hu.1).mpr (by linarith [hu.2]))
    exact ⟨by dsimp [H,N]; linarith,by dsimp [H,N]; linarith⟩
  have hs := log_tail_defect_hasSum C hC hC1 hu1
  have hS : Summable F := hs.summable
  let T := ∑ j∈Finset.range m,F j
  let R := ∑' j : ℕ,F (j+m)
  have hTR : T+R=branching_regular_defect ν u := by
    have h := hS.sum_add_tsum_nat_add m
    change T+R=∑' j,F j at h
    rw [h,hs.tsum_eq]
  have hR0 : 0≤ R := tsum_nonneg fun j=>(log_tail_defect_term_bounds hC hu1 (j+m)).1
  have hRbound : R≤2*C*u^2 := by
    have hR1 : R≤ C*u*(N:ℝ)⁻¹ := by
      have hterm (j : ℕ) : F (j+m)≤ C*u*(((j+N+1:ℕ):ℝ)^2)⁻¹ := by
        have hh := (log_tail_defect_term_bounds hC hu1 (j+m)).2.1
        change F (j+m)≤ C*u/((j+m+2:ℕ):ℝ)^2 at hh
        have he : j+m+2=j+N+1 := by omega
        simpa [he,div_eq_mul_inv] using hh
      have hsum : Summable (fun j : ℕ=>C*u*(((j+N+1:ℕ):ℝ)^2)⁻¹) := by
        have h := log_tail_pseries_summable 2 (by norm_num) (N+1)
        simpa [Nat.add_assoc] using h.mul_left (C*u)
      have h := Summable.tsum_le_tsum hterm ((summable_nat_add_iff m).mpr hS) hsum
      rw [tsum_mul_left] at h
      exact h.trans (mul_le_mul_of_nonneg_left (log_tail_inv_sq_bound N hN) (mul_nonneg hC.le hu.1.le))
    have hNpos : 0<(N:ℝ) := by exact_mod_cast hN
    have hinv : (N:ℝ)⁻¹≤2*u := by
      rw [← one_div,div_le_iff₀ hNpos]
      have h := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hu.1)).mp hNlo
      nlinarith
    calc
      R≤ C*u*(N:ℝ)⁻¹ := hR1
      _≤ C*u*(2*u) := mul_le_mul_of_nonneg_left hinv (mul_nonneg hC.le hu.1.le)
      _=_ := by ring
  have hTupper : T≤ C/2*u^2*H := by
    unfold T
    rw [← hH,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _=>(log_tail_defect_term_bounds hC hu1 j).2.2.2
  have hA : (∑ j∈Finset.range m,1/((j+2:ℕ):ℝ)^2)≤1 := by
    have h := (log_tail_pseries_summable 2 (by norm_num) 2).sum_le_tsum (Finset.range m)
      (fun _ _=>by positivity)
    simpa [one_div,log_tail_A] using h.trans log_tail_sums_bounds.2.2
  have hTlower : C/2*u^2*H-C/2*u^2-C/6*u^2≤ T := by
    have h := Finset.sum_le_sum (s:=Finset.range m) (fun j _=>
      (log_tail_defect_term_bounds hC hu1 j).2.2.1)
    change (∑ j∈Finset.range m,(C/2*u^2*(1/((j+2:ℕ):ℝ))-
      C/2*u^2*(1/((j+2:ℕ):ℝ)^2)-C/6*u^3))≤ T at h
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      hH,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
    have h1 := mul_le_mul_of_nonneg_left hA (show 0≤ C/2*u^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hm (show 0≤ C/6*u^2 by positivity)
    nlinarith
  have hcoef : 0≤ C/2*u^2 := by positivity
  have hU := mul_le_mul_of_nonneg_left hHhi hcoef
  have hL := mul_le_mul_of_nonneg_left hHlo hcoef
  change |branching_regular_defect ν u-C/2*u^2*Real.log (1/u)|≤_
  rw [← hTR,abs_le]
  constructor <;> nlinarith


private theorem log_tail_log_recip_tendsto :
    Tendsto (fun u : ℝ=>Real.log (1/u)) (𝓝[>] 0) atTop := by
  have h := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact h.congr fun u=>by simp [Function.comp_apply,one_div,Real.log_inv]

private theorem log_tail_eventually_small (U : ℝ) (hU : 0<U) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,u∈Set.Ioc 0 U := by
  rw [← nhdsWithin_Ioc_eq_nhdsGT hU]
  exact self_mem_nhdsWithin

theorem log_tail_defect_normalized_limit (C : ℝ) (hC : 0<C) (hC1 : C≤1) :
    Tendsto (fun u=>branching_regular_defect (log_tail_offspring C hC hC1).toMeasure u/
      (u^2*Real.log (1/u))) (𝓝[>] (0:ℝ)) (𝓝 (C/2)) := by
  let r := branching_regular_defect (log_tail_offspring C hC hC1).toMeasure
  let f := fun u=>r u/(u^2*Real.log (1/u))
  have hlimit : Tendsto (fun u : ℝ=>3*C/Real.log (1/u)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_tail_log_recip_tendsto
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ),|f u-C/2|≤3*C/Real.log (1/u) := by
    filter_upwards [log_tail_eventually_small (1/2) (by norm_num),
      log_tail_log_recip_tendsto.eventually (eventually_gt_atTop (0:ℝ))] with u hu hlog
    have h := log_tail_defect_error C hC hC1 hu
    have hu2 : 0<u^2 := pow_pos hu.1 _
    have hp : 0<u^2*Real.log (1/u) := mul_pos hu2 hlog
    have hE : f u-C/2=(r u-C/2*u^2*Real.log (1/u))/(u^2*Real.log (1/u)) := by
      unfold f
      field_simp [hu.1.ne',hlog.ne']
    rw [hE,abs_div,abs_of_pos hp]
    have hstep : |r u-C/2*u^2*Real.log (1/u)|/(u^2*Real.log (1/u))≤
        (3*C*u^2)/(u^2*Real.log (1/u)) :=
      div_le_div_of_nonneg_right h hp.le
    refine hstep.trans_eq ?_
    field_simp [hlog.ne',hu.1.ne']
  have h0 : Tendsto (fun u=>|f u-C/2|) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
      (Eventually.of_forall fun _=>abs_nonneg _) he
  change Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (C/2))
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using h0)

private theorem log_tail_scale_nhds {a : ℝ} (ha : 0<a) :
    Tendsto (fun u : ℝ=>a*u) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (fun u : ℝ=>u) (𝓝[>] 0) (𝓝 0)).const_mul a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact mul_pos ha hu

private theorem log_tail_log_ratio {a : ℝ} (ha : 0<a) :
    Tendsto (fun u : ℝ=>Real.log (1/(a*u))/Real.log (1/u)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun u : ℝ=>Real.log (1/a)/Real.log (1/u)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_tail_log_recip_tendsto
  have hh := h.const_add 1
  simp only [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),
    log_tail_log_recip_tendsto.eventually (eventually_gt_atTop (0:ℝ))] with u hu hlog
  have hu0 : 0<u := hu
  rw [show 1/(a*u)=(1/a)*(1/u) by field_simp,Real.log_mul (one_div_ne_zero ha.ne') (one_div_ne_zero hu0.ne')]
  field_simp [hlog.ne']
  ring

theorem log_tail_defect_regular_variation (C : ℝ) (hC : 0<C) (hC1 : C≤1) :
    RegularVariationAtZero (branching_regular_defect (log_tail_offspring C hC hC1).toMeasure) (1+1) := by
  let r := branching_regular_defect (log_tail_offspring C hC hC1).toMeasure
  let f := fun u=>r u/(u^2*Real.log (1/u))
  have hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (C/2)) :=
    log_tail_defect_normalized_limit C hC hC1
  intro a ha
  have haF := (hf.comp (log_tail_scale_nhds ha)).div hf (div_ne_zero hC.ne' two_ne_zero)
  rw [div_self (div_ne_zero hC.ne' two_ne_zero)] at haF
  have h := (haF.const_mul (a^2)).mul (log_tail_log_ratio ha)
  simp only [mul_one] at h
  rw [show (1+1:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  refine h.congr' ?_
  have hgood : ∀ᶠ u : ℝ in 𝓝[>] 0, u∈Set.Ioc 0 1 ∧
      Real.log (1/u)>0 ∧ Real.log (1/(a*u))>0 :=
    (show ∀ᶠ u in 𝓝[>] (0:ℝ),u∈Set.Ioc 0 1 from log_tail_eventually_small 1 zero_lt_one).and
      ((log_tail_log_recip_tendsto.eventually (eventually_gt_atTop (0:ℝ))).and
        ((log_tail_log_recip_tendsto.comp (log_tail_scale_nhds ha)).eventually (eventually_gt_atTop (0:ℝ))))
  filter_upwards [hgood] with u hu
  have hr : 0< r u := branching_regular_defect_pos _
    (log_tail_offspring_critical_mean C hC hC1) (log_tail_offspring_nondegenerate C hC hC1) hu.1
  have hu0 : 0<u := hu.1.1
  let l := Real.log (1/u)
  let L := Real.log (1/(a*u))
  let R0 := r u
  let R1 := r (a*u)
  have hl : l≠0 := hu.2.1.ne'
  have hL : L≠0 := hu.2.2.ne'
  have hR : R0≠0 := hr.ne'
  change a^2*((R1/((a*u)^2*L))/(R0/(u^2*l)))*(L/l)=R1/R0
  field_simp [ha.ne',hu0.ne',hl,hL,hR]

theorem log_tail_survival_log_normalized (C : ℝ) (hC : 0<C) (hC1 : C≤1) :
    Tendsto (fun n : ℕ=>(n:ℝ)*branching_regular_q (log_tail_offspring C hC hC1).toMeasure n*
      Real.log (1/branching_regular_q (log_tail_offspring C hC hC1).toMeasure n))
      atTop (𝓝 (2/C)) := by
  let ν := (log_tail_offspring C hC hC1).toMeasure
  let r := branching_regular_defect ν
  let q := branching_regular_q ν
  have hm := log_tail_offspring_critical_mean C hC hC1
  have hne := log_tail_offspring_nondegenerate C hC hC1
  obtain ⟨hqpos,_,hqlim⟩ := branching_regular_q_controls ν hm hne
  have hq : Tendsto q atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqlim,Eventually.of_forall fun n=>(hqpos n).1⟩
  have hreg := log_tail_defect_regular_variation C hC hC1
  obtain ⟨U,hU,hΦ,hclock, hlast⟩ := branching_regular_variation_survival ν hm hne
    (α:=1) zero_lt_one le_rfl hreg
  simp only [one_div,inv_one] at hlast
  have hnorm : Tendsto (fun n : ℕ=>(n:ℝ)*(r (q n)/q n)) atTop (𝓝 1) := by
    refine hlast.congr fun n=>?_
    change (n:ℝ)*q n^((1:ℝ))*regular_defect_slow_factor r 1 (q n)⁻¹=_
    rw [← one_div]
    rw [mul_assoc,regular_defect_slow_factor_identity r 1 (hqpos n).1]
  have hf := (log_tail_defect_normalized_limit C hC hC1).comp hq
  have hratio := hnorm.div hf (div_ne_zero hC.ne' two_ne_zero)
  rw [one_div_div] at hratio
  refine hratio.congr' ?_
  filter_upwards [(log_tail_log_recip_tendsto.comp hq).eventually
      (eventually_gt_atTop (0:ℝ))] with n hlog
  have hr : 0< r (q n) := branching_regular_defect_pos ν hm hne (hqpos n)
  have hqn := (hqpos n).1
  change ((n:ℝ)*(r (q n)/q n))/(r (q n)/(q n^2*Real.log (1/q n)))=_
  field_simp [hqn.ne',hlog.ne',hr.ne']
  ring

/-- Invert a logarithmically corrected reciprocal rate using the
actual logarithm of the positive normalized sequence. -/
theorem log_tail_survival_rate_inversion (q : ℕ→ℝ) (hqpos : ∀ n,0< q n)
    (hqlim : Tendsto q atTop (𝓝 0))
    {d : ℝ} (hd : 0< d)
    (h : Tendsto (fun n : ℕ=>(n:ℝ)*q n*Real.log (1/q n)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ=>(n:ℝ)*q n*Real.log (n:ℝ)) atTop (𝓝 d) := by
  let L := fun n=>Real.log (1/q n)
  let A := fun n : ℕ=>(n:ℝ)*q n*L n
  have hq : Tendsto q atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqlim,Eventually.of_forall hqpos⟩
  have hL : Tendsto L atTop atTop := log_tail_log_recip_tendsto.comp hq
  have hA : Tendsto A atTop (𝓝 d) := h
  have hlogA : Tendsto (fun n=>Real.log (A n)) atTop (𝓝 (Real.log d)) :=
    (Real.continuousAt_log hd.ne').tendsto.comp hA
  have hloq : Tendsto (fun n=>Real.log (A n)/L n) atTop (𝓝 0) :=
    hlogA.div_atTop hL
  have hlogL : Tendsto (fun n=>Real.log (L n)/L n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hrat := (hloq.sub hlogL).const_add 1
  simp only [sub_self,add_zero] at hrat
  have hlogn : Tendsto (fun n : ℕ=>Real.log (n:ℝ)/L n) atTop (𝓝 1) := by
    refine hrat.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ),hL.eventually (eventually_gt_atTop (0:ℝ))] with n hn hLn
    have hnR : 0<(n:ℝ) := by exact_mod_cast hn
    have hAeq : Real.log (A n)=Real.log (n:ℝ)-L n+Real.log (L n) := by
      unfold A
      rw [Real.log_mul (mul_ne_zero hnR.ne' (hqpos n).ne') hLn.ne',
        Real.log_mul hnR.ne' (hqpos n).ne']
      simp [L,one_div,Real.log_inv]
    change 1+(Real.log (A n)/L n-Real.log (L n)/L n)=_
    rw [hAeq]
    field_simp [hLn.ne']
    ring
  have ht := hA.mul hlogn
  simp only [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  dsimp [A]
  field_simp [hn.ne']

/-- The actual k^-3 critical offspring law has the logarithmic survival
rate rather than the finite-variance 1/n rate. -/
theorem log_tail_offspring_survival_limit (C : ℝ) (hC : 0<C) (hC1 : C≤1) :
    Tendsto (fun n : ℕ=>(n:ℝ)*branching_regular_q (log_tail_offspring C hC hC1).toMeasure n*
      Real.log (n:ℝ)) atTop (𝓝 (2/C)) := by
  let ν := (log_tail_offspring C hC hC1).toMeasure
  have hm := log_tail_offspring_critical_mean C hC hC1
  have hne := log_tail_offspring_nondegenerate C hC hC1
  obtain ⟨hqpos,_,hqlim⟩ := branching_regular_q_controls ν hm hne
  exact log_tail_survival_rate_inversion (branching_regular_q ν)
    (fun n=>(hqpos n).1) hqlim (div_pos (by norm_num) hC)
    (log_tail_survival_log_normalized C hC hC1)


noncomputable def log_tail_pgf_tail (C s : ℝ) : ℝ :=
  ∑' j : ℕ,C/((j+2:ℕ):ℝ)^3*s^(j+2)

noncomputable def log_tail_pgf_first_tail (C s : ℝ) : ℝ :=
  ∑' j : ℕ,C/((j+2:ℕ):ℝ)^2*s^(j+1)

noncomputable def log_tail_pgf_second_tail (C s : ℝ) : ℝ :=
  ∑' j : ℕ,C*((j+1:ℕ):ℝ)/((j+2:ℕ):ℝ)^2*s^j

theorem log_tail_pgf_eq_tail (C : ℝ) (hC : 0<C) (hC1 : C≤1)
    {s : ℝ} (hs : s∈Set.Icc 0 1) :
    pgf (fun k=>(log_tail_offspring C hC hC1).toMeasure.real {k}) s=
      log_tail_mass C 0+log_tail_mass C 1*s+log_tail_pgf_tail C s := by
  simp_rw [log_tail_offspring_mass]
  have h := (pgf_summable (log_tail_mass_nonneg hC hC1) (log_tail_mass_hasSum C).summable hs).sum_add_tsum_nat_add 2
  rw [pgf,← h]
  simp [Finset.sum_range_succ,log_tail_pgf_tail,log_tail_mass]

private theorem log_tail_pgf_tail_summable {C s : ℝ} (hC : 0<C) (hs : s∈Set.Icc 0 1) :
    Summable (fun j : ℕ=>C/((j+2:ℕ):ℝ)^3*s^(j+2)) := by
  apply Summable.of_nonneg_of_le (fun j=>mul_nonneg (div_nonneg hC.le (by positivity)) (pow_nonneg hs.1 _)) _ ((log_tail_pseries_summable 3 (by norm_num) 2).mul_left C)
  intro j
  rw [← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1 hs.2)

private theorem log_tail_pgf_first_summable {C s : ℝ} (hC : 0<C) (hs : s∈Set.Icc 0 1) :
    Summable (fun j : ℕ=>C/((j+2:ℕ):ℝ)^2*s^(j+1)) := by
  apply Summable.of_nonneg_of_le (fun j=>mul_nonneg (div_nonneg hC.le (by positivity)) (pow_nonneg hs.1 _)) _ ((log_tail_pseries_summable 2 (by norm_num) 2).mul_left C)
  intro j
  rw [← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1 hs.2)

theorem log_tail_pgf_tail_deriv (C : ℝ) (hC : 0<C) {s : ℝ} (hs : s∈Set.Ioo 0 1) :
    HasDerivAt (log_tail_pgf_tail C) (log_tail_pgf_first_tail C s) s := by
  unfold log_tail_pgf_tail log_tail_pgf_first_tail
  apply hasDerivAt_tsum_of_isPreconnected
    (g:=fun j : ℕ=>fun x : ℝ=>C/((j+2:ℕ):ℝ)^3*x^(j+2))
    (g':=fun j : ℕ=>fun x : ℝ=>C/((j+2:ℕ):ℝ)^2*x^(j+1))
    (u:=fun j : ℕ=>C*(((j+2:ℕ):ℝ)^2)⁻¹)
    (t:=Set.Ioo 0 1) (y₀:=s) ((log_tail_pseries_summable 2 (by norm_num) 2).mul_left C)
    isOpen_Ioo isPreconnected_Ioo
  · intro j y hy
    convert (hasDerivAt_pow (j+2) y).const_mul (C/((j+2:ℕ):ℝ)^3) using 1
    · have hk : ((j+2:ℕ):ℝ)≠0 := by positivity
      field_simp [hk]
      rw [show j+2-1=j+1 by omega]
  · intro j y hy
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hC.le (by positivity)) (pow_nonneg hy.1.le _) : 0≤ C/((j+2:ℕ):ℝ)^2*y^(j+1)),← div_eq_mul_inv]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy.1.le hy.2.le)
  · exact hs
  · exact log_tail_pgf_tail_summable hC ⟨hs.1.le,hs.2.le⟩
  · exact hs

theorem log_tail_pgf_first_deriv (C : ℝ) (hC : 0<C) {s : ℝ} (hs : s∈Set.Ioo 0 1) :
    HasDerivAt (log_tail_pgf_first_tail C) (log_tail_pgf_second_tail C s) s := by
  let R := (s+1)/2
  have hR : 0<R := by dsimp [R]; linarith [hs.1]
  have hR1 : R<1 := by dsimp [R]; linarith [hs.2]
  have hsR : s∈Set.Ioo 0 R := ⟨hs.1,by dsimp [R]; linarith [hs.2]⟩
  unfold log_tail_pgf_first_tail log_tail_pgf_second_tail
  apply hasDerivAt_tsum_of_isPreconnected
    (g:=fun j : ℕ=>fun x : ℝ=>C/((j+2:ℕ):ℝ)^2*x^(j+1))
    (g':=fun j : ℕ=>fun x : ℝ=>C*((j+1:ℕ):ℝ)/((j+2:ℕ):ℝ)^2*x^j)
    (u:=fun j : ℕ=>C*R^j) (t:=Set.Ioo 0 R) (y₀:=s)
    ((summable_geometric_of_lt_one hR.le hR1).mul_left C) isOpen_Ioo isPreconnected_Ioo
  · intro j y hy
    convert (hasDerivAt_pow (j+1) y).const_mul (C/((j+2:ℕ):ℝ)^2) using 1
    · simp only [Nat.add_sub_cancel]
      ring
  · intro j y hy
    have hj : 0≤((j+1:ℕ):ℝ) := Nat.cast_nonneg _
    have hj2 : 0<((j+2:ℕ):ℝ) := by positivity
    have hle : ((j+1:ℕ):ℝ)≤((j+2:ℕ):ℝ)^2 := by push_cast; nlinarith [show (0:ℝ)≤(j:ℝ) from Nat.cast_nonneg j]
    have hcoef : C*((j+1:ℕ):ℝ)/((j+2:ℕ):ℝ)^2≤ C :=
      (div_le_iff₀ (pow_pos hj2 _)).mpr (mul_le_mul_of_nonneg_left hle hC.le)
    have hcoef0 : 0≤ C*((j+1:ℕ):ℝ)/((j+2:ℕ):ℝ)^2 :=
      div_nonneg (mul_nonneg hC.le hj) (pow_nonneg hj2.le _)
    rw [Real.norm_of_nonneg (mul_nonneg hcoef0 (pow_nonneg hy.1.le _))]
    exact mul_le_mul hcoef (pow_le_pow_left₀ hy.1.le hy.2.le _) (pow_nonneg hy.1.le _) hC.le
  · exact hsR
  · exact log_tail_pgf_first_summable hC ⟨hs.1.le,hs.2.le⟩
  · exact hsR

/-- The actual offspring PGF has the claimed first derivative in the
open interval. -/
theorem log_tail_pgf_hasDerivAt (C : ℝ) (hC : 0<C) (hC1 : C≤1)
    {s : ℝ} (hs : s∈Set.Ioo 0 1) :
    HasDerivAt (pgf (fun k=>(log_tail_offspring C hC hC1).toMeasure.real {k}))
      (log_tail_mass C 1+log_tail_pgf_first_tail C s) s := by
  have hlinear := (hasDerivAt_id s).const_mul (log_tail_mass C 1)
  have h := ((hasDerivAt_const s (log_tail_mass C 0)).add hlinear).add
    (log_tail_pgf_tail_deriv C hC hs)
  simp only [id_eq, mul_one,zero_add] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.eventually_mem hs] with x hx
  exact log_tail_pgf_eq_tail C hC hC1 ⟨hx.1.le,hx.2.le⟩

theorem log_tail_pgf_second_derivative (C : ℝ) (hC : 0<C) (hC1 : C≤1)
    {s : ℝ} (hs : s∈Set.Ioo 0 1) :
    deriv (deriv (pgf (fun k=>(log_tail_offspring C hC hC1).toMeasure.real {k}))) s=
      log_tail_pgf_second_tail C s := by
  have h := (log_tail_pgf_first_deriv C hC hs).const_add (log_tail_mass C 1)
  refine (h.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.eventually_mem hs] with x hx
  exact (log_tail_pgf_hasDerivAt C hC hC1 hx).deriv


noncomputable def log_tail_square_pgf_sum (s : ℝ) : ℝ :=
  ∑' j : ℕ,s^(j+2)/((j+2:ℕ):ℝ)^2

private theorem log_tail_square_pgf_summable {s : ℝ} (hs : s∈Set.Icc 0 1) :
    Summable (fun j : ℕ=>s^(j+2)/((j+2:ℕ):ℝ)^2) := by
  apply Summable.of_nonneg_of_le
    (fun j=>div_nonneg (pow_nonneg hs.1 _) (by positivity)) _
    (log_tail_pseries_summable 2 (by norm_num) 2)
  intro j
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.1 hs.2)

theorem log_tail_square_pgf_bounds {s : ℝ} (hs : s∈Set.Icc 0 1) :
    0≤ log_tail_square_pgf_sum s ∧ log_tail_square_pgf_sum s≤1 := by
  refine ⟨tsum_nonneg fun j=>div_nonneg (pow_nonneg hs.1 _) (by positivity),?_⟩
  have h := Summable.tsum_le_tsum
    (fun j : ℕ=>show s^(j+2)/((j+2:ℕ):ℝ)^2≤(((j+2:ℕ):ℝ)^2)⁻¹ from by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs.1 hs.2))
    (log_tail_square_pgf_summable hs) (log_tail_pseries_summable 2 (by norm_num) 2)
  exact h.trans log_tail_sums_bounds.2.2

private theorem log_tail_log_series {s : ℝ} (hs : s∈Set.Ioo 0 1) :
    HasSum (fun j : ℕ=>s^(j+2)/((j+2:ℕ):ℝ)) (-Real.log (1-s)-s) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x:=s) (by simpa [abs_of_pos hs.1] using hs.2)
  have hh : HasSum (fun j : ℕ=>s^(j+1)/((j+1:ℕ):ℝ))
      ((-Real.log (1-s)-s)+∑ j∈Finset.range 1,s^(j+1)/((j+1:ℕ):ℝ)) := by
    simpa using h
  have ht := (hasSum_nat_add_iff (f:=fun j : ℕ=>s^(j+1)/((j+1:ℕ):ℝ)) 1).mpr hh
  simpa [Nat.add_assoc] using ht

/-- Exact source logarithm identity for the true PGF second derivative;
the bounded square-denominator series remains explicit. -/
theorem log_tail_pgf_second_log_identity (C : ℝ) (hC : 0<C) (hC1 : C≤1)
    {s : ℝ} (hs : s∈Set.Ioo 0 1) :
    deriv (deriv (pgf (fun k=>(log_tail_offspring C hC hC1).toMeasure.real {k}))) s=
      C/s^2*(-Real.log (1-s)-s-log_tail_square_pgf_sum s) := by
  rw [log_tail_pgf_second_derivative C hC hC1 hs]
  have hlog := log_tail_log_series hs
  have hsq := (log_tail_square_pgf_summable ⟨hs.1.le,hs.2.le⟩).hasSum
  have h := (hlog.sub hsq).mul_left C
  have he : (fun j : ℕ=>C*(s^(j+2)/((j+2:ℕ):ℝ)-s^(j+2)/((j+2:ℕ):ℝ)^2))=
      (fun j : ℕ=>s^2*(C*((j+1:ℕ):ℝ)/((j+2:ℕ):ℝ)^2*s^j)) := by
    funext j
    rw [pow_add]
    have hk : ((j+2:ℕ):ℝ)≠0 := by positivity
    field_simp [hk]
    push_cast
    ring
  rw [he] at h
  rw [← log_tail_square_pgf_sum] at h
  have hts := h.tsum_eq
  rw [tsum_mul_left,← log_tail_pgf_second_tail] at hts
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero _ hs.1.ne')).mpr
  calc
    log_tail_pgf_second_tail C s*s^2=s^2*log_tail_pgf_second_tail C s := by ring
    _=C*(-Real.log (1-s)-s-log_tail_square_pgf_sum s) := hts

/-- Actual second derivative has the textbook logarithmic divergence
with a quantified bounded error near the endpoint. -/
theorem log_tail_pgf_second_log_error (C : ℝ) (hC : 0<C) (hC1 : C≤1)
    {t : ℝ} (ht : t∈Set.Ioc 0 (1/2)) :
    |deriv (deriv (pgf (fun k=>(log_tail_offspring C hC hC1).toMeasure.real {k}))) (1-t)-
      C*Real.log (1/t)|≤ 16*C := by
  let s := 1-t
  have hs : s∈Set.Ioo 0 1 := ⟨by dsimp [s]; linarith [ht.2],by dsimp [s]; linarith [ht.1]⟩
  have hs0 : 0<s := hs.1
  have hs2 : 1/2≤s := by dsimp [s]; linarith [ht.2]
  have hco : 0≤C/s^2 := div_nonneg hC.le (sq_nonneg _)
  have hco4 : C/s^2≤4*C := by
    apply (div_le_iff₀ (sq_pos_of_pos hs0)).mpr
    have hsq : 1/4≤s^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]
  have ht1 : t≤1 := ht.2.trans (by norm_num)
  have hlog0 : 0≤Real.log (1/t) := Real.log_nonneg
    ((le_div_iff₀ ht.1).mpr (by simpa using ht1))
  have hlog : t*Real.log (1/t)≤1 := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht.1)
    have hh := mul_le_mul_of_nonneg_left h ht.1.le
    have he : t*(1/t-1)=1-t := by field_simp [ht.1.ne']
    rw [he] at hh
    exact hh.trans (sub_le_self _ ht.1.le)
  have hfac : C/s^2-C≤8*C*t := by
    have he : C/s^2-C=(C/s^2)*(1-s^2) := by field_simp [hs0.ne']
    have h1 : 0≤1-s^2 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs.2.le)
    have h2 : 1-s^2≤2*t := by dsimp [s]; nlinarith
    rw [he]
    calc
      _≤ (4*C)*(1-s^2) := mul_le_mul_of_nonneg_right hco4 h1
      _≤ (4*C)*(2*t) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _=_ := by ring
  have hfac0 : 0≤C/s^2-C := by
    have hsq : s^2≤1 := pow_le_one₀ hs0.le hs.2.le
    rw [sub_nonneg]
    exact (le_div_iff₀ (sq_pos_of_pos hs0)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hsq hC.le])
  have hS := log_tail_square_pgf_bounds ⟨hs0.le,hs.2.le⟩
  have h1 : 0≤(C/s^2-C)*Real.log (1/t) := mul_nonneg hfac0 hlog0
  have h2 : (C/s^2-C)*Real.log (1/t)≤8*C := by
    calc
      _≤(8*C*t)*Real.log (1/t) := mul_le_mul_of_nonneg_right hfac hlog0
      _=8*C*(t*Real.log (1/t)) := by ring
      _≤8*C*1 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _=_ := by ring
  have h3 : 0≤(C/s^2)*(s+log_tail_square_pgf_sum s) :=
    mul_nonneg hco (add_nonneg hs0.le hS.1)
  have h4 : (C/s^2)*(s+log_tail_square_pgf_sum s)≤8*C := by
    have hS' : s+log_tail_square_pgf_sum s≤2 := by linarith [hs.2,hS.2]
    have hh := mul_le_mul hco4 hS' (add_nonneg hs0.le hS.1) (by positivity : 0≤4*C)
    linarith
  change |deriv (deriv (pgf (fun k=>(log_tail_offspring C hC hC1).toMeasure.real {k}))) s-
    C*Real.log (1/t)|≤_
  rw [log_tail_pgf_second_log_identity C hC hC1 hs,show 1-s=t by dsimp [s]; ring]
  rw [show -Real.log t=Real.log (1/t) by simp [one_div,Real.log_inv]]
  rw [abs_le]
  constructor <;> nlinarith


theorem log_tail_pgf_second_source_series (C : ℝ) (hC : 0<C) (hC1 : C≤1)
    {s : ℝ} (hs : s∈Set.Ioo 0 1) :
    deriv (deriv (pgf (fun k=>(log_tail_offspring C hC hC1).toMeasure.real {k}))) s=
      C/s^2*∑' j : ℕ,(1/((j+2:ℕ):ℝ)-1/((j+2:ℕ):ℝ)^2)*s^(j+2) := by
  rw [log_tail_pgf_second_log_identity C hC hC1 hs]
  have h := (log_tail_log_series hs).sub (log_tail_square_pgf_summable ⟨hs.1.le,hs.2.le⟩).hasSum
  have he : (fun j : ℕ=>s^(j+2)/((j+2:ℕ):ℝ)-s^(j+2)/((j+2:ℕ):ℝ)^2)=
      (fun j : ℕ=>(1/((j+2:ℕ):ℝ)-1/((j+2:ℕ):ℝ)^2)*s^(j+2)) := by
    funext j
    ring
  rw [he] at h
  rw [h.tsum_eq]
  rfl

theorem log_tail_offspring_survival_asymptotic (C : ℝ) (hC : 0<C) (hC1 : C≤1) :
    Tendsto (fun n : ℕ=>branching_regular_q (log_tail_offspring C hC hC1).toMeasure n/
      (2/(C*(n:ℝ)*Real.log (n:ℝ)))) atTop (𝓝 1) := by
  let q := branching_regular_q (log_tail_offspring C hC hC1).toMeasure
  have h := (log_tail_offspring_survival_limit C hC hC1).div_const (2/C)
  rw [div_self (div_ne_zero two_ne_zero hC.ne')] at h
  exact h.congr fun n=>by
    change ((n:ℝ)*q n*Real.log (n:ℝ))/(2/C)=_
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    ring

end MathLibrary.Probability.BranchingProcesses

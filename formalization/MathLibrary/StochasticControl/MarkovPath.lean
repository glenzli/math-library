import MathLibrary.StochasticControl.PoissonEquation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Martingale.Basic

/-! The infinite path law of a finite kernel, and the Poisson martingale on it. -/

open Filter MeasureTheory MeasurableSpace Preorder
open scoped BigOperators ENNReal MeasureTheory Topology

namespace MathLibrary.StochasticControl.AverageCost.MarkovPath

noncomputable section

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Each point mass of the finite row contributes a scaled Dirac measure. -/
def row_measure (p : Distribution S) : Measure S :=
  Measure.sum fun y => ENNReal.ofReal (p.weight y) • Measure.dirac y

instance (p : Distribution S) : IsProbabilityMeasure (row_measure p) where
  measure_univ := by
    rw [row_measure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => p.nonneg y), p.sum_eq_one, ENNReal.ofReal_one]

theorem integral_row_measure (p : Distribution S) (f : S → ℝ) :
    ∫ y, f y ∂row_measure p = p.mean f := by
  rw [row_measure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [Distribution.mean, ENNReal.toReal_ofReal (p.nonneg _), smul_eq_mul]

def measure_kernel (P : Kernel S) : ProbabilityTheory.Kernel S S :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun y => row_measure (P y)

instance (P : Kernel S) : ProbabilityTheory.IsMarkovKernel (measure_kernel P) :=
  ⟨fun y => inferInstanceAs (IsProbabilityMeasure (row_measure (P y)))⟩

/-- The transition after time `n` reads the last coordinate of the observed prefix. -/
def history_kernel (P : Kernel S) (n : ℕ) : ProbabilityTheory.Kernel (Finset.Iic n → S) S :=
  (measure_kernel P).comap (fun z => z ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance (P : Kernel S) (n : ℕ) : ProbabilityTheory.IsMarkovKernel (history_kernel P n) := by
  unfold history_kernel
  infer_instance

/-- Math Workspace anchor: h-ffd80a0fabac9940

The Ionescu–Tulcea path law starts at `x` and uses `P` at each step. -/
def path_law (P : Kernel S) (x : S) : Measure (ℕ → S) :=
  ProbabilityTheory.Kernel.traj (X := fun _ => S) (history_kernel P) 0 fun _ => x

instance (P : Kernel S) (x : S) : IsProbabilityMeasure (path_law P x) := by
  unfold path_law
  infer_instance

theorem path_law_map_initial (P : Kernel S) (x : S) :
    (path_law P x).map (fun ω => ω 0) = Measure.dirac x := by
  let eval₀ : (Finset.Iic (0 : ℕ) → S) → S := fun z => z ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  have heval : (fun ω : ℕ → S => ω 0) = eval₀ ∘ frestrictLe 0 := rfl
  have hm : Measurable eval₀ := measurable_pi_apply _
  rw [heval, ← Measure.map_map hm (measurable_frestrictLe 0), path_law,
    ProbabilityTheory.Kernel.traj_map_frestrictLe_apply, ProbabilityTheory.Kernel.partialTraj_self,
    ProbabilityTheory.Kernel.id_apply, Measure.map_dirac' hm]

theorem path_law_initial (P : Kernel S) (x : S) : ∀ᵐ ω ∂path_law P x, ω 0 = x := by
  have hm : Measurable (fun ω : ℕ → S => ω 0) := measurable_pi_apply 0
  refine ae_of_ae_map (μ := path_law P x) (p := fun y : S => y = x) hm.aemeasurable ?_
  rw [path_law_map_initial]
  simp

omit [Fintype S] [MeasurableSingletonClass S] in
theorem measurable_coordinate_of_le {i n : ℕ} (hi : i ≤ n) :
    @Measurable (ℕ → S) S (Filtration.piLE (X := fun _ => S) n) _ (fun ω => ω i) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (⟨i, Finset.mem_Iic.mpr hi⟩ : Finset.Iic n)).comp
    (comap_measurable (frestrictLe n))

theorem integrable_coordinate [Nonempty S] (μ : Measure (ℕ → S)) [IsFiniteMeasure μ]
    (f : S → ℝ) (n : ℕ) : Integrable (fun ω => f (ω n)) μ := by
  have hf : Measurable (fun ω : ℕ → S => f (ω n)) :=
    (measurable_of_countable f).comp (measurable_pi_apply n)
  refine Integrable.of_bound hf.aestronglyMeasurable (Discounted.sup_norm f) (ae_of_all _ fun ω => ?_)
  simpa only [Real.norm_eq_abs] using Discounted.abs_le_sup_norm f (ω n)

/-- Math Workspace anchor: h-ffd80a0fabac9940

The conditional expectation after one step is the finite row expectation given the whole prefix. -/
theorem conditional_next (P : Kernel S) (x : S) (f : S → ℝ) (n : ℕ) :
    (path_law P x)[(fun ω => f (ω (n + 1))) | Filtration.piLE n] =ᵐ[path_law P x]
      fun ω => P.expect f (ω n) := by
  letI : Nonempty S := ⟨x⟩
  have hi := integrable_coordinate (path_law P x) f (n + 1)
  have h := ProbabilityTheory.Kernel.condExp_traj (X := fun _ : ℕ => S)
    (κ := history_kernel P) (a := 0) (b := n) (x₀ := fun _ => x)
    (f := fun ω => f (ω (n + 1))) (Nat.zero_le n) hi
  refine h.mono (fun ω hω => hω.trans ?_)
  let ν : Measure (ℕ → S) := ProbabilityTheory.Kernel.traj (history_kernel P) n (frestrictLe n ω)
  let next : (ℕ → S) → S := fun ω' => ω' (n + 1)
  have hm : Measurable next := measurable_pi_apply (n + 1)
  have hmap : ν.map next = row_measure (P (ω n)) := by
    change (ProbabilityTheory.Kernel.traj (history_kernel P) n (frestrictLe n ω)).map next = _
    rw [← ProbabilityTheory.Kernel.map_apply _ hm,
      ProbabilityTheory.Kernel.map_traj_succ_self]
    rfl
  calc
    (∫ z, f (next z) ∂ν) = ∫ y, f y ∂ν.map next :=
      (integral_map hm.aemeasurable (measurable_of_countable f).aestronglyMeasurable).symm
    _ = P.expect f (ω n) := by
      rw [hmap, integral_row_measure]
      rfl

variable [Nonempty S]

def running_sum {Ω : Type*} (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.range n, f t ω

@[simp] theorem running_sum_zero {Ω : Type*} (f : ℕ → Ω → ℝ) (ω : Ω) :
    running_sum f 0 ω = 0 := by simp [running_sum]

theorem running_sum_succ {Ω : Type*} (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    running_sum f (n + 1) ω = running_sum f n ω + f n ω := Finset.sum_range_succ _ _

theorem running_sum_gap_bound {Ω : Type*} (f : ℕ → Ω → ℝ) (ω : Ω) {B : ℝ}
    (hf : ∀ i, |f i ω| ≤ B) (a k : ℕ) :
    |running_sum f (a + k) ω - running_sum f a ω| ≤ (k : ℝ) * B := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, running_sum_succ, Nat.cast_succ]
      rw [show running_sum f (a + k) ω + f (a + k) ω - running_sum f a ω =
        (running_sum f (a + k) ω - running_sum f a ω) + f (a + k) ω by ring]
      calc
        _ ≤ |running_sum f (a + k) ω - running_sum f a ω| + |f (a + k) ω| := abs_add_le _ _
        _ ≤ (k : ℝ) * B + B := add_le_add ih (hf (a + k))
        _ = _ := by ring

def path_total (c : S → ℝ) (n : ℕ) (ω : ℕ → S) : ℝ :=
  running_sum (fun t z => c (z t)) n ω

def path_average (c : S → ℝ) (n : ℕ) (ω : ℕ → S) : ℝ := path_total c n ω / n

def poisson_increment (P : Kernel S) (h : S → ℝ) (t : ℕ) (ω : ℕ → S) : ℝ :=
  h (ω (t + 1)) - P.expect h (ω t)

def poisson_sum (P : Kernel S) (h : S → ℝ) : ℕ → (ℕ → S) → ℝ :=
  running_sum (poisson_increment P h)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem increment_bound (P : Kernel S) (h : S → ℝ) (t : ℕ) (ω : ℕ → S) :
    |poisson_increment P h t ω| ≤ span h := by
  have hlo : lower_value h ≤ P.expect h (ω t) := by
    simpa only [Kernel.expect, Distribution.mean_const] using
      Discounted.mean_mono (P (ω t)) (f := fun _ => lower_value h) (lower_value_le h)
  have hhi : P.expect h (ω t) ≤ upper_value h := by
    simpa only [Kernel.expect, Distribution.mean_const] using
      Discounted.mean_mono (P (ω t)) (g := fun _ => upper_value h) (le_upper_value h)
  rw [poisson_increment, abs_le, span]
  exact ⟨by linarith only [hhi, lower_value_le h (ω (t + 1))],
    by linarith only [hlo, le_upper_value h (ω (t + 1))]⟩

omit [Nonempty S] in
theorem measurable_increment (P : Kernel S) (h : S → ℝ) {t n : ℕ} (ht : t + 1 ≤ n) :
    @Measurable (ℕ → S) ℝ (Filtration.piLE (X := fun _ => S) n) _
      (poisson_increment P h t) :=
  ((measurable_of_countable h).comp (measurable_coordinate_of_le ht)).sub
    ((measurable_of_countable (P.expect h)).comp (measurable_coordinate_of_le (by omega)))

theorem integrable_increment (P : Kernel S) (h : S → ℝ) (x : S) (t : ℕ) :
    Integrable (poisson_increment P h t) (path_law P x) :=
  (integrable_coordinate (path_law P x) h (t + 1)).sub
    (integrable_coordinate (path_law P x) (P.expect h) t)

theorem conditional_increment_zero (P : Kernel S) (h : S → ℝ) (x : S) (t : ℕ) :
    (path_law P x)[poisson_increment P h t | Filtration.piLE t] =ᵐ[path_law P x] 0 := by
  have hi := integrable_coordinate (path_law P x) h (t + 1)
  have hj := integrable_coordinate (path_law P x) (P.expect h) t
  have hm := ((measurable_of_countable (P.expect h)).comp
    (measurable_coordinate_of_le (n := t) le_rfl)).stronglyMeasurable
  have hcenter : (path_law P x)[(fun ω => P.expect h (ω t)) | Filtration.piLE t] =
      (fun ω => P.expect h (ω t)) := condExp_of_stronglyMeasurable (Filtration.piLE.le t) hm hj
  rw [show poisson_increment P h t = (fun z => h (z (t + 1))) -
    (fun z => P.expect h (z t)) from rfl]
  refine (condExp_sub hi hj (Filtration.piLE t)).trans ?_
  simpa only [sub_self] using (conditional_next P x h t).sub (Filter.EventuallyEq.of_eq hcenter)

omit [Nonempty S] in
theorem measurable_poisson_sum (P : Kernel S) (h : S → ℝ) (n : ℕ) :
    @Measurable (ℕ → S) ℝ (Filtration.piLE (X := fun _ => S) n) _ (poisson_sum P h n) := by
  exact Finset.measurable_fun_sum _ fun i hi => measurable_increment P h (Finset.mem_range.mp hi)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem abs_poisson_sum_le (P : Kernel S) (h : S → ℝ) (n : ℕ) (ω : ℕ → S) :
    |poisson_sum P h n ω| ≤ (n : ℝ) * span h := by
  simpa only [zero_add, running_sum_zero, sub_zero] using
    running_sum_gap_bound (poisson_increment P h) ω (fun i => increment_bound P h i ω) 0 n

private theorem integrable_of_abs_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ ω, |f ω| ≤ B) :
    Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable B
      (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hb ω)

private theorem integrable_mul_of_abs_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (hb : ∀ ω, |f ω| ≤ B) (hc : ∀ ω, |g ω| ≤ C) : Integrable (f * g) μ := by
  refine integrable_of_abs_bound (hf.mul hg) (B := B * C) (fun ω => ?_)
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hb ω) (hc ω) (abs_nonneg _) ((abs_nonneg _).trans (hb ω))

theorem integrable_poisson_sum (P : Kernel S) (h : S → ℝ) (x : S) (n : ℕ) :
    Integrable (poisson_sum P h n) (path_law P x) :=
  integrable_of_abs_bound ((measurable_poisson_sum P h n).mono (Filtration.piLE.le n) le_rfl)
    (abs_poisson_sum_le P h n)

/-- Math Workspace anchor: h-ffd80a0fabac9940

The partial sums of the centered increments are a martingale for the path filtration. -/
theorem poisson_sum_martingale (P : Kernel S) (h : S → ℝ) (x : S) :
    Martingale (poisson_sum P h) Filtration.piLE (path_law P x) := by
  have ha (n : ℕ) := (measurable_poisson_sum P h n).stronglyMeasurable
  refine martingale_nat ha (integrable_poisson_sum P h x) fun n => ?_
  have hs : poisson_sum P h (n + 1) = poisson_sum P h n + poisson_increment P h n :=
    funext (running_sum_succ _ _)
  rw [hs]
  symm
  have hfix := condExp_of_stronglyMeasurable (Filtration.piLE.le n) (ha n)
    (integrable_poisson_sum P h x n)
  refine (condExp_add (integrable_poisson_sum P h x n) (integrable_increment P h x n) _).trans ?_
  simpa only [add_zero] using (Filter.EventuallyEq.of_eq hfix).add (conditional_increment_zero P h x n)

theorem poisson_sum_mean_zero (P : Kernel S) (h : S → ℝ) (x : S) (n : ℕ) :
    ∫ ω, poisson_sum P h n ω ∂path_law P x = 0 := by
  simpa only [setIntegral_univ, poisson_sum, running_sum_zero, integral_zero] using
    ((poisson_sum_martingale P h x).setIntegral_eq (Nat.zero_le n)
      (s := Set.univ) MeasurableSet.univ).symm

private theorem integral_mul_increment_zero (P : Kernel S) (h : S → ℝ) (x : S) (n : ℕ)
    {f : (ℕ → S) → ℝ} (hf : StronglyMeasurable[Filtration.piLE n] f)
    (hprod : Integrable (f * poisson_increment P h n) (path_law P x)) :
    ∫ ω, (f * poisson_increment P h n) ω ∂path_law P x = 0 := by
  rw [← integral_condExp (Filtration.piLE.le n)]
  have hce := condExp_mul_of_stronglyMeasurable_left hf hprod (integrable_increment P h x n)
  have hz : (path_law P x)[f * poisson_increment P h n | Filtration.piLE n] =ᵐ[path_law P x] 0 := by
    filter_upwards [hce, conditional_increment_zero P h x n] with ω hω hzero
    simpa only [Pi.mul_apply, Pi.zero_apply, hzero, mul_zero] using hω
  rw [integral_congr_ae hz]
  simp only [Pi.zero_apply, integral_zero]

theorem orthogonal_increments (P : Kernel S) (h : S → ℝ) (x : S) {i j : ℕ} (hij : i < j) :
    ∫ ω, poisson_increment P h i ω * poisson_increment P h j ω ∂path_law P x = 0 := by
  have hm := measurable_increment P h (Nat.succ_le_of_lt hij)
  have hji := measurable_increment P h (t := j) (n := j + 1) le_rfl
  exact integral_mul_increment_zero P h x j hm.stronglyMeasurable
    (integrable_mul_of_abs_bounds (hm.mono (Filtration.piLE.le j) le_rfl)
      (hji.mono (Filtration.piLE.le (j + 1)) le_rfl) (increment_bound P h i) (increment_bound P h j))

theorem integrable_poisson_sum_sq (P : Kernel S) (h : S → ℝ) (x : S) (n : ℕ) :
    Integrable (fun ω => poisson_sum P h n ω ^ 2) (path_law P x) := by
  have hm := (measurable_poisson_sum P h n).mono (Filtration.piLE.le n) le_rfl
  simp only [pow_two]
  exact integrable_mul_of_abs_bounds (μ := path_law P x) hm hm
    (abs_poisson_sum_le P h n) (abs_poisson_sum_le P h n)

private theorem integrable_increment_sq (P : Kernel S) (h : S → ℝ) (x : S) (n : ℕ) :
    Integrable (fun ω => poisson_increment P h n ω ^ 2) (path_law P x) := by
  have hm := (measurable_increment P h (t := n) le_rfl).mono (Filtration.piLE.le (n + 1)) le_rfl
  simp only [pow_two]
  exact integrable_mul_of_abs_bounds (μ := path_law P x) hm hm
    (increment_bound P h n) (increment_bound P h n)

theorem poisson_sum_second_moment (P : Kernel S) (h : S → ℝ) (x : S) (n : ℕ) :
    ∫ ω, poisson_sum P h n ω ^ 2 ∂path_law P x =
      ∑ i ∈ Finset.range n, ∫ ω, poisson_increment P h i ω ^ 2 ∂path_law P x := by
  induction n with
  | zero => simp [poisson_sum]
  | succ n ih =>
      let μ := path_law P x
      let M := poisson_sum P h n
      let D := poisson_increment P h n
      have hM := measurable_poisson_sum P h n
      have hD := measurable_increment P h (t := n) (n := n + 1) le_rfl
      have hMD : Integrable (M * D) μ :=
        integrable_mul_of_abs_bounds (hM.mono (Filtration.piLE.le n) le_rfl)
          (hD.mono (Filtration.piLE.le (n + 1)) le_rfl) (abs_poisson_sum_le P h n) (increment_bound P h n)
      have hcross : ∫ ω, M ω * D ω ∂μ = 0 :=
        integral_mul_increment_zero P h x n hM.stronglyMeasurable hMD
      have hsq : (fun ω => poisson_sum P h (n + 1) ω ^ 2) =
          fun ω => (M ω ^ 2 + 2 * (M ω * D ω)) + D ω ^ 2 := by
        funext ω
        change (running_sum (poisson_increment P h) (n + 1) ω) ^ 2 = _
        rw [running_sum_succ]
        change (M ω + D ω) ^ 2 = _
        ring
      have hMsq : Integrable (fun ω => M ω ^ 2) μ := integrable_poisson_sum_sq P h x n
      have hDsq : Integrable (fun ω => D ω ^ 2) μ := integrable_increment_sq P h x n
      have h2MD : Integrable (fun ω => 2 * (M ω * D ω)) μ := hMD.const_mul 2
      have hsplit : (∫ ω, (M ω ^ 2 + 2 * (M ω * D ω)) + D ω ^ 2 ∂μ) =
          (∫ ω, M ω ^ 2 ∂μ) + (∫ ω, 2 * (M ω * D ω) ∂μ) + ∫ ω, D ω ^ 2 ∂μ :=
        (integral_add (hMsq.add h2MD) hDsq).trans
          (congrArg (· + ∫ ω, D ω ^ 2 ∂μ) (integral_add hMsq h2MD))
      change (∫ ω, poisson_sum P h (n + 1) ω ^ 2 ∂μ) = _
      rw [hsq, hsplit, integral_const_mul, hcross, mul_zero, add_zero, Finset.sum_range_succ]
      exact congrArg (· + ∫ ω, D ω ^ 2 ∂μ) ih

theorem poisson_sum_second_moment_le (P : Kernel S) (h : S → ℝ) (x : S) (n : ℕ) :
    ∫ ω, poisson_sum P h n ω ^ 2 ∂path_law P x ≤ (n : ℝ) * span h ^ 2 := by
  rw [poisson_sum_second_moment]
  calc
    _ ≤ ∑ _ ∈ Finset.range n, span h ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi (ω : ℕ → S) : poisson_increment P h i ω ^ 2 ≤ span h ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (span_nonneg h)).2 (increment_bound P h i ω)
      simpa using
        integral_mono (integrable_increment_sq P h x i) (integrable_const (span h ^ 2)) hi
    _ = _ := by simp [nsmul_eq_mul]

omit [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Math Workspace anchor: h-ffd80a0fabac9940

The Poisson equation telescopes path by path, with a martingale remainder. -/
theorem path_decomposition {P : Kernel S} {c h : S → ℝ} {g : ℝ} (hh : Poisson P c g h)
    (n : ℕ) (ω : ℕ → S) : path_total c n ω - (n : ℝ) * g =
      h (ω 0) - h (ω n) + poisson_sum P h n ω := by
  induction n with
  | zero => simp [path_total, poisson_sum]
  | succ n ih =>
      unfold path_total poisson_sum at *
      rw [running_sum_succ, running_sum_succ, Nat.cast_succ]
      have hₙ := hh (ω n)
      unfold poisson_increment at *
      linarith only [ih, hₙ]

end

end MathLibrary.StochasticControl.AverageCost.MarkovPath

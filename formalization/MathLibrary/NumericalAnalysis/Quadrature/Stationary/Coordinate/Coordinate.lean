import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Amplitude.Average
import MathLibrary.NumericalAnalysis.Interpolation.Remainder.Error
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The exact quadratic coordinate at a single nondegenerate stationary point -/

open Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Interpolation
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

/-- Twice the signed second-order Taylor coefficient, including at the center. -/
def phaseCoefficient (second : ℝ → ℝ) (κ c x : ℝ) : ℝ :=
  segmentAverage second (fun r => 2 * κ * (1 - r)) c x

/-- The signed square-root coordinate preserves the two sides of the stationary point. -/
def stationaryCoordinate (second : ℝ → ℝ) (κ c x : ℝ) : ℝ :=
  (x - c) * Real.sqrt (phaseCoefficient second κ c x)

private theorem weighted_taylor {φ first second : ℝ → ℝ} {a b c x : ℝ}
    (phase : C2OnInterval φ first second a b) (hc : c ∈ Ioo a b) (hx : x ∈ Icc a b)
    (stationary : first c = 0) :
    φ x - φ c = (x - c) ^ 2 * segmentAverage second (fun r => 1 - r) c x := by
  let p := fun r : ℝ => c + r * (x - c)
  let w := fun r : ℝ => 1 - r
  have pcont : Continuous p := by unfold p; fun_prop
  have wcont : Continuous w := continuous_const.sub continuous_id
  have maps : MapsTo p (Icc (0 : ℝ) 1) (Icc a b) :=
    fun _ hr => segment_closed (Ioo_subset_Icc_self hc) hx hr
  have hdiff (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (first ∘ p) (second (p r) * (x - c)) r := by
    have dp : HasDerivAt p (x - c) r := by
      simpa [p] using (((hasDerivAt_id r).mul_const (x - c)).const_add c)
    exact (phase.deriv_first (p r) (segment_inside hc hx ⟨hr.1.le, hr.2⟩)).comp r dp
  have wc : ContinuousOn w (uIcc (0 : ℝ) 1) := wcont.continuousOn
  have fc : ContinuousOn (first ∘ p) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact phase.continuous_first.comp pcont.continuousOn maps
  have wint : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have fint : IntervalIntegrable (fun r => second (p r) * (x - c)) volume 0 1 :=
    ((phase.continuous_second.comp pcont.continuousOn maps).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt wc fc
    (fun r _ => by simpa [w] using (hasDerivAt_id r).const_sub (1 : ℝ))
    (fun r hr => hdiff r (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using hr))
    wint fint
  have rewrite_left :
      (∫ r in (0 : ℝ)..1, w r * (second (p r) * (x - c))) =
        segmentAverage second w c x * (x - c) := by
    rw [segmentAverage, ← intervalIntegral.integral_mul_const]
    exact integral_congr (fun r _ => mul_assoc _ _ _ |>.symm)
  have rewrite_right :
      (∫ r in (0 : ℝ)..1, (-1 : ℝ) * (first ∘ p) r) =
        -segmentAverage first (fun _ => 1) c x := by
    simp only [segmentAverage, one_mul, ← intervalIntegral.integral_neg, neg_one_mul, Function.comp_apply, p]
  rw [rewrite_left, rewrite_right] at parts
  have average : segmentAverage second w c x * (x - c) = segmentAverage first (fun _ => 1) c x := by
    simpa [w, p, stationary] using parts
  rw [segment_first_decomposition phase.continuous_f phase.continuous_first phase.deriv_f hc hx, ← average]
  ring

/-- Math Workspace anchor: h-4b467962e3d99391
The normalized phase has exactly the signed second-order Taylor factor in the source. -/
theorem phaseCoefficient_factor {φ first second : ℝ → ℝ} {a b c κ x : ℝ}
    (phase : C2OnInterval φ first second a b) (hc : c ∈ Ioo a b) (hx : x ∈ Icc a b)
    (stationary : first c = 0) :
    κ * (φ x - φ c) = phaseCoefficient second κ c x * (x - c) ^ 2 / 2 := by
  have weight :
      phaseCoefficient second κ c x = (2 * κ) * segmentAverage second (fun r => 1 - r) c x := by
    unfold phaseCoefficient segmentAverage
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr (fun r _ => mul_assoc _ _ _)
  rw [weighted_taylor phase hc hx stationary, weight]
  ring

private theorem phaseCoefficient_center (second : ℝ → ℝ) (κ c : ℝ) :
    phaseCoefficient second κ c c = κ * second c := by
  unfold phaseCoefficient segmentAverage
  simp only [sub_self, mul_zero, add_zero]
  have ident :
      (∫ r in (0 : ℝ)..1, 2 * κ * (1 - r) * second c) =
        (2 * κ * second c) * ∫ r in (0 : ℝ)..1, 1 - r := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr (fun _ _ => by ring)
  rw [ident]
  change (2 * κ * second c) * (∫ r in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) r - id r) = _
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const]
  simp only [id_eq, integral_id]
  norm_num
  ring

private theorem positive_from_nonvanishing {g : ℝ → ℝ} {a b c : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hc : c ∈ Icc a b) (hgc : 0 < g c)
    (hne : ∀ x ∈ Icc a b, g x ≠ 0) (x : ℝ) (hx : x ∈ Icc a b) : 0 < g x := by
  by_contra! hbnd
  rcases le_total c x with order | order
  · have subset : Icc c x ⊆ Icc a b := Icc_subset_Icc hc.1 hx.2
    obtain ⟨t, ht, eq⟩ := intermediate_value_Icc' order (hg.mono subset)
      (show (0 : ℝ) ∈ Icc (g x) (g c) from ⟨hbnd, hgc.le⟩)
    exact hne t (subset ht) eq
  · have subset : Icc x c ⊆ Icc a b := Icc_subset_Icc hx.1 hc.2
    obtain ⟨t, ht, eq⟩ := intermediate_value_Icc order (hg.mono subset)
      (show (0 : ℝ) ∈ Icc (g x) (g c) from ⟨hbnd, hgc.le⟩)
    exact hne t (subset ht) eq

private theorem normalized_slope {φ first second : ℝ → ℝ} {a b c κ : ℝ}
    (phase : C2OnInterval φ first second a b) (hc : c ∈ Ioo a b)
    (singular : ∀ x ∈ Icc a b, first x = 0 ↔ x = c) (curved : 0 < κ * second c) :
    (∀ x ∈ Icc a b, x < c → κ * first x < 0) ∧
    (∀ x ∈ Icc a b, c < x → 0 < κ * first x) := by
  let avg := fun x => κ * segmentAverage second (fun _ => 1) c x
  have hcm := Ioo_subset_Icc_self hc
  have station := (singular c hcm).2 rfl
  have center : avg c = κ * second c := by
    simp [avg, segmentAverage, intervalIntegral.integral_const]
  have eqn (x : ℝ) (hx : x ∈ Icc a b) : κ * first x = (x - c) * avg x := by
    have fact := segment_first_decomposition phase.continuous_first phase.continuous_second
      phase.deriv_first hc hx
    rw [station, sub_zero] at fact
    rw [fact]
    simp only [avg]
    ring
  have cont : ContinuousOn avg (Icc a b) :=
    continuousOn_const.mul (segmentAverage_continuousOn phase.continuous_second continuous_const hcm)
  have ne (x : ℝ) (hx : x ∈ Icc a b) : avg x ≠ 0 := by
    intro zero
    have mulzero : κ * first x = 0 := by rw [eqn x hx, zero, mul_zero]
    have kc : κ ≠ 0 := left_ne_zero_of_mul curved.ne'
    have same : x = c := (singular x hx).1 ((mul_eq_zero.mp mulzero).resolve_left kc)
    exact curved.ne' (by simpa only [same, center] using zero)
  constructor
  · intro x hx order
    rw [eqn x hx]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr order) (positive_from_nonvanishing cont hcm
      (center.symm ▸ curved) ne x hx)
  · intro x hx order
    rw [eqn x hx]
    exact mul_pos (sub_pos.mpr order) (positive_from_nonvanishing cont hcm
      (center.symm ▸ curved) ne x hx)

private theorem coefficient_positive {φ first second : ℝ → ℝ} {a b c κ : ℝ}
    (phase : C2OnInterval φ first second a b) (hc : c ∈ Ioo a b)
    (singular : ∀ x ∈ Icc a b, first x = 0 ↔ x = c) (curved : 0 < κ * second c)
    (x : ℝ) (hx : x ∈ Icc a b) : 0 < phaseCoefficient second κ c x := by
  obtain ⟨left, right⟩ := normalized_slope phase hc singular curved
  let normalized := fun x => κ * φ x
  have hcm := Ioo_subset_Icc_self hc
  have cont : ContinuousOn normalized (Icc a b) := continuousOn_const.mul phase.continuous_f
  have station := (singular c hcm).2 rfl
  have strict_left : StrictAntiOn normalized (Icc a c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a c) (cont.mono (Icc_subset_Icc_right hc.2.le))
    intro v hv
    rw [interior_Icc] at hv
    have inAB : v ∈ Ioo a b := ⟨hv.1, hv.2.trans hc.2⟩
    rw [((phase.deriv_f v inAB).const_mul κ).deriv]
    exact left v (Ioo_subset_Icc_self inAB) hv.2
  have strict_right : StrictMonoOn normalized (Icc c b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc c b) (cont.mono (Icc_subset_Icc_left hc.1.le))
    intro v hv
    rw [interior_Icc] at hv
    have inAB : v ∈ Ioo a b := ⟨hc.1.trans hv.1, hv.2⟩
    rw [((phase.deriv_f v inAB).const_mul κ).deriv]
    exact right v (Ioo_subset_Icc_self inAB) hv.1
  rcases lt_trichotomy x c with lt | eq | gt
  · have above := strict_left ⟨hx.1, lt.le⟩ ⟨hc.1.le, le_rfl⟩ lt
    have pos : 0 < κ * (φ x - φ c) := by
      simpa only [mul_sub] using sub_pos.mpr above
    rw [phaseCoefficient_factor phase hc hx station] at pos
    apply pos_of_mul_pos_left (b := (x - c) ^ 2) _ (sq_nonneg _)
    linarith only [pos]
  · subst x
    simpa only [phaseCoefficient_center] using curved
  · have above := strict_right ⟨le_rfl, hc.2.le⟩ ⟨gt.le, hx.2⟩ gt
    have pos : 0 < κ * (φ x - φ c) := by
      simpa only [mul_sub] using sub_pos.mpr above
    rw [phaseCoefficient_factor phase hc hx station] at pos
    apply pos_of_mul_pos_left (b := (x - c) ^ 2) _ (sq_nonneg _)
    linarith only [pos]

private theorem sqrt_jet {q q₁ q₂ q₃ : ℝ → ℝ} {a b : ℝ}
    (sm : C2OnInterval q q₁ q₂ a b) (qc₃ : ContinuousOn q₃ (Icc a b))
    (qd₃ : ∀ x ∈ Ioo a b, HasDerivAt q₂ (q₃ x) x)
    (pos : ∀ x ∈ Icc a b, 0 < q x) :
    ∃ s₁ s₂ s₃, C2OnInterval (fun x => Real.sqrt (q x)) s₁ s₂ a b ∧
      ContinuousOn s₃ (Icc a b) ∧ ∀ x ∈ Ioo a b, HasDerivAt s₂ (s₃ x) x := by
  let s := fun x => Real.sqrt (q x)
  let t := fun x => 2 * s x
  let s₁ := fun x => q₁ x / t x
  let t₁ := fun x => 2 * s₁ x
  let n := fun x => q₂ x * t x - q₁ x * t₁ x
  let den := fun x => t x ^ 2
  let s₂ := fun x => n x / den x
  let t₂ := fun x => 2 * s₂ x
  let n₁ := fun x => (q₃ x * t x + q₂ x * t₁ x) - (q₂ x * t₁ x + q₁ x * t₂ x)
  let den₁ := fun x => 2 * t x * t₁ x
  let s₃ := fun x => (n₁ x * den x - n x * den₁ x) / den x ^ 2
  have sc : ContinuousOn s (Icc a b) := sm.continuous_f.sqrt
  have tc : ContinuousOn t (Icc a b) := continuousOn_const.mul sc
  have tn (x : ℝ) (hx : x ∈ Icc a b) : t x ≠ 0 := by
    exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr (pos x hx))).ne'
  have s₁c : ContinuousOn s₁ (Icc a b) := sm.continuous_first.div tc tn
  have t₁c : ContinuousOn t₁ (Icc a b) := continuousOn_const.mul s₁c
  have nc : ContinuousOn n (Icc a b) :=
    (sm.continuous_second.mul tc).sub (sm.continuous_first.mul t₁c)
  have dc : ContinuousOn den (Icc a b) := tc.pow _
  have dn (x : ℝ) (hx : x ∈ Icc a b) : den x ≠ 0 := pow_ne_zero _ (tn x hx)
  have s₂c : ContinuousOn s₂ (Icc a b) := nc.div dc dn
  have t₂c : ContinuousOn t₂ (Icc a b) := continuousOn_const.mul s₂c
  have n₁c : ContinuousOn n₁ (Icc a b) :=
    ((qc₃.mul tc).add (sm.continuous_second.mul t₁c)).sub
      ((sm.continuous_second.mul t₁c).add (sm.continuous_first.mul t₂c))
  have den₁c : ContinuousOn den₁ (Icc a b) := (continuousOn_const.mul tc).mul t₁c
  have s₃c : ContinuousOn s₃ (Icc a b) :=
    ((n₁c.mul dc).sub (nc.mul den₁c)).div (dc.pow _) (fun x hx => pow_ne_zero _ (dn x hx))
  have sd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt s (s₁ x) x :=
    (sm.deriv_f x hx).sqrt (pos x (Ioo_subset_Icc_self hx)).ne'
  have td (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt t (t₁ x) x :=
    (sd x hx).const_mul 2
  have s₁d (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt s₁ (s₂ x) x :=
    (sm.deriv_first x hx).div (td x hx) (tn x (Ioo_subset_Icc_self hx))
  refine ⟨s₁, s₂, s₃, ⟨sc, s₁c, s₂c, sd, s₁d⟩, s₃c, ?_⟩
  intro x hx
  have t₁d : HasDerivAt t₁ (t₂ x) x := (s₁d x hx).const_mul 2
  have nd : HasDerivAt n (n₁ x) x :=
    ((qd₃ x hx).mul (td x hx)).sub ((sm.deriv_first x hx).mul t₁d)
  have dend : HasDerivAt den (den₁ x) x := by
    simpa [den, den₁, mul_left_comm, mul_comm] using (td x hx).pow 2
  exact nd.div dend (dn x (Ioo_subset_Icc_self hx))

/-- Math Workspace anchor: h-4b467962e3d99391
The source coordinate has a positive first derivative and three continuous jets on the interval. -/
theorem stationaryCoordinate_regular {φ : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b c κ : ℝ}
    (phase : ClosedIntervalDerivatives φ d 5 a b) (hc : c ∈ Ioo a b)
    (singular : ∀ x ∈ Icc a b, d 1 x = 0 ↔ x = c)
    (sign : κ = -1 ∨ κ = 1) (curved : κ * d 2 c = |d 2 c|) (nondegenerate : d 2 c ≠ 0) :
    let u := stationaryCoordinate (d 2) κ c
    ∃ u₁ u₂ u₃, C2OnInterval u u₁ u₂ a b ∧ ContinuousOn u₃ (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivAt u₂ (u₃ x) x) ∧
      (∀ x ∈ Icc a b, 0 < u₁ x) ∧ u₁ c = Real.sqrt |d 2 c| ∧
      (∀ x ∈ Icc a b, φ x = φ c + κ * u x ^ 2 / 2) := by
  let u := stationaryCoordinate (d 2) κ c
  let q := phaseCoefficient (d 2) κ c
  have c2 : C2OnInterval φ (d 1) (d 2) a b := by
    have h0 := phase.continuous 0 (by decide)
    have hd := phase.next 0 (by decide)
    rw [phase.value] at h0 hd
    exact ⟨h0, phase.continuous 1 (by decide), phase.continuous 2 (by decide),
      hd, phase.next 1 (by decide)⟩
  have ccurved : 0 < κ * d 2 c := curved.symm ▸ abs_pos.mpr nondegenerate
  have qpos : ∀ x ∈ Icc a b, 0 < q x := coefficient_positive c2 hc singular ccurved
  have hcm := Ioo_subset_Icc_self hc
  have k2 : κ * κ = 1 := by rcases sign with rfl | rfl <;> norm_num
  let w (n : ℕ) (r : ℝ) := 2 * κ * (1 - r) * r ^ n
  have wcont (n : ℕ) : Continuous (w n) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).mul (continuous_id.pow n)
  let Q (n : ℕ) := segmentAverage (d (n + 2)) (w n) c
  have Qc (n : ℕ) (hn : n ≤ 3) : ContinuousOn (Q n) (Icc a b) :=
    segmentAverage_continuousOn (phase.continuous (n + 2) (by omega)) (wcont n) hcm
  have Qd (n : ℕ) (hn : n < 3) (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (Q n) (Q (n + 1) x) x :=
    by
      simpa only [Q, w, pow_succ, mul_assoc] using
        segmentAverage_deriv (phase.continuous (n + 2) (by omega))
          (phase.continuous (n + 2 + 1) (by omega)) (phase.next (n + 2) (by omega)) (wcont n) hc hx
  have Qzero : Q 0 = q := by
    simp only [Q, w, pow_zero, mul_one]
    rfl
  have Qsm : C2OnInterval q (Q 1) (Q 2) a b := by
    rw [← Qzero]
    exact ⟨Qc 0 (by decide), Qc 1 (by decide), Qc 2 (by decide), Qd 0 (by decide), Qd 1 (by decide)⟩
  obtain ⟨s₁, s₂, s₃, ssm, s₃c, s₂d⟩ := sqrt_jet Qsm (Qc 3 (by decide)) (Qd 2 (by decide)) qpos
  let s := fun x => Real.sqrt (q x)
  let δ := fun x => x - c
  let u₁ := fun x => s x + δ x * s₁ x
  let u₂ := fun x => 2 * s₁ x + δ x * s₂ x
  let u₃ := fun x => 3 * s₂ x + δ x * s₃ x
  have δc : Continuous δ := continuous_id.sub continuous_const
  have δd (x : ℝ) : HasDerivAt δ 1 x := (hasDerivAt_id x).sub_const c
  have usm : C2OnInterval u u₁ u₂ a b := by
    refine ⟨δc.continuousOn.mul ssm.continuous_f,
      ssm.continuous_f.add (δc.continuousOn.mul ssm.continuous_first),
      (continuousOn_const.mul ssm.continuous_first).add (δc.continuousOn.mul ssm.continuous_second),
      ?_, ?_⟩
    · intro x hx
      simpa [u, stationaryCoordinate, u₁, q, s, δ, add_comm] using (δd x).mul (ssm.deriv_f x hx)
    · intro x hx
      convert (ssm.deriv_f x hx).add ((δd x).mul (ssm.deriv_first x hx)) using 1
      simp only [u₂, one_mul]
      ring
  have u₃c : ContinuousOn u₃ (Icc a b) :=
    (continuousOn_const.mul ssm.continuous_second).add (δc.continuousOn.mul s₃c)
  have u₃d (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt u₂ (u₃ x) x := by
    convert ((ssm.deriv_first x hx).const_mul 2).add ((δd x).mul (s₂d x hx)) using 1
    simp only [u₃, one_mul]
    ring
  have u₁c : u₁ c = Real.sqrt |d 2 c| := by
    simp [u₁, s, δ, q, phaseCoefficient_center, curved]
  have stat := (singular c hcm).2 rfl
  have phase_id (x : ℝ) (hx : x ∈ Icc a b) : φ x = φ c + κ * u x ^ 2 / 2 := by
    have taylor := phaseCoefficient_factor c2 hc hx stat (κ := κ)
    have square : u x ^ 2 = q x * (x - c) ^ 2 := by
      change ((x - c) * Real.sqrt (q x)) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt (qpos x hx).le, mul_comm]
    rw [square,
      show κ * (q x * (x - c) ^ 2) / 2 = κ * (q x * (x - c) ^ 2 / 2) by ring]
    rw [show q x * (x - c) ^ 2 / 2 = κ * (φ x - φ c) from taylor.symm, ← mul_assoc, k2]
    ring
  have deq_interior : EqOn (d 1) (fun x => κ * u x * u₁ x) (Ioo a b) := by
    intro x hx
    have du : HasDerivAt (fun y => φ c + κ * u y ^ 2 / 2) (κ * u x * u₁ x) x := by
      convert ((((usm.deriv_f x hx).pow 2).const_mul κ).div_const 2).const_add (φ c) using 1
      ring
    have eventually_phase := eventually_of_mem (Icc_mem_nhds hx.1 hx.2) phase_id
    exact (c2.deriv_f x hx).unique (du.congr_of_eventuallyEq eventually_phase)
  have drc : ContinuousOn (fun x => κ * u x * u₁ x) (Icc a b) :=
    (continuousOn_const.mul usm.continuous_f).mul usm.continuous_first
  have ab := hc.1.trans hc.2
  have deq : EqOn (d 1) (fun x => κ * u x * u₁ x) (Icc a b) := by
    rw [← closure_Ioo ab.ne] at drc ⊢
    have start := c2.continuous_first
    rw [← closure_Ioo ab.ne] at start
    exact deq_interior.of_subset_closure start drc subset_closure subset_rfl
  obtain ⟨left, right⟩ := normalized_slope c2 hc singular ccurved
  have u₁pos (x : ℝ) (hx : x ∈ Icc a b) : 0 < u₁ x := by
    have equal : κ * d 1 x = u x * u₁ x := by
      rw [deq hx, ← mul_assoc, ← mul_assoc, k2, one_mul]
    have sqrtpos : 0 < Real.sqrt (q x) := Real.sqrt_pos.mpr (qpos x hx)
    rcases lt_trichotomy x c with low | middle | high
    · have uneg : u x < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr low) sqrtpos
      have neg := left x hx low
      rw [equal] at neg
      exact pos_of_mul_neg_right neg uneg.le
    · subst x
      exact u₁c.symm ▸ Real.sqrt_pos.mpr (abs_pos.mpr nondegenerate)
    · have upos : 0 < u x := mul_pos (sub_pos.mpr high) sqrtpos
      have pos := right x hx high
      rw [equal] at pos
      exact pos_of_mul_pos_right pos upos.le
  exact ⟨u₁, u₂, u₃, usm, u₃c, u₃d, u₁pos, u₁c, phase_id⟩

end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary

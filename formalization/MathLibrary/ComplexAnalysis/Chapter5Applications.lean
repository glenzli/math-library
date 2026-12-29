import MathLibrary.ComplexAnalysis.Chapter5Identity
import MathLibrary.ComplexAnalysis.Chapter5ZeroArithmetic
import MathLibrary.ComplexAnalysis.Chapter5ZeroExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Zeros accumulating at the boundary and failure of continuation there -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Set
open scoped Topology

/-- Math Workspace anchor: h-35a5acb93f292c43
The holomorphic function with zeros accumulating at the boundary point `1`. -/
noncomputable def unitDiskBoundarySine (z : ℂ) : ℂ := Complex.sin ((Real.pi : ℂ) / (1 - z))

/-- Math Workspace anchor: h-35a5acb93f292c43 -/
noncomputable def boundarySineZero (n : ℕ) : ℂ := 1 - (n : ℂ)⁻¹

private theorem one_sub_ne_zero_of_mem_unitDisk {z : ℂ} (hz : z ∈ ball 0 1) : 1 - z ≠ 0 := by
  have h₁ : (1 : ℂ) ∉ ball 0 1 := by simp
  exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz h₁).symm

/-- Math Workspace anchor: h-35a5acb93f292c43 -/
theorem unitDiskBoundarySine_holomorphic : DifferentiableOn ℂ unitDiskBoundarySine (ball 0 1) := by
  have h : DifferentiableOn ℂ (fun z : ℂ => (Real.pi : ℂ) / (1 - z)) (ball 0 1) :=
    (differentiableOn_const _).div (differentiable_id.const_sub 1).differentiableOn
      (fun _ hz => one_sub_ne_zero_of_mem_unitDisk hz)
  exact Complex.differentiable_sin.comp_differentiableOn h

private theorem one_sub_inv_real_mem_unitDisk {t : ℝ} (ht : 1 ≤ t) :
    ((1 - t⁻¹ : ℝ) : ℂ) ∈ ball 0 1 := by
  have ht₀ := zero_lt_one.trans_le ht
  have hn : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr ((inv_le_one₀ ht₀).mpr ht)
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  linarith [inv_pos.mpr ht₀]

/-- Math Workspace anchor: h-35a5acb93f292c43 -/
theorem boundarySineZero_mem_unitDisk {n : ℕ} (hn : 0 < n) : boundarySineZero n ∈ ball 0 1 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa [boundarySineZero] using one_sub_inv_real_mem_unitDisk hn₁

/-- Math Workspace anchor: h-35a5acb93f292c43 -/
theorem boundarySineZero_is_zero (n : ℕ) : unitDiskBoundarySine (boundarySineZero n) = 0 := by
  rw [unitDiskBoundarySine, boundarySineZero, sub_sub_cancel, div_inv_eq_mul]
  exact Complex.sin_eq_zero_iff.mpr ⟨n, by push_cast; ring⟩

/-- Math Workspace anchor: h-35a5acb93f292c43
These positive integer indices exhaust the zeros of the actual sine expression in the disk. -/
theorem unitDiskBoundarySine_zero_iff {z : ℂ} (hz : z ∈ ball 0 1) :
    unitDiskBoundarySine z = 0 ↔ ∃ n : ℕ, 0 < n ∧ z = boundarySineZero n := by
  constructor
  · intro hf
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hf
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul := (div_eq_iff (one_sub_ne_zero_of_mem_unitDisk hz)).mp hk
    have hk₀ : (k : ℂ) ≠ 0 := by
      intro h
      simp [h, hπ] at hmul
    have hprod : (1 - z) * (k : ℂ) = 1 := by
      apply (mul_right_inj' hπ).mp
      calc
        (Real.pi : ℂ) * ((1 - z) * k) = (k : ℂ) * Real.pi * (1 - z) := by ring
        _ = (Real.pi : ℂ) * 1 := by rw [← hmul, mul_one]
    have he : 1 - z = (k : ℂ)⁻¹ := by simpa only [one_div] using (eq_div_iff hk₀).mpr hprod
    have hz_k : z = 1 - (k : ℂ)⁻¹ := by linear_combination -he
    have hkpos : 0 < k := by
      by_contra! h
      have ki : k ≠ 0 := Int.cast_ne_zero.mp hk₀
      have hkr : (k : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne h ki
      have hzinv : z.re = 1 - (k : ℝ)⁻¹ := by
        have hc : z = ((1 - (k : ℝ)⁻¹ : ℝ) : ℂ) := by simpa using hz_k
        rw [hc, Complex.ofReal_re]
      rw [mem_ball_zero_iff] at hz
      linarith [Complex.re_le_norm z, inv_neg''.mpr hkr]
    have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
    have hcast' : (k.toNat : ℂ) = (k : ℂ) := by exact_mod_cast hcast
    exact ⟨k.toNat, by omega, by rw [boundarySineZero, hcast', hz_k]⟩
  · rintro ⟨n, _, rfl⟩
    exact boundarySineZero_is_zero n

/-- Math Workspace anchor: h-35a5acb93f292c43 -/
theorem boundarySineZero_tendsto : Tendsto boundarySineZero atTop (𝓝 1) := by
  simpa [boundarySineZero] using tendsto_const_nhds.sub
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ) : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0))

private theorem boundarySineZero_eventually_ne_one : ∀ᶠ n in atTop, boundarySineZero n ≠ 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  intro h
  have hi : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  apply hi
  dsimp [boundarySineZero] at h
  linear_combination -h

/-- Math Workspace anchor: h-35a5acb93f292c43
The boundary point `1` is the unique accumulation point in the entire complex plane. -/
theorem unitDiskBoundarySine_accPt_iff (a : ℂ) :
    AccPt a (𝓟 {z ∈ ball 0 1 | unitDiskBoundarySine z = 0}) ↔ a = 1 := by
  constructor
  · intro ha
    by_contra hne
    let δ := dist a (1 : ℂ) / 2
    have hδ : 0 < δ := half_pos (dist_pos.mpr hne)
    obtain ⟨N, htail⟩ := eventually_atTop.mp
      (boundarySineZero_tendsto.eventually (ball_mem_nhds (1 : ℂ) hδ))
    have hn : ∀ᶠ z in 𝓝[≠] a, z ∈ ball a δ :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hδ)
    have hpre : AccPt a (𝓟 (boundarySineZero '' Iio N)) := by
      apply accPt_iff_frequently_nhdsNE.mpr
      refine ((accPt_iff_frequently_nhdsNE.mp ha).and_eventually hn).mono fun z ⟨hz, hza⟩ => ?_
      obtain ⟨n, _, rfl⟩ := (unitDiskBoundarySine_zero_iff hz.1).mp hz.2
      refine ⟨n, ?_, rfl⟩
      by_contra! hN
      have hN' : N ≤ n := le_of_not_gt (show ¬ n < N from hN)
      have htriangle := dist_triangle a (boundarySineZero n) (1 : ℂ)
      have h₁ : dist (boundarySineZero n) a < δ := hza
      have h₂ : dist (boundarySineZero n) 1 < δ := htail n hN'
      rw [dist_comm a (boundarySineZero n)] at htriangle
      dsimp [δ] at h₁ h₂
      linarith
    exact (Set.Infinite.of_accPt hpre) ((finite_Iio N).image boundarySineZero)
  · rintro rfl
    apply accPt_of_eventually_mem_ne_tendsto boundarySineZero_tendsto ?_ boundarySineZero_eventually_ne_one
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact ⟨boundarySineZero_mem_unitDisk (by omega), boundarySineZero_is_zero n⟩

/-- Math Workspace anchor: h-626467982695af65
The points used in the paired answer between successive zeros. -/
noncomputable def boundarySineBetweenZero (n : ℕ) : ℂ := ((1 - ((n : ℝ) + 1 / 2)⁻¹ : ℝ) : ℂ)

/-- Math Workspace anchor: h-626467982695af65 -/
theorem boundarySineBetweenZero_mem_unitDisk {n : ℕ} (hn : 1 ≤ n) : boundarySineBetweenZero n ∈ ball 0 1 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact one_sub_inv_real_mem_unitDisk (by linarith)

/-- Math Workspace anchor: h-626467982695af65 -/
theorem boundarySineBetweenZero_tendsto : Tendsto boundarySineBetweenZero atTop (𝓝 1) := by
  have ha : Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) atTop atTop := by
    exact tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 1 / 2)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ha)
  simpa only [Function.comp_def, ofReal_one] using continuous_ofReal.continuousAt.tendsto.comp hr

/-- Math Workspace anchor: h-626467982695af65 -/
theorem boundarySineBetweenZero_value (n : ℕ) : unitDiskBoundarySine (boundarySineBetweenZero n) = (-1 : ℂ) ^ n := by
  have harg : (Real.pi : ℂ) / (1 - boundarySineBetweenZero n) = ((Real.pi / 2 + n * Real.pi : ℝ) : ℂ) := by
    rw [boundarySineBetweenZero]
    push_cast
    rw [sub_sub_cancel, div_inv_eq_mul]
    ring
  rw [unitDiskBoundarySine, harg, ← ofReal_sin, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  norm_cast

/-- Math Workspace anchor: h-35a5acb93f292c43 -/
theorem unitDiskBoundarySine_at_third : unitDiskBoundarySine (1 / 3) = -1 := by
  have h : boundarySineBetweenZero 1 = 1 / 3 := by norm_num [boundarySineBetweenZero]
  simpa only [h, pow_one] using boundarySineBetweenZero_value 1

/-- Math Workspace anchor: h-35a5acb93f292c43 -/
theorem unitDiskBoundarySine_identity_counterexample :
    IsConnected (ball (0 : ℂ) 1) ∧ DifferentiableOn ℂ unitDiskBoundarySine (ball 0 1) ∧
      (∀ a, AccPt a (𝓟 {z ∈ ball 0 1 | unitDiskBoundarySine z = 0}) ↔ a = 1) ∧
      (1 : ℂ) ∉ ball 0 1 ∧ ¬ EqOn unitDiskBoundarySine 0 (ball 0 1) := by
  refine ⟨(convex_ball _ _).isConnected ⟨0, mem_ball_self zero_lt_one⟩, unitDiskBoundarySine_holomorphic,
    unitDiskBoundarySine_accPt_iff, by simp, fun h => ?_⟩
  have hpt : (1 / 3 : ℂ) ∈ ball 0 1 := by norm_num [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
  have hval := h hpt
  change unitDiskBoundarySine (1 / 3) = 0 at hval
  rw [unitDiskBoundarySine_at_third] at hval
  norm_num at hval

/-- Math Workspace anchor: h-626467982695af65
No open disk centered at the boundary point carries a holomorphic extension agreeing on the
actual intersection. -/
theorem unitDiskBoundarySine_no_extension {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 1 ρ) ∧
      EqOn G unitDiskBoundarySine (ball 1 ρ ∩ ball 0 1) := by
  rintro ⟨G, hG, he⟩
  have hz : EqOn G 0 (ball 1 ρ) := by
    apply holomorphic_eqOn_of_tendsto_eventually_eq (a := 1) (u := boundarySineZero)
      isOpen_ball (convex_ball _ _).isPreconnected hG (differentiableOn_const (0 : ℂ)) (mem_ball_self hρ)
      boundarySineZero_tendsto boundarySineZero_eventually_ne_one
    filter_upwards [boundarySineZero_tendsto.eventually (ball_mem_nhds _ hρ), eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    exact ⟨hn, (he ⟨hn, boundarySineZero_mem_unitDisk (by omega)⟩).trans (boundarySineZero_is_zero n)⟩
  obtain ⟨n, hn, hn₁⟩ := ((boundarySineBetweenZero_tendsto.eventually (ball_mem_nhds _ hρ)).and
    (eventually_ge_atTop (1 : ℕ))).exists
  have h := he ⟨hn, boundarySineBetweenZero_mem_unitDisk hn₁⟩
  rw [hz hn, boundarySineBetweenZero_value] at h
  exact pow_ne_zero n (neg_ne_zero.mpr one_ne_zero) h.symm

end MathLibrary.ComplexAnalysis

import MathLibrary.ComplexAnalysis.Chapter7Laurent

/-! # Absolute convergence on closed subannuli and coefficient uniqueness -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped ENNReal NNReal Topology

theorem laurentTerms_tendsto_zero {u : ℕ → ℂ} {L : ℂ}
    (h : Tendsto (fun N => ∑ k ∈ Finset.range N, u k) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 0) := by
  simpa only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self]
    using (h.comp (tendsto_add_atTop_nat 1)).sub h

private theorem laurentOrdinaryTerms_bounded {u : ℕ → ℂ} {L : ℂ}
    (h : Tendsto (fun N => ∑ k ∈ Finset.range N, u k) atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖u k‖ ≤ M := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto u (laurentTerms_tendsto_zero h)).exists_norm_le
  exact ⟨M, (norm_nonneg (u 0)).trans (hM _ (mem_range_self 0)), fun k => hM _ (mem_range_self k)⟩

private theorem laurentPositiveTerm_rescale (a z : ℂ) (c : ℤ → ℂ) {β : ℝ} (hβ : 0 < β)
    (k : ℕ) :
    ‖laurentTerm a c z k‖ = ‖laurentTerm a c (a + (β : ℂ)) k‖ * (‖z - a‖ / β) ^ k := by
  have hn : ‖(β : ℂ)‖ = β := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
  simp only [laurentTerm, norm_mul, zpow_natCast, norm_pow, add_sub_cancel_left, hn, div_pow]
  rw [mul_assoc, ← mul_div_assoc (β ^ k), mul_div_cancel_left₀ _ (pow_ne_zero _ hβ.ne')]

private theorem laurentNegativeTerm_rescale (a z : ℂ) (c : ℤ → ℂ) {α : ℝ} (hα : 0 < α)
    (hz : 0 < ‖z - a‖) (k : ℕ) :
    ‖laurentTerm a c z (Int.negSucc k)‖ =
      ‖laurentTerm a c (a + (α : ℂ)) (Int.negSucc k)‖ * (α / ‖z - a‖) ^ (k + 1) := by
  have hn : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
  simp only [laurentTerm, norm_mul, show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg,
    zpow_natCast, norm_inv, norm_pow, add_sub_cancel_left, hn, div_pow]
  field_simp [hα.ne', hz.ne']

private theorem annulus_sample {a : ℂ} {r ρ : ℝ≥0} {R : ℝ≥0∞}
    (hρ₁ : r < ρ) (hρ₂ : (ρ : ℝ≥0∞) < R) :
    a + ((ρ : ℝ) : ℂ) ∈ centeredAnnulus a r R :=
  sphere_subset_centeredAnnulus hρ₁ hρ₂ (by simp [mem_sphere_iff_norm, Complex.norm_real])

/-- Two geometric majorants for an ordinary Laurent representation on a closed subannulus. -/
theorem laurentRepresents_geometric_bounds {f : ℂ → ℂ} {a : ℂ} {c : ℤ → ℂ}
    {r s t : ℝ≥0} {R : ℝ≥0∞} (hc : LaurentRepresents f a (centeredAnnulus a r R) c)
    (hs : r < s) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < R) :
    ∃ bPlus bMinus : ℕ → ℝ, Summable bPlus ∧ Summable bMinus ∧
      ∀ (k : ℕ) (z : ℂ), z ∈ closedBall a t \ ball a s →
        ‖laurentTerm a c z k‖ ≤ bPlus k ∧ ‖laurentTerm a c z (Int.negSucc k)‖ ≤ bMinus k := by
  obtain ⟨α, hα₁, hα₂⟩ := exists_between hs
  obtain ⟨β, hβ₁, hβ₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  have hβt : t < β := ENNReal.coe_lt_coe.mp hβ₁
  have hαR : (α : ℝ≥0∞) < R := (ENNReal.coe_lt_coe.mpr (hα₂.trans_le hst)).trans ht
  have hrβ : r < β := lt_trans (hs.trans_le hst) hβt
  have hα : (0 : ℝ) < α := NNReal.coe_pos.mpr ((zero_le r).trans_lt hα₁)
  have hβ : (0 : ℝ) < β := NNReal.coe_pos.mpr ((zero_le t).trans_lt hβt)
  have hs₀ : (0 : ℝ) < s := hα.trans (NNReal.coe_lt_coe.mpr hα₂)
  obtain ⟨_, _, hp, _, _⟩ := hc _ (annulus_sample hrβ hβ₂)
  obtain ⟨_, _, _, hn, _⟩ := hc _ (annulus_sample hα₁ hαR)
  obtain ⟨P, hP₀, hP⟩ := laurentOrdinaryTerms_bounded hp
  obtain ⟨Q, hQ₀, hQ⟩ := laurentOrdinaryTerms_bounded hn
  have hplus := summable_geometric_of_lt_one (div_nonneg t.2 hβ.le)
    ((div_lt_one hβ).mpr (NNReal.coe_lt_coe.mpr hβt))
  have hminus := summable_geometric_of_lt_one (div_nonneg α.2 hs₀.le)
    ((div_lt_one hs₀).mpr (NNReal.coe_lt_coe.mpr hα₂))
  have hplusSum : Summable (fun k : ℕ => P * ((t : ℝ) / β) ^ k) := hplus.mul_left P
  have hminusSum : Summable (fun k : ℕ => Q * ((α : ℝ) / s) ^ (k + 1)) :=
    (summable_nat_add_iff 1).2 (hminus.mul_left Q)
  refine ⟨_, _, hplusSum, hminusSum, ?_⟩
  intro k z hz
  have hs' : (s : ℝ) ≤ ‖z - a‖ := not_lt.mp (fun hn => hz.2 (mem_ball_iff_norm.mpr hn))
  have ht' : ‖z - a‖ ≤ (t : ℝ) := by simpa only [mem_closedBall, dist_eq_norm] using hz.1
  have hz₀ : 0 < ‖z - a‖ := hs₀.trans_le hs'
  have hplus' : (‖z - a‖ / (β : ℝ)) ^ k ≤ ((t : ℝ) / β) ^ k :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hβ.le) (div_le_div_of_nonneg_right ht' hβ.le) _
  have hminus' : ((α : ℝ) / ‖z - a‖) ^ (k + 1) ≤ ((α : ℝ) / s) ^ (k + 1) :=
    pow_le_pow_left₀ (div_nonneg α.2 hz₀.le) (div_le_div_of_nonneg_left α.2 hs₀ hs') _
  constructor
  · rw [laurentPositiveTerm_rescale a z c hβ k]
    exact mul_le_mul (hP k) hplus' (by positivity) hP₀
  · rw [laurentNegativeTerm_rescale a z c hα hz₀ k]
    exact mul_le_mul (hQ k) hminus' (by positivity) hQ₀

/-- Both series of term norms converge uniformly on every closed subannulus. -/
theorem LaurentRepresents.uniformlyOn_norm {f : ℂ → ℂ} {a : ℂ} {c : ℤ → ℂ}
    {r s t : ℝ≥0} {R : ℝ≥0∞} (hc : LaurentRepresents f a (centeredAnnulus a r R) c)
    (hs : r < s) (hst : s ≤ t) (ht : (t : ℝ≥0∞) < R) :
    TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, ‖laurentTerm a c z k‖)
      (fun z => ∑' k : ℕ, ‖laurentTerm a c z k‖) atTop (closedBall a t \ ball a s) ∧
    TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, ‖laurentTerm a c z (Int.negSucc k)‖)
      (fun z => ∑' k : ℕ, ‖laurentTerm a c z (Int.negSucc k)‖) atTop (closedBall a t \ ball a s) := by
  obtain ⟨_, _, hp, hn, hb⟩ := laurentRepresents_geometric_bounds hc hs hst ht
  exact ⟨tendstoUniformlyOn_tsum_nat hp (fun k z hz => by simpa using (hb k z hz).1),
    tendstoUniformlyOn_tsum_nat hn (fun k z hz => by simpa using (hb k z hz).2)⟩

/-- Ordinary Laurent convergence on the annulus implies a genuine sum over integer indices. -/
theorem LaurentRepresents.hasSum {f : ℂ → ℂ} {a z : ℂ} {c : ℤ → ℂ}
    {r : ℝ≥0} {R : ℝ≥0∞} (hc : LaurentRepresents f a (centeredAnnulus a r R) c)
    (hz : z ∈ centeredAnnulus a r R) :
    HasSum (laurentTerm a c z) (f z) := by
  let ρ := ‖z - a‖₊
  have hρ₁ : r < ρ := NNReal.coe_lt_coe.mp (mem_centeredAnnulus.mp hz).1
  have hρ₂ : (ρ : ℝ≥0∞) < R := (mem_centeredAnnulus.mp hz).2
  obtain ⟨_, _, hp, hn, hb⟩ := laurentRepresents_geometric_bounds hc hρ₁ le_rfl hρ₂
  have hz' : z ∈ closedBall a ρ \ ball a ρ := by simp [ρ]
  obtain ⟨u, v, hu, hv, huv⟩ := hc z hz
  have hu' : Summable (fun k : ℕ => laurentTerm a c z k) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (hb k z hz').1) hp).of_norm
  have hv' : Summable (fun k : ℕ => laurentTerm a c z (Int.negSucc k)) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (hb k z hz').2) hn).of_norm
  rw [← huv]
  exact (hu'.hasSum_iff_tendsto_nat.mpr hu).of_nat_of_neg_add_one (hv'.hasSum_iff_tendsto_nat.mpr hv)

private theorem laurent_normalizedCircleIntegral_moment {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (c : ℤ → ℂ) (n k : ℤ) :
    (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, ρ), laurentTerm a c ζ k * (ζ - a) ^ (-n - 1) =
      if k = n then c n else 0 := by
  have he : Set.EqOn (fun ζ => laurentTerm a c ζ k * (ζ - a) ^ (-n - 1))
      (fun ζ => c k * (ζ - a) ^ (k - n - 1)) (sphere a ρ) := by
    intro ζ hζ
    have hζa := norm_pos_iff.mp ((mem_sphere_iff_norm.mp hζ).symm ▸ hρ)
    simp only [laurentTerm, mul_assoc, ← zpow_add₀ hζa, show k + (-n - 1) = k - n - 1 by omega]
  rw [circleIntegral.integral_congr hρ.le he, circleIntegral.integral_const_mul]
  have h := normalizedCircleIntegral_centered_zpow a hρ (k - n - 1)
  simp only [smul_eq_mul] at h ⊢
  rw [mul_left_comm, h]
  split_ifs with hk hn hn
  · simp [hn]
  · omega
  · omega
  · exact mul_zero _

/-- Integrating the Laurent series of any ordinary representation recovers its coefficients. -/
theorem laurentCircleCoefficient_eq_of_represents {f : ℂ → ℂ} {a : ℂ} {c : ℤ → ℂ}
    {r ρ : ℝ≥0} {R : ℝ≥0∞} (hc : LaurentRepresents f a (centeredAnnulus a r R) c)
    (hρ₁ : r < ρ) (hρ₂ : (ρ : ℝ≥0∞) < R) (n : ℤ) :
    laurentCircleCoefficient f a ρ n = c n := by
  obtain ⟨p, q, hp, hq, hb⟩ := laurentRepresents_geometric_bounds hc hρ₁ le_rfl hρ₂
  have hρ : (0 : ℝ) < ρ := NNReal.coe_pos.mpr ((zero_le r).trans_lt hρ₁)
  let D : ℤ → ℝ
    | Int.ofNat k => p k
    | Int.negSucc k => q k
  have hD : Summable D := Summable.of_nat_of_neg_add_one hp hq
  let F : ℤ → ℂ → ℂ := fun k ζ => laurentTerm a c ζ k * (ζ - a) ^ (-n - 1)
  have hne : ∀ ζ ∈ sphere a ρ, ζ - a ≠ 0 :=
    fun ζ hζ => norm_pos_iff.mp ((mem_sphere_iff_norm.mp hζ).symm ▸ hρ)
  have ht (k : ℤ) : ContinuousOn (fun ζ : ℂ => (ζ - a) ^ k) (sphere a ρ) :=
    (((differentiable_id.sub_const a).differentiableOn).zpow (Or.inl hne)).continuousOn
  have hF (k : ℤ) : ContinuousOn (F k) (sphere a ρ) :=
    (continuousOn_const.mul (ht k)).mul (ht _)
  have hb' (k : ℤ) (ζ : ℂ) (hζ : ζ ∈ sphere a ρ) :
      ‖F k ζ‖ ≤ D k * (ρ : ℝ) ^ (-n - 1) := by
    have hζ' : ζ ∈ closedBall a ρ \ ball a ρ := ⟨sphere_subset_closedBall hζ, fun h =>
      sphere_disjoint_ball.ne_of_mem hζ h rfl⟩
    change ‖laurentTerm a c ζ k * (ζ - a) ^ (-n - 1)‖ ≤ _
    rw [norm_mul, norm_zpow, mem_sphere_iff_norm.mp hζ]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg ρ.2 _)
    cases k with
    | ofNat k => exact (hb k ζ hζ').1
    | negSucc k => exact (hb k ζ hζ').2
  have hsum (ζ : ℂ) (hζ : ζ ∈ sphere a ρ) :
      HasSum (fun k => F k ζ) (f ζ * (ζ - a) ^ (-n - 1)) :=
    (hc.hasSum (sphere_subset_centeredAnnulus hρ₁ hρ₂ hζ)).mul_right _
  have h := normalizedCircleIntegral_hasSum_of_bound hρ.le hF (hD.mul_right _) hb' hsum
  have hmoment : (fun k => (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, (ρ : ℝ)), F k ζ) =
      (fun k => if k = n then c n else 0) := funext (laurent_normalizedCircleIntegral_moment hρ c n)
  rw [hmoment] at h
  exact h.unique (hasSum_ite_eq n (c n))

/-- Math Workspace anchor: h-1687ea180c828d1b
The Laurent theorem, including the formula on every admissible circle and uniform absolute
convergence of both halves on every closed subannulus. -/
theorem laurentExpansion_on_annulus {f : ℂ → ℂ} {a : ℂ} {r : ℝ≥0} {R : ℝ≥0∞}
    (hr : (r : ℝ≥0∞) < R) (hf : DifferentiableOn ℂ f (centeredAnnulus a r R)) :
    ∃! c : ℤ → ℂ, LaurentRepresents f a (centeredAnnulus a r R) c ∧
      (∀ ρ : ℝ≥0, r < ρ → (ρ : ℝ≥0∞) < R → ∀ n,
        c n = (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(a, (ρ : ℝ)), f ζ / (ζ - a) ^ (n + 1)) ∧
      ∀ s t : ℝ≥0, r < s → s ≤ t → (t : ℝ≥0∞) < R →
        TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, ‖laurentTerm a c z k‖)
          (fun z => ∑' k : ℕ, ‖laurentTerm a c z k‖) atTop (closedBall a t \ ball a s) ∧
        TendstoUniformlyOn (fun N z => ∑ k ∈ Finset.range N, ‖laurentTerm a c z (Int.negSucc k)‖)
          (fun z => ∑' k : ℕ, ‖laurentTerm a c z (Int.negSucc k)‖) atTop (closedBall a t \ ball a s) := by
  obtain ⟨ρ, hρ₁, hρ₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have hρ := ENNReal.coe_lt_coe.mp hρ₁
  have hc : LaurentRepresents f a (centeredAnnulus a r R) (laurentCircleCoefficient f a ρ) :=
    fun _ hz => LaurentSumsAt.of_hasSum (laurentCircleCoefficient_hasSum hf hρ hρ₂ hz)
  refine ⟨_, ⟨hc, ?_, fun _ _ hs hst ht => hc.uniformlyOn_norm hs hst ht⟩, ?_⟩
  · intro σ hσ₁ hσ₂ n
    rw [← laurentCircleCoefficient_eq_div]
    exact laurentCircleCoefficient_radius_independent hf hρ hρ₂ hσ₁ hσ₂ n
  · exact fun d hd => funext fun n => (laurentCircleCoefficient_eq_of_represents hd.1 hρ hρ₂ n).symm

end MathLibrary.ComplexAnalysis

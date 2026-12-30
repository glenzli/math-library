import MathLibrary.ComplexAnalysis.Chapter5Zeros
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Isolated, removable, and pole singularities on punctured disks -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Function Metric Set
open scoped Topology

/-- The open disk with its center removed. -/
def puncturedDisk (a : ℂ) (r : ℝ) : Set ℂ := ball a r \ {a}

theorem mem_puncturedDisk_iff {a z : ℂ} {r : ℝ} :
    z ∈ puncturedDisk a r ↔ 0 < ‖z - a‖ ∧ ‖z - a‖ < r := by
  simp only [puncturedDisk, mem_diff, mem_ball, dist_eq_norm, mem_singleton_iff, norm_pos_iff, sub_ne_zero]
  exact and_comm

theorem puncturedDisk_subset_puncturedDisk {a : ℂ} {r s : ℝ} (h : r ≤ s) :
    puncturedDisk a r ⊆ puncturedDisk a s :=
  diff_subset_diff_left (ball_subset_ball h)

theorem puncturedDisk_mem_nhdsNE (a : ℂ) {r : ℝ} (hr : 0 < r) : puncturedDisk a r ∈ 𝓝[≠] a :=
  mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨ball a r, ball_mem_nhds _ hr, Subset.rfl⟩

/-- An excluded point with a punctured disk in the function's open domain of holomorphy. -/
def IsolatedSingularityOn (f : ℂ → ℂ) (U : Set ℂ) (a : ℂ) : Prop :=
  IsOpen U ∧ a ∉ U ∧ ∃ r > 0, puncturedDisk a r ⊆ U ∧ DifferentiableOn ℂ f (puncturedDisk a r)

/-- `F` is holomorphic on an open subdisk and agrees with `f` on the punctured subdisk. -/
def HolomorphicExtensionInDisk (f F : ℂ → ℂ) (a : ℂ) (R : ℝ) : Prop :=
  ∃ r ∈ Ioc 0 R, DifferentiableOn ℂ F (ball a r) ∧ EqOn F f (puncturedDisk a r)

def RemovableInDisk (f : ℂ → ℂ) (a : ℂ) (R : ℝ) : Prop :=
  ∃ F, HolomorphicExtensionInDisk f F a R

/-- A pole of positive order `m` has a holomorphic factor nonzero at the center. -/
def PoleOrderInDisk (f : ℂ → ℂ) (a : ℂ) (R : ℝ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ r ∈ Ioc 0 R, ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (ball a r) ∧ g a ≠ 0 ∧ EqOn f (fun z => (z - a) ^ (-(m : ℤ)) * g z) (puncturedDisk a r)

/-- An isolated singularity on a punctured disk is essential if neither finite extension nor a
pole factorization is possible. -/
def EssentialInDisk (f : ℂ → ℂ) (a : ℂ) (R : ℝ) : Prop :=
  0 < R ∧ DifferentiableOn ℂ f (puncturedDisk a R) ∧ ¬ RemovableInDisk f a R ∧ ¬ ∃ m, PoleOrderInDisk f a R m

theorem exists_subdisk_of_eventually {a : ℂ} {R : ℝ} (hR : 0 < R) {p : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝 a, p z) : ∃ r ∈ Ioc 0 R, ∀ z ∈ ball a r, p z := by
  obtain ⟨s, hs, h⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact ⟨min s R, ⟨lt_min hs hR, min_le_right _ _⟩, fun z hz => h z (ball_subset_ball (min_le_left _ _) hz)⟩

theorem exists_puncturedSubdisk_of_eventually {a : ℂ} {R : ℝ} (hR : 0 < R) {p : ℂ → Prop}
    (h : ∀ᶠ z in 𝓝[≠] a, p z) : ∃ r ∈ Ioc 0 R, ∀ z ∈ puncturedDisk a r, p z := by
  obtain ⟨r, hr, hb⟩ := exists_subdisk_of_eventually hR (eventually_nhdsWithin_iff.mp h)
  exact ⟨r, hr, fun z hz => hb z hz.1 hz.2⟩

theorem holomorphicExtensionInDisk_iff_eventuallyEq {f F : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R) :
    HolomorphicExtensionInDisk f F a R ↔ AnalyticAt ℂ F a ∧ F =ᶠ[𝓝[≠] a] f := by
  constructor
  · rintro ⟨r, hr, hF, he⟩
    have hp : ∀ᶠ z in 𝓝[≠] a, z ∈ puncturedDisk a r := puncturedDisk_mem_nhdsNE a hr.1
    exact ⟨hF.analyticAt (ball_mem_nhds a hr.1), hp.mono fun _ hz => he hz⟩
  · rintro ⟨hF, he⟩
    obtain ⟨r, hr, h⟩ := exists_subdisk_of_eventually hR
      (hF.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
    exact ⟨r, hr, fun z hz => (h z hz).1.differentiableAt.differentiableWithinAt,
      fun z hz => (h z hz.1).2 hz.2⟩

theorem HolomorphicExtensionInDisk.tendsto {f F : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (h : HolomorphicExtensionInDisk f F a R) : Tendsto f (𝓝[≠] a) (𝓝 (F a)) := by
  have hR : 0 < R := by obtain ⟨r, hr, _⟩ := h; exact hr.1.trans_le hr.2
  have ⟨hF, he⟩ := (holomorphicExtensionInDisk_iff_eventuallyEq hR).mp h
  exact (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he

theorem HolomorphicExtensionInDisk.center_eq {f F G : ℂ → ℂ} {a : ℂ} {R S : ℝ}
    (hF : HolomorphicExtensionInDisk f F a R) (hG : HolomorphicExtensionInDisk f G a S) : F a = G a :=
  tendsto_nhds_unique hF.tendsto hG.tendsto

/-- Math Workspace anchor: h-aa4161cbe237636a
A holomorphic function on a punctured disk is removable exactly when it is bounded on a
possibly smaller punctured disk. -/
theorem removableInDisk_iff_locallyBounded {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (puncturedDisk a R)) :
    RemovableInDisk f a R ↔ ∃ r ∈ Ioc 0 R, ∃ M ≥ 0, ∀ z ∈ puncturedDisk a r, ‖f z‖ ≤ M := by
  constructor
  · rintro ⟨F, hF⟩
    have h := hF.tendsto.eventually (ball_mem_nhds (F a) (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨r, hr, hb⟩ := exists_puncturedSubdisk_of_eventually hR h
    refine ⟨r, hr, ‖F a‖ + 1, by positivity, fun z hz => ?_⟩
    have hnorm : ‖f z - F a‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hb z hz
    have htriangle := norm_add_le (f z - F a) (F a)
    rw [sub_add_cancel] at htriangle
    linarith
  · rintro ⟨r, hr, M, _, hb⟩
    have hB : BddAbove (norm ∘ f '' puncturedDisk a r) := by
      refine ⟨M, ?_⟩
      rintro y ⟨z, hz, he⟩
      exact he ▸ hb z hz
    have hFd := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds a hr.1)
      (hf.mono (puncturedDisk_subset_puncturedDisk hr.2)) hB
    exact ⟨update f a (limUnder (𝓝[≠] a) f), r, hr, hFd, fun _ hz => update_of_ne hz.2 _ _⟩

/-- Math Workspace anchor: h-aa4161cbe237636a -/
theorem removableInDisk_of_tendsto {f : ℂ → ℂ} {a L : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (puncturedDisk a R)) (hL : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    HolomorphicExtensionInDisk f (update f a L) a R := by
  have hdiff : DifferentiableOn ℂ (update f a L) (puncturedDisk a R) :=
    hf.congr fun _ hz => update_of_ne hz.2 _ _
  have hcont := continuousAt_update_same.mpr hL
  exact ⟨R, ⟨hR, le_rfl⟩,
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds a hR)).mp ⟨hdiff, hcont⟩,
    fun _ hz => update_of_ne hz.2 _ _⟩

/-- Math Workspace anchor: h-70904a6db58f731b -/
theorem poleOrderInDisk_iff_eventuallyEq {f : ℂ → ℂ} {a : ℂ} {R : ℝ} {m : ℕ} (hR : 0 < R) :
    PoleOrderInDisk f a R m ↔ 0 < m ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, f z = (z - a) ^ (-(m : ℤ)) * g z := by
  constructor
  · rintro ⟨hm, r, hr, g, hg, hg₀, he⟩
    have hp : ∀ᶠ z in 𝓝[≠] a, z ∈ puncturedDisk a r := puncturedDisk_mem_nhdsNE _ hr.1
    exact ⟨hm, g, hg.analyticAt (ball_mem_nhds _ hr.1), hg₀, hp.mono fun _ hz => he hz⟩
  · rintro ⟨hm, g, hg, hg₀, he⟩
    obtain ⟨r, hr, h⟩ := exists_subdisk_of_eventually hR
      (hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp he))
    exact ⟨hm, r, hr, g, fun z hz => (h z hz).1.differentiableAt.differentiableWithinAt,
      hg₀, fun z hz => (h z hz.1).2 hz.2⟩

/-- Math Workspace anchor: h-70904a6db58f731b -/
theorem PoleOrderInDisk.unique {f : ℂ → ℂ} {a : ℂ} {R S : ℝ} {m n : ℕ}
    (hm : PoleOrderInDisk f a R m) (hn : PoleOrderInDisk f a S n) : m = n := by
  have hR : 0 < R := by obtain ⟨_, r, hr, _⟩ := hm; exact hr.1.trans_le hr.2
  have hS : 0 < S := by obtain ⟨_, s, hs, _⟩ := hn; exact hs.1.trans_le hs.2
  have h₁ := (poleOrderInDisk_iff_eventuallyEq hR).mp hm |>.2
  have h₂ := (poleOrderInDisk_iff_eventuallyEq hS).mp hn |>.2
  have h := AnalyticAt.unique_eventuallyEq_zpow_smul_nonzero
    (by simpa only [smul_eq_mul] using h₁) (by simpa only [smul_eq_mul] using h₂)
  exact_mod_cast neg_injective h

/-- Math Workspace anchor: h-70904a6db58f731b -/
theorem PoleOrderInDisk.tendsto_norm_atTop {f : ℂ → ℂ} {a : ℂ} {R : ℝ} {m : ℕ}
    (hm : PoleOrderInDisk f a R m) : Tendsto (fun z => ‖f z‖) (𝓝[≠] a) atTop := by
  have hR : 0 < R := by obtain ⟨_, r, hr, _⟩ := hm; exact hr.1.trans_le hr.2
  obtain ⟨hmp, g, hg, hg₀, he⟩ := (poleOrderInDisk_iff_eventuallyEq hR).mp hm
  have hc : ContinuousAt (fun z : ℂ => ‖z - a‖ ^ m) a := by fun_prop
  have ht₁ : Tendsto (fun z : ℂ => ‖z - a‖ ^ m) (𝓝[≠] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self, norm_zero, zero_pow hmp.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) _
  have ht₃ := Filter.Tendsto.atTop_mul_pos (norm_pos_iff.mpr hg₀)
    (tendsto_inv_nhdsGT_zero.comp ht₁) (hg.continuousAt.tendsto.norm.mono_left nhdsWithin_le_nhds)
  refine ht₃.congr' (he.mono fun z hz => ?_)
  simp only [Function.comp_apply, hz, zpow_neg, zpow_natCast, norm_mul, norm_inv, norm_pow]

/-- Math Workspace anchor: h-70904a6db58f731b -/
theorem norm_tendsto_atTop_iff_punctured_bounds {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R) :
    Tendsto (fun z => ‖f z‖) (𝓝[≠] a) atTop ↔
      ∀ A > (0 : ℝ), ∃ δ ∈ Ioc 0 R, ∀ z ∈ puncturedDisk a δ, A < ‖f z‖ := by
  constructor
  · intro h A _
    exact exists_puncturedSubdisk_of_eventually hR (h.eventually_gt_atTop A)
  · intro h
    refine tendsto_atTop.mpr fun A => ?_
    obtain ⟨δ, hδ, hb⟩ := h (max A 1) (zero_lt_one.trans_le (le_max_right _ _))
    have hp : ∀ᶠ z in 𝓝[≠] a, z ∈ puncturedDisk a δ := puncturedDisk_mem_nhdsNE _ hδ.1
    exact hp.mono fun z hz => le_max_left _ _ |>.trans (hb z hz).le

/-- Math Workspace anchor: h-70904a6db58f731b -/
theorem poleOrderInDisk_exists_iff_norm_tendsto_atTop {f : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (puncturedDisk a R)) :
    (∃! m, PoleOrderInDisk f a R m) ↔ Tendsto (fun z => ‖f z‖) (𝓝[≠] a) atTop := by
  constructor
  · rintro ⟨m, hm, _⟩
    exact hm.tendsto_norm_atTop
  · intro ht
    have hn : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 :=
      (ht.eventually_gt_atTop 1).mono fun _ hz => norm_pos_iff.mp (zero_lt_one.trans hz)
    obtain ⟨r, hr, hb⟩ := exists_puncturedSubdisk_of_eventually hR hn
    have hi : DifferentiableOn ℂ (fun z => (f z)⁻¹) (puncturedDisk a r) :=
      (hf.mono (puncturedDisk_subset_puncturedDisk hr.2)).inv hb
    have hzero : Tendsto (fun z => (f z)⁻¹) (𝓝[≠] a) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Function.comp_apply, norm_inv] using tendsto_inv_atTop_zero.comp ht
    let G := update (fun z => (f z)⁻¹) a 0
    have hG : HolomorphicExtensionInDisk (fun z => (f z)⁻¹) G a r := removableInDisk_of_tendsto hr.1 hi hzero
    have ⟨hGa, hGe⟩ := (holomorphicExtensionInDisk_iff_eventuallyEq hr.1).mp hG
    have hnot : ¬ ∀ᶠ z in 𝓝 a, G z = 0 := by
      intro hgzero
      have hc := ((hgzero.filter_mono nhdsWithin_le_nhds).and hGe).and hn
      obtain ⟨z, ⟨hz, he⟩, hz₀⟩ := hc.exists
      exact (inv_ne_zero hz₀) (he.symm.trans hz)
    obtain ⟨m, u, hu, hu₀, he⟩ := hGa.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
    have hmp : 0 < m := by
      by_contra! hm
      have m0 : m = 0 := by omega
      have h := he.self_of_nhds
      simp [m0, G] at h
      exact hu₀ h.symm
    have he₀ : ∀ᶠ z in 𝓝[≠] a, G z = (z - a) ^ m • u z := he.filter_mono nhdsWithin_le_nhds
    have hp : PoleOrderInDisk f a R m := by
      refine (poleOrderInDisk_iff_eventuallyEq hR).mpr ⟨hmp, fun z => (u z)⁻¹, hu.inv hu₀, inv_ne_zero hu₀, ?_⟩
      filter_upwards [hGe, he₀] with z h₁ h₂
      have h : (f z)⁻¹ = (z - a) ^ m * u z := by simpa only [smul_eq_mul] using h₁.symm.trans h₂
      simpa only [inv_inv, mul_inv, zpow_neg, zpow_natCast] using congrArg Inv.inv h
    exact ⟨m, hp, fun _ h => h.unique hp⟩

end MathLibrary.ComplexAnalysis

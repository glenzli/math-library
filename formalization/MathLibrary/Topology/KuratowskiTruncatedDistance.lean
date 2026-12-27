import MathLibrary.Topology.KuratowskiLimits
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Kuratowski convergence and truncated distance functions
-/

open Set Filter Topology Metric

namespace MathLibrary.Topology.KuratowskiTruncatedDistance

open KuratowskiLimits

variable {X : Type*} [MetricSpace X]

/-- Truncate the distance at one. The empty set has constant distance one;
Mathlib's untruncated real-valued infDist has a different empty-set convention. -/
noncomputable def truncatedDistance (A : Set X) (x : X) : ℝ := by
  classical
  exact if A.Nonempty then min 1 (infDist x A) else 1

theorem truncatedDistance_bounds (A : Set X) (x : X) :
    0 ≤ truncatedDistance A x ∧ truncatedDistance A x ≤ 1 := by
  classical
  by_cases h : A.Nonempty
  · simp [truncatedDistance, h, infDist_nonneg]
  · simp [truncatedDistance, h]

theorem truncatedDistance_lipschitz (A : Set X) :
    LipschitzWith 1 (truncatedDistance A) := by
  classical
  by_cases h : A.Nonempty
  · have he : truncatedDistance A = fun x => min 1 (infDist x A) := by
      funext x; simp [truncatedDistance, h]
    rw [he]
    exact (lipschitz_infDist_pt (s := A)).const_min 1
  · have he : truncatedDistance A = fun _ => 1 := by
      funext x; simp [truncatedDistance, h]
    rw [he]
    exact LipschitzWith.const' 1

private theorem truncatedDistance_le_dist {A : Set X} {x y : X} (hy : y ∈ A) :
    truncatedDistance A x ≤ dist x y := by
  classical
  rw [truncatedDistance, if_pos ⟨y, hy⟩]
  exact (min_le_right _ _).trans (infDist_le_dist_of_mem hy)

private theorem truncatedDistance_lt_iff {A : Set X} {x : X} {r : ℝ} (hr : r ≤ 1) :
    truncatedDistance A x < r ↔ ∃ y ∈ A, dist x y < r := by
  classical
  constructor
  · intro hlt
    by_cases h : A.Nonempty
    · rw [truncatedDistance, if_pos h, min_lt_iff] at hlt
      exact (infDist_lt_iff h).mp (hlt.resolve_left (not_lt_of_ge hr))
    · simp [truncatedDistance, h, not_lt_of_ge hr] at hlt
  · rintro ⟨y, hy, hdist⟩
    exact (truncatedDistance_le_dist hy).trans_lt hdist

theorem truncatedDistance_eq_zero_iff {A : Set X} (hA : IsClosed A) (x : X) :
    truncatedDistance A x = 0 ↔ x ∈ A := by
  classical
  constructor
  · intro hz
    have hne : A.Nonempty := by
      by_contra hn
      simp [truncatedDistance, hn] at hz
    rw [truncatedDistance, if_pos hne] at hz
    have hle : infDist x A ≤ 1 := by
      by_contra hn
      rw [min_eq_left (le_of_lt (lt_of_not_ge hn))] at hz
      norm_num at hz
    rw [min_eq_right hle] at hz
    exact (hA.mem_iff_infDist_zero hne).mpr hz
  · intro hx
    have h := truncatedDistance_le_dist (x := x) hx
    rw [dist_self] at h
    exact le_antisymm h (truncatedDistance_bounds A x).1

private theorem distance_pointwise_of_kuratowski [ProperSpace X]
    {F : ℕ → Set X} {A : Set X} (hA : IsClosed A)
    (h : KuratowskiConverges F A) (x : X) :
    Tendsto (fun n => truncatedDistance (F n) x) atTop
      (𝓝 (truncatedDistance A x)) := by
  obtain ⟨hhit, hmiss⟩ := (kuratowski_iff_hit_miss F hA).mp h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hupper : ∀ᶠ n in atTop, truncatedDistance (F n) x < truncatedDistance A x + ε := by
    by_cases h1 : truncatedDistance A x + ε > 1
    · exact Eventually.of_forall fun n => (truncatedDistance_bounds (F n) x).2.trans_lt h1
    · have h1' : truncatedDistance A x + ε ≤ 1 := le_of_not_gt h1
      obtain ⟨y, hy, hxy⟩ := (truncatedDistance_lt_iff (A := A) (x := x)
        (r := truncatedDistance A x + ε/2) (by linarith)).mp (by linarith)
      have he := hhit (ball y (ε/2)) isOpen_ball ⟨y, mem_ball_self (half_pos hε), hy⟩
      filter_upwards [he] with n hn
      obtain ⟨z, hz, hzF⟩ := hn
      have hzx : dist z y < ε/2 := mem_ball.mp hz
      have ht := dist_triangle x y z
      rw [dist_comm y z] at ht
      exact (truncatedDistance_le_dist hzF).trans_lt (by linarith)
  have hlower : ∀ᶠ n in atTop, truncatedDistance A x - ε < truncatedDistance (F n) x := by
    by_cases h0 : truncatedDistance A x - ε < 0
    · exact Eventually.of_forall fun n => h0.trans_le (truncatedDistance_bounds (F n) x).1
    · let r := truncatedDistance A x - ε/2
      have hr1 : r ≤ 1 := by dsimp [r]; linarith [(truncatedDistance_bounds A x).2]
      have hd : Disjoint (closedBall x r) A := by
        apply Set.disjoint_left.mpr
        intro y hy hya
        have hle : dist x y ≤ r := by simpa [dist_comm] using mem_closedBall.mp hy
        have hD := truncatedDistance_le_dist (x := x) hya
        dsimp [r] at hle
        linarith
      filter_upwards [hmiss _ (isCompact_closedBall x r) hd] with n hn
      have hle : r ≤ truncatedDistance (F n) x := by
        by_contra hnot
        obtain ⟨y, hy, hxy⟩ := (truncatedDistance_lt_iff hr1).mp (lt_of_not_ge hnot)
        exact (Set.disjoint_left.mp hn) (mem_closedBall.mpr (by
          rw [dist_comm]; exact hxy.le)) hy
      dsimp [r] at hle
      linarith
  filter_upwards [hupper, hlower] with n hu hl
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private theorem kuratowski_of_distance_pointwise {F : ℕ → Set X} {A : Set X}
    (hA : IsClosed A)
    (h : ∀ x, Tendsto (fun n => truncatedDistance (F n) x) atTop
      (𝓝 (truncatedDistance A x))) : KuratowskiConverges F A := by
  have lower : A ⊆ lowerLimit F := by
    intro x hx U ho hxU
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hxU
    let c := min r 1
    have hc : 0 < c := lt_min hr zero_lt_one
    have hc1 : c ≤ 1 := min_le_right _ _
    have hcr : c ≤ r := min_le_left _ _
    have hz : truncatedDistance A x = 0 := (truncatedDistance_eq_zero_iff hA x).mpr hx
    have he := Metric.tendsto_nhds.mp (h x) c hc
    filter_upwards [he] with n hn
    rw [hz, Real.dist_eq, sub_zero, abs_of_nonneg (truncatedDistance_bounds (F n) x).1] at hn
    obtain ⟨y, hy, hxy⟩ := (truncatedDistance_lt_iff hc1).mp hn
    exact ⟨y, hsub (mem_ball.mpr (by rw [dist_comm]; exact hxy.trans_le hcr)), hy⟩
  have upper : upperLimit F ⊆ A := by
    intro x hx
    by_contra hxA
    have hp : 0 < truncatedDistance A x := lt_of_le_of_ne
      (truncatedDistance_bounds A x).1 (Ne.symm ((truncatedDistance_eq_zero_iff hA x).not.mpr hxA))
    let c := truncatedDistance A x / 2
    have hc : 0 < c := half_pos hp
    have he := Metric.tendsto_nhds.mp (h x) c hc
    have hmiss : ∀ᶠ n in atTop, ¬ (ball x c ∩ F n).Nonempty := by
      filter_upwards [he] with n hn
      rintro ⟨y, hy, hyF⟩
      have hxy : dist x y < c := by simpa [dist_comm] using mem_ball.mp hy
      have hle := truncatedDistance_le_dist (x := x) hyF
      rw [Real.dist_eq, abs_sub_lt_iff] at hn
      dsimp [c] at hn hxy
      linarith [hn.2]
    exact (not_frequently.mpr hmiss) (hx _ isOpen_ball (mem_ball_self hc))
  have incl : lowerLimit F ⊆ upperLimit F :=
    fun _ hx U ho hxU => (hx U ho hxU).frequently
  exact ⟨subset_antisymm upper (lower.trans incl), subset_antisymm (incl.trans upper) lower⟩

private theorem compact_uniform_of_pointwise {F : ℕ → Set X} {A : Set X}
    (h : ∀ x, Tendsto (fun n => truncatedDistance (F n) x) atTop
      (𝓝 (truncatedDistance A x))) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => truncatedDistance (F n)) (truncatedDistance A) atTop K := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let U (x : K) := ball (x : X) (ε/3)
  have hcov : K ⊆ ⋃ x : K, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (by positivity)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hcov
  have he : ∀ᶠ n in atTop, ∀ x ∈ t,
      dist (truncatedDistance (F n) (x : X)) (truncatedDistance A x) < ε/3 :=
    (eventually_all_finset t).mpr fun x _ => Metric.tendsto_nhds.mp (h x) _ (by positivity)
  filter_upwards [he] with n hn x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
  have hxy' : dist x (y : X) < ε/3 := mem_ball.mp hxy
  have h₁ : dist (truncatedDistance A x) (truncatedDistance A y) ≤ dist x (y : X) := by
    simpa using (truncatedDistance_lipschitz A).dist_le_mul x y
  have h₂ : dist (truncatedDistance (F n) y) (truncatedDistance (F n) x) ≤ dist x (y : X) := by
    simpa [dist_comm] using (truncatedDistance_lipschitz (F n)).dist_le_mul x y
  have h₃ := hn y hy
  rw [dist_comm] at h₃
  have ht' := dist_triangle4 (truncatedDistance A x) (truncatedDistance A y)
    (truncatedDistance (F n) y) (truncatedDistance (F n) x)
  linarith

/-- Math Workspace anchor: h-8d157c0834852381
For a sequence of closed sets in a proper metric space, Kuratowski convergence
to a closed set is equivalent to pointwise and to compact-uniform convergence
of their actual truncated distance functions (including empty sets). -/
theorem kuratowski_iff_truncated_distance [ProperSpace X] (F : ℕ → Set X) {A : Set X}
    (hA : IsClosed A) :
    (KuratowskiConverges F A ↔
      ∀ x, Tendsto (fun n => truncatedDistance (F n) x) atTop (𝓝 (truncatedDistance A x))) ∧
    ((∀ x, Tendsto (fun n => truncatedDistance (F n) x) atTop (𝓝 (truncatedDistance A x))) ↔
      ∀ K : Set X, IsCompact K →
        TendstoUniformlyOn (fun n => truncatedDistance (F n)) (truncatedDistance A) atTop K) := by
  exact ⟨⟨fun h x => distance_pointwise_of_kuratowski hA h x, kuratowski_of_distance_pointwise hA⟩,
    ⟨fun h K hK => compact_uniform_of_pointwise h hK,
      fun h x => (h {x} isCompact_singleton).tendsto_at (mem_singleton x)⟩⟩

end MathLibrary.Topology.KuratowskiTruncatedDistance

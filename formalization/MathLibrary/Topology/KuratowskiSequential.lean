import MathLibrary.Topology.KuratowskiLimits
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sequential characterizations of the upper and lower Kuratowski limits

No closedness or nonemptiness assumptions on the sequence of subsets.
-/

open Set Filter Topology Metric

namespace MathLibrary.Topology.KuratowskiSequential

open KuratowskiLimits

variable {X : Type*} [MetricSpace X]

/-- Math Workspace anchor: h-e0425e0b0b6ed167
The upper Kuratowski limit consists exactly of limits of points
selected along strictly increasing indices. -/
theorem upperLimit_iff_subsequence (F : ℕ → Set X) (x : X) :
    x ∈ upperLimit F ↔ ∃ n : ℕ → ℕ, StrictMono n ∧
      ∃ y : ℕ → X, (∀ j, y j ∈ F (n j)) ∧ Tendsto y atTop (𝓝 x) := by
  constructor
  · intro hx
    have hp : ∃ᶠ p : ℕ × X in (atTop : Filter ℕ) ×ˢ (𝓝 x), p.2 ∈ F p.1 := by
      by_contra! hn
      obtain ⟨P, hP, Q, hQ, hN⟩ := eventually_prod_iff.mp hn
      obtain ⟨U, hUQ, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hQ
      obtain ⟨n, hnP, hnU⟩ := (hP.and_frequently (hx U hUo hxU)).exists
      obtain ⟨y, hyU, hyF⟩ := hnU
      exact hN hnP (hUQ hyU) hyF
    obtain ⟨p, hpconv, hpF⟩ := exists_seq_forall_of_frequently hp
    obtain ⟨k, hk, hkn⟩ := strictMono_subseq_of_tendsto_atTop hpconv.fst
    exact ⟨fun j => (p (k j)).1, hkn, fun j => (p (k j)).2,
      fun j => hpF (k j), hpconv.snd.comp hk.tendsto_atTop⟩
  · rintro ⟨n, hn, y, hy, hconv⟩ U hU hxU
    have he := hconv.eventually_mem (hU.mem_nhds hxU)
    have hfreq : ∃ᶠ j in atTop, (U ∩ F (n j)).Nonempty :=
      (he.mono fun j hj => ⟨y j, hj, hy j⟩).frequently
    exact hn.tendsto_atTop.frequently hfreq

/-- Math Workspace anchor: h-e0425e0b0b6ed167
The lower limit consists exactly of limits of a full sequence of points,
with membership required only eventually (early empty sets are allowed). -/
theorem lowerLimit_iff_sequence (F : ℕ → Set X) (x : X) :
    x ∈ lowerLimit F ↔ ∃ y : ℕ → X, (∀ᶠ n in atTop, y n ∈ F n) ∧
      Tendsto y atTop (𝓝 x) := by
  classical
  constructor
  · intro hx
    have hne : ∀ᶠ n in atTop, (F n).Nonempty :=
      (hx univ isOpen_univ (mem_univ x)).mono fun n h => by simpa using h
    have hsel (n : ℕ) : ∃ y : X, (F n).Nonempty →
        y ∈ F n ∧ dist x y < infDist x (F n) + 1 / ((n : ℝ) + 1) := by
      by_cases hn : (F n).Nonempty
      · obtain ⟨y, hy, hyd⟩ := (infDist_lt_iff hn).mp
          (show infDist x (F n) < infDist x (F n) + 1 / ((n : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
        exact ⟨y, fun _ => ⟨hy, hyd⟩⟩
      · exact ⟨x, fun h => (hn h).elim⟩
    choose y hy using hsel
    refine ⟨y, hne.mono fun n hn => (hy n hn).1, ?_⟩
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hnear : ∀ᶠ n in atTop, infDist x (F n) < ε / 2 := by
      filter_upwards [hx (ball x (ε/2)) isOpen_ball (mem_ball_self (half_pos hε))]
        with n hn
      obtain ⟨z, hz, hzF⟩ := hn
      exact (infDist_le_dist_of_mem hzF).trans_lt (mem_ball'.mp hz)
    have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε / 2 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε)
    apply eventually_atTop.mp
    filter_upwards [hne, hnear, hsmall] with n hn hnd hns
    rw [dist_comm]
    have h := (hy n hn).2
    linarith
  · rintro ⟨y, hy, hconv⟩ U hU hxU
    exact (hy.and (hconv.eventually_mem (hU.mem_nhds hxU))).mono
      fun n h => ⟨y n, h.2, h.1⟩

end MathLibrary.Topology.KuratowskiSequential

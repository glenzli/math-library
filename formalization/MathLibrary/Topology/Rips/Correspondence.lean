import MathLibrary.Topology.Rips.Filtration
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# Finite correspondences and Rips filtration shifts

The two distances on a correspondence are pulled back through the coordinate projections.
The maximum of all pairwise discrepancies bounds the changes in simplex diameters.
It is also the least common shift in the two directions on the correspondence itself.
-/

namespace MathLibrary.Topology.Rips

open Finset Set

/-- On a nonempty finite face, the pullback Rips condition is exactly the diameter bound
for its projected vertex set. -/
theorem mem_rips_iff_image_diam_le {V W : Type*} [PseudoMetricSpace W]
    (p : V → W) {σ : Finset V} {r : ℝ} :
    σ ∈ (rips (pullback dist p) r).faces ↔
      σ.Nonempty ∧ Metric.diam (p '' (σ : Set V)) ≤ r := by
  constructor
  · intro hσ
    obtain ⟨u, hu⟩ := hσ.1
    refine ⟨hσ.1, Metric.diam_le_of_forall_dist_le
      (dist_nonneg.trans (hσ.2 u hu u hu)) ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hσ.2 x hx y hy
  · rintro ⟨hne, hdiam⟩
    refine ⟨hne, fun x hx y hy => ?_⟩
    have hbound : Bornology.IsBounded (p '' (σ : Set V)) := (σ.finite_toSet.image p).isBounded
    exact (Metric.dist_le_diam_of_mem hbound (Set.mem_image_of_mem p hx)
      (Set.mem_image_of_mem p hy)).trans hdiam

noncomputable section

variable {X Y : Type*}

/-- A relation between the vertices whose two projections are surjective. -/
structure Correspondence (X Y : Type*) where
  points : Set (X × Y)
  fst_surjective : Function.Surjective (fun u : points => u.val.1)
  snd_surjective : Function.Surjective (fun u : points => u.val.2)

namespace Correspondence

variable (R : Correspondence X Y)

/-- The first vertex projection. -/
def fst (u : R.points) : X := u.val.1

/-- The second vertex projection. -/
def snd (u : R.points) : Y := u.val.2

theorem nonempty [Nonempty X] : Nonempty R.points := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u, _⟩ := R.fst_surjective x
  exact ⟨u⟩

variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The distance on the correspondence induced from the first space. -/
def fst_dist : R.points → R.points → ℝ := pullback dist R.fst

/-- The distance on the correspondence induced from the second space. -/
def snd_dist : R.points → R.points → ℝ := pullback dist R.snd

variable [Finite X] [Finite Y] [Nonempty X]

/-- The maximum of the absolute discrepancies over pairs of correspondence vertices. -/
def distortion : ℝ := by
  letI := R.nonempty
  letI : Fintype (R.points × R.points) := Fintype.ofFinite _
  exact (Finset.univ : Finset (R.points × R.points)).sup' Finset.univ_nonempty
    (fun pair => |R.fst_dist pair.1 pair.2 - R.snd_dist pair.1 pair.2|)

theorem abs_sub_dist_le_distortion (u v : R.points) :
    |R.fst_dist u v - R.snd_dist u v| ≤ R.distortion := by
  letI : Fintype (R.points × R.points) := Fintype.ofFinite _
  unfold distortion
  exact Finset.le_sup' (f := fun pair : R.points × R.points =>
    |R.fst_dist pair.1 pair.2 - R.snd_dist pair.1 pair.2|) (Finset.mem_univ (u, v))

theorem distortion_attained :
    ∃ u v : R.points, |R.fst_dist u v - R.snd_dist u v| = R.distortion := by
  letI := R.nonempty
  letI : Fintype (R.points × R.points) := Fintype.ofFinite _
  unfold distortion
  obtain ⟨⟨u, v⟩, _, hu⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) Finset.univ_nonempty
      (fun pair : R.points × R.points => |R.fst_dist pair.1 pair.2 - R.snd_dist pair.1 pair.2|)
  exact ⟨u, v, hu.symm⟩

theorem distortion_nonneg : 0 ≤ R.distortion := by
  obtain ⟨u, v, h⟩ := R.distortion_attained
  rw [← h]
  exact abs_nonneg _

theorem distortion_le_of_pair_le {ε : ℝ}
    (h : ∀ u v : R.points, |R.fst_dist u v - R.snd_dist u v| ≤ ε) : R.distortion ≤ ε := by
  obtain ⟨u, v, he⟩ := R.distortion_attained
  exact he ▸ h u v

private theorem rips_shift_of_pair_le {V : Type*} {d e : V → V → ℝ} {ε : ℝ}
    (h : ∀ u v, |d u v - e u v| ≤ ε) (r : ℝ) :
    rips d r ≤ rips e (r + ε) ∧ rips e r ≤ rips d (r + ε) := by
  constructor
  · intro σ hσ
    refine ⟨hσ.1, fun u hu v hv => ?_⟩
    have hl := (abs_le.mp (h u v)).1
    have hp := hσ.2 u hu v hv
    linarith
  · intro σ hσ
    refine ⟨hσ.1, fun u hu v hv => ?_⟩
    have hl := (abs_le.mp (h u v)).2
    have hp := hσ.2 u hu v hv
    linarith

theorem rips_distortion_shifts (r : ℝ) :
    rips R.fst_dist r ≤ rips R.snd_dist (r + R.distortion) ∧
      rips R.snd_dist r ≤ rips R.fst_dist (r + R.distortion) :=
  rips_shift_of_pair_le R.abs_sub_dist_le_distortion r

private theorem pair_mem_rips_iff {V W : Type*} [DecidableEq V] [PseudoMetricSpace W]
    (p : V → W) (u v : V) (r : ℝ) :
    ({u, v} : Finset V) ∈ (rips (pullback dist p) r).faces ↔ dist (p u) (p v) ≤ r := by
  constructor
  · intro h
    exact h.2 u (by simp) v (by simp)
  · intro h
    have hr := dist_nonneg.trans h
    refine ⟨Finset.insert_nonempty _ _, ?_⟩
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simpa only [pullback, dist_self] using hr
    · exact h
    · simpa only [pullback, dist_comm] using h
    · simpa only [pullback, dist_self] using hr

/-- The distortion is the least threshold shift giving both level inclusions on the
correspondence. Testing a two-vertex face recovers the pairwise discrepancy.

Math Workspace anchor: h-0e5f812bcc45e4c5 对应失真与共同顶点集的阈值位移。 -/
theorem distortion_le_iff_shifts [DecidableEq R.points] (ε : ℝ) :
    R.distortion ≤ ε ↔ ∀ r,
      rips R.fst_dist r ≤ rips R.snd_dist (r + ε) ∧
        rips R.snd_dist r ≤ rips R.fst_dist (r + ε) := by
  constructor
  · intro h r
    exact rips_shift_of_pair_le (fun u v => (R.abs_sub_dist_le_distortion u v).trans h) r
  · intro h
    apply R.distortion_le_of_pair_le
    intro u v
    have hf := (pair_mem_rips_iff R.fst u v _).mpr le_rfl
    have hs := (pair_mem_rips_iff R.snd u v _).mpr le_rfl
    have hxy := (pair_mem_rips_iff R.snd u v _).mp ((h (R.fst_dist u v)).1 hf)
    have hyx := (pair_mem_rips_iff R.fst u v _).mp ((h (R.snd_dist u v)).2 hs)
    change R.snd_dist u v ≤ R.fst_dist u v + ε at hxy
    change R.fst_dist u v ≤ R.snd_dist u v + ε at hyx
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem diam_image_le_of_pair_le {V W Z : Type*} [PseudoMetricSpace W]
    [PseudoMetricSpace Z] {p : V → W} {q : V → Z} (σ : Finset V)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ u v, dist (p u) (p v) ≤ dist (q u) (q v) + ε) :
    Metric.diam (p '' (σ : Set V)) ≤ Metric.diam (q '' (σ : Set V)) + ε := by
  refine Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg hε) ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hbound : Bornology.IsBounded (q '' (σ : Set V)) := (σ.finite_toSet.image q).isBounded
  exact (h u v).trans (add_le_add_left
    (Metric.dist_le_diam_of_mem hbound (Set.mem_image_of_mem q hu) (Set.mem_image_of_mem q hv)) _)

/-- The simplex diameters in the two pullback distances differ by at most the distortion.

Math Workspace anchor: h-0e5f812bcc45e4c5 对应失真与共同顶点集的阈值位移。 -/
theorem abs_image_diam_sub_le_distortion (σ : Finset R.points) :
    |Metric.diam (R.fst '' (σ : Set R.points)) -
      Metric.diam (R.snd '' (σ : Set R.points))| ≤ R.distortion := by
  have h₁ := diam_image_le_of_pair_le σ R.distortion_nonneg (p := R.fst) (q := R.snd)
    (fun u v => by
      have h := (abs_le.mp (R.abs_sub_dist_le_distortion u v)).2
      change dist (R.fst u) (R.fst v) - dist (R.snd u) (R.snd v) ≤ R.distortion at h
      linarith)
  have h₂ := diam_image_le_of_pair_le σ R.distortion_nonneg (p := R.snd) (q := R.fst)
    (fun u v => by
      have h := (abs_le.mp (R.abs_sub_dist_le_distortion u v)).1
      change -R.distortion ≤ dist (R.fst u) (R.fst v) - dist (R.snd u) (R.snd v) at h
      linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Correspondence

end

end MathLibrary.Topology.Rips

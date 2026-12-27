import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Compactness.Compact

/-!
# Kuratowski convergence through open hits and compact misses
-/

open Set Filter Topology Metric

namespace MathLibrary.Topology.KuratowskiLimits

variable {X : Type*} [MetricSpace X]

/-- Upper Kuratowski limit: each open neighborhood meets frequently many sets. -/
def upperLimit (F : ℕ → Set X) : Set X :=
  {x | ∀ U : Set X, IsOpen U → x ∈ U → ∃ᶠ n in atTop, (U ∩ F n).Nonempty}

/-- Lower Kuratowski limit: each open neighborhood eventually meets every set. -/
def lowerLimit (F : ℕ → Set X) : Set X :=
  {x | ∀ U : Set X, IsOpen U → x ∈ U → ∀ᶠ n in atTop, (U ∩ F n).Nonempty}

/-- Convergence means both limits equal the target, including an empty target. -/
def KuratowskiConverges (F : ℕ → Set X) (S : Set X) : Prop :=
  upperLimit F = S ∧ lowerLimit F = S

private theorem lower_subset_upper (F : ℕ → Set X) :
    lowerLimit F ⊆ upperLimit F :=
  fun _ hx U ho hmem => (hx U ho hmem).frequently

private theorem eventually_disjoint_of_disjoint_upper (F : ℕ → Set X)
    {K : Set X} (hK : IsCompact K) (hd : Disjoint K (upperLimit F)) :
    ∀ᶠ n in atTop, Disjoint K (F n) := by
  classical
  have aux (x : K) : ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
      (∀ᶠ n in atTop, ¬ (U ∩ F n).Nonempty) := by
    have hn := Set.disjoint_left.mp hd x.property
    change ¬ (∀ U : Set X, IsOpen U → (x : X) ∈ U →
      ∃ᶠ n in atTop, (U ∩ F n).Nonempty) at hn
    push Not at hn
    obtain ⟨U, hUo, hUx, hU⟩ := hn
    exact ⟨U, hUo, hUx, hU.mono fun n h hn => hn.ne_empty h⟩
  choose U hUo hUx hU using aux
  have hcov : K ⊆ ⋃ x : K, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hUx ⟨x,hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
  have he : ∀ᶠ n in atTop, ∀ x ∈ t, ¬ (U x ∩ F n).Nonempty :=
    (eventually_all_finset t).mpr fun x _ => hU x
  filter_upwards [he] with n hn
  apply Set.disjoint_left.mpr
  intro x hxK hxF
  obtain ⟨i, hi, hxU⟩ := Set.mem_iUnion₂.mp (ht hxK)
  exact hn i hi ⟨x, hxU, hxF⟩

/-- Math Workspace anchor: h-24be4a09be180180
In a proper metric space Kuratowski convergence to a closed set is equivalent
to eventual hits on open sets meeting the target and eventual misses on
compact sets disjoint from it. The input sets need not themselves be closed. -/
theorem kuratowski_iff_hit_miss [ProperSpace X] (F : ℕ → Set X) {S : Set X}
    (hS : IsClosed S) :
    KuratowskiConverges F S ↔
      (∀ U : Set X, IsOpen U → (U ∩ S).Nonempty →
        ∀ᶠ n in atTop, (U ∩ F n).Nonempty) ∧
      (∀ K : Set X, IsCompact K → Disjoint K S →
        ∀ᶠ n in atTop, Disjoint K (F n)) := by
  constructor
  · rintro ⟨hu, hl⟩
    constructor
    · rintro U hU ⟨x, hxU, hxS⟩
      have hx : x ∈ lowerLimit F := hl ▸ hxS
      exact hx U hU hxU
    · intro K hK hd
      apply eventually_disjoint_of_disjoint_upper F hK
      simpa only [hu] using hd
  · rintro ⟨hhit, hmiss⟩
    have hl : S ⊆ lowerLimit F := by
      intro x hx U ho hxU
      exact hhit U ho ⟨x, hxU, hx⟩
    have hu : upperLimit F ⊆ S := by
      intro x hx
      by_contra hxS
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl x hxS
      have hdisj : Disjoint (closedBall x (ε/2)) S := by
        apply Set.disjoint_left.mpr
        intro y hy
        exact hball (closedBall_subset_ball (half_lt_self hε) hy)
      have he := hmiss _ (isCompact_closedBall x (ε/2)) hdisj
      have hbad : ∀ᶠ n in atTop, ¬ ((ball x (ε/2)) ∩ F n).Nonempty := by
        filter_upwards [he] with n hn
        rintro ⟨y, hyb, hyF⟩
        exact Set.disjoint_left.mp hn (ball_subset_closedBall hyb) hyF
      exact (not_frequently.mpr hbad)
        (hx (ball x (ε/2)) isOpen_ball (mem_ball_self (half_pos hε)))
    exact ⟨subset_antisymm hu (hl.trans (lower_subset_upper F)),
      subset_antisymm ((lower_subset_upper F).trans hu) hl⟩

end MathLibrary.Topology.KuratowskiLimits

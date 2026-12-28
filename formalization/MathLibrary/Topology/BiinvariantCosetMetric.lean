import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Group

/-!
# The metric on cosets of a closed subgroup of a bi-invariant metric group

The definition uses the actual two quotient fibers, so representative
independence is built into the definition; the representative formula
is proved from right invariance. The metric uses the original quotient
topology by construction, not a substitute topology.
-/

open Set Topology Metric

namespace MathLibrary.Topology.BiinvariantCosetMetric

variable {G : Type*} [Group G] [MetricSpace G]
variable (H : Subgroup G)

/-- All distances between two actual quotient fibers. -/
def fiberDistances (p q : G ⧸ H) : Set ℝ :=
  {r | ∃ x y : G, QuotientGroup.mk x = p ∧ QuotientGroup.mk y = q ∧ r = dist x y}

/-- Actual infimum of distances between quotient fibers. -/
noncomputable def cosetDist (p q : G ⧸ H) : ℝ := sInf (fiberDistances H p q)

private theorem fiberDistances_nonempty (p q : G ⧸ H) : (fiberDistances H p q).Nonempty := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨dist x y, x, y, rfl, rfl, rfl⟩

private theorem fiberDistances_bdd (p q : G ⧸ H) : BddBelow (fiberDistances H p q) := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, y, _, _, rfl⟩
  exact dist_nonneg

theorem cosetDist_nonneg (p q : G ⧸ H) : 0 ≤ cosetDist H p q :=
  by
    apply le_csInf (fiberDistances_nonempty H p q)
    rintro r ⟨x, y, _, _, rfl⟩
    exact dist_nonneg

theorem cosetDist_le_dist (x y : G) :
    cosetDist H (QuotientGroup.mk x) (QuotientGroup.mk y) ≤ dist x y :=
  csInf_le (fiberDistances_bdd H _ _) ⟨x, y, rfl, rfl, rfl⟩

private theorem cosetDist_self (p : G ⧸ H) : cosetDist H p p = 0 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  exact le_antisymm ((cosetDist_le_dist H x x).trans_eq (dist_self x)) (cosetDist_nonneg H _ _)

private theorem cosetDist_comm (p q : G ⧸ H) : cosetDist H p q = cosetDist H q p := by
  unfold cosetDist
  apply congrArg sInf
  ext r
  constructor <;> rintro ⟨x, y, hx, hy, hr⟩
  · exact ⟨y, x, hy, hx, hr.trans (dist_comm x y)⟩
  · exact ⟨y, x, hy, hx, hr.trans (dist_comm x y)⟩

omit [MetricSpace G] in
theorem mk_mul_subgroup (y : G) (h : H) :
    QuotientGroup.mk (y * (h : G)) = (QuotientGroup.mk y : G ⧸ H) := by
  symm
  apply QuotientGroup.eq.mpr
  simp

variable (hright : ∀ a x y : G, dist (x * a) (y * a) = dist x y)
include hright

/-- Exact strict approximation formula for the representatives. -/
theorem cosetDist_mk_lt_iff (x y : G) (r : ℝ) :
    cosetDist H (QuotientGroup.mk x) (QuotientGroup.mk y) < r ↔
      ∃ h : H, dist x (y * (h : G)) < r := by
  unfold cosetDist
  rw [csInf_lt_iff (fiberDistances_bdd H _ _) (fiberDistances_nonempty H _ _)]
  constructor
  · rintro ⟨d, ⟨u, v, hu, hv, rfl⟩, hd⟩
    let a : H := ⟨x⁻¹ * u, QuotientGroup.eq.mp hu.symm⟩
    let b : H := ⟨y⁻¹ * v, QuotientGroup.eq.mp hv.symm⟩
    have ha : x * (a : G) = u := by simp [a]
    have hb : y * (b : G) = v := by simp [b]
    refine ⟨b * a⁻¹, ?_⟩
    have hh := hright ((a : G)⁻¹) u v
    rw [← ha, ← hb] at hh hd
    simpa [mul_assoc] using hh.trans_lt hd
  · rintro ⟨h, hh⟩
    exact ⟨dist x (y * (h : G)), ⟨x, y * (h : G), rfl, mk_mul_subgroup H y h, rfl⟩, hh⟩

/-- The textbook representative formula, with a real infimum.
Math Workspace anchor: h-07ded43202aa51d4
-/
theorem cosetDist_mk_eq_sInf (x y : G) :
    cosetDist H (QuotientGroup.mk x) (QuotientGroup.mk y) =
      sInf (range (fun h : H => dist x (y * (h : G)))) := by
  apply eq_of_forall_gt_iff
  intro r
  rw [cosetDist_mk_lt_iff H hright]
  rw [csInf_lt_iff]
  · simp
  · refine ⟨0, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact dist_nonneg
  · exact range_nonempty _

private theorem cosetDist_triangle (p q s : G ⧸ H) :
    cosetDist H p s ≤ cosetDist H p q + cosetDist H q s := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective s
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨h, hh⟩ := (cosetDist_mk_lt_iff H hright x y _).mp
    (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨k, hk⟩ := (cosetDist_mk_lt_iff H hright y z _).mp
    (lt_add_of_pos_right _ (half_pos hε))
  have hq : cosetDist H (QuotientGroup.mk x) (QuotientGroup.mk z) ≤
      dist x (z * ((k * h : H) : G)) := by
    rw [← mk_mul_subgroup H z (k * h)]
    exact cosetDist_le_dist H _ _
  calc
    _ ≤ dist x (z * ((k * h : H) : G)) := hq
    _ ≤ dist x (y * (h : G)) + dist (y * (h : G)) (z * ((k * h : H) : G)) :=
      dist_triangle _ _ _
    _ = dist x (y * (h : G)) + dist y (z * (k : G)) := by
      rw [Subgroup.coe_mul, ← mul_assoc, hright]
    _ ≤ _ := by linarith

private theorem cosetDist_eq_infDist_fiber (x y : G) :
    cosetDist H (QuotientGroup.mk x) (QuotientGroup.mk y) =
      infDist x ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk y}) := by
  apply eq_of_forall_gt_iff
  intro r
  have hs : ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk y}).Nonempty := ⟨y, rfl⟩
  rw [cosetDist_mk_lt_iff H hright, infDist_lt_iff hs]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨y * (h : G), mk_mul_subgroup H y h, hh⟩
  · rintro ⟨v, hv, hd⟩
    have hv' : (QuotientGroup.mk v : G ⧸ H) = QuotientGroup.mk y := hv
    let h : H := ⟨y⁻¹ * v, QuotientGroup.eq.mp hv'.symm⟩
    exact ⟨h, by simpa [h] using hd⟩

variable [IsTopologicalGroup G]
variable (hH : IsClosed (H : Set G))
include hH

private theorem cosetDist_eq_zero (p q : G ⧸ H) (h : cosetDist H p q = 0) : p = q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  letI : T1Space (G ⧸ H) := QuotientGroup.t1Space_iff.mpr hH
  have hs : IsClosed ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' {QuotientGroup.mk y}) :=
    isClosed_singleton.preimage QuotientGroup.continuous_mk
  rw [cosetDist_eq_infDist_fiber H hright] at h
  exact (hs.mem_iff_infDist_zero ⟨y, rfl⟩).2 h

omit hH [IsTopologicalGroup G] in
private theorem cosetDist_topology (s : Set (G ⧸ H)) :
    IsOpen s ↔ ∀ p ∈ s, ∃ ε > 0, ∀ q, cosetDist H p q < ε → q ∈ s := by
  constructor
  · intro hs p hp
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    have hs' := hs.preimage (QuotientGroup.continuous_mk (N := H))
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hs' x hp
    refine ⟨r, hr, ?_⟩
    intro q hq
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, hh⟩ := (cosetDist_mk_lt_iff H hright x y r).mp hq
    have hm : y * (h : G) ∈ ball x r := by simpa [mem_ball, dist_comm] using hh
    have hv := hb hm
    simpa only [Set.mem_preimage, mk_mul_subgroup H y h] using hv
  · intro hs
    rw [← (QuotientGroup.isQuotientMap_mk H).isOpen_preimage]
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r, hr, hb⟩ := hs (QuotientGroup.mk x) hx
    refine ⟨r, hr, ?_⟩
    intro y hy
    exact hb (QuotientGroup.mk y) ((cosetDist_le_dist H x y).trans_lt
      (by simpa [mem_ball, dist_comm] using hy))

/-- The actual metric on the original quotient topology.
Math Workspace anchor: h-07ded43202aa51d4
-/
noncomputable abbrev quotientMetric : MetricSpace (G ⧸ H) :=
  MetricSpace.ofDistTopology (cosetDist H) (cosetDist_self H) (cosetDist_comm H)
    (cosetDist_triangle H hright) (cosetDist_topology H hright) (cosetDist_eq_zero H hright hH)


/-- The constructed metric has exactly the original quotient topology.
Math Workspace anchor: h-07ded43202aa51d4
-/
theorem quotientMetric_topology_eq :
    (quotientMetric H hright hH).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      QuotientGroup.instTopologicalSpace H := rfl

/-- Its distance is the actual infimum in the original formula. -/
theorem quotientMetric_dist_eq (x y : G) :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    dist (QuotientGroup.mk x : G ⧸ H) (QuotientGroup.mk y) =
      sInf (range (fun h : H => dist x (y * (h : G)))) :=
  cosetDist_mk_eq_sInf H hright x y

/-- Exact open-ball image formula, without closedness of the ball.
Math Workspace anchor: h-07ded43202aa51d4
-/
theorem ball_eq_image (x : G) (r : ℝ) :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    ball (QuotientGroup.mk x : G ⧸ H) r =
      (QuotientGroup.mk : G → G ⧸ H) '' ball x r := by
  letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
  ext q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  change cosetDist H (QuotientGroup.mk y) (QuotientGroup.mk x) < r ↔ _
  rw [cosetDist_comm H, cosetDist_mk_lt_iff H hright]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨y * (h : G), by simpa [mem_ball, dist_comm] using hh, mk_mul_subgroup H y h⟩
  · rintro ⟨z, hz, hzq⟩
    let h : H := ⟨y⁻¹ * z, QuotientGroup.eq.mp hzq.symm⟩
    exact ⟨h, by simpa [h, mem_ball, dist_comm] using hz⟩

variable (hleft : ∀ a x y : G, dist (a * x) (a * y) = dist x y)
include hleft

/-- The left group action is isometric on the genuine coset space.
Math Workspace anchor: h-07ded43202aa51d4
-/
theorem left_action_isometry (a : G) :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    Isometry (fun q : G ⧸ H => a • q) := by
  letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  change cosetDist H (QuotientGroup.mk (a * x)) (QuotientGroup.mk (a * y)) =
    cosetDist H (QuotientGroup.mk x) (QuotientGroup.mk y)
  apply eq_of_forall_gt_iff
  intro r
  rw [cosetDist_mk_lt_iff H hright, cosetDist_mk_lt_iff H hright]
  simp [mul_assoc, hleft]


/-- For a normal subgroup, left multiplication in the quotient group is isometric.
Math Workspace anchor: h-07ded43202aa51d4
-/
theorem left_mul_isometry [H.Normal] (a : G ⧸ H) :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    Isometry (fun q : G ⧸ H => a * q) := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
  exact left_action_isometry H hright hH hleft b

omit hleft in
/-- With a normal subgroup the quotient metric is right-invariant as well.
Math Workspace anchor: h-07ded43202aa51d4
-/
theorem right_mul_isometry [H.Normal] (a : G ⧸ H) :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    Isometry (fun q : G ⧸ H => q * a) := by
  letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
  change cosetDist H ((QuotientGroup.mk x : G ⧸ H) * QuotientGroup.mk b)
    (QuotientGroup.mk y * QuotientGroup.mk b) = cosetDist H (QuotientGroup.mk x) (QuotientGroup.mk y)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  apply eq_of_forall_gt_iff
  intro r
  rw [cosetDist_mk_lt_iff H hright, cosetDist_mk_lt_iff H hright]
  constructor
  · rintro ⟨h, hh⟩
    let k : H := ⟨b * (h : G) * b⁻¹, Subgroup.Normal.conj_mem inferInstance _ h.property b⟩
    refine ⟨k, ?_⟩
    have he := hright b⁻¹ (x * b) ((y * b) * (h : G))
    simpa [k, mul_assoc] using he.trans_lt hh
  · rintro ⟨h, hh⟩
    let k : H := ⟨b⁻¹ * (h : G) * b, by
      simpa using (Subgroup.Normal.conj_mem (H := H) inferInstance _ h.property b⁻¹)⟩
    refine ⟨k, ?_⟩
    have he := hright b x (y * (h : G))
    simpa [k, mul_assoc] using he.trans_lt hh

end MathLibrary.Topology.BiinvariantCosetMetric

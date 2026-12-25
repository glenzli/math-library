import MathLibrary.Analysis.Darboux

/-!
# Additivity and primitives for the Darboux integral

Cutting a partition at a division point preserves its closed cells. This
compatibility gives the interval properties of the integral for arbitrary
Darboux integrable functions.
-/

namespace MathLibrary.Analysis.Darboux

open Set Finset Filter
open scoped BigOperators Classical NNReal Topology

namespace Partition

variable {a b c : ℝ}

/-- Add a point in the underlying interval to the division points of a partition. -/
theorem exists_refinement_containing (P : Partition a b) (hc : c ∈ Icc a b) :
    ∃ Q : Partition a b, Q.Refines P ∧ c ∈ Q.points := by
  let points := insert c P.points
  have hleft : a ∈ points := Finset.mem_insert_of_mem P.left_mem_points
  have hright : b ∈ points := Finset.mem_insert_of_mem P.right_mem_points
  have hpoints (x : ℝ) (hx : x ∈ points) : x ∈ Icc a b := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc
    · exact P.points_subset hx
  obtain ⟨Q, hQ⟩ := exists_points points hleft hright hpoints
  refine ⟨Q, (P.refines_iff_points_subset Q).mpr ?_, ?_⟩
  · rw [hQ]
    exact fun _ hx => Finset.mem_insert_of_mem hx
  · rw [hQ]
    exact Finset.mem_insert_self _ _

/-- The union of the division points of adjacent partitions determines a partition. -/
theorem exists_join (P : Partition a c) (Q : Partition c b) :
    ∃ R : Partition a b, R.points = P.points ∪ Q.points := by
  apply exists_points _ (Finset.mem_union_left _ P.left_mem_points)
    (Finset.mem_union_right _ Q.right_mem_points)
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Icc_subset_Icc le_rfl Q.endpoints_ordered (P.points_subset hx)
  · exact Icc_subset_Icc P.endpoints_ordered le_rfl (Q.points_subset hx)

/-- A partition containing the cut point splits into a partition on each side. -/
theorem exists_split (R : Partition a b) (hc : c ∈ R.points) :
    ∃ (P : Partition a c) (Q : Partition c b), R.points = P.points ∪ Q.points := by
  have hcI := R.points_subset hc
  obtain ⟨P, hP⟩ := exists_points (R.points.filter fun x => x ≤ c)
    (Finset.mem_filter.mpr ⟨R.left_mem_points, hcI.1⟩)
    (Finset.mem_filter.mpr ⟨hc, le_rfl⟩)
    (fun x hx => ⟨(R.points_subset (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩)
  obtain ⟨Q, hQ⟩ := exists_points (R.points.filter fun x => c ≤ x)
    (Finset.mem_filter.mpr ⟨hc, le_rfl⟩)
    (Finset.mem_filter.mpr ⟨R.right_mem_points, hcI.2⟩)
    (fun x hx => ⟨(Finset.mem_filter.mp hx).2, (R.points_subset (Finset.mem_filter.mp hx).1).2⟩)
  refine ⟨P, Q, ?_⟩
  ext x
  rw [hP, hQ, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, ← and_or_left]
  simp only [le_total, and_true]

private theorem mem_left_of_mem_union (P : Partition a c) (Q : Partition c b) {x : ℝ}
    (hx : x ∈ P.points ∪ Q.points) (hxc : x ≤ c) : x ∈ P.points := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hx
  · have heq := le_antisymm hxc (Q.points_subset hx).1
    simpa only [heq] using P.right_mem_points

private theorem mem_right_of_mem_union (P : Partition a c) (Q : Partition c b) {x : ℝ}
    (hx : x ∈ P.points ∪ Q.points) (hcx : c ≤ x) : x ∈ Q.points := by
  rcases Finset.mem_union.mp hx with hx | hx
  · have heq := le_antisymm (P.points_subset hx).2 hcx
    simpa only [heq] using Q.left_mem_points
  · exact hx

/-- Joining at a common cut keeps all the original cells on either side. -/
theorem cells_of_union_points (P : Partition a c) (Q : Partition c b) (R : Partition a b)
    (h : R.points = P.points ∪ Q.points) : R.cells = P.cells ∪ Q.cells := by
  ext J
  constructor
  · intro hJ
    obtain ⟨hlo, hhi, hnone⟩ := (R.mem_cells_iff J).mp hJ
    have hcR : c ∈ R.points := by
      rw [h]
      exact Finset.mem_union_left _ P.right_mem_points
    rw [h] at hlo hhi
    by_cases hleft : J.upper 0 ≤ c
    · refine Finset.mem_union_left _ ((P.mem_cells_iff J).mpr ⟨?_, ?_, ?_⟩)
      · exact mem_left_of_mem_union P Q hlo ((J.lower_le_upper 0).trans hleft)
      · exact mem_left_of_mem_union P Q hhi hleft
      · intro x hx
        apply hnone x
        rw [h]
        exact Finset.mem_union_left _ hx
    · have hright : c ≤ J.lower 0 :=
        not_lt.mp fun hc => hnone c hcR ⟨hc, lt_of_not_ge hleft⟩
      refine Finset.mem_union_right _ ((Q.mem_cells_iff J).mpr ⟨?_, ?_, ?_⟩)
      · exact mem_right_of_mem_union P Q hlo hright
      · exact mem_right_of_mem_union P Q hhi (hright.trans (J.lower_le_upper 0))
      · intro x hx
        apply hnone x
        rw [h]
        exact Finset.mem_union_right _ hx
  · intro hJ
    apply (R.mem_cells_iff J).mpr
    rw [h]
    rcases Finset.mem_union.mp hJ with hJ | hJ
    · obtain ⟨hlo, hhi, hnone⟩ := (P.mem_cells_iff J).mp hJ
      refine ⟨Finset.mem_union_left _ hlo, Finset.mem_union_left _ hhi, ?_⟩
      intro x hx hinside
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hnone x hx hinside
      · exact hinside.2.not_ge ((P.points_subset hhi).2.trans (Q.points_subset hx).1)
    · obtain ⟨hlo, hhi, hnone⟩ := (Q.mem_cells_iff J).mp hJ
      refine ⟨Finset.mem_union_right _ hlo, Finset.mem_union_right _ hhi, ?_⟩
      intro x hx hinside
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hinside.1.not_ge ((P.points_subset hx).2.trans (Q.points_subset hlo).1)
      · exact hnone x hx hinside

theorem disjoint_cells (P : Partition a c) (Q : Partition c b) : Disjoint P.cells Q.cells := by
  refine Finset.disjoint_left.mpr fun J hP hQ => ?_
  have h₁ := (P.points_subset (P.upper_mem_points hP)).2
  have h₂ := (Q.points_subset (Q.lower_mem_points hQ)).1
  exact (J.lower_lt_upper 0).not_ge (h₁.trans h₂)

end Partition

variable {a b c u v w : ℝ} {f g : ℝ → ℝ}

theorem sums_of_union_points (P : Partition a c) (Q : Partition c b) (R : Partition a b)
    (hR : R.points = P.points ∪ Q.points) :
    lowerSum f R = lowerSum f P + lowerSum f Q ∧ upperSum f R = upperSum f P + upperSum f Q := by
  have hcells := P.cells_of_union_points Q R hR
  have hd := P.disjoint_cells Q
  exact ⟨by rw [lowerSum, hcells, Finset.sum_union hd]; rfl,
    by rw [upperSum, hcells, Finset.sum_union hd]; rfl⟩

private theorem exists_split_with_small_gap (hf : IntegrableOn f a b)
    (hac : a ≤ c) (hcb : c ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Partition a b) (P : Partition a c) (Q : Partition c b),
      R.points = P.points ∪ Q.points ∧ upperSum f R - lowerSum f R < ε := by
  obtain ⟨S, hS⟩ := (integrableOn_iff_exists_partition hf.1 hf.2.1 hf.2.2.1).mp hf ε hε
  obtain ⟨R, hr, hc⟩ := S.exists_refinement_containing ⟨hac, hcb⟩
  obtain ⟨P, Q, hR⟩ := R.exists_split hc
  have hmono := sums_of_refinement S R hr hf.2.1 hf.2.2.1
  exact ⟨R, P, Q, hR, by linarith [hmono.1, hmono.2.2]⟩

/-- Darboux integrability on an interval is equivalent to integrability on
both adjacent intervals determined by an arbitrary cut. -/
theorem integrableOn_split_iff (hac : a ≤ c) (hcb : c ≤ b) :
    IntegrableOn f a b ↔ IntegrableOn f a c ∧ IntegrableOn f c b := by
  have hleft : f '' Icc a c ⊆ f '' Icc a b := Set.image_mono (Icc_subset_Icc le_rfl hcb)
  have hright : f '' Icc c b ⊆ f '' Icc a b := Set.image_mono (Icc_subset_Icc hac le_rfl)
  constructor
  · intro hf
    have hl₁ := hf.2.1.mono hleft
    have hl₂ := hf.2.2.1.mono hleft
    have hr₁ := hf.2.1.mono hright
    have hr₂ := hf.2.2.1.mono hright
    have hsmall (ε : ℝ) (hε : 0 < ε) :
        ∃ (P : Partition a c) (Q : Partition c b),
          upperSum f P - lowerSum f P < ε ∧ upperSum f Q - lowerSum f Q < ε := by
      obtain ⟨R, P, Q, hR, hGap⟩ := exists_split_with_small_gap hf hac hcb hε
      obtain ⟨hL, hU⟩ := sums_of_union_points P Q R hR (f := f)
      have hl := lowerSum_le_upperSum P hl₁ hl₂
      have hr := lowerSum_le_upperSum Q hr₁ hr₂
      exact ⟨P, Q, by linarith, by linarith⟩
    constructor
    · refine (integrableOn_iff_exists_partition hac hl₁ hl₂).mpr fun ε hε => ?_
      obtain ⟨P, _, hp, _⟩ := hsmall ε hε
      exact ⟨P, hp⟩
    · refine (integrableOn_iff_exists_partition hcb hr₁ hr₂).mpr fun ε hε => ?_
      obtain ⟨_, Q, _, hq⟩ := hsmall ε hε
      exact ⟨Q, hq⟩
  · rintro ⟨hleft, hright⟩
    have hcover : f '' Icc a c ∪ f '' Icc c b = f '' Icc a b := by
      rw [← Set.image_union, Set.Icc_union_Icc_eq_Icc hac hcb]
    have hb₁ : BddBelow (f '' Icc a b) := hcover ▸ hleft.2.1.union hright.2.1
    have hb₂ : BddAbove (f '' Icc a b) := hcover ▸ hleft.2.2.1.union hright.2.2.1
    refine (integrableOn_iff_exists_partition (hac.trans hcb) hb₁ hb₂).mpr fun ε hε => ?_
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨P, hP⟩ := (integrableOn_iff_exists_partition hac hleft.2.1 hleft.2.2.1).mp hleft _ hhalf
    obtain ⟨Q, hQ⟩ := (integrableOn_iff_exists_partition hcb hright.2.1 hright.2.2.1).mp hright _ hhalf
    obtain ⟨R, hR⟩ := P.exists_join Q
    obtain ⟨hL, hU⟩ := sums_of_union_points P Q R hR (f := f)
    exact ⟨R, by linarith⟩

theorem IntegrableOn.restrict (hf : IntegrableOn f a b) (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) : IntegrableOn f u v := by
  have hu := ((integrableOn_split_iff hau (huv.trans hvb)).mp hf).2
  exact ((integrableOn_split_iff huv hvb).mp hu).1

theorem lowerIntegral_add_of_le (hf : IntegrableOn f a b) (hac : a ≤ c) (hcb : c ≤ b) :
    lowerIntegral f a c + lowerIntegral f c b = lowerIntegral f a b := by
  obtain ⟨hleft, hright⟩ := (integrableOn_split_iff hac hcb).mp hf
  by_contra hne
  let d := lowerIntegral f a c + lowerIntegral f c b - lowerIntegral f a b
  have hpos : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨R, P, Q, hR, hgap⟩ := exists_split_with_small_gap hf hac hcb hpos
  obtain ⟨hL, hU⟩ := sums_of_union_points P Q R hR (f := f)
  obtain ⟨hr₁, _, hr₂⟩ := integrals_between_sums R hf.2.1 hf.2.2.1
  obtain ⟨hp₁, _, hp₂⟩ := integrals_between_sums P hleft.2.1 hleft.2.2.1
  obtain ⟨hq₁, _, hq₂⟩ := integrals_between_sums Q hright.2.1 hright.2.2.1
  rw [← hf.2.2.2] at hr₂
  rw [← hleft.2.2.2] at hp₂
  rw [← hright.2.2.2] at hq₂
  have hlt : |d| < |d| := abs_lt.mpr ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  exact (lt_irrefl _) hlt

/-- The integral between two points of an interval is a difference of primitives. -/
theorem orientedIntegral_eq_endpoint_difference (hf : IntegrableOn f a b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    orientedIntegral f u v = lowerIntegral f a v - lowerIntegral f a u := by
  rcases le_or_gt u v with huv | hvu
  · have hInt := hf.restrict le_rfl hv.1 hv.2
    rw [orientedIntegral_of_le huv, ← lowerIntegral_add_of_le hInt hu.1 huv]
    ring
  · have hInt := hf.restrict le_rfl hu.1 hu.2
    rw [orientedIntegral_of_lt hvu, ← lowerIntegral_add_of_le hInt hv.1 hvu.le]
    ring

theorem orientedIntegral_add (hf : IntegrableOn f a b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hw : w ∈ Icc a b) :
    orientedIntegral f u v + orientedIntegral f v w = orientedIntegral f u w := by
  rw [orientedIntegral_eq_endpoint_difference hf hu hv,
    orientedIntegral_eq_endpoint_difference hf hv hw, orientedIntegral_eq_endpoint_difference hf hu hw]
  ring

theorem lowerIntegral_mono (hf : IntegrableOn f a b) (hg : IntegrableOn g a b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    lowerIntegral f a b ≤ lowerIntegral g a b := by
  haveI : Nonempty (Partition a b) := Partition.nonempty_of_le hf.1
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨P, rfl⟩
  refine le_trans (Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right ?_ (width_nonneg J))
    (integrals_between_sums P hg.2.1 hg.2.2.1).1
  refine le_csInf (Set.nonempty_Icc.mpr (J.lower_le_upper 0) |>.image g) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hlocal := hf.2.1.mono (Set.image_mono (P.closedCell_subset hJ))
  exact (cellInf_le hlocal hx).trans (hfg x (P.closedCell_subset hJ hx))

theorem orientedIntegral_mono_on (hf : IntegrableOn f a b) (hg : IntegrableOn g a b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    orientedIntegral f u v ≤ orientedIntegral g u v := by
  rw [orientedIntegral_of_le huv, orientedIntegral_of_le huv]
  exact lowerIntegral_mono (hf.restrict hu.1 huv hv.2) (hg.restrict hu.1 huv hv.2)
    (fun x hx => hfg x (Icc_subset_Icc hu.1 hv.2 hx))

theorem orientedIntegral_const (k : ℝ) :
    orientedIntegral (fun _ => k) a b = k * (b - a) := by
  rw [orientedIntegral_eq_intervalIntegral_of_continuousOn continuousOn_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem orientedIntegral_between_constants (hf : IntegrableOn f a b) {m M : ℝ}
    (hlo : ∀ x ∈ Icc a b, m ≤ f x) (hhi : ∀ x ∈ Icc a b, f x ≤ M) :
    m * (b - a) ≤ orientedIntegral f a b ∧ orientedIntegral f a b ≤ M * (b - a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hf.1⟩
  have hb : b ∈ Icc a b := ⟨hf.1, le_rfl⟩
  have hclo := integrableOn_of_continuousOn (f := fun _ => m) hf.1 continuousOn_const
  have hchi := integrableOn_of_continuousOn (f := fun _ => M) hf.1 continuousOn_const
  simpa only [orientedIntegral_const] using
    And.intro (orientedIntegral_mono_on hclo hf ha hb hf.1 hlo)
      (orientedIntegral_mono_on hf hchi ha hb hf.1 hhi)

private theorem abs_orientedIntegral_sub_const_le_of_le (hf : IntegrableOn f a b) {k ε : ℝ}
    (hclose : ∀ x ∈ Icc a b, |f x - k| ≤ ε) :
    |orientedIntegral f a b - k * (b - a)| ≤ ε * (b - a) := by
  have h (x : ℝ) (hx : x ∈ Icc a b) := abs_le.mp (hclose x hx)
  have hb := orientedIntegral_between_constants hf
    (m := k - ε) (M := k + ε)
    (fun x hx => by linarith [(h x hx).1]) (fun x hx => by linarith [(h x hx).2])
  exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- A pointwise bound on the deviation from a constant bounds the signed
integral's deviation by that bound times the length of the interval. -/
theorem abs_orientedIntegral_sub_const_le {k ε : ℝ}
    (hf : IntegrableOn f (min u v) (max u v)) (hclose : ∀ x ∈ uIcc u v, |f x - k| ≤ ε) :
    |orientedIntegral f u v - k * (v - u)| ≤ ε * |v - u| := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, max_eq_right huv] at hf
    rw [uIcc_of_le huv] at hclose
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact abs_orientedIntegral_sub_const_le_of_le hf hclose
  · rw [min_eq_right hvu, max_eq_left hvu] at hf
    rw [uIcc_of_ge hvu] at hclose
    have hb := abs_orientedIntegral_sub_const_le_of_le hf hclose
    have hneg : -orientedIntegral f u v - k * (u - v) =
        -(orientedIntegral f u v - k * (v - u)) := by ring
    rw [orientedIntegral_symm f u v, hneg, abs_neg] at hb
    rwa [abs_of_nonpos (sub_nonpos.mpr hvu), neg_sub]

theorem primitive_sub (hf : IntegrableOn f a b) (hc : c ∈ Icc a b)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    orientedIntegral f c v - orientedIntegral f c u = orientedIntegral f u v := by
  linarith [orientedIntegral_add hf hc hu hv]

theorem lipschitzOnWith_primitive (hf : IntegrableOn f a b) (hc : c ∈ Icc a b) {M : ℝ≥0}
    (hM : ∀ x ∈ Icc a b, |f x| ≤ M) :
    LipschitzOnWith M (fun x => orientedIntegral f c x) (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq, primitive_sub hf hc hy hx]
  have hInt := hf.restrict (le_min hy.1 hx.1) min_le_max (max_le hy.2 hx.2)
  have hclose (t : ℝ) (ht : t ∈ uIcc y x) : |f t - 0| ≤ (M : ℝ) := by
    simpa only [sub_zero] using hM t (uIcc_subset_Icc hy hx ht)
  simpa only [zero_mul, sub_zero] using abs_orientedIntegral_sub_const_le hInt hclose

theorem continuousOn_primitive (hf : IntegrableOn f a b) (hc : c ∈ Icc a b) :
    ContinuousOn (fun x => orientedIntegral f c x) (Icc a b) := by
  obtain ⟨m, hm⟩ := hf.2.1
  obtain ⟨M, hM⟩ := hf.2.2.1
  let K : ℝ≥0 := ⟨max |m| |M|, (abs_nonneg m).trans (le_max_left _ _)⟩
  apply (lipschitzOnWith_primitive hf hc (M := K) ?_).continuousOn
  refine fun x hx => abs_le.mpr ⟨?_, ?_⟩
  · exact (neg_le_neg (le_max_left |m| |M|)).trans ((neg_abs_le m).trans (hm ⟨x, hx, rfl⟩))
  · exact (hM ⟨x, hx, rfl⟩).trans ((le_abs_self M).trans (le_max_right _ _))

/-- The primitive of a Darboux integrable function has the relative
derivative given by its integrand at every relative continuity point. -/
theorem hasDerivWithinAt_primitive {x : ℝ} (hf : IntegrableOn f a b) (hc : c ∈ Icc a b)
    (hx : x ∈ Icc a b) (hcont : ContinuousWithinAt f (Icc a b) x) :
    HasDerivWithinAt (fun y => orientedIntegral f c y) (f x) (Icc a b) x := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  have hball : Metric.ball x δ ∈ 𝓝[Icc a b] x :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)
  filter_upwards [self_mem_nhdsWithin, hball] with y hy hydist
  have hInt := hf.restrict (le_min hx.1 hy.1) min_le_max (max_le hx.2 hy.2)
  have hlocal (t : ℝ) (ht : t ∈ uIcc x y) : |f t - f x| ≤ ε := by
    have hdist : dist t x ≤ dist y x := by
      simpa only [dist_comm x] using Real.dist_left_le_of_mem_uIcc ht
    have hfclose := hclose (uIcc_subset_Icc hx hy ht) (hdist.trans_lt hydist)
    simpa only [Real.dist_eq] using hfclose.le
  simp only [Real.norm_eq_abs, smul_eq_mul, primitive_sub hf hc hx hy, mul_comm (y - x)]
  exact abs_orientedIntegral_sub_const_le hInt hlocal

theorem hasDerivAt_primitive_of_mem_Ioo {x : ℝ} (hf : IntegrableOn f a b) (hc : c ∈ Icc a b)
    (hx : x ∈ Ioo a b) (hcont : ContinuousWithinAt f (Icc a b) x) :
    HasDerivAt (fun y => orientedIntegral f c y) (f x) x :=
  (hasDerivWithinAt_primitive hf hc (Ioo_subset_Icc_self hx) hcont).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem hasDerivWithinAt_primitive_left_endpoint (hf : IntegrableOn f a b) (hab : a < b)
    (hc : c ∈ Icc a b) (hcont : ContinuousWithinAt f (Icc a b) a) :
    HasDerivWithinAt (fun y => orientedIntegral f c y) (f a) (Ici a) a := by
  have hd := hasDerivWithinAt_primitive hf hc ⟨le_rfl, hab.le⟩ hcont
  rw [hasDerivWithinAt_iff_isLittleO, nhdsWithin_Icc_eq_nhdsGE hab] at hd
  exact HasDerivWithinAt.of_isLittleO hd

theorem hasDerivWithinAt_primitive_right_endpoint (hf : IntegrableOn f a b) (hab : a < b)
    (hc : c ∈ Icc a b) (hcont : ContinuousWithinAt f (Icc a b) b) :
    HasDerivWithinAt (fun y => orientedIntegral f c y) (f b) (Iic b) b := by
  have hd := hasDerivWithinAt_primitive hf hc ⟨hab.le, le_rfl⟩ hcont
  rw [hasDerivWithinAt_iff_isLittleO, nhdsWithin_Icc_eq_nhdsLE hab] at hd
  exact HasDerivWithinAt.of_isLittleO hd

end MathLibrary.Analysis.Darboux

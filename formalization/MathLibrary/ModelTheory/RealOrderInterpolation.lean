import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation in the real order

One point can be moved within a gap of a finite set while every point of that
set stays fixed. Two affine pieces inside the gap suffice, and the map is the
identity away from their common interval.
-/

set_option autoImplicit false

namespace MathLibrary.ModelTheory

private noncomputable def affineSegment (a b c d x : ℝ) : ℝ :=
  c + (d-c)/(b-a) * (x-a)

private theorem affineSegment_left (a b c d : ℝ) :
    affineSegment a b c d a = c := by simp [affineSegment]

private theorem affineSegment_right {a b : ℝ} (ab : a < b) (c d : ℝ) :
    affineSegment a b c d b = d := by
  rw [affineSegment, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt ab))]
  ring

private theorem affineSegment_strictMono {a b c d : ℝ} (ab : a < b) (cd : c < d) :
    StrictMono (affineSegment a b c d) := by
  intro x y xy
  have scales := mul_lt_mul_of_pos_left (sub_lt_sub_right xy a)
    (div_pos (sub_pos.mpr cd) (sub_pos.mpr ab))
  simpa only [affineSegment, add_comm c] using add_lt_add_left scales c

private theorem affineSegment_inverse {a b c d : ℝ} (ab : a < b) (cd : c < d) (x : ℝ) :
    affineSegment c d a b (affineSegment a b c d x) = x := by
  unfold affineSegment
  field_simp [sub_ne_zero.mpr (ne_of_gt ab), sub_ne_zero.mpr (ne_of_gt cd)]
  ring

private noncomputable def interpolateGap (lo hi b c x : ℝ) : ℝ :=
  if x ≤ lo then x
  else if x ≤ b then affineSegment lo b lo c x
  else if x ≤ hi then affineSegment b hi c hi x
  else x

private theorem interpolateGap_left {lo hi b c x : ℝ} (lo_x : lo ≤ x) (x_b : x ≤ b) :
    interpolateGap lo hi b c x = affineSegment lo b lo c x := by
  rcases lt_or_eq_of_le lo_x with before | equal
  · simp [interpolateGap, not_le.mpr before, x_b]
  · subst x
    simp [interpolateGap, affineSegment_left]

private theorem interpolateGap_right {lo hi b c x : ℝ} (lo_b : lo < b) (b_x : b ≤ x)
    (x_hi : x ≤ hi) :
    interpolateGap lo hi b c x = affineSegment b hi c hi x := by
  rcases lt_or_eq_of_le b_x with later | equal
  · simp [interpolateGap, not_le.mpr (lo_b.trans later), not_le.mpr later, x_hi]
  · subst x
    simp [interpolateGap, not_le.mpr lo_b, affineSegment_right lo_b, affineSegment_left]

private theorem interpolateGap_after {lo hi b c x : ℝ} (lo_b : lo < b) (b_hi : b < hi)
    (hi_x : hi ≤ x) : interpolateGap lo hi b c x = x := by
  rcases lt_or_eq_of_le hi_x with later | equal
  · simp [interpolateGap, not_le.mpr (lo_b.trans (b_hi.trans later)),
      not_le.mpr (b_hi.trans later), not_le.mpr later]
  · subst x
    simp [interpolateGap, not_le.mpr (lo_b.trans b_hi), not_le.mpr b_hi, affineSegment_right b_hi]

private theorem interpolateGap_strictMono {lo hi b c : ℝ}
    (lo_b : lo < b) (b_hi : b < hi) (lo_c : lo < c) (c_hi : c < hi) :
    StrictMono (interpolateGap lo hi b c) := by
  have low : StrictMonoOn (interpolateGap lo hi b c) (Set.Iic lo) := by
    intro x hx y hy xy
    change x ≤ lo at hx
    change y ≤ lo at hy
    simpa only [interpolateGap, if_pos hx, if_pos hy] using xy
  have left : StrictMonoOn (interpolateGap lo hi b c) (Set.Icc lo b) := by
    intro x hx y hy xy
    rw [interpolateGap_left hx.1 hx.2, interpolateGap_left hy.1 hy.2]
    exact affineSegment_strictMono lo_b lo_c xy
  have right : StrictMonoOn (interpolateGap lo hi b c) (Set.Icc b hi) := by
    intro x hx y hy xy
    rw [interpolateGap_right lo_b hx.1 hx.2, interpolateGap_right lo_b hy.1 hy.2]
    exact affineSegment_strictMono b_hi c_hi xy
  have high : StrictMonoOn (interpolateGap lo hi b c) (Set.Ici hi) := by
    intro x hx y hy xy
    rwa [interpolateGap_after lo_b b_hi hx, interpolateGap_after lo_b b_hi hy]
  have coverLow : Set.Iic lo ∪ Set.Icc lo b = Set.Iic b := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro (h | h)
      · exact h.trans lo_b.le
      · exact h.2
    · intro h
      exact (le_total x lo).imp_right fun h' => ⟨h',h⟩
  have coverHigh : Set.Icc b hi ∪ Set.Ici hi = Set.Ici b := by
    ext x
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact b_hi.le.trans h
    · intro h
      exact (le_total x hi).imp_left fun h' => ⟨h,h'⟩
  have lowAll := low.union left isGreatest_Iic
    (show IsLeast (Set.Icc lo b) lo from ⟨⟨le_rfl,lo_b.le⟩, fun _ hx => hx.1⟩)
  have highAll := right.union high
    (show IsGreatest (Set.Icc b hi) hi from ⟨⟨b_hi.le,le_rfl⟩, fun _ hx => hx.2⟩)
    isLeast_Ici
  rw [coverLow] at lowAll
  rw [coverHigh] at highAll
  exact lowAll.Iic_union_Ici highAll

private theorem interpolateGap_inverse {lo hi b c : ℝ}
    (lo_b : lo < b) (b_hi : b < hi) (lo_c : lo < c) (c_hi : c < hi) :
    Function.LeftInverse (interpolateGap lo hi c b) (interpolateGap lo hi b c) := by
  intro x
  by_cases first : x ≤ lo
  · simp [interpolateGap, first]
  by_cases second : x ≤ b
  · have lo_x := (not_le.mp first).le
    rw [interpolateGap_left lo_x second]
    have mono := (affineSegment_strictMono lo_b lo_c).monotone
    have lower : lo ≤ affineSegment lo b lo c x := by
      simpa only [affineSegment_left] using mono lo_x
    have upper : affineSegment lo b lo c x ≤ c := by
      simpa only [affineSegment_right lo_b] using mono second
    rw [interpolateGap_left lower upper, affineSegment_inverse lo_b lo_c]
  by_cases third : x ≤ hi
  · have b_x := (not_le.mp second).le
    rw [interpolateGap_right lo_b b_x third]
    have mono := (affineSegment_strictMono b_hi c_hi).monotone
    have lower : c ≤ affineSegment b hi c hi x := by
      simpa only [affineSegment_left] using mono b_x
    have upper : affineSegment b hi c hi x ≤ hi := by
      simpa only [affineSegment_right b_hi] using mono third
    rw [interpolateGap_right lo_c lower upper, affineSegment_inverse b_hi c_hi]
  · rw [interpolateGap_after lo_b b_hi (not_le.mp third).le,
        interpolateGap_after lo_c c_hi (not_le.mp third).le]

/-- Math Workspace anchor: h-45ea4d65426893e4 (Real order interpolation).
If two points have the same comparisons to a finite set, an increasing
bijection sends the first to the second and fixes that set pointwise. -/
theorem exists_real_orderIso_fixing_finite_set (P : Finset ℝ) (b c : ℝ)
    (same : ∀ p ∈ P, (p < b ↔ p < c) ∧ (b < p ↔ c < p)) :
    ∃ h : ℝ ≃o ℝ, h b = c ∧ ∀ p ∈ P, h p = p := by
  classical
  by_cases equal : b = c
  · exact ⟨OrderIso.refl ℝ, equal, fun _ _ => rfl⟩
  have b_not_in : b ∉ P := by
    intro hb
    obtain ⟨lower, upper⟩ := same b hb
    exact equal (le_antisymm (le_of_not_gt (fun h => (lt_irrefl b) (upper.mpr h)))
      (le_of_not_gt (fun h => (lt_irrefl b) (lower.mpr h))))
  have lo_exists : ∃ lo : ℝ, lo < b ∧ lo < c ∧ ∀ p ∈ P, p < b → p ≤ lo := by
    let S := P.filter (· < b)
    by_cases h : S.Nonempty
    · obtain ⟨lo, hlo, above⟩ := S.exists_max_image id h
      have parts := Finset.mem_filter.mp hlo
      exact ⟨lo, parts.2, (same lo parts.1).1.mp parts.2,
        fun p hp pb => above p (Finset.mem_filter.mpr ⟨hp,pb⟩)⟩
    · refine ⟨min b c - 1, by linarith [min_le_left b c], by linarith [min_le_right b c], ?_⟩
      intro p hp pb
      exact (h ⟨p,Finset.mem_filter.mpr ⟨hp,pb⟩⟩).elim
  have hi_exists : ∃ hi : ℝ, b < hi ∧ c < hi ∧ ∀ p ∈ P, b < p → hi ≤ p := by
    let S := P.filter (b < ·)
    by_cases h : S.Nonempty
    · obtain ⟨hi, hhi, below⟩ := S.exists_min_image id h
      have parts := Finset.mem_filter.mp hhi
      exact ⟨hi, parts.2, (same hi parts.1).2.mp parts.2,
        fun p hp bp => below p (Finset.mem_filter.mpr ⟨hp,bp⟩)⟩
    · refine ⟨max b c + 1, by linarith [le_max_left b c], by linarith [le_max_right b c], ?_⟩
      intro p hp bp
      exact (h ⟨p,Finset.mem_filter.mpr ⟨hp,bp⟩⟩).elim
  obtain ⟨lo, lo_b, lo_c, low⟩ := lo_exists
  obtain ⟨hi, b_hi, c_hi, high⟩ := hi_exists
  let f := interpolateGap lo hi b c
  have monotone := interpolateGap_strictMono lo_b b_hi lo_c c_hi
  have onto : Function.Surjective f := (interpolateGap_inverse lo_c c_hi lo_b b_hi).surjective
  let iso : ℝ ≃o ℝ :=
    ⟨Equiv.ofBijective f ⟨monotone.injective,onto⟩, fun {_ _} => monotone.le_iff_le⟩
  have maps : iso b = c := by
    change f b = c
    calc
      f b = affineSegment lo b lo c b := interpolateGap_left lo_b.le le_rfl
      _ = c := affineSegment_right lo_b lo c
  refine ⟨iso, maps, ?_⟩
  intro p hp
  change f p = p
  rcases lt_trichotomy p b with below | atB | above
  · simp [f, interpolateGap, low p hp below]
  · exact (b_not_in (atB ▸ hp)).elim
  · exact interpolateGap_after lo_b b_hi (high p hp above)

end MathLibrary.ModelTheory

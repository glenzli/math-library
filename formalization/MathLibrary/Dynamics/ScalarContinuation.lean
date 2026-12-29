import MathLibrary.Dynamics.ScalarMaximalExistence

open Set Function Filter Metric MeasureTheory
open scoped Topology NNReal
namespace MathLibrary.Dynamics

/-- Actual solutions with a common time interval for states in a neighborhood.
The Picard fixed point remains inside the chosen closed ball in the state space. -/
theorem scalar_common_local_interval {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : ScalarLocalLipschitz I f) (a : ℝ) (ha : a ∈ I) :
    ∃ d > 0, ∃ e > 0, ∀ b ∈ ball a d, ∃ y : ScalarSolution I f b,
      y.domain = Ioo (-e) e := by
  obtain ⟨K, U, hU, hl⟩ := hf a ha
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (hI.mem_nhds ha))
  let R : NNReal := ⟨d/2, by positivity⟩
  let r : NNReal := ⟨d/4, by positivity⟩
  have hsub : closedBall a (R : ℝ) ⊆ U ∩ I :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  let L : NNReal := ‖f a‖₊ + K*R + 1
  have hb (x : ℝ) (hx : x ∈ closedBall a (R : ℝ)) : ‖f x‖ ≤ (L : ℝ) := by
    have hxl := hl.norm_sub_le (hsub hx).1 (mem_of_mem_nhds hU)
    have hxd := mem_closedBall_iff_norm.mp hx
    calc
      ‖f x‖ ≤ ‖f x-f a‖ + ‖f a‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ)*‖x-a‖ + ‖f a‖ := add_le_add_left hxl _
      _ ≤ (K : ℝ)*(R : ℝ) + ‖f a‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hxd K.coe_nonneg) _
      _ ≤ L := by dsimp [L]; linarith
  let e : ℝ := (r : ℝ) / ((L : ℝ)+1)
  have he : 0 < e := by dsimp [e, r]; positivity
  let t₀ : Icc (-e) e := ⟨0, by constructor <;> linarith⟩
  have hpl : IsPicardLindelof (fun _ => f) t₀ a R r L K := by
    apply IsPicardLindelof.of_time_independent hb (hl.mono fun _ hx => (hsub hx).1)
    change (L : ℝ) * max (e-0) (0-(-e)) ≤ (R : ℝ) - (r : ℝ)
    simp only [sub_zero, zero_sub, neg_neg, max_self]
    have hrR : (R : ℝ) - (r : ℝ) = (r : ℝ) := by dsimp [R,r]; ring
    rw [hrR]
    dsimp [e]
    calc
      (L : ℝ) * ((r : ℝ)/((L : ℝ)+1)) =
        (r : ℝ) * ((L : ℝ)/((L : ℝ)+1)) := by ring
      _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity)).mpr (by linarith)) r.coe_nonneg
      _ = r := by ring
  refine ⟨(r : ℝ), by dsimp [r]; positivity, e, he, ?_⟩
  intro b hb'
  have hb'' : b ∈ closedBall a (r : ℝ) := ball_subset_closedBall hb'
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hb''
  have h0 : α.compProj 0 = b := by
    change α.compProj (t₀ : ℝ) = b
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hder (t : ℝ) (ht : t ∈ Icc (-e) e) :
      HasDerivWithinAt α.compProj (f (α.compProj t)) (Icc (-e) e) t := by
    apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hpl.mul_max_le)
      b ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  exact ⟨{
    domain := Ioo (-e) e
    curve := α.compProj
    open_domain := isOpen_Ioo
    ord_domain := ordConnected_Ioo
    zero_mem := ⟨by linarith, he⟩
    initial := h0
    range_mem := fun _ _ => (hsub (α.compProj_mem_closedBall hpl.mul_max_le)).2
    ode := fun t ht => (hder t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    }, rfl⟩

/-- Compact sets of states share a strictly positive local existence duration.
No finite-time trajectory limit or assumed continuation certificate is needed. -/
theorem scalar_compact_common_interval {I K : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : ScalarLocalLipschitz I f) (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ e > 0, ∀ b ∈ K, ∃ y : ScalarSolution I f b, Ioo (-e) e ⊆ y.domain := by
  let P : Set ℝ → Prop := fun S =>
    ∃ e > 0, ∀ b ∈ S, ∃ y : ScalarSolution I f b, Ioo (-e) e ⊆ y.domain
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, by norm_num, fun b hb => False.elim hb⟩
  · rintro S T hST ⟨e, he, h⟩
    exact ⟨e, he, fun b hb => h b (hST hb)⟩
  · rintro S T ⟨e, he, hS⟩ ⟨d, hd, hT⟩
    refine ⟨min e d, lt_min he hd, ?_⟩
    rintro b (hb | hb)
    · obtain ⟨y, hy⟩ := hS b hb
      exact ⟨y, (Ioo_subset_Ioo (by linarith [min_le_left e d]) (min_le_left e d)).trans hy⟩
    · obtain ⟨y, hy⟩ := hT b hb
      exact ⟨y, (Ioo_subset_Ioo (by linarith [min_le_right e d]) (min_le_right e d)).trans hy⟩
  · intro a ha
    obtain ⟨d, hd, e, he, H⟩ := scalar_common_local_interval hI hf a (hKI ha)
    refine ⟨ball a d, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hd), e, he, ?_⟩
    intro b hb
    obtain ⟨y, hy⟩ := H b hb
    exact ⟨y, hy.ge⟩

/-- The genuine maximal interval contains any common local existence duration
about a visited state; uses maximality and translation, not an assumed extension. -/
theorem scalar_maximal_contains_local_time {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ K : NNReal, LipschitzWith K f))
    (x : ScalarSolution I f a) (hx : x.Maximal) (s : ℝ) (hs : s ∈ x.domain)
    (y : ScalarSolution I f (x.curve s)) {t : ℝ} (ht : t ∈ y.domain) :
    s+t ∈ x.domain := by
  have hloc := scalar_local_lipschitz_of_smooth_or_global hI hf
  obtain ⟨z,hz,_,_⟩ := scalar_maximal_union hloc ⟨y⟩
  have ht' := (z.maximal_greatest hloc hz y).1 ht
  have htrans := (scalar_time_translation hI hf x hx s hs z hz).1
  rw [htrans] at ht'
  exact ht'

/-- Math Workspace anchor: h-2e4476951125d938
Any compact subset of the admissible state interval is exited on every
tail approaching a finite maximal time endpoint, in both time directions.
Supremum/infimum represent finite endpoints even when the other end is infinite. -/
theorem scalar_finite_endpoint_escape {I K : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ L : NNReal, LipschitzWith L f))
    (x : ScalarSolution I f a) (hx : x.Maximal)
    (hK : IsCompact K) (hKI : K ⊆ I) (r : ℝ) (hr : r ∈ x.domain) :
    (∀ β : ℝ, IsLUB x.domain β → ∃ t ∈ x.domain, r ≤ t ∧ t < β ∧ x.curve t ∉ K) ∧
    (∀ α : ℝ, IsGLB x.domain α → ∃ t ∈ x.domain, α < t ∧ t ≤ r ∧ x.curve t ∉ K) := by
  obtain ⟨e, he, H⟩ := scalar_compact_common_interval hI
    (scalar_local_lipschitz_of_smooth_or_global hI hf) hK hKI
  constructor
  · intro β hβ
    have hbnot : β ∉ x.domain := by
      intro hb
      obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (x.open_domain.mem_nhds hb)
      have hm : β+d/2 ∈ ball β d := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have := hβ.1 (hball hm)
      linarith
    have hrβ : r < β := lt_of_le_of_ne (hβ.1 hr) (fun h => hbnot (h ▸ hr))
    obtain ⟨t, ht, hlo, hhi⟩ := hβ.exists_between' hbnot (max_lt hrβ (by linarith : β-e < β))
    refine ⟨t, ht, (le_max_left _ _).trans hlo.le, hhi, ?_⟩
    intro htK
    obtain ⟨y, hy⟩ := H (x.curve t) htK
    have htime : β-t ∈ Ioo (-e) e := ⟨by linarith, by linarith [le_max_right r (β-e)]⟩
    have htβ := scalar_maximal_contains_local_time hI hf x hx t ht y (hy htime)
    apply hbnot
    convert htβ using 1; ring
  · intro α hα
    have hanot : α ∉ x.domain := by
      intro ha
      obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (x.open_domain.mem_nhds ha)
      have hm : α-d/2 ∈ ball α d := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have := hα.1 (hball hm)
      linarith
    have hαr : α < r := lt_of_le_of_ne (hα.1 hr) (fun h => hanot (h.symm ▸ hr))
    obtain ⟨t, ht, hlo, hhi⟩ := hα.exists_between' hanot (lt_min hαr (by linarith : α < α+e))
    refine ⟨t, ht, hlo, hhi.le.trans (min_le_left _ _), ?_⟩
    intro htK
    obtain ⟨y, hy⟩ := H (x.curve t) htK
    have htime : α-t ∈ Ioo (-e) e := ⟨by linarith [min_le_right r (α+e)], by linarith⟩
    have htα := scalar_maximal_contains_local_time hI hf x hx t ht y (hy htime)
    apply hanot
    convert htα using 1; ring

end MathLibrary.Dynamics

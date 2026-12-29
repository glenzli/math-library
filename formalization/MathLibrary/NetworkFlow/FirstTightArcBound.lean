import MathLibrary.NetworkFlow.FreeArcForest

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- The free arcs as a finite set, used to count the steps in a decomposition.

Math Workspace anchor: h-53a2f99bd93062da -/
noncomputable def freeArcFinset (lower upper f : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (· ∈ freeArcs lower upper f)

/-- Membership records exactly the strict lower and upper inequalities.

Math Workspace anchor: h-53a2f99bd93062da -/
@[simp]
theorem mem_freeArcFinset (lower upper f : E → ℝ) (e : E) :
    e ∈ freeArcFinset lower upper f ↔ e ∈ freeArcs lower upper f := by
  classical
  simp [freeArcFinset]

private noncomputable def timeToBound (lower upper f d : E → ℝ) (e : E) : ℝ :=
  if 0 < d e then (upper e - f e) / d e else (f e - lower e) / (-d e)

omit [Fintype E] in
private theorem timeToBound_pos {lower upper f d : E → ℝ} {e : E}
    (he : e ∈ freeArcs lower upper f) (hne : d e ≠ 0) :
    0 < timeToBound lower upper f d e := by
  by_cases hp : 0 < d e
  · rw [timeToBound, if_pos hp]
    exact div_pos (sub_pos.mpr he.2) hp
  · rw [timeToBound, if_neg hp]
    have hn : d e < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
    exact div_pos (sub_pos.mpr he.1) (neg_pos.mpr hn)

/-- The largest feasible positive step follows the supported circulation to a first arc bound.
The resulting feasible flow has strictly fewer free arcs.

Math Workspace anchor: h-53a2f99bd93062da -/
theorem exists_first_tight_bound {lower upper : E → ℝ} {supply : V → ℝ} {f d : E → ℝ}
    (hf : f ∈ G.flowPolytope lower upper supply) (hd : G.BalancedDirection (freeArcs lower upper f) d)
    (hne : d ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ f + r • d ∈ G.flowPolytope lower upper supply ∧
      (∀ q : ℝ, f + q • d ∈ G.flowPolytope lower upper supply → q ≤ r) ∧
      (freeArcFinset lower upper (f + r • d)).card < (freeArcFinset lower upper f).card := by
  classical
  let moving := Finset.univ.filter fun e => d e ≠ 0
  have hm (e : E) : e ∈ moving ↔ d e ≠ 0 := by simp [moving]
  have hsome : moving.Nonempty := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, (hm i).2 hi⟩
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image moving (timeToBound lower upper f d) hsome
  let r := timeToBound lower upper f d e
  have he0 : d e ≠ 0 := (hm e).1 he
  have hefree : e ∈ freeArcs lower upper f := by
    by_contra hb
    exact he0 (hd.1 e hb)
  have hr : 0 < r := timeToBound_pos hefree he0
  have hfnext : f + r • d ∈ G.flowPolytope lower upper supply := by
    refine G.feasible_add_smul_of_bounds hf hd r fun i => ?_
    change lower i ≤ f i + r * d i ∧ f i + r * d i ≤ upper i
    by_cases hi : d i = 0
    · simpa [hi] using hf.1 i
    · have hri : r ≤ timeToBound lower upper f d i := hmin i ((hm i).2 hi)
      by_cases hp : 0 < d i
      · rw [timeToBound, if_pos hp] at hri
        have hbig := (le_div_iff₀ hp).mp hri
        exact ⟨le_add_of_le_of_nonneg (hf.1 i).1 (mul_nonneg hr.le hp.le), by linarith⟩
      · have hn : d i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hi
        rw [timeToBound, if_neg hp] at hri
        have hsmall := (le_div_iff₀ (neg_pos.mpr hn)).mp hri
        exact ⟨by linarith,
          (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.le hn.le)).trans (hf.1 i).2⟩
  have htight : (f + r • d) e = lower e ∨ (f + r • d) e = upper e := by
    by_cases hp : 0 < d e
    · right
      have hs : r * d e = upper e - f e := by
        dsimp only [r]
        rw [timeToBound, if_pos hp, div_mul_cancel₀ _ hp.ne']
      change f e + r * d e = upper e
      linarith
    · left
      have hn : d e < 0 := lt_of_le_of_ne (le_of_not_gt hp) he0
      have hs : r * (-d e) = f e - lower e := by
        dsimp only [r]
        rw [timeToBound, if_neg hp, div_mul_cancel₀ _ (neg_pos.mpr hn).ne']
      change f e + r * d e = lower e
      linarith
  have hmax (q : ℝ) (hq : f + q • d ∈ G.flowPolytope lower upper supply) : q ≤ r := by
    have hb : lower e ≤ f e + q * d e ∧ f e + q * d e ≤ upper e := hq.1 e
    dsimp only [r, timeToBound]
    by_cases hp : 0 < d e
    · rw [if_pos hp, le_div_iff₀ hp]
      linarith
    · have hn : d e < 0 := lt_of_le_of_ne (le_of_not_gt hp) he0
      rw [if_neg hp, le_div_iff₀ (neg_pos.mpr hn)]
      linarith
  refine ⟨r, hr, hfnext, hmax, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)⟩
  · intro i hi
    rw [mem_freeArcFinset] at hi ⊢
    by_contra hnot
    have hdi : d i = 0 := hd.1 i hnot
    have heq : (f + r • d) i = f i := by
      change f i + r * d i = f i
      simp [hdi]
    exact hnot ⟨heq ▸ hi.1, heq ▸ hi.2⟩
  · intro hsame
    have hin : e ∈ freeArcFinset lower upper (f + r • d) :=
      hsame.symm ▸ (mem_freeArcFinset lower upper f e).2 hefree
    have he' := (mem_freeArcFinset lower upper (f + r • d) e).1 hin
    rcases htight with hlo | hhi
    · exact he'.1.ne' hlo
    · exact he'.2.ne hhi

/-- At a nonvertex, the free-edge detour gives two first-bound endpoints of a strict
convex decomposition, each with fewer free arcs.

Math Workspace anchor: h-53a2f99bd93062da -/
theorem exists_free_arc_split [Fintype V] {lower upper : E → ℝ} {supply : V → ℝ} {f : E → ℝ}
    (hf : f ∈ G.flowPolytope lower upper supply)
    (hnot : f ∉ (G.flowPolytope lower upper supply).extremePoints ℝ) :
    ∃ d : E → ℝ, G.BalancedDirection (freeArcs lower upper f) d ∧ d ≠ 0 ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
        f + α • d ∈ G.flowPolytope lower upper supply ∧
        f - β • d ∈ G.flowPolytope lower upper supply ∧
        (freeArcFinset lower upper (f + α • d)).card < (freeArcFinset lower upper f).card ∧
        (freeArcFinset lower upper (f - β • d)).card < (freeArcFinset lower upper f).card ∧
        f = (β / (α + β)) • (f + α • d) + (α / (α + β)) • (f - β • d) := by
  have hnforest : ¬ G.UndirectedForest (freeArcs lower upper f) :=
    fun h => hnot ((G.extreme_iff_free_arcs_forest hf).mpr h)
  unfold UndirectedForest at hnforest
  push Not at hnforest
  obtain ⟨e, he, hroute⟩ := hnforest
  obtain ⟨d, hd, hde⟩ := G.exists_balanced_direction_of_detour he hroute
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at hde
    exact zero_ne_one hde
  have hdn : G.BalancedDirection (freeArcs lower upper f) (-d) := by
    refine ⟨fun i hi => by simp [hd.1 i hi], fun v => ?_⟩
    rw [← neg_one_smul ℝ d, G.divergence_smul, hd.2 v, mul_zero]
  obtain ⟨α, ha, hp, _, hcp⟩ := G.exists_first_tight_bound hf hd hd0
  obtain ⟨β, hb, hm, _, hcm⟩ := G.exists_first_tight_bound hf hdn (neg_ne_zero.mpr hd0)
  rw [smul_neg, ← sub_eq_add_neg] at hm hcm
  refine ⟨d, hd, hd0, α, β, ha, hb, hp, hm, hcp, hcm, ?_⟩
  funext i
  change f i = β / (α + β) * (f i + α * d i) + α / (α + β) * (f i - β * d i)
  field_simp [(add_pos ha hb).ne']
  ring

end MathLibrary.NetworkFlow.Network

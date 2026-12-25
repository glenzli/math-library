import MathLibrary.Analysis.BoundedVariationJordan
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

/-!
# Pointwise Helly selection on a closed interval

Bounded sequences on a countable set admit a common pointwise-convergent
subsequence. For monotone functions, the two rational envelopes agree off
a countable set, to which the same selection is applied again.
-/

namespace MathLibrary.Analysis

open Filter Set
open scoped ENNReal Topology

private theorem diagonal_bounded_values {X : Type*} (D : Set X) (hD : D.Countable)
    (u : ℕ → X → ℝ) {M : ℝ}
    (hB : ∀ n, ∀ x ∈ D, u n x ∈ Icc (-M) M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ x ∈ D, ∃ ℓ : ℝ,
      Tendsto (fun n => u (ψ n) x) atTop (𝓝 ℓ) := by
  letI : Countable D := hD.to_subtype
  letI : CompactSpace (Icc (-M) M) := isCompact_iff_compactSpace.mp isCompact_Icc
  let data (n : ℕ) (x : D) : Icc (-M) M := ⟨u n x, hB n x x.2⟩
  obtain ⟨v, ψ, hψ, hT⟩ := CompactSpace.tendsto_subseq data
  refine ⟨ψ, hψ, fun x hx => ?_⟩
  have hc : Continuous (fun w : D → Icc (-M) M => (w ⟨x, hx⟩ : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply _)
  exact ⟨v ⟨x, hx⟩, hc.continuousAt.tendsto.comp hT⟩

/-- A uniformly bounded family of nondecreasing functions has a subsequence
converging at every point of the closed interval, including jump points. -/
theorem hellySelection_monotoneOn_Icc {a b M : ℝ} (hab : a ≤ b) (u : ℕ → ℝ → ℝ)
    (hu : ∀ n, MonotoneOn (u n) (Icc a b)) (hB : ∀ n, ∀ x ∈ Icc a b, u n x ∈ Icc (-M) M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℝ → ℝ, MonotoneOn v (Icc a b) ∧
      ∀ x ∈ Icc a b, Tendsto (fun n => u (ψ n) x) atTop (𝓝 (v x)) := by
  classical
  let D : Set ℝ := (range (fun r : ℚ => (r : ℝ)) ∩ Icc a b) ∪ {a, b}
  have hD : D.Countable := ((countable_range _).mono inter_subset_left).union
    ((finite_singleton b).insert a).countable
  have hDS : D ⊆ Icc a b := by
    refine union_subset inter_subset_right ?_
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩⟩
  have ha : a ∈ D := Or.inr (by simp)
  have hb : b ∈ D := Or.inr (by simp)
  have hBetween {s t : ℝ} (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) :
      ∃ r ∈ D, s < r ∧ r < t := by
    obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn hst
    exact ⟨r, Or.inl ⟨mem_range_self r, hs.trans hsr.le, hrt.le.trans ht⟩, hsr, hrt⟩
  obtain ⟨ψ, hψ, hψT⟩ := diagonal_bounded_values D hD u fun n x hx => hB n x (hDS hx)
  choose! d hd using hψT
  have hdB {x : ℝ} (hx : x ∈ D) : d x ∈ Icc (-M) M :=
    isClosed_Icc.mem_of_tendsto (hd x hx) (Eventually.of_forall fun n => hB (ψ n) x (hDS hx))
  have hdMono : MonotoneOn d D := fun s hs t ht hst =>
    le_of_tendsto_of_tendsto (hd s hs) (hd t ht) (Eventually.of_forall fun n =>
      hu (ψ n) (hDS hs) (hDS ht) hst)
  let below := fun x => d '' {r | r ∈ D ∧ r < x}
  let above := fun x => d '' {r | r ∈ D ∧ x < r}
  let lower := fun x => sSup (below x)
  let upper := fun x => sInf (above x)
  have hBelowB (x : ℝ) : BddAbove (below x) := ⟨M, by
    rintro _ ⟨r, hr, rfl⟩
    exact (hdB hr.1).2⟩
  have hAboveB (x : ℝ) : BddBelow (above x) := ⟨-M, by
    rintro _ ⟨r, hr, rfl⟩
    exact (hdB hr.1).1⟩
  have hBelowNonempty {x : ℝ} (hx : x ∈ Ioo a b) : (below x).Nonempty :=
    ⟨d a, mem_image_of_mem _ ⟨ha, hx.1⟩⟩
  have hAboveNonempty {x : ℝ} (hx : x ∈ Ioo a b) : (above x).Nonempty :=
    ⟨d b, mem_image_of_mem _ ⟨hb, hx.2⟩⟩
  have hOrder {x : ℝ} (hx : x ∈ Ioo a b) : lower x ≤ upper x := by
    refine csSup_le (hBelowNonempty hx) ?_
    rintro _ ⟨r, hr, rfl⟩
    refine le_csInf (hAboveNonempty hx) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hdMono hr.1 hs.1 (hr.2.trans hs.2).le
  have hSeparated {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y) :
      upper x ≤ lower y := by
    obtain ⟨r, hr, hxr, hry⟩ := hBetween hx.1.le hxy hy.2.le
    exact (csInf_le (hAboveB x) (mem_image_of_mem _ ⟨hr, hxr⟩)).trans
      (le_csSup (hBelowB y) (mem_image_of_mem _ ⟨hr, hry⟩))
  let exceptional := {x | x ∈ Ioo a b ∧ lower x < upper x}
  have hCount : exceptional.Countable := by
    have hRat (x : exceptional) : ∃ r : ℚ, lower x < (r : ℝ) ∧ (r : ℝ) < upper x :=
      exists_rat_btwn x.property.2
    choose rat hrat using hRat
    refine Set.countable_coe_iff.mp (Function.Injective.countable (f := rat) ?_)
    intro x y heq
    apply Subtype.ext
    rcases lt_trichotomy (x : ℝ) y with hlt | he | hgt
    · have h := hSeparated x.property.1 y.property.1 hlt
      have h' := (hrat y).1
      rw [← heq] at h'
      exact ((hrat x).2.not_ge (h.trans h'.le)).elim
    · exact he
    · have h := hSeparated y.property.1 x.property.1 hgt
      have h' := (hrat x).1
      rw [heq] at h'
      exact ((hrat y).2.not_ge (h.trans h'.le)).elim
  have hSqueeze {x : ℝ} (hx : x ∈ Ioo a b) (hxe : x ∉ exceptional) :
      Tendsto (fun n => u (ψ n) x) atTop (𝓝 (lower x)) := by
    have heq : lower x = upper x := le_antisymm (hOrder hx) (le_of_not_gt fun h => hxe ⟨hx, h⟩)
    have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    apply tendsto_order.mpr
    constructor
    · intro z hz
      obtain ⟨_, ⟨r, hr, rfl⟩, hzr⟩ := (lt_csSup_iff (hBelowB x) (hBelowNonempty hx)).mp hz
      filter_upwards [(tendsto_order.mp (hd r hr.1)).1 z hzr] with n hn
      exact hn.trans_le (hu (ψ n) (hDS hr.1) hxI hr.2.le)
    · intro z hz
      rw [heq] at hz
      obtain ⟨_, ⟨r, hr, rfl⟩, hrz⟩ := (csInf_lt_iff (hAboveB x) (hAboveNonempty hx)).mp hz
      filter_upwards [(tendsto_order.mp (hd r hr.1)).2 z hrz] with n hn
      exact (hu (ψ n) hxI (hDS hr.1) hr.2.le).trans_lt hn
  obtain ⟨χ, hχ, hχT⟩ := diagonal_bounded_values exceptional hCount (u ∘ ψ)
    fun n x hx => hB (ψ n) x ⟨hx.1.1.le, hx.1.2.le⟩
  have hAll : ∀ x ∈ Icc a b, ∃ ℓ : ℝ, Tendsto (fun n => u (ψ (χ n)) x) atTop (𝓝 ℓ) := by
    intro x hx
    rcases hx.1.eq_or_lt with he | hax
    · subst x
      exact ⟨d a, (hd a ha).comp hχ.tendsto_atTop⟩
    rcases hx.2.eq_or_lt with he | hxb
    · subst x
      exact ⟨d b, (hd b hb).comp hχ.tendsto_atTop⟩
    by_cases hxe : x ∈ exceptional
    · exact hχT x hxe
    · exact ⟨lower x, (hSqueeze ⟨hax, hxb⟩ hxe).comp hχ.tendsto_atTop⟩
  choose! v hv using hAll
  refine ⟨ψ ∘ χ, hψ.comp hχ, v, ?_, hv⟩
  exact fun x hx y hy hxy => le_of_tendsto_of_tendsto (hv x hx) (hv y hy)
    (Eventually.of_forall fun n => hu (ψ (χ n)) hx hy hxy)

private theorem eVariationOn_le_liminf_of_pointwise {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    eVariationOn g s ≤ liminf (fun n => eVariationOn (f n) s) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  exact le_liminf_of_le (h := (eVariationOn.lowerSemicontinuous_aux h hr).mono fun _ hn => hn.le)

/-- Helly selection under a finite uniform bound on left endpoint magnitude
plus variation. The lower limit is computed on the selected subsequence. -/
theorem hellySelection_boundedVariationOn_Icc {a b : ℝ} (hab : a ≤ b) (u : ℕ → ℝ → ℝ)
    (hBound : (⨆ n, ENNReal.ofReal |u n a| + eVariationOn (u n) (Icc a b)) ≠ ∞) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℝ → ℝ, BoundedVariationOn v (Icc a b) ∧
      (∀ x ∈ Icc a b, Tendsto (fun n => u (ψ n) x) atTop (𝓝 (v x))) ∧
      (eVariationOn v (Icc a b)).toReal ≤
        liminf (fun n => (eVariationOn (u (ψ n)) (Icc a b)).toReal) atTop := by
  let B := ⨆ n, ENNReal.ofReal |u n a| + eVariationOn (u n) (Icc a b)
  have hVar (n : ℕ) : eVariationOn (u n) (Icc a b) ≤ B :=
    (le_add_of_nonneg_left (zero_le (ENNReal.ofReal |u n a|))).trans
      (le_iSup (fun i => ENNReal.ofReal |u i a| + eVariationOn (u i) (Icc a b)) n)
  have hFin (n : ℕ) : BoundedVariationOn (u n) (Icc a b) := ne_top_of_le_ne_top hBound (hVar n)
  have hReal (n : ℕ) : |u n a| + (eVariationOn (u n) (Icc a b)).toReal ≤ B.toReal := by
    have h := ENNReal.toReal_mono hBound (le_iSup (fun n =>
      ENNReal.ofReal |u n a| + eVariationOn (u n) (Icc a b)) n)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (hFin n), ENNReal.toReal_ofReal (abs_nonneg _)] at h
    exact h
  let p (n : ℕ) (x : ℝ) := ((eVariationOn (u n) (Icc a x)).toReal + u n x - u n a) / 2
  let q (n : ℕ) (x : ℝ) := ((eVariationOn (u n) (Icc a x)).toReal - u n x + u n a) / 2
  have hJordan (n : ℕ) := boundedVariation_jordan_normalized hab (hFin n)
  have hp (n : ℕ) : MonotoneOn (p n) (Icc a b) := (hJordan n).2.2.1
  have hq (n : ℕ) : MonotoneOn (q n) (Icc a b) := (hJordan n).2.2.2.1
  have hBox (n : ℕ) (x : ℝ) (hx : x ∈ Icc a b) :
      p n x ∈ Icc (-B.toReal) B.toReal ∧ q n x ∈ Icc (-B.toReal) B.toReal := by
    obtain ⟨hP, hQ⟩ := (hJordan n).2.2.2.2.1 x hx
    have h0 : -B.toReal ≤ 0 := neg_nonpos.mpr ENNReal.toReal_nonneg
    have h1 := ENNReal.toReal_mono hBound (hVar n)
    exact ⟨⟨h0.trans hP.1, hP.2.trans h1⟩, ⟨h0.trans hQ.1, hQ.2.trans h1⟩⟩
  obtain ⟨σ, hσ, hσT⟩ := diagonal_bounded_values ({a} : Set ℝ) (countable_singleton a) u
    (M := B.toReal) (by
      intro n x hx
      have he : x = a := mem_singleton_iff.mp hx
      subst x
      exact abs_le.mp (by linarith [hReal n, ENNReal.toReal_nonneg (a := eVariationOn (u n) (Icc a b))]))
  obtain ⟨c, hc⟩ := hσT a (mem_singleton a)
  obtain ⟨τ, hτ, pLim, _, hP⟩ := hellySelection_monotoneOn_Icc hab (p ∘ σ)
    (fun n => hp (σ n)) (fun n x hx => (hBox (σ n) x hx).1)
  obtain ⟨ρ, hρ, qLim, _, hQ⟩ := hellySelection_monotoneOn_Icc hab (q ∘ σ ∘ τ)
    (fun n => hq (σ (τ n))) (fun n x hx => (hBox (σ (τ n)) x hx).2)
  let ψ := σ ∘ τ ∘ ρ
  let v := fun x => c + pLim x - qLim x
  have hT (x : ℝ) (hx : x ∈ Icc a b) : Tendsto (fun n => u (ψ n) x) atTop (𝓝 (v x)) := by
    have hC := hc.comp (hτ.comp hρ).tendsto_atTop
    have hPn := (hP x hx).comp hρ.tendsto_atTop
    have hSum := (hC.add hPn).sub (hQ x hx)
    exact hSum.congr (fun n => ((hJordan (ψ n)).2.2.2.2.2 hx).symm)
  have hLower := eVariationOn_le_liminf_of_pointwise hT
  have hUpper : liminf (fun n => eVariationOn (u (ψ n)) (Icc a b)) atTop ≤ B :=
    liminf_le_of_le (h := fun r hr => (hr.and (Eventually.of_forall fun n => hVar (ψ n))).exists.elim
      (fun _ ⟨h1, h2⟩ => h1.trans h2))
  have hV : BoundedVariationOn v (Icc a b) := ne_top_of_le_ne_top hBound (hLower.trans hUpper)
  refine ⟨ψ, hσ.comp (hτ.comp hρ), v, hV, hT, ?_⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  have hBdd : atTop.IsBoundedUnder (· ≤ ·) (fun n => (eVariationOn (u (ψ n)) (Icc a b)).toReal) := by
    refine ⟨B.toReal, ?_⟩
    simp only [eventually_map]
    exact Eventually.of_forall fun n => ENNReal.toReal_mono hBound (hVar (ψ n))
  by_cases hr0 : 0 ≤ r
  · have hlt : ENNReal.ofReal r < eVariationOn v (Icc a b) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hr0 hV).mpr hr
    apply le_liminf_of_le hBdd.isCoboundedUnder_ge
    exact (eVariationOn.lowerSemicontinuous_aux hT hlt).mono fun n hn =>
      (ENNReal.ofReal_le_iff_le_toReal (hFin (ψ n))).mp hn.le
  · exact le_liminf_of_le hBdd.isCoboundedUnder_ge (Eventually.of_forall fun _ =>
      (le_of_not_ge hr0).trans ENNReal.toReal_nonneg)

/-- The constant curves `uₙ(x) = n` have zero variation but no pointwise-
convergent subsequence on a nonempty interval. -/
theorem hellySelection_requires_anchor {a b : ℝ} (hab : a ≤ b) :
    (∀ n : ℕ, eVariationOn (fun _ : ℝ => (n : ℝ)) (Icc a b) = 0) ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ →
        ¬ ∃ v : ℝ → ℝ, ∀ x ∈ Icc a b, Tendsto (fun n => (ψ n : ℝ)) atTop (𝓝 (v x)) := by
  refine ⟨fun n => (eVariationOn.eq_zero_iff _).mpr (fun _ _ _ _ => edist_self (n : ℝ)), ?_⟩
  intro ψ hψ h
  obtain ⟨v, hv⟩ := h
  have hTop : Tendsto (fun n => (ψ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
  exact not_tendsto_nhds_of_tendsto_atTop hTop (v a) (hv a ⟨le_rfl, hab⟩)

end MathLibrary.Analysis

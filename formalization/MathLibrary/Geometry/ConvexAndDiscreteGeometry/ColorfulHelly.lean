import MathLibrary.Geometry.ConvexAndDiscreteGeometry.FiniteHelly
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.NearestPoint
import Mathlib.Analysis.Convex.Topology

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set

noncomputable section

variable {d : ℕ} {β : Fin (d + 1) → Type*} [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]

variable (F : ∀ i, β i → Set (EuclideanSpace ℝ (Fin d)))

/--
The convex hull of the selected intersection points inside each member gives
compact convex subfamilies with the same rainbow intersection hypothesis.
Math Workspace anchor: h-cca083d0a209da13
-/
theorem colorful_helly_compact_reduction (hconv : ∀ i j, Convex ℝ (F i j))
    (hrainbow : ∀ s : (∀ i, β i), (⋂ i, F i (s i)).Nonempty) :
    ∃ K : ∀ i, β i → Set (EuclideanSpace ℝ (Fin d)),
      (∀ i j, K i j ⊆ F i j) ∧ (∀ i j, (K i j).Nonempty) ∧
      (∀ i j, IsCompact (K i j)) ∧ (∀ i j, Convex ℝ (K i j)) ∧
      ∀ s : (∀ i, β i), (⋂ i, K i (s i)).Nonempty := by
  classical
  choose p hp using hrainbow
  let P (i : Fin (d + 1)) (j : β i) : Set (EuclideanSpace ℝ (Fin d)) := p '' {s : (∀ i, β i) | s i = j}
  let K (i : Fin (d + 1)) (j : β i) : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (P i j)
  let initial : ∀ i, β i := fun i => Classical.choice (inferInstance : Nonempty (β i))
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    apply convexHull_min _ (hconv i j)
    rintro _ ⟨s, hs, rfl⟩
    rw [← hs]
    exact mem_iInter.mp (hp s) i
  · intro i j
    let s := Function.update initial i j
    exact ⟨p s, subset_convexHull ℝ _ ⟨s, Function.update_self i j initial, rfl⟩⟩
  · intro i j
    have hfinite : (P i j).Finite := (Set.toFinite _).image p
    exact hfinite.isCompact_convexHull ℝ
  · intro i j
    exact convex_convexHull ℝ _
  · intro s
    exact ⟨p s, mem_iInter.mpr fun i => subset_convexHull ℝ _ ⟨s, rfl, rfl⟩⟩

/--
For compact convex families, a rainbow intersection whose nearest point has
maximal norm supplies a common point of one whole color.
Math Workspace anchor: h-cca083d0a209da13
-/
theorem colorful_helly_compact_euclidean (hcompact : ∀ i j, IsCompact (F i j))
    (hconv : ∀ i j, Convex ℝ (F i j))
    (hrainbow : ∀ s : (∀ i, β i), (⋂ i, F i (s i)).Nonempty) :
    ∃ i, (⋂ j, F i j).Nonempty := by
  classical
  let A (s : ∀ i, β i) : Set (EuclideanSpace ℝ (Fin d)) := ⋂ i, F i (s i)
  have hclosed (s : ∀ i, β i) : IsClosed (A s) :=
    isClosed_iInter fun i => (hcompact i (s i)).isClosed
  have hconvex (s : ∀ i, β i) : Convex ℝ (A s) := convex_iInter fun i => hconv i (s i)
  let nearest (s : ∀ i, β i) : (EuclideanSpace ℝ (Fin d)) :=
    convexProjection (hrainbow s) (hclosed s) (hconvex s) 0
  have hnear (s : ∀ i, β i) : IsNearestPoint (A s) 0 (nearest s) :=
    convexProjection_isNearest (hrainbow s) (hclosed s) (hconvex s) 0
  let initial : ∀ i, β i := fun i => Classical.choice (inferInstance : Nonempty (β i))
  obtain ⟨s, _, hmax0⟩ := Finset.exists_max_image Finset.univ
    (fun t : (∀ i, β i) => ‖nearest t‖) ⟨initial, Finset.mem_univ _⟩
  let p := nearest s
  let ρ := ‖p‖
  have hmax (t : ∀ i, β i) : ‖nearest t‖ ≤ ρ := hmax0 t (Finset.mem_univ _)
  have hpA : p ∈ A s := (hnear s).1
  by_cases hρ : ρ = 0
  · have hzero (i : Fin (d + 1)) (j : β i) : (0 : (EuclideanSpace ℝ (Fin d))) ∈ F i j := by
      let t := Function.update s i j
      have hnt : nearest t = 0 :=
        norm_eq_zero.mp (le_antisymm ((hmax t).trans_eq hρ) (norm_nonneg _))
      have hm := mem_iInter.mp (hnear t).1 i
      rw [hnt] at hm
      simpa only [t, Function.update_self] using hm
    exact ⟨0, 0, mem_iInter.mpr (hzero 0)⟩
  · let I : Option (Fin (d + 1)) → Set (EuclideanSpace ℝ (Fin d))
      | none => Metric.ball 0 ρ
      | some i => F i (s i)
    have hIconv (c : Option (Fin (d + 1))) (_ : c ∈ (Finset.univ : Finset _)) :
        Convex ℝ (I c) := by
      cases c with
      | none => exact convex_ball _ _
      | some i => exact hconv i (s i)
    have hmin (x : (EuclideanSpace ℝ (Fin d))) (hx : x ∈ A s) : ρ ≤ ‖x‖ := by
      simpa only [zero_sub, norm_neg] using (isNearestPoint_iff_norm_le.mp (hnear s)).2 x hx
    have hEmpty : (⋂ c ∈ (Finset.univ : Finset (Option (Fin (d + 1)))), I c) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hxA : x ∈ A s := mem_iInter.mpr fun i => mem_iInter₂.mp hx (some i) (Finset.mem_univ _)
      have hxball : x ∈ Metric.ball 0 ρ := mem_iInter₂.mp hx none (Finset.mem_univ _)
      exact (hmin x hxA).not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hxball)
    obtain ⟨t, _, htcard, htEmpty⟩ := (finite_helly_empty_iff hIconv).mp hEmpty
    have hnone : none ∈ t := by
      by_contra hn
      have hpT : p ∈ ⋂ c ∈ t, I c := by
        refine mem_iInter₂.mpr fun c hc => ?_
        cases c with
        | none => exact (hn hc).elim
        | some i => exact mem_iInter.mp hpA i
      rw [htEmpty] at hpT
      exact hpT
    have hmissing : ∃ i : Fin (d + 1), some i ∉ t := by
      by_contra! h
      have ht : t = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun c => ?_
        cases c with
        | none => exact hnone
        | some i => exact h i
      rw [ht, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at htcard
      omega
    let L : Set (EuclideanSpace ℝ (Fin d)) := ⋂ i, ⋂ (_ : some i ∈ t), F i (s i)
    have hpL : p ∈ L := mem_iInter₂.mpr fun i _ => mem_iInter.mp hpA i
    have hLclosed : IsClosed L :=
      isClosed_iInter fun i => isClosed_iInter fun _ => (hcompact i (s i)).isClosed
    have hLconv : Convex ℝ L := convex_iInter fun i => convex_iInter fun _ => hconv i (s i)
    have hLmin (x : (EuclideanSpace ℝ (Fin d))) (hx : x ∈ L) : ρ ≤ ‖x‖ := by
      by_contra! hlt
      have hxT : x ∈ ⋂ c ∈ t, I c := by
        refine mem_iInter₂.mpr fun c hc => ?_
        cases c with
        | none => simpa only [I, Metric.mem_ball, dist_zero_right] using hlt
        | some i => exact mem_iInter₂.mp hx i hc
      rw [htEmpty] at hxT
      exact hxT
    have hLnearest (x : (EuclideanSpace ℝ (Fin d))) (hx : x ∈ L) (hbound : ‖x‖ ≤ ρ) : IsNearestPoint L 0 x :=
      isNearestPoint_iff_norm_le.mpr ⟨hx, fun y hy => by
        simpa only [zero_sub, norm_neg] using hbound.trans (hLmin y hy)⟩
    obtain ⟨q, _, hunique⟩ := existsUnique_nearestPoint ⟨p, hpL⟩ hLclosed hLconv (0 : (EuclideanSpace ℝ (Fin d)))
    have hpq : p = q := hunique p (hLnearest p hpL le_rfl)
    obtain ⟨j, hj⟩ := hmissing
    refine ⟨j, p, mem_iInter.mpr fun k => ?_⟩
    let s' := Function.update s j k
    have hs'L : nearest s' ∈ L := by
      refine mem_iInter₂.mpr fun i hi => ?_
      have hine : i ≠ j := fun he => hj (he ▸ hi)
      have hm := mem_iInter.mp (hnear s').1 i
      simpa only [s', Function.update_of_ne hine] using hm
    have hs'p : nearest s' = p :=
      (hunique _ (hLnearest _ hs'L (hmax s'))).trans hpq.symm
    have hs'j := mem_iInter.mp (hnear s').1 j
    rw [hs'p] at hs'j
    simpa only [s', Function.update_self] using hs'j

/--
For d plus one finite nonempty families of convex sets in dimension d, if
every selection of one member per color intersects, a whole color intersects.
Math Workspace anchor: h-cca083d0a209da13
-/
theorem colorful_helly_euclidean (hconv : ∀ i j, Convex ℝ (F i j))
    (hrainbow : ∀ s : (∀ i, β i), (⋂ i, F i (s i)).Nonempty) :
    ∃ i, (⋂ j, F i j).Nonempty := by
  obtain ⟨K, hsub, _, hcompact, hKconv, hKrainbow⟩ :=
    colorful_helly_compact_reduction F hconv hrainbow
  obtain ⟨i, x, hx⟩ := colorful_helly_compact_euclidean K hcompact hKconv hKrainbow
  exact ⟨i, x, mem_iInter.mpr fun j => hsub i j (mem_iInter.mp hx j)⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry

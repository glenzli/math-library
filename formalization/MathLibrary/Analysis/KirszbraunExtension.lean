import MathLibrary.Analysis.HilbertConvexIntersection
import MathLibrary.Analysis.KirszbraunFiniteBalls
import MathLibrary.Analysis.ClosedConvexHilbertProjection
import Mathlib.Order.Zorn

/-!
# Kirszbraun extension in Hilbert spaces

Finite ball intersections give a value at every new point. Zorn's lemma
applied to compatible partial graphs gives the extension with the same
Lipschitz constant. There is no dimensional or separability assumption.
-/

namespace MathLibrary.Analysis.Kirszbraun

open Metric Set
open scoped NNReal Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- A Lipschitz map on any subset of a real inner product space extends to
the full space with the same constant, with complete inner product codomain.

Math Workspace anchor: h-536d7afc09bf6cc2 Kirszbraun 保常数延拓
-/
theorem exists_lipschitz_extension [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L : ℝ≥0} {A : Set X} (f : A → Y) (hf : LipschitzWith L f) :
    ∃ F : X → Y, LipschitzWith L F ∧ ∀ a : A, F a = f a := by
  classical
  let G₀ : Set (X × Y) := range (fun a : A => (a.1, f a))
  let Good (G : Set (X × Y)) : Prop :=
    G₀ ⊆ G ∧ ∀ p ∈ G, ∀ q ∈ G, dist p.2 q.2 ≤ L * dist p.1 q.1
  have hG₀ : Good G₀ := by
    refine ⟨Subset.rfl, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hf.dist_le_mul a b
  have hChain : ∀ c ⊆ {G | Good G}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {G | Good G}, ∀ G ∈ c, G ⊆ ub := by
    intro c hcs hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun G hGc => subset_sUnion_of_mem hGc⟩
    · obtain ⟨G, hGc⟩ := hne
      exact ((hcs hGc).1).trans (subset_sUnion_of_mem hGc)
    · intro p hp q hq
      obtain ⟨Gp, hpG, hp⟩ := mem_sUnion.mp hp
      obtain ⟨Gq, hqG, hq⟩ := mem_sUnion.mp hq
      rcases hc.total hpG hqG with h | h
      · exact (hcs hqG).2 p (h hp) q hq
      · exact (hcs hpG).2 p hp q (h hq)
  obtain ⟨G, hOld, hMax⟩ :=
    zorn_subset_nonempty {G | Good G} hChain G₀ hG₀
  have hGood : Good G := hMax.1
  have hTotal (x : X) : ∃ y : Y, (x, y) ∈ G := by
    by_contra! hMissing
    let c (p : G) : Y := p.1.2
    let r (p : G) : ℝ := L * dist p.1.1 x
    have hFinite (s : Finset G) : (⋂ i ∈ s, closedBall (c i) (r i)).Nonempty := by
      simp only [c, r, dist_eq_norm]
      apply finite_hilbert_ball_intersection _ _ x _ L.coe_nonneg
      intro i _ j _
      simpa only [dist_eq_norm] using hGood.2 i i.2 j j.2
    obtain ⟨y, hy⟩ := HilbertIntersection.closedBall_iInter_nonempty_of_finite c r hFinite
    have hBall (p : X × Y) (hp : p ∈ G) : dist y p.2 ≤ L * dist p.1 x :=
      mem_closedBall.mp (mem_iInter.mp hy ⟨p, hp⟩)
    have hNew : Good (insert (x, y) G) := by
      refine ⟨hOld.trans (subset_insert ..), ?_⟩
      intro p hp q hq
      rcases mem_insert_iff.mp hp with rfl | hp
      · rcases mem_insert_iff.mp hq with rfl | hq
        · simp
        · simpa only [dist_comm x q.1] using hBall q hq
      · rcases mem_insert_iff.mp hq with rfl | hq
        · simpa only [dist_comm p.2 y] using hBall p hp
        · exact hGood.2 p hp q hq
    have hBack : insert (x, y) G ⊆ G := (hMax.eq_of_le hNew (subset_insert ..)).ge
    exact hMissing y (hBack (mem_insert _ _))
  choose F hF using hTotal
  refine ⟨F, lipschitzWith_iff_dist_le_mul.mpr fun x x' => hGood.2 _ (hF x) _ (hF x'), ?_⟩
  intro a
  have h := hGood.2 (a.1, F a) (hF a) (a.1, f a) (hOld (mem_range_self a))
  exact dist_eq_zero.mp (le_antisymm (by simpa using h) dist_nonneg)

/-- The complex version uses the same norm and the real part of the inner
product to preserve the Lipschitz constant unchanged.

Math Workspace anchor: h-536d7afc09bf6cc2 Kirszbraun 保常数延拓
-/
theorem exists_lipschitz_extension_complex [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] {L : ℝ≥0} {A : Set X} (f : A → Y) (hf : LipschitzWith L f) :
    ∃ F : X → Y, LipschitzWith L F ∧ ∀ a : A, F a = f a := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  letI : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal ℂ Y
  exact exists_lipschitz_extension f hf


/-- The extension can take values in the same nonempty closed convex set
as the original data.

Math Workspace anchor: h-9b50ecf14f859483 闭凸值域的保常数延拓
Math Workspace anchor: h-2a1e93bafe37135f 最近点投影与闭凸值域
-/
theorem exists_lipschitz_extension_closed_convex [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {L : ℝ≥0} {A : Set X} {C : Set Y}
    (hC : C.Nonempty) (hClosed : IsClosed C) (hConvex : Convex ℝ C)
    (f : A → C) (hf : LipschitzWith L f) :
    ∃ F : X → C, LipschitzWith L F ∧ ∀ a : A, F a = f a := by
  have hf' : LipschitzWith L (fun a : A => (f a : Y)) :=
    lipschitzWith_iff_dist_le_mul.mpr fun a b => hf.dist_le_mul a b
  obtain ⟨F, hF, hAgree⟩ := exists_lipschitz_extension (fun a : A => (f a : Y)) hf'
  obtain ⟨hLip, hRestrict⟩ := ClosedConvexHilbertProjection.closedConvexProjection_comp_extension
    hC hClosed hConvex hF hAgree
  exact ⟨_, hLip, hRestrict⟩

end MathLibrary.Analysis.Kirszbraun

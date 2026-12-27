import MathLibrary.Topology.Rips.Correspondence
import MathLibrary.Topology.SimplicialCollapse.ElementaryCollapse
import Mathlib.Topology.Homotopy.Equiv

/-!
# Realizing the Rips projection and its section

The map on barycentric coordinates sums the weights in each fiber. For contiguous vertex
maps, their affine interpolation stays in the simplex on the union of the two images.
Applied to a pullback Rips filtration this gives a homotopy equivalence at each scale.
-/

namespace MathLibrary.Topology.Rips

open Finset Set
open scoped BigOperators
open MathLibrary.Topology.SimplicialCollapse
  (face_simplex face_simplex_mono realization realization_mono)

noncomputable section

variable {V W Z : Type*}

/-- Push barycentric coefficients along the vertex map by summing each fiber. -/
def push [Fintype V] [DecidableEq W] (f : V → W) (x : V → ℝ) (w : W) : ℝ :=
  ∑ v, if f v = w then x v else 0

theorem push_id [Fintype V] [DecidableEq V] (x : V → ℝ) : push id x = x := by
  funext v
  change (∑ w, if w = v then x w else 0) = x v
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ v)]

theorem push_comp [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq Z]
    (f : V → W) (g : W → Z) (x : V → ℝ) :
    push g (push f x) = push (g ∘ f) x := by
  funext z
  change (∑ w, if g w = z then ∑ v, if f v = w then x v else 0 else 0) = _
  calc
    _ = ∑ w, ∑ v, if g w = z ∧ f v = w then x v else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : g w = z <;> simp [h]
    _ = ∑ v, ∑ w, if w = f v then (if g (f v) = z then x v else 0) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : w = f v
      · subst w
        simp
      · simp [h, Ne.symm h]
    _ = _ := by
      change (∑ v, ∑ w, if w = f v then (if g (f v) = z then x v else 0) else 0) =
        ∑ v, if g (f v) = z then x v else 0
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

section Maps

variable [Fintype V] [Fintype W] [DecidableEq W]

private theorem push_mem_face_simplex (f : V → W) {σ : Finset V} {x : V → ℝ}
    (hx : x ∈ face_simplex σ) : push f x ∈ face_simplex (σ.image f) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w
    exact Finset.sum_nonneg fun v _ => by
      by_cases h : f v = w
      · simpa only [if_pos h] using hx.1.1 v
      · simp [h]
  · change ∑ w, (∑ v, if f v = w then x v else 0) = 1
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true] using hx.1.2
  · intro w hw
    apply Finset.sum_eq_zero
    intro v _
    by_cases h : f v = w
    · have hv : v ∉ σ := fun hv => hw (h ▸ Finset.mem_image_of_mem f hv)
      simp [h, hx.2 v hv]
    · simp [h]

omit [Fintype W] in
private theorem continuous_push (f : V → W) : Continuous (push f) := by
  refine continuous_pi fun w => continuous_finset_sum _ fun v _ => ?_
  by_cases h : f v = w
  · simpa only [if_pos h] using (continuous_apply v : Continuous fun x : V → ℝ => x v)
  · simpa only [if_neg h] using (continuous_const : Continuous fun _ : V → ℝ => (0 : ℝ))

/-- The continuous map of barycentric realizations induced by a simplicial vertex map. -/
def realization_map {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {f : V → W} (h : K.map f ≤ L) : C(realization K, realization L) := by
  have hm (x : realization K) : push f x.val ∈ realization L := by
    obtain ⟨σ, hσ, hx⟩ := Set.mem_iUnion₂.mp x.property
    exact Set.mem_iUnion₂.mpr ⟨σ.image f, map_le_iff.mp h σ hσ, push_mem_face_simplex f hx⟩
  exact ⟨fun x => ⟨push f x.val, hm x⟩, ((continuous_push f).comp continuous_subtype_val).subtype_mk hm⟩

/-- Realizing a simplicial vertex map commutes with realization of both inclusions.

Math Workspace anchor: h-b6d0c4bdb89323cb 满射拉回的层级截面与实现同伦等价。 -/
theorem realization_map_natural {K K' : PreAbstractSimplicialComplex V}
    {L L' : PreAbstractSimplicialComplex W} {f : V → W} (hK : K ≤ K') (hL : L ≤ L')
    (h : K.map f ≤ L) (h' : K'.map f ≤ L') :
    (ContinuousMap.inclusion (realization_mono hL)).comp (realization_map h) =
      (realization_map h').comp (ContinuousMap.inclusion (realization_mono hK)) :=
  rfl

/-- Contiguous vertex maps give a continuous homotopy by affine interpolation within each
simplex on the union of the vertex images.

Math Workspace anchor: h-2664a2b6a187a84d 相邻顶点映射的几何实现同伦。 -/
def realization_homotopy {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} {f g : V → W}
    (hf : K.map f ≤ L) (hg : K.map g ≤ L) (hc : Contiguous K L f g) :
    ContinuousMap.Homotopy (realization_map hf) (realization_map hg) := by
  let F (t : unitInterval) (x : realization K) : W → ℝ :=
    (1 - (t : ℝ)) • push f x.val + (t : ℝ) • push g x.val
  have hstay (p : unitInterval × realization K) : F p.1 p.2 ∈ realization L := by
    obtain ⟨σ, hσ, hx⟩ := Set.mem_iUnion₂.mp p.2.property
    refine Set.mem_iUnion₂.mpr ⟨σ.image f ∪ σ.image g, hc σ hσ, ?_⟩
    have hfx : push f p.2.val ∈ face_simplex (σ.image f ∪ σ.image g) :=
      face_simplex_mono Finset.subset_union_left (push_mem_face_simplex f hx)
    have hgx : push g p.2.val ∈ face_simplex (σ.image f ∪ σ.image g) :=
      face_simplex_mono Finset.subset_union_right (push_mem_face_simplex g hx)
    refine ⟨(convex_stdSimplex ℝ W) hfx.1 hgx.1
      (sub_nonneg.mpr (unitInterval.le_one p.1)) (unitInterval.nonneg p.1)
      (sub_add_cancel 1 (p.1 : ℝ)), ?_⟩
    intro w hw
    change (1 - (p.1 : ℝ)) * push f p.2.val w + (p.1 : ℝ) * push g p.2.val w = 0
    simp [hfx.2 w hw, hgx.2 w hw]
  have ht : Continuous (fun p : unitInterval × realization K => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : unitInterval × realization K => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hF : Continuous (fun p : unitInterval × realization K => F p.1 p.2) :=
    ((continuous_const.sub ht).smul ((continuous_push f).comp hx)).add
      (ht.smul ((continuous_push g).comp hx))
  exact
    { toFun := fun p => ⟨F p.1 p.2, hstay p⟩
      continuous_toFun := hF.subtype_mk hstay
      map_zero_left := fun x => Subtype.ext (by simp [F, realization_map])
      map_one_left := fun x => Subtype.ext (by simp [F, realization_map]) }

end Maps

section Functorial

variable [Fintype V] [Fintype W] [Fintype Z] [DecidableEq W] [DecidableEq Z]

omit [Fintype V] [Fintype W] [Fintype Z] in
private theorem composition_map_le {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} {M : PreAbstractSimplicialComplex Z}
    {f : V → W} {g : W → Z} (hf : K.map f ≤ L) (hg : L.map g ≤ M) :
    K.map (g ∘ f) ≤ M := by
  apply map_le_iff.mpr
  intro σ hσ
  rw [← Finset.image_image]
  exact map_le_iff.mp hg _ (map_le_iff.mp hf σ hσ)

theorem realization_map_comp {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} {M : PreAbstractSimplicialComplex Z}
    {f : V → W} {g : W → Z} (hf : K.map f ≤ L) (hg : L.map g ≤ M) :
    (realization_map hg).comp (realization_map hf) =
      realization_map (composition_map_le hf hg) := by
  ext x : 1
  exact Subtype.ext (push_comp f g x.val)

end Functorial

section Projections

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [Fintype V] in
private theorem identity_map_le (K : PreAbstractSimplicialComplex V) : K.map id ≤ K :=
  map_le_iff.mpr fun σ hσ => by simpa using hσ

theorem realization_map_id (K : PreAbstractSimplicialComplex V) :
    realization_map (identity_map_le K) = ContinuousMap.id (realization K) := by
  ext x : 1
  exact Subtype.ext (push_id x.val)

/-- Projection from a pullback Rips complex is a homotopy equivalence at each fixed
threshold, with the realization of the chosen vertex section as its inverse.

Math Workspace anchor: h-b6d0c4bdb89323cb 满射拉回的层级截面与实现同伦等价。 -/
def projection_realization_equiv (d : W → W → ℝ) {p : V → W} {s : W → V}
    (hs : Function.LeftInverse p s) (r : ℝ) :
    ContinuousMap.HomotopyEquiv (realization (rips (pullback d p) r)) (realization (rips d r)) := by
  let hp := projection_map_le d p r
  let hv := section_map_le d hs r
  refine ⟨realization_map hp, realization_map hv, ?_, ?_⟩
  · rw [realization_map_comp, ← realization_map_id]
    exact ⟨realization_homotopy (composition_map_le hp hv) _
      (section_projection_contiguous d hs r)⟩
  · have hpost (x : W) : (p ∘ s) x = x := hs x
    have h : (realization_map hp).comp (realization_map hv) = ContinuousMap.id _ := by
      ext x : 1
      apply Subtype.ext
      change push p (push s x.val) = x.val
      rw [push_comp, funext hpost]
      exact push_id x.val
    exact h ▸ ContinuousMap.Homotopic.refl _

end Projections

namespace Correspondence

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (R : Correspondence X Y)
    [Fintype R.points] [DecidableEq R.points]

/-- For every threshold, the same first-coordinate section realizes the homotopy inverse. -/
def fst_realization_equiv (r : ℝ) :
    ContinuousMap.HomotopyEquiv (realization (rips R.fst_dist r))
      (realization (rips (dist : X → X → ℝ) r)) :=
  projection_realization_equiv dist (Function.rightInverse_surjInv R.fst_surjective) r

/-- For every threshold, the same second-coordinate section realizes the homotopy inverse. -/
def snd_realization_equiv (r : ℝ) :
    ContinuousMap.HomotopyEquiv (realization (rips R.snd_dist r))
      (realization (rips (dist : Y → Y → ℝ) r)) :=
  projection_realization_equiv dist (Function.rightInverse_surjInv R.snd_surjective) r

end Correspondence

end

end MathLibrary.Topology.Rips

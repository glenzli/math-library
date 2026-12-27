import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Vietoris–Rips filtrations of pullback distances

The filtration is defined directly by its pairwise distance condition. The diagonal pairs
are included, so a negative threshold gives the empty complex for a pseudometric. Pullback
along a noninjective vertex map permits distance-zero copies.
-/

namespace MathLibrary.Topology.Rips

open Finset Set

variable {V W : Type*}

/-- The nonempty finite vertex sets whose pairwise dissimilarities are at most the threshold. -/
def rips (d : V → V → ℝ) (r : ℝ) : PreAbstractSimplicialComplex V where
  faces := {σ | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, d x y ≤ r}
  isRelLowerSet_faces := by
    intro σ hσ
    exact ⟨hσ.1, fun _ hsub hne => ⟨hne, fun x hx y hy => hσ.2 x (hsub hx) y (hsub hy)⟩⟩

theorem mem_rips_faces {d : V → V → ℝ} {r : ℝ} {σ : Finset V} :
    σ ∈ (rips d r).faces ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, d x y ≤ r :=
  Iff.rfl

theorem rips_mono (d : V → V → ℝ) : Monotone (rips d) :=
  fun _ _ hle _ hσ => ⟨hσ.1, fun x hx y hy => (hσ.2 x hx y hy).trans hle⟩

theorem rips_eq_bot_of_neg {d : V → V → ℝ} (hdiag : ∀ x, d x x = 0) {r : ℝ} (hr : r < 0) :
    rips d r = ⊥ := by
  apply le_antisymm _ bot_le
  intro σ hσ
  obtain ⟨x, hx⟩ := hσ.1
  exact hr.not_ge (hdiag x ▸ hσ.2 x hx x hx)

/-- The pullback dissimilarity. For a pseudometric on the target it equals the induced
pseudometric's distance, and different source vertices may have distance zero. -/
def pullback (d : W → W → ℝ) (p : V → W) (x y : V) : ℝ := d (p x) (p y)

variable [DecidableEq W]

theorem mem_pullback_rips_iff (d : W → W → ℝ) (p : V → W) (r : ℝ) (σ : Finset V) :
    σ ∈ (rips (pullback d p) r).faces ↔ σ.image p ∈ (rips d r).faces := by
  constructor
  · intro hσ
    refine ⟨hσ.1.image _, ?_⟩
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hσ.2 x' hx' y' hy'
  · intro hσ
    exact ⟨Finset.image_nonempty.mp hσ.1, fun x hx y hy =>
      hσ.2 _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)⟩

theorem map_le_iff {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {f : V → W} : K.map f ≤ L ↔ ∀ σ ∈ K.faces, σ.image f ∈ L.faces := by
  constructor
  · intro h σ hσ
    exact h (Set.mem_image_of_mem _ hσ)
  · intro h σ hσ
    obtain ⟨τ, hτ, rfl⟩ := hσ
    exact h τ hτ

/-- The map of nonempty faces induced by a vertex map that sends every face to a face. -/
def face_map {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {f : V → W} (h : K.map f ≤ L) : K.faces → L.faces :=
  fun σ => ⟨σ.val.image f, map_le_iff.mp h σ.val σ.property⟩

theorem face_map_natural {K K' : PreAbstractSimplicialComplex V}
    {L L' : PreAbstractSimplicialComplex W} {f : V → W}
    (hK : K ≤ K') (hL : L ≤ L') (h : K.map f ≤ L) (h' : K'.map f ≤ L') :
    Set.inclusion hL ∘ face_map h = face_map h' ∘ Set.inclusion hK :=
  rfl

theorem projection_map_le (d : W → W → ℝ) (p : V → W) (r : ℝ) :
    (rips (pullback d p) r).map p ≤ rips d r :=
  map_le_iff.mpr fun σ hσ => (mem_pullback_rips_iff d p r σ).mp hσ

/-- Projection commutes with inclusion at every pair of thresholds.

Math Workspace anchor: h-b6d0c4bdb89323cb 满射拉回的层级截面与实现同伦等价。 -/
theorem projection_face_natural (d : W → W → ℝ) (p : V → W) {r r' : ℝ} (h : r ≤ r') :
    Set.inclusion (rips_mono d h) ∘ face_map (projection_map_le d p r) =
      face_map (projection_map_le d p r') ∘ Set.inclusion (rips_mono (pullback d p) h) :=
  face_map_natural (rips_mono (pullback d p) h) (rips_mono d h) _ _

variable [DecidableEq V]

/-- Contiguity requires the union of the two vertex images of each face to be a target face. -/
def Contiguous (K : PreAbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex W) (f g : V → W) : Prop :=
  ∀ σ ∈ K.faces, σ.image f ∪ σ.image g ∈ L.faces

theorem section_map_le (d : W → W → ℝ) {p : V → W} {s : W → V}
    (hs : Function.LeftInverse p s) (r : ℝ) : (rips d r).map s ≤ rips (pullback d p) r :=
  map_le_iff.mpr fun σ hσ => (mem_pullback_rips_iff d p r (σ.image s)).mpr (by
    have hsection (x : W) : p (s x) = x := hs x
    simpa only [Finset.image_image, Function.comp_def, hsection, Finset.image_id'] using hσ)

theorem section_face_natural (d : W → W → ℝ) {p : V → W} {s : W → V}
    (hs : Function.LeftInverse p s) {r r' : ℝ} (h : r ≤ r') :
    Set.inclusion (rips_mono (pullback d p) h) ∘ face_map (section_map_le d hs r) =
      face_map (section_map_le d hs r') ∘ Set.inclusion (rips_mono d h) :=
  face_map_natural (rips_mono d h) (rips_mono (pullback d p) h) _ _

theorem projection_section_on_faces (d : W → W → ℝ) {p : V → W} {s : W → V}
    (hs : Function.LeftInverse p s) (r : ℝ) :
    face_map (projection_map_le d p r) ∘ face_map (section_map_le d hs r) = id := by
  funext σ
  apply Subtype.ext
  change (σ.val.image s).image p = σ.val
  have hsection (x : W) : p (s x) = x := hs x
  simp [Finset.image_image, Function.comp_def, hsection]

theorem section_projection_contiguous (d : W → W → ℝ) {p : V → W} {s : W → V}
    (hs : Function.LeftInverse p s) (r : ℝ) :
    Contiguous (rips (pullback d p) r) (rips (pullback d p) r) (s ∘ p) id := by
  intro σ hσ
  apply (mem_pullback_rips_iff d p r _).mpr
  have hproject := (mem_pullback_rips_iff d p r σ).mp hσ
  have hsection (x : W) : p (s x) = x := hs x
  simpa only [Finset.image_union, Finset.image_image, Function.comp_def, hsection, id_eq, Finset.union_self]
    using hproject

/-- For a surjection, a single chosen section gives maps and contiguity at every threshold.

Math Workspace anchor: h-b6d0c4bdb89323cb 满射拉回的层级截面与实现同伦等价。 -/
theorem exists_filtered_section (d : W → W → ℝ) {p : V → W} (hp : Function.Surjective p) :
    ∃ s : W → V, ∃ hs : Function.LeftInverse p s,
      (∀ r, (rips d r).map s ≤ rips (pullback d p) r) ∧
      (∀ {r r'} (h : r ≤ r'),
        Set.inclusion (rips_mono (pullback d p) h) ∘ face_map (section_map_le d hs r) =
          face_map (section_map_le d hs r') ∘ Set.inclusion (rips_mono d h)) ∧
      (∀ r, face_map (projection_map_le d p r) ∘ face_map (section_map_le d hs r) = id) ∧
      ∀ r, Contiguous (rips (pullback d p) r) (rips (pullback d p) r) (s ∘ p) id := by
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  refine ⟨s, hs, section_map_le d hs, ?_, projection_section_on_faces d hs,
    section_projection_contiguous d hs⟩
  exact fun h => section_face_natural d hs h

end MathLibrary.Topology.Rips

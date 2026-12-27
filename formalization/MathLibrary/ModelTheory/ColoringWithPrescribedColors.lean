import MathLibrary.ModelTheory.ColoringTheory
import Mathlib.Data.Finset.Preimage

/-!
# Extending a precoloring by compactness

Additional vertices form a complete palette. Joining a precolored vertex to
each incompatible palette vertex lets ordinary graph coloring encode the
prescribed color.
-/

set_option autoImplicit false

namespace MathLibrary.ModelTheory

universe u

private def paletteRelation {V : Type u} {k : ℕ}
    (E : V → V → Prop) {A : Set V} (prescribed : A → Fin k) :
    V ⊕ Fin k → V ⊕ Fin k → Prop
  | Sum.inl v, Sum.inl w => E v w
  | Sum.inr c, Sum.inr d => c ≠ d
  | Sum.inl v, Sum.inr c => ∃ hv : v ∈ A, prescribed ⟨v,hv⟩ ≠ c
  | Sum.inr c, Sum.inl v => ∃ hv : v ∈ A, prescribed ⟨v,hv⟩ ≠ c

private theorem finitely_colorable_palette_graph {V : Type u} {k : ℕ} (hk : 0 < k)
    (E : V → V → Prop) {A : Set V} (prescribed : A → Fin k)
    (localExtension : ∀ F : Finset V, ∃ χ : F → Fin k,
      ProperVertexColoring (fun v w : F => E v.val w.val) χ ∧
      ∀ (v : F) (hv : v.val ∈ A), χ v = prescribed ⟨v.val,hv⟩)
    (F : Finset (V ⊕ Fin k)) :
    VertexColorable (fun v w : F => paletteRelation E prescribed v.val w.val) k := by
  classical
  let old := F.preimage (Sum.inl : V → V ⊕ Fin k) Sum.inl_injective.injOn
  obtain ⟨localχ, proper, agrees⟩ := localExtension old
  let color (a : V ⊕ Fin k) : Fin k :=
    Sum.elim (fun v => if h : v ∈ old then localχ ⟨v,h⟩ else ⟨0,hk⟩) id a
  refine ⟨fun a => color a.val, fun {a b} edge => ?_⟩
  cases ha : a.val with
  | inl v =>
    have hv : v ∈ old := Finset.mem_preimage.mpr (ha ▸ a.property)
    cases hb : b.val with
    | inl w =>
      have hw : w ∈ old := Finset.mem_preimage.mpr (hb ▸ b.property)
      have adj : E v w := by simpa only [ha,hb,paletteRelation] using edge
      simpa [color,ha,hb,hv,hw] using
        proper (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) adj
    | inr d =>
      obtain ⟨vPrescribed, ne⟩ :
          ∃ h : v ∈ A, prescribed ⟨v,h⟩ ≠ d := by
        simpa only [ha,hb,paletteRelation] using edge
      simpa [color,ha,hb,hv,agrees ⟨v,hv⟩ vPrescribed] using ne
  | inr c =>
    cases hb : b.val with
    | inl w =>
      have hw : w ∈ old := Finset.mem_preimage.mpr (hb ▸ b.property)
      obtain ⟨wPrescribed, ne⟩ :
          ∃ h : w ∈ A, prescribed ⟨w,h⟩ ≠ c := by
        simpa only [ha,hb,paletteRelation] using edge
      simpa [color,ha,hb,hw,agrees ⟨w,hw⟩ wPrescribed] using ne.symm
    | inr d =>
      simpa [color,ha,hb,paletteRelation] using edge

/-- Math Workspace anchor: h-ae445b30af187f4f (An exact precoloring extension).
A precoloring extends if it can be extended on every finite induced subgraph. -/
theorem extends_coloring_iff_all_finite_induced {V : Type u} {k : ℕ} (hk : 0 < k)
    (E : V → V → Prop) {A : Set V} (prescribed : A → Fin k) :
    (∃ χ : V → Fin k, ProperVertexColoring E χ ∧ ∀ v : A, χ v.val = prescribed v) ↔
    (∀ F : Finset V, ∃ χ : F → Fin k,
      ProperVertexColoring (fun v w : F => E v.val w.val) χ ∧
      ∀ (v : F) (hv : v.val ∈ A), χ v = prescribed ⟨v.val,hv⟩) := by
  constructor
  · rintro ⟨χ,proper,agrees⟩ F
    exact ⟨fun v => χ v.val, fun {v w} edge => proper edge, fun v hv => agrees ⟨v.val,hv⟩⟩
  · intro finite
    obtain ⟨χ,proper⟩ := (vertexColorable_iff_all_finite_induced (paletteRelation E prescribed) hk).mpr
      (finitely_colorable_palette_graph hk E prescribed finite)
    let palette (c : Fin k) := χ (Sum.inr c)
    have inj : Function.Injective palette := by
      intro c d equal
      by_contra different
      exact proper (v := Sum.inr c) (w := Sum.inr d) different equal
    let rename := Equiv.ofBijective palette ⟨inj, Finite.surjective_of_injective inj⟩
    refine ⟨fun v => rename.symm (χ (Sum.inl v)), ?_, ?_⟩
    · intro v w edge equal
      exact proper (v := Sum.inl v) (w := Sum.inl w) edge (rename.symm.injective equal)
    · intro v
      let c := rename.symm (χ (Sum.inl v.val))
      by_contra different
      have equal : χ (Sum.inr c) = χ (Sum.inl v.val) := rename.apply_symm_apply _
      exact proper (v := Sum.inl v.val) (w := Sum.inr c) ⟨v.property, fun eq => different eq.symm⟩ equal.symm

end MathLibrary.ModelTheory

import Mathlib.Topology.CompactOpen

/-!
# Mathlib reuse: joint composition for the compact-open topology

Only the intermediate space is assumed locally compact Hausdorff.
The outer-function-first product order in the textbook is obtained
by composing Mathlib's existing joint continuity with the factor swap.
-/

open Set Topology

variable {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace T] [LocallyCompactSpace Y] [T2Space Y]

example : Continuous (fun p : C(Y, Z) × C(X, Y) => p.1.comp p.2) :=
  ContinuousMap.continuous_comp'.comp continuous_swap

example : Continuous (fun p : C(X, Y) × C(Y, Z) => p.2.comp p.1) :=
  ContinuousMap.continuous_comp'

example (f : T → C(Y, Z)) (g : T → C(X, Y))
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => (f t).comp (g t)) :=
  hf.compCM hg

example (K : Set X) (hK : IsCompact K) (U : Set Z) (hU : IsOpen U) :
    IsOpen ((fun p : C(Y, Z) × C(X, Y) => p.1.comp p.2) ⁻¹'
      {h : C(X, Z) | MapsTo h K U}) :=
  (ContinuousMap.isOpen_setOf_mapsTo hK hU).preimage
    (ContinuousMap.continuous_comp'.comp continuous_swap)

example (f : C(Y, Z)) (g : C(X, Y)) (K : Set X) (hK : IsCompact K)
    (U : Set Z) (hU : IsOpen U) (h : MapsTo (f ∘ g) K U) :
    ∃ (V L : Set Y), IsOpen V ∧ IsCompact L ∧
      g '' K ⊆ V ∧ V ⊆ L ∧ MapsTo f L U ∧
      ({f' : C(Y, Z) | MapsTo f' L U} ×ˢ {g' : C(X, Y) | MapsTo g' K V}) ⊆
        (fun p : C(Y, Z) × C(X, Y) => p.1.comp p.2) ⁻¹'
          {h' : C(X, Z) | MapsTo h' K U} := by
  obtain ⟨L, hKL, hLc, hLU⟩ :=
    exists_mem_nhdsSet_isCompact_mapsTo f.continuous (hK.image g.continuous) hU
      (mapsTo_image_iff.2 h)
  rw [← subset_interior_iff_mem_nhdsSet] at hKL
  refine ⟨interior L, L, isOpen_interior, hLc, hKL, interior_subset, hLU, ?_⟩
  rintro ⟨f', g'⟩ ⟨hf', hg'⟩
  exact hf'.comp (hg'.mono_right interior_subset)

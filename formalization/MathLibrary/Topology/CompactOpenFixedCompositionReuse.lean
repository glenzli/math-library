import Mathlib.Topology.CompactOpen

/-!
# Mathlib reuse: fixed precomposition and postcomposition

The spaces of continuous maps in these examples have their actual compact-open
topology. No compactness or separation assumptions are made on the three spaces.
-/

open Set Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

example (g : C(X, Y)) :
    Continuous (fun f : C(Y, Z) => f.comp g) :=
  ContinuousMap.continuous_precomp g

example (f : C(Y, Z)) :
    Continuous (fun g : C(X, Y) => f.comp g) :=
  ContinuousMap.continuous_postcomp f

example (g : C(X, Y)) (K : Set X) (U : Set Z) :
    (fun f : C(Y, Z) => f.comp g) ⁻¹' {h : C(X, Z) | MapsTo h K U} =
      {f : C(Y, Z) | MapsTo f (g '' K) U} := by
  ext f
  change MapsTo (f.comp g) K U ↔ MapsTo f (g '' K) U
  change MapsTo (f ∘ g) K U ↔ MapsTo f (g '' K) U
  exact (Set.mapsTo_image_iff (f := (f : Y → Z)) (g := (g : X → Y))).symm

example (f : C(Y, Z)) (K : Set X) (U : Set Z) :
    (fun g : C(X, Y) => f.comp g) ⁻¹' {h : C(X, Z) | MapsTo h K U} =
      {g : C(X, Y) | MapsTo g K (f ⁻¹' U)} := by
  ext g
  rfl

example (g : C(X, Y)) (K : Set X) (hK : IsCompact K) (U : Set Z) (hU : IsOpen U) :
    IsOpen ((fun f : C(Y, Z) => f.comp g) ⁻¹' {h : C(X, Z) | MapsTo h K U}) :=
  (ContinuousMap.isOpen_setOf_mapsTo hK hU).preimage (ContinuousMap.continuous_precomp g)

example (f : C(Y, Z)) (K : Set X) (hK : IsCompact K) (U : Set Z) (hU : IsOpen U) :
    IsOpen ((fun g : C(X, Y) => f.comp g) ⁻¹' {h : C(X, Z) | MapsTo h K U}) :=
  (ContinuousMap.isOpen_setOf_mapsTo hK hU).preimage (ContinuousMap.continuous_postcomp f)

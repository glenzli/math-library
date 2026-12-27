import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The Stone–Čech extension of a proper map preserves the original fibers
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.PerfectStoneCech

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The canonical Stone–Čech extension of a continuous map. -/
noncomputable def betaMap (f : X → Y) (hf : Continuous f) : StoneCech X → StoneCech Y :=
  stoneCechExtend (continuous_stoneCechUnit.comp hf)

private theorem betaMap_unit (f : X → Y) (hf : Continuous f) (x : X) :
    betaMap f hf (stoneCechUnit x) = stoneCechUnit (f x) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp hf) x

/-- Math Workspace anchor: h-adebb464ec2b8849
For a proper map, the fiber of its Stone–Čech extension over the canonical
image of a point consists exactly of the canonical image of the original fiber.
The target is completely regular Hausdorff, so its canonical map is an embedding. -/
theorem betaMap_fiber [T35Space Y] {f : X → Y} (hf : IsProperMap f) (y : Y) :
    betaMap f hf.continuous ⁻¹' {stoneCechUnit y} =
      stoneCechUnit '' (f ⁻¹' {y}) := by
  ext z
  constructor
  · intro hz
    by_contra hn
    let F : Set (StoneCech X) := stoneCechUnit '' (f ⁻¹' {y})
    have hF : IsClosed F :=
      ((hf.isCompact_preimage isCompact_singleton).image continuous_stoneCechUnit).isClosed
    have hdis : Disjoint F ({z} : Set (StoneCech X)) := by simpa [F] using hn
    obtain ⟨O, P, hO, hP, hFO, hzP, hOP⟩ :=
      normal_separation hF isClosed_singleton hdis
    let U : Set X := (stoneCechUnit : X → StoneCech X) ⁻¹' O
    have hU : IsOpen U := hO.preimage continuous_stoneCechUnit
    let V : Set Y := (f '' Uᶜ)ᶜ
    have hV : IsOpen V := (hf.isClosedMap _ hU.isClosed_compl).isOpen_compl
    have hyV : y ∈ V := by
      rintro ⟨x, hx, hxy⟩
      exact hx (hFO ⟨x, hxy, rfl⟩)
    obtain ⟨V', hV', hVeq⟩ := isInducing_stoneCechUnit.isOpen_iff.mp hV
    have hyV' : stoneCechUnit y ∈ V' := by
      change y ∈ stoneCechUnit ⁻¹' V'
      rw [hVeq]
      exact hyV
    let W : Set (StoneCech X) := betaMap f hf.continuous ⁻¹' V' ∩ P
    have hW : IsOpen W :=
      (hV'.preimage (continuous_stoneCechExtend (continuous_stoneCechUnit.comp hf.continuous))).inter hP
    have hzW : z ∈ W := by
      refine ⟨?_, hzP (mem_singleton z)⟩
      change betaMap f hf.continuous z ∈ V'
      have hz' : betaMap f hf.continuous z = stoneCechUnit y := hz
      rwa [hz']
    obtain ⟨x, hx⟩ := denseRange_stoneCechUnit.exists_mem_open hW ⟨z, hzW⟩
    have hx' : betaMap f hf.continuous (stoneCechUnit x) ∈ V' := hx.1
    rw [betaMap_unit] at hx'
    have hfxV : f x ∈ V := by
      rw [← hVeq]
      exact hx'
    have hxU : x ∈ U := by
      by_contra hnot
      exact hfxV ⟨x, hnot, rfl⟩
    exact (Set.disjoint_left.mp hOP) hxU hx.2
  · rintro ⟨x, hx, rfl⟩
    change betaMap f hf.continuous (stoneCechUnit x) = stoneCechUnit y
    rw [betaMap_unit, show f x = y from hx]

/-- Math Workspace anchor: h-adebb464ec2b8849
The inverse image of the entire canonical target subspace consists
exactly of the canonical source subspace. Surjectivity of the map is
not required for this inverse image assertion. -/
theorem betaMap_preimage_range [T35Space Y] {f : X → Y} (hf : IsProperMap f) :
    betaMap f hf.continuous ⁻¹' range (stoneCechUnit : Y → StoneCech Y) =
      range (stoneCechUnit : X → StoneCech X) := by
  ext z
  constructor
  · rintro ⟨y, hy⟩
    have hz : z ∈ betaMap f hf.continuous ⁻¹' {stoneCechUnit y} := hy.symm
    rw [betaMap_fiber hf y] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨f x, (betaMap_unit f hf.continuous x).symm⟩

end MathLibrary.Topology.PerfectStoneCech

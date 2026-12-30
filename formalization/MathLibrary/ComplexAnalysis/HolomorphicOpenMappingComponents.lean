import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Connected.LocallyConnected

namespace MathLibrary.ComplexAnalysis
open Complex Set Filter Classical
open scoped Topology

/-- Math Workspace anchor: h-368459e7af4eb93e -/
theorem holomorphic_open_mapping_connected {U : Set ℂ} {f : ℂ→ℂ}
    (hU : IsOpen U) (hc : IsConnected U) (hf : DifferentiableOn ℂ f U)
    (hne : ¬∃ c : ℂ, EqOn f (fun _=>c) U) :
    ∀ V⊆U, IsOpen V → IsOpen (f '' V) := by
  exact ((hf.analyticOnNhd hU).is_constant_or_isOpen hc.isPreconnected).resolve_left hne

/-- Math Workspace anchor: h-368459e7af4eb93e -/
theorem holomorphic_open_mapping_componentwise_iff {U : Set ℂ} {f : ℂ→ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    (∀ V⊆U, IsOpen V → IsOpen (f '' V)) ↔
      ∀ a∈U, ¬∃ c : ℂ, EqOn f (fun _=>c) (connectedComponentIn U a) := by
  constructor
  · intro hopen a ha
    rintro ⟨c,hconst⟩
    have hC : IsOpen (connectedComponentIn U a) := hU.connectedComponentIn
    have haC := mem_connectedComponentIn ha
    have himage : f '' connectedComponentIn U a={c} := by
      ext w
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact mem_singleton_iff.mpr (hconst hz)
      · intro hw
        exact ⟨a,haC,(hconst haC).trans (mem_singleton_iff.mp hw).symm⟩
    have ho := hopen (connectedComponentIn U a) (connectedComponentIn_subset U a) hC
    rw [himage] at ho
    exact not_isOpen_singleton c ho
  · intro hnon V hVU hV
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a,ha,rfl⟩
    let C := connectedComponentIn U a
    have haU := hVU ha
    have haC : a∈C := mem_connectedComponentIn haU
    have hC : IsOpen C := hU.connectedComponentIn
    have hCU : C⊆U := connectedComponentIn_subset U a
    have hCA : AnalyticOnNhd ℂ f C := (hf.analyticOnNhd hU).mono hCU
    have hOpenC := (hCA.is_constant_or_isOpen isPreconnected_connectedComponentIn).resolve_left (hnon a haU)
    have hopen := hOpenC (V∩C) inter_subset_right (hV.inter hC)
    have himg : f a∈f '' (V∩C) := mem_image_of_mem f ⟨ha,haC⟩
    exact mem_of_superset (hopen.mem_nhds himg) (image_mono inter_subset_left)

end MathLibrary.ComplexAnalysis

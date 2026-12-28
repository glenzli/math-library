import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# Mathlib reuse: Cantor parametrization of nonempty compact metric spaces

The exact textbook statement is already the Hausdorff–Alexandroff
theorem in Mathlib. The following anonymous examples check its specified
domain, codomain and full continuous-surjective assertion, and the
closed-map, quotient-topology and closed-fiber consequences. They do
not introduce a new named theorem or recreate the standard proof.
-/

open Set Topology

variable (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]

example : ∃ f : (ℕ → Bool) → X, Continuous f ∧ Function.Surjective f :=
  exists_nat_bool_continuous_surjective_of_compact X

example : ∃ f : (ℕ → Bool) → X,
    Continuous f ∧ Function.Surjective f ∧ IsClosedMap f ∧ IsQuotientMap f := by
  obtain ⟨f,hc,hs⟩ := exists_nat_bool_continuous_surjective_of_compact X
  exact ⟨f,hc,hs,hc.isClosedMap,IsQuotientMap.of_surjective_continuous hs hc⟩

example {f : (ℕ → Bool) → X} (hc : Continuous f) (hs : Function.Surjective f) :
    ∀ U : Set X, IsOpen (f ⁻¹' U) ↔ IsOpen U :=
  fun _ => (IsQuotientMap.of_surjective_continuous hs hc).isOpen_preimage

example {f : (ℕ → Bool) → X} (hc : Continuous f) (hs : Function.Surjective f) :
    ∀ x : X, (f ⁻¹' {x}).Nonempty ∧ IsClosed (f ⁻¹' {x}) ∧ IsCompact (f ⁻¹' {x}) := by
  intro x
  obtain ⟨ω,hω⟩ := hs x
  have hF : IsClosed (f ⁻¹' {x}) := isClosed_singleton.preimage hc
  exact ⟨⟨ω,hω⟩,hF,hF.isCompact⟩

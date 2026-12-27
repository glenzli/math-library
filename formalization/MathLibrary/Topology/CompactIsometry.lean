import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Surjectivity of a self-isometry of a compact metric space
-/

open Set Filter Topology Metric Function

namespace MathLibrary.Topology.CompactIsometry

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Math Workspace anchor: h-e58841ee51c1e4d7
A distance-preserving self-map of a compact metric space is surjective.
The proof uses a separated orbit, which cannot exist in a compact metric space. -/
theorem surjective_of_isometry {f : X → X} (hf : Isometry f) : Surjective f := by
  classical
  intro x
  by_contra hx
  have hx' : x ∈ (range f)ᶜ := hx
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isCompact_range hf.continuous).isClosed.isOpen_compl x hx'
  have hlower (y : X) (hy : y ∈ range f) : ε ≤ dist x y := by
    by_contra! hd
    have hmem : y ∈ ball x ε := by
      rw [mem_ball, dist_comm]
      exact hd
    exact hball hmem hy
  have hIter (n : ℕ) (a b : X) : dist (f^[n] a) (f^[n] b) = dist a b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hf.dist_eq, ih]
  have horbit (n m : ℕ) (hnm : n < m) : ε ≤ dist (f^[n] x) (f^[m] x) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.sub_pos_of_lt hnm))
    have hm : m = n + k.succ := by omega
    have hm' : (f^[k.succ]) x ∈ range f := by
      rw [iterate_succ_apply']
      exact ⟨_, rfl⟩
    rw [hm, iterate_add_apply, hIter]
    exact hlower _ hm'
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq (fun n => f^[n] x)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (ε / 2) (half_pos hε)
  have h₁ := hN N le_rfl
  have h₂ := hN (N + 1) (Nat.le_succ N)
  have hsep := horbit (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N))
  change dist (f^[φ N] x) z < ε / 2 at h₁
  change dist (f^[φ (N + 1)] x) z < ε / 2 at h₂
  have htriangle := dist_triangle (f^[φ N] x) z (f^[φ (N + 1)] x)
  rw [dist_comm z (f^[φ (N + 1)] x)] at htriangle
  linarith

/-- Math Workspace anchor: h-e58841ee51c1e4d7
Consequently the self-map is the underlying map of an isometric equivalence.
Mathlib converts this equivalence to a homeomorphism. -/
theorem exists_isometryEquiv_of_isometry {f : X → X} (hf : Isometry f) :
    ∃ e : X ≃ᵢ X, ∀ x, e x = f x := by
  let e : X ≃ᵢ X :=
    ⟨Equiv.ofBijective f ⟨hf.injective, surjective_of_isometry hf⟩, hf⟩
  exact ⟨e, fun _ => rfl⟩

end MathLibrary.Topology.CompactIsometry

import MathLibrary.Topology.GDeltaZeroSet

/-!
# Pseudocompact spaces are Gδ-dense in every compact Hausdorff compactification
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.PseudocompactGDelta

/-- Pseudocompactness: every continuous real-valued function is bounded. -/
def Pseudocompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∃ M : ℝ, ∀ x, |f x| ≤ M

/-- A subset is Gδ-dense if it meets every nonempty Gδ subset. -/
def GDeltaDense {K : Type*} [TopologicalSpace K] (D : Set K) : Prop :=
  ∀ S : Set K, IsGδ S → S.Nonempty → (S ∩ D).Nonempty

/-- Math Workspace anchor: h-ac3c9ba1c0298d69
The dense continuous image of a pseudocompact space in a compact Hausdorff
space is Gδ-dense. In particular this holds for every compact Hausdorff
compactification, without requiring extension of bounded functions to it. -/
theorem gdelta_dense_of_pseudocompact {X K : Type*}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {e : X → K} (he : Continuous e) (hd : DenseRange e) (hX : Pseudocompact X) :
    GDeltaDense (range e) := by
  intro S hS hne
  by_contra hnot
  obtain ⟨z, hz⟩ := hne
  obtain ⟨g, hgI, hgz, hzero⟩ :=
    GDeltaZeroSet.exists_zeroSet_subset_of_gdelta hS hz
  have hpos (x : X) : 0 < g (e x) := by
    apply lt_of_le_of_ne (hgI (e x)).1
    intro hzero'
    apply hnot
    exact ⟨e x, hzero (by simpa only [mem_preimage, mem_singleton_iff] using hzero'.symm),
      ⟨x, rfl⟩⟩
  let f : X → ℝ := fun x => (g (e x))⁻¹
  have hf : Continuous f := (g.continuous.comp he).inv₀ (fun x => ne_of_gt (hpos x))
  obtain ⟨M, hM⟩ := hX f hf
  let R := |M| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hSopen : IsOpen (g ⁻¹' Iio (1 / R)) :=
    g.continuous.isOpen_preimage _ isOpen_Iio
  have hSne : (g ⁻¹' Iio (1 / R)).Nonempty :=
    ⟨z, by change g z < 1 / R; rw [hgz]; exact one_div_pos.mpr hR⟩
  obtain ⟨x, hx⟩ := hd.exists_mem_open hSopen hSne
  change g (e x) < 1 / R at hx
  have hmul := (lt_div_iff₀ hR).mp hx
  have hlarge : R < f x := by
    change R < (g (e x))⁻¹
    rw [← one_div]
    apply (lt_div_iff₀ (hpos x)).mpr
    rwa [mul_comm]
  have hbound : f x ≤ M := (le_abs_self _).trans (hM x)
  have hMR : M < R := (le_abs_self M).trans_lt (by dsimp [R]; linarith)
  exact (not_lt_of_ge hbound) (hMR.trans hlarge)

end MathLibrary.Topology.PseudocompactGDelta

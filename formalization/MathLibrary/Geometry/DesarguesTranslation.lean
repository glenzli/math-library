import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

namespace MathLibrary.Geometry

open Module Submodule

noncomputable section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem side_section_at_infinity (height : Module.Dual F V) (a b : V)
    (ha : height a = 1) (hb : height b = 1) :
    Submodule.span F ({a, b} : Set V) ⊓ LinearMap.ker height =
      Submodule.span F ({b - a} : Set V) := by
  ext x
  rw [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_span_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨u, v, hv⟩, hh⟩
    have hsum : u + v = 0 := by simpa [ha, hb, smul_eq_mul] using (congrArg height hv).trans hh
    have hu : u = -v := by linear_combination hsum
    refine ⟨v, ?_⟩
    rw [← hv, hu]
    module
  · rintro ⟨u, rfl⟩
    refine ⟨⟨-u, u, by module⟩, ?_⟩
    simp [ha, hb]

/-- If the translation is not parallel to a side, the two corresponding
projective side lines meet exactly in that side's direction at infinity. -/
theorem desargues_translated_side_intersection (height : Module.Dual F V) (a b center : V)
    (ha : height a = 1) (hb : height b = 1) (hc : height center = 0)
    (different_directions : center ∉ Submodule.span F ({b - a} : Set V)) :
    Submodule.span F ({a, b} : Set V) ⊓ Submodule.span F ({a + center, b + center} : Set V) =
      Submodule.span F ({b - a} : Set V) := by
  have hSection := side_section_at_infinity height a b ha hb
  have hTranslated := side_section_at_infinity height (a + center) (b + center)
    (by simp [ha, hc]) (by simp [hb, hc])
  have hDifference : (b + center) - (a + center) = b - a := by abel
  rw [hDifference] at hTranslated
  apply le_antisymm
  · intro x hx
    obtain ⟨u, v, hr⟩ := Submodule.mem_span_pair.mp hx.2
    let side := Submodule.span F ({a, b} : Set V)
    have huv : u • a + v • b ∈ side :=
      side.add_mem (side.smul_mem _ (Submodule.subset_span (by simp)))
        (side.smul_mem _ (Submodule.subset_span (by simp)))
    have hcSide : (u + v) • center ∈ side := by
      have he : (u + v) • center = x - (u • a + v • b) := by rw [← hr]; module
      rw [he]
      exact side.sub_mem hx.1 huv
    have hsum : u + v = 0 := by
      by_contra h
      apply different_directions
      rw [← hSection]
      refine ⟨?_, LinearMap.mem_ker.mpr hc⟩
      have hscaled := side.smul_mem (u + v)⁻¹ hcSide
      rwa [smul_smul, inv_mul_cancel₀ h, one_smul] at hscaled
    rw [← hSection]
    refine ⟨hx.1, LinearMap.mem_ker.mpr ?_⟩
    rw [← hr]
    simpa [ha, hb, hc, smul_eq_mul] using hsum
  · intro x hx
    exact ⟨(hSection.symm ▸ hx).1, (hTranslated.symm ▸ hx).1⟩

/-- A translation parallel to the side gives the same projective side line. -/
theorem desargues_translated_side_coincidence (a b center : V)
    (parallel : center ∈ Submodule.span F ({b - a} : Set V)) :
    Submodule.span F ({a, b} : Set V) = Submodule.span F ({a + center, b + center} : Set V) := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp parallel
  let left := Submodule.span F ({a, b} : Set V)
  let right := Submodule.span F ({a + center, b + center} : Set V)
  have ha : a ∈ left := Submodule.subset_span (by simp)
  have hb : b ∈ left := Submodule.subset_span (by simp)
  have hat : a + center ∈ right := Submodule.subset_span (by simp)
  have hbt : b + center ∈ right := Submodule.subset_span (by simp)
  have hcl : center ∈ left := ht ▸ left.smul_mem t (left.sub_mem hb ha)
  have hcr : center ∈ right := by
    have he : b - a = (b + center) - (a + center) := by abel
    rw [← ht, he]
    exact right.smul_mem _ (right.sub_mem hbt hat)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
    · simpa using right.sub_mem hat hcr
    · simpa using right.sub_mem hbt hcr
  · exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr
      ⟨left.add_mem ha hcl, Set.singleton_subset_iff.mpr (left.add_mem hb hcl)⟩)

/-- The common intersection of two distinct corresponding vertex joins is the
projective translation direction. -/
theorem desargues_translation_center (height : Module.Dual F V) (a b center : V)
    (ha : height a = 1) (hb : height b = 1) (hc : height center = 0) (hne : a ≠ b)
    (different_directions : center ∉ Submodule.span F ({b - a} : Set V)) :
    Submodule.span F ({a, a + center} : Set V) ⊓ Submodule.span F ({b, b + center} : Set V) =
      Submodule.span F ({center} : Set V) := by
  ext x
  rw [Submodule.mem_inf, Submodule.mem_span_pair, Submodule.mem_span_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨u, v, h₁⟩, ⟨s, t, h₂⟩⟩
    have heq : u + v = s + t := by
      simpa [ha, hb, hc, smul_eq_mul] using congrArg height (h₁.trans h₂.symm)
    have hdiff : (u + v) • (b - a) = (v - t) • center := by
      have hx : (u + v) • a + v • center = (s + t) • b + t • center := by
        have hp := h₁.trans h₂.symm
        convert hp using 1 <;> module
      rw [← heq] at hx
      rw [smul_sub, sub_smul, sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using hx.symm
    have hsum : u + v = 0 := by
      by_contra hn
      have hv : v - t ≠ 0 := by
        intro hz
        rw [hz, zero_smul] at hdiff
        exact (sub_ne_zero.mpr hne.symm) ((smul_eq_zero.mp hdiff).resolve_left hn)
      apply different_directions
      refine Submodule.mem_span_singleton.mpr ⟨(v - t)⁻¹ * (u + v), ?_⟩
      rw [← smul_smul, hdiff, smul_smul, inv_mul_cancel₀ hv, one_smul]
    refine ⟨v, ?_⟩
    rw [← h₁, eq_neg_of_add_eq_zero_right hsum]
    module
  · rintro ⟨k, rfl⟩
    exact ⟨⟨-k, k, by module⟩, ⟨-k, k, by module⟩⟩

/-- Every corresponding-vertex join contains the translation direction. -/
theorem desargues_translation_vertex_join (a center : V) :
    center ∈ Submodule.span F ({a, a + center} : Set V) :=
  Submodule.mem_span_pair.mpr ⟨-1, 1, by module⟩

/-- For three noncollinear affine points, the first two side directions already
determine the entire projective line at infinity. -/
theorem desargues_translation_axis (a : Basis (Fin 3) F V) (height : Module.Dual F V)
    (ha : ∀ i, height (a i) = 1) :
    Submodule.span F ({a 1 - a 0, a 2 - a 0} : Set V) = LinearMap.ker height := by
  classical
  letI : FiniteDimensional F V := a.finiteDimensional_of_finite
  let u := a 1 - a 0
  let v := a 2 - a 0
  let dirs : Finset V := {u, v}
  have hu : u ≠ 0 := sub_ne_zero.mpr (a.injective.ne (by decide))
  have hv (c : F) : c • u ≠ v := by
    intro he
    have hh := congrArg (a.dualBasis 2) he
    simp [u, v, smul_eq_mul] at hh
  have hIdent : (↑dirs : Set V) = {u, v} := by simp only [dirs, Finset.coe_insert, Finset.coe_singleton]
  have hLI : LinearIndepOn F id (↑dirs : Set V) := by
    rw [hIdent]
    exact linearIndepOn_id_pair hu hv
  have hrank := finrank_span_finset_eq_card hLI
  rw [hIdent] at hrank
  have hne : u ≠ v := by simpa using hv 1
  have rankDirs : finrank F (Submodule.span F ({u, v} : Set V)) = 2 := by simpa [dirs, hne] using hrank
  have height_ne : height ≠ 0 := by
    intro hz
    have ht := ha 0
    rw [hz, LinearMap.zero_apply] at ht
    exact zero_ne_one ht
  have dim : finrank F V = 3 := by rw [finrank_eq_card_basis a]; simp
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero height_ne
  have rker : finrank F (LinearMap.ker height) = 2 := by omega
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · exact Set.insert_subset_iff.mpr ⟨LinearMap.mem_ker.mpr (by simp [ha]),
      Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr (by simp [ha]))⟩
  · rw [rker, rankDirs]

end
end MathLibrary.Geometry

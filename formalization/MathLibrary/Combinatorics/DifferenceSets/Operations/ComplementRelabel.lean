import MathLibrary.Combinatorics.DifferenceSets.Development
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic

open scoped Pointwise

namespace MathLibrary.Combinatorics.DifferenceSets

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Inclusion-exclusion for a set and its translate gives this additive identity
for the counts in the set and in its complement. -/
theorem difference_count_compl_add [Fintype G] (D : Finset G) (t : G) :
    differenceCount Dᶜ t + 2 * D.card = Fintype.card G + differenceCount D t := by
  have htranslate : t +ᵥ Dᶜ = (t +ᵥ D)ᶜ := by
    ext x
    simp only [← Finset.neg_vadd_mem_iff, Finset.mem_compl]
  rw [difference_count_eq_card_inter Dᶜ t, htranslate, ← Finset.compl_union, Finset.card_compl]
  have hunion := Finset.card_union_add_card_inter D (t +ᵥ D)
  rw [Finset.card_vadd_finset, ← difference_count_eq_card_inter] at hunion
  have hle := Finset.card_le_univ (D ∪ (t +ᵥ D))
  omega

/-- The complement count has the stated subtraction formula over the integers. -/
theorem difference_count_compl_int [Fintype G] (D : Finset G) (t : G) :
    (differenceCount Dᶜ t : ℤ) =
      (Fintype.card G : ℤ) - 2 * (D.card : ℤ) + (differenceCount D t : ℤ) := by
  have hcount := difference_count_compl_add D t
  omega

/-- The complement of a difference set has size `v - k` and multiplicity
`v + lam - 2 * k`. The bound ensures that this is the nonnegative integer
`v - 2 * k + lam` from the counting identity. -/
theorem is_difference_set_compl [Fintype G] [Nontrivial G] {D : Finset G} {k lam : ℕ}
    (hD : IsDifferenceSet D k lam) :
    2 * k ≤ Fintype.card G + lam ∧
      IsDifferenceSet Dᶜ (Fintype.card G - k) (Fintype.card G + lam - 2 * k) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  have hbound := difference_count_compl_add D a
  rw [hD.1, hD.2 a ha] at hbound
  refine ⟨by omega, ?_⟩
  refine ⟨by rw [Finset.card_compl, hD.1], ?_⟩
  intro t ht
  have hcount := difference_count_compl_add D t
  rw [hD.1, hD.2 t ht] at hcount
  omega

/-- Specialization to the cyclic group of order `v`. -/
theorem cyclic_difference_set_compl {v : ℕ} [NeZero v] (hv : 2 ≤ v)
    {D : Finset (ZMod v)} {k lam : ℕ} (hD : IsDifferenceSet D k lam) :
    2 * k ≤ v + lam ∧ IsDifferenceSet Dᶜ (v - k) (v + lam - 2 * k) := by
  letI : Fact (1 < v) := ⟨by omega⟩
  simpa only [ZMod.card] using is_difference_set_compl hD

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- Relabel a set by applying an additive equivalence and then translating. -/
def affine_relabel (D : Finset G) (e : G ≃+ H) (s : H) : Finset H :=
  D.map (e.toEquiv.trans (Equiv.addRight s)).toEmbedding

/-- An affine relabeling transports the ordered difference pairs for `t`
bijectively to those for `e t`. -/
theorem difference_count_affine_relabel (D : Finset G) (e : G ≃+ H) (s : H) (t : G) :
    differenceCount (affine_relabel D e s) (e t) = differenceCount D t := by
  let f : G ≃ H := e.toEquiv.trans (Equiv.addRight s)
  have hdiff (a b : G) : f a - f b = e (a - b) := by
    change e a + s - (e b + s) = e (a - b)
    rw [map_sub, add_sub_add_right_eq_sub]
  unfold differenceCount affine_relabel
  change ((D.map f.toEmbedding ×ˢ D.map f.toEmbedding).filter
    (fun p ↦ p.1 - p.2 = e t)).card = _
  symm
  refine Finset.card_bij' (fun p _ ↦ (f p.1, f p.2))
    (fun p _ ↦ (f.symm p.1, f.symm p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    exact ⟨hp.1, (hdiff p.1 p.2).trans (congrArg e hp.2)⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map_equiv] at hp
    simp only [Finset.mem_filter, Finset.mem_product]
    have h := hdiff (f.symm p.1) (f.symm p.2)
    simp only [Equiv.apply_symm_apply] at h
    exact ⟨hp.1, e.injective (h.symm.trans hp.2)⟩
  · intro p _
    exact Prod.ext (f.symm_apply_apply p.1) (f.symm_apply_apply p.2)
  · intro p _
    exact Prod.ext (f.apply_symm_apply p.1) (f.apply_symm_apply p.2)

/-- An additive equivalence followed by a translation preserves both difference-set parameters. -/
theorem is_difference_set_affine_relabel {D : Finset G} {k lam : ℕ}
    (hD : IsDifferenceSet D k lam) (e : G ≃+ H) (s : H) :
    IsDifferenceSet (affine_relabel D e s) k lam := by
  refine ⟨by rw [affine_relabel, Finset.card_map, hD.1], ?_⟩
  intro t ht
  have ht' : e.symm t ≠ 0 := by
    intro h
    apply ht
    rw [← e.apply_symm_apply t, h, map_zero]
  calc
    differenceCount (affine_relabel D e s) t =
        differenceCount (affine_relabel D e s) (e (e.symm t)) := by rw [e.apply_symm_apply]
    _ = differenceCount D (e.symm t) := difference_count_affine_relabel D e s (e.symm t)
    _ = lam := hD.2 _ ht'

/-- The cyclic relabeling `a ↦ u * a + s` preserves the parameters when `u`
is a unit of the residue ring. -/
theorem cyclic_difference_set_mul_add {v : ℕ} {D : Finset (ZMod v)} {k lam : ℕ}
    (hD : IsDifferenceSet D k lam) (u : ZMod v) (hu : IsUnit u) (s : ZMod v) :
    IsDifferenceSet (D.image (fun a ↦ u * a + s)) k lam := by
  obtain ⟨w, rfl⟩ := hu
  let e : ZMod v ≃+ ZMod v := { toEquiv := w.mulLeft, map_add' := mul_add (w : ZMod v) }
  have heq : affine_relabel D e s = D.image (fun a ↦ (w : ZMod v) * a + s) := by
    rw [affine_relabel, Finset.map_eq_image]
    rfl
  rw [← heq]
  exact is_difference_set_affine_relabel hD e s

end MathLibrary.Combinatorics.DifferenceSets

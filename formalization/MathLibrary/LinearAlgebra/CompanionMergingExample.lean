import MathLibrary.LinearAlgebra.CyclicCompanion
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.AdjoinRoot

namespace MathLibrary.LinearAlgebra

open Module Polynomial CyclicCompanion

variable {K : Type*} [Field K]

private noncomputable abbrev companionPairModule (f g : K[X]) : Module K (AdjoinRoot f × AdjoinRoot g) :=
  inferInstance

private noncomputable abbrev companionTripleModule (f g h : K[X]) :
    Module K ((AdjoinRoot f × AdjoinRoot g) × AdjoinRoot h) := inferInstance

private theorem coprime_distinct_monic_irreducibles {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hip : Irreducible p) (hiq : Irreducible q) (hpq : p ≠ q) : IsCoprime p q :=
  hip.coprime_iff_not_dvd.mpr fun h => hpq (eq_of_monic_of_associated hp hq (hip.associated_of_dvd hiq h))

set_option backward.isDefEq.respectTransparency false in
/-- `ch14-ex02`. The first two companion blocks merge along the orbit of `(1, 1)`.
In the reordered basis the factors are `p` and `p²q²`. The degree of the minimal
polynomial rules out a single companion block for the resulting whole operator. -/
theorem square_companion_blocks_merge (p q : K[X]) (hp : p.Monic) (hq : q.Monic)
    (hip : Irreducible p) (hiq : Irreducible q) (hpq : p ≠ q) :
    let d := p ^ 2 * q ^ 2
    let S := blockCompanionEnd (p ^ 2) (q ^ 2)
    let U := Algebra.lmul K (AdjoinRoot p) (AdjoinRoot.root p)
    let V := (AdjoinRoot (p ^ 2) × AdjoinRoot (q ^ 2)) × AdjoinRoot p
    letI : Module K V := companionTripleModule (p ^ 2) (q ^ 2) p
  letI : Module K (AdjoinRoot (p ^ 2) × AdjoinRoot (q ^ 2)) := companionPairModule (p ^ 2) (q ^ 2)
    let T : End K V := S.prodMap U
    let bp := (AdjoinRoot.powerBasis' hp).basis
    let b₀ := ((AdjoinRoot.powerBasis' (hp.pow 2)).basis.prod (AdjoinRoot.powerBasis' (hq.pow 2)).basis).prod bp
    (∀ f ∈ [p, d], f.Monic ∧ ¬ IsUnit f) ∧ p ∣ d ∧
    (∀ f : K[X], (aeval S f) (1, 1) = 0 ↔ d ∣ f) ∧ orbit S (1, 1) = ⊤ ∧
    LinearMap.toMatrix b₀ b₀ T =
      Matrix.fromBlocks (Matrix.fromBlocks (companionMatrix (p ^ 2)) 0 0 (companionMatrix (q ^ 2))) 0 0
        (companionMatrix p) ∧
    (∃ b : Basis (Fin p.natDegree ⊕ Fin d.natDegree) K V,
      (∀ i, b (.inl i) = (0, bp i)) ∧
      (∀ j : Fin d.natDegree, b (.inr j) = ((S ^ j.val) (1, 1), 0)) ∧
      LinearMap.toMatrix b b T = Matrix.fromBlocks (companionMatrix p) 0 0 (companionMatrix d)) ∧
    minpoly K T = d ∧ finrank K V = d.natDegree + p.natDegree ∧
    (minpoly K T).natDegree < finrank K V ∧ (¬ ∃ v, orbit T v = ⊤) ∧
    ¬ ∃ (f : K[X]) (b : Basis (Fin f.natDegree) K V),
      f.Monic ∧ LinearMap.toMatrix b b T = companionMatrix f := by
  intro d S U V T bp b₀
  letI : Module K V := companionTripleModule (p ^ 2) (q ^ 2) p
  letI : Module K (AdjoinRoot (p ^ 2) × AdjoinRoot (q ^ 2)) := companionPairModule (p ^ 2) (q ^ 2)
  letI : FiniteDimensional K (AdjoinRoot (p ^ 2)) := (hp.pow 2).finite_adjoinRoot
  letI : FiniteDimensional K (AdjoinRoot (q ^ 2)) := (hq.pow 2).finite_adjoinRoot
  letI : FiniteDimensional K (AdjoinRoot p) := hp.finite_adjoinRoot
  have hd : d.Monic := (hp.pow 2).mul (hq.pow 2)
  have hp₂ : p ∣ p ^ 2 := dvd_pow (dvd_rfl : p ∣ p) (by decide)
  have hpd : p ∣ d := hp₂.trans (dvd_mul_right (p ^ 2) (q ^ 2))
  have h_coprime : IsCoprime (p ^ 2) (q ^ 2) :=
    (coprime_distinct_monic_irreducibles hp hq hip hiq hpq).pow
  obtain ⟨h_pair_min, h_pair_orbit, a, h_pair_powers, h_pair_matrix⟩ :=
    coprime_blocks_cyclic (hp.pow 2) (hq.pow 2) h_coprime
  have h_pair_ann (f : K[X]) : (aeval S f) (1, 1) = 0 ↔ d ∣ f := by
    rw [aeval_vector_eq_zero_iff]
    exact h_pair_min ▸ Iff.rfl
  have h_list : ∀ f ∈ [p, d], f.Monic ∧ ¬ IsUnit f := by
    intro f hf
    simp at hf
    rcases hf with rfl | rfl
    · exact ⟨hp, hip.not_isUnit⟩
    · exact ⟨hd, fun h => hip.not_isUnit (isUnit_of_dvd_unit hpd h)⟩
  have h_original : LinearMap.toMatrix b₀ b₀ T =
        Matrix.fromBlocks (Matrix.fromBlocks (companionMatrix (p ^ 2)) 0 0 (companionMatrix (q ^ 2))) 0 0
          (companionMatrix p) := by
    let pairBasis := (AdjoinRoot.powerBasis' (hp.pow 2)).basis.prod (AdjoinRoot.powerBasis' (hq.pow 2)).basis
    change LinearMap.toMatrix (pairBasis.prod bp) (pairBasis.prod bp) (S.prodMap U) = _
    rw [LinearMap.toMatrix_prodMap, blockCompanionEnd_toMatrix (hp.pow 2) (hq.pow 2),
      ← companionMatrix_eq_toMatrix p hp]
  let e := LinearEquiv.prodComm K (AdjoinRoot p) (AdjoinRoot (p ^ 2) × AdjoinRoot (q ^ 2))
  let b := (bp.prod a).map e
  have h_e : e.symm.toLinearMap ∘ₗ (T ∘ₗ e.toLinearMap) = U.prodMap S := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rfl
  have h_new : LinearMap.toMatrix b b T = Matrix.fromBlocks (companionMatrix p) 0 0 (companionMatrix d) := by
    change LinearMap.toMatrix ((bp.prod a).map e) ((bp.prod a).map e) T = _
    rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right, h_e,
      LinearMap.toMatrix_prodMap, ← companionMatrix_eq_toMatrix p hp, h_pair_matrix]
  let roots : V := ((AdjoinRoot.root (p ^ 2), AdjoinRoot.root (q ^ 2)), AdjoinRoot.root p)
  have h_ann (f : K[X]) : aeval roots f = 0 ↔ d ∣ f := by
    change aeval ((AdjoinRoot.root (p ^ 2), AdjoinRoot.root (q ^ 2)), AdjoinRoot.root p) f = 0 ↔ d ∣ f
    rw [aeval_prod_apply, aeval_prod_apply, AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq]
    change ((AdjoinRoot.mk (p ^ 2) f, AdjoinRoot.mk (q ^ 2) f), AdjoinRoot.mk p f) = ((0, 0), 0) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq, AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero]
    exact ⟨fun h => h_coprime.mul_dvd h.1.1 h.1.2, fun h =>
      ⟨⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩, hpd.trans h⟩⟩
  have h_zero := (h_ann d).mpr dvd_rfl
  have h_min : minpoly K T = d := by
    change minpoly K (Algebra.lmul K V roots) = d
    rw [minpoly.algHom_eq (Algebra.lmul K V) (Algebra.lmul_injective (R := K) (A := V))]
    exact eq_of_monic_of_associated (minpoly.monic ⟨d, hd, h_zero⟩) hd
      (associated_of_dvd_dvd (minpoly.dvd K roots h_zero) ((h_ann _).mp (minpoly.aeval K roots)))
  have h_dim : finrank K V = d.natDegree + p.natDegree := by
    rw [Module.finrank_prod, Module.finrank_prod, (AdjoinRoot.powerBasis' (hp.pow 2)).finrank,
      (AdjoinRoot.powerBasis' (hq.pow 2)).finrank, (AdjoinRoot.powerBasis' hp).finrank]
    change (p ^ 2).natDegree + (q ^ 2).natDegree + p.natDegree = d.natDegree + p.natDegree
    rw [show d.natDegree = (p ^ 2).natDegree + (q ^ 2).natDegree from
      natDegree_mul (hp.pow 2).ne_zero (hq.pow 2).ne_zero]
  have h_degree : (minpoly K T).natDegree < finrank K V := by
    rw [h_min, h_dim]
    exact Nat.lt_add_of_pos_right hip.natDegree_pos
  refine ⟨h_list, hpd, h_pair_ann, h_pair_orbit, h_original, ⟨b, ?_, ?_, h_new⟩, h_min, h_dim, h_degree,
    fun h => (ne_of_lt h_degree) ((has_cyclic_vector_iff T).mp h), ?_⟩
  · intro i
    change ((bp.prod a).map e) (.inl i) = (0, bp i)
    rw [Basis.map_apply, Basis.prod_apply]
    rfl
  · intro j
    change ((bp.prod a).map e) (.inr j) = ((S ^ j.val) (1, 1), 0)
    rw [Basis.map_apply, Basis.prod_apply]
    exact congrArg (fun v => (v, (0 : AdjoinRoot p))) (h_pair_powers j)
  · rintro ⟨f, c, hf, hc⟩
    have h_f : f = minpoly K T := by
      rw [← companionMatrix_minpoly f hf, ← hc]
      exact minpoly.algHom_eq (LinearMap.toMatrixAlgEquiv c).toAlgHom (LinearMap.toMatrixAlgEquiv c).injective T
    have h_rank_f : finrank K V = f.natDegree :=
      (Module.finrank_eq_card_basis c).trans (Fintype.card_fin _)
    exact (ne_of_lt h_degree) (h_f ▸ h_rank_f.symm)

/-- The other coprime pair can be merged on its own. Its two remaining factors
`p²` and `q²p` are incomparable by divisibility. -/
theorem alternative_companion_merge_incomparable (p q : K[X]) (hp : p.Monic) (hq : q.Monic)
    (hip : Irreducible p) (hiq : Irreducible q) (hpq : p ≠ q) :
    letI : Module K (AdjoinRoot (q ^ 2) × AdjoinRoot p) := companionPairModule (q ^ 2) p
    let T := blockCompanionEnd (q ^ 2) p
    (∀ f : K[X], (aeval T f) (1, 1) = 0 ↔ q ^ 2 * p ∣ f) ∧ orbit T (1, 1) = ⊤ ∧
    (∃ b : Basis (Fin (q ^ 2 * p).natDegree) K (AdjoinRoot (q ^ 2) × AdjoinRoot p),
      LinearMap.toMatrix b b T = companionMatrix (q ^ 2 * p)) ∧
    ¬ (p ^ 2 ∣ q ^ 2 * p) ∧ ¬ (q ^ 2 * p ∣ p ^ 2) := by
  letI : FiniteDimensional K (AdjoinRoot (q ^ 2)) := (hq.pow 2).finite_adjoinRoot
  letI : FiniteDimensional K (AdjoinRoot p) := hp.finite_adjoinRoot
  let hc := coprime_distinct_monic_irreducibles hp hq hip hiq hpq
  obtain ⟨hmin, horbit, b, _, hmatrix⟩ := coprime_blocks_cyclic (hq.pow 2) hp hc.symm.pow_left
  refine ⟨fun f => ?_, horbit, ⟨b, hmatrix⟩, ?_, ?_⟩
  · rw [aeval_vector_eq_zero_iff, hmin]
  · intro h
    have hd : p ∣ q ^ 2 := by
      rw [pow_two p, mul_comm (q ^ 2) p, mul_dvd_mul_iff_left hp.ne_zero] at h
      exact h
    exact (hip.coprime_iff_not_dvd.mp hc) (hip.prime.dvd_of_dvd_pow hd)
  · intro h
    have hd : q ∣ p ^ 2 := ((dvd_pow (dvd_rfl : q ∣ q) (by decide)).trans (dvd_mul_right _ p)).trans h
    exact (hiq.coprime_iff_not_dvd.mp hc.symm) (hiq.prime.dvd_of_dvd_pow hd)

end MathLibrary.LinearAlgebra

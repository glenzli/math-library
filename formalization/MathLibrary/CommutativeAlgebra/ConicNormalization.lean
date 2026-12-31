import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace MathLibrary.CommutativeAlgebra.ConicNormalization

open Polynomial

variable (k : Type*) [Field k]

/-- The relation `XY-Z²` in the original coordinates. -/
noncomputable def cone_polynomial : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2

/-- The coordinate ring of the original affine cone. -/
abbrev Cone := MvPolynomial (Fin 3) k ⧸ Ideal.span {cone_polynomial k}

/-- The images of the original variables `X,Y,Z`. -/
noncomputable def coordinate (i : Fin 3) : Cone k :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The two named parameters `S,Z`. -/
abbrev Parameters := MvPolynomial (Fin 2) k

private noncomputable def chart_correction : Polynomial (Parameters k) :=
  C (MvPolynomial.X 0) * X - C (MvPolynomial.X 1 ^ 2)

/-- The transformed relation `X²-SX+Z²`. -/
noncomputable def chart_polynomial : Polynomial (Parameters k) :=
  X ^ 2 - chart_correction k

/-- The model in the coordinates `S,Z,X`. -/
abbrev Chart := AdjoinRoot (chart_polynomial k)

private theorem chart_correction_degree :
    (chart_correction k).natDegree < ((X : Polynomial (Parameters k)) ^ 2).natDegree := by
  have hlin : (chart_correction k).natDegree ≤ 1 := by
    change (C (MvPolynomial.X 0) * X - C (MvPolynomial.X 1 ^ 2) :
      Polynomial (Parameters k)).natDegree ≤ 1
    exact (natDegree_sub_le _ _).trans <| max_le_iff.mpr
      ⟨natDegree_mul_le.trans (by simp), by simp⟩
  rw [natDegree_X_pow]
  exact hlin.trans_lt (by decide)

private theorem chart_monic : (chart_polynomial k).Monic :=
  (monic_X.pow 2).sub_of_left (degree_lt_degree (chart_correction_degree k))

private theorem chart_degree : (chart_polynomial k).natDegree = 2 := by
  rw [chart_polynomial, natDegree_sub_eq_left_of_natDegree_lt (chart_correction_degree k), natDegree_X_pow]

private theorem root_equation :
    AdjoinRoot.root (chart_polynomial k) ^ 2 -
      (algebraMap (Parameters k) (Chart k) (MvPolynomial.X 0) * AdjoinRoot.root (chart_polynomial k) -
        algebraMap (Parameters k) (Chart k) (MvPolynomial.X 1) ^ 2) = 0 := by
  have h := AdjoinRoot.eval₂_root (chart_polynomial k)
  change eval₂ (AdjoinRoot.of (chart_polynomial k)) (AdjoinRoot.root (chart_polynomial k))
    (X ^ 2 - (C (MvPolynomial.X 0) * X - C (MvPolynomial.X 1 ^ 2))) = 0 at h
  simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, map_pow] using h

/-- The images of the original variables under the chart, given by `X,S-X,Z`. -/
noncomputable def chart_coordinates : Fin 3 → Chart k :=
  ![AdjoinRoot.root (chart_polynomial k),
    algebraMap (Parameters k) (Chart k) (MvPolynomial.X 0) - AdjoinRoot.root (chart_polynomial k),
    algebraMap (Parameters k) (Chart k) (MvPolynomial.X 1)]

private theorem relation_at_chart_coordinates :
    MvPolynomial.aeval (chart_coordinates k) (cone_polynomial k) = 0 := by
  simp only [cone_polynomial, map_sub, map_mul, map_pow, MvPolynomial.aeval_X]
  change AdjoinRoot.root (chart_polynomial k) *
    (algebraMap (Parameters k) (Chart k) (MvPolynomial.X 0) - AdjoinRoot.root (chart_polynomial k)) -
      (algebraMap (Parameters k) (Chart k) (MvPolynomial.X 1)) ^ 2 = 0
  linear_combination -root_equation k

private noncomputable def to_chart : Cone k →ₐ[k] Chart k := by
  refine Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (chart_coordinates k)) ?_
  intro f hf
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [map_mul, relation_at_chart_coordinates, zero_mul]

private theorem to_chart_coordinate (i : Fin 3) :
    to_chart k (coordinate k i) = chart_coordinates k i := by
  change ((to_chart k).comp (Ideal.Quotient.mkₐ k _)) (MvPolynomial.X i) = _
  unfold to_chart
  rw [Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

private theorem relation_at_coordinates :
    coordinate k 0 * coordinate k 1 - coordinate k 2 ^ 2 = 0 := by
  have h : Ideal.Quotient.mk (Ideal.span {cone_polynomial k}) (cone_polynomial k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simpa only [coordinate, cone_polynomial, map_sub, map_mul, map_pow] using h

/-- The parameter map, sending `S` to `x+y` and `Z` to `z`. -/
noncomputable def parameter_map : Parameters k →ₐ[k] Cone k :=
  MvPolynomial.aeval ![coordinate k 0 + coordinate k 1, coordinate k 2]

private theorem parameter_map_X (i : Fin 2) :
    parameter_map k (MvPolynomial.X i) =
      (![coordinate k 0 + coordinate k 1, coordinate k 2] : Fin 2 → Cone k) i :=
  MvPolynomial.aeval_X _ i

private noncomputable def from_chart : Chart k →ₐ[k] Cone k := by
  refine AdjoinRoot.liftAlgHom (chart_polynomial k) (parameter_map k) (coordinate k 0) ?_
  simp only [chart_polynomial, chart_correction, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C,
    map_pow, AlgHom.coe_toRingHom, parameter_map_X]
  change coordinate k 0 ^ 2 - ((coordinate k 0 + coordinate k 1) * coordinate k 0 -
    coordinate k 2 ^ 2) = 0
  linear_combination -relation_at_coordinates k

private theorem from_chart_root :
    from_chart k (AdjoinRoot.root (chart_polynomial k)) = coordinate k 0 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem from_chart_parameter (p : Parameters k) :
    from_chart k (algebraMap (Parameters k) (Chart k) p) = parameter_map k p :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

private theorem to_from_chart :
    (to_chart k).comp (from_chart k) = AlgHom.id k (Chart k) := by
  apply AdjoinRoot.algHom_ext'
  · apply MvPolynomial.algHom_ext
    intro i
    change to_chart k (from_chart k (algebraMap (Parameters k) (Chart k) (MvPolynomial.X i))) = _
    rw [from_chart_parameter, parameter_map_X]
    fin_cases i
    · change to_chart k (coordinate k 0 + coordinate k 1) =
        algebraMap (Parameters k) (Chart k) (MvPolynomial.X 0)
      rw [map_add, to_chart_coordinate, to_chart_coordinate]
      change AdjoinRoot.root (chart_polynomial k) +
        (algebraMap (Parameters k) (Chart k) (MvPolynomial.X 0) - AdjoinRoot.root (chart_polynomial k)) = _
      ring
    · change to_chart k (coordinate k 2) = algebraMap (Parameters k) (Chart k) (MvPolynomial.X 1)
      exact to_chart_coordinate k 2
  · change to_chart k (from_chart k (AdjoinRoot.root (chart_polynomial k))) = _
    rw [from_chart_root, to_chart_coordinate]
    rfl

private theorem from_to_chart :
    (from_chart k).comp (to_chart k) = AlgHom.id k (Cone k) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  change from_chart k (to_chart k (coordinate k i)) = coordinate k i
  rw [to_chart_coordinate]
  fin_cases i
  · exact from_chart_root k
  · change from_chart k (algebraMap (Parameters k) (Chart k) (MvPolynomial.X 0) -
      AdjoinRoot.root (chart_polynomial k)) = coordinate k 1
    rw [map_sub, from_chart_parameter, parameter_map_X, from_chart_root]
    change (coordinate k 0 + coordinate k 1) - coordinate k 0 = _
    ring
  · change from_chart k (algebraMap (Parameters k) (Chart k) (MvPolynomial.X 1)) = coordinate k 2
    exact (from_chart_parameter k _).trans (parameter_map_X k 1)

/-- Math Workspace anchor: h-f6569dbaba1a7d20
The actual change of coordinates and its inverse identify the two quotient rings. -/
noncomputable def cone_chart : Cone k ≃ₐ[k] Chart k :=
  AlgEquiv.ofAlgHom (to_chart k) (from_chart k) (to_from_chart k) (from_to_chart k)

/-- Math Workspace anchor: h-f6569dbaba1a7d20
The coordinate change preserves the intended named variables. -/
theorem cone_chart_coordinate (i : Fin 3) :
    cone_chart k (coordinate k i) = chart_coordinates k i :=
  to_chart_coordinate k i

/-- The coefficient ring acts on the cone through its actual parameter map. -/
@[implicit_reducible]
noncomputable def parameter_algebra : Algebra (Parameters k) (Cone k) :=
  (parameter_map k).toRingHom.toAlgebra

attribute [local instance] parameter_algebra

private noncomputable def cone_chart_over_parameters : Cone k ≃ₐ[Parameters k] Chart k where
  __ := (cone_chart k).toRingEquiv
  commutes' p := by
    change to_chart k (parameter_map k p) = algebraMap (Parameters k) (Chart k) p
    rw [← from_chart_parameter]
    exact DFunLike.congr_fun (to_from_chart k) _

/-- Math Workspace anchor: h-f6569dbaba1a7d20
The two indicated elements are algebraically independent, over every field. -/
theorem parameters_independent :
    AlgebraicIndependent k ![coordinate k 0 + coordinate k 1, coordinate k 2] := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  have hd : (chart_polynomial k).degree ≠ 0 := by
    rw [degree_eq_natDegree (chart_monic k).ne_zero, chart_degree]
    decide
  have hinj : Function.Injective (AdjoinRoot.of (chart_polynomial k)) :=
    AdjoinRoot.of.injective_of_degree_ne_zero hd
  intro a b hab
  apply hinj
  change parameter_map k a = parameter_map k b at hab
  have he := congrArg (cone_chart_over_parameters k) hab
  change cone_chart_over_parameters k (algebraMap (Parameters k) (Cone k) a) =
    cone_chart_over_parameters k (algebraMap (Parameters k) (Cone k) b) at he
  simpa only [AlgEquiv.commutes] using he

private noncomputable def chart_basis : Module.Basis (Fin 2) (Parameters k) (Chart k) :=
  (AdjoinRoot.powerBasis' (chart_monic k)).basis.reindex (finCongr (chart_degree k))

private theorem chart_basis_eq (i : Fin 2) :
    chart_basis k i = AdjoinRoot.root (chart_polynomial k) ^ (i : ℕ) := by
  rw [chart_basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Math Workspace anchor: h-f6569dbaba1a7d20
The cone is free on the two indicated powers of the original variable `x`. -/
noncomputable def cone_basis : Module.Basis (Fin 2) (Parameters k) (Cone k) :=
  (chart_basis k).map (cone_chart_over_parameters k).symm.toLinearEquiv

/-- Math Workspace anchor: h-f6569dbaba1a7d20
The basis vectors are exactly the classes of `1,x`. -/
theorem cone_basis_eq (i : Fin 2) :
    cone_basis k i = coordinate k 0 ^ (i : ℕ) := by
  rw [cone_basis, Module.Basis.map_apply, chart_basis_eq]
  change from_chart k (AdjoinRoot.root (chart_polynomial k) ^ (i : ℕ)) = _
  rw [map_pow, from_chart_root]

/-- Math Workspace anchor: h-f6569dbaba1a7d20
Every element has exactly one form `a(S,Z) + X b(S,Z)`. -/
theorem unique_normal_form (u : Cone k) :
    ∃! ab : Parameters k × Parameters k,
      algebraMap (Parameters k) (Cone k) ab.1 +
        algebraMap (Parameters k) (Cone k) ab.2 * coordinate k 0 = u := by
  let b := cone_basis k
  have h0 : b 0 = 1 := by simpa [b] using cone_basis_eq k 0
  have h1 : b 1 = coordinate k 0 := by simpa [b] using cone_basis_eq k 1
  have h (a : Parameters k × Parameters k) :
      b.equivFun.symm ![a.1, a.2] =
        algebraMap (Parameters k) (Cone k) a.1 +
          algebraMap (Parameters k) (Cone k) a.2 * coordinate k 0 := by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, h0, h1]
    change algebraMap (Parameters k) (Cone k) a.1 * 1 +
      algebraMap (Parameters k) (Cone k) a.2 * coordinate k 0 = _
    rw [mul_one]
  let a : Parameters k × Parameters k := (b.equivFun u 0, b.equivFun u 1)
  have ha : (![a.1, a.2] : Fin 2 → Parameters k) = b.equivFun u := by
    funext i
    fin_cases i <;> rfl
  refine ⟨a, ?_, ?_⟩
  · exact (h a).symm.trans (by rw [ha, b.equivFun.symm_apply_apply])
  · intro c hc
    have hc' : b.equivFun.symm ![c.1, c.2] = b.equivFun.symm ![a.1, a.2] := by
      rw [h c, hc, ha, b.equivFun.symm_apply_apply]
    have hv := b.equivFun.symm.injective hc'
    exact Prod.ext (congrFun hv 0) (congrFun hv 1)

end MathLibrary.CommutativeAlgebra.ConicNormalization

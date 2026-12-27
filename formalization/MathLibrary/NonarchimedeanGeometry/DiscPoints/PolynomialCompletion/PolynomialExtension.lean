import MathLibrary.NonarchimedeanGeometry.Annulus.Spectrum.DiscEmbedding
import MathLibrary.NonarchimedeanGeometry.BoundedSeminorm
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Polynomial seminorms on the closed disc

A bounded multiplicative nonarchimedean polynomial seminorm is a bounded
spectral point of the polynomial image. It is therefore contractive before
extension. Its uniform extension preserves the defining algebraic laws by
density. Polynomial truncations uniformly approximate each evaluation
coordinate on the whole spectrum.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.DiscPoints

open Annulus (Bidisc DiscAlgebra discOfCoefficients discOfCoefficients_surjective
  discOfCoefficients_add discOfCoefficients_neg isometry_discOfCoefficients norm_discOfCoefficients
  discPolynomial dense_discPolynomial)

universe u v

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem norm_disc_polynomial_eq_gauss (p : Polynomial K) :
    ‖discPolynomial p‖ =
      Polynomial.gaussNorm (IsAbsoluteValue.toAbsoluteValue (fun z : K => ‖z‖)) 1 p := by
  change ‖discOfCoefficients (RestrictedCoefficients.ofPolynomial p)‖ = _
  rw [norm_discOfCoefficients, RestrictedCoefficients.norm_eq_gauss_norm,
    RestrictedCoefficients.toPowerSeries_ofPolynomial]
  exact Polynomial.gaussNorm_coe_powerSeries _ p zero_le_one

private theorem disc_polynomial_injective :
    Function.Injective (discPolynomial (K := K)) := by
  intro p q h
  have coeff : RestrictedCoefficients.ofPolynomial p = RestrictedCoefficients.ofPolynomial q :=
    isometry_discOfCoefficients.injective h
  ext n
  simpa only [RestrictedCoefficients.ofPolynomial_apply] using
    congrArg (fun f : RestrictedCoefficients K => f n) coeff

omit [IsUltrametricDist K] in
private theorem lipschitz_point_value {A : Type v} [SeminormedCommRing A] [Algebra K A]
    [NormOneClass A] (x : BerkovichPoint K A) : LipschitzWith 1 (fun f => x f) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
  exact x.abs_sub_apply_le_norm_sub f g

/-- Math Workspace anchor: #h-150289103e276e48 Polynomial evaluations determine a disc point. -/
theorem disc_points_eq_of_polynomial {x y : BerkovichPoint K (DiscAlgebra K)}
    (h : ∀ p : Polynomial K, x (discPolynomial p) = y (discPolynomial p)) : x = y := by
  have values : (fun f => x f) = (fun f => y f) :=
    dense_discPolynomial.equalizer (lipschitz_point_value x).continuous
      (lipschitz_point_value y).continuous (funext h)
  have seminorms : x.seminorm = y.seminorm :=
    MulRingSeminorm.ext (fun f => congrFun values f)
  cases x
  cases y
  cases seminorms
  rfl

set_option maxHeartbeats 650000 in
/-- Math Workspace anchor: #h-150289103e276e48 A polynomial seminorm bounded by a positive multiple of the
radius-one Gauss norm has exactly one extension to a bounded Berkovich point of the disc. -/
theorem existsUnique_disc_point_extending_polynomial
    (β : MulRingSeminorm (Polynomial K))
    (nonarch : IsNonarchimedean (β : Polynomial K → ℝ))
    (const_value : ∀ c : K, β (Polynomial.C c) = ‖c‖)
    (C : ℝ) (positive : 0 < C)
    (bounded : ∀ p : Polynomial K, β p ≤
      C * Polynomial.gaussNorm (IsAbsoluteValue.toAbsoluteValue (fun z : K => ‖z‖)) 1 p) :
    ∃! x : BerkovichPoint K (DiscAlgebra K), ∀ p : Polynomial K, x (discPolynomial p) = β p := by
  let e := AlgEquiv.ofInjective (discPolynomial (K := K)) disc_polynomial_injective
  letI : NormOneClass (discPolynomial (K := K)).range :=
    ⟨show ‖(1 : DiscAlgebra K)‖ = 1 from norm_one⟩
  let onRange : BerkovichPoint K (discPolynomial (K := K)).range :=
    { seminorm :=
        { toFun := fun p => β (e.symm p)
          map_zero' := by rw [map_zero e.symm, map_zero β]
          map_one' := by rw [map_one e.symm, map_one β]
          map_mul' := fun p q => by rw [map_mul e.symm, map_mul β]
          neg' := fun p => by rw [map_neg e.symm, map_neg_eq_map β]
          add_le' := fun p q =>
            (congrArg β (e.symm.map_add' p q)).le.trans (map_add_le_add β _ _) }
      isNonarchimedean := by
        intro p q
        change β (e.symm (p + q)) ≤ max (β (e.symm p)) (β (e.symm q))
        exact (congrArg β (e.symm.map_add' p q)).le.trans (nonarch _ _)
      extends_norm := by
        intro c
        change β (e.symm (algebraMap K _ c)) = ‖c‖
        rw [e.symm.commutes, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        exact const_value c
      bounded := ⟨C, positive, by
        intro f
        obtain ⟨p, rfl⟩ := e.surjective f
        change β (e.symm (e p)) ≤ C * ‖discPolynomial p‖
        rw [AlgEquiv.symm_apply_apply, norm_disc_polynomial_eq_gauss]
        exact bounded p⟩ }
  have denseRange : Dense ((discPolynomial (K := K)).range : Set (DiscAlgebra K)) :=
    dense_discPolynomial
  have uniform : UniformContinuous (fun p => onRange p) :=
    (lipschitz_point_value onRange).uniformContinuous
  let g := denseRange.extend (fun p => onRange p)
  have continuous_g : Continuous g := (denseRange.uniformContinuous_extend uniform).continuous
  have polynomial_value (p : Polynomial K) : g (discPolynomial p) = β p := by
    have hp := denseRange.extend_of_ind uniform (e p)
    change g (discPolynomial p) = β (e.symm (e p)) at hp
    simpa only [AlgEquiv.symm_apply_apply] using hp
  have bounded_g (f : DiscAlgebra K) : g f ≤ ‖f‖ := by
    refine dense_discPolynomial.induction_on f (isClosed_le continuous_g continuous_norm) ?_
    intro p
    rw [polynomial_value]
    have hp := onRange.apply_le_norm (e p)
    change β (e.symm (e p)) ≤ ‖discPolynomial p‖ at hp
    simpa only [AlgEquiv.symm_apply_apply] using hp
  have nonneg_g (f : DiscAlgebra K) : 0 ≤ g f := by
    refine dense_discPolynomial.induction_on f (isClosed_le continuous_const continuous_g) ?_
    intro p
    rw [polynomial_value]
    exact apply_nonneg β p
  have scalar_g (c : K) : g (algebraMap K (DiscAlgebra K) c) = ‖c‖ := by
    have hc : discPolynomial (Polynomial.C c) = algebraMap K (DiscAlgebra K) c := by
      simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using
        (discPolynomial (K := K)).commutes c
    rw [← hc, polynomial_value, const_value]
  have pairs : DenseRange (Prod.map (discPolynomial (K := K)) (discPolynomial (K := K))) :=
    dense_discPolynomial.prodMap dense_discPolynomial
  have closed_mul : IsClosed {z : DiscAlgebra K × DiscAlgebra K | g (z.1 * z.2) = g z.1 * g z.2} :=
    isClosed_eq (continuous_g.comp continuous_mul)
      ((continuous_g.comp continuous_fst).mul (continuous_g.comp continuous_snd))
  have mul_g (f h : DiscAlgebra K) : g (f * h) = g f * g h := by
    refine pairs.induction_on (p := fun z => g (z.1 * z.2) = g z.1 * g z.2) (f, h) closed_mul ?_
    rintro ⟨p, q⟩
    change g (discPolynomial p * discPolynomial q) = g (discPolynomial p) * g (discPolynomial q)
    simpa only [← map_mul (discPolynomial (K := K)), polynomial_value] using map_mul β p q
  have closed_add : IsClosed
      {z : DiscAlgebra K × DiscAlgebra K | g (z.1 + z.2) ≤ max (g z.1) (g z.2)} :=
    isClosed_le (continuous_g.comp continuous_add)
      ((continuous_g.comp continuous_fst).max (continuous_g.comp continuous_snd))
  have max_g (f h : DiscAlgebra K) : g (f + h) ≤ max (g f) (g h) := by
    refine pairs.induction_on (p := fun z => g (z.1 + z.2) ≤ max (g z.1) (g z.2))
      (f, h) closed_add ?_
    rintro ⟨p, q⟩
    change g (discPolynomial p + discPolynomial q) ≤ max (g (discPolynomial p)) (g (discPolynomial q))
    simpa only [← map_add (discPolynomial (K := K)), polynomial_value] using nonarch p q
  have continuous_disc_neg : Continuous (fun f : DiscAlgebra K => -f) := by
    have h : Continuous fun f : DiscAlgebra K => -(f : Bidisc K) := continuous_subtype_val.neg
    exact h.subtype_mk _
  have neg_g (f : DiscAlgebra K) : g (-f) = g f := by
    refine dense_discPolynomial.induction_on (p := fun z => g (-z) = g z) f
      (isClosed_eq (continuous_g.comp continuous_disc_neg) continuous_g) ?_
    intro p
    simpa only [← map_neg (discPolynomial (K := K)), polynomial_value] using map_neg_eq_map β p
  let x : BerkovichPoint K (DiscAlgebra K) :=
    { seminorm :=
        { toFun := g
          map_zero' := by rw [← map_zero (algebraMap K (DiscAlgebra K)), scalar_g, norm_zero]
          map_one' := by rw [← map_one (algebraMap K (DiscAlgebra K)), scalar_g, norm_one]
          map_mul' := mul_g
          neg' := neg_g
          add_le' := fun f h => (max_g f h).trans (max_le_add_of_nonneg (nonneg_g f) (nonneg_g h)) }
      isNonarchimedean := max_g
      extends_norm := scalar_g
      bounded := ⟨1, zero_lt_one, fun f => by simpa only [one_mul] using bounded_g f⟩ }
  exact ⟨x, polynomial_value, fun y hy =>
    disc_points_eq_of_polynomial (fun p => (hy p).trans (polynomial_value p).symm)⟩

/-- Math Workspace anchor: #h-150289103e276e48 Evaluation on any approximating polynomial sequence
converges to the extension's value. -/
theorem tendsto_polynomial_values_of_disc_point
    (x : BerkovichPoint K (DiscAlgebra K)) (β : Polynomial K → ℝ)
    (agree : ∀ p, x (discPolynomial p) = β p)
    {p : ℕ → Polynomial K} {f : DiscAlgebra K}
    (h : Tendsto (fun n => discPolynomial (p n)) atTop (𝓝 f)) :
    Tendsto (fun n => β (p n)) atTop (𝓝 (x f)) :=
  (((lipschitz_point_value x).continuous.tendsto f).comp h).congr (fun n => agree (p n))

/-- Math Workspace anchor: #h-150289103e276e48 Ordinary polynomial coordinates generate the entire pointwise
topology on the Berkovich spectrum of the closed disc. -/
theorem disc_point_topology_eq_polynomial :
    (inferInstance : TopologicalSpace (BerkovichPoint K (DiscAlgebra K))) =
      TopologicalSpace.induced
        (fun (x : BerkovichPoint K (DiscAlgebra K)) (p : Polynomial K) => x (discPolynomial p))
        inferInstance := by
  apply le_antisymm
  · exact continuous_iff_le_induced.mp
      (continuous_pi (fun p => BerkovichPoint.continuous_apply (discPolynomial p)))
  · let polyCoordinates (x : BerkovichPoint K (DiscAlgebra K)) (p : Polynomial K) :=
      x (discPolynomial p)
    letI : TopologicalSpace (BerkovichPoint K (DiscAlgebra K)) :=
      TopologicalSpace.induced polyCoordinates inferInstance
    have continuous_coordinates : Continuous polyCoordinates := continuous_induced_dom
    have continuous_poly (p : Polynomial K) :
        Continuous (fun x : BerkovichPoint K (DiscAlgebra K) => x (discPolynomial p)) :=
      (_root_.continuous_apply p).comp continuous_coordinates
    apply continuous_iff_le_induced.mp
    apply continuous_pi
    intro f
    obtain ⟨c, rfl⟩ := discOfCoefficients_surjective f
    let p := RestrictedCoefficients.truncPolynomial c
    have approximation : Tendsto (fun n => RestrictedCoefficients.ofPolynomial (p n)) atTop (𝓝 c) :=
      RestrictedCoefficients.tendsto_polynomial_truncations c
    have uniform : TendstoUniformly
        (fun (n : ℕ) (x : BerkovichPoint K (DiscAlgebra K)) => x (discPolynomial (p n)))
        (fun x => x (discOfCoefficients c)) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp approximation ε hε] with n hn
      intro x
      rw [Real.dist_eq]
      refine (x.abs_sub_apply_le_norm_sub _ _).trans_lt ?_
      have subtraction : discPolynomial (p n) - discOfCoefficients c =
          discOfCoefficients (RestrictedCoefficients.ofPolynomial (p n) - c) := by
        change discOfCoefficients _ - discOfCoefficients c = _
        simp only [sub_eq_add_neg, discOfCoefficients_add, discOfCoefficients_neg]
      rw [norm_sub_rev, subtraction, norm_discOfCoefficients]
      simpa only [dist_eq_norm] using hn
    exact uniform.continuous (Filter.Frequently.of_forall (fun n => continuous_poly (p n)))

end MathLibrary.NonarchimedeanGeometry.DiscPoints

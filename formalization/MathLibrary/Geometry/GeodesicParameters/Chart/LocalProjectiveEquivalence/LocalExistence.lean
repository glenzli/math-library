import MathLibrary.Geometry.GeodesicParameters.Chart.ChainRule
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local existence of coordinate geodesics

In real coordinates, the geodesic equation is the autonomous first-order
system on position and velocity with vector field (v, −Γₓ(v,v)).
Continuous differentiability of this field gives a local phase curve by
Picard–Lindelöf. Its first projection is a C² curve with the prescribed
position and velocity, and the interval can be shrunk inside the chart
and away from zero velocity.
-/

open Filter Set
open scoped Topology

namespace MathLibrary.Geometry.GeodesicParameters.Chart

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate coefficients with the norm on continuous bilinear maps. -/
abbrev ContinuousChristoffel (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] E

/-- Forget continuity of the velocity slots when using the pointwise chart acceleration. -/
def ContinuousChristoffel.toChristoffel (Γ : ContinuousChristoffel E) : Christoffel E :=
  fun x => (ContinuousLinearMap.coeLM ℝ).comp (Γ x).toLinearMap

@[simp]
theorem continuous_christoffel_to_christoffel_apply (Γ : ContinuousChristoffel E) (x v w : E) :
    Γ.toChristoffel x v w = Γ x v w :=
  rfl

/-- The autonomous vector field of the coordinate geodesic equation. -/
noncomputable def geodesicSystem (Γ : ContinuousChristoffel E) (z : E × E) : E × E :=
  (z.2, -(Γ z.1 z.2 z.2))


/-- In a finite coordinate basis, C¹ scalar Christoffel coefficients give a C¹
field of continuous bilinear maps. -/
theorem contDiffOn_christoffel_of_basis_coefficients [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) (Γ : ContinuousChristoffel E)
    {U : Set E}
    (hcoeff : ∀ i j k, ContDiffOn ℝ 1 (fun x => b.repr (Γ x (b i) (b j)) k) U) :
    ContDiffOn ℝ 1 Γ U := by
  have hbasis (i j : ι) : ContDiffOn ℝ 1 (fun x => Γ x (b i) (b j)) U := by
    have hs : ContDiffOn ℝ 1 (fun x => ∑ k, b.repr (Γ x (b i) (b j)) k • b k) U :=
      ContDiffOn.sum (fun k _ => (hcoeff i j k).smul contDiffOn_const)
    exact hs.congr (fun x _ => (b.sum_repr (Γ x (b i) (b j))).symm)
  have hfirst (i : ι) (w : E) : ContDiffOn ℝ 1 (fun x => Γ x (b i) w) U := by
    have hs : ContDiffOn ℝ 1 (fun x => ∑ j, b.repr w j • Γ x (b i) (b j)) U :=
      ContDiffOn.sum (fun j _ => contDiffOn_const.smul (hbasis i j))
    refine hs.congr (fun x _ => ?_)
    calc
      Γ x (b i) w = Γ x (b i) (∑ j, b.repr w j • b j) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum, map_smul]
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have hs : ContDiffOn ℝ 1 (fun x => ∑ i, b.repr v i • Γ x (b i) w) U :=
    ContDiffOn.sum (fun i _ => contDiffOn_const.smul (hfirst i w))
  refine hs.congr (fun x _ => ?_)
  calc
    Γ x v w = Γ x (∑ i, b.repr v i • b i) w := by rw [b.sum_repr]
    _ = _ := by
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

/-- Evaluation of the two velocity slots preserves continuous differentiability. -/
theorem geodesic_system_contDiffOn (Γ : ContinuousChristoffel E) {U : Set E}
    (hΓ : ContDiffOn ℝ 1 Γ U) :
    ContDiffOn ℝ 1 (geodesicSystem Γ) (Prod.fst ⁻¹' U) := by
  have hbase : ContDiffOn ℝ 1 (fun z : E × E => Γ z.1) (Prod.fst ⁻¹' U) :=
    hΓ.comp contDiff_fst.contDiffOn (fun _ hz => hz)
  have hspeed : ContDiffOn ℝ 1 (Prod.snd : E × E → E) (Prod.fst ⁻¹' U) :=
    contDiff_snd.contDiffOn
  exact hspeed.prodMk (((hbase.clm_apply hspeed).clm_apply hspeed).neg)

private theorem first_projection_deriv {f : ℝ → E × E} {z : E × E} {t : ℝ}
    (h : HasDerivAt f z t) : HasDerivAt (fun s => (f s).1) z.1 t :=
  (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h

private theorem second_projection_deriv {f : ℝ → E × E} {z : E × E} {t : ℝ}
    (h : HasDerivAt f z t) : HasDerivAt (fun s => (f s).2) z.2 t :=
  (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h

/--
Math Workspace anchor: #h-05486124629eace5

The finite-dimensional coordinate existence component of the projective
geodesic criterion. Each nonzero initial velocity gives a regular local
C² affine geodesic in the given open chart. The coefficient field is
assumed C¹, which is sufficient for the coordinate Picard–Lindelöf step.
-/
theorem exists_local_coordinate_geodesic [FiniteDimensional ℝ E]
    (Γ : ContinuousChristoffel E) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ 1 Γ U) {p v : E} (hp : p ∈ U) (hv : v ≠ 0) (t₀ : ℝ) :
    ∃ ε > 0, ∃ γ : ℝ → E,
      let J := Ioo (t₀ - ε) (t₀ + ε)
      γ t₀ = p ∧ deriv γ t₀ = v ∧ MapsTo γ J U ∧ ContDiffOn ℝ 2 γ J ∧
        ∀ t ∈ J, deriv γ t ≠ 0 ∧ covariantAcceleration Γ.toChristoffel γ t = 0 := by
  have hsystem := geodesic_system_contDiffOn Γ hΓ
  have hphaseDomain : IsOpen ((Prod.fst : E × E → E) ⁻¹' U) := hU.preimage continuous_fst
  have hsystemAt : ContDiffAt ℝ 1 (geodesicSystem Γ) (p, v) :=
    hsystem.contDiffAt (hphaseDomain.mem_nhds hp)
  obtain ⟨phase, hphase0, ε, hε, hode⟩ :=
    hsystemAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  let regularDomain : Set (E × E) :=
    Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' ({0} : Set E)ᶜ
  have hregularOpen : IsOpen regularDomain :=
    hphaseDomain.inter (isClosed_singleton.isOpen_compl.preimage continuous_snd)
  have hregular0 : phase t₀ ∈ regularDomain := by
    rw [hphase0]
    exact ⟨hp, hv⟩
  have hstay : ∀ᶠ t in 𝓝 t₀, phase t ∈ regularDomain :=
    (hode t₀ ht₀).continuousAt.tendsto.eventually (hregularOpen.mem_nhds hregular0)
  have hnear : ∀ᶠ t in 𝓝 t₀, HasDerivAt phase (geodesicSystem Γ (phase t)) t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht₀.1 ht₀.2) hode
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hnear.and hstay)
  rw [Real.ball_eq_Ioo] at hball
  let J := Ioo (t₀ - δ) (t₀ + δ)
  have hJ : IsOpen J := isOpen_Ioo
  have htJ : t₀ ∈ J := ⟨by linarith, by linarith⟩
  let γ : ℝ → E := fun t => (phase t).1
  let w : ℝ → E := fun t => (phase t).2
  have hγ (t : ℝ) (ht : t ∈ J) : HasDerivAt γ (w t) t :=
    first_projection_deriv (hball t ht).1
  have hw (t : ℝ) (ht : t ∈ J) : HasDerivAt w (-(Γ (γ t) (w t) (w t))) t :=
    second_projection_deriv (hball t ht).1
  have hvel : EqOn (deriv γ) w J := fun t ht => (hγ t ht).deriv
  have hphaseCont : ContinuousOn phase J :=
    fun t ht => (hball t ht).1.continuousAt.continuousWithinAt
  have hphaseMap : MapsTo phase J (Prod.fst ⁻¹' U) := fun t ht => ((hball t ht).2).1
  have hsystemCont : ContinuousOn (fun t => geodesicSystem Γ (phase t)) J :=
    hsystem.continuousOn.comp hphaseCont hphaseMap
  have haccCont : ContinuousOn (deriv w) J :=
    (continuous_snd.comp_continuousOn hsystemCont).congr (fun t ht => (hw t ht).deriv)
  have hw1 : ContDiffOn ℝ 1 w J := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hJ).mpr
      ⟨fun t ht => (hw t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr haccCont
  have hγ2 : ContDiffOn ℝ 2 γ J := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hJ).mpr
      ⟨fun t ht => (hγ t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hw1.congr hvel
  refine ⟨δ, hδ, γ, congrArg Prod.fst hphase0, ?_, hphaseMap, hγ2, ?_⟩
  · exact (hvel htJ).trans (congrArg Prod.snd hphase0)
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [hvel ht]
      exact ((hball t ht).2).2
    · rw [covariantAcceleration, hvel.deriv hJ ht, (hw t ht).deriv, hvel ht,
        continuous_christoffel_to_christoffel_apply, neg_add_cancel]

end MathLibrary.Geometry.GeodesicParameters.Chart

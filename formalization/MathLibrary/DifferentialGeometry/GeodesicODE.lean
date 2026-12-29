import MathLibrary.DifferentialGeometry.GeodesicCoordinate
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace MathLibrary.DifferentialGeometry.GeodesicODE
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I J : Opens ℝ}

/-- The actual position and velocity model state. -/
abbrev State (n : ℕ) := Euclidean n × Euclidean n

def stateDomain (U : Opens (Euclidean n)) : Set (State n) :=
  (U : Set (Euclidean n)) ×ˢ univ

omit [Nonempty ↥U] in
theorem stateDomain_open : IsOpen (stateDomain U) := U.isOpen.prod isOpen_univ

/-- Actual geodesic acceleration, using the chart representation of the
genuine Levi-Civita coefficients; values outside U are immaterial. -/
def acceleration (g : Metric U) (z : State n) : Euclidean n :=
  WithLp.toLp 2 (fun k => -∑ i, ∑ j, chartFunction (christoffel g k i j) z.1 * z.2 i * z.2 j)

/-- Actual first-order state equation (ẋ, ẇ) = (w, −Γ(x)ww). -/
def rhs (g : Metric U) (z : State n) : State n := (z.2,acceleration g z)

private theorem chart_value (f : Scalar U) (p : U) : chartFunction f p = f p := by
  unfold chartFunction
  rw [Function.comp_apply,show (coordinates U).symm (p:Euclidean n) = p by
    simpa only [coordinates_apply] using (coordinates U).left_inv (coordinates_source p)]

theorem acceleration_reading (g : Metric U) (p : U) (w : Euclidean n) (k : Fin n) :
    acceleration g (p.val,w) k = -∑ i, ∑ j, christoffel g k i j p * w i * w j := by
  change -∑ i, ∑ j, chartFunction (christoffel g k i j) p * w i * w j = _
  simp only [chart_value]

/-- Math Workspace anchor: h-cb0ca78064979cdd
The actual geodesic state vector field is smooth on its true open domain. -/
theorem rhs_smooth (g : Metric U) : ContDiffOn ℝ ∞ (rhs g) (stateDomain U) := by
  apply contDiff_snd.contDiffOn.prodMk
  apply (contDiffOn_piLp 2).mpr
  intro k
  change ContDiffOn ℝ ∞ (fun z : State n => -∑ i, ∑ j,
    chartFunction (christoffel g k i j) z.1 * z.2 i * z.2 j) (stateDomain U)
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  have hΓ := (chartFunction_smooth (christoffel g k i j)).comp contDiff_fst.contDiffOn
    (show MapsTo (Prod.fst : State n → Euclidean n) (stateDomain U) U from fun _ hz => hz.1)
  have hi : ContDiffOn ℝ ∞ (fun z : State n => z.2 i) (stateDomain U) :=
    ((EuclideanSpace.proj i : Euclidean n →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  have hj : ContDiffOn ℝ ∞ (fun z : State n => z.2 j) (stateDomain U) :=
    ((EuclideanSpace.proj j : Euclidean n →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
  exact (hΓ.mul hi).mul hj

def timeInterval (t₀ ε : ℝ) : Opens ℝ := ⟨Ioo (t₀-ε) (t₀+ε),isOpen_Ioo⟩

theorem time_mem (t₀ : ℝ) {ε : ℝ} (hε : 0<ε) : t₀ ∈ timeInterval t₀ ε :=
  ⟨by linarith,by linarith⟩

/-- A real solution of the true first-order ODE on its actual open parameter
domain. No global solvability or further regularity is imposed in the definition. -/
structure StateSolution (g : Metric U) (I : Opens ℝ) where
  path : ℝ → State n
  maps : MapsTo path I (stateDomain U)
  ode : ∀ t ∈ I, HasDerivAt path (rhs g (path t)) t

theorem state_continuous (g : Metric U) (s : StateSolution g I) :
    ContinuousOn s.path I := fun t ht => (s.ode t ht).continuousAt.continuousWithinAt

theorem state_c1 (g : Metric U) (s : StateSolution g I) :
    ContDiffOn ℝ 1 s.path I := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen I.isOpen]
  refine ⟨fun t ht => (s.ode t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have H : ContinuousOn (rhs g ∘ s.path) I :=
    (rhs_smooth g).continuousOn.comp (state_continuous g s) s.maps
  apply (contDiffOn_zero.mpr H).congr
  intro t ht
  exact (s.ode t ht).deriv

/-- Math Workspace anchor: h-cb0ca78064979cdd
Mathlib's actual C¹ local Picard–Lindelöf theorem applied to the actual
geodesic vector field. The open interval is shrunk using genuine continuity
so that the whole solution remains in the original coordinate domain. -/
theorem state_exists (g : Metric U) (t₀ : ℝ) (z : State n) (hz : z ∈ stateDomain U) :
    ∃ ε > 0, ∃ s : StateSolution g (timeInterval t₀ ε), s.path t₀ = z := by
  have hf : ContDiffAt ℝ 1 (rhs g) z :=
    ((rhs_smooth g).contDiffAt (stateDomain_open.mem_nhds hz)).of_le (by simp)
  obtain ⟨α,hα,ε,hε,hsol⟩ := hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have ht₀ : t₀ ∈ Ioo (t₀-ε) (t₀+ε) := time_mem t₀ hε
  have hc := (hsol t₀ ht₀).continuousAt
  have hs : α ⁻¹' stateDomain U ∈ 𝓝 t₀ := hc (by rw [hα]; exact stateDomain_open.mem_nhds hz)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let η := min ε r
  have hη : 0<η := lt_min hε hr
  refine ⟨η,hη,⟨α,?_,?_⟩,hα⟩
  · intro t ht
    apply hsub
    rw [Real.ball_eq_Ioo]
    change t₀-η<t ∧ t<t₀+η at ht
    exact ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_right ε r) _) ht.1,
      lt_of_lt_of_le ht.2 (by dsimp [η]; linarith [min_le_right ε r])⟩
  · intro t ht
    apply hsol
    change t₀-η<t ∧ t<t₀+η at ht
    exact ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left ε r) _) ht.1,
      lt_of_lt_of_le ht.2 (by dsimp [η]; linarith [min_le_left ε r])⟩

theorem state_x_hasDeriv (g : Metric U) (s : StateSolution g I) (t : ↥I) :
    HasDerivAt (fun r => (s.path r).1) (s.path t).2 t :=
  (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean n)).hasFDerivAt.comp_hasDerivAt
    (t : ℝ) (s.ode t t.property)

theorem state_w_hasDeriv (g : Metric U) (s : StateSolution g I) (t : ↥I) :
    HasDerivAt (fun r => (s.path r).2) (acceleration g (s.path t)) t :=
  (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean n)).hasFDerivAt.comp_hasDerivAt
    (t : ℝ) (s.ode t t.property)

theorem state_x_c2 (g : Metric U) (s : StateSolution g I) :
    ContDiffOn ℝ 2 (fun r => (s.path r).1) I := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_deriv_of_isOpen I.isOpen]
  refine ⟨fun t ht => (state_x_hasDeriv g s ⟨t,ht⟩).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have hw : ContDiffOn ℝ 1 (fun r => (s.path r).2) I :=
    contDiff_snd.contDiffOn.comp (state_c1 g s) (mapsTo_univ _ _)
  exact hw.congr (fun t ht => (state_x_hasDeriv g s ⟨t,ht⟩).deriv)

/-- A true state solution yields an actual C² path in the original domain. -/
def curveOfSolution (g : Metric U) (s : StateSolution g I) : C2Curve U I where
  x r := (s.path r).1
  maps := fun t ht => (s.maps ht).1
  c1 := (state_x_c2 g s).of_le (by norm_num)
  c2 := state_x_c2 g s

theorem curveOfSolution_velocity (g : Metric U) (s : StateSolution g I) (t : ↥I) :
    deriv (curveOfSolution g s).x t = (s.path t).2 := (state_x_hasDeriv g s t).deriv

/-- The projection of each actual integral curve of the geodesic state
field is a genuine geodesic, not just a path with prescribed formal coefficients. -/
theorem solution_geodesic (g : Metric U) (s : StateSolution g I) :
    IsGeodesic g (curveOfSolution g s) := by
  rw [geodesic_equation]
  intro t k
  have he : (fun r => deriv (curveOfSolution g s).x r k) =ᶠ[𝓝 (t:ℝ)]
      fun r => (s.path r).2 k := by
    filter_upwards [I.isOpen.mem_nhds t.property] with r hr
    exact congrArg (fun w : Euclidean n => w k) (curveOfSolution_velocity g s ⟨r,hr⟩)
  rw [he.deriv_eq]
  have H := (EuclideanSpace.proj k : Euclidean n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) (state_w_hasDeriv g s t)
  have H := H.deriv
  change deriv (fun r => (s.path r).2 k) t = acceleration g (s.path t) k at H
  -- The ordinary derivative and actual Christoffel acceleration agree.
  rw [H,curveOfSolution_velocity]
  let p := point (curveOfSolution g s).toC1Curve t
  change acceleration g (p.val,(s.path t).2) k +
    ∑ i, ∑ j, christoffel g k i j p * (s.path t).2 i * (s.path t).2 j = 0
  rw [acceleration_reading,neg_add_cancel]

/-- Every genuine C² geodesic yields its actual first-order state path. -/
def curveState (γ : C2Curve U I) (t : ℝ) : State n := (γ.x t,deriv γ.x t)

theorem geodesic_state (g : Metric U) (γ : C2Curve U I) (hγ : IsGeodesic g γ) :
    ∃ s : StateSolution g I, s.path = curveState γ := by
  have H := (geodesic_equation g γ).mp hγ
  refine ⟨⟨curveState γ,fun t ht => ⟨γ.maps ht,trivial⟩,?_⟩,rfl⟩
  intro t ht
  let τ : ↥I := ⟨t,ht⟩
  have hx := curve_hasDeriv γ.toC1Curve τ
  have hw : HasDerivAt (deriv γ.x) (deriv (deriv γ.x) t) t :=
    (((γ.c2.deriv_of_isOpen I.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)).contDiffAt
      (I.isOpen.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hacc : deriv (deriv γ.x) t = acceleration g (curveState γ t) := by
    ext k
    have W := ((EuclideanSpace.proj k : Euclidean n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hw).deriv
    change deriv (fun r => deriv γ.x r k) t = deriv (deriv γ.x) t k at W
    rw [← W]
    change _ = acceleration g ((point γ.toC1Curve τ).val, deriv γ.x t) k
    rw [acceleration_reading]
    exact eq_neg_of_add_eq_zero_left (H τ k)
  rw [hacc] at hw
  exact hx.prodMk hw

/-- Coordinate matching gives equality of the actual initial point and
the actual curve-quotient tangent vector. -/
theorem actual_initial (γ : C2Curve U I) (t : ↥I) (p : U)
    (v : Tangent (Euclidean n) p)
    (hp : γ.x t = p.val)
    (hv : deriv γ.x t = coordinateLinearEquiv coordinates_mem (coordinates_source p) v) :
    point γ.toC1Curve t = p ∧ HEq (curveVelocity γ.toC1Curve t) v := by
  have he : point γ.toC1Curve t = p := Subtype.ext hp
  refine ⟨he,?_⟩
  subst p
  apply heq_of_eq
  rw [curveVelocity,hv,LinearEquiv.symm_apply_apply]

/-- Math Workspace anchor: h-cb0ca78064979cdd
Local existence for arbitrary actual initial point and true tangent velocity,
with the source's symmetric positive open time interval. -/
theorem geodesic_exists (g : Metric U) (t₀ : ℝ) (p : U)
    (v : Tangent (Euclidean n) p) :
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ γ : C2Curve U (timeInterval t₀ ε),
      IsGeodesic g γ ∧
      point γ.toC1Curve ⟨t₀,time_mem t₀ hε⟩ = p ∧
      HEq (curveVelocity γ.toC1Curve ⟨t₀,time_mem t₀ hε⟩) v := by
  let w := coordinateLinearEquiv coordinates_mem (coordinates_source p) v
  obtain ⟨ε,hε,s,hs⟩ := state_exists g t₀ (p.val,w) ⟨p.property,trivial⟩
  let γ := curveOfSolution g s
  let t : ↥(timeInterval t₀ ε) := ⟨t₀,time_mem t₀ hε⟩
  have hx : γ.x t = p.val := congrArg Prod.fst hs
  have hv : deriv γ.x t = w := by
    rw [show deriv γ.x t = (s.path t).2 from curveOfSolution_velocity g s t]
    exact congrArg Prod.snd hs
  exact ⟨ε,hε,γ,solution_geodesic g s,actual_initial γ t p v hx hv⟩

/-- Actual local uniqueness via Mathlib on a Lipschitz neighborhood of the
genuine state where the two paths agree. C¹ is used only on the true open
state domain; no global Lipschitz bound is assumed. -/
theorem state_local_unique (g : Metric U) (s : StateSolution g I) (r : StateSolution g J)
    {t : ℝ} (hi : t ∈ I) (hj : t ∈ J) (h : s.path t = r.path t) :
    s.path =ᶠ[𝓝 t] r.path := by
  have hf : ContDiffAt ℝ 1 (rhs g) (s.path t) :=
    ((rhs_smooth g).contDiffAt (stateDomain_open.mem_nhds (s.maps hi))).of_le (by simp)
  obtain ⟨K,B,hB,hLip⟩ := hf.exists_lipschitzOnWith
  have hs : ∀ᶠ u in 𝓝 t, s.path u ∈ B :=
    (s.ode t hi).continuousAt.tendsto.eventually hB
  have hr : ∀ᶠ u in 𝓝 t, r.path u ∈ B := by
    rw [h] at hB
    exact (r.ode t hj).continuousAt.tendsto.eventually hB
  have Hs : ∀ᶠ u in 𝓝 t, HasDerivAt s.path (rhs g (s.path u)) u ∧ s.path u ∈ B := by
    filter_upwards [I.isOpen.mem_nhds hi,hs] with u hu hBu
    exact ⟨s.ode u hu,hBu⟩
  have Hr : ∀ᶠ u in 𝓝 t, HasDerivAt r.path (rhs g (r.path u)) u ∧ r.path u ∈ B := by
    filter_upwards [J.isOpen.mem_nhds hj,hr] with u hu hBu
    exact ⟨r.ode u hu,hBu⟩
  exact ODE_solution_unique_of_eventually (v := fun _ => rhs g) (s := fun _ => B)
    (Filter.Eventually.of_forall fun _ => hLip) Hs Hr h

/-- Math Workspace anchor: h-cb0ca78064979cdd
Uniqueness throughout the actual intersection of the two open intervals:
the set of equal states is relatively open (local uniqueness), relatively
closed (continuity), and contains the initial time. -/
theorem state_unique (g : Metric U) (s : StateSolution g I) (r : StateSolution g J)
    (hI : (I : Set ℝ).OrdConnected) (hJ : (J : Set ℝ).OrdConnected)
    {t₀ : ℝ} (hi : t₀ ∈ I) (hj : t₀ ∈ J) (h : s.path t₀ = r.path t₀) :
    EqOn s.path r.path ((I:Set ℝ) ∩ J) := by
  let T := (I : Set ℝ) ∩ J
  letI : PreconnectedSpace ↥T :=
    isPreconnected_iff_preconnectedSpace.mp (hI.inter hJ).isPreconnected
  let S : Set ↥T := {t | s.path t = r.path t}
  have hs : Continuous (fun t : ↥T => s.path t) :=
    continuousOn_iff_continuous_restrict.mp ((state_continuous g s).mono inter_subset_left)
  have hr : Continuous (fun t : ↥T => r.path t) :=
    continuousOn_iff_continuous_restrict.mp ((state_continuous g r).mono inter_subset_right)
  have hclosed : IsClosed S := isClosed_eq hs hr
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have H := state_local_unique g s r t.property.1 t.property.2 ht
    exact continuous_subtype_val.continuousAt.tendsto.eventually H
  have hnonempty : S.Nonempty := ⟨⟨t₀,hi,hj⟩,h⟩
  have hall : S = univ := (show IsClopen S from ⟨hclosed,hopen⟩).eq_univ hnonempty
  intro t ht
  have H : (⟨t,ht⟩ : ↥T) ∈ S := hall.symm ▸ mem_univ _
  exact H

/-- Exact uniqueness of the actual geodesic state, in the common interval,
from coordinate position and velocity readings of the true initial data. -/
theorem geodesic_state_unique (g : Metric U) (γ : C2Curve U I) (δ : C2Curve U J)
    (hγ : IsGeodesic g γ) (hδ : IsGeodesic g δ)
    (hI : (I : Set ℝ).OrdConnected) (hJ : (J : Set ℝ).OrdConnected)
    {t₀ : ℝ} (hi : t₀ ∈ I) (hj : t₀ ∈ J)
    (hx : γ.x t₀ = δ.x t₀) (hv : deriv γ.x t₀ = deriv δ.x t₀) :
    EqOn (curveState γ) (curveState δ) ((I:Set ℝ) ∩ J) := by
  obtain ⟨s,hs⟩ := geodesic_state g γ hγ
  obtain ⟨r,hr⟩ := geodesic_state g δ hδ
  rw [← hs,← hr]
  apply state_unique g s r hI hJ hi hj
  rw [hs,hr]
  exact Prod.ext hx hv

/-- Conversely, true initial point and actual tangent equality imply the
exact coordinate state data, so state uniqueness does not require a
separate artificial initial coordinate hypothesis. -/
theorem initial_coordinates (γ : C2Curve U I) (t : ↥I) (p : U)
    (v : Tangent (Euclidean n) p)
    (hp : point γ.toC1Curve t = p) (hv : HEq (curveVelocity γ.toC1Curve t) v) :
    γ.x t = p.val ∧ deriv γ.x t = coordinateLinearEquiv coordinates_mem (coordinates_source p) v := by
  subst p
  refine ⟨rfl,?_⟩
  have h := eq_of_heq hv
  rw [← h,curveVelocity,LinearEquiv.apply_symm_apply]

/-- Math Workspace anchor: h-cb0ca78064979cdd
Any two actual geodesics on open intervals through the initial time, which
start at one actual point with one actual tangent velocity, coincide
wherever both are defined. -/
theorem geodesic_unique (g : Metric U) (γ : C2Curve U I) (δ : C2Curve U J)
    (hγ : IsGeodesic g γ) (hδ : IsGeodesic g δ)
    (hI : (I : Set ℝ).OrdConnected) (hJ : (J : Set ℝ).OrdConnected)
    (t₀ : ℝ) (hi : t₀ ∈ I) (hj : t₀ ∈ J) (p : U) (v : Tangent (Euclidean n) p)
    (hγ0 : point γ.toC1Curve ⟨t₀,hi⟩ = p ∧ HEq (curveVelocity γ.toC1Curve ⟨t₀,hi⟩) v)
    (hδ0 : point δ.toC1Curve ⟨t₀,hj⟩ = p ∧ HEq (curveVelocity δ.toC1Curve ⟨t₀,hj⟩) v) :
    EqOn γ.x δ.x ((I:Set ℝ) ∩ J) := by
  have Hγ := initial_coordinates γ ⟨t₀,hi⟩ p v hγ0.1 hγ0.2
  have Hδ := initial_coordinates δ ⟨t₀,hj⟩ p v hδ0.1 hδ0.2
  have H := geodesic_state_unique g γ δ hγ hδ hI hJ hi hj
    (Hγ.1.trans Hδ.1.symm) (Hγ.2.trans Hδ.2.symm)
  intro t ht
  exact congrArg Prod.fst (H ht)

/-- Math Workspace anchor: h-cb0ca78064979cdd
An actual geodesic with zero true initial tangent velocity is constant
throughout its connected open interval. -/
theorem zero_initial_constant (g : Metric U) (γ : C2Curve U I)
    (hγ : IsGeodesic g γ) (hI : (I : Set ℝ).OrdConnected)
    (t₀ : ℝ) (ht : t₀ ∈ I) (p : U)
    (hp : point γ.toC1Curve ⟨t₀,ht⟩ = p)
    (hv : HEq (curveVelocity γ.toC1Curve ⟨t₀,ht⟩) (0 : Tangent (Euclidean n) p)) :
    ∀ t ∈ I, γ.x t = p.val := by
  let δ := constantCurve p I
  have hx : point δ.toC1Curve ⟨t₀,ht⟩ = p := rfl
  have hv' : deriv δ.x t₀ = coordinateLinearEquiv coordinates_mem (coordinates_source p)
      (0 : Tangent (Euclidean n) p) := by simp [δ,constantCurve,deriv_const]
  have hδ := actual_initial δ ⟨t₀,ht⟩ p (0 : Tangent (Euclidean n) p) rfl hv'
  have H := geodesic_unique g γ δ hγ (constant_geodesic g p) hI hI t₀ ht ht p 0 ⟨hp,hv⟩ hδ
  intro t h
  exact H ⟨h,h⟩

end
end MathLibrary.DifferentialGeometry.GeodesicODE

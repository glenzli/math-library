import MathLibrary.DifferentialGeometry.SphereCollision
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace MathLibrary.DifferentialGeometry.SphereTube

open Set Metric MeasureTheory Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace
open MathLibrary.DifferentialGeometry.SphereCollision (axis axis_norm)
open MathLibrary.DifferentialGeometry.FlatPolarDensity (Space)

noncomputable section
local notation "V" => Space 2
local notation "P" => EuclideanSpace ℝ (Fin 2)

abbrev RadiusSphere (c : V) (R : ℝ) := Metric.sphere c R

abbrev UnitDirection := RadiusSphere (0:V) 1

/-- A genuine radial closest point exists everywhere, including the
center where an arbitrary unit direction is used. -/
theorem exists_radial_closest (c x : V) {R : ℝ} (hR : 0<R) :
    ∃ q ∈ Metric.sphere c R, dist x q=|dist x c-R| := by
  by_cases h : x=c
  · subst x
    let q : V := c+R • axis
    have H : q-c=R • axis := by dsimp [q]; abel
    have hq : q∈Metric.sphere c R := by
      rw [Metric.mem_sphere,dist_eq_norm,H,norm_smul,Real.norm_eq_abs,
        abs_of_pos hR,axis_norm,mul_one]
    refine ⟨q,hq,?_⟩
    rw [dist_comm c q,Metric.mem_sphere.mp hq,dist_self,zero_sub,abs_neg,abs_of_pos hR]
  · have hn : 0<‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    let q : V := c+(R/‖x-c‖) • (x-c)
    have H : q-c=(R/‖x-c‖) • (x-c) := by dsimp [q]; abel
    have hq : q∈Metric.sphere c R := by
      rw [Metric.mem_sphere,dist_eq_norm,H,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos hR hn),div_mul_cancel₀ _ hn.ne']
    refine ⟨q,hq,?_⟩
    have H' : x-q=(1-R/‖x-c‖) • (x-c) := by
      rw [sub_smul,one_smul]
      dsimp [q]
      abel
    rw [dist_eq_norm, H',norm_smul,Real.norm_eq_abs]
    calc
      _ = |(1-R/‖x-c‖)*‖x-c‖| := by
        rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
      _ = |dist x c-R| := by
        rw [dist_eq_norm]
        congr 1
        field_simp [hn.ne']

theorem sphere_distance (c x : V) {R : ℝ} (hR : 0<R) :
    infDist x (Metric.sphere c R)=|dist x c-R| := by
  obtain ⟨q,hq,Hq⟩ := exists_radial_closest c x hR
  refine le_antisymm ((infDist_le_dist_of_mem hq).trans_eq Hq) ?_
  apply (le_infDist ⟨q,hq⟩).mpr
  intro y hy
  have H := abs_dist_sub_le x y c
  rw [Metric.mem_sphere.mp hy] at H
  exact H

/-- Math Workspace anchor: h-b154ef6dc813c39e
The true open metric tube around a radius-R Euclidean sphere, using
actual infimal distance rather than an assumed shell representation. -/
def tube (c : V) (R ε : ℝ) : Set V := {x | infDist x (Metric.sphere c R)<ε}

theorem tube_shell (c : V) {R ε : ℝ} (hR : 0<R) :
    tube c R ε=Metric.ball c (R+ε) \ Metric.closedBall c (R-ε) := by
  ext x
  change infDist x (Metric.sphere c R)<ε ↔ _
  rw [sphere_distance c x hR]
  simp only [Set.mem_diff,Metric.mem_ball,Metric.mem_closedBall,not_le,abs_lt]
  constructor
  · intro h
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · intro h
    exact ⟨by linarith [h.2],by linarith [h.1]⟩

theorem ball_volume (c : V) {r : ℝ} (hr : 0<r) :
    (volume : Measure V).real (Metric.ball c r)=4*Real.pi/3*r^3 := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]
  ring

theorem closed_ball_volume (c : V) {r : ℝ} (hr : 0<r) :
    (volume : Measure V).real (Metric.closedBall c r)=4*Real.pi/3*r^3 := by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]
  ring

theorem shell_volume (c : V) {R ε : ℝ} (hε : 0<ε) (hεR : ε<R) :
    (volume : Measure V).real (tube c R ε)=
      4*Real.pi/3*((R+ε)^3-(R-ε)^3) := by
  have hR : 0<R := lt_trans hε hεR
  have hsub : Metric.closedBall c (R-ε) ⊆ Metric.ball c (R+ε) := by
    intro x hx
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
  have hfin : (volume : Measure V) (Metric.ball c (R+ε))≠∞ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    finiteness
  rw [tube_shell c hR,measureReal_diff hsub measurableSet_closedBall hfin,
    ball_volume c (by positivity),closed_ball_volume c (by linarith)]
  ring

theorem exact_tube_volume (c : V) {R ε : ℝ} (hε : 0<ε) (hεR : ε<R) :
    (volume : Measure V).real (tube c R ε)=8*Real.pi*R^2*ε+8*Real.pi/3*ε^3 := by
  rw [shell_volume c hε hεR]
  ring

/-- True radius-sphere scaling map and its inverse, on actual metric
subsets; this also permits sphere surface measure to be transported. -/
def radiusMap (c : V) (R : ℝ) (hR : 0<R) (q : UnitDirection) : RadiusSphere c R :=
  ⟨c+R • (q:V),by
    have hu : ‖(q:V)‖=1 := by
      rw [← dist_zero_right]
      exact Metric.mem_sphere.mp q.property
    rw [Metric.mem_sphere,dist_eq_norm,
      show c+R • (q:V)-c=R • (q:V) by abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos hR,hu,mul_one]⟩

def unitMap (c : V) (R : ℝ) (hR : 0<R) (q : RadiusSphere c R) : UnitDirection :=
  ⟨R⁻¹ • ((q:V)-c),by
    have hu : ‖(q:V)-c‖=R := by simpa [Metric.mem_sphere,dist_eq_norm] using q.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR),hu,inv_mul_cancel₀ hR.ne']⟩

def radiusHomeo (c : V) (R : ℝ) (hR : 0<R) : UnitDirection ≃ₜ RadiusSphere c R where
  toFun := radiusMap c R hR
  invFun := unitMap c R hR
  left_inv q := by
    apply Subtype.ext
    change R⁻¹ • (c+R • (q:V)-c)=(q:V)
    rw [show c+R • (q:V)-c=R • (q:V) by abel,smul_smul,
      inv_mul_cancel₀ hR.ne',one_smul]
  right_inv q := by
    apply Subtype.ext
    change c+R • (R⁻¹ • ((q:V)-c))=(q:V)
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    abel
  continuous_toFun := (continuous_const.add (continuous_const.smul continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_const.smul (continuous_subtype_val.sub continuous_const)).subtype_mk _

theorem radial_scale_fderiv (c x : V) (R : ℝ) :
    HasFDerivAt (fun v : V => c+R • v) (R • ContinuousLinearMap.id ℝ V) x := by
  convert ((hasFDerivAt_id x).const_smul R).const_add c using 1

theorem radial_scale_derivative (c x v : V) (R : ℝ) :
    fderiv ℝ (fun q : V => c+R • q) x v=R • v := by
  rw [(radial_scale_fderiv c x R).fderiv]
  rfl

/-- Actual Gram area factor of the radius map on an orthonormal
tangential two-frame. This is the precise factor used by the transported
Euclidean surface measure below. -/
theorem radius_area_factor (c x v w : V) (R : ℝ)
    (hv : ⟪v,v⟫_ℝ=1) (hw : ⟪w,w⟫_ℝ=1) (hvw : ⟪v,w⟫_ℝ=0) :
    let A := fderiv ℝ (fun q : V => c+R • q) x
    Real.sqrt (⟪A v,A v⟫_ℝ*⟪A w,A w⟫_ℝ-⟪A v,A w⟫_ℝ^2)=R^2 := by
  dsimp only
  rw [radial_scale_derivative,radial_scale_derivative]
  simp only [real_inner_smul_left,real_inner_smul_right,hv,hw,hvw,mul_one,mul_zero,
    zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  rw [show R*R*(R*R)=(R^2)^2 by ring,Real.sqrt_sq (sq_nonneg R)]

/-- The actual Euclidean surface measure on the radius-R sphere:
standard Haar polar surface measure, pushed forward under the real
radius map with its exact two-dimensional area factor R². -/
def unitSurface : Measure UnitDirection := (volume : Measure V).toSphere

def radiusSurface (c : V) (R : ℝ) (hR : 0<R) : Measure (RadiusSphere c R) :=
  ENNReal.ofReal (R^2) • Measure.map (radiusHomeo c R hR) unitSurface

theorem unit_area : unitSurface.real univ=4*Real.pi := by
  rw [unitSurface,Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin,
    ball_volume 0 one_pos]
  norm_num
  ring

theorem sphere_area (c : V) {R : ℝ} (hR : 0<R) :
    (radiusSurface c R hR).real univ=4*Real.pi*R^2 := by
  rw [radiusSurface,measureReal_def,Measure.smul_apply,
    Measure.map_apply (radiusHomeo c R hR).continuous.measurable MeasurableSet.univ,
    preimage_univ,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg R)]
  change R^2*unitSurface.real univ=_
  rw [unit_area]
  ring

/-- The actual standard sphere as one-point compactification of the
genuine two-dimensional Euclidean plane. This is the usual two-cell
presentation with one open two-cell and the point at infinity. -/
def sphereCompactification : OnePoint P ≃ₜ UnitDirection :=
  onePointEquivSphereOfFinrankEq (by simp)

def sphereZero : UnitDirection := sphereCompactification (OnePoint.infty : OnePoint P)

def sphereOpenParam (x : P) : UnitDirection := sphereCompactification (x : OnePoint P)

def sphereOpenCell : Set UnitDirection := Set.range sphereOpenParam

theorem cell_complement : sphereOpenCell={sphereZero}ᶜ := by
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    have H : sphereOpenParam x≠sphereZero := by
      intro h
      exact OnePoint.coe_ne_infty x (sphereCompactification.injective h)
    simpa using H
  · intro h
    have H : sphereCompactification.symm q≠(OnePoint.infty : OnePoint P) := by
      intro H'
      have E := congrArg sphereCompactification H'
      rw [sphereCompactification.apply_symm_apply] at E
      exact h (Set.mem_singleton_iff.mpr E)
    obtain ⟨x,hx⟩ := OnePoint.ne_infty_iff_exists.mp H
    refine ⟨x,?_⟩
    rw [sphereOpenParam,hx,sphereCompactification.apply_symm_apply]

theorem cell_partition : sphereOpenCell∪{sphereZero}=univ ∧
    Disjoint sphereOpenCell {sphereZero} := by
  rw [cell_complement]
  exact ⟨compl_union_self _,disjoint_compl_left⟩

theorem cell_embedding : Topology.IsOpenEmbedding sphereOpenParam :=
  sphereCompactification.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

def openCellHomeo : P ≃ₜ sphereOpenCell := cell_embedding.isEmbedding.toHomeomorph

def cellInterior : (Metric.ball (0:P) 1) ≃ₜ sphereOpenCell :=
  Homeomorph.unitBall.symm.trans openCellHomeo

/-- The alternating sum for the actual two-cell sphere presentation:
one zero-cell, no one-cells, and one open two-cell. -/
def cellDim (i : Fin 2) : ℕ := if i=0 then 0 else 2

def sphereEuler : ℤ := ∑ i : Fin 2, (-1:ℤ)^(cellDim i)

theorem sphere_cell_counts :
    (Finset.univ.filter (fun i : Fin 2 => cellDim i=0)).card=1 ∧
    (Finset.univ.filter (fun i : Fin 2 => cellDim i=1)).card=0 ∧
    (Finset.univ.filter (fun i : Fin 2 => cellDim i=2)).card=1 := by decide

theorem sphere_euler : sphereEuler=2 := by decide

def radiusOpenCell (c : V) (R : ℝ) (hR : 0<R) : Set (RadiusSphere c R) :=
  (radiusHomeo c R hR) '' sphereOpenCell

theorem radius_cell_complement (c : V) (R : ℝ) (hR : 0<R) :
    radiusOpenCell c R hR={radiusHomeo c R hR sphereZero}ᶜ := by
  rw [radiusOpenCell,cell_complement]
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    intro H
    exact hx (Set.mem_singleton_iff.mpr ((radiusHomeo c R hR).injective (Set.mem_singleton_iff.mp H)))
  · intro h
    refine ⟨(radiusHomeo c R hR).symm q,?_,(radiusHomeo c R hR).apply_symm_apply q⟩
    intro H
    apply h
    apply Set.mem_singleton_iff.mpr
    rw [← (radiusHomeo c R hR).apply_symm_apply q,Set.mem_singleton_iff.mp H]

def radiusCellInterior (c : V) (R : ℝ) (hR : 0<R) :
    (Metric.ball (0:P) 1) ≃ₜ radiusOpenCell c R hR :=
  cellInterior.trans ((radiusHomeo c R hR).isEmbedding.homeomorphImage sphereOpenCell)

/-- Direct volume difference agrees with the area/Euler expression of
(34.3) on this real sphere; no general tube identity is assumed. -/
theorem tube_comparison (c : V) {R ε : ℝ} (hR : 0<R) (hε : 0<ε) (hεR : ε<R) :
    (volume : Measure V).real (tube c R ε)=
      2*ε*(radiusSurface c R hR).real univ+4*Real.pi*ε^3/3*(sphereEuler:ℝ) := by
  rw [exact_tube_volume c hε hεR,sphere_area c hR,sphere_euler]
  push_cast
  ring

end
end MathLibrary.DifferentialGeometry.SphereTube

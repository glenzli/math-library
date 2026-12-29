import MathLibrary.DifferentialGeometry.DiskFlux
import MathLibrary.DifferentialGeometry.RiemannianDistance
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace MathLibrary.DifferentialGeometry.PlaneSubmersion
open Set MeasureTheory Manifold
open scoped Topology InnerProductSpace ContDiff Manifold
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.CotangentOneForms (planeSingle)
open MathLibrary.DifferentialGeometry.DiskFlux (dot_coordinates UnitNormal norm_q inner_q_tangent)
open MathLibrary.DifferentialGeometry.FlatTorusCut (planePoint_norm_sq)
open MathLibrary.DifferentialGeometry.CircleMetrics (quarterTurn)
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (integral_derivWithin_closed)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "IP" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual Euclidean unit normal n=(a,b) and its real projection to ℝ. -/
def normal (a b : ℝ) : Plane := planePoint a b

def projection (a b : ℝ) : Plane →L[ℝ] ℝ := innerSL ℝ (normal a b)

theorem normal_unit (a b : ℝ) (h : a^2+b^2=1) : ‖normal a b‖=1 := by
  have H := planePoint_norm_sq a b
  unfold normal
  nlinarith [norm_nonneg (planePoint a b)]

theorem normal_inner (a b : ℝ) (h : a^2+b^2=1) : inner ℝ (normal a b) (normal a b)=1 := by
  rw [real_inner_self_eq_norm_sq,normal_unit a b h,one_pow]

theorem projection_coordinates (a b : ℝ) (m : Plane) : projection a b m=a*m 0+b*m 1 := by
  rw [projection,innerSL_apply_apply,dot_coordinates]
  simp [normal,planePoint,planeSingle]

theorem projection_smul_normal (a b : ℝ) (h : a^2+b^2=1) (t : ℝ) : projection a b (t • normal a b)=t := by
  rw [projection,innerSL_apply_apply,real_inner_smul_right,normal_inner a b h,mul_one]

theorem projection_surjective (a b : ℝ) (h : a^2+b^2=1) : Function.Surjective (projection a b) :=
  fun t => ⟨t • normal a b,projection_smul_normal a b h t⟩

theorem projection_smooth (a b : ℝ) : ContMDiff IP IR ∞ (projection a b) :=
  (projection a b).contDiff.contMDiff

theorem projection_derivative (a b : ℝ) (m : Plane) : HasFDerivAt (projection a b) (projection a b) m :=
  (projection a b).hasFDerivAt

theorem projection_mfderiv (a b : ℝ) (m : Plane) : mfderiv IP IR (projection a b) m=projection a b :=
  ContinuousLinearMap.mfderiv_eq _

theorem projection_differential_surj (a b : ℝ) (h : a^2+b^2=1) (m : Plane) :
    Function.Surjective (mfderiv IP IR (projection a b) m) := by
  rw [projection_mfderiv]
  exact projection_surjective a b h

/-- Genuine vertical and horizontal tangent subspaces, using the actual
manifold derivative and the Euclidean tangent inner product. -/
def vertical (a b : ℝ) (m : Plane) : Submodule ℝ Plane :=
  (mfderiv IP IR (projection a b) m).ker

def horizontal (a b : ℝ) (m : Plane) : Submodule ℝ Plane := (vertical a b m)ᗮ

theorem vertical_orthogonal (a b : ℝ) (m : Plane) :
    vertical a b m=(Submodule.span ℝ {normal a b})ᗮ := by
  ext v
  rw [vertical,projection_mfderiv]
  change projection a b v=0 ↔ v∈(Submodule.span ℝ {normal a b})ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rfl

theorem horizontal_span (a b : ℝ) (m : Plane) : horizontal a b m=Submodule.span ℝ {normal a b} := by
  rw [horizontal,vertical_orthogonal,Submodule.orthogonal_orthogonal]

theorem horizontal_vector_iff (a b : ℝ) (m v : Plane) :
    v∈horizontal a b m ↔ ∃ c : ℝ,v=c • normal a b := by
  rw [horizontal_span,Submodule.mem_span_singleton]
  exact exists_congr (fun _ => eq_comm)

theorem horizontal_lift_vector (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (c : ℝ) :
    c • normal a b ∈horizontal a b m ∧
      mfderiv IP IR (projection a b) m (c • normal a b)=c := by
  refine ⟨(horizontal_vector_iff a b m _).2 ⟨c,rfl⟩,?_⟩
  rw [projection_mfderiv]
  change projection a b (c • normal a b)=c
  exact projection_smul_normal a b h c

theorem horizontal_metric_isometry (a b : ℝ) (h : a^2+b^2=1) (m u v : Plane)
    (hu : u∈horizontal a b m) (hv : v∈horizontal a b m) :
    inner ℝ u v = (show ℝ from mfderiv IP IR (projection a b) m u) * (show ℝ from mfderiv IP IR (projection a b) m v) := by
  obtain ⟨c,rfl⟩ := (horizontal_vector_iff a b m u).1 hu
  obtain ⟨d,rfl⟩ := (horizontal_vector_iff a b m v).1 hv
  rw [projection_mfderiv]
  change inner ℝ (c • normal a b) (d • normal a b)=projection a b (c • normal a b)*projection a b (d • normal a b)
  rw [projection_smul_normal a b h,projection_smul_normal a b h,
    real_inner_smul_left,real_inner_smul_right,normal_inner a b h]
  ring

theorem horizontal_norm_isometry (a b : ℝ) (h : a^2+b^2=1) (m v : Plane) (hv : v∈horizontal a b m) :
    ‖(show ℝ from mfderiv IP IR (projection a b) m v)‖=‖v‖ := by
  obtain ⟨c,rfl⟩ := (horizontal_vector_iff a b m v).1 hv
  rw [projection_mfderiv]
  change ‖projection a b (c • normal a b)‖=‖c • normal a b‖
  rw [projection_smul_normal a b h,norm_smul,normal_unit a b h,mul_one]

/-- The actual restriction of dp to the genuine horizontal tangent subspace
is a linear isometric equivalence, not just an abstract norm bound. -/
def horizontalEquiv (a b : ℝ) (h : a^2+b^2=1) (m : Plane) : horizontal a b m ≃ₗᵢ[ℝ] ℝ where
  toFun v := projection a b (v:Plane)
  invFun t := ⟨t • normal a b,(horizontal_vector_iff a b m _).2 ⟨t,rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    obtain ⟨c,H⟩ := (horizontal_vector_iff a b m (v:Plane)).1 v.property
    change (projection a b (v:Plane)) • normal a b=(v:Plane)
    rw [H,projection_smul_normal a b h]
  right_inv t := projection_smul_normal a b h t
  map_add' u v := by exact map_add (projection a b) (u:Plane) (v:Plane)
  map_smul' c v := by exact map_smul (projection a b) c (v:Plane)
  norm_map' v := by
    change ‖projection a b (v:Plane)‖=‖(v:Plane)‖
    obtain ⟨c,H⟩ := (horizontal_vector_iff a b m (v:Plane)).1 v.property
    rw [H,projection_smul_normal a b h,norm_smul,normal_unit a b h,mul_one]

theorem horizontalEquiv_actual (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (v : horizontal a b m) :
    horizontalEquiv a b h m v=(show ℝ from mfderiv IP IR (projection a b) m (v:Plane)) := by
  rw [projection_mfderiv]
  rfl

theorem horizontal_lift_unique (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (c : ℝ) :
    ∃! v : Plane,v∈horizontal a b m ∧ mfderiv IP IR (projection a b) m v=c := by
  refine ⟨c • normal a b,horizontal_lift_vector a b h m c,?_⟩
  intro v hv
  obtain ⟨d,rfl⟩ := (horizontal_vector_iff a b m v).1 hv.1
  have H := hv.2
  rw [projection_mfderiv] at H
  change projection a b (d • normal a b)=c at H
  rw [projection_smul_normal a b h] at H
  rw [H]

theorem submersion_length_nonincreasing (a b : ℝ) (h : a^2+b^2=1) (m v : Plane) :
    ‖(show ℝ from mfderiv IP IR (projection a b) m v)‖ ≤ ‖v‖ := by
  rw [projection_mfderiv]
  change ‖projection a b v‖≤‖v‖
  rw [projection,innerSL_apply_apply,Real.norm_eq_abs]
  simpa only [normal_unit a b h,one_mul] using abs_real_inner_le_norm (normal a b) v

/-- The actual fiber and its genuine orthogonal projection of a point m. -/
def fiber (a b s : ℝ) : Set Plane := {q | projection a b q=s}
def delta (a b : ℝ) (m : Plane) (s : ℝ) : ℝ := s-projection a b m

def nearest (a b : ℝ) (m : Plane) (s : ℝ) : Plane := m+delta a b m s • normal a b

theorem nearest_in_fiber (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ) : nearest a b m s∈fiber a b s := by
  change projection a b (m+delta a b m s • normal a b)=s
  rw [map_add,projection_smul_normal a b h,delta]
  ring

theorem all_fiber_points (a b : ℝ) (h : a^2+b^2=1) (m q : Plane) (s : ℝ) :
    q∈fiber a b s ↔ ∃ w : Plane,inner ℝ (normal a b) w=0 ∧ q=nearest a b m s+w := by
  constructor
  · intro hq
    have hq' : projection a b q=s := hq
    have hn := nearest_in_fiber a b h m s
    change projection a b (nearest a b m s)=s at hn
    refine ⟨q-nearest a b m s,?_,by abel⟩
    change projection a b (q-nearest a b m s)=0
    rw [map_sub,hq',hn,sub_self]
  · rintro ⟨w,hw,rfl⟩
    have hn := nearest_in_fiber a b h m s
    change projection a b (nearest a b m s)=s at hn
    change projection a b w=0 at hw
    change projection a b (nearest a b m s+w)=s
    rw [map_add,hn,hw,add_zero]

theorem fiber_squared_distance (a b : ℝ) (h : a^2+b^2=1) (m w : Plane) (s : ℝ)
    (hw : inner ℝ (normal a b) w=0) :
    dist m (nearest a b m s+w)^2=(delta a b m s)^2+‖w‖^2 := by
  rw [dist_comm m,dist_eq_norm,nearest]
  have H : (m + delta a b m s • normal a b + w - m) = delta a b m s • normal a b+w := by abel
  rw [H,norm_add_sq_real,real_inner_smul_left,hw,mul_zero,mul_zero,add_zero,norm_smul,
    normal_unit a b h,mul_one,Real.norm_eq_abs,sq_abs]

theorem nearest_distance (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ) :
    dist m (nearest a b m s)=|delta a b m s| := by
  rw [dist_comm m,dist_eq_norm,nearest,add_sub_cancel_left,norm_smul,normal_unit a b h,mul_one,Real.norm_eq_abs]

theorem fiber_distance_ge (a b : ℝ) (h : a^2+b^2=1) (m q : Plane) (s : ℝ)
    (hq : q∈fiber a b s) : |delta a b m s|≤dist m q := by
  obtain ⟨w,hw,rfl⟩ := (all_fiber_points a b h m q s).1 hq
  have H := fiber_squared_distance a b h m w s hw
  apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).1
  rw [sq_abs,H]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem fiber_distance_strict (a b : ℝ) (h : a^2+b^2=1) (m q : Plane) (s : ℝ)
    (hq : q∈fiber a b s) (hn : q≠nearest a b m s) : |delta a b m s|<dist m q := by
  obtain ⟨w,hw,Hq⟩ := (all_fiber_points a b h m q s).1 hq
  have hw0 : w≠0 := by
    intro H
    apply hn
    simpa [H] using Hq
  rw [Hq]
  apply (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).1
  rw [sq_abs,fiber_squared_distance a b h m w s hw]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr hw0))

theorem true_fiber_infDist (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ) :
    Metric.infDist m (fiber a b s)=|delta a b m s| := by
  have hn := nearest_in_fiber a b h m s
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hn).trans_eq (nearest_distance a b h m s)
  · exact (Metric.le_infDist ⟨nearest a b m s,hn⟩).2 (fun q hq => fiber_distance_ge a b h m q s hq)

theorem unique_nearest_fiber (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ) :
    ∃! q : Plane,q∈fiber a b s ∧ dist m q=Metric.infDist m (fiber a b s) := by
  refine ⟨nearest a b m s,⟨nearest_in_fiber a b h m s,by rw [nearest_distance a b h m s,true_fiber_infDist a b h m s]⟩,?_⟩
  intro q hq
  by_contra hn
  have H := fiber_distance_strict a b h m q s hq.1 hn
  rw [hq.2,true_fiber_infDist a b h m s] at H
  exact (lt_irrefl _ H)

/-- Existence of a different actual fiber point, even if m itself lies
in the fiber. The quarter-turned unit normal gives a nonzero displacement. -/
theorem nonoptimal_fiber_point (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ) :
    ∃ q∈fiber a b s,Metric.infDist m (fiber a b s)<dist m q := by
  let n : UnitNormal := ⟨normal a b,by rw [Metric.mem_sphere,dist_zero_right,normal_unit a b h]⟩
  let w := quarterTurn (n:Plane)
  have hw : inner ℝ (normal a b) w=0 := inner_q_tangent n
  have hw0 : w≠0 := by
    intro H
    have Hn := MathLibrary.DifferentialGeometry.WarpedCylinderDistance.quarterTurn_norm
      (⟨normal a b,by simpa [normal,planePoint,planeSingle] using h⟩ : MathLibrary.DifferentialGeometry.CircleMetrics.RadiusCircle 1)
    change ‖w‖=1 at Hn
    rw [H,norm_zero] at Hn
    norm_num at Hn
  let q := nearest a b m s+w
  have hq : q∈fiber a b s := (all_fiber_points a b h m q s).2 ⟨w,hw,rfl⟩
  refine ⟨q,hq,?_⟩
  rw [true_fiber_infDist a b h m s]
  apply fiber_distance_strict a b h m q s hq
  intro H
  apply hw0
  change nearest a b m s+w=nearest a b m s at H
  exact add_left_cancel (H.trans (add_zero _).symm)

/-- Actual straight horizontal lift of the bottom segment. -/
def liftPath (a b : ℝ) (m : Plane) (s t : ℝ) : Plane := m+t • (delta a b m s • normal a b)

theorem lift_endpoints (a b : ℝ) (m : Plane) (s : ℝ) :
    liftPath a b m s 0=m ∧ liftPath a b m s 1=nearest a b m s := by
  simp [liftPath,nearest]

theorem lift_smooth (a b : ℝ) (m : Plane) (s : ℝ) : ContDiff ℝ ∞ (liftPath a b m s) := by
  unfold liftPath
  fun_prop

theorem lift_derivative (a b : ℝ) (m : Plane) (s t : ℝ) :
    HasDerivAt (liftPath a b m s) (delta a b m s • normal a b) t := by
  change HasDerivAt (fun t : ℝ => m+t • (delta a b m s • normal a b)) (delta a b m s • normal a b) t
  simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (delta a b m s • normal a b)).const_add m

theorem lift_mfderiv (a b : ℝ) (m : Plane) (s t : ℝ) :
    (mfderiv IR IP (liftPath a b m s) t (1:ℝ) : Plane)=delta a b m s • normal a b := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (liftPath a b m s) t) (1:ℝ)=delta a b m s • normal a b
  rw [fderiv_apply_one_eq_deriv,(lift_derivative a b m s t).deriv]

theorem lift_is_horizontal (a b : ℝ) (m : Plane) (s t : ℝ) :
    (mfderiv IR IP (liftPath a b m s) t (1:ℝ) : Plane)∈horizontal a b (liftPath a b m s t) := by
  rw [lift_mfderiv]
  exact (horizontal_vector_iff a b _ _).2 ⟨delta a b m s,rfl⟩

theorem lift_projects (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s t : ℝ) :
    projection a b (liftPath a b m s t)=(1-t)*projection a b m+t*s := by
  unfold liftPath
  rw [map_add,map_smul,projection_smul_normal a b h,smul_eq_mul,delta]
  ring

theorem lift_speed (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s t : ℝ) :
    ‖deriv (liftPath a b m s) t‖=|delta a b m s| := by
  rw [(lift_derivative a b m s t).deriv,norm_smul,normal_unit a b h,mul_one,Real.norm_eq_abs]

theorem lift_arclength (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ) :
    (∫ t in (0:ℝ)..1,‖deriv (liftPath a b m s) t‖)=Metric.infDist m (fiber a b s) := by
  simp only [lift_speed a b h m s,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul,true_fiber_infDist a b h m s]

theorem lift_closed_arclength (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ) :
    (∫ t in Icc (0:ℝ) 1,‖derivWithin (liftPath a b m s) (Icc 0 1) t‖)=Metric.infDist m (fiber a b s) := by
  have H : (∫ t in Icc (0:ℝ) 1,‖derivWithin (liftPath a b m s) (Icc 0 1) t‖)=
      ∫ t in Icc (0:ℝ) 1,‖deriv (liftPath a b m s) t‖ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have Hd : HasDerivWithinAt (liftPath a b m s) (delta a b m s • normal a b) (Icc (0:ℝ) 1) t :=
      (lift_derivative a b m s t).hasDerivWithinAt
    change ‖derivWithin (liftPath a b m s) (Icc (0:ℝ) 1) t‖=‖deriv (liftPath a b m s) t‖
    rw [Hd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) t ht), (lift_derivative a b m s t).deriv]
  rw [H,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),lift_arclength a b h m s]

/-- A genuine C¹ competing path has length at least its true Euclidean
endpoint distance, using a one-sided derivative on the closed interval. -/
theorem closed_path_lower (γ : ℝ→Plane) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) :
    dist (γ 0) (γ 1)≤∫ t in Icc (0:ℝ) 1,‖derivWithin γ (Icc 0 1) t‖ := by
  rw [dist_comm,dist_eq_norm,←integral_derivWithin_closed (by norm_num : (0:ℝ)<1) hγ]
  exact norm_integral_le_integral_norm _

theorem every_competing_path_lower (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ)
    (γ : ℝ→Plane) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (h0 : γ 0=m) (h1 : γ 1∈fiber a b s) :
    Metric.infDist m (fiber a b s)≤∫ t in Icc (0:ℝ) 1,‖derivWithin γ (Icc 0 1) t‖ := by
  have H := closed_path_lower γ hγ
  rw [h0] at H
  rw [true_fiber_infDist a b h m s]
  exact (fiber_distance_ge a b h m (γ 1) s h1).trans H

/-- Math Workspace anchor: h-10c6321196866f3b
For all unit normals (a,b), genuine Euclidean Riemannian submersion,
unique nearest fiber point, actual horizontal lift, and strict penalty for
choosing any other point of the same fiber. -/
theorem exercise_22_4 (a b : ℝ) (h : a^2+b^2=1) (m : Plane) (s : ℝ) :
    Function.Surjective (projection a b) ∧ ContMDiff IP IR ∞ (projection a b) ∧
    (∀ x : Plane,Function.Surjective (mfderiv IP IR (projection a b) x)) ∧
    (∀ x v : Plane,v∈horizontal a b x→‖(show ℝ from mfderiv IP IR (projection a b) x v)‖=‖v‖) ∧
    nearest a b m s∈fiber a b s ∧ dist m (nearest a b m s)=Metric.infDist m (fiber a b s) ∧
    Metric.infDist m (fiber a b s)=|s-projection a b m| ∧
    (∀ q∈fiber a b s,q≠nearest a b m s→Metric.infDist m (fiber a b s)<dist m q) ∧
    liftPath a b m s 0=m ∧ liftPath a b m s 1=nearest a b m s ∧
    (∀ t,(mfderiv IR IP (liftPath a b m s) t (1:ℝ) : Plane)∈horizontal a b (liftPath a b m s t)) ∧
    (∀ t,projection a b (liftPath a b m s t)=(1-t)*projection a b m+t*s) ∧
    (∫ t in (0:ℝ)..1,‖deriv (liftPath a b m s) t‖)=Metric.infDist m (fiber a b s) := by
  refine ⟨projection_surjective a b h,projection_smooth a b,projection_differential_surj a b h,
    horizontal_norm_isometry a b h,nearest_in_fiber a b h m s,?_,true_fiber_infDist a b h m s,?_,
    (lift_endpoints a b m s).1,(lift_endpoints a b m s).2,lift_is_horizontal a b m s,
    lift_projects a b h m s,lift_arclength a b h m s⟩
  · rw [nearest_distance a b h m s,true_fiber_infDist a b h m s]
  · intro q hq hne
    rw [true_fiber_infDist a b h m s]
    exact fiber_distance_strict a b h m q s hq hne

end
end MathLibrary.DifferentialGeometry.PlaneSubmersion

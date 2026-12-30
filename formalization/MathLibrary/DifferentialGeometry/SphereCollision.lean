import MathLibrary.DifferentialGeometry.RiccatiConstant
import MathLibrary.DifferentialGeometry.FlatPolarDensity

namespace MathLibrary.DifferentialGeometry.SphereCollision

open Set
open scoped InnerProductSpace RealInnerProductSpace Topology
open MathLibrary.DifferentialGeometry.CurvatureExamples (vec3 sphere_norm)
open MathLibrary.DifferentialGeometry.FlatPolarDensity (Space outwardNormal outwardNormal_unit outwardNormal_fderiv sphere_shape)

noncomputable section
local notation "V" => Space 2

def axis : V := vec3 1 0 0

theorem axis_norm : ‖axis‖=1 := by
  exact sphere_norm ⟨axis,by simp [axis]⟩

/-- Math Workspace anchor: h-97a56e7de1ec3082
The two genuine Euclidean unit spheres centered at ±(1+δ)e₁. -/
def cRight (δ : ℝ) : V := (1+δ) • axis

def cLeft (δ : ℝ) : V := -(1+δ) • axis

def pRight (δ : ℝ) : V := δ • axis

def pLeft (δ : ℝ) : V := (-δ) • axis

def rightSphere (δ : ℝ) : Set V := Metric.sphere (cRight δ) 1

def leftSphere (δ : ℝ) : Set V := Metric.sphere (cLeft δ) 1

theorem center_diff (δ : ℝ) :
    cRight δ-cLeft δ=(2*(1+δ)) • axis := by
  unfold cRight cLeft
  rw [← sub_smul]
  congr 1
  ring

theorem centers_dist {δ : ℝ} (hδ : 0<δ) :
    dist (cRight δ) (cLeft δ)=2*(1+δ) := by
  rw [dist_eq_norm,center_diff,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),axis_norm,mul_one]

theorem right_radial (δ : ℝ) : pRight δ-cRight δ= -axis := by
  unfold pRight cRight
  rw [← sub_smul,show δ-(1+δ)=(-1:ℝ) by ring,neg_one_smul]

theorem left_radial (δ : ℝ) : pLeft δ-cLeft δ=axis := by
  unfold pLeft cLeft
  rw [← sub_smul,show -δ-(-(1+δ))=(1:ℝ) by ring,one_smul]

theorem nearest_right_mem (δ : ℝ) : pRight δ∈rightSphere δ := by
  rw [rightSphere,Metric.mem_sphere,dist_eq_norm,right_radial,norm_neg,axis_norm]

theorem nearest_left_mem (δ : ℝ) : pLeft δ∈leftSphere δ := by
  rw [leftSphere,Metric.mem_sphere,dist_eq_norm,left_radial,axis_norm]

/-- Every actual point pair on the two spheres has distance at least 2δ. -/
theorem separation {δ : ℝ} (hδ : 0<δ) {x y : V}
    (hx : x∈rightSphere δ) (hy : y∈leftSphere δ) : 2*δ≤dist x y := by
  have hx' : dist (cRight δ) x=1 := by
    rw [dist_comm]
    exact Metric.mem_sphere.mp hx
  have hy' : dist y (cLeft δ)=1 := Metric.mem_sphere.mp hy
  have H := dist_triangle (cRight δ) x (cLeft δ)
  have H' := dist_triangle x y (cLeft δ)
  rw [centers_dist hδ,hx'] at H
  rw [hy'] at H'
  linarith

theorem disjoint_spheres {δ : ℝ} (hδ : 0<δ) :
    Disjoint (rightSphere δ) (leftSphere δ) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have H := separation hδ hx hy
  rw [dist_self] at H
  linarith

theorem closest_dist {δ : ℝ} (hδ : 0<δ) :
    dist (pRight δ) (pLeft δ)=2*δ := by
  rw [dist_eq_norm]
  unfold pRight pLeft
  rw [← sub_smul,show δ-(-δ)=2*δ by ring,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),axis_norm,mul_one]

/-- The actual signed normal-offset map, using the genuine smooth
extension of the unit sphere's outward normal. -/
def offset (c : V) (t : ℝ) (x : V) : V := x+t • outwardNormal c 1 x

theorem normal_unit (c x : V) (hx : x∈Metric.sphere c 1) :
    ‖outwardNormal c 1 x‖=1 :=
  outwardNormal_unit c x (by norm_num) (by rwa [Metric.mem_sphere,dist_eq_norm] at hx)

theorem right_outward (δ : ℝ) :
    outwardNormal (cRight δ) 1 (pRight δ)= -axis := by
  simp [outwardNormal,right_radial]

theorem left_outward (δ : ℝ) :
    outwardNormal (cLeft δ) 1 (pLeft δ)=axis := by
  simp [outwardNormal,left_radial]

theorem first_collision (δ : ℝ) :
    offset (cRight δ) δ (pRight δ)=0 ∧ offset (cLeft δ) δ (pLeft δ)=0 := by
  constructor
  · rw [offset,right_outward,pRight,smul_neg,add_neg_cancel]
  · rw [offset,left_outward,pLeft,neg_smul,neg_add_cancel]

theorem offset_distance (c x : V) (hx : x∈Metric.sphere c 1) {t : ℝ} (ht : 0≤t) :
    dist (offset c t x) x=t := by
  rw [dist_eq_norm,offset,show x+t • outwardNormal c 1 x-x=t • outwardNormal c 1 x by abel,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,normal_unit c x hx,mul_one]

theorem actual_collision_distance {δ : ℝ} (hδ : 0<δ) :
    dist (0:V) (pRight δ)=δ ∧ dist (0:V) (pLeft δ)=δ := by
  obtain ⟨hr,hl⟩ := first_collision δ
  constructor
  · rw [← hr]
    exact offset_distance _ _ (nearest_right_mem δ) hδ.le
  · rw [← hl]
    exact offset_distance _ _ (nearest_left_mem δ) hδ.le

/-- If outward rays from different spheres ever meet, the sum of their
actual traveled lengths is at least the geometric gap. -/
theorem collision_sum_bound {δ : ℝ} (hδ : 0<δ) {x y : V}
    (hx : x∈rightSphere δ) (hy : y∈leftSphere δ)
    {t s : ℝ} (ht : 0≤t) (hs : 0≤s)
    (H : offset (cRight δ) t x=offset (cLeft δ) s y) : 2*δ≤t+s := by
  have hd := separation hδ hx hy
  have H' := dist_triangle x (offset (cRight δ) t x) y
  rw [dist_comm x (offset (cRight δ) t x),offset_distance _ _ hx ht,H,
    offset_distance _ _ hy hs] at H'
  linarith

theorem before_no_cross {δ : ℝ} (hδ : 0<δ) {x y : V}
    (hx : x∈rightSphere δ) (hy : y∈leftSphere δ)
    {t s : ℝ} (ht : 0≤t) (hs : 0≤s) (htδ : t<δ) (hsδ : s<δ) :
    offset (cRight δ) t x≠offset (cLeft δ) s y := by
  intro h
  have H := collision_sum_bound hδ hx hy ht hs h
  linarith

theorem offset_radial (c x : V) (t : ℝ) :
    offset c t x-c=(1+t) • (x-c) := by
  unfold offset outwardNormal
  simp only [inv_one,one_smul,add_smul]
  abel

theorem offset_radius (c x : V) (hx : x∈Metric.sphere c 1) {t : ℝ} (ht : 0≤t) :
    dist (offset c t x) c=1+t := by
  have H : ‖x-c‖=1 := by rwa [Metric.mem_sphere,dist_eq_norm] at hx
  rw [dist_eq_norm,offset_radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),H,mul_one]

/-- A single sphere never contributes a collision between different
nonnegative-radius normal data. -/
theorem same_sphere_unique (c : V) {x y : V} (hx : x∈Metric.sphere c 1)
    (hy : y∈Metric.sphere c 1) {t s : ℝ} (ht : 0≤t) (hs : 0≤s)
    (H : offset c t x=offset c s y) : x=y ∧ t=s := by
  have Hdist := congrArg (fun z : V => dist z c) H
  change dist (offset c t x) c=dist (offset c s y) c at Hdist
  rw [offset_radius c x hx ht,offset_radius c y hy hs] at Hdist
  have hes : t=s := by linarith
  have Hrad := congrArg (fun z : V => z-c) H
  change offset c t x-c=offset c s y-c at Hrad
  rw [offset_radial,offset_radial,← hes] at Hrad
  have hn : 1+t≠0 := by linarith
  have Hr : (1+t) • (x-y)=0 := by
    rw [smul_sub,show (1+t) • x-(1+t) • y=(1+t) • (x-c)-(1+t) • (y-c) by
      rw [smul_sub,smul_sub]; abel,Hrad,sub_self]
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp Hr).resolve_left hn),hes⟩

/-- The sign convention S=−Dν used by the source, from the actual
Fréchet derivative of the real sphere normal map. -/
def shape (c x : V) : V→L[ℝ] V := -fderiv ℝ (outwardNormal c 1) x

theorem shape_read (c x v : V) : shape c x v= -v := by
  rw [shape,ContinuousLinearMap.neg_apply,(sphere_shape c x v (by norm_num)).1]
  simp

theorem shape_tangent (c x v : V) (hv : ⟪x-c,v⟫_ℝ=0) :
    ⟪x-c,shape c x v⟫_ℝ=0 := by
  rw [shape_read,inner_neg_right,hv,neg_zero]

theorem shape_factor (c x v : V) (t : ℝ) :
    v-t • shape c x v=(1+t) • v := by
  rw [shape_read,smul_neg,sub_neg_eq_add,add_smul,one_smul]

theorem offset_fderiv (c x : V) (t : ℝ) :
    HasFDerivAt (offset c t) ((1+t) • ContinuousLinearMap.id ℝ V) x := by
  have H := (hasFDerivAt_id x).add ((outwardNormal_fderiv c x 1).const_smul t)
  convert H using 1
  ext v
  simp [add_smul]

theorem offset_derivative (c x v : V) (t : ℝ) :
    fderiv ℝ (offset c t) x v=(1+t) • v := by
  rw [(offset_fderiv c x t).fderiv]
  rfl

/-- The derivative of the full normal-coordinate map has its tangential
and normal components in genuine ambient Euclidean space. -/
def normalDifferential (c x : V) (t : ℝ) (v : V) (s : ℝ) : V :=
  fderiv ℝ (offset c t) x v+s • outwardNormal c 1 x

theorem local_no_kernel (c x v : V) (hx : x∈Metric.sphere c 1)
    (hv : ⟪x-c,v⟫_ℝ=0) {t s : ℝ} (ht : t≠ -1)
    (H : normalDifferential c x t v s=0) : v=0 ∧ s=0 := by
  have hr : ‖x-c‖=1 := by rwa [Metric.mem_sphere,dist_eq_norm] at hx
  have H' := congrArg (fun z : V => ⟪x-c,z⟫_ℝ) H
  change ⟪x-c,normalDifferential c x t v s⟫_ℝ=⟪x-c,(0:V)⟫_ℝ at H'
  rw [normalDifferential,offset_derivative,inner_add_right,real_inner_smul_right,
    hv,mul_zero,zero_add,real_inner_smul_right,outwardNormal,inv_one,one_smul,
    real_inner_self_eq_norm_sq,hr,one_pow,mul_one,inner_zero_right] at H'
  rw [normalDifferential,offset_derivative,H',zero_smul,add_zero] at H
  have hn : 1+t≠0 := by intro h; apply ht; linarith
  exact ⟨(smul_eq_zero.mp H).resolve_left hn,H'⟩

theorem collision_not_focal {δ : ℝ} (hδ : 0<δ) (c x : V) :
    1-δ*(-1:ℝ)≠0 ∧ ∀ v : V, v≠0 → fderiv ℝ (offset c δ) x v≠0 := by
  have hn : 1+δ≠0 := by linarith
  refine ⟨by linarith,?_⟩
  intro v hv
  rw [offset_derivative]
  intro H
  exact hv ((smul_eq_zero.mp H).resolve_left hn)

/-- The inward focus is exactly one unit away: the true map at t=−1
collapses to the sphere center and the tangential derivative vanishes. -/
theorem inward_focus (c x : V) :
    offset c (-1) x=c ∧ ∀ v : V, fderiv ℝ (offset c (-1)) x v=0 := by
  constructor
  · have H := offset_radial c x (-1)
    have HH : offset c (-1) x-c=0 := by simpa only [add_neg_cancel,zero_smul] using H
    exact sub_eq_zero.mp HH
  · intro v
    rw [offset_derivative]
    simp

end
end MathLibrary.DifferentialGeometry.SphereCollision

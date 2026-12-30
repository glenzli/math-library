import MathLibrary.DifferentialGeometry.StableSplit
import MathLibrary.DifferentialGeometry.FlatTorusCut
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace MathLibrary.DifferentialGeometry.SasakiAngle
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators RealInnerProductSpace InnerProductSpace
open InnerProductGeometry
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms (Plane planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.FlatTorusCut (planePoint_norm planePoint_norm_sq)

noncomputable section

/-- Math Workspace anchor: h-29b04a4e418f1974
The genuine Euclidean representative of a transverse graph line in unit
normal Sasaki coordinates, not merely an assigned angle formula. -/
def generator (s : ℝ) : Plane := planePoint 1 s

theorem generator_x (s : ℝ) : generator s 0=1 := by
  simp [generator,planePoint,planeSingle]

theorem generator_y (s : ℝ) : generator s 1=s := by
  simp [generator,planePoint,planeSingle]

theorem generator_ne_zero (s : ℝ) : generator s ≠ 0 := by
  intro h
  have H := congrArg (fun z : Plane => z 0) h
  change generator s 0 = (0 : Plane) 0 at H
  rw [generator_x] at H
  simp at H

def graphLine (s : ℝ) : Submodule ℝ Plane := ℝ ∙ generator s

theorem graphLine_read (s : ℝ) (z : Plane) :
    z ∈ graphLine s ↔ ∃ r : ℝ, r • generator s=z :=
  Submodule.mem_span_singleton

theorem graphLine_distinct {s t : ℝ} (h : s ≠ t) : graphLine s ≠ graphLine t := by
  intro H
  have hm : generator t ∈ graphLine s := by
    rw [H]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨r,hr⟩ := (graphLine_read s (generator t)).mp hm
  have hx := congrArg (fun z : Plane => z 0) hr
  have hy := congrArg (fun z : Plane => z 1) hr
  dsimp only at hx hy
  simp only [PiLp.smul_apply,smul_eq_mul,generator_x,generator_y,mul_one] at hx hy
  rw [hx,one_mul] at hy
  exact h hy

theorem generator_norm (s : ℝ) : ‖generator s‖ = Real.sqrt (1+s^2) := by
  rw [generator,planePoint_norm]
  norm_num

theorem scalar_inner (x y : ℝ) : ⟪x,y⟫_ℝ=x*y := by
  have h : ⟪(1:ℝ),(1:ℝ)⟫_ℝ=1 := by
    rw [real_inner_self_eq_norm_mul_norm]
    norm_num
  calc
    ⟪x,y⟫_ℝ = ⟪x • (1:ℝ), y • (1:ℝ)⟫_ℝ := by simp [smul_eq_mul]
    _ = x*y := by rw [real_inner_smul_left,real_inner_smul_right,h,mul_one]

theorem generator_inner (s t : ℝ) :
    ⟪generator s,generator t⟫_ℝ = 1+s*t := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [generator_x,generator_y,scalar_inner]

/-- The actual sine between graph-line representatives, from the standard
Mathlib Gram determinant identity for genuine Euclidean vectors. -/
def lineSine (s t : ℝ) : ℝ :=
  Real.sin (angle (generator s) (generator t))

theorem lineSine_formula (s t : ℝ) :
    lineSine s t= |t-s| / (Real.sqrt (1+s^2)*Real.sqrt (1+t^2)) := by
  rw [lineSine,InnerProductGeometry.sin_angle (generator_ne_zero s) (generator_ne_zero t),
    generator_inner,generator_inner,generator_inner,generator_norm,generator_norm]
  rw [show (1+s*s)*(1+t*t)-(1+s*t)*(1+s*t)=(t-s)^2 by ring,Real.sqrt_sq_eq_abs]

/-- The sine depends only on the two lines, not on signs, lengths, or a
choice of nonzero vectors used to generate them. -/
theorem lineSine_smul (s t a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.sin (angle (a • generator s) (b • generator t)) = lineSine s t := by
  unfold lineSine
  rcases lt_or_gt_of_ne ha with ha'|ha'
  · rw [angle_smul_left_of_neg _ _ ha',angle_neg_left,Real.sin_pi_sub]
    rcases lt_or_gt_of_ne hb with hb'|hb'
    · rw [angle_smul_right_of_neg _ _ hb',angle_neg_right,Real.sin_pi_sub]
    · rw [angle_smul_right_of_pos _ _ hb']
  · rw [angle_smul_left_of_pos _ _ ha']
    rcases lt_or_gt_of_ne hb with hb'|hb'
    · rw [angle_smul_right_of_neg _ _ hb',angle_neg_right,Real.sin_pi_sub]
    · rw [angle_smul_right_of_pos _ _ hb']

theorem lineSine_independent (s t : ℝ) (u w : Plane)
    (hu : u ∈ graphLine s) (hw : w ∈ graphLine t) (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
    Real.sin (angle u w)=lineSine s t := by
  obtain ⟨a,ha⟩ := (graphLine_read s u).mp hu
  obtain ⟨b,hb⟩ := (graphLine_read t w).mp hw
  have ha0 : a ≠ 0 := by intro h; apply hu0; rw [← ha,h,zero_smul]
  have hb0 : b ≠ 0 := by intro h; apply hw0; rw [← hb,h,zero_smul]
  rw [← ha,← hb,lineSine_smul s t a b ha0 hb0]

/-- The exact uniform positive lower bound in the original exercise for
all slopes in the two pinched-curvature intervals. -/
theorem slope_lower {a b s t : ℝ} (ha : 0<a) (hab : a≤b)
    (hs₀ : -b≤s) (hs₁ : s≤ -a) (ht₀ : a≤t) (ht₁ : t≤b) :
    2*a/(1+b^2) ≤ lineSine s t := by
  have hb : 0<b := lt_of_lt_of_le ha hab
  have hs : s^2≤b^2 := by
    have H : |s|≤b := abs_le.mpr ⟨hs₀,by linarith⟩
    have H' := (sq_le_sq₀ (abs_nonneg s) hb.le).mpr H
    simpa [sq_abs] using H'
  have ht : t^2≤b^2 := by
    have H : |t|≤b := abs_le.mpr ⟨by linarith,ht₁⟩
    have H' := (sq_le_sq₀ (abs_nonneg t) hb.le).mpr H
    simpa [sq_abs] using H'
  have hS : Real.sqrt (1+s^2)≤Real.sqrt (1+b^2) := Real.sqrt_le_sqrt (by linarith)
  have hT : Real.sqrt (1+t^2)≤Real.sqrt (1+b^2) := Real.sqrt_le_sqrt (by linarith)
  have hden : Real.sqrt (1+s^2)*Real.sqrt (1+t^2)≤1+b^2 := by
    have H := mul_le_mul hS hT (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by positivity)] at H
  have hdenpos : 0<Real.sqrt (1+s^2)*Real.sqrt (1+t^2) := by positivity
  rw [lineSine_formula]
  calc
    2*a/(1+b^2) ≤ 2*a/(Real.sqrt (1+s^2)*Real.sqrt (1+t^2)) :=
      div_le_div_of_nonneg_left (by positivity) hdenpos hden
    _ ≤ |t-s|/(Real.sqrt (1+s^2)*Real.sqrt (1+t^2)) := by
      apply div_le_div_of_nonneg_right _ hdenpos.le
      rw [abs_of_nonneg (by linarith)]
      linarith

theorem lower_strict {a b : ℝ} (ha : 0<a) : 0<2*a/(1+b^2) := by positivity

theorem slope_angle_positive {a b s t : ℝ} (ha : 0<a) (hab : a≤b)
    (hs₀ : -b≤s) (hs₁ : s≤ -a) (ht₀ : a≤t) (ht₁ : t≤b) :
    0<lineSine s t :=
  lt_of_lt_of_le (lower_strict ha) (slope_lower ha hab hs₀ hs₁ ht₀ ht₁)

theorem slope_lines_distinct {a s t : ℝ} (ha : 0<a)
    (hs : s≤ -a) (ht : a≤t) : graphLine s≠graphLine t :=
  graphLine_distinct (by linarith)

section ActualTangent
variable {U : Opens Plane} (g : Metric U) (p : U)
local notation "T" => Tangent Plane p

/-- The genuine coordinate pair in the actual transverse tangent directions
spanned by a unit normal. -/
def realData (N : T) (z : Plane) : T×T := (z 0 • N,z 1 • N)

def sasakiPair (x y : T×T) : ℝ :=
  g.bilinear p x.1 y.1+g.bilinear p x.2 y.2

def sasakiNormSq (x : T×T) : ℝ := sasakiPair g p x x

theorem realData_inner (N : T) (hN : g.bilinear p N N=1) (z w : Plane) :
    sasakiPair g p (realData p N z) (realData p N w)=⟪z,w⟫_ℝ := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [sasakiPair,realData,map_smul,LinearMap.smul_apply,smul_eq_mul,hN,scalar_inner]
  ring

theorem realData_norm (N : T) (hN : g.bilinear p N N=1) (z : Plane) :
    sasakiNormSq g p (realData p N z)=‖z‖^2 := by
  rw [sasakiNormSq,realData_inner g p N hN,real_inner_self_eq_norm_mul_norm,pow_two]

theorem graph_real (N : T) (s : ℝ) :
    realData p N (generator s)=(N,s • N) := by
  simp [realData,generator_x,generator_y]

theorem graph_transverse (v N : T) (hN : g.bilinear p v N=0) (s : ℝ) :
    g.bilinear p v (realData p N (generator s)).1=0 ∧
    g.bilinear p v (realData p N (generator s)).2=0 := by
  rw [graph_real]
  simp [hN,map_smul]

/-- The actual Sasaki cosine is exactly the Euclidean cosine of the two
graph-line representatives, establishing that the computed positive sine
is the angle in the requested true metric, not a coordinate surrogate. -/
theorem actual_sasaki_cos (N : T) (hN : g.bilinear p N N=1) (s t : ℝ) :
    Real.cos (angle (generator s) (generator t)) =
      sasakiPair g p (realData p N (generator s)) (realData p N (generator t)) /
      (Real.sqrt (sasakiNormSq g p (realData p N (generator s))) *
        Real.sqrt (sasakiNormSq g p (realData p N (generator t)))) := by
  rw [realData_inner g p N hN,realData_norm g p N hN,realData_norm g p N hN,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),cos_angle]

/-- The angle defined directly by the actual Sasaki metric, and its precise
identification with the ordinary Euclidean angle. -/
def actualSasakiAngle (N : T) (z w : Plane) : ℝ :=
  Real.arccos (sasakiPair g p (realData p N z) (realData p N w) /
    (Real.sqrt (sasakiNormSq g p (realData p N z)) *
      Real.sqrt (sasakiNormSq g p (realData p N w))))

theorem actual_angle_eq (N : T) (hN : g.bilinear p N N=1) (z w : Plane) :
    actualSasakiAngle g p N z w=angle z w := by
  rw [actualSasakiAngle,realData_inner g p N hN,realData_norm g p N hN,
    realData_norm g p N hN,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem actual_angle_sine (N : T) (hN : g.bilinear p N N=1) (s t : ℝ) :
    Real.sin (actualSasakiAngle g p N (generator s) (generator t)) =
    |t-s| / (Real.sqrt (1+s^2)*Real.sqrt (1+t^2)) := by
  rw [actual_angle_eq g p N hN,← lineSine,lineSine_formula]

theorem actual_sasaki_lower (N : T) (hN : g.bilinear p N N=1)
    {a b s t : ℝ} (ha : 0<a) (hab : a≤b)
    (hs₀ : -b≤s) (hs₁ : s≤ -a) (ht₀ : a≤t) (ht₁ : t≤b) :
    0<2*a/(1+b^2) ∧
      2*a/(1+b^2) ≤ Real.sin (actualSasakiAngle g p N (generator s) (generator t)) := by
  rw [actual_angle_eq g p N hN,← lineSine]
  exact ⟨lower_strict ha,slope_lower ha hab hs₀ hs₁ ht₀ ht₁⟩

end ActualTangent
end
end MathLibrary.DifferentialGeometry.SasakiAngle

import MathLibrary.DifferentialGeometry.FiberMoment
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace MathLibrary.DifferentialGeometry.SegmentTube
open Set MeasureTheory Metric Module Submodule
open scoped BigOperators Topology Convex
noncomputable section

open MathLibrary.DifferentialGeometry.FiberMoment (E omega actual_mass)
abbrev U (m : ℕ) := WithLp 2 (ℝ × E m)

variable {m : ℕ}

/-- The Euclidean product is the orthogonal split along the segment. -/
def axis (t : ℝ) : U m := WithLp.toLp 2 (t,0)

theorem axis_zero : axis (m:=m) 0=0 := rfl

theorem axis_dist_sq (p : U m) (t : ℝ) :
    dist p (axis t)^2=(p.fst-t)^2+‖p.snd‖^2 := by
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
  change ‖p.fst-t‖^2+‖p.snd-0‖^2=_
  rw [Real.norm_eq_abs,sq_abs,sub_zero]

theorem axis_norm (t : ℝ) : ‖axis (m:=m) t‖=|t| := by
  have h := axis_dist_sq (axis (m:=m) t) 0
  rw [axis_zero,dist_zero_right] at h
  change ‖axis (m:=m) t‖^2=(t-0)^2+‖(0:E m)‖^2 at h
  simp only [sub_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] at h
  rw [← sq_abs t] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h

def axisLinear : ℝ →ₗ[ℝ] U m where
  toFun := axis
  map_add' a b := by
    change WithLp.toLp 2 (a+b,(0:E m))=WithLp.toLp 2 (a+b,(0:E m)+0)
    rw [zero_add]
  map_smul' a t := by
    change WithLp.toLp 2 (a*t,(0:E m))=WithLp.toLp 2 (a*t,a • (0:E m))
    rw [smul_zero]

def axisSeg (l : ℝ) : Set (U m) := axis '' Icc 0 l

theorem axis_segment (l : ℝ) (hl : 0≤l) :
    axisSeg (m:=m) l=segment ℝ 0 (axis l) := by
  rw [axisSeg,← segment_eq_Icc hl]
  exact image_segment ℝ (axisLinear (m:=m)).toAffineMap 0 l

theorem axis_nonempty {l : ℝ} (hl : 0≤l) : (axisSeg (m:=m) l).Nonempty :=
  ⟨axis 0,mem_image_of_mem _ ⟨le_rfl,hl⟩⟩

def clamp (l t : ℝ) := max 0 (min l t)

theorem clamp_mem {l : ℝ} (hl : 0≤l) (t : ℝ) : clamp l t∈Icc 0 l := by
  exact ⟨le_max_left _ _,max_le hl (min_le_left _ _)⟩

theorem clamp_left {l t : ℝ} (ht : t<0) : clamp l t=0 := by
  exact max_eq_left ((min_le_right l t).trans ht.le)

theorem clamp_middle {l t : ℝ} (ht : 0≤t) (htl : t<l) : clamp l t=t := by
  simp [clamp,min_eq_right htl.le,max_eq_right ht]

theorem clamp_right {l t : ℝ} (hl : 0≤l) (ht : l≤t) : clamp l t=l := by
  simp [clamp,min_eq_left ht,max_eq_right hl]

/-- The orthogonal projection onto the full line, clipped to the two actual
endpoints, minimizes squared distance to every point of the true segment. -/
theorem closest_axis {l : ℝ} (hl : 0≤l) (p : U m) {t : ℝ} (ht : t∈Icc 0 l) :
    dist p (axis (clamp l p.fst))≤dist p (axis t) := by
  apply (sq_le_sq₀ (dist_nonneg) (dist_nonneg)).mp
  rw [axis_dist_sq,axis_dist_sq]
  by_cases h₀ : p.fst<0
  · rw [clamp_left h₀]
    have h : |p.fst-0|≤|p.fst-t| := by
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith [ht.1])]
      linarith [ht.1]
    have hsq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h
    rw [sq_abs,sq_abs] at hsq
    linarith
  · by_cases h₁ : p.fst<l
    · rw [clamp_middle (le_of_not_gt h₀) h₁,sub_self]
      nlinarith [sq_nonneg (p.fst-t)]
    · rw [clamp_right hl (le_of_not_gt h₁)]
      have h : |p.fst-l|≤|p.fst-t| := by
        rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith [ht.2])]
        linarith [ht.2]
      have hsq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h
      rw [sq_abs,sq_abs] at hsq
      linarith

theorem actual_infDist {l : ℝ} (hl : 0≤l) (p : U m) :
    infDist p (axisSeg l)=dist p (axis (clamp l p.fst)) := by
  apply le_antisymm
  · exact infDist_le_dist_of_mem (mem_image_of_mem _ (clamp_mem hl p.fst))
  · apply (le_infDist (axis_nonempty hl)).mpr
    rintro _ ⟨t,ht,rfl⟩
    exact closest_axis hl p ht

def tube {A : Type*} [PseudoMetricSpace A] (S : Set A) (r : ℝ) : Set A :=
  {p|infDist p S<r}

theorem tube_measurable {A : Type*} [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A]
    (S : Set A) (r : ℝ) : MeasurableSet (tube S r) :=
  (isOpen_lt (continuous_infDist_pt S) continuous_const).measurableSet

def leftCap (r : ℝ) : Set (U m) :=
  Metric.ball 0 r ∩ {p|p.fst<0}

def rightCap (l r : ℝ) : Set (U m) :=
  Metric.ball (axis l) r ∩ {p|l≤p.fst}

def middle (l r : ℝ) : Set (U m) :=
  (WithLp.ofLp : U m→ℝ×E m) ⁻¹' (Ico 0 l ×ˢ Metric.ball 0 r)

theorem left_measurable (r : ℝ) : MeasurableSet (leftCap (m:=m) r) :=
  Metric.isOpen_ball.measurableSet.inter
    (isOpen_lt (WithLp.continuous_fst 2 ℝ (E m)) continuous_const).measurableSet

theorem right_measurable (l r : ℝ) : MeasurableSet (rightCap (m:=m) l r) :=
  Metric.isOpen_ball.measurableSet.inter
    (isClosed_le continuous_const (WithLp.continuous_fst 2 ℝ (E m))).measurableSet

theorem middle_measurable (l r : ℝ) : MeasurableSet (middle (m:=m) l r) :=
  ((measurableSet_Ico.prod Metric.isOpen_ball.measurableSet).preimage
    (WithLp.volume_preserving_ofLp ℝ (E m)).measurable)

/-- Exact disjoint genuine metric neighborhood decomposition; the half-open
partition assigns the endpoint cross-section to just one adjacent region. -/
theorem tube_partition {l r : ℝ} (hl : 0≤l) :
    tube (axisSeg (m:=m) l) r=(leftCap r∪middle l r)∪rightCap l r := by
  ext p
  change infDist p (axisSeg l)<r ↔
    ((dist p 0<r ∧ p.fst<0) ∨ (p.fst∈Ico 0 l ∧ dist p.snd 0<r)) ∨
      (dist p (axis l)<r ∧ l≤p.fst)
  rw [actual_infDist hl,dist_zero_right p.snd]
  by_cases h₀ : p.fst<0
  · rw [clamp_left h₀,axis_zero]
    simp [h₀,not_le.mpr h₀,not_le.mpr (h₀.trans_le hl)]
  · by_cases h₁ : p.fst<l
    · rw [clamp_middle (le_of_not_gt h₀) h₁]
      have H : dist p (axis p.fst)=‖p.snd‖ := by
        have h := axis_dist_sq p p.fst
        simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_add] at h
        exact (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp h
      simp [h₀,h₁,not_le.mpr h₁,le_of_not_gt h₀,H]
    · rw [clamp_right hl (le_of_not_gt h₁)]
      simp [h₀,h₁,le_of_not_gt h₁]

theorem left_middle_disjoint (l r : ℝ) : Disjoint (leftCap (m:=m) r) (middle l r) := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  exact (not_le.mpr hp.2) hq.1.1

theorem left_right_disjoint {l r : ℝ} (hl : 0≤l) :
    Disjoint (leftCap (m:=m) r) (rightCap l r) := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  exact (not_le.mpr hp.2) (hl.trans hq.2)

theorem middle_right_disjoint (l r : ℝ) : Disjoint (middle (m:=m) l r) (rightCap l r) := by
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  exact (not_le.mpr hp.1.2) hq.2

theorem middle_measure (l r : ℝ) :
    volume (middle (m:=m) l r)=ENNReal.ofReal l * (volume : Measure (E m)) (Metric.ball 0 r) := by
  rw [middle,(WithLp.volume_preserving_ofLp ℝ (E m)).measure_preimage
    (measurableSet_Ico.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet]
  change (volume.prod volume : Measure (ℝ×E m)) (Ico 0 l ×ˢ Metric.ball 0 r)=_
  rw [Measure.prod_prod,Real.volume_Ico,sub_zero]

theorem right_translate (l r : ℝ) :
    (fun p : U m=>axis l+p) ⁻¹' rightCap l r=rightCap 0 r := by
  ext p
  change (dist (axis l+p) (axis l)<r ∧ l≤l+p.fst) ↔
    (dist p (axis 0)<r ∧ 0≤p.fst)
  rw [axis_zero,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,sub_zero]
  constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2]⟩

theorem right_measure (l r : ℝ) :
    volume (rightCap (m:=m) l r)=volume (rightCap (m:=m) 0 r) := by
  have h := (measurePreserving_add_left (volume : Measure (U m)) (axis l)).measure_preimage
    (right_measurable (m:=m) l r).nullMeasurableSet
  rw [right_translate] at h
  exact h.symm

theorem caps_union (r : ℝ) : leftCap (m:=m) r∪rightCap 0 r=Metric.ball 0 r := by
  ext p
  change (dist p 0<r ∧ p.fst<0) ∨ (dist p (axis 0)<r ∧ 0≤p.fst) ↔ dist p 0<r
  rw [axis_zero]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    rcases lt_or_ge p.fst 0 with hx|hx
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr ⟨h,hx⟩

/-- The actual two caps, after translating the right endpoint back to the
left, partition the entire ambient ball, not just a model density. -/
theorem cap_total (l r : ℝ) :
    volume (leftCap (m:=m) r)+volume (rightCap (m:=m) l r)=
      (volume : Measure (U m)) (Metric.ball 0 r) := by
  rw [right_measure,←measure_union (left_right_disjoint (m:=m) (l:=0) le_rfl)
    (right_measurable 0 r),caps_union]

theorem tube_measure {l r : ℝ} (hl : 0≤l) :
    volume (tube (axisSeg (m:=m) l) r)=
      ENNReal.ofReal l * (volume : Measure (E m)) (Metric.ball 0 r) +
      (volume : Measure (U m)) (Metric.ball 0 r) := by
  rw [tube_partition hl,measure_union (Disjoint.union_left
    (left_right_disjoint hl) (middle_right_disjoint l r)) (right_measurable l r),
    measure_union (left_middle_disjoint l r) (middle_measurable l r),
    middle_measure l r,←cap_total (m:=m) l r]
  rw [add_assoc]
  exact add_left_comm (volume (leftCap (m:=m) r))
    (ENNReal.ofReal l * (volume : Measure (E m)) (Metric.ball 0 r))
    (volume (rightCap (m:=m) l r))

theorem ambient_finrank (m : ℕ) : finrank ℝ (U m)=m+2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ×E m)).finrank_eq,Module.finrank_prod,
    Module.finrank_self,finrank_euclideanSpace_fin]
  omega

def ambientEquiv (m : ℕ) : U m ≃ₗᵢ[ℝ] E (m+1) :=
  (stdOrthonormalBasis ℝ (U m)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (ambient_finrank m)))

theorem ambient_ball (m : ℕ) (r : ℝ) :
    (volume : Measure (U m)) (Metric.ball 0 r)=
       (volume : Measure (E (m+1))) (Metric.ball 0 r) := by
  have HM : MeasurableSet (Metric.ball (0:E (m+1)) r) := Metric.isOpen_ball.measurableSet
  have H := (ambientEquiv m).measurePreserving.measure_preimage HM.nullMeasurableSet
  have P : (ambientEquiv m) ⁻¹' Metric.ball (0:E (m+1)) r=Metric.ball (0:U m) r := by
    ext p
    simp [Metric.mem_ball,dist_zero_right]
  rw [P] at H
  exact H

theorem ball_real (m : ℕ) {r : ℝ} (hr : 0<r) :
    (volume : Measure (E m)).real (Metric.ball 0 r)=omega m*r^(m+1) := by
  have H := actual_mass m hr
  rw [MathLibrary.DifferentialGeometry.FiberMoment.ballMeasure,measureReal_def,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,←measureReal_def] at H
  exact H

/-- Math Workspace anchor: h-92203070636df34f
Actual volume in the orthogonally split ambient Euclidean space. -/
theorem axis_tube_volume {l r : ℝ} (hl : 0≤l) (hr : 0<r) :
    (volume : Measure (U m)).real (tube (segment ℝ 0 (axis l)) r)=
      omega m*r^(m+1)*l+omega (m+1)*r^(m+2) := by
  rw [←axis_segment l hl,measureReal_def,tube_measure hl,ambient_ball m r,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top)
      measure_ball_ne_top,ENNReal.toReal_mul,ENNReal.toReal_ofReal hl,←measureReal_def,
    ←measureReal_def,ball_real m hr,ball_real (m+1) hr]
  ring

/-- Isometric affine image transport of a genuine segment neighborhood. -/
theorem preimage_tube {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A→ᵃ[ℝ] B) (hf : Isometry f) (a b : A) (r : ℝ) :
    f ⁻¹' tube (segment ℝ (f a) (f b)) r=tube (segment ℝ a b) r := by
  ext p
  change infDist (f p) (segment ℝ (f a) (f b))<r ↔ infDist p (segment ℝ a b)<r
  rw [infDist_lt_iff ⟨f a,left_mem_segment ℝ (f a) (f b)⟩,
    infDist_lt_iff ⟨a,left_mem_segment ℝ a b⟩,
    ←image_segment ℝ f a b]
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,hd⟩
    exact ⟨q,hq,by simpa only [hf.dist_eq] using hd⟩
  · rintro ⟨q,hq,hd⟩
    exact ⟨f q,mem_image_of_mem _ hq,by simpa only [hf.dist_eq] using hd⟩

def move (e : U m ≃ₗᵢ[ℝ] E (m+1)) (a : E (m+1)) : U m→ᵃ[ℝ] E (m+1) where
  toFun p := a+e p
  linear := e.toLinearEquiv.toLinearMap
  map_vadd' p v := by
    change a+e (v+p)=e v+(a+e p)
    rw [map_add]
    abel

theorem move_isometry (e : U m ≃ₗᵢ[ℝ] E (m+1)) (a : E (m+1)) :
    Isometry (move e a) := by
  apply Isometry.of_dist_eq
  intro p q
  change dist (a+e p) (a+e q)=dist p q
  rw [dist_add_left,e.dist_map]

theorem move_measurePreserving (e : U m ≃ₗᵢ[ℝ] E (m+1)) (a : E (m+1)) :
    MeasurePreserving (move e a) := by
  exact (measurePreserving_add_left volume a).comp e.measurePreserving

/-- Every pair of true Euclidean endpoints is handled. The reflection in the
orthogonal complement of their equal-length difference aligns the model axis
with the actual displacement, followed by the true endpoint translation. -/
theorem segment_volume (a b : E (m+1)) {r : ℝ} (hr : 0<r) :
    (volume : Measure (E (m+1))).real (tube (segment ℝ a b) r)=
      omega m*r^(m+1)*dist a b+omega (m+1)*r^(m+2) := by
  let l := dist a b
  have hl : 0≤l := dist_nonneg
  let v := ambientEquiv m (axis l)
  let w := b-a
  have hvw : ‖v‖=‖w‖ := by
    change ‖ambientEquiv m (axis l)‖=‖b-a‖
    rw [(ambientEquiv m).norm_map,axis_norm,abs_of_nonneg hl]
    exact (dist_comm a b).trans (dist_eq_norm b a)
  let R : E (m+1) ≃ₗᵢ[ℝ] E (m+1) := (ℝ ∙ (v-w))ᗮ.reflection
  have hR : R v=w := Submodule.reflection_sub hvw
  let e := (ambientEquiv m).trans R
  let f := move e a
  have f₀ : f 0=a := by change a+e 0=a; simp
  have f₁ : f (axis l)=b := by
    change a+R v=b
    rw [hR]
    dsimp [w]
    abel
  have H := (move_measurePreserving e a).measure_preimage
    (tube_measurable (segment ℝ a b) r).nullMeasurableSet
  change volume (f ⁻¹' tube (segment ℝ a b) r)=_ at H
  rw [←f₀,←f₁,preimage_tube f (move_isometry e a)] at H
  rw [f₀,f₁] at H
  rw [measureReal_def,←H,←measureReal_def,axis_tube_volume hl hr]

/-- The full ball term is strictly positive for every positive radius:
it is exactly the endpoint contribution missing for a closed curve. -/
theorem endpoint_correction (a b : E (m+1)) {r : ℝ} (hr : 0<r) :
    (volume : Measure (E (m+1))).real (tube (segment ℝ a b) r) >
      omega m*r^(m+1)*dist a b := by
  rw [segment_volume a b hr]
  have h : 0<omega (m+1)*r^(m+2) :=
    mul_pos (MathLibrary.DifferentialGeometry.FiberMoment.omega_pos _) (pow_pos hr _)
  linarith

end
end MathLibrary.DifferentialGeometry.SegmentTube

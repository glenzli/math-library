import MathLibrary.DifferentialGeometry.FlatTorusCut
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.DifferentialGeometry.DiskFlux
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace Real ENNReal
open MathLibrary.DifferentialGeometry.CircleMetrics (quarterTurn)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.FlatTorusCut (planePoint_norm_sq)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "lo" => (-(Real.pi/2))
local notation "hi" => (Real.pi/2)

abbrev UnitNormal := Metric.sphere (0:Plane) 1

def boundary (R : ℝ) (q : UnitNormal) : Plane := R • (q:Plane)
def direction (q : UnitNormal) (θ : ℝ) : Plane :=
  (-Real.cos θ) • (q:Plane)+Real.sin θ • quarterTurn (q:Plane)
def trajectory (R : ℝ) (q : UnitNormal) (θ t : ℝ) : Plane :=
  boundary R q+t • direction q θ
def offset (R θ : ℝ) : ℝ := R*Real.sin θ
def exitTime (R θ : ℝ) : ℝ := 2*R*Real.cos θ
def crossSection (R b : ℝ) : ℝ := 2*Real.sqrt (R^2-b^2)

theorem norm_q (q : UnitNormal) : ‖(q:Plane)‖=1 := by
  exact dist_zero_right (q:Plane) ▸ q.property

theorem dot_coordinates (u v : Plane) : inner ℝ u v=u 0*v 0+u 1*v 1 := by
  simp only [PiLp.inner_apply,Fin.sum_univ_two]
  change v 0*u 0+v 1*u 1=_
  ring

theorem q_squared (q : UnitNormal) : (q:Plane) 0^2+(q:Plane) 1^2=1 := by
  have hh : ‖(q:Plane)‖^2=1 := by rw [norm_q]; norm_num
  rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at hh

theorem inner_q_self (q : UnitNormal) : inner ℝ (q:Plane) (q:Plane)=1 := by
  rw [real_inner_self_eq_norm_sq,norm_q,one_pow]
theorem inner_q_tangent (q : UnitNormal) : inner ℝ (q:Plane) (quarterTurn (q:Plane))=0 := by
  rw [dot_coordinates]
  simp [quarterTurn,planePoint,MathLibrary.DifferentialGeometry.CotangentOneForms.planeSingle]
  ring

theorem inner_tangent_self (q : UnitNormal) :
    inner ℝ (quarterTurn (q:Plane)) (quarterTurn (q:Plane))=1 := by
  rw [dot_coordinates]
  simp [quarterTurn,planePoint,MathLibrary.DifferentialGeometry.CotangentOneForms.planeSingle]
  nlinarith [q_squared q]

theorem inner_angle_combination (q : UnitNormal) (a b c d : ℝ) :
    inner ℝ (a • (q:Plane)+b • quarterTurn (q:Plane))
      (c • (q:Plane)+d • quarterTurn (q:Plane))=a*c+b*d := by
  have h := real_inner_comm (quarterTurn (q:Plane)) (q:Plane)
  rw [inner_q_tangent] at h
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    inner_q_self,inner_tangent_self,inner_q_tangent,←h]
  ring

theorem boundary_norm (R : ℝ) (hR : 0<R) (q : UnitNormal) : ‖boundary R q‖=R := by
  simp [boundary,norm_smul,abs_of_pos hR]

theorem every_boundary (R : ℝ) (hR : 0<R) (x : Plane) (hx : ‖x‖=R) :
    ∃ q : UnitNormal,boundary R q=x := by
  let q : UnitNormal := ⟨R⁻¹ • x,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,hx,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR),inv_mul_cancel₀ hR.ne']⟩
  refine ⟨q,?_⟩
  change R • (R⁻¹ • x)=x
  rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]

theorem direction_unit (q : UnitNormal) (θ : ℝ) : ‖direction q θ‖=1 := by
  have H : inner ℝ (direction q θ) (direction q θ)=1 := by
    rw [direction,inner_angle_combination]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [real_inner_self_eq_norm_sq] at H
  nlinarith [norm_nonneg (direction q θ)]

theorem normal_component (q : UnitNormal) (θ : ℝ) :
    inner ℝ (q:Plane) (direction q θ) = -Real.cos θ := by
  simp only [direction,inner_add_right,real_inner_smul_right,inner_q_self,inner_q_tangent,mul_one,mul_zero,add_zero]

theorem tangent_component (q : UnitNormal) (θ : ℝ) :
    inner ℝ (quarterTurn (q:Plane)) (direction q θ) = Real.sin θ := by
  have H := real_inner_comm (quarterTurn (q:Plane)) (q:Plane)
  rw [inner_q_tangent] at H
  simp only [direction,inner_add_right,real_inner_smul_right,inner_tangent_self,←H,mul_zero,mul_one,zero_add]

theorem unit_direction_decomposition (q : UnitNormal) (v : Plane) :
    v=(inner ℝ (q:Plane) v) • (q:Plane)+(inner ℝ (quarterTurn (q:Plane)) v) • quarterTurn (q:Plane) := by
  have H := q_squared q
  ext i
  fin_cases i <;> simp [dot_coordinates,quarterTurn,planePoint,
    MathLibrary.DifferentialGeometry.CotangentOneForms.planeSingle] <;>
    nlinarith [congrArg (fun z : ℝ => z*v 0) H,congrArg (fun z : ℝ => z*v 1) H]

theorem all_inward_angles (q : UnitNormal) (v : Plane) (hv : ‖v‖=1)
    (hin : inner ℝ (q:Plane) v<0) : ∃! θ : ℝ,θ∈Ioo lo hi ∧ direction q θ=v := by
  let b := inner ℝ (quarterTurn (q:Plane)) v
  let c := -(inner ℝ (q:Plane) v)
  have hc : 0<c := neg_pos.mpr hin
  have hd : v=(-c) • (q:Plane)+b • quarterTurn (q:Plane) := by
    simpa [b,c] using unit_direction_decomposition q v
  have H : c^2+b^2=1 := by
    have h := real_inner_self_eq_norm_sq v
    rw [hv,one_pow,hd,inner_angle_combination] at h
    nlinarith
  have hb₁ : -1<b := by nlinarith [sq_pos_of_pos hc]
  have hb₂ : b<1 := by nlinarith [sq_pos_of_pos hc]
  let θ := Real.arcsin b
  have hθ : θ∈Ioo lo hi := ⟨Real.neg_pi_div_two_lt_arcsin.2 hb₁,Real.arcsin_lt_pi_div_two.2 hb₂⟩
  have hs : Real.sin θ=b := Real.sin_arcsin hb₁.le hb₂.le
  have hcos : Real.cos θ=c := by
    have hpos := Real.cos_pos_of_mem_Ioo hθ
    have hh := Real.sin_sq_add_cos_sq θ
    rw [hs] at hh
    nlinarith
  refine ⟨θ,⟨hθ,by rw [direction,hcos,hs,←hd]⟩,?_⟩
  intro ψ hψ
  apply Real.strictMonoOn_sin.injOn (Ioo_subset_Icc_self hψ.1) (Ioo_subset_Icc_self hθ)
  rw [hs,←tangent_component q ψ,hψ.2]

theorem direction_derivative (q : UnitNormal) (θ : ℝ) :
    HasDerivAt (direction q) (Real.sin θ • (q:Plane)+ Real.cos θ • quarterTurn (q:Plane)) θ := by
  convert (((Real.hasDerivAt_cos θ).neg.smul_const (q:Plane)).add
    ((Real.hasDerivAt_sin θ).smul_const (quarterTurn (q:Plane)))) using 1
  simp

theorem direction_angular_speed (q : UnitNormal) (θ : ℝ) : ‖deriv (direction q) θ‖=1 := by
  rw [(direction_derivative q θ).deriv]
  have H := inner_angle_combination q (Real.sin θ) (Real.cos θ) (Real.sin θ) (Real.cos θ)
  rw [real_inner_self_eq_norm_sq] at H
  nlinarith [Real.sin_sq_add_cos_sq θ,norm_nonneg (Real.sin θ • (q:Plane)+Real.cos θ • quarterTurn (q:Plane))]

theorem strict_entry_and_flux (q : UnitNormal) (θ : ℝ) (hθ : θ∈Ioo lo hi) :
    inner ℝ (q:Plane) (direction q θ)<0 ∧ |inner ℝ (q:Plane) (direction q θ)|=Real.cos θ := by
  rw [normal_component]
  have H := Real.cos_pos_of_mem_Ioo hθ
  exact ⟨by linarith,by rw [abs_neg,abs_of_pos H]⟩

theorem trajectory_derivative (R : ℝ) (q : UnitNormal) (θ t : ℝ) :
    HasDerivAt (trajectory R q θ) (direction q θ) t := by
  convert ((hasDerivAt_id t).smul_const (direction q θ)).const_add (boundary R q) using 1
  simp

theorem trajectory_squared (R : ℝ) (q : UnitNormal) (θ t : ℝ) :
    ‖trajectory R q θ t‖^2=R^2+t*(t-exitTime R θ) := by
  rw [trajectory,← real_inner_self_eq_norm_sq]
  -- expand the genuine ambient norm through the inner product
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,boundary,
    inner_q_self,normal_component]
  have Hv : inner ℝ (direction q θ) (direction q θ)=1 := by rw [real_inner_self_eq_norm_sq,direction_unit,one_pow]
  have Hr := real_inner_comm (direction q θ) (q:Plane)
  rw [normal_component] at Hr
  rw [Hv,←Hr]
  simp [exitTime]
  ring

theorem actual_chord (R : ℝ) (hR : 0<R) (q : UnitNormal) (θ : ℝ) (hθ : θ∈Ioo lo hi) :
    0<exitTime R θ ∧ (∀ t,‖trajectory R q θ t‖=R ↔ t=0 ∨ t=exitTime R θ) ∧
    (∀ t,‖trajectory R q θ t‖<R ↔ 0<t ∧ t<exitTime R θ) ∧
    (∀ t,‖deriv (trajectory R q θ) t‖=1) := by
  have hτ : 0<exitTime R θ := mul_pos (by linarith) (Real.cos_pos_of_mem_Ioo hθ)
  refine ⟨hτ,?_,?_,fun t => by rw [(trajectory_derivative R q θ t).deriv,direction_unit]⟩
  · intro t
    have H := trajectory_squared R q θ t
    constructor
    · intro ht
      rw [ht] at H
      have hh : t*(t-exitTime R θ)=0 := by linarith
      rcases mul_eq_zero.mp hh with hh|hh
      · exact Or.inl hh
      · exact Or.inr (sub_eq_zero.mp hh)
    · intro ht
      have hh : t*(t-exitTime R θ)=0 := by rcases ht with h|h <;> simp [h]
      rw [hh,add_zero] at H
      nlinarith [norm_nonneg (trajectory R q θ t)]
  · intro t
    have H := trajectory_squared R q θ t
    constructor
    · intro ht
      have Hn : ‖trajectory R q θ t‖^2<R^2 := sq_lt_sq₀ (norm_nonneg _) hR.le |>.mpr ht
      have hh : t*(t-exitTime R θ)<0 := by linarith
      rcases mul_neg_iff.mp hh with h|h
      · exact ⟨h.1,sub_neg.mp h.2⟩
      · linarith
    · rintro ⟨h₁,h₂⟩
      have hh : t*(t-exitTime R θ)<0 := mul_neg_of_pos_of_neg h₁ (sub_neg.mpr h₂)
      exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mp (by linarith)

theorem actual_chord_arclength (R : ℝ) (hR : 0<R) (q : UnitNormal) (θ : ℝ) (hθ : θ∈Ioo lo hi) :
    (∫ t in 0..exitTime R θ,‖deriv (trajectory R q θ) t‖)=exitTime R θ := by
  simp only [(actual_chord R hR q θ hθ).2.2.2,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

theorem offset_is_signed_projection (R : ℝ) (q : UnitNormal) (θ : ℝ) :
    offset R θ = (boundary R q) 0*(direction q θ) 1-(boundary R q) 1*(direction q θ) 0 := by
  have H := q_squared q
  simp [boundary,direction,offset,quarterTurn,planePoint,
    MathLibrary.DifferentialGeometry.CotangentOneForms.planeSingle]
  nlinarith [congrArg (fun z : ℝ => z*(R*Real.sin θ)) H]

theorem true_impact_distance (R : ℝ) (q : UnitNormal) (θ t : ℝ) :
    ‖trajectory R q θ t‖^2=(t-R*Real.cos θ)^2+(offset R θ)^2 := by
  rw [trajectory_squared,exitTime,offset]
  have H := congrArg (fun z : ℝ => z*R^2) (Real.sin_sq_add_cos_sq θ)
  nlinarith

theorem chord_from_offset (R : ℝ) (hR : 0<R) (θ : ℝ) (hθ : θ∈Icc lo hi) :
    crossSection R (offset R θ)=exitTime R θ := by
  have hc := Real.cos_nonneg_of_mem_Icc hθ
  have hs : R^2-(offset R θ)^2=(R*Real.cos θ)^2 := by
    unfold offset
    nlinarith [congrArg (fun z : ℝ => z*R^2) (Real.sin_sq_add_cos_sq θ)]
  rw [crossSection,hs,Real.sqrt_sq (mul_nonneg hR.le hc),exitTime]
  ring

/-- The actual conditional angular probability measure. Ioc and the strictly
inward Ioo differ only on a Lebesgue-null endpoint; we verify this below. -/
def angleLaw : Measure ℝ :=
  (volume.restrict (Ioc lo hi)).withDensity (fun θ => ENNReal.ofReal (Real.cos θ/2))

def uniformOffsetLaw (R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/(2*R)) • volume.restrict (Icc (-R) R)

theorem angleLaw_strict : angleLaw =
    (volume.restrict (Ioo lo hi)).withDensity (fun θ => ENNReal.ofReal (Real.cos θ/2)) := by
  unfold angleLaw
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume:Measure ℝ))).symm]

theorem angleLaw_interval (z : ℝ) (hz : z∈Icc lo hi) :
    angleLaw (Ioc lo z)=ENNReal.ofReal ((Real.sin z+1)/2) := by
  rw [angleLaw,withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict_of_subset (by intro x hx; exact ⟨hx.1,hx.2.trans hz.2⟩)]
  have hiG : Integrable (fun θ : ℝ => Real.cos θ/2) (volume.restrict (Ioc lo z)) := by
    exact ((show Continuous (fun θ : ℝ => Real.cos θ/2) by fun_prop).intervalIntegrable lo z).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc lo z)] (fun θ => Real.cos θ/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨hθ.1.le,hθ.2.trans hz.2⟩) (by norm_num)
  rw [←ofReal_integral_eq_lintegral_ofReal hiG hn,←intervalIntegral.integral_of_le hz.1,
    intervalIntegral.integral_div,integral_cos,Real.sin_neg,Real.sin_pi_div_two]
  ring_nf

theorem incoming_weight_normalizer : (∫ θ in lo..hi,Real.cos θ)=2 := by
  rw [integral_cos,Real.sin_neg,Real.sin_pi_div_two]
  norm_num

theorem angleLaw_univ : angleLaw univ=1 := by
  have H := angleLaw_interval hi ⟨by linarith [Real.pi_pos],le_rfl⟩
  rw [Real.sin_pi_div_two] at H
  norm_num at H
  rw [angleLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [angleLaw,withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict_of_subset Subset.rfl] at H
  exact H

instance angleLaw_probability : IsProbabilityMeasure angleLaw := ⟨angleLaw_univ⟩

theorem angleLaw_supported : ∀ᵐ θ ∂angleLaw,θ∈Ioc lo hi :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem angleLaw_strictly_supported : ∀ᵐ θ ∂angleLaw,θ∈Ioo lo hi := by
  rw [angleLaw_strict]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem angleLaw_intervalMass (s : Set ℝ) (hs : MeasurableSet s) :
    angleLaw s = ∫⁻ θ in s∩Ioc lo hi, ENNReal.ofReal (Real.cos θ/2) := by
  rw [angleLaw,withDensity_apply _ hs,Measure.restrict_restrict hs]

theorem offset_derivative (R θ : ℝ) : HasDerivAt (offset R) (R*Real.cos θ) θ := by
  exact (Real.hasDerivAt_sin θ).const_mul R

theorem offset_measurable (R : ℝ) : Measurable (offset R) := by
  exact (show Continuous (offset R) by unfold offset; fun_prop).measurable

theorem offset_range (R : ℝ) (hR : 0<R) (θ : ℝ) : offset R θ∈Icc (-R) R := by
  exact ⟨by unfold offset; nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin θ) hR.le],
    by unfold offset; nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hR.le]⟩

theorem offset_preimage_mid (R : ℝ) (hR : 0<R) (b : ℝ) (hb : b∈Icc (-R) R) :
    offset R ⁻¹' Iic b ∩ Ioc lo hi = Ioc lo (Real.arcsin (b/R)) := by
  have hr : -1≤b/R ∧ b/R≤1 := ⟨(le_div_iff₀ hR).2 (by linarith [hb.1]),
    (div_le_iff₀ hR).2 (by linarith [hb.2])⟩
  have hz := Real.arcsin_mem_Icc (b/R)
  have hs := Real.sin_arcsin hr.1 hr.2
  ext θ
  constructor
  · rintro ⟨h,hθ⟩
    refine ⟨hθ.1,(Real.strictMonoOn_sin.le_iff_le ⟨hθ.1.le,hθ.2⟩ hz).mp ?_⟩
    rw [hs]
    exact (le_div_iff₀ hR).2 (by simpa [offset,mul_comm] using h)
  · intro hθ
    have hh : θ∈Icc lo hi := ⟨hθ.1.le,hθ.2.trans hz.2⟩
    refine ⟨?_,⟨hθ.1,hh.2⟩⟩
    have H := (Real.strictMonoOn_sin.le_iff_le hh hz).2 hθ.2
    rw [hs] at H
    change R*Real.sin θ≤b
    simpa [mul_comm] using (le_div_iff₀ hR).mp H

/-- Genuine equality of measures, not just the first moment. -/
theorem offset_uniform (R : ℝ) (hR : 0<R) : angleLaw.map (offset R)=uniformOffsetLaw R := by
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.map_apply (offset_measurable R) measurableSet_Iic,angleLaw_intervalMass _
    ((offset_measurable R) measurableSet_Iic),uniformOffsetLaw,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic]
  by_cases hb₁ : b< -R
  · have hA : offset R ⁻¹' Iic b ∩ Ioc lo hi=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      exact (not_le_of_gt hb₁) ((offset_range R hR θ).1.trans hθ.1)
    have hB : Iic b ∩ Icc (-R) R=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      exact (not_le_of_gt hb₁) (hθ.2.1.trans hθ.1)
    simp [hA,hB]
  · by_cases hb₂ : R≤b
    · have hA : offset R ⁻¹' Iic b ∩ Ioc lo hi= Ioc lo hi := by
        ext θ; simp only [mem_inter_iff,mem_preimage,mem_Iic]; exact and_iff_right_of_imp (fun _ => (offset_range R hR θ).2.trans hb₂)
      have hB : Iic b ∩ Icc (-R) R= Icc (-R) R := by
        ext θ; simp only [mem_inter_iff,mem_Iic]; exact and_iff_right_of_imp (fun h => h.2.trans hb₂)
      rw [hA,hB]
      have H := angleLaw_univ
      rw [angleLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
      rw [H,Real.volume_Icc,←ENNReal.ofReal_mul (by positivity)]
      have h : (1 / (2 * R)) * (R - -R)=1 := by field_simp; ring
      rw [h,ENNReal.ofReal_one]
    · have hb : b∈Icc (-R) R := ⟨le_of_not_gt hb₁,le_of_not_ge hb₂⟩
      rw [offset_preimage_mid R hR b hb]
      have hz := Real.arcsin_mem_Icc (b/R)
      have H := angleLaw_interval _ hz
      rw [angleLaw,withDensity_apply _ measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (by intro x hx; exact ⟨hx.1,hx.2.trans hz.2⟩)] at H
      rw [H,Real.sin_arcsin ((le_div_iff₀ hR).2 (by linarith [hb.1])) ((div_le_iff₀ hR).2 (by linarith [hb.2]))]
      have hB : Iic b ∩ Icc (-R) R= Icc (-R) b := by
        ext θ; constructor
        · exact fun h => ⟨h.2.1,h.1⟩
        · exact fun h => ⟨h.2,⟨h.1,h.2.trans hb.2⟩⟩
      rw [hB,Real.volume_Icc,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring

/-- The physical vertical section through a disk, for every signed offset;
this is a section of the actual Euclidean closed ball, including tangency. -/
theorem true_vertical_section (R : ℝ) (hR : 0<R) (b : ℝ) (hb : b∈Icc (-R) R) :
    {y : ℝ | planePoint b y∈Metric.closedBall (0:Plane) R} =
      Icc (-Real.sqrt (R^2-b^2)) (Real.sqrt (R^2-b^2)) := by
  have hB : 0≤R^2-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (by linarith [hb.1] : 0≤R+b)]
  have hS := Real.sq_sqrt hB
  have hs := Real.sqrt_nonneg (R^2-b^2)
  ext y
  simp only [mem_setOf_eq,Metric.mem_closedBall,dist_zero_right,mem_Icc]
  rw [←sq_le_sq₀ (norm_nonneg _) hR.le,planePoint_norm_sq]
  constructor
  · intro H
    constructor <;> nlinarith
  · rintro ⟨h1,h2⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0≤Real.sqrt (R^2-b^2)+y)]

theorem crossSection_continuous (R : ℝ) : Continuous (crossSection R) := by unfold crossSection; fun_prop

theorem crossSection_integral (R : ℝ) (hR : 0<R) :
    (∫ b in -R..R,crossSection R b)=Real.pi*R^2 := by
  have H := intervalIntegral.integral_comp_mul_left (f := crossSection R) hR.ne' (a := (-1:ℝ)) (b := 1)
  have H' : (fun z : ℝ => crossSection R (R*z)) = fun z => (2*R)*Real.sqrt (1-z^2) := by
    funext z
    have hh : R^2-(R*z)^2=R^2*(1-z^2) := by ring
    rw [crossSection,hh,Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hR.le]
    ring
  rw [H',intervalIntegral.integral_const_mul,integral_sqrt_one_sub_sq,mul_neg_one,mul_one] at H
  have HH := congrArg (fun z : ℝ => R*z) H
  simp only [smul_eq_mul] at HH
  field_simp at HH
  linarith

theorem crossSection_true_area (R : ℝ) (hR : 0<R) :
    (∫ b in -R..R,crossSection R b) = (volume (Metric.ball (0:Plane) R)).toReal := by
  rw [crossSection_integral R hR,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hR.le,ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem mean_crossSection (R : ℝ) (hR : 0<R) :
    (∫ b,crossSection R b ∂uniformOffsetLaw R)=Real.pi*R/2 := by
  rw [uniformOffsetLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,Measure.restrict_congr_set ((Ioc_ae_eq_Icc (μ := (volume:Measure ℝ))).symm),
    ←intervalIntegral.integral_of_le (by linarith : -R≤R),crossSection_integral R hR]
  field_simp

theorem mean_actual_exit_time (R : ℝ) (hR : 0<R) :
    (∫ θ,exitTime R θ ∂angleLaw)=Real.pi*R/2 := by
  calc
    (∫ θ,exitTime R θ ∂angleLaw) = ∫ θ,crossSection R (offset R θ) ∂angleLaw := by
      apply integral_congr_ae
      filter_upwards [angleLaw_supported] with θ hθ
      exact (chord_from_offset R hR θ ⟨hθ.1.le,hθ.2⟩).symm
    _ = ∫ b,crossSection R b ∂angleLaw.map (offset R) :=
      (integral_map (offset_measurable R).aemeasurable (crossSection_continuous R).aestronglyMeasurable).symm
    _ = Real.pi*R/2 := by rw [offset_uniform R hR,mean_crossSection R hR]

theorem mean_true_geometric_length (R : ℝ) (hR : 0<R) (q : UnitNormal) :
    (∫ θ,(∫ t in 0..exitTime R θ,‖deriv (trajectory R q θ) t‖) ∂angleLaw)=Real.pi*R/2 := by
  rw [←mean_actual_exit_time R hR]
  exact integral_congr_ae (angleLaw_strictly_supported.mono (fun θ hθ => actual_chord_arclength R hR q θ hθ))

/-- Math Workspace anchor: h-b2628b49d38f5dfa
The true signed offset of a flux-sampled disk chord is uniformly distributed;
its actual unit-speed first exit and average length are checked for every
radius and every boundary point with the intrinsic angular flux. -/
theorem exercise_21_4 (R : ℝ) (hR : 0<R) :
    (angleLaw.map (offset R)=uniformOffsetLaw R) ∧
    (∀ q : UnitNormal, ∀ θ∈Ioo lo hi,
      0<exitTime R θ ∧ (∀ t,‖trajectory R q θ t‖<R ↔ 0<t ∧ t<exitTime R θ) ∧
      ‖trajectory R q θ (exitTime R θ)‖=R ∧
      crossSection R (offset R θ)=exitTime R θ) ∧
    (∫ b in -R..R,crossSection R b)=(volume (Metric.ball (0:Plane) R)).toReal ∧
    (∫ θ,exitTime R θ ∂angleLaw)=Real.pi*R/2 := by
  refine ⟨offset_uniform R hR,?_,crossSection_true_area R hR,mean_actual_exit_time R hR⟩
  intro q θ hθ
  have H := actual_chord R hR q θ hθ
  exact ⟨H.1,H.2.2.1,(H.2.1 _).2 (Or.inr rfl),chord_from_offset R hR θ (Ioo_subset_Icc_self hθ)⟩

end
end MathLibrary.DifferentialGeometry.DiskFlux

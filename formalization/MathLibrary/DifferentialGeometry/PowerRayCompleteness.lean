import MathLibrary.DifferentialGeometry.WarpedCylinderDistance
import MathLibrary.DifferentialGeometry.LineParallel
import MathLibrary.DifferentialGeometry.GeodesicCoordinate
import MathLibrary.DifferentialGeometry.GeodesicSpeed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.UniformSpace.CompleteSeparated

namespace MathLibrary.DifferentialGeometry.PowerRayCompleteness
open Set Filter MeasureTheory Manifold ChartedSpace IsManifold TopologicalSpace
open scoped Topology ContDiff Manifold
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (positiveRay integral_derivWithin_closed)
open MathLibrary.DifferentialGeometry.RiemannianDistance
open MathLibrary.DifferentialGeometry.LineParallel
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
noncomputable section

abbrev Pos := ↥positiveRay

/-- Actual primitive of x^(-α), normalized at x=1. -/
def arc (α x : ℝ) : ℝ :=
  if α=1 then Real.log x else (x^(1-α)-1)/(1-α)

def arcInv (α s : ℝ) : ℝ :=
  if α=1 then Real.exp s else (1+(1-α)*s)^(1/(1-α))

/-- True arc coordinate image, including the entire real line at α=1. -/
def arcRange (α : ℝ) : Opens ℝ :=
  ⟨{s | 0<1+(1-α)*s},isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))⟩

theorem arcRange_mem (α s : ℝ) : s∈arcRange α ↔ 0<1+(1-α)*s := Iff.rfl

theorem arcRange_convex (α : ℝ) : Convex ℝ (arcRange α : Set ℝ) := by
  intro x hx y hy a b ha hb hab
  change 0<1+(1-α)*x at hx
  change 0<1+(1-α)*y at hy
  change 0<1+(1-α)*(a • x+b • y)
  simp only [smul_eq_mul]
  have H : 1+(1-α)*(a*x+b*y) = a*(1+(1-α)*x)+b*(1+(1-α)*y) := by linear_combination -hab
  rw [H]
  by_cases h : a=0
  · have hp : 0<b := by linarith
    simpa [h] using mul_pos hp hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hx) (mul_nonneg hb hy.le)

theorem arc_maps (α : ℝ) {x : ℝ} (hx : 0<x) : arc α x∈arcRange α := by
  rw [arcRange_mem]
  by_cases h : α=1
  · simp [h]
  · have hn : 1-α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have H : 1+(1-α)*arc α x = x^(1-α) := by
      rw [arc,if_neg h]
      field_simp [hn]
      ring
    rw [H]
    exact Real.rpow_pos_of_pos hx _

theorem arcInv_pos (α : ℝ) {s : ℝ} (hs : s∈arcRange α) : 0<arcInv α s := by
  unfold arcInv
  split_ifs
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos ((arcRange_mem α s).mp hs) _

theorem arc_left_inv (α : ℝ) {x : ℝ} (hx : 0<x) : arcInv α (arc α x)=x := by
  by_cases h : α=1
  · simp [arc,arcInv,h,Real.exp_log hx]
  · have hn : 1-α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [arcInv,if_neg h,arc,if_neg h]
    have H : 1+(1-α)*((x^(1-α)-1)/(1-α))=x^(1-α) := by field_simp [hn]; ring
    rw [H,← Real.rpow_mul hx.le]
    have hp : (1-α)*(1/(1-α))=1 := by field_simp
    rw [hp,Real.rpow_one]

theorem arc_right_inv (α : ℝ) {s : ℝ} (hs : s∈arcRange α) : arc α (arcInv α s)=s := by
  by_cases h : α=1
  · simp [arc,arcInv,h,Real.log_exp]
  · have hn : 1-α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [arc,if_neg h,arcInv,if_neg h,← Real.rpow_mul ((arcRange_mem α s).mp hs).le]
    have hp : (1/(1-α))*(1-α)=1 := by field_simp
    rw [hp,Real.rpow_one]
    field_simp [hn]
    ring

theorem arc_hasDeriv (α : ℝ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (arc α) (x^(-α)) x := by
  by_cases h : α=1
  · subst α
    rw [show arc 1 = Real.log by funext t; simp [arc], Real.rpow_neg_one]
    exact Real.hasDerivAt_log hx.ne'
  · have hn : 1-α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have H := ((Real.hasDerivAt_rpow_const (x:=x) (p:=1-α) (Or.inl hx.ne')).sub_const 1).div_const (1-α)
    rw [show 1-α-1 = -α by ring,mul_comm, mul_div_cancel_right₀ _ hn] at H
    rw [show arc α = (fun t : ℝ => (t^(1-α)-1)/(1-α)) by funext t; simp [arc,h]]
    exact H

theorem arc_smooth (α : ℝ) : ContDiffOn ℝ ∞ (arc α) (Ioi 0) := by
  by_cases h : α=1
  · rw [show arc α = Real.log by funext t; simp [arc,h]]
    exact Real.contDiffOn_log.mono (show Ioi (0:ℝ)⊆({0} : Set ℝ)ᶜ by
      intro x hx; exact (show 0<x from hx).ne')
  · rw [show arc α = (fun t : ℝ => (t^(1-α)-1)/(1-α)) by funext t; simp [arc,h]]
    intro x hx
    have H : ContDiffAt ℝ ∞ (fun t => t^(1-α)) x :=
      Real.contDiffAt_rpow_const_of_ne (show 0<x from hx).ne'
    exact ((H.sub (contDiffAt_const (c:=(1:ℝ)))).div_const (1-α)).contDiffWithinAt

theorem arcInv_smooth (α : ℝ) : ContDiffOn ℝ ∞ (arcInv α) (arcRange α) := by
  by_cases h : α=1
  · rw [show arcInv α = Real.exp by funext t; simp [arcInv,h]]
    exact Real.contDiff_exp.contDiffOn
  · rw [show arcInv α = (fun t : ℝ => (1+(1-α)*t)^(1/(1-α))) by funext t; simp [arcInv,h]]
    intro s hs
    have h₁ : ContDiffAt ℝ ∞ (fun x : ℝ => x^(1/(1-α))) (1+(1-α)*s) :=
      Real.contDiffAt_rpow_const_of_ne ((arcRange_mem α s).mp hs).ne'
    have h₂ : ContDiffAt ℝ ∞ (fun t : ℝ => 1+(1-α)*t) s :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    exact (h₁.comp s h₂).contDiffWithinAt

theorem arc_strictMono (α : ℝ) : StrictMonoOn (arc α) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (arc_smooth α).continuousOn
  intro x hx
  have h : 0<x := interior_subset hx
  rw [(arc_hasDeriv α h).deriv]
  exact Real.rpow_pos_of_pos h _

/-- Real open partial diffeomorphism from positive half-line to its true
arclength-coordinate image. -/
def arcChart (α : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun := arc α
  invFun := arcInv α
  source := Ioi 0
  target := arcRange α
  map_source' := fun _ hx => arc_maps α hx
  map_target' := fun _ hx => arcInv_pos α hx
  left_inv' := fun _ hx => arc_left_inv α hx
  right_inv' := fun _ hx => arc_right_inv α hx
  open_source := isOpen_Ioi
  open_target := (arcRange α).isOpen
  continuousOn_toFun := (arc_smooth α).continuousOn
  continuousOn_invFun := (arcInv_smooth α).continuousOn

/-- Actual diffeomorphic coordinate as a function on the source manifold. -/
def coord (α : ℝ) (p : Pos) : ℝ := arc α p.val

theorem coord_injective (α : ℝ) : Function.Injective (coord α) := by
  intro x y h
  apply Subtype.ext
  exact (arc_left_inv α x.property).symm.trans ((congrArg (arcInv α) h).trans (arc_left_inv α y.property))

theorem coord_range (α : ℝ) : range (coord α) = (arcRange α : Set ℝ) := by
  ext s
  constructor
  · rintro ⟨p,rfl⟩
    exact arc_maps α p.property
  · intro hs
    exact ⟨⟨arcInv α s,arcInv_pos α hs⟩,arc_right_inv α hs⟩

theorem coord_smooth (α : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (coord α) := by
  have H : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (arc α) (Ioi 0) :=
    (arc_smooth α).contMDiffOn
  rw [← contMDiffOn_univ]
  exact H.comp contMDiff_subtype_val.contMDiffOn (fun p _ => p.property)

/-- Identity coordinate chart of the actual open positive ray. -/
theorem positive_chart_target (p : Pos) : (chartAt ℝ p).target = Ioi 0 := by
  rw [TopologicalSpace.Opens.chartAt_eq,chartAt_self_eq,OpenPartialHomeomorph.subtypeRestr_def,
    OpenPartialHomeomorph.trans_refl,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  rfl

theorem positive_chart_apply (p q : Pos) : chartAt ℝ p q = q.val := rfl

theorem positive_chart_inv_read (p : Pos) {x : ℝ} (hx : x ∈ Ioi (0:ℝ)) :
    ((chartAt ℝ p).symm x : ℝ) = x :=
  (chartAt ℝ p).right_inv (by rwa [positive_chart_target])

def tangentReal {p : Pos} (v : TangentSpace 𝓘(ℝ) p) : ℝ := v

/-- Native derivative of the genuine arclength coordinate. -/
theorem coord_derivative (α : ℝ) (p : Pos) (v : TangentSpace 𝓘(ℝ) p) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (coord α) p v = (p.val)^(-α)*tangentReal v := by
  unfold mfderiv
  rw [if_pos ((coord_smooth α p).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have H : (coord α ∘ (extChartAt 𝓘(ℝ) p).symm) =ᶠ[𝓝 p.val] arc α := by
    filter_upwards [isOpen_Ioi.mem_nhds (show p.val ∈ Ioi (0:ℝ) from p.property)] with x hx
    exact congrArg (arc α) (positive_chart_inv_read p hx)
  change fderiv ℝ (coord α ∘ (extChartAt 𝓘(ℝ) p).symm) p.val v = _
  rw [H.fderiv_eq,(arc_hasDeriv α p.property).hasFDerivAt.fderiv]
  simp
  change tangentReal v * p.val^(-α) = p.val^(-α)*tangentReal v
  exact mul_comm _ _

/-- The actual scalar bilinear metric in the positive ray's original
coordinate, expressed on its native tangent fiber. -/
def powerInner (α : ℝ) (p : Pos) (v w : TangentSpace 𝓘(ℝ) p) : ℝ :=
  p.val^(-2*α)*tangentReal v*tangentReal w

def powerBilin (α : ℝ) (p : Pos) : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ) p) :=
  LinearMap.mk₂ ℝ (powerInner α p)
    (by intro u v w; simp only [powerInner]; change
          p.val^(-2*α)*(tangentReal u+tangentReal v)*tangentReal w = _
        ; ring)
    (by intro c v w; simp only [powerInner]; change
          p.val^(-2*α)*(c*tangentReal v)*tangentReal w = c*(p.val^(-2*α)*tangentReal v*tangentReal w)
        ; ring)
    (by intro u v w; simp only [powerInner]; change
          p.val^(-2*α)*tangentReal u*(tangentReal v+tangentReal w) = _
        ; ring)
    (by intro c v w; simp only [powerInner]; change
          p.val^(-2*α)*tangentReal v*(c*tangentReal w) = c*(p.val^(-2*α)*tangentReal v*tangentReal w)
        ; ring)

theorem powerInner_pos (α : ℝ) (p : Pos) (v : TangentSpace 𝓘(ℝ) p) (hv : v≠0) :
    0<powerInner α p v v := by
  have hp := Real.rpow_pos_of_pos (show 0<p.val from p.property) (-2*α)
  unfold powerInner
  rw [mul_assoc]
  exact mul_pos hp (mul_self_pos.mpr (show tangentReal v≠0 from hv))

theorem powerInner_symm (α : ℝ) (p : Pos) (v w : TangentSpace 𝓘(ℝ) p) :
    powerInner α p v w = powerInner α p w v := by unfold powerInner; ring

theorem powerInner_coeff_smooth (α : ℝ) :
    ContDiffOn ℝ ∞ (fun x : ℝ => x^(-2*α)) (Ioi 0) :=
  fun x hx => (Real.contDiffAt_rpow_const_of_ne (show 0<x from hx).ne').contDiffWithinAt

/-- The actual metric is the pullback of ds² along the true arclength
coordinate, not an assumed distance relation. -/
theorem powerInner_pullback (α : ℝ) (p : Pos) (v w : TangentSpace 𝓘(ℝ) p) :
    powerInner α p v w =
      (fun v w : ℝ => v*w) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (coord α) p v)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (coord α) p w) := by
  rw [coord_derivative,coord_derivative]
  unfold powerInner
  have H : p.val^(-2*α) = p.val^(-α)*p.val^(-α) := by
    rw [← Real.rpow_add (show 0<p.val from p.property)]
    congr 1
    ring
  rw [H]
  ring

def pieceSpeed (α : ℝ) (γ : ℝ → Pos) (a b t : ℝ) : ℝ :=
  |derivWithin (coord α ∘ γ) (Icc a b) t|

theorem actual_pieceSpeed (α : ℝ) {γ : ℝ → Pos} {a b t : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 γ (Icc a b)) (ht : t∈Icc a b) :
    pieceSpeed α γ a b t =
      Real.sqrt (powerInner α (γ t)
        (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t))
        (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t))) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc a b) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hab t ht
  have H := mfderiv_comp_mfderivWithin t ((coord_smooth α (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  rw [mfderivWithin_eq_fderivWithin] at H
  have H' := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) H
  dsimp only at H'
  rw [fderivWithin_derivWithin] at H'
  change _ = mfderiv 𝓘(ℝ) 𝓘(ℝ) (coord α) (γ t)
    (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t)) at H'
  rw [powerInner_pullback,← H',pieceSpeed]
  change |derivWithin (coord α ∘ γ) (Icc a b) t| = Real.sqrt ((derivWithin (coord α ∘ γ) (Icc a b) t)*(derivWithin (coord α ∘ γ) (Icc a b) t))
  rw [← sq,Real.sqrt_sq_eq_abs]

theorem coordPath_smooth (α : ℝ) {γ : ℝ → Pos} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (coord α ∘ γ) (Icc a b) :=
  ((coord_smooth α).of_le (by simp) |>.comp_contMDiffOn hγ).contDiffOn

def pieceLength (α : ℝ) (γ : ℝ → Pos) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, pieceSpeed α γ a b t

theorem pieceLength_lower (α : ℝ) {γ : ℝ → Pos} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 γ (Icc a b)) :
    |coord α (γ b)-coord α (γ a)| ≤ pieceLength α γ a b := by
  have hS := coordPath_smooth α hγ
  have H := integral_derivWithin_closed hab hS
  change |(coord α ∘ γ) b-(coord α ∘ γ) a| ≤ _
  rw [← H,← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

/-- Actual finite sum of closed C¹ lengths. -/
def powerLength (α : ℝ) {γ : ℝ → Pos} {a b : ℝ} : FinitePieces (E:=ℝ) γ a b → ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail => pieceLength α γ a b + powerLength α tail

theorem powerLength_lower (α : ℝ) {γ : ℝ → Pos} {a b : ℝ} (P : FinitePieces (E:=ℝ) γ a b) :
    |coord α (γ b)-coord α (γ a)| ≤ powerLength α P := by
  induction P with
  | nil => simp [powerLength]
  | @cons a b c hab hγ tail ih =>
      have H := pieceLength_lower α hab hγ
      rw [powerLength]
      calc
        _ = |(coord α (γ b)-coord α (γ a))+(coord α (γ c)-coord α (γ b))| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add H ih)

def lerp (s t u : ℝ) : ℝ := s+u*(t-s)

theorem lerp_mem (α : ℝ) {s t u : ℝ} (hs : s∈arcRange α) (ht : t∈arcRange α)
    (hu : u∈Icc (0:ℝ) 1) : lerp s t u∈arcRange α := by
  have H := arcRange_convex α hs ht (sub_nonneg.mpr hu.2) hu.1 (show 1-u+u=1 by ring)
  convert H using 1
  simp [lerp,smul_eq_mul]
  ring

/-- Actual pullback of the straight line in the arc coordinate. The chart
inverse always has an actual positive point as its value. -/
def arcSegment (α : ℝ) (p q : Pos) (u : ℝ) : Pos :=
  (chartAt ℝ p).symm (arcInv α (lerp (coord α p) (coord α q) u))

theorem arcSegment_arc (α : ℝ) (p q : Pos) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    coord α (arcSegment α p q u) = lerp (coord α p) (coord α q) u := by
  have H : lerp (coord α p) (coord α q) u ∈ arcRange α := lerp_mem α (arc_maps α p.property) (arc_maps α q.property) hu
  change arc α ((chartAt ℝ p).symm (arcInv α (lerp (coord α p) (coord α q) u))).val = _
  rw [positive_chart_inv_read p (arcInv_pos α H),arc_right_inv α H]

theorem arcSegment_smooth (α : ℝ) (p q : Pos) :
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 (arcSegment α p q) (Icc (0:ℝ) 1) := by
  have H : ContDiff ℝ ∞ (lerp (coord α p) (coord α q)) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have Ha : ContDiffOn ℝ ∞ (arcInv α ∘ lerp (coord α p) (coord α q)) (Icc (0:ℝ) 1) :=
    (arcInv_smooth α).comp H.contDiffOn
      (fun u hu => lerp_mem α (arc_maps α p.property) (arc_maps α q.property) hu)
  have hAtlas : chartAt ℝ p ∈ maximalAtlas 𝓘(ℝ) ∞ Pos := chart_mem_maximalAtlas p
  have Hi := contMDiffOn_symm_of_mem_maximalAtlas hAtlas
  apply (Hi.of_le (by simp)).comp (Ha.of_le (by simp)).contMDiffOn
  intro u hu
  rw [positive_chart_target]
  exact arcInv_pos α (lerp_mem α (arc_maps α p.property) (arc_maps α q.property) hu)

theorem arcSegment_endpoints (α : ℝ) (p q : Pos) :
    arcSegment α p q 0=p ∧ arcSegment α p q 1=q := by
  constructor
  · apply coord_injective α
    rw [arcSegment_arc α p q (by simp)]
    simp [lerp]
  · apply coord_injective α
    rw [arcSegment_arc α p q (by simp)]
    simp [lerp]

theorem arcSegment_length (α : ℝ) (p q : Pos) :
    pieceLength α (arcSegment α p q) 0 1 = |coord α q - coord α p| := by
  have H : EqOn (coord α ∘ arcSegment α p q) (lerp (coord α p) (coord α q)) (Icc (0:ℝ) 1) :=
    fun _ hu => arcSegment_arc α p q hu
  have Hd (u : ℝ) : HasDerivAt (lerp (coord α p) (coord α q)) (coord α q-coord α p) u := by
    simpa [lerp] using (hasDerivAt_const u (coord α p)).add
      ((hasDerivAt_id' u).mul_const (coord α q-coord α p))
  have HH : EqOn (pieceSpeed α (arcSegment α p q) 0 1)
      (fun _ => |coord α q-coord α p|) (Icc (0:ℝ) 1) := by
    intro u hu
    unfold pieceSpeed
    rw [derivWithin_congr H (H hu),(Hd u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)]
  unfold pieceLength
  rw [setIntegral_congr_fun measurableSet_Icc HH,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp

def lengthSetRay (α : ℝ) (p q : Pos) : Set ℝ :=
  {L | ∃ (γ : ℝ → Pos) (a b : ℝ) (P : FinitePieces (E:=ℝ) γ a b),
    γ a=p ∧ γ b=q ∧ powerLength α P=L}

def rayDistance (α : ℝ) (p q : Pos) : ℝ := sInf (lengthSetRay α p q)

/-- Math Workspace anchor: h-017b41210671a2ec -/
theorem rayDistance_formula (α : ℝ) (p q : Pos) :
    rayDistance α p q = |coord α q-coord α p| := by
  have hm : |coord α q-coord α p| ∈ lengthSetRay α p q := by
    let P : FinitePieces (E:=ℝ) (arcSegment α p q) 0 1 :=
      .cons zero_lt_one (arcSegment_smooth α p q) (.nil 1)
    refine ⟨arcSegment α p q,0,1,P,(arcSegment_endpoints α p q).1,(arcSegment_endpoints α p q).2,?_⟩
    simpa [P,powerLength] using arcSegment_length α p q
  have HL : ∀ L∈lengthSetRay α p q, |coord α q-coord α p|≤L := by
    rintro L ⟨γ,a,b,P,hp,hq,rfl⟩
    simpa [hp,hq] using powerLength_lower α P
  exact le_antisymm (csInf_le ⟨_,HL⟩ hm) (le_csInf ⟨_,hm⟩ HL)


theorem arc_one (α : ℝ) : arc α 1 = 0 := by
  unfold arc
  split_ifs <;> simp

/-- Equation defining the same actual primitive as the source integral. -/
theorem arc_integral (α : ℝ) {x : ℝ} (hx : 0<x) :
    arc α x = ∫ t in (1:ℝ)..x, t^(-α) := by
  have H : ∀ t∈uIcc (1:ℝ) x, 0<t := by
    intro t ht
    exact (lt_min zero_lt_one hx).trans_le ht.1
  have Hd : ∀ t∈uIcc (1:ℝ) x, HasDerivAt (arc α) (t^(-α)) t :=
    fun t ht => arc_hasDeriv α (H t ht)
  have Hi : ContinuousOn (fun t : ℝ => t^(-α)) (uIcc (1:ℝ) x) := fun t ht =>
    (Real.continuousAt_rpow_const t (-α) (Or.inl (H t ht).ne')).continuousWithinAt
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt Hd Hi.intervalIntegrable
  rw [arc_one,sub_zero] at F
  exact F.symm

/-- Actual metric space induced by arc coordinates; rayDistance_formula
proves its metric is exactly the Riemannian length infimum. -/
abbrev rayMetric (α : ℝ) : MetricSpace Pos :=
  MetricSpace.induced (coord α) (coord_injective α) inferInstance

theorem rayMetric_distance (α : ℝ) (p q : Pos) :
    @dist Pos (rayMetric α).toDist p q = rayDistance α p q := by
  rw [rayDistance_formula]
  change dist (coord α p) (coord α q) = _
  rw [Real.dist_eq,abs_sub_comm]

theorem rayCoord_isometry (α : ℝ) :
    @Isometry Pos ℝ (rayMetric α).toPseudoMetricSpace.toPseudoEMetricSpace inferInstance (coord α) :=
  @Isometry.of_dist_eq Pos ℝ (rayMetric α).toPseudoMetricSpace inferInstance (coord α) (fun _ _ => rfl)

theorem arcRange_eq_univ : (arcRange 1 : Set ℝ)=univ := by
  ext s
  change (0<1+(1-(1:ℝ))*s) ↔ _
  simp

theorem arcRange_eq_Ioi (α : ℝ) (h : α<1) :
    (arcRange α : Set ℝ)=Ioi (-1/(1-α)) := by
  ext s
  change (0<1+(1-α)*s) ↔ -1/(1-α)<s
  rw [div_lt_iff₀ (sub_pos.mpr h)]
  constructor <;> intro hh <;> nlinarith

theorem arcRange_eq_Iio (α : ℝ) (h : 1<α) :
    (arcRange α : Set ℝ)=Iio (1/(α-1)) := by
  ext s
  change (0<1+(1-α)*s) ↔ s<1/(α-1)
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro hh <;> nlinarith

/-- Distance completeness holds precisely at α=1 because the actual
isometric coordinate image is the full line or a nonclosed half-line. -/
theorem distance_complete_iff (α : ℝ) :
    @CompleteSpace Pos (rayMetric α).toUniformSpace ↔ α=1 := by
  rw [@completeSpace_iff_isComplete_range Pos ℝ (rayMetric α).toUniformSpace inferInstance (coord α)
    (@Isometry.isUniformInducing Pos ℝ (rayMetric α).toPseudoMetricSpace.toPseudoEMetricSpace inferInstance (coord α) (rayCoord_isometry α)),coord_range]
  rcases lt_trichotomy α 1 with h|rfl|h
  · rw [arcRange_eq_Ioi α h]
    refine ⟨fun hc => False.elim ?_,fun hh => False.elim (h.ne hh)⟩
    have H := hc.isClosed
    have hm : (-1/(1-α):ℝ) ∈ closure (Ioi (-1/(1-α))) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
    rw [H.closure_eq] at hm
    simp at hm
  · rw [arcRange_eq_univ]
    exact ⟨fun _ => rfl,fun _ => completeSpace_iff_isComplete_univ.mp (inferInstance : CompleteSpace ℝ)⟩
  · rw [arcRange_eq_Iio α h]
    refine ⟨fun hc => False.elim ?_,fun hh => False.elim (h.ne' hh)⟩
    have H := hc.isClosed
    have hm : (1/(α-1):ℝ) ∈ closure (Iio (1/(α-1))) := by rw [closure_Iio]; exact mem_Iic.mpr le_rfl
    rw [H.closure_eq] at hm
    simp at hm

/-- Limits at both ends for the logarithmic complete metric. -/
theorem arc_one_limits :
    Tendsto (arc 1) (𝓝[>] 0) atBot ∧ Tendsto (arc 1) atTop atTop := by
  rw [show arc 1 = Real.log by funext t; simp [arc]]
  exact ⟨Real.tendsto_log_nhdsGT_zero,Real.tendsto_log_atTop⟩

theorem arc_lt_one_limits (α : ℝ) (h : α<1) :
    Tendsto (arc α) (𝓝[>] 0) (𝓝 (-1/(1-α))) ∧ Tendsto (arc α) atTop atTop := by
  have hf : arc α = (fun x : ℝ => (x^(1-α)-1)/(1-α)) := by
    funext x
    simp [arc,h.ne]
  rw [hf]
  have hp : 0<1-α := sub_pos.mpr h
  have H := (Real.continuousAt_rpow_const 0 (1-α) (Or.inr hp.le)).continuousWithinAt
    (s:=Ioi (0:ℝ))
  change Tendsto (fun x : ℝ => x^(1-α)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(1-α))) at H
  rw [Real.zero_rpow hp.ne'] at H
  constructor
  · convert (H.sub_const 1).div_const (1-α) using 1
    norm_num
  · have H := (tendsto_rpow_atTop hp)
    exact ((tendsto_atTop_add_const_right _ (-1:ℝ) H).atTop_div_const hp).congr' (by
      filter_upwards with x; ring)

theorem arc_gt_one_limits (α : ℝ) (h : 1<α) :
    Tendsto (arc α) (𝓝[>] 0) atBot ∧ Tendsto (arc α) atTop (𝓝 (1/(α-1))) := by
  have hf : arc α = (fun x : ℝ => (x^(1-α)-1)/(1-α)) := by
    funext x
    simp [arc,h.ne']
  rw [hf]
  have hp : 1-α<0 := sub_neg.mpr h
  constructor
  · exact ((tendsto_atTop_add_const_right _ (-1:ℝ) (tendsto_rpow_neg_nhdsGT_zero hp)).atTop_div_const_of_neg hp).congr' (by
      filter_upwards with x; ring)
  · have H := tendsto_rpow_neg_atTop (sub_pos.mpr h)
    rw [show -(α-1)=1-α by ring] at H
    convert (H.sub_const 1).div_const (1-α) using 1
    congr 1
    field_simp [sub_ne_zero.mpr h.ne',sub_ne_zero.mpr h.ne]
    ring


/-- The same genuine positive half-line in the book's Euclidean model,
where the previously constructed Levi-Civita connection is available. -/
def rayDomain : Opens Line := realDomain positiveRay
instance rayDomain_nonempty : Nonempty ↥rayDomain :=
  ⟨⟨EuclideanSpace.single 0 1,by change 0<(EuclideanSpace.single 0 (1:ℝ) : Line) 0; simp⟩⟩

theorem domain_pos (p : ↥rayDomain) : 0<(p:Line) 0 := p.property

def powerScalar (α : ℝ) : Scalar rayDomain := by
  refine ⟨fun p => ((p:Line) 0)^(-α),?_⟩
  have H : ContDiffOn ℝ ∞ (fun x : ℝ => x^(-α)) (Ioi 0) :=
    fun x hx => (Real.contDiffAt_rpow_const_of_ne (show 0<x from hx).ne').contDiffWithinAt
  have H' := H.contMDiffOn.comp (xCoord rayDomain).contMDiff.contMDiffOn
    (s:=univ) (fun p _ => domain_pos p)
  exact contMDiffOn_univ.mp H'

theorem powerScalar_pos (α : ℝ) (p : ↥rayDomain) : 0<powerScalar α p :=
  Real.rpow_pos_of_pos (domain_pos p) _

def actualPowerMetric (α : ℝ) : Metric rayDomain :=
  lineMetric (powerScalar α) (powerScalar_pos α)

theorem actualPowerMetric_read (α : ℝ) (p : ↥rayDomain) (v w : Tangent Line p) :
    (actualPowerMetric α).bilinear p v w = ((p:Line) 0)^(-2*α)*(lineDx p v*lineDx p w) := by
  change lineTensor (powerScalar α) p v w = _
  rw [lineTensor_reading]
  change (((p:Line) 0)^(-α))^2*_ = _
  rw [pow_two,← Real.rpow_add (domain_pos p)]
  congr 2
  ring

theorem powerScalar_partial (α : ℝ) (p : ↥rayDomain) :
    partialD 0 (powerScalar α) p = (-α)*((p:Line) 0)^(-α-1) := by
  have H : chartFunction (powerScalar α) =ᶠ[𝓝 (p:Line)] fun x : Line => (x 0)^(-α) := by
    filter_upwards [rayDomain.isOpen.mem_nhds p.property] with x hx
    have ht : x ∈ (coordinates rayDomain).target := by rwa [coordinates_target]
    change (((coordinates rayDomain).symm x : Line) 0)^(-α) = _
    rw [← coordinates_apply ((coordinates rayDomain).symm x),(coordinates rayDomain).right_inv ht]
  change fderiv ℝ (chartFunction (powerScalar α)) (p:Line) _ = _
  rw [H.fderiv_eq]
  have Hd := (Real.hasDerivAt_rpow_const (x:=(p:Line) 0) (p:= -α) (Or.inl (domain_pos p).ne')).hasFDerivAt.comp
    (p:Line) (EuclideanSpace.proj (0:Fin 1) : Line →L[ℝ] ℝ).hasFDerivAt
  change (fderiv ℝ ((fun x : ℝ => x^(-α)) ∘ (EuclideanSpace.proj (0:Fin 1) : Line →L[ℝ] ℝ)) (p:Line)) _ = _
  rw [Hd.fderiv,ContinuousLinearMap.comp_apply]
  simp

/-- The actual Christoffel coefficient Γ=-α/x of the given metric. -/
theorem power_christoffel (α : ℝ) (k i j : Fin 1) (p : ↥rayDomain) :
    christoffel (actualPowerMetric α) k i j p = -α/((p:Line) 0) := by
  have hk : k=0 := Subsingleton.elim _ _
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst k; subst i; subst j
  have H := line_christoffel (powerScalar α) (powerScalar_pos α)
  change coefficients (leviCivita (actualPowerMetric α)) 0 0 0 = _ at H
  rw [leviCivita_coefficients] at H
  rw [H]
  change partialD 0 (powerScalar α) p * (powerScalar α p)⁻¹ = _
  rw [powerScalar_partial]
  change (-α)*((p:Line) 0)^(-α-1)*(((p:Line) 0)^(-α))⁻¹ = _
  rw [Real.rpow_sub_one (domain_pos p).ne']
  field_simp [(domain_pos p).ne', (Real.rpow_pos_of_pos (domain_pos p) (-α)).ne']

variable {J : Opens ℝ}
def xPath (γ : C2Curve rayDomain J) (t : ℝ) : ℝ := γ.x t 0

theorem xPath_pos (γ : C2Curve rayDomain J) (t : J) : 0<xPath γ t :=
  γ.maps t.property

theorem xPath_smooth (γ : C2Curve rayDomain J) : ContDiffOn ℝ 2 (xPath γ) J :=
  (contDiffOn_piLp 2).mp γ.c2 0

theorem power_equation (α : ℝ) (γ : C2Curve rayDomain J) :
    IsGeodesic (actualPowerMetric α) γ ↔ ∀ t : ↥J,
      deriv (deriv (xPath γ)) t + (-α / xPath γ t)*(deriv (xPath γ) t)^2 = 0 := by
  rw [geodesic_ordinary_equation]
  constructor
  · intro H t
    simpa [Fin.sum_univ_one,power_christoffel,xPath,pow_two,point,mul_assoc] using H t 0
  · intro H t k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    simpa [Fin.sum_univ_one,power_christoffel,xPath,pow_two,point,mul_assoc] using H t

def arcPath (α : ℝ) (γ : C2Curve rayDomain J) (t : ℝ) : ℝ := arc α (xPath γ t)

theorem arcPath_smooth (α : ℝ) (γ : C2Curve rayDomain J) :
    ContDiffOn ℝ 2 (arcPath α γ) J :=
  ((arc_smooth α).of_le (show (2:WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp (xPath_smooth γ) (fun t ht => xPath_pos γ ⟨t,ht⟩)

theorem xPath_hasDeriv (γ : C2Curve rayDomain J) (t : J) :
    HasDerivAt (xPath γ) (deriv (xPath γ) t) t :=
  (((xPath_smooth γ).contDiffAt (J.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

theorem xPath_second_hasDeriv (γ : C2Curve rayDomain J) (t : J) :
    HasDerivAt (deriv (xPath γ)) (deriv (deriv (xPath γ)) t) t :=
  ((((xPath_smooth γ).deriv_of_isOpen J.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)).contDiffAt
    (J.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

theorem arcPath_first (α : ℝ) (γ : C2Curve rayDomain J) (t : J) :
    HasDerivAt (arcPath α γ) ((xPath γ t)^(-α)*deriv (xPath γ) t) t :=
  (arc_hasDeriv α (xPath_pos γ t)).comp (t:ℝ) (xPath_hasDeriv γ t)

theorem arcPath_second (α : ℝ) (γ : C2Curve rayDomain J) (t : J) :
    deriv (deriv (arcPath α γ)) t =
      (xPath γ t)^(-α)*(deriv (deriv (xPath γ)) t+(-α/xPath γ t)*(deriv (xPath γ) t)^2) := by
  have he : deriv (arcPath α γ) =ᶠ[𝓝 (t:ℝ)]
      (fun s => (xPath γ s)^(-α)*deriv (xPath γ) s) := by
    filter_upwards [J.isOpen.mem_nhds t.property] with s hs
    exact (arcPath_first α γ ⟨s,hs⟩).deriv
  rw [he.deriv_eq]
  have HD := (Real.hasDerivAt_rpow_const (x:=xPath γ t) (p:= -α) (Or.inl (xPath_pos γ t).ne')).comp
    (t:ℝ) (xPath_hasDeriv γ t)
  have H := (HD.mul (xPath_second_hasDeriv γ t)).deriv
  change deriv (fun s => (xPath γ s)^(-α)*deriv (xPath γ) s) t = _ at H
  rw [H,Real.rpow_sub_one (xPath_pos γ t).ne']
  simp only [Function.comp_apply]
  ring

/-- Exact equivalence between the actual Levi-Civita equation for the given
metric and affine arclength-coordinate evolution. -/
theorem power_geodesic_iff_affineODE (α : ℝ) (γ : C2Curve rayDomain J) :
    IsGeodesic (actualPowerMetric α) γ ↔ ∀ t : J, deriv (deriv (arcPath α γ)) t=0 := by
  rw [power_equation]
  constructor
  · intro H t
    rw [arcPath_second,H t,mul_zero]
  · intro H t
    exact (mul_eq_zero.mp ((arcPath_second α γ t).symm.trans (H t))).resolve_left
      (Real.rpow_pos_of_pos (xPath_pos γ t) _).ne'

theorem affine_solution (α : ℝ) (γ : C2Curve rayDomain J)
    (hγ : IsGeodesic (actualPowerMetric α) γ) (hJ : (J:Set ℝ).OrdConnected)
    (h0 : (0:ℝ)∈J) :
    ∀ t∈J, arcPath α γ t = arcPath α γ 0 + deriv (arcPath α γ) 0*t := by
  have hd := (arcPath_smooth α γ).deriv_of_isOpen J.isOpen (show (1:WithTop ℕ∞)+1≤2 by norm_num)
  obtain ⟨d,hd'⟩ := J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
    (fun t ht => ((hd.contDiffAt (J.isOpen.mem_nhds ht)).differentiableAt (by norm_num)).differentiableWithinAt)
    (fun t ht => (power_geodesic_iff_affineODE α γ).mp hγ ⟨t,ht⟩)
  let F := fun t : ℝ => arcPath α γ t-d*t
  have HF (t : J) : HasDerivAt F 0 t := by
    have H := ((arcPath_smooth α γ).contDiffAt (J.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)
    have H' := H.hasDerivAt.sub ((hasDerivAt_const (t:ℝ) d).mul (hasDerivAt_id' (t:ℝ)))
    rw [hd' t t.property] at H'
    convert H' using 1
    ring
  obtain ⟨e,he⟩ := J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
    (fun t ht => (HF ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => (HF ⟨t,ht⟩).deriv)
  intro t ht
  have H := (he t ht).trans (he 0 h0).symm
  change arcPath α γ t-d*t=arcPath α γ 0-d*0 at H
  rw [hd' 0 h0]
  linarith


/-- True affine arc-coordinate solution with original coordinate initial
velocity b at the actual positive point p. -/
def state (α : ℝ) (p : Pos) (b t : ℝ) : ℝ :=
  coord α p + p.val^(-α)*b*t

def timeDomain (α : ℝ) (p : Pos) (b : ℝ) : Opens ℝ :=
  ⟨state α p b ⁻¹' (arcRange α), (arcRange α).isOpen.preimage
    (continuous_const.add (continuous_const.mul continuous_id))⟩

theorem timeDomain_zero (α : ℝ) (p : Pos) (b : ℝ) : (0:ℝ) ∈ timeDomain α p b := by
  change state α p b 0 ∈ arcRange α
  simpa [state,coord] using arc_maps α p.property

theorem timeDomain_connected (α : ℝ) (p : Pos) (b : ℝ) :
    (timeDomain α p b : Set ℝ).OrdConnected := by
  apply Convex.ordConnected
  intro x hx y hy a d ha hd hab
  change state α p b (a • x+d • y) ∈ arcRange α
  have H := arcRange_convex α hx hy ha hd hab
  convert H using 1
  simp [state,smul_eq_mul]
  linear_combination (coord α p)*(-hab)

def solutionRaw (α : ℝ) (p : Pos) (b t : ℝ) : ℝ :=
  arcInv α (state α p b t)

theorem solutionRaw_pos (α : ℝ) (p : Pos) (b : ℝ) {t : ℝ}
    (ht : t∈timeDomain α p b) : 0<solutionRaw α p b t := arcInv_pos α ht

theorem solutionRaw_smooth (α : ℝ) (p : Pos) (b : ℝ) :
    ContDiffOn ℝ 2 (solutionRaw α p b) (timeDomain α p b) := by
  have hs : ContDiff ℝ 2 (state α p b) := contDiff_const.add (contDiff_const.mul contDiff_id)
  exact ((arcInv_smooth α).of_le (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).comp
    hs.contDiffOn (fun _ ht => ht)

/-- Actual C² geodesic candidate on exactly the largest legitimate open
parameter interval with the stated initial data. -/
def maximalCurve (α : ℝ) (p : Pos) (b : ℝ) :
    C2Curve rayDomain (timeDomain α p b) where
  x t := EuclideanSpace.single 0 (solutionRaw α p b t)
  maps := by
    intro t ht
    change 0<(EuclideanSpace.single 0 (solutionRaw α p b t) : Line) 0
    simpa using solutionRaw_pos α p b ht
  c1 := by
    apply (contDiffOn_piLp 2).mpr
    intro k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    simpa using (solutionRaw_smooth α p b).of_le (show (1:WithTop ℕ∞)≤2 by norm_num)
  c2 := by
    apply (contDiffOn_piLp 2).mpr
    intro k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    simpa using solutionRaw_smooth α p b

theorem maximal_xPath (α : ℝ) (p : Pos) (b t : ℝ) :
    xPath (maximalCurve α p b) t = solutionRaw α p b t := by
  simp [xPath,maximalCurve]

theorem maximal_arcPath (α : ℝ) (p : Pos) (b : ℝ) {t : ℝ}
    (ht : t∈timeDomain α p b) :
    arcPath α (maximalCurve α p b) t = state α p b t := by
  rw [arcPath,maximal_xPath,solutionRaw,arc_right_inv α ht]

theorem maximal_arcDeriv (α : ℝ) (p : Pos) (b : ℝ) (t : timeDomain α p b) :
    deriv (arcPath α (maximalCurve α p b)) t = p.val^(-α)*b := by
  have he : arcPath α (maximalCurve α p b) =ᶠ[𝓝 (t:ℝ)] state α p b := by
    filter_upwards [(timeDomain α p b).isOpen.mem_nhds t.property] with u hu
    exact maximal_arcPath α p b hu
  rw [he.deriv_eq]
  have Hd : HasDerivAt (state α p b) (p.val^(-α)*b) t := by
    simpa [state] using ((hasDerivAt_const (t:ℝ) (coord α p)).add
      ((hasDerivAt_const (t:ℝ) (p.val^(-α)*b)).mul (hasDerivAt_id' (t:ℝ))))
  exact Hd.deriv

theorem maximal_geodesic (α : ℝ) (p : Pos) (b : ℝ) :
    IsGeodesic (actualPowerMetric α) (maximalCurve α p b) := by
  rw [power_geodesic_iff_affineODE]
  intro t
  have H : deriv (arcPath α (maximalCurve α p b)) =ᶠ[𝓝 (t:ℝ)] (fun _ => p.val^(-α)*b) := by
    filter_upwards [(timeDomain α p b).isOpen.mem_nhds t.property] with u hu
    exact maximal_arcDeriv α p b ⟨u,hu⟩
  rw [H.deriv_eq,deriv_const]

theorem maximal_initial (α : ℝ) (p : Pos) (b : ℝ) :
    xPath (maximalCurve α p b) 0=p.val ∧ deriv (xPath (maximalCurve α p b)) 0=b := by
  have hp0 : xPath (maximalCurve α p b) 0=p.val := by
    rw [maximal_xPath,solutionRaw,state,mul_zero,add_zero,coord,arc_left_inv α p.property]
  refine ⟨hp0,?_⟩
  have H := (arcPath_first α (maximalCurve α p b)
    ⟨0,timeDomain_zero α p b⟩).deriv
  have H' := maximal_arcDeriv α p b ⟨0,timeDomain_zero α p b⟩
  change deriv (arcPath α (maximalCurve α p b)) 0 =
    (xPath (maximalCurve α p b) 0)^(-α)*deriv (xPath (maximalCurve α p b)) 0 at H
  rw [H',hp0] at H
  exact (mul_left_cancel₀ (Real.rpow_pos_of_pos p.property (-α)).ne' H).symm

/-- Every true solution of the original Levi-Civita equation with these
initial data agrees on its entire connected open domain and that domain
lies inside the explicitly constructed maximal one. -/
theorem maximal_unique (α : ℝ) (p : Pos) (b : ℝ) (γ : C2Curve rayDomain J)
    (hγ : IsGeodesic (actualPowerMetric α) γ) (hJ : (J : Set ℝ).OrdConnected)
    (h0 : (0:ℝ)∈J) (hp : xPath γ 0=p.val) (hb : deriv (xPath γ) 0=b) :
    (J:Set ℝ) ⊆ timeDomain α p b ∧ ∀ t∈J, γ.x t=(maximalCurve α p b).x t := by
  have H := affine_solution α γ hγ hJ h0
  have Hd := (arcPath_first α γ ⟨0,h0⟩).deriv
  change deriv (arcPath α γ) 0 = (xPath γ 0)^(-α)*deriv (xPath γ) 0 at Hd
  rw [hp,hb] at Hd
  have hs (t : ℝ) (ht : t∈J) : arcPath α γ t=state α p b t := by
    rw [H t ht,Hd,arcPath,hp,state,coord]
  have hi : (J:Set ℝ)⊆timeDomain α p b := by
    intro t ht
    change state α p b t ∈ arcRange α
    rw [← hs t ht]
    exact arc_maps α (xPath_pos γ ⟨t,ht⟩)
  refine ⟨hi,?_⟩
  intro t ht
  have hx : xPath γ t=solutionRaw α p b t := by
    unfold solutionRaw
    rw [← hs t ht,arcPath,arc_left_inv α (xPath_pos γ ⟨t,ht⟩)]
  ext i
  have hi0 : i=0 := Subsingleton.elim _ _
  subst i
  exact hx.trans (maximal_xPath α p b t).symm

def allTime : Opens ℝ := ⊤

/-- Geodesic completeness is the actual existence of all-time solutions
for every positive initial point and every (one-dimensional) initial
coordinate velocity. By actual maximal uniqueness this is equivalent to
all maximal domains being the full line. -/
def geodesicallyComplete (α : ℝ) : Prop :=
  ∀ (p : Pos) (b : ℝ), ∃ γ : C2Curve rayDomain allTime,
    IsGeodesic (actualPowerMetric α) γ ∧ xPath γ 0=p.val ∧ deriv (xPath γ) 0=b

theorem geodesicallyComplete_iff_domains (α : ℝ) :
    geodesicallyComplete α ↔ ∀ (p : Pos) (b : ℝ), timeDomain α p b=allTime := by
  constructor
  · intro h p b
    obtain ⟨γ,hγ,hp,hb⟩ := h p b
    have H := (maximal_unique α p b γ hγ (by change (univ:Set ℝ).OrdConnected; infer_instance)
      (by simp [allTime]) hp hb).1
    apply SetLike.coe_injective
    exact Set.eq_univ_of_univ_subset H
  · intro h p b
    have he := h p b
    have H := maximal_geodesic α p b
    have Hi := maximal_initial α p b
    let γ := maximalCurve α p b
    refine ⟨he ▸ γ, ?_⟩
    -- The cast is solely along the equality of the actual open domains.
    generalize heq : allTime = K at *
    cases he
    exact ⟨H,Hi⟩

/-- Exactly the logarithmic metric admits every initial value for all time. -/
theorem geodesicallyComplete_iff (α : ℝ) : geodesicallyComplete α ↔ α=1 := by
  rw [geodesicallyComplete_iff_domains]
  constructor
  · intro h
    by_contra hn
    let p : Pos := ⟨1,by change (0:ℝ)<1; norm_num⟩
    have H := h p 1
    have ht : (-1/(1-α):ℝ) ∈ timeDomain α p 1 := by
      rw [H]
      exact mem_univ _
    change state α p 1 (-1/(1-α)) ∈ arcRange α at ht
    rw [arcRange_mem,state,coord,show p.val=1 from rfl,arc_one,Real.one_rpow,one_mul,one_mul,zero_add] at ht
    have hz : 1+(1-α)*(-1/(1-α))=0 := by field_simp [sub_ne_zero.mpr (Ne.symm hn)]; ring
    rw [hz] at ht
    exact lt_irrefl _ ht
  · rintro rfl p b
    apply SetLike.coe_injective
    ext t
    change state 1 p b t ∈ arcRange 1 ↔ t ∈ (univ:Set ℝ)
    rw [arcRange_mem]
    simp


/-- The coordinate b is precisely the component of the genuine actual
initial tangent in the book's curve-quotient tangent space. -/
theorem actual_arc_speed (α : ℝ) (γ : C2Curve rayDomain J) (t : J) :
    speed (actualPowerMetric α) γ.toC1Curve t = |deriv (arcPath α γ) t| := by
  rw [speed,speedSquared_actual,actualPowerMetric_read]
  have H : lineDx (point γ.toC1Curve t) (curveVelocity γ.toC1Curve t) = deriv (xPath γ) t := by
    rw [lineDx_coord,MathLibrary.DifferentialGeometry.CotangentOneForms.dx_component]
    have H := velocity_reading γ.toC1Curve t 0
    rw [tangent_reading] at H
    exact H.trans (ordinary_velocity γ.toC1Curve t 0).symm
  rw [H,(arcPath_first α γ t).deriv]
  change Real.sqrt ((xPath γ t)^(-2*α)*(deriv (xPath γ) t*deriv (xPath γ) t)) = _
  have He : (xPath γ t)^(-2*α) = (xPath γ t)^(-α)*(xPath γ t)^(-α) := by
    rw [← Real.rpow_add (xPath_pos γ t)]; congr 1; ring
  rw [He]
  rw [show xPath γ t ^ (-α) * xPath γ t ^ (-α) * (deriv (xPath γ) t * deriv (xPath γ) t) =
      (xPath γ t ^ (-α)*deriv (xPath γ) t)^2 by ring,Real.sqrt_sq_eq_abs]

def onePoint : Pos := ⟨1,by change (0:ℝ)<1; norm_num⟩

theorem finite_left_end (α : ℝ) (h : α<1) :
    (timeDomain α onePoint (-1) : Set ℝ) = Iio (1/(1-α)) := by
  ext t
  change state α onePoint (-1) t∈arcRange α ↔ _
  rw [arcRange_mem,state,coord,show onePoint.val=1 from rfl,arc_one,Real.one_rpow]
  change 0<1+(1-α)*(0+1*(-1)*t) ↔ t<1/(1-α)
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro H <;> nlinarith

theorem finite_right_end (α : ℝ) (h : 1<α) :
    (timeDomain α onePoint 1 : Set ℝ) = Iio (1/(α-1)) := by
  ext t
  change state α onePoint 1 t∈arcRange α ↔ _
  rw [arcRange_mem,state,coord,show onePoint.val=1 from rfl,arc_one,Real.one_rpow]
  change 0<1+(1-α)*(0+1*1*t) ↔ t<1/(α-1)
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro H <;> nlinarith

theorem finite_left_unit_speed (α : ℝ) (t : timeDomain α onePoint (-1)) :
    speed (actualPowerMetric α) (maximalCurve α onePoint (-1)).toC1Curve t = 1 := by
  rw [actual_arc_speed,maximal_arcDeriv]
  norm_num [onePoint]

theorem finite_right_unit_speed (α : ℝ) (t : timeDomain α onePoint 1) :
    speed (actualPowerMetric α) (maximalCurve α onePoint 1).toC1Curve t = 1 := by
  rw [actual_arc_speed,maximal_arcDeriv]
  norm_num [onePoint]

/-- The real length of a finite partition is independent of the chosen
subdivision: endpoints have zero measure and within derivatives agree
with ordinary derivatives on every open piece. -/
def fullRaySpeed (α : ℝ) (γ : ℝ → Pos) (t : ℝ) : ℝ :=
  |deriv (coord α ∘ γ) t|

theorem piece_full_eq (α : ℝ) {γ : ℝ → Pos} {a b : ℝ} :
    EqOn (pieceSpeed α γ a b) (fullRaySpeed α γ) (Ioo a b) := by
  intro t ht
  unfold pieceSpeed fullRaySpeed
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

theorem piece_full_integral (α : ℝ) {γ : ℝ → Pos} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 γ (Icc a b)) :
    IntervalIntegrable (fullRaySpeed α γ) volume a b ∧
      pieceLength α γ a b = ∫ t in a..b, fullRaySpeed α γ t := by
  have hI : IntegrableOn (pieceSpeed α γ a b) (Icc a b) volume :=
    ((coordPath_smooth α hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).abs.integrableOn_compact isCompact_Icc
  have hI' : IntegrableOn (fullRaySpeed α γ) (Ioo a b) volume :=
    (hI.mono_set Ioo_subset_Icc_self).congr_fun (piece_full_eq α) measurableSet_Ioo
  have hI'' : IntegrableOn (fullRaySpeed α γ) (Icc a b) volume := by
    unfold IntegrableOn at hI' ⊢
    rwa [← restrict_Ioo_eq_restrict_Icc]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hI'',?_⟩
  unfold pieceLength
  rw [intervalIntegral.integral_of_le hab.le,← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (piece_full_eq α)

theorem powerLength_full_integral (α : ℝ) {γ : ℝ → Pos} {a b : ℝ}
    (P : FinitePieces (E:=ℝ) γ a b) :
    IntervalIntegrable (fullRaySpeed α γ) volume a b ∧
      powerLength α P = ∫ t in a..b, fullRaySpeed α γ t := by
  induction P with
  | nil => simp [powerLength]
  | @cons a b c hab hγ tail ih =>
      obtain ⟨hI,hL⟩ := piece_full_integral α hab hγ
      refine ⟨hI.trans ih.1,?_⟩
      rw [powerLength,hL,ih.2,intervalIntegral.integral_add_adjacent_intervals hI ih.1]

theorem powerLength_partition_independent (α : ℝ) {γ : ℝ → Pos} {a b : ℝ}
    (P Q : FinitePieces (E:=ℝ) γ a b) : powerLength α P=powerLength α Q :=
  (powerLength_full_integral α P).2.trans (powerLength_full_integral α Q).2.symm


end
end MathLibrary.DifferentialGeometry.PowerRayCompleteness

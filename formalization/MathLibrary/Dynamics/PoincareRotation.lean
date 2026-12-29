import MathLibrary.Dynamics.PoincareReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Filter
open scoped Topology
namespace MathLibrary.Dynamics
noncomputable section

/-- Euclidean radius in the Cartesian coordinate plane. The ambient product
norm is only used for calculus; this is the stipulated Euclidean radius. -/
def planarRadius (x : ℝ × ℝ) : ℝ := Real.sqrt (x.1^2+x.2^2)
def rotationAnnulus (ρ : ℝ) : Set (ℝ × ℝ) :=
  {x | 1-ρ < planarRadius x ∧ planarRadius x < 1+ρ}
def planarJ (x : ℝ × ℝ) : ℝ × ℝ := (-x.2,x.1)
def rotatePlane (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (x.1*Real.cos t-x.2*Real.sin t, x.1*Real.sin t+x.2*Real.cos t)

theorem planarRadius_continuous : Continuous planarRadius :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

theorem rotatePlane_radius (x : ℝ × ℝ) (t : ℝ) :
    planarRadius (rotatePlane x t) = planarRadius x := by
  unfold planarRadius rotatePlane
  congr 1
  calc
    (x.1 * Real.cos t - x.2 * Real.sin t)^2 +
      (x.1 * Real.sin t + x.2 * Real.cos t)^2 =
      (x.1^2+x.2^2)*(Real.sin t^2+Real.cos t^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem rotatePlane_add (x : ℝ × ℝ) (s t : ℝ) :
    rotatePlane (rotatePlane x s) t = rotatePlane x (s+t) := by
  apply Prod.ext <;> simp [rotatePlane,Real.cos_add,Real.sin_add] <;> ring

theorem rotatePlane_velocity (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (rotatePlane x) (planarJ (rotatePlane x t)) t := by
  unfold rotatePlane planarJ
  have h : HasDerivAt
      (fun t => (x.1*Real.cos t-x.2*Real.sin t,x.1*Real.sin t+x.2*Real.cos t))
      (x.1 * -Real.sin t-x.2*Real.cos t,x.1*Real.cos t+x.2 * -Real.sin t) t :=
    (((Real.hasDerivAt_cos t).const_mul x.1).sub
      ((Real.hasDerivAt_sin t).const_mul x.2)).prodMk
      (((Real.hasDerivAt_sin t).const_mul x.1).add
      ((Real.hasDerivAt_cos t).const_mul x.2))
  convert h using 1; apply Prod.ext <;> simp <;> ring

/-- Actual globally defined time evolution on the annulus (not merely a
polar ansatz); the domain is the full real time line at every annular state. -/
def rigidAnnulusFlow (ρ : ℝ) : C1LocalFlow (rotationAnnulus ρ) planarJ where
  domain := rotationAnnulus ρ ×ˢ univ
  curve z := rotatePlane z.1 z.2
  open_domain := (isOpen_lt continuous_const planarRadius_continuous).inter
    (isOpen_lt planarRadius_continuous continuous_const) |>.prod isOpen_univ
  smooth := by
    have hc : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.cos z.2) :=
      Real.contDiff_cos.comp contDiff_snd
    have hs : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.sin z.2) :=
      Real.contDiff_sin.comp contDiff_snd
    have hx : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hy : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.2) :=
      contDiff_snd.comp contDiff_fst
    exact (((hx.mul hc).sub (hy.mul hs)).prodMk ((hx.mul hs).add (hy.mul hc))).contDiffOn
  range_mem := by
    intro z hz
    simpa [rotationAnnulus,rotatePlane_radius] using hz.1
  initial_mem := fun x hx => ⟨hx,mem_univ _⟩
  initial := by intro x hx; simp [rotatePlane]
  time_ordConnected := by
    intro x hx
    have : {t : ℝ | (x,t) ∈ rotationAnnulus ρ ×ˢ univ} = univ := by ext; simp [hx]
    rw [this]
    exact ordConnected_univ
  velocity := fun x t _ => rotatePlane_velocity x t
  translate_domain := by
    intro x s h t
    simp [rotationAnnulus,rotatePlane_radius]
  translate_value := fun x s t _ _ => rotatePlane_add x s t

theorem rotatePlane_full_turn (x : ℝ × ℝ) : rotatePlane x (2*Real.pi) = x := by
  simp [rotatePlane,Real.cos_two_pi,Real.sin_two_pi]

theorem planar_touch_reflect (s : ℝ) :
    rotatePlane (1,s) (2*Real.pi-2*Real.arctan s) = (1,-s) := by
  have hpos : 0 < 1+s^2 := by positivity
  have hroot : 0 < Real.sqrt (1+s^2) := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt (1+s^2)^2 = 1+s^2 := Real.sq_sqrt hpos.le
  have hc : Real.cos (2*Real.arctan s) = (1-s^2)/(1+s^2) := by
    rw [Real.cos_two_mul,Real.cos_arctan]
    field_simp [ne_of_gt hroot,ne_of_gt hpos]
    nlinarith [sq_nonneg s]
  have hs : Real.sin (2*Real.arctan s) = 2*s/(1+s^2) := by
    rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
    field_simp [ne_of_gt hroot,ne_of_gt hpos]
    rw [hsq]
  apply Prod.ext
  · simp [rotatePlane,Real.cos_sub,Real.sin_sub,Real.cos_two_pi,Real.sin_two_pi,hc,hs]
    field_simp [ne_of_gt hpos]
    ring
  · simp [rotatePlane,Real.cos_sub,Real.sin_sub,Real.cos_two_pi,Real.sin_two_pi,hc,hs]
    field_simp [ne_of_gt hpos]
    ring

def touchSegment (η : ℝ) : Set (ℝ × ℝ) := {x | x.1=1 ∧ |x.2|<η}

theorem touchSegment_inside (ρ η : ℝ) (hρ : 0<ρ) (hη : η≤ρ) :
    touchSegment η ⊆ rotationAnnulus ρ := by
  intro x hx
  rcases hx with ⟨h1,h2⟩
  have hr : 0≤planarRadius x := Real.sqrt_nonneg _
  have hs : planarRadius x ^2 = 1+x.2^2 := by
    unfold planarRadius
    rw [Real.sq_sqrt (by positivity),h1]
    ring
  have ht : |x.2|<ρ := h2.trans_le hη
  have hb : x.2^2<ρ^2 := by
    rw [← sq_abs x.2]
    exact pow_lt_pow_left₀ ht (abs_nonneg _) (by decide)
  change 1-ρ < planarRadius x ∧ planarRadius x < 1+ρ
  constructor <;> nlinarith

/-- Math Workspace anchor: h-bd7c32efb6ec2689
The concrete tangency counterexample has an actual annular flow and a
constant-period branch, but every pair of open neighborhoods of state
and period contains two distinct positive hits on the same short section. -/
theorem poincare_tangency_counterexample (ρ η : ℝ)
    (hρ : 0<ρ) (_hρ1 : ρ<1) (hη : 0<η) (hηρ : η≤ρ) :
    (1,0) ∈ rotationAnnulus ρ ∧
    planarJ (1,0) = (0,1) ∧
    fderiv ℝ (fun x : ℝ × ℝ => x.1-1) (1,0) (planarJ (1,0)) = 0 ∧
    (∀ x ∈ touchSegment η, (x,2*Real.pi) ∈ (rigidAnnulusFlow ρ).domain ∧
      (rigidAnnulusFlow ρ).curve (x,2*Real.pi)=x) ∧
    ∀ N : Set (ℝ × ℝ), ∀ I : Set ℝ, IsOpen N → (1,0)∈N →
      IsOpen I → 2*Real.pi∈I →
      ∃ s : ℝ, 0<s ∧ (1,s)∈N ∧ (1,s)∈touchSegment η ∧
        (1,-s)∈N ∧ (1,-s)∈touchSegment η ∧
        (2*Real.pi-2*Real.arctan s)∈I ∧
        0<2*Real.pi-2*Real.arctan s ∧
        2*Real.pi-2*Real.arctan s≠2*Real.pi ∧
        ((1,s),2*Real.pi-2*Real.arctan s)∈(rigidAnnulusFlow ρ).domain ∧
        (rigidAnnulusFlow ρ).curve ((1,s),2*Real.pi-2*Real.arctan s)=(1,-s) := by
  have hsub := touchSegment_inside ρ η hρ hηρ
  have hpS : (1,0) ∈ touchSegment η := by simp [touchSegment,hη]
  refine ⟨hsub hpS,by norm_num [planarJ],?_,?_,?_⟩
  · have hd : HasFDerivAt (fun x : ℝ × ℝ => x.1-1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (1,0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const 1
    rw [hd.fderiv]
    simp [planarJ]
  · intro x hx
    exact ⟨⟨hsub hx,mem_univ _⟩,rotatePlane_full_turn x⟩
  · intro N I hN hp hI hT
    let q : ℝ → ℝ × ℝ := fun s => (1,s)
    let q' : ℝ → ℝ × ℝ := fun s => (1,-s)
    let u : ℝ → ℝ := fun s => 2*Real.pi-2*Real.arctan s
    have hq : Continuous q := continuous_const.prodMk continuous_id
    have hq' : Continuous q' := continuous_const.prodMk continuous_neg
    have hu : Continuous u := continuous_const.sub (continuous_const.mul Real.continuous_arctan)
    have e1 : ∀ᶠ s in 𝓝 (0:ℝ), q s∈N :=
      hq.continuousAt.eventually_mem (hN.mem_nhds hp)
    have e2 : ∀ᶠ s in 𝓝 (0:ℝ), q' s∈N :=
      hq'.continuousAt.eventually_mem (hN.mem_nhds (by simpa [q'] using hp))
    have e3 : ∀ᶠ s in 𝓝 (0:ℝ), u s∈I :=
      hu.continuousAt.eventually_mem (hI.mem_nhds (by simpa [u] using hT))
    have e4 : ∀ᶠ s : ℝ in 𝓝 0, |s|<η :=
      continuous_abs.continuousAt.eventually_lt continuous_const.continuousAt (by simpa using hη)
    have e5 : ∀ᶠ s : ℝ in 𝓝 0, 0<u s :=
      continuous_const.continuousAt.eventually_lt hu.continuousAt (by simp [u,Real.pi_pos])
    haveI : NeBot (𝓝[Ioi (0:ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
    have e6 : ∀ᶠ s in 𝓝[Ioi (0:ℝ)] 0, 0<s := self_mem_nhdsWithin
    obtain ⟨s,hs,ha,hb,hc,hd,he⟩ := (e6.and
      ((e1.and (e2.and (e3.and (e4.and e5)))).filter_mono nhdsWithin_le_nhds)).exists
    have hS : q s∈touchSegment η := ⟨rfl,hd⟩
    have hS' : q' s∈touchSegment η := ⟨rfl,by simpa [q'] using hd⟩
    refine ⟨s,hs,ha,hS,hb,hS',hc,he,?_,⟨hsub hS,mem_univ _⟩,planar_touch_reflect s⟩
    have := Real.arctan_pos.mpr hs
    linarith
end
end MathLibrary.Dynamics

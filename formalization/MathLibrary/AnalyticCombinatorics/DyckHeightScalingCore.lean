import MathLibrary.AnalyticCombinatorics.BoundedDyckSineSpectrum
import MathLibrary.AnalyticCombinatorics.BoundedDyckNearFullWallExercise
import MathLibrary.AnalyticCombinatorics.ParityRestrictedCycles
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace MathLibrary.AnalyticCombinatorics
open Filter Finset
open scoped Topology
noncomputable section

/-- The actual integer cap for half-length n and normalized height x. Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckHeightRoof (n : ℕ) (x : ℝ) : ℕ := ⌊x*Real.sqrt (n:ℝ)⌋₊

/-- Actual uniform finite-law probability (the number of capped paths
divided by the number of all paths of semilength n). Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckHeightFiniteCDF (n : ℕ) (x : ℝ) : ℝ :=
  (boundedDyckCount n (dyckHeightRoof n x):ℝ)/(catalan n:ℝ)

/-- This is literally the normalized maximum-height event: the bound
on the height is checked at every prefix of an actual Dyck word. Math Workspace anchor: h-ca1a285f3e1db72b -/
def DyckHeightScaledEvent (n : ℕ) (x : ℝ) :=
  {p : DyckWord // p.semilength=n ∧
    ∀ i : ℕ,(boundedDyckHeight p i:ℝ)/Real.sqrt (n:ℝ)≤x}

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckHeightScaledEventEquiv (n : ℕ) (x : ℝ) (hn : 0<n) (hx : 0<x) :
    DyckHeightScaledEvent n x ≃ BoundedDyckWord n (dyckHeightRoof n x) := by
  have hs : 0<Real.sqrt (n:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h (p:DyckWord) : (∀ i:ℕ,(boundedDyckHeight p i:ℝ)/Real.sqrt (n:ℝ)≤x) ↔
      boundedDyckCap p (dyckHeightRoof n x):=by
    rw [boundedDyckCap_iff]
    unfold dyckHeightRoof
    constructor
    · intro h i
      exact Nat.le_floor ((div_le_iff₀ hs).1 (h i))
    · intro h i
      exact (div_le_iff₀ hs).2 ((Nat.cast_le.2 (h i)).trans (Nat.floor_le (by positivity)))
  exact
    { toFun:=fun p=>⟨p.val,p.prop.1,(h p.val).1 p.prop.2⟩
      invFun:=fun p=>⟨p.val,p.prop.1,(h p.val).2 p.prop.2⟩
      left_inv:=fun p=>Subtype.ext rfl
      right_inv:=fun p=>Subtype.ext rfl }

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightFiniteCDF_actual_event (n : ℕ) (x : ℝ) (hn : 0<n) (hx : 0<x) :
    dyckHeightFiniteCDF n x =
      (Nat.card (DyckHeightScaledEvent n x):ℝ)/
        (Nat.card {p : DyckWord // p.semilength=n}:ℝ) := by
  rw [Nat.card_congr (dyckHeightScaledEventEquiv n x hn hx),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]
  rfl

/-- Shifted sine mode index j corresponds to positive spectral index
j+1 in the textbook. Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckHeightModeAngle (h j : ℕ) : ℝ :=
  Real.pi*((j:ℝ)+1)/((h:ℝ)+2)

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckHeightFullMode (n h j : ℕ) : ℝ :=
  Real.sin (dyckHeightModeAngle h j)^2*
    (Real.cos (dyckHeightModeAngle h j)^2)^n

/-- Keep exactly one mode in each opposite-angle pair. The central
mode at π/2 vanishes for positive n. Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckHeightHalfMode (n h j : ℕ) : ℝ :=
  if 2*(j+1)<h+2 then dyckHeightFullMode n h j else 0

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightModeAngle_reflect (h j : ℕ) (hj:j≤h) :
    dyckHeightModeAngle h (h-j)=Real.pi-dyckHeightModeAngle h j := by
  unfold dyckHeightModeAngle
  rw [Nat.cast_sub hj]
  field_simp
  ring

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightFullMode_reflect (n h j : ℕ) (hj:j≤h) :
    dyckHeightFullMode n h (h-j)=dyckHeightFullMode n h j := by
  simp [dyckHeightFullMode,dyckHeightModeAngle_reflect h j hj,Real.sin_pi_sub,Real.cos_pi_sub]

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightFullMode_center (n h j : ℕ) (hn:0<n)
    (hj:2*(j+1)=h+2) : dyckHeightFullMode n h j=0 := by
  have hjR : 2*((j:ℝ)+1)=(h:ℝ)+2:=by exact_mod_cast hj
  have hθ : dyckHeightModeAngle h j=Real.pi/2:=by
    unfold dyckHeightModeAngle
    rw [show (j:ℝ)+1=((h:ℝ)+2)/2 by linarith]
    field_simp
  simp [dyckHeightFullMode,hθ,Real.cos_pi_div_two,hn.ne']

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightHalfMode_pair (n h j : ℕ) (hn:0<n) (hj:j≤h) :
    dyckHeightFullMode n h j=
      dyckHeightHalfMode n h j+dyckHeightHalfMode n h (h-j) := by
  by_cases hlow : 2*(j+1)<h+2
  · have hhigh : ¬2*(h-j+1)<h+2:=by omega
    simp [dyckHeightHalfMode,hlow,hhigh]
  · by_cases hcenter : 2*(j+1)=h+2
    · have hr : ¬2*(h-j+1)<h+2:=by omega
      simp [dyckHeightHalfMode,hlow,hr,dyckHeightFullMode_center n h j hn hcenter]
    · have hr : 2*(h-j+1)<h+2:=by omega
      simp [dyckHeightHalfMode,hlow,hr,dyckHeightFullMode_reflect n h j hj]

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightFullMode_sum_pair (n h : ℕ) (hn:0<n) :
    (∑ j∈range (h+1),dyckHeightFullMode n h j)=
      2*(∑ j∈range (h+1),dyckHeightHalfMode n h j) := by
  calc
    _ = ∑ j∈range (h+1),(dyckHeightHalfMode n h j+
        dyckHeightHalfMode n h ((h+1)-1-j)) := by
      apply sum_congr rfl
      intro j hj
      simp only [Nat.add_sub_cancel]
      exact dyckHeightHalfMode_pair n h j hn (by simp at hj; omega)
    _ = _ := by rw [sum_add_distrib,sum_range_reflect]; ring

/-- Convert the already verified full actual adjacency spectrum
to the exact paired expression in the chapter proof. Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightCount_paired (n h : ℕ) (hn:0<n) :
    (boundedDyckCount n h:ℝ)=
      (4*(4:ℝ)^n/((h:ℝ)+2))*(∑ j∈range (h+1),dyckHeightHalfMode n h j) := by
  have hspec := boundedDyckSine_spectrum n h
  have hsum : (∑ j : Fin (h+1), Real.sin (wallSineTheta h j)^2*
      wallSineEigenvalue h j^(2*n)) =
      (4:ℝ)^n*(∑ j∈range (h+1),dyckHeightFullMode n h j) := by
    rw [← Fin.sum_univ_eq_sum_range (dyckHeightFullMode n h) (h+1),mul_sum]
    apply sum_congr rfl
    intro j _
    unfold wallSineEigenvalue wallSineTheta dyckHeightFullMode dyckHeightModeAngle
    rw [mul_pow,pow_mul (2:ℝ) 2 n,pow_mul (Real.cos _) 2 n]
    norm_num
    ring
  rw [hspec,hsum,dyckHeightFullMode_sum_pair n h hn]
  ring

/-- The exact Stirling-normalized Catalan count. Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckCatalanNorm (n : ℕ) : ℝ :=
  (catalan n:ℝ)*(n:ℝ)*Real.sqrt (n:ℝ)/(4:ℝ)^n

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckCatalanNorm_tendsto :
    Tendsto dyckCatalanNorm atTop (𝓝 (1/Real.sqrt Real.pi)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun m:ℕ=>Stirling.stirlingSeq (2*m)) atTop (𝓝 (Real.sqrt Real.pi)):=
    hs.comp (tendsto_id.const_mul_atTop' (by decide : 0<(2:ℕ)))
  have hbridge := h2.div (hs.pow 2) (by positivity)
  have hlim := (tendsto_natCast_div_add_atTop (1:ℝ)).mul hbridge
  have he : 1*(Real.sqrt Real.pi/(Real.sqrt Real.pi)^2)=1/Real.sqrt Real.pi:=by
    field_simp
  rw [he] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n:ℝ)/((n:ℝ)+1)*(Stirling.stirlingSeq (2*n)/(Stirling.stirlingSeq n)^2)=dyckCatalanNorm n
  rw [←centralCycleCoefficient_stirling_bridge n hn]
  have hc : ((n:ℝ)+1)*(catalan n:ℝ)=(n.centralBinom:ℝ):=by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  unfold centralCycleCoefficient dyckCatalanNorm
  push_cast
  rw [←hc]
  field_simp

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckRoofScale (n : ℕ) (x : ℝ) : ℝ :=
  ((dyckHeightRoof n x:ℝ)+2)/Real.sqrt (n:ℝ)

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckRoofScale_tendsto (x : ℝ) (hx:0<x) :
    Tendsto (fun n:ℕ=>dyckRoofScale n x) atTop (𝓝 x) := by
  have hs : Tendsto (fun n:ℕ=>Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_nat_floor_mul_div_atTop hx.le).comp hs
  have h2 : Tendsto (fun n:ℕ=>(2:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul (2:ℝ)
  have ht:=h.add h2
  rw [add_zero] at ht
  refine ht.congr ?_
  intro n
  unfold dyckRoofScale dyckHeightRoof
  dsimp only [Function.comp_apply]
  ring

/-- Scale each retained actual mode by n; terms off its actual finite
support are zero. Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckHeightNormalizedMode (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (n:ℝ)*dyckHeightHalfMode n (dyckHeightRoof n x) j

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
def dyckHeightCDFPrefactor (n : ℕ) (x : ℝ) : ℝ :=
  4/(dyckCatalanNorm n*dyckRoofScale n x)

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightCDFPrefactor_tendsto (x : ℝ) (hx:0<x) :
    Tendsto (fun n=>dyckHeightCDFPrefactor n x) atTop (𝓝 (4*Real.sqrt Real.pi/x)) := by
  have h : Tendsto (fun n:ℕ=>(4:ℝ)/(dyckCatalanNorm n*dyckRoofScale n x)) atTop
      (𝓝 (4/(1/Real.sqrt Real.pi*x))):=
    tendsto_const_nhds.div (dyckCatalanNorm_tendsto.mul (dyckRoofScale_tendsto x hx))
    (by positivity : (1/Real.sqrt Real.pi*x)≠0)
  convert h using 1
  field_simp

/-- Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightNormalizedMode_tsum (n : ℕ) (x : ℝ) :
    (∑' j,dyckHeightNormalizedMode n x j) =
      (n:ℝ)*(∑ j∈range (dyckHeightRoof n x+1),dyckHeightHalfMode n (dyckHeightRoof n x) j) := by
  rw [tsum_eq_sum (s:=range (dyckHeightRoof n x+1))]
  · unfold dyckHeightNormalizedMode
    rw [mul_sum]
  · intro j hj
    have h : ¬2*(j+1)<dyckHeightRoof n x+2:=by
      simp at hj
      omega
    simp [dyckHeightNormalizedMode,dyckHeightHalfMode,h]

/-- Exact finite uniform event probability as a convergent finite-support
sum times a prefactor whose limit has already been proved. The
pointwise and dominated modal limit are the remaining stage. Math Workspace anchor: h-ca1a285f3e1db72b -/
theorem dyckHeightFiniteCDF_paired (n : ℕ) (x : ℝ) (hn:0<n) :
    dyckHeightFiniteCDF n x =
      dyckHeightCDFPrefactor n x*(∑' j,dyckHeightNormalizedMode n x j) := by
  have hnR:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have hc:(catalan n:ℝ)≠0:=by
    exact_mod_cast (show catalan n≠0 from by have h:=boundedDyckCatalan_positive n; omega)
  have hs : Real.sqrt (n:ℝ)≠0:=by positivity
  have hm : (dyckHeightRoof n x:ℝ)+2≠0:=by positivity
  rw [dyckHeightFiniteCDF,dyckHeightCount_paired _ _ hn,dyckHeightNormalizedMode_tsum]
  unfold dyckHeightCDFPrefactor dyckCatalanNorm dyckRoofScale
  field_simp

end
end MathLibrary.AnalyticCombinatorics

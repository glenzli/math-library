import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit graphs and local inverses

A derivative bound on one vertical slice gives a root error estimate.
The implicit-function API also gives a graph on an entire product neighborhood
with the scalar derivative formula throughout that neighborhood. The local
inverse results give quantitative bounds and local coordinates.
-/

open Filter Set
open scoped Topology NNReal

namespace MathLibrary.Analysis

/-- A strict bracket and a positive derivative lower bound yield one interior
root and bound its distance from every test point in the bracket. -/
theorem exists_unique_interval_root_with_residual_bound {f : ℝ → ℝ}
    {a b m : ℝ} (hab : a < b) (hm : 0 < m)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hlower : ∀ x ∈ Ioo a b, m ≤ deriv f x) (ha : f a < 0) (hb : 0 < f b) :
    ∃ r ∈ Ioo a b, f r = 0 ∧
      (∀ y ∈ Icc a b, f y = 0 → y = r) ∧
      (∀ y ∈ Icc a b, m * |y - r| ≤ |f y|) := by
  have step {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      m * (y - x) ≤ f y - f x := by
    exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc
      (by rwa [interior_Icc]) (by rwa [interior_Icc]) x hx y hy hxy
  have hmono : StrictMonoOn f (Icc a b) := by
    intro x hx y hy hxy
    exact sub_pos.mp ((mul_pos hm (sub_pos.mpr hxy)).trans_le (step hx hy hxy.le))
  obtain ⟨r, hr, hzero⟩ := intermediate_value_Icc hab.le hc
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  have hra : r ≠ a := fun he => ha.ne (by simpa [he] using hzero)
  have hrb : r ≠ b := fun he => hb.ne' (by simpa [he] using hzero)
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 hra.symm, lt_of_le_of_ne hr.2 hrb⟩, hzero, ?_, ?_⟩
  · intro y hy hy0
    exact hmono.injOn hy hr (hy0.trans hzero.symm)
  · intro y hy
    rcases le_total r y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hbound := step hr hy h
      rw [hzero, sub_zero] at hbound
      exact hbound.trans (le_abs_self _)
    · rw [abs_sub_comm y r, abs_of_nonneg (sub_nonneg.mpr h)]
      have hbound := step hy hr h
      rw [hzero, zero_sub] at hbound
      exact hbound.trans (neg_le_abs _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A real continuous linear map is invertible when its value on one is nonzero. -/
private theorem real_clm_isInvertible_of_apply_one_ne_zero (A : ℝ →L[ℝ] ℝ) (h : A 1 ≠ 0) :
    A.IsInvertible := by
  have hA (x : ℝ) : A x = x * A 1 := by
    simpa using A.map_smul x (1 : ℝ)
  have hbij : Function.Bijective A := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rw [hA x, hA y] at hxy
      exact mul_right_cancel₀ h hxy
    · intro y
      exact ⟨y / A 1, by rw [hA, div_mul_cancel₀ _ h]⟩
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), rfl⟩

/-- A scalar implicit equation with nonzero vertical derivative defines a
`C¹` graph on a product of a parameter ball and an open interval.
The scalar quotient formula holds at every point of this graph. -/
theorem exists_implicit_graph_on_product {F : E × ℝ → ℝ} {W : Set (E × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 1 F W) {a : E} {b : ℝ}
    (hmem : (a, b) ∈ W) (hzero : F (a, b) = 0)
    (hne : fderiv ℝ F (a, b) (0, 1) ≠ 0) :
    ∃ r > (0 : ℝ), ∃ s > (0 : ℝ), ∃ g : E → ℝ,
      let U := Metric.ball a r
      let I := Metric.ball b s
      U ×ˢ I ⊆ W ∧ (∀ p ∈ U ×ˢ I, fderiv ℝ F p (0, 1) ≠ 0) ∧
      MapsTo g U I ∧ g a = b ∧ ContDiffOn ℝ 1 g U ∧
      (∀ x ∈ U, ∀ y ∈ I, F (x, y) = 0 ↔ y = g x) ∧
      (∀ x ∈ U, ∀ h : E, fderiv ℝ g x h =
        -(fderiv ℝ F (x, g x) (h, 0)) / fderiv ℝ F (x, g x) (0, 1)) := by
  have hFa : ContDiffAt ℝ 1 F (a, b) := (hF (a, b) hmem).contDiffAt (hW.mem_nhds hmem)
  have hinv : (fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible :=
    real_clm_isInvertible_of_apply_one_ne_zero _ hne
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by decide
  let g := hFa.implicitFunction hone hinv
  have hga : g a = b := hFa.implicitFunction_apply_self hone hinv
  have hg : ContDiffAt ℝ 1 g a := hFa.contDiffAt_implicitFunction hone hinv
  have hFderiv : ContinuousAt (fderiv ℝ F) (a, b) :=
    ((hF.continuousOn_fderiv_of_isOpen hW (by decide)) (a, b) hmem).continuousAt (hW.mem_nhds hmem)
  have hFvert : ContinuousAt (fun p => fderiv ℝ F p (0, 1)) (a, b) :=
    hFderiv.clm_apply continuousAt_const
  have hall : ∀ᶠ p in 𝓝 (a, b),
      p ∈ W ∧ fderiv ℝ F p (0, 1) ≠ 0 ∧ (F p = 0 ↔ p.2 = g p.1) := by
    filter_upwards [hW.mem_nhds hmem, hFvert.eventually_ne hne,
      hFa.eventually_apply_eq_iff_implicitFunction hone hinv] with p hp hin hgraph
    exact ⟨hp, hin, by simpa only [hzero, eq_comm] using hgraph⟩
  obtain ⟨s, hs, hs_ball⟩ := Metric.mem_nhds_iff.mp hall
  let I := Metric.ball b s
  have hgI : g ⁻¹' I ∈ 𝓝 a := by
    apply hg.continuousAt
    rw [hga]
    exact Metric.ball_mem_nhds _ hs
  have hgreg : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ 1 g x := hg.eventually (by decide)
  have hsmall : ∀ᶠ x in 𝓝 a, x ∈ Metric.ball a s ∧ g x ∈ I ∧ ContDiffAt ℝ 1 g x :=
    (show ∀ᶠ x in 𝓝 a, x ∈ Metric.ball a s from Metric.ball_mem_nhds a hs).and
      ((show ∀ᶠ x in 𝓝 a, g x ∈ I from hgI).and hgreg)
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hsmall
  let U := Metric.ball a r
  have hbox {p : E × ℝ} (hp : p ∈ U ×ˢ I) :
      p ∈ W ∧ fderiv ℝ F p (0, 1) ≠ 0 ∧ (F p = 0 ↔ p.2 = g p.1) := by
    apply hs_ball
    rw [← ball_prod_same]
    exact ⟨(hr_ball hp.1).1, hp.2⟩
  have hmaps : MapsTo g U I := fun _ hx => (hr_ball hx).2.1
  have hdiff : ∀ x ∈ U, ContDiffAt ℝ 1 g x := fun _ hx => (hr_ball hx).2.2
  refine ⟨r, hr, s, hs, g, fun _ hp => (hbox hp).1, fun _ hp => (hbox hp).2.1,
    hmaps, hga, fun x hx => (hdiff x hx).contDiffWithinAt,
    fun x hx y hy => (hbox (show (x, y) ∈ U ×ˢ I from ⟨hx, hy⟩)).2.2, ?_⟩
  intro x hx h
  have hxg : (x, g x) ∈ U ×ˢ I := ⟨hx, hmaps hx⟩
  have hFx : ContDiffAt ℝ 1 F (x, g x) :=
    (hF (x, g x) (hbox hxg).1).contDiffAt (hW.mem_nhds (hbox hxg).1)
  have hcomp := (hFx.differentiableAt (by decide)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk ((hdiff x hx).differentiableAt (by decide)).hasFDerivAt)
  have hcomp_zero : (fun z : E => (0 : ℝ)) =ᶠ[𝓝 x] fun z => F (id z, g z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    exact ((hbox (show (z, g z) ∈ U ×ˢ I from ⟨hz, hmaps hz⟩)).2.2.mpr rfl).symm
  have hlin := (hcomp.congr_of_eventuallyEq hcomp_zero).unique (hasFDerivAt_const 0 x)
  have hlin_apply := congrArg (fun L : E →L[ℝ] ℝ => L h) hlin
  change fderiv ℝ F (x, g x) (h, fderiv ℝ g x h) = 0 at hlin_apply
  have hsplit : (h, fderiv ℝ g x h) = (h, 0) + fderiv ℝ g x h • ((0, 1) : E × ℝ) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hlin_apply
  apply (eq_div_iff (hbox hxg).2.1).mpr
  linarith

/-- The local inverse of a finite-dimensional `C¹` map is Lipschitz on its
whole target neighborhood. On that neighborhood its differentials are the
pointwise inverses of the differentials of the original map. -/
theorem exists_lipschitz_contDiff_local_inverse [FiniteDimensional ℝ E]
    {f : E → E} {W : Set E} (hW : IsOpen W) (hC : ContDiffOn ℝ 1 f W)
    {a : E} (ha : a ∈ W) (hinv : (fderiv ℝ f a).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E E,
      (e : E → E) = f ∧ a ∈ e.source ∧ f a ∈ e.target ∧ e.source ⊆ W ∧
      (∃ K : ℝ≥0, LipschitzOnWith K e.symm e.target) ∧
      ContDiffOn ℝ 1 e.symm e.target ∧
      ∀ y ∈ e.target, ∃ A : E ≃L[ℝ] E,
        (A : E →L[ℝ] E) = fderiv ℝ f (e.symm y) ∧
        fderiv ℝ e.symm y = (A.symm : E →L[ℝ] E) := by
  obtain ⟨A, hA⟩ := hinv
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by decide
  have hCa := (hC a ha).contDiffAt (hW.mem_nhds ha)
  have hderiv : HasFDerivAt f (A : E →L[ℝ] E) a :=
    hA ▸ (hCa.differentiableAt hone).hasFDerivAt
  obtain ⟨S, haS, hS, happ⟩ := (hCa.hasStrictFDerivAt' hderiv hone).approximates_deriv_on_open_nhds
  let N := ‖(A.symm : E →L[ℝ] E)‖₊⁻¹
  have hsmall : Subsingleton E ∨ N / 2 < N :=
    A.subsingleton_or_nnnorm_symm_pos.imp id
      (fun hn => NNReal.half_lt_self (ne_of_gt (inv_pos.mpr hn)))
  have hdet : (fderiv ℝ f a).det ≠ 0 := by
    rw [← hA]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  have hcontinuousD : ContinuousAt (fderiv ℝ f) a :=
    ((hC.continuousOn_fderiv_of_isOpen hW (by decide)) a ha).continuousAt (hW.mem_nhds ha)
  have hdetNear : ∀ᶠ x in 𝓝 a, (fderiv ℝ f x).det ≠ 0 :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hcontinuousD).eventually_ne hdet
  have hnear : ∀ᶠ x in 𝓝 a, x ∈ S ∧ x ∈ W ∧ (fderiv ℝ f x).det ≠ 0 := by
    filter_upwards [hS.mem_nhds haS, hW.mem_nhds ha, hdetNear] with x hxS hxW hxdet
    exact ⟨hxS, hxW, hxdet⟩
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhds_iff.mp hnear
  let U := Metric.ball a r
  have happU : ApproximatesLinearOn f (A : E →L[ℝ] E) U (N / 2) :=
    happ.mono_set fun _ hx => (ht hx).1
  let e : OpenPartialHomeomorph E E := happU.toOpenPartialHomeomorph f U hsmall Metric.isOpen_ball
  have hae : a ∈ e.source := Metric.mem_ball_self hr
  have hpoint (y : E) (hy : y ∈ e.target) :
      ∃ B : E ≃L[ℝ] E, (B : E →L[ℝ] E) = fderiv ℝ f (e.symm y) ∧
        ContDiffAt ℝ 1 e.symm y ∧ fderiv ℝ e.symm y = (B.symm : E →L[ℝ] E) := by
    have hx : e.symm y ∈ U := e.map_target hy
    let B := (fderiv ℝ f (e.symm y)).toContinuousLinearEquivOfDetNeZero (ht hx).2.2
    have hB : (B : E →L[ℝ] E) = fderiv ℝ f (e.symm y) :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
    have hxC : ContDiffAt ℝ 1 f (e.symm y) := (hC _ (ht hx).2.1).contDiffAt
      (hW.mem_nhds (ht hx).2.1)
    have hxD : HasFDerivAt e (B : E →L[ℝ] E) (e.symm y) := by
      rw [hB]
      exact (hxC.differentiableAt hone).hasFDerivAt
    exact ⟨B, hB, e.contDiffAt_symm hy hxD hxC, (e.hasFDerivAt_symm hy hxD).fderiv⟩
  refine ⟨e, rfl, hae, e.map_source hae, fun _ hx => (ht hx).2.1, ?_, ?_, ?_⟩
  · exact ⟨_, lipschitzOnWith_iff_restrict.mpr ((happU.antilipschitz hsmall).to_rightInvOn'
      (fun _ hy => e.map_target hy) (fun _ hy => e.right_inv hy))⟩
  · intro y hy
    obtain ⟨B, hB, hyC, hyD⟩ := hpoint y hy
    exact hyC.contDiffWithinAt
  · intro y hy
    obtain ⟨B, hB, hyC, hyD⟩ := hpoint y hy
    exact ⟨B, hB, hyD⟩

/-- Replacing the final coordinate by a scalar function with a nonzero last
partial derivative gives local coordinates that carry level sets to slices. -/
theorem exists_level_set_local_coordinates [FiniteDimensional ℝ E]
    {g : E × ℝ → ℝ} {W : Set (E × ℝ)} (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    {a : E × ℝ} (ha : a ∈ W) (hne : fderiv ℝ g a (0, 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (E × ℝ) (E × ℝ),
      (e : E × ℝ → E × ℝ) = (fun p => (p.1, g p)) ∧ a ∈ e.source ∧ e.source ⊆ W ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      ∀ c : ℝ, e '' {p ∈ e.source | g p = c} = {q ∈ e.target | q.2 = c} := by
  let F : E × ℝ → E × ℝ := fun p => (p.1, g p)
  have hC : ContDiffOn ℝ 1 F W := contDiff_fst.contDiffOn.prodMk hg
  let D := fderiv ℝ g a
  let L := (ContinuousLinearMap.fst ℝ E ℝ).prod D
  have hD : HasFDerivAt g D a :=
    (((hg a ha).contDiffAt (hW.mem_nhds ha)).differentiableAt (by decide)).hasFDerivAt
  have hL : HasFDerivAt F L a := hasFDerivAt_fst.prodMk hD
  have hsplit (x : E) (y : ℝ) : D (x, y) = D (x, 0) + y * D (0, 1) := by
    have hpair : (x, y) = (x, 0) + y • ((0, 1) : E × ℝ) := by ext <;> simp
    calc
      D (x, y) = D ((x, 0) + y • ((0, 1) : E × ℝ)) := congrArg D hpair
      _ = _ := by rw [map_add, map_smul, smul_eq_mul]
  have hLbij : Function.Bijective L := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      have hx : x = x' := congrArg Prod.fst h
      subst x'
      have hy : D (x, y) = D (x, y') := congrArg Prod.snd h
      rw [hsplit x y, hsplit x y'] at hy
      have hyy : y = y' := mul_right_cancel₀ hne (add_left_cancel hy)
      subst y'
      rfl
    · rintro ⟨x, y⟩
      let z := (y - D (x, 0)) / D (0, 1)
      refine ⟨(x, z), Prod.ext rfl ?_⟩
      change D (x, z) = y
      rw [hsplit]
      dsimp [z]
      rw [div_mul_cancel₀ _ hne]
      ring
  have hInv : (fderiv ℝ F a).IsInvertible := by
    rw [hL.fderiv]
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hLbij.1)
      (LinearMap.range_eq_top.mpr hLbij.2), rfl⟩
  obtain ⟨e, he, hea, _, hes, _, hE, _⟩ := exists_lipschitz_contDiff_local_inverse hW hC ha hInv
  refine ⟨e, he, hea, hes, ?_, hE, ?_⟩
  · rw [he]
    exact hC.mono hes
  · intro c
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
      exact ⟨e.map_source hx, by simpa [he, F] using hc⟩
    · rintro ⟨hy, hc⟩
      refine ⟨e.symm y, ⟨e.map_target hy, ?_⟩, e.right_inv hy⟩
      have hh := congrArg Prod.snd (e.right_inv hy)
      rw [show e (e.symm y) = F (e.symm y) from congrFun he _] at hh
      exact hh.trans hc

/-- A map whose derivative is within `q < 1` of the identity on a closed
ball has the two-sided bounds, iterative solution, and inverse estimates
on the full closed parameter ball of radius `(1 - q) * r`. -/
theorem solve_normalized_map_on_closed_ball {G : E → E} {r : ℝ} {q : ℝ≥0}
    (hr : 0 < r) (hq : q < 1) (hG0 : G 0 = 0)
    (hd : ∀ x ∈ Metric.closedBall 0 r, DifferentiableAt ℝ G x)
    (hbound : ∀ x ∈ Metric.closedBall 0 r,
      ‖fderiv ℝ G x - ContinuousLinearMap.id ℝ E‖ ≤ (q : ℝ)) :
    let B := Metric.closedBall (0 : E) r
    let ρ := (1 - (q : ℝ)) * r
    (∀ x ∈ B, ∀ y ∈ B, (1 - (q : ℝ)) * ‖x - y‖ ≤ ‖G x - G y‖ ∧
      ‖G x - G y‖ ≤ (1 + (q : ℝ)) * ‖x - y‖) ∧
    ∃ H : E → E,
      (∀ w, ‖w‖ ≤ ρ → H w ∈ B ∧ G (H w) = w ∧ (∀ x ∈ B, G x = w → x = H w) ∧
        Tendsto (fun n : ℕ => (fun x : E => w + x - G x)^[n] 0) atTop (𝓝 (H w)) ∧
        ‖H w‖ ≤ ‖w‖ / (1 - (q : ℝ)) ∧
        (‖w‖ < ρ → H w ∈ Metric.ball 0 r)) ∧
      ∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → ‖H w - H w'‖ ≤ ‖w - w'‖ / (1 - (q : ℝ)) := by
  let B := Metric.closedBall (0 : E) r
  let ρ := (1 - (q : ℝ)) * r
  let err := fun x : E => G x - x
  have h0 : (0 : E) ∈ B := Metric.mem_closedBall_self hr.le
  have hscale : 0 < 1 - (q : ℝ) := sub_pos.mpr (by exact_mod_cast hq)
  have herr {x y : E} (hx : x ∈ B) (hy : y ∈ B) : ‖err x - err y‖ ≤ (q : ℝ) * ‖x - y‖ :=
    (convex_closedBall 0 r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (((hd z hz).hasFDerivAt).sub (hasFDerivAt_id z)).hasFDerivWithinAt)
      hbound hy hx
  have hG (x : E) (hx : x ∈ B) (y : E) (hy : y ∈ B) :
      (1 - (q : ℝ)) * ‖x - y‖ ≤ ‖G x - G y‖ ∧
      ‖G x - G y‖ ≤ (1 + (q : ℝ)) * ‖x - y‖ := by
    have hu : x - y + (err x - err y) = G x - G y := by
      dsimp [err]
      abel
    have hl : G x - G y + -(err x - err y) = x - y := by
      dsimp [err]
      abel
    have hi := norm_add_le (x - y) (err x - err y)
    have hlo := norm_add_le (G x - G y) (-(err x - err y))
    rw [hu] at hi
    rw [hl, norm_neg] at hlo
    constructor <;> linarith [herr hx hy]
  refine ⟨hG, ?_⟩
  let T (w x : E) := w + x - G x
  have hroot (w : E) (hw : ‖w‖ ≤ ρ) :
      ∃ x ∈ B, G x = w ∧ Tendsto (fun n : ℕ => (T w)^[n] 0) atTop (𝓝 x) := by
    have hmap : MapsTo (T w) B B := by
      intro x hx
      have hxnorm : ‖x‖ ≤ r := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hx
      have herr0 : ‖err x‖ ≤ (q : ℝ) * ‖x‖ := by simpa [err, hG0] using herr hx h0
      have hTid : T w x = w - err x := by
        dsimp [T, err]
        abel
      rw [show B = Metric.closedBall (0 : E) r from rfl, Metric.mem_closedBall, dist_eq_norm, sub_zero, hTid]
      calc
        ‖w - err x‖ ≤ ‖w‖ + ‖err x‖ := norm_sub_le _ _
        _ ≤ ρ + (q : ℝ) * r := add_le_add hw <|
          herr0.trans (mul_le_mul_of_nonneg_left hxnorm q.coe_nonneg)
        _ = r := by dsimp [ρ]; ring
    have hc : ContractingWith q (hmap.restrict (T w) B B) := by
      refine ⟨hq, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      change dist (T w x) (T w y) ≤ (q : ℝ) * dist (x : E) (y : E)
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : T w x - T w y = -(err x - err y) := by
        dsimp [T, err]
        abel
      rw [hsub, norm_neg]
      exact herr x.2 y.2
    obtain ⟨x, hx, hfix, hlim, _⟩ :=
      hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmap h0 (edist_ne_top _ _)
    have hfix' : w + x - G x = x := hfix
    have heq : w + x = G x + x := by
      simpa only [add_comm x (G x)] using (sub_eq_iff_eq_add.mp hfix')
    exact ⟨x, hx, (add_right_cancel heq).symm, hlim⟩
  classical
  let H (w : E) := if hw : ‖w‖ ≤ ρ then Classical.choose (hroot w hw) else 0
  have hH (w : E) (hw : ‖w‖ ≤ ρ) :
      H w ∈ B ∧ G (H w) = w ∧ Tendsto (fun n : ℕ => (T w)^[n] 0) atTop (𝓝 (H w)) := by
    simpa only [H, dif_pos hw] using Classical.choose_spec (hroot w hw)
  refine ⟨H, ?_, ?_⟩
  · intro w hw
    obtain ⟨hx, he, ht⟩ := hH w hw
    refine ⟨hx, he, ?_, ht, ?_⟩
    · intro x hxb hxe
      have hprod := (hG x hxb (H w) hx).1
      rw [hxe, he, sub_self, norm_zero] at hprod
      have hnorm : ‖x - H w‖ ≤ 0 :=
        le_of_not_gt fun h => (mul_pos hscale h).not_ge hprod
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
    · have ht0 := (hG (H w) hx 0 h0).1
      rw [he, hG0, sub_zero, sub_zero] at ht0
      have hnorm : ‖H w‖ ≤ ‖w‖ / (1 - (q : ℝ)) := (le_div_iff₀ hscale).mpr
        (by rwa [mul_comm])
      refine ⟨hnorm, fun hlt => ?_⟩
      have hdiv : ‖w‖ / (1 - (q : ℝ)) < r :=
        (div_lt_iff₀ hscale).mpr (by simpa only [ρ, mul_comm] using hlt)
      simpa [Metric.mem_ball, dist_eq_norm] using hnorm.trans_lt hdiv
  · intro w w' hw hw'
    obtain ⟨hx, he, _⟩ := hH w hw
    obtain ⟨hy, he', _⟩ := hH w' hw'
    have hlow := (hG (H w) hx (H w') hy).1
    rw [he, he'] at hlow
    exact (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using hlow)

end MathLibrary.Analysis

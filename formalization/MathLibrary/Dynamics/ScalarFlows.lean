import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Dynamics.Flow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

open Set Function Filter
open MeasureTheory
open scoped Topology
namespace MathLibrary.Dynamics

/-- A scalar autonomous ODE solution. Values outside the open interval of
definition are irrelevant; the derivative is the actual real derivative at
every time in the interval. Under the chapter's continuous right-hand side,
the derivative is continuous there by composition. -/
structure ScalarSolution (I : Set ℝ) (f : ℝ → ℝ) (a : ℝ) where
  domain : Set ℝ
  curve : ℝ → ℝ
  open_domain : IsOpen domain
  ord_domain : OrdConnected domain
  zero_mem : 0 ∈ domain
  initial : curve 0 = a
  range_mem : MapsTo curve domain I
  ode : ∀ t ∈ domain, HasDerivAt curve (f (curve t)) t

/-- Maximality is absence of any longer interval extension, not a
time-translation assumption or a given greatest-domain witness. -/
def ScalarSolution.Maximal {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (x : ScalarSolution I f a) : Prop :=
  ∀ y : ScalarSolution I f a,
    x.domain ⊆ y.domain → EqOn y.curve x.curve x.domain → y.domain ⊆ x.domain

theorem ScalarSolution.continuousOn {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (x : ScalarSolution I f a) : ContinuousOn x.curve x.domain :=
  HasDerivAt.continuousOn x.ode

/-- For the continuous vector fields of the textbook, the trajectory derivative
is continuous on its true domain, so the solution has the required C¹ regularity. -/
theorem ScalarSolution.continuousOn_derivative {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (x : ScalarSolution I f a) (hf : ContinuousOn f I) :
    ContinuousOn (deriv x.curve) x.domain :=
  (hf.comp x.continuousOn x.range_mem).congr (fun t ht => (x.ode t ht).deriv)

/-- The local Lipschitz property needed for actual overlap uniqueness. -/
def ScalarLocalLipschitz (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∃ (K : NNReal) (U : Set ℝ), U ∈ 𝓝 x ∧ LipschitzOnWith K f U

theorem scalar_local_lipschitz_of_smooth_or_global {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ K : NNReal, LipschitzWith K f)) :
    ScalarLocalLipschitz I f := by
  intro x hx
  rcases hf with hC | ⟨_, K, hK⟩
  · exact (hC x hx).contDiffAt (hI.mem_nhds hx) |>.exists_lipschitzOnWith
  · exact ⟨K, univ, univ_mem, hK.lipschitzOnWith⟩

/-- Overlap uniqueness on open time intervals: Mathlib local ODE uniqueness
gives relative openness of agreement; continuity gives relative closedness,
the common interval is connected and contains time zero. -/
theorem scalar_overlap_unique {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hf : ScalarLocalLipschitz I f) (x y : ScalarSolution I f a) :
    EqOn x.curve y.curve (x.domain ∩ y.domain) := by
  let D := x.domain ∩ y.domain
  have hD : OrdConnected D := x.ord_domain.inter y.ord_domain
  letI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD.isPreconnected
  let E : Set D := {t | x.curve t = y.curve t}
  have hcX : Continuous (fun t : D => x.curve t) :=
    (x.continuousOn.mono (inter_subset_left : D ⊆ x.domain)).restrict
  have hcY : Continuous (fun t : D => y.curve t) :=
    (y.continuousOn.mono (inter_subset_right : D ⊆ y.domain)).restrict
  have hEc : IsClosed E := isClosed_eq hcX hcY
  have hEo : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hxt : (t : ℝ) ∈ x.domain := t.property.1
    have hyt : (t : ℝ) ∈ y.domain := t.property.2
    have heq : x.curve t = y.curve t := ht
    obtain ⟨K, U, hU, hLip⟩ := hf _ (x.range_mem hxt)
    have hxU := (x.ode t hxt).continuousAt.eventually_mem hU
    have hyU := (y.ode t hyt).continuousAt.eventually_mem (by rwa [← heq])
    have hxev : ∀ᶠ r in 𝓝 (t : ℝ), HasDerivAt x.curve (f (x.curve r)) r ∧ x.curve r ∈ U := by
      filter_upwards [x.open_domain.mem_nhds hxt, hxU] with r hr hru
      exact ⟨x.ode r hr, hru⟩
    have hyev : ∀ᶠ r in 𝓝 (t : ℝ), HasDerivAt y.curve (f (y.curve r)) r ∧ y.curve r ∈ U := by
      filter_upwards [y.open_domain.mem_nhds hyt, hyU] with r hr hru
      exact ⟨y.ode r hr, hru⟩
    have huv : ∀ᶠ r in 𝓝 (t : ℝ), LipschitzOnWith K (fun z => f z) U :=
      Eventually.of_forall fun _ => hLip
    have he := ODE_solution_unique_of_eventually (v := fun _ => f)
      (s := fun _ => U) huv hxev hyev heq
    exact continuous_subtype_val.continuousAt.tendsto.eventually he
  have hn : E.Nonempty := ⟨⟨0, x.zero_mem, y.zero_mem⟩, x.initial.trans y.initial.symm⟩
  have hEu : E = univ := (show IsClopen E from ⟨hEc, hEo⟩).eq_univ hn
  intro t ht
  have hxE : (⟨t, ht⟩ : D) ∈ E := by rw [hEu]; trivial
  exact hxE

theorem ScalarSolution.maximal_greatest {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hf : ScalarLocalLipschitz I f) (x : ScalarSolution I f a) (hx : x.Maximal)
    (y : ScalarSolution I f a) :
    y.domain ⊆ x.domain ∧ EqOn y.curve x.curve y.domain := by
  classical
  have hxy := scalar_overlap_unique hf x y
  let z : ℝ → ℝ := fun t => if t ∈ x.domain then x.curve t else y.curve t
  have hzx : EqOn z x.curve x.domain := by intro t ht; simp [z, ht]
  have hzy : EqOn z y.curve y.domain := by
    intro t ht
    by_cases htx : t ∈ x.domain
    · simp [z, htx, hxy (show t ∈ x.domain ∩ y.domain from ⟨htx, ht⟩)]
    · simp [z, htx]
  have hOrd : OrdConnected (x.domain ∪ y.domain) := by
    constructor
    intro u hu v hv t ht
    by_cases ht0 : t ≤ 0
    · rcases hu with hu | hu
      · exact Or.inl (x.ord_domain.out hu x.zero_mem ⟨ht.1, ht0⟩)
      · exact Or.inr (y.ord_domain.out hu y.zero_mem ⟨ht.1, ht0⟩)
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      rcases hv with hv | hv
      · exact Or.inl (x.ord_domain.out x.zero_mem hv ⟨ht0', ht.2⟩)
      · exact Or.inr (y.ord_domain.out y.zero_mem hv ⟨ht0', ht.2⟩)
  let Z : ScalarSolution I f a := {
    domain := x.domain ∪ y.domain
    curve := z
    open_domain := x.open_domain.union y.open_domain
    ord_domain := hOrd
    zero_mem := Or.inl x.zero_mem
    initial := (hzx x.zero_mem).trans x.initial
    range_mem := by
      intro t ht
      rcases ht with ht | ht
      · rw [hzx ht]; exact x.range_mem ht
      · rw [hzy ht]; exact y.range_mem ht
    ode := by
      intro t ht
      rcases ht with ht | ht
      · rw [hzx ht]
        exact (x.ode t ht).congr_of_eventuallyEq
          (Filter.mem_of_superset (x.open_domain.mem_nhds ht) fun _ h => hzx h)
      · rw [hzy ht]
        exact (y.ode t ht).congr_of_eventuallyEq
          (Filter.mem_of_superset (y.open_domain.mem_nhds ht) fun _ h => hzy h) }
  have hsub : Z.domain ⊆ x.domain := hx Z subset_union_left hzx
  exact ⟨subset_union_right.trans hsub,
    fun _ ht => (hxy ⟨hsub (Or.inr ht), ht⟩).symm⟩

/-- The translated ODE curve on the translated real interval is an actual
solution with initial state x(s). -/
noncomputable def ScalarSolution.shift {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (x : ScalarSolution I f a) (s : ℝ) (hs : s ∈ x.domain) :
    ScalarSolution I f (x.curve s) where
  domain := {t | s + t ∈ x.domain}
  curve := fun t => x.curve (s + t)
  open_domain := x.open_domain.preimage (continuous_const.add continuous_id)
  ord_domain := by
    constructor
    intro u hu v hv t ht
    exact x.ord_domain.out hu hv ⟨by linarith [ht.1], by linarith [ht.2]⟩
  zero_mem := by simpa using hs
  initial := by simp
  range_mem := fun _ ht => x.range_mem ht
  ode := by
    intro t ht
    simpa using (x.ode (s + t) ht).comp t ((hasDerivAt_id t).const_add s)

def ScalarSolution.rebase {I : Set ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (x : ScalarSolution I f a) (h : a = b) : ScalarSolution I f b where
  domain := x.domain
  curve := x.curve
  open_domain := x.open_domain
  ord_domain := x.ord_domain
  zero_mem := x.zero_mem
  initial := x.initial.trans h
  range_mem := x.range_mem
  ode := x.ode

/-- Math Workspace anchor: h-976d29f0ae36a9f3
Time translation of the actual maximal ODE solutions. Local uniqueness is
proved above for locally Lipschitz fields. Maximality is absence of proper
extension and is used to derive greatest-domain comparison by genuine
gluing on the two overlapping open intervals. -/
theorem scalar_time_translation {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hI : IsOpen I)
    (hf : ContDiffOn ℝ 1 f I ∨ (I = univ ∧ ∃ K : NNReal, LipschitzWith K f))
    (x : ScalarSolution I f a) (hx : x.Maximal) (s : ℝ) (hs : s ∈ x.domain)
    (y : ScalarSolution I f (x.curve s)) (hy : y.Maximal) :
    y.domain = {t | s+t ∈ x.domain} ∧
    (∀ t ∈ y.domain, y.curve t = x.curve (s+t)) ∧
    -s ∈ y.domain ∧ y.curve (-s) = a := by
  have hloc := scalar_local_lipschitz_of_smooth_or_global hI hf
  obtain ⟨h₁, heq₁⟩ := y.maximal_greatest hloc hy (x.shift s hs)
  have hm : -s ∈ (x.shift s hs).domain := by
    change s + -s ∈ x.domain
    simpa using x.zero_mem
  have hys : -s ∈ y.domain := h₁ hm
  have hba : y.curve (-s) = a := by
    have hh := heq₁ hm
    change x.curve (s + -s) = y.curve (-s) at hh
    simpa [x.initial] using hh.symm
  let z := (y.shift (-s) hys).rebase hba
  have h₂ := (x.maximal_greatest hloc hx z).1
  have heq : y.domain = (x.shift s hs).domain := by
    apply Subset.antisymm _ h₁
    intro t ht
    have hz : s + t ∈ z.domain := by
      change -s + (s+t) ∈ y.domain
      simpa using ht
    exact h₂ hz
  refine ⟨heq, ?_, hys, hba⟩
  intro t ht
  exact (heq₁ (heq ▸ ht)).symm

/-- Math Workspace anchor: h-98b1b520ed9269c2
Integral Gronwall estimate, using the actual interval integral and
differentiating the exponentially weighted upper bound on the interior. -/
theorem integral_gronwall_scalar (T A L : ℝ) (hT : 0 < T)
    (_hA : 0 ≤ A) (hL : 0 ≤ L) (u : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 T)) (_hun : ∀ r ∈ Icc 0 T, 0 ≤ u r)
    (hu : ∀ r ∈ Icc 0 T, u r ≤ A + L * (∫ v in 0..r, u v)) :
    ∀ r ∈ Icc 0 T, u r ≤ A * Real.exp (L*r) := by
  let H : ℝ → ℝ := fun r => A + L*(∫ v in 0..r, u v)
  let G : ℝ → ℝ := fun r => Real.exp (-L*r)*H r
  have hint : IntervalIntegrable u volume 0 T :=
    huc.intervalIntegrable_of_Icc hT.le
  have hIntCont : ContinuousOn (fun r => ∫ v in 0..r, u v) (Icc 0 T) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    simpa [uIcc_of_le hT.le] using hc
  have hHc : ContinuousOn H (Icc 0 T) := continuousOn_const.add (continuousOn_const.mul hIntCont)
  have hGc : ContinuousOn G (Icc 0 T) :=
    (by fun_prop : Continuous (fun r : ℝ => Real.exp (-L*r))).continuousOn.mul hHc
  have hHd (r : ℝ) (hr : r ∈ Ioo 0 T) : HasDerivAt H (L*u r) r := by
    have hucAt : ContinuousAt u r := huc.continuousAt (Icc_mem_nhds hr.1 hr.2)
    have hir : IntervalIntegrable u volume 0 r := huc.mono (Icc_subset_Icc_right hr.2.le)
      |>.intervalIntegrable_of_Icc hr.1.le
    exact ((intervalIntegral.integral_hasDerivAt_right hir
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun z hz => huc.continuousAt (Icc_mem_nhds hz.1 hz.2)) r hr) hucAt).const_mul L).const_add A
  have hGd (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt G (Real.exp (-L*r)* (L*u r-L*H r)) r := by
    have h := (((hasDerivAt_id r).const_mul (-L)).exp).mul (hHd r hr)
    simp only [id_eq] at h
    convert h using 1
    ring
  have hAnti : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hGc
    · intro r hr
      rw [interior_Icc] at hr
      exact (hGd r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hGd r hr).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have h := hu r ⟨hr.1.le, hr.2.le⟩
      change u r ≤ H r at h
      nlinarith [mul_le_mul_of_nonneg_left h hL]
  intro r hr
  have hG := hAnti ⟨le_rfl, hT.le⟩ hr hr.1
  have hG0 : G 0 = A := by simp [G, H]
  rw [hG0] at hG
  have hh : H r ≤ A * Real.exp (L*r) := by
    have hp := Real.exp_pos (L*r)
    have hmul := mul_le_mul_of_nonneg_right hG hp.le
    have he : Real.exp (-L*r)*Real.exp (L*r) = 1 := by
      rw [← Real.exp_add]; rw [show -L*r + L*r = 0 by ring, Real.exp_zero]
    change (Real.exp (-L*r)*H r)*Real.exp (L*r) ≤ A*Real.exp (L*r) at hmul
    rwa [mul_right_comm (Real.exp (-L*r)) (H r), he, one_mul] at hmul
  exact (hu r hr).trans hh

/-- A globally defined actual time curve for the absolute-value vector field.
The max/min expression permits joint continuity without a discontinuous
branch selector. -/
noncomputable def absODEVal (t a : ℝ) : ℝ :=
  max a 0 * Real.exp t + min a 0 * Real.exp (-t)

theorem absODEVal_pos_branch (t a : ℝ) (ha : 0 ≤ a) :
    absODEVal t a = a * Real.exp t := by
  simp [absODEVal, max_eq_left ha, min_eq_right ha]

theorem absODEVal_neg_branch (t a : ℝ) (ha : a ≤ 0) :
    absODEVal t a = a * Real.exp (-t) := by
  simp [absODEVal, max_eq_right ha, min_eq_left ha]

theorem absODE_lipschitz : LipschitzWith (1 : NNReal) (fun x : ℝ => |x|) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub a b

theorem absODE_deriv (a t : ℝ) :
    HasDerivAt (fun r => absODEVal r a) |absODEVal t a| t := by
  rcases le_or_gt 0 a with ha | ha
  · have hh : (fun r => absODEVal r a) = (fun r => a*Real.exp r) :=
      funext fun r => absODEVal_pos_branch r a ha
    rw [hh, absODEVal_pos_branch t a ha, abs_of_nonneg (mul_nonneg ha (Real.exp_pos _).le)]
    exact (Real.hasDerivAt_exp t).const_mul a
  · have hh : (fun r => absODEVal r a) = (fun r => a*Real.exp (-r)) :=
      funext fun r => absODEVal_neg_branch r a ha.le
    rw [hh, absODEVal_neg_branch t a ha.le,
      abs_of_neg (mul_neg_of_neg_of_pos ha (Real.exp_pos _))]
    have h := ((hasDerivAt_id t).neg.exp).const_mul a
    change HasDerivAt (fun r => a * Real.exp (-r)) (a * (Real.exp (-t) * -1)) t at h
    convert h using 1
    ring

/-- The global integral curve with the prescribed initial value. -/
noncomputable def absODESolution (a : ℝ) : ScalarSolution univ (fun x => |x|) a where
  domain := univ
  curve t := absODEVal t a
  open_domain := isOpen_univ
  ord_domain := ordConnected_univ
  zero_mem := trivial
  initial := by rcases le_total 0 a with h | h
                <;> simp [absODEVal_pos_branch, absODEVal_neg_branch, h]
  range_mem := fun _ _ => trivial
  ode := fun t _ => absODE_deriv a t

/-- Actual continuous flow on the real line, with all times and initial values. -/
noncomputable def absODEFlow : Flow ℝ ℝ where
  toFun := absODEVal
  cont' := by
    unfold Function.uncurry absODEVal
    fun_prop
  map_add' s t a := by
    rcases le_or_gt 0 a with ha | ha
    · have ht : 0 ≤ absODEVal t a := by
        rw [absODEVal_pos_branch t a ha]; positivity
      rw [absODEVal_pos_branch (s+t) a ha, absODEVal_pos_branch s _ ht,
        absODEVal_pos_branch t a ha, Real.exp_add]
      ring
    · have ht : absODEVal t a ≤ 0 := by
        rw [absODEVal_neg_branch t a ha.le]
        exact (mul_neg_of_neg_of_pos ha (Real.exp_pos _)).le
      rw [absODEVal_neg_branch (s+t) a ha.le, absODEVal_neg_branch s _ ht,
        absODEVal_neg_branch t a ha.le, neg_add, Real.exp_add]
      ring
  map_zero' a := (absODESolution a).initial

/-- Math Workspace anchor: h-1f6ed8c78ba793ab
The globally Lipschitz absolute-value equation is solved on the whole real
line, including initial value zero. All maximal solutions coincide with
these actual curves. The time-one map has only the zero fixed point, and
the time-minus-one map is its bilateral inverse. -/
theorem abs_ode_exercise :
    LipschitzWith (1 : NNReal) (fun x : ℝ => |x|) ∧
    (∀ a : ℝ, (absODESolution a).Maximal) ∧
    (∀ a : ℝ, ∀ y : ScalarSolution univ (fun x => |x|) a, y.Maximal →
      y.domain = univ ∧ ∀ t : ℝ, y.curve t = absODEVal t a) ∧
    (∀ t a : ℝ, 0 ≤ a → absODEFlow t a = a * Real.exp t) ∧
    (∀ t a : ℝ, a < 0 → absODEFlow t a = a * Real.exp (-t)) ∧
    (∀ a : ℝ, absODEFlow 1 a = a ↔ a = 0) ∧
    (∀ a : ℝ, absODEFlow (-1) (absODEFlow 1 a) = a ∧
      absODEFlow 1 (absODEFlow (-1) a) = a) := by
  have hl : ScalarLocalLipschitz univ (fun x => |x|) := fun _ _ =>
    ⟨1, univ, univ_mem, absODE_lipschitz.lipschitzOnWith⟩
  refine ⟨absODE_lipschitz, fun _ _ _ _ => subset_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro a y hy
    obtain ⟨hsub, heq⟩ := y.maximal_greatest hl hy (absODESolution a)
    refine ⟨subset_antisymm (subset_univ _) hsub, ?_⟩
    intro t
    exact (heq (show t ∈ (absODESolution a).domain from trivial)).symm
  · exact fun t a ha => absODEVal_pos_branch t a ha
  · exact fun t a ha => absODEVal_neg_branch t a ha.le
  · intro a
    constructor
    · intro h
      change absODEVal 1 a = a at h
      rcases lt_trichotomy a 0 with ha | ha | ha
      · rw [absODEVal_neg_branch 1 a ha.le] at h
        have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        nlinarith [mul_lt_mul_of_neg_left he ha]
      · exact ha
      · rw [absODEVal_pos_branch 1 a ha.le] at h
        have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
        nlinarith [mul_lt_mul_of_pos_left he ha]
    · rintro rfl
      simp [absODEFlow, absODEVal]
  · intro a
    constructor
    · rw [← absODEFlow.map_add, show (-1 : ℝ)+1=0 by norm_num, absODEFlow.map_zero_apply]
    · rw [← absODEFlow.map_add, show (1 : ℝ)+(-1)=0 by norm_num, absODEFlow.map_zero_apply]

end MathLibrary.Dynamics

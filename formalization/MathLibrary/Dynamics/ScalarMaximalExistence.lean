import MathLibrary.Dynamics.ScalarFlows
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Function Filter Metric MeasureTheory
open scoped Topology NNReal
namespace MathLibrary.Dynamics

/-- Instantiate Mathlib's actual Picard-Lindelöf theorem from the local
Lipschitz hypothesis of the textbook. Choose a closed ball inside the
neighborhood, derive a uniform norm bound, and choose nonzero time.
The resulting curve is then restricted to an open time interval whose
values actually lie in the prescribed state domain. -/
theorem scalar_local_exists {I : Set ℝ} {f : ℝ → ℝ} (hI : IsOpen I)
    (hf : ScalarLocalLipschitz I f) (a : ℝ) (ha : a ∈ I) :
    Nonempty (ScalarSolution I f a) := by
  obtain ⟨K, U, hU, hl⟩ := hf a ha
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hU
  let R : NNReal := ⟨d/2, by positivity⟩
  have hR : 0 < (R : ℝ) := by dsimp [R]; positivity
  have hsub : closedBall a (R : ℝ) ⊆ U :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  let L : NNReal := ‖f a‖₊ + K*R + 1
  have hb (x : ℝ) (hx : x ∈ closedBall a (R : ℝ)) : ‖f x‖ ≤ (L : ℝ) := by
    have hax : a ∈ U := mem_of_mem_nhds hU
    have hxl := hl.norm_sub_le (hsub hx) hax
    have hxd := mem_closedBall_iff_norm.mp hx
    calc
      ‖f x‖ ≤ ‖f x-f a‖ + ‖f a‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ)*‖x-a‖ + ‖f a‖ := add_le_add_left hxl _
      _ ≤ (K : ℝ)*(R : ℝ) + ‖f a‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hxd K.coe_nonneg) _
      _ ≤ L := by dsimp [L]; linarith
  let e : ℝ := (R : ℝ) / ((L : ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  let t₀ : Icc (-e) e := ⟨0, by constructor <;> linarith⟩
  have hpl : IsPicardLindelof (fun _ => f) t₀ a R 0 L K := by
    apply IsPicardLindelof.of_time_independent hb (hl.mono hsub)
    change (L : ℝ) * max (e-0) (0-(-e)) ≤ (R : ℝ) - (0 : NNReal)
    simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero]
    dsimp [e]
    calc
      (L : ℝ) * ((R : ℝ)/((L : ℝ)+1)) =
        (R : ℝ) * ((L : ℝ)/((L : ℝ)+1)) := by ring
      _ ≤ (R : ℝ) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity)).mpr (by linarith)) R.coe_nonneg
      _ = R := by ring
  obtain ⟨α, hα0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hzero : α 0 = a := hα0
  have hder (t : ℝ) (ht : t ∈ Ioo (-e) e) : HasDerivAt α (f (α t)) t :=
    (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hc0 : ContinuousAt α 0 := (hder 0 ⟨by linarith, he⟩).continuousAt
  have hpre : α ⁻¹' I ∈ 𝓝 0 := hc0 (by rw [hzero]; exact hI.mem_nhds ha)
  obtain ⟨d', hd', hsub'⟩ := Metric.mem_nhds_iff.mp hpre
  let e' := min e d'
  have he' : 0 < e' := lt_min he hd'
  have he1 : e' ≤ e := min_le_left _ _
  have he2 : e' ≤ d' := min_le_right _ _
  refine ⟨{
    domain := Ioo (-e') e'
    curve := α
    open_domain := isOpen_Ioo
    ord_domain := ordConnected_Ioo
    zero_mem := ⟨by linarith, he'⟩
    initial := hzero
    range_mem := ?_
    ode := ?_ }⟩
  · intro t ht
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], ht.2.trans_le he2⟩
  · intro t ht
    exact hder t ⟨by linarith [ht.1], ht.2.trans_le he1⟩

/-- A genuine all-solutions union, with chosen values glued by the previously
proved overlap uniqueness. This establishes actual greatest-domain
maximality, not a certificate hypothesis. -/
theorem scalar_maximal_union {I : Set ℝ} {f : ℝ → ℝ} {a : ℝ}
    (hloc : ScalarLocalLipschitz I f) (hex : Nonempty (ScalarSolution I f a)) :
    ∃ x : ScalarSolution I f a, x.Maximal ∧
      x.domain = {t | ∃ z : ScalarSolution I f a, t ∈ z.domain} ∧
      (∀ y : ScalarSolution I f a, y.domain ⊆ x.domain ∧ EqOn y.curve x.curve y.domain) := by
  classical
  let D : Set ℝ := {t | ∃ z : ScalarSolution I f a, t ∈ z.domain}
  let g : ℝ → ℝ := fun t => if ht : t ∈ D then ht.choose.curve t else 0
  have hg (y : ScalarSolution I f a) : EqOn g y.curve y.domain := by
    intro t ht
    have htD : t ∈ D := ⟨y, ht⟩
    change (if hd : t ∈ D then hd.choose.curve t else 0) = y.curve t
    rw [dif_pos htD]
    exact scalar_overlap_unique hloc htD.choose y ⟨htD.choose_spec, ht⟩
  let y₀ := Classical.choice hex
  have h0 : 0 ∈ D := ⟨y₀, y₀.zero_mem⟩
  have hDo : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨y, ht⟩
    exact Filter.mem_of_superset (y.open_domain.mem_nhds ht) (fun t' ht' => ⟨y, ht'⟩)
  have hDord : OrdConnected D := by
    constructor
    intro u hu v hv t ht
    by_cases ht0 : t ≤ 0
    · obtain ⟨x, hxu⟩ := hu
      exact ⟨x, x.ord_domain.out hxu x.zero_mem ⟨ht.1, ht0⟩⟩
    · obtain ⟨x, hxv⟩ := hv
      exact ⟨x, x.ord_domain.out x.zero_mem hxv ⟨le_of_not_ge ht0, ht.2⟩⟩
  let x : ScalarSolution I f a := {
    domain := D
    curve := g
    open_domain := hDo
    ord_domain := hDord
    zero_mem := h0
    initial := (hg y₀ y₀.zero_mem).trans y₀.initial
    range_mem := by
      rintro t ⟨y, ht⟩
      rw [hg y ht]; exact y.range_mem ht
    ode := by
      rintro t ⟨y, ht⟩
      rw [hg y ht]
      exact (y.ode t ht).congr_of_eventuallyEq
        (Filter.mem_of_superset (y.open_domain.mem_nhds ht) fun _ h => hg y h) }
  have hgr (y : ScalarSolution I f a) : y.domain ⊆ x.domain ∧ EqOn y.curve x.curve y.domain :=
    ⟨fun _ ht => ⟨y, ht⟩, (hg y).symm⟩
  exact ⟨x, fun y _ _ => (hgr y).1, rfl, hgr⟩

/-- The local Lipschitz assumption gives continuous right-hand side on the
specified real domain; hence the preceding solutions have continuous
derivative exactly as required by the textbook. -/
theorem scalar_continuousOn_of_local_lipschitz {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ScalarLocalLipschitz I f) : ContinuousOn f I := by
  intro x hx
  obtain ⟨K, U, hU, hl⟩ := hf x hx
  exact (hl.continuousOn.continuousAt hU).continuousWithinAt

/-- Math Workspace anchor: h-4e0e96d6465637be
Exact textbook local existence and uniqueness plus the immediately ensuing
maximal-solution construction: independently derived from local Lipschitz
conditions, not assumed existence of a maximal family. -/
theorem scalar_ivp_exists_unique_maximal {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (_hInterval : OrdConnected I) (hf : ScalarLocalLipschitz I f)
    (a : ℝ) (ha : a ∈ I) :
    Nonempty (ScalarSolution I f a) ∧
    (∀ x y : ScalarSolution I f a, EqOn x.curve y.curve (x.domain ∩ y.domain)) ∧
    (∃ x : ScalarSolution I f a, x.Maximal ∧
      x.domain = {t | ∃ z : ScalarSolution I f a, t ∈ z.domain} ∧
      (∀ y : ScalarSolution I f a, y.domain ⊆ x.domain ∧ EqOn y.curve x.curve y.domain) ∧
      (∀ y : ScalarSolution I f a, y.Maximal →
        y.domain = x.domain ∧ EqOn y.curve x.curve x.domain)) := by
  have hx := scalar_local_exists hI hf a ha
  obtain ⟨x, hm, hd, hg⟩ := scalar_maximal_union hf hx
  refine ⟨hx, scalar_overlap_unique hf, ⟨x, hm, hd, hg, ?_⟩⟩
  intro y hy
  have hsub := (hg y).1
  have hr := (y.maximal_greatest hf hy x)
  exact ⟨Subset.antisymm hsub hr.1, hr.2.symm⟩

/-- The actual positive-denominator domain and rational curve for the
square vector field. -/
def squareDomain (a : ℝ) : Set ℝ := {t | 0 < 1-a*t}
noncomputable def squareVal (a t : ℝ) : ℝ := a/(1-a*t)

theorem squareDomain_pos (a : ℝ) (ha : 0 < a) :
    squareDomain a = Iio (1/a) := by
  ext t
  change 0 < 1-a*t ↔ t < 1/a
  rw [lt_div_iff₀ ha]
  constructor <;> intro h <;> nlinarith

theorem squareDomain_neg (a : ℝ) (ha : a < 0) :
    squareDomain a = Ioi (1/a) := by
  ext t
  change 0 < 1-a*t ↔ 1/a < t
  rw [div_lt_iff_of_neg ha]
  constructor <;> intro h <;> nlinarith

theorem squareDomain_zero : squareDomain 0 = univ := by ext t; simp [squareDomain]

theorem squareVal_deriv (a t : ℝ) (ht : t ∈ squareDomain a) :
    HasDerivAt (squareVal a) ((squareVal a t)^2) t := by
  change 0 < 1-a*t at ht
  have h := (hasDerivAt_const t a).div
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul a)) ht.ne'
  change HasDerivAt (squareVal a) ((0*(1-a*t)-a*(0-a*1))/(1-a*t)^2) t at h
  convert h using 1
  rw [squareVal, div_pow]
  ring

noncomputable def squareSolution (a : ℝ) : ScalarSolution univ (fun x => x^2) a where
  domain := squareDomain a
  curve := squareVal a
  open_domain := isOpen_Ioi.preimage (by fun_prop : Continuous (fun t : ℝ => 1-a*t))
  ord_domain := by
    rcases lt_trichotomy a 0 with h | rfl | h
    · rw [squareDomain_neg a h]; exact ordConnected_Ioi
    · rw [squareDomain_zero]; exact ordConnected_univ
    · rw [squareDomain_pos a h]; exact ordConnected_Iio
  zero_mem := by simp [squareDomain]
  initial := by simp [squareVal]
  range_mem := fun _ _ => trivial
  ode := squareVal_deriv a

/-- The finite pole is genuinely unbounded in arbitrarily small
neighborhoods from inside the actual domain. -/
theorem square_pole_unbounded (a : ℝ) (ha : a ≠ 0) (M δ : ℝ)
    (hM : 0 < M) (hδ : 0 < δ) :
    ∃ t ∈ squareDomain a, |t-1/a| < δ ∧ M < |squareVal a t| := by
  let e := min (|a|/(M+1)) (|a| * δ/2)
  have hapos : 0 < |a| := abs_pos.mpr ha
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heM : e ≤ |a|/(M+1) := min_le_left _ _
  have heδ : e ≤ |a| * δ/2 := min_le_right _ _
  let t := (1-e)/a
  have hden : 1-a*t=e := by unfold t; field_simp [ha]; ring
  have hgap : t-1/a = -e/a := by unfold t; ring
  refine ⟨t, ?_, ?_, ?_⟩
  · change 0 < 1-a*t
    rwa [hden]
  · rw [hgap, abs_div, abs_neg, abs_of_pos he]
    exact (div_lt_iff₀ hapos).mpr (by nlinarith [mul_pos hapos hδ])
  · rw [squareVal, hden, abs_div, abs_of_pos he]
    have hmul := (le_div_iff₀ (show 0 < M+1 by linarith)).mp heM
    exact (lt_div_iff₀ he).mpr (by nlinarith)

/-- No admissible extension can include the pole: continuity of the actual
candidate-extension curve would force the product (1-at)x(t) to equal a
at the pole, where that product is zero. -/
theorem squareSolution_maximal (a : ℝ) : (squareSolution a).Maximal := by
  intro y hy heq t ht
  by_contra hnot
  change t ∉ squareDomain a at hnot
  have ha : a ≠ 0 := by
    intro h
    subst a
    rw [squareDomain_zero] at hnot
    exact hnot trivial
  have hnot' : 1-a*t ≤ 0 := le_of_not_gt hnot
  have hpole : (1/a) ∈ y.domain := by
    rcases lt_or_gt_of_ne ha with h | h
    · have hp : 1/a ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) h.le
      have htp : t ≤ 1/a := (le_div_iff_of_neg h).mpr (by nlinarith) -- orientation checked below
      exact y.ord_domain.out ht y.zero_mem ⟨htp, hp⟩
    · have hp : 0 ≤ 1/a := div_nonneg (by norm_num) h.le
      have hpt : 1/a ≤ t := (div_le_iff₀ h).mpr (by nlinarith)
      exact y.ord_domain.out y.zero_mem ht ⟨hp, hpt⟩
  have hcl : 1/a ∈ closure (squareDomain a) := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [squareDomain_neg a h, closure_Ioi]; exact mem_Ici.mpr le_rfl
    · rw [squareDomain_pos a h, closure_Iio]; exact mem_Iic.mpr le_rfl
  let P : ℝ → ℝ := fun r => (1-a*r)*y.curve r
  have hcP : ContinuousAt P (1/a) :=
    (by fun_prop : Continuous (fun r : ℝ => 1-a*r)).continuousAt.mul
      (y.ode (1/a) hpole).continuousAt
  have heqP : ∀ r ∈ squareDomain a, P r = a := by
    intro r hr
    have hpos : 0 < 1-a*r := hr
    have hh := heq hr
    change y.curve r = squareVal a r at hh
    rw [show P r = (1-a*r)*y.curve r by rfl, hh, squareVal]
    field_simp [hpos.ne']
  have hp := hcP.continuousWithinAt.eq_const_of_mem_closure hcl heqP
  have hd0 : 1-a*(1/a)=0 := by field_simp [ha]; ring
  change (1-a*(1/a))*y.curve (1/a)=a at hp
  rw [hd0, zero_mul] at hp
  exact ha hp.symm

theorem square_local : ScalarLocalLipschitz univ (fun x : ℝ => x^2) :=
  scalar_local_lipschitz_of_smooth_or_global isOpen_univ
    (Or.inl (by fun_prop : ContDiffOn ℝ 1 (fun x : ℝ => x^2) univ))

theorem squareActualDomain (a : ℝ) (y : ScalarSolution univ (fun x => x^2) a)
    (hy : y.Maximal) :
    y.domain = squareDomain a ∧ EqOn y.curve (squareVal a) y.domain := by
  obtain ⟨hsub, heq⟩ := (squareSolution a).maximal_greatest square_local
    (squareSolution_maximal a) y
  have hsub' := (y.maximal_greatest square_local hy (squareSolution a)).1
  exact ⟨Subset.antisymm hsub hsub', heq⟩

theorem square_duration_nonneg (a t : ℝ) (ha : a ≤ 0) (ht : 0 ≤ t) :
    t ∈ squareDomain a ∧ squareVal a t ≤ 0 := by
  have h : 0 < 1-a*t := by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha ht]
  exact ⟨h, div_nonpos_of_nonpos_of_nonneg ha h.le⟩

/-- Actual continuous semiflow on the largest allowed state space Iic 0,
using nonnegative time as the additive monoid NNReal. -/
noncomputable def squareSemiflow : Flow NNReal (Iic (0 : ℝ)) where
  toFun t a := ⟨squareVal a t, (square_duration_nonneg a t a.property t.coe_nonneg).2⟩
  cont' := by
    unfold Function.uncurry
    apply Continuous.subtype_mk
    have ha : Continuous (fun p : NNReal × Iic (0 : ℝ) => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have ht : Continuous (fun p : NNReal × Iic (0 : ℝ) => (p.1 : ℝ)) :=
      NNReal.continuous_coe.comp continuous_fst
    exact ha.div (continuous_const.sub (ha.mul ht)) fun p =>
      (show 0 < 1-(p.2 : ℝ)*(p.1 : ℝ) from
        (square_duration_nonneg p.2 p.1 p.2.property p.1.coe_nonneg).1).ne'
  map_add' s t a := by
    apply Subtype.ext
    change squareVal a ((s : ℝ)+(t : ℝ)) =
      squareVal (squareVal a t) s
    have hst := (square_duration_nonneg a ((s : ℝ)+t) a.property (by positivity)).1
    have ht := (square_duration_nonneg a t a.property t.coe_nonneg).1
    change 0 < 1-(a : ℝ)*((s : ℝ)+t) at hst
    change 0 < 1-(a : ℝ)*(t : ℝ) at ht
    unfold squareVal at *
    have he : 1-(a : ℝ)/(1-(a : ℝ)*(t : ℝ))*(s : ℝ) =
        (1-(a : ℝ)*((s : ℝ)+(t : ℝ)))/(1-(a : ℝ)*(t : ℝ)) := by
      field_simp [ht.ne']
      ring
    rw [he]
    field_simp [ht.ne', hst.ne']
  map_zero' a := Subtype.ext (by simp [squareVal])

/-- Math Workspace anchor: h-3bd50a4b3d1441bc
The actual square-field maximal interval, counterexample to composition
without the intermediate time, and largest invariant state semiflow. -/
theorem square_ode_exercise :
    (∀ a : ℝ, (squareSolution a).Maximal) ∧
    (∀ a : ℝ, ∀ y : ScalarSolution univ (fun x => x^2) a, y.Maximal →
      y.domain = squareDomain a ∧ EqOn y.curve (squareVal a) y.domain) ∧
    squareDomain 0 = univ ∧
    (∀ a < 0, squareDomain a = Ioi (1/a)) ∧
    (∀ a > 0, squareDomain a = Iio (1/a)) ∧
    ((2 : ℝ)+(-2) ∈ (squareSolution 1).domain) ∧
    (squareSolution 1).curve ((2 : ℝ)+(-2)) = 1 ∧
    (2 : ℝ) ∉ (squareSolution 1).domain ∧
    (∀ a (t : ℝ), a ≤ 0 → 0 ≤ t → t ∈ squareDomain a ∧ squareVal a t ≤ 0) ∧
    (∀ t : NNReal, ∀ a : Iic (0 : ℝ), (squareSemiflow t a : ℝ) = squareVal a t) ∧
    (∀ S : Set ℝ, (∀ a ∈ S, ∀ t ≥ 0, t ∈ squareDomain a ∧ squareVal a t ∈ S) →
      S ⊆ Iic 0) := by
  refine ⟨squareSolution_maximal, squareActualDomain, squareDomain_zero,
    squareDomain_neg, squareDomain_pos, ?_, ?_, ?_, square_duration_nonneg,
    fun _ _ => rfl, ?_⟩
  · change 0 < 1-1*((2 : ℝ)+ -2)
    norm_num
  · change squareVal 1 ((2 : ℝ)+ -2) = 1
    norm_num [squareVal]
  · change ¬ 0 < 1-1*(2 : ℝ)
    norm_num
  · intro S hS a ha
    change a ≤ 0
    by_contra hn
    have hp : 0 < a := lt_of_not_ge hn
    have ht : 0 ≤ 1/a := div_nonneg (by norm_num) hp.le
    have h := (hS a ha (1/a) ht).1
    change 0 < 1-a*(1/a) at h
    field_simp [hp.ne'] at h
    norm_num at h

end MathLibrary.Dynamics

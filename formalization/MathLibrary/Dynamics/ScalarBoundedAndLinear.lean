import MathLibrary.Dynamics.ScalarLocalFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Function Filter Metric
open scoped Topology NNReal
namespace MathLibrary.Dynamics

/-- A bounded vector field gives the claimed linear growth estimate along
the genuine trajectory at every actually defined time. -/
theorem scalar_bounded_growth {I : Set ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ z ∈ I, ‖f z‖ ≤ M) {a : ℝ} (x : ScalarSolution I f a)
    (t : ℝ) (ht : t ∈ x.domain) :
    ‖x.curve t‖ ≤ ‖a‖ + M * |t| := by
  have hC : Convex ℝ x.domain := convex_iff_ordConnected.mpr x.ord_domain
  have hD (s : ℝ) (hs : s ∈ x.domain) : DifferentiableAt ℝ x.curve s :=
    (x.ode s hs).differentiableAt
  have hb (s : ℝ) (hs : s ∈ x.domain) : ‖deriv x.curve s‖ ≤ M := by
    rw [(x.ode s hs).deriv]
    exact hM _ (x.range_mem hs)
  have hdiff := hC.norm_image_sub_le_of_norm_deriv_le hD hb x.zero_mem ht
  rw [x.initial, sub_zero, Real.norm_eq_abs t] at hdiff
  exact (norm_le_norm_sub_add (x.curve t) a).trans (by linarith [hdiff])

/-- Boundedness of a smooth scalar field on the whole real axis is sufficient
for genuine two-sided global existence. It does not imply global Lipschitz. -/
theorem scalar_bounded_maximal_domain {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 1 f) (hM : 0 ≤ M) (hb : ∀ z, ‖f z‖ ≤ M)
    {a : ℝ} (x : ScalarSolution univ f a) (hx : x.Maximal) :
    x.domain = univ := by
  have hcond : ContDiffOn ℝ 1 f univ ∨
      ((univ : Set ℝ) = univ ∧ ∃ L : NNReal, LipschitzWith L f) := Or.inl hf.contDiffOn
  have hne : x.domain.Nonempty := ⟨0,x.zero_mem⟩
  have hupper : ¬ BddAbove x.domain := by
    intro h
    let β := sSup x.domain
    have hβ : IsLUB x.domain β := isLUB_csSup hne h
    let C := ‖a‖ + M*β
    obtain ⟨t, ht, ht0, htβ, hnot⟩ := (scalar_finite_endpoint_escape
      (I := univ) (K := closedBall 0 C) isOpen_univ hcond x hx
      (isCompact_closedBall 0 C) (subset_univ _) 0 x.zero_mem).1 β hβ
    apply hnot
    rw [mem_closedBall_iff_norm,sub_zero]
    have hh := scalar_bounded_growth (fun z _ => hb z) x t ht
    rw [abs_of_nonneg ht0] at hh
    exact hh.trans (by dsimp [C]; gcongr)
  have hlower : ¬ BddBelow x.domain := by
    intro h
    let α := sInf x.domain
    have hα : IsGLB x.domain α := isGLB_csInf hne h
    let C := ‖a‖ + M*(-α)
    obtain ⟨t, ht, htα, ht0, hnot⟩ := (scalar_finite_endpoint_escape
      (I := univ) (K := closedBall 0 C) isOpen_univ hcond x hx
      (isCompact_closedBall 0 C) (subset_univ _) 0 x.zero_mem).2 α hα
    apply hnot
    rw [mem_closedBall_iff_norm,sub_zero]
    have hh := scalar_bounded_growth (fun z _ => hb z) x t ht
    rw [abs_of_nonpos ht0] at hh
    exact hh.trans (by dsimp [C]; gcongr)
  apply Set.eq_univ_of_forall
  intro t
  obtain ⟨u,hu,hut⟩ := not_bddBelow_iff.mp hlower t
  obtain ⟨v,hv,htv⟩ := not_bddAbove_iff.mp hupper t
  exact x.ord_domain.out hu hv ⟨hut.le,htv.le⟩

/-- A real continuous flow is obtained from all genuine maximal solutions
of a bounded smooth field, using the just-proved general local-flow theorem. -/
theorem scalar_bounded_global_flow {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 1 f) (hM : 0 ≤ M) (hb : ∀ z, ‖f z‖ ≤ M) :
    ∃ Φ : Flow ℝ ℝ, ∀ (a : ℝ) (x : ScalarSolution univ f a),
        x.Maximal → x.domain = univ ∧ ∀ t, Φ t a = x.curve t := by
  classical
  have hc : ContDiffOn ℝ 1 f univ ∨
      ((univ : Set ℝ) = univ ∧ ∃ L : NNReal, LipschitzWith L f) := Or.inl hf.contDiffOn
  have hl := scalar_local_lipschitz_of_smooth_or_global isOpen_univ hc
  have hex (a : ℝ) : ∃ x : ScalarSolution univ f a, x.Maximal := by
    obtain ⟨x,hm,_,_⟩ := scalar_maximal_union hl
      (scalar_local_exists isOpen_univ hl a (mem_univ a))
    exact ⟨x,hm⟩
  choose X HX using hex
  let x : ∀ a : (univ : Set ℝ), ScalarSolution univ f a := fun a => X a
  have hx (a : (univ : Set ℝ)) : (x a).Maximal := HX a
  have hd (a : (univ : Set ℝ)) (t : ℝ) : t ∈ (x a).domain := by
    rw [scalar_bounded_maximal_domain hf hM hb _ (hx a)]
    trivial
  obtain ⟨Ψ,hΨ⟩ := (scalar_local_flow_restrictions (X := univ)
    isOpen_univ ordConnected_univ hc x hx (Subset.rfl)).1 hd (fun _ _ => mem_univ _)
  let i : ℝ → (univ : Set ℝ) := fun a => ⟨a,mem_univ a⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  let Φ : Flow ℝ ℝ := {
    toFun := fun t a => Ψ t (i a)
    cont' := continuous_subtype_val.comp (Ψ.cont'.comp (continuous_fst.prodMk (hi.comp continuous_snd)))
    map_zero' := by intro a; simp [i]
    map_add' := by
      intro s t a
      change (Ψ (s+t) (i a) : ℝ) = (Ψ s (i (Ψ t (i a))) : ℝ)
      rw [Ψ.map_add'] }
  refine ⟨Φ, ?_⟩
  intro a y hy
  have hyD := scalar_bounded_maximal_domain hf hM hb y hy
  refine ⟨hyD,fun t => ?_⟩
  have he := scalar_overlap_unique hl (X a) y
    ⟨by exact hd (i a) t,by rw [hyD]; trivial⟩
  exact (hΨ (i a) t).trans he

/-- The explicit smooth bounded counterexample in the paired exercise. -/
theorem sin_square_not_global_lipschitz :
    ContDiff ℝ 1 (fun x : ℝ => Real.sin (x^2)) ∧
    (∀ x : ℝ, ‖Real.sin (x^2)‖ ≤ 1) ∧
    ¬ ∃ L : NNReal, LipschitzWith L (fun x : ℝ => Real.sin (x^2)) := by
  constructor
  · fun_prop
  constructor
  · intro x
    exact Real.abs_sin_le_one _
  · rintro ⟨L,hL⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ((L : ℝ)^2/(2*Real.pi))
    have hnp : (L : ℝ)^2 < 2*Real.pi*(n : ℝ) := by
      have h := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hn
      linarith
    let z := Real.sqrt (2*Real.pi*(n : ℝ))
    have hz : 0 ≤ z := Real.sqrt_nonneg _
    have hzsq : z^2 = 2*Real.pi*(n : ℝ) := Real.sq_sqrt (by positivity)
    have hzL : (L : ℝ) < z := by
      by_contra! hh
      have := mul_le_mul hh hh hz L.coe_nonneg
      nlinarith [hzsq,hnp]
    have hder : HasDerivAt (fun x : ℝ => Real.sin (x^2))
        (2*z*Real.cos (z^2)) z := by
      convert ((hasDerivAt_id z).pow 2).sin using 1
      simp [id]
      ring
    have hcos : Real.cos (z^2) = 1 := by
      rw [hzsq, mul_comm]
      exact Real.cos_nat_mul_two_pi n
    have hnorm := norm_deriv_le_of_lipschitz (x₀ := z) hL
    rw [hder.deriv,hcos,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hnorm
    linarith

/-- Math Workspace anchor: h-ec12fc09057cb224
Paired exercise: all bounded C¹ fields give genuine global flows, and
the source's named field is bounded C¹ but has no global Lipschitz constant. -/
theorem scalar_bounded_field_exercise :
    (∀ f : ℝ → ℝ, ∀ M : ℝ, ContDiff ℝ 1 f → 0 ≤ M →
      (∀ z, ‖f z‖ ≤ M) → ∃ Φ : Flow ℝ ℝ,
        ∀ (a : ℝ) (x : ScalarSolution univ f a), x.Maximal →
          x.domain = univ ∧ ∀ t, Φ t a = x.curve t) ∧
    (ContDiff ℝ 1 (fun x : ℝ => Real.sin (x^2)) ∧
      (∀ x : ℝ, ‖Real.sin (x^2)‖ ≤ 1) ∧
      ¬ ∃ L : NNReal, LipschitzWith L (fun x : ℝ => Real.sin (x^2))) :=
  ⟨fun _ _ hf hM hb => scalar_bounded_global_flow hf hM hb,sin_square_not_global_lipschitz⟩

/-- Explicit real-time linear ODE trajectory, for any real coefficient. -/
noncomputable def linearScalarVal (c a t : ℝ) : ℝ := a * Real.exp (c*t)

theorem linearScalarVal_deriv (c a t : ℝ) :
    HasDerivAt (linearScalarVal c a) (c*linearScalarVal c a t) t := by
  have h := (((hasDerivAt_id t).const_mul c).exp).const_mul a
  convert h using 1; simp [linearScalarVal]; ring

noncomputable def linearScalarSolution (c a : ℝ) : ScalarSolution univ (fun z => c*z) a where
  domain := univ
  curve := linearScalarVal c a
  open_domain := isOpen_univ
  ord_domain := ordConnected_univ
  zero_mem := mem_univ _
  initial := by simp [linearScalarVal]
  range_mem := fun _ _ => mem_univ _
  ode := fun t _ => linearScalarVal_deriv c a t

theorem linearScalarLipschitz (c : ℝ) :
    LipschitzWith ‖c‖₊ (fun z : ℝ => c*z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, coe_nnnorm, Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact le_rfl

/-- Exact image of the closed unit interval, not merely an invariant bound. -/
theorem linearScalar_unit_image (c t : ℝ) :
    (fun a => linearScalarVal c a t) '' Icc (0 : ℝ) 1 = Icc 0 (Real.exp (c*t)) := by
  have hE := Real.exp_pos (c*t)
  ext z
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨mul_nonneg ha.1 hE.le,
      by simpa [linearScalarVal] using mul_le_mul_of_nonneg_right ha.2 hE.le⟩
  · intro hz
    refine ⟨z / Real.exp (c*t),⟨div_nonneg hz.1 hE.le,
      (div_le_one hE).mpr hz.2⟩,?_⟩
    dsimp [linearScalarVal]
    field_simp

/-- At each positive time, negative coefficient gives a proper image of
the unit interval, positive coefficient sends 1 out, and zero is identity. -/
theorem linearScalar_unit_time_behavior (c t : ℝ) (ht : 0 < t) :
    (c < 0 → (1 : ℝ) ∉ (fun a => linearScalarVal c a t) '' Icc (0 : ℝ) 1) ∧
    (0 < c → 1 < linearScalarVal c 1 t) ∧
    (c = 0 → ∀ a : ℝ, linearScalarVal c a t = a) := by
  refine ⟨?_,?_,?_⟩
  · intro hc
    rw [linearScalar_unit_image]
    intro h
    have hE := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hc ht)
    exact (not_lt_of_ge h.2) hE
  · intro hc
    simp only [linearScalarVal,one_mul]
    exact Real.one_lt_exp_iff.mpr (mul_pos hc ht)
  · intro hc a
    simp [linearScalarVal,hc]

/-- Math Workspace anchor: h-23f5e38f87ff86e3
Genuine full scalar flow, exact maximal trajectories, and precise
classification on the closed unit interval. -/
theorem linearScalar_flow_example (c : ℝ) :
    (∃ Φ : Flow ℝ ℝ, (∀ a t, Φ t a = linearScalarVal c a t) ∧
      ∀ (a : ℝ) (x : ScalarSolution univ (fun z => c*z) a), x.Maximal →
        x.domain = univ ∧ ∀ t, x.curve t = linearScalarVal c a t) ∧
    ((∃ Φ : Flow NNReal (Icc (0 : ℝ) 1), ∀ a t,
        (Φ t a : ℝ) = linearScalarVal c a t) ↔ c ≤ 0) ∧
    ((∃ Φ : Flow ℝ (Icc (0 : ℝ) 1), ∀ a t,
        (Φ t a : ℝ) = linearScalarVal c a t) ↔ c = 0) := by
  let L := ‖c‖₊
  have hL := linearScalarLipschitz c
  have hc : ContDiffOn ℝ 1 (fun z : ℝ => c*z) univ ∨
      ((univ : Set ℝ) = univ ∧ ∃ L' : NNReal, LipschitzWith L' (fun z : ℝ => c*z)) :=
    Or.inr ⟨rfl,L,hL⟩
  have hl := scalar_local_lipschitz_of_smooth_or_global isOpen_univ hc
  have hmax (a : ℝ) : (linearScalarSolution c a).Maximal :=
    fun _ _ _ => subset_univ _
  obtain ⟨hD,Φ,hΦ⟩ := scalar_global_lipschitz_flow hL
  refine ⟨⟨Φ,fun a t => hΦ a (linearScalarSolution c a) (hmax a) t,?_⟩,?_⟩
  · intro a x hx
    refine ⟨hD a x hx, fun t => ?_⟩
    exact (hΦ a x hx t).symm.trans (hΦ a (linearScalarSolution c a) (hmax a) t)
  let X : Set ℝ := Icc 0 1
  let x : ∀ a : (univ : Set ℝ), ScalarSolution univ (fun z : ℝ => c*z) a :=
    fun a => linearScalarSolution c a
  have H := scalar_local_flow_restrictions (X := X) isOpen_univ ordConnected_univ hc
    x (fun a => hmax a) (subset_univ _)
  constructor
  · constructor
    · rintro ⟨Ψ,hΨ⟩
      let a : X := ⟨1,by simp [X]⟩
      have h := (Ψ 1 a).property.2
      rw [hΨ] at h
      have : Real.exp c ≤ 1 := by simpa [linearScalarVal,a] using h
      exact Real.exp_le_one_iff.mp this
    · intro hc0
      exact H.2 (fun _ _ => mem_univ _) (fun a t => by
        change linearScalarVal c (a : ℝ) t ∈ Icc 0 1
        have hE := Real.exp_pos (c*(t : ℝ))
        have hE1 : Real.exp (c*(t : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc0 t.coe_nonneg)
        exact ⟨mul_nonneg a.property.1 hE.le,
          (mul_le_mul_of_nonneg_right a.property.2 hE.le).trans (by simpa using hE1)⟩)
  · constructor
    · rintro ⟨Ψ,hΨ⟩
      let a : X := ⟨1,by simp [X]⟩
      have h := (Ψ 1 a).property.2
      have h' := (Ψ (-1) a).property.2
      rw [hΨ] at h h'
      have h1 : Real.exp c ≤ 1 := by simpa [linearScalarVal,a] using h
      have h2 : Real.exp (-c) ≤ 1 := by simpa [linearScalarVal,a] using h'
      linarith [Real.exp_le_one_iff.mp h1,Real.exp_le_one_iff.mp h2]
    · intro hc0
      exact H.1 (fun _ _ => mem_univ _) (fun a t => by
        change linearScalarVal c (a : ℝ) t ∈ Icc 0 1
        simp [linearScalarVal,hc0])

end MathLibrary.Dynamics

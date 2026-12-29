import MathLibrary.Dynamics.ScalarLocalFlow

open Set Function Filter Metric
open scoped Topology NNReal
namespace MathLibrary.Dynamics

noncomputable def logisticDen (a t : ℝ) := 1-a+a*Real.exp t
noncomputable def logisticVal (a t : ℝ) := a*Real.exp t / logisticDen a t
def logisticDomain (a : ℝ) : Set ℝ := {t | 0 < logisticDen a t}
noncomputable def logisticPole (a : ℝ) := Real.log (1-1/a)

theorem logistic_den_factor (a t : ℝ) (ha : a ≠ 0) :
    logisticDen a t = a*(Real.exp t-(1-1/a)) := by
  unfold logisticDen
  field_simp [ha]
  ring

theorem logistic_domain_neg (a : ℝ) (ha : a < 0) :
    logisticDomain a = Iio (logisticPole a) ∧ 0 < logisticPole a := by
  have h1 : 1 < 1-1/a := by have := div_neg_of_pos_of_neg (by norm_num : 0 < (1:ℝ)) ha; linarith
  refine ⟨?_, Real.log_pos h1⟩
  ext t
  change 0 < logisticDen a t ↔ t < Real.log (1-1/a)
  rw [logistic_den_factor a t ha.ne,Real.lt_log_iff_exp_lt (by linarith)]
  rw [mul_pos_iff]
  constructor <;> intro h
  · rcases h with h | h
    · linarith [h.1]
    · linarith [h.2]
  · exact Or.inr ⟨ha,by linarith⟩

theorem logistic_domain_unit (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    logisticDomain a = univ := by
  ext t
  change 0 < 1-a+a*Real.exp t ↔ True
  constructor
  · intro _; trivial
  · intro _
    by_cases h : a = 0
    · simp [h]
    · have hp : 0 < a*Real.exp t := mul_pos (lt_of_le_of_ne ha.1 (Ne.symm h)) (Real.exp_pos _)
      linarith [ha.2]

theorem logistic_domain_gt_one (a : ℝ) (ha : 1 < a) :
    logisticDomain a = Ioi (logisticPole a) ∧ logisticPole a < 0 := by
  have ha0 : 0 < a := by linarith
  have hpos : 0 < 1-1/a := by
    have := (div_lt_one ha0).mpr ha
    linarith
  have hlt : 1-1/a < 1 := by have := div_pos (by norm_num : 0 < (1:ℝ)) ha0; linarith
  refine ⟨?_,Real.log_neg hpos hlt⟩
  ext t
  change 0 < logisticDen a t ↔ Real.log (1-1/a) < t
  rw [logistic_den_factor a t ha0.ne', Real.log_lt_iff_lt_exp hpos,mul_pos_iff]
  constructor <;> intro h
  · rcases h with h | h
    · linarith [h.2]
    · linarith [h.1]
  · exact Or.inl ⟨ha0,by linarith⟩

theorem logistic_pole_zero (a : ℝ) (ha : a < 0 ∨ 1 < a) :
    logisticDen a (logisticPole a) = 0 ∧ a*Real.exp (logisticPole a) ≠ 0 := by
  have ha0 : a ≠ 0 := by rcases ha with h|h <;> linarith
  have hp : 0 < 1-1/a := by
    rcases ha with h|h
    · have := div_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 1) h
      linarith
    · have := (div_lt_one (by linarith : 0 < a)).mpr h
      linarith
  refine ⟨?_,mul_ne_zero ha0 (Real.exp_ne_zero _)⟩
  rw [logistic_den_factor _ _ ha0, logisticPole, Real.exp_log hp,sub_self,mul_zero]

theorem logistic_poles_iff (a : ℝ) :
    (∃ t, logisticDen a t = 0) ↔ a < 0 ∨ 1 < a := by
  constructor
  · rintro ⟨t,ht⟩
    by_contra h
    push Not at h
    have hp : t ∈ logisticDomain a := by
      rw [logistic_domain_unit a ⟨h.1,h.2⟩]
      trivial
    change 0 < logisticDen a t at hp
    linarith
  · intro h
    exact ⟨logisticPole a,(logistic_pole_zero a h).1⟩

theorem logistic_constants (t : ℝ) :
    logisticVal 0 t = 0 ∧ logisticVal 1 t = 1 := by
  simp [logisticVal,logisticDen,Real.exp_ne_zero]

theorem logistic_val_deriv (a t : ℝ) (ht : t ∈ logisticDomain a) :
    HasDerivAt (logisticVal a) (logisticVal a t*(1-logisticVal a t)) t := by
  have hpos : 0 < logisticDen a t := ht
  have hn : HasDerivAt (fun t : ℝ => a*Real.exp t) (a*Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul a
  have hd : HasDerivAt (logisticDen a) (a*Real.exp t) t := by
    change HasDerivAt (fun t : ℝ => 1-a+a*Real.exp t) (a*Real.exp t) t
    exact hn.const_add (1-a)
  have h := hn.div hd hpos.ne'
  convert h using 1
  unfold logisticVal
  field_simp [hpos.ne']

theorem logistic_derivative_formula (a t : ℝ) (ht : t ∈ logisticDomain a) :
    HasDerivAt (logisticVal a) (a*(1-a)*Real.exp t/(logisticDen a t)^2) t := by
  have hp : 0 < logisticDen a t := ht
  convert logistic_val_deriv a t ht using 1
  unfold logisticVal
  field_simp [hp.ne']
  unfold logisticDen
  ring

noncomputable def logisticSolution (a : ℝ) : ScalarSolution univ (fun x => x*(1-x)) a where
  domain := logisticDomain a
  curve := logisticVal a
  open_domain := by
    change IsOpen (logisticDen a ⁻¹' Ioi 0)
    exact isOpen_Ioi.preimage (by unfold logisticDen; fun_prop)
  ord_domain := by
    by_cases hn : a < 0
    · rw [(logistic_domain_neg a hn).1]; exact ordConnected_Iio
    · by_cases hg : 1 < a
      · rw [(logistic_domain_gt_one a hg).1]; exact ordConnected_Ioi
      · rw [logistic_domain_unit a ⟨le_of_not_gt hn,le_of_not_gt hg⟩]; exact ordConnected_univ
  zero_mem := by change 0 < logisticDen a 0; simp [logisticDen]
  initial := by simp [logisticVal,logisticDen]
  range_mem := fun _ _ => mem_univ _
  ode := logistic_val_deriv a

/-- On either finite pole the actual denominator vanishes and the numerator
does not. Any longer continuous solution would force equality at that pole. -/
theorem logistic_maximal (a : ℝ) : (logisticSolution a).Maximal := by
  intro y hy heq t ht
  by_contra hnot
  change t ∉ logisticDomain a at hnot
  have ha : a < 0 ∨ 1 < a := by
    by_contra h
    push Not at h
    rw [logistic_domain_unit a ⟨h.1,h.2⟩] at hnot
    exact hnot trivial
  have hpole : logisticPole a ∈ y.domain := by
    rcases ha with h|h
    · obtain ⟨hd,hp⟩ := logistic_domain_neg a h
      rw [hd] at hnot
      exact y.ord_domain.out y.zero_mem ht ⟨hp.le,le_of_not_gt hnot⟩
    · obtain ⟨hd,hp⟩ := logistic_domain_gt_one a h
      rw [hd] at hnot
      exact y.ord_domain.out ht y.zero_mem ⟨le_of_not_gt hnot,hp.le⟩
  have hcl : logisticPole a ∈ closure (logisticDomain a) := by
    rcases ha with h|h
    · rw [(logistic_domain_neg a h).1,closure_Iio]; exact mem_Iic.mpr le_rfl
    · rw [(logistic_domain_gt_one a h).1,closure_Ioi]; exact mem_Ici.mpr le_rfl
  let F : ℝ → ℝ := fun t => logisticDen a t * y.curve t - a*Real.exp t
  have hc : ContinuousAt F (logisticPole a) :=
    ((by unfold logisticDen; fun_prop : Continuous (logisticDen a)).continuousAt.mul
      (y.ode _ hpole).continuousAt).sub (by fun_prop)
  have hF (t : ℝ) (ht : t ∈ logisticDomain a) : F t = 0 := by
    have h := heq ht
    change y.curve t = logisticVal a t at h
    have hp : 0 < logisticDen a t := ht
    dsimp [F]
    rw [h,logisticVal]
    field_simp [hp.ne']
    ring
  have hzero := hc.continuousWithinAt.eq_const_of_mem_closure hcl hF
  have ⟨hd,hn⟩ := logistic_pole_zero a ha
  change logisticDen a (logisticPole a)*y.curve (logisticPole a)-a*Real.exp (logisticPole a)=0 at hzero
  rw [hd,zero_mul,zero_sub,neg_eq_zero] at hzero
  exact hn hzero

theorem logistic_local : ScalarLocalLipschitz univ (fun x : ℝ => x*(1-x)) :=
  scalar_local_lipschitz_of_smooth_or_global isOpen_univ
    (Or.inl (by fun_prop : ContDiffOn ℝ 1 (fun x : ℝ => x*(1-x)) univ))

theorem logistic_actual_domain (a : ℝ) (y : ScalarSolution univ (fun x => x*(1-x)) a)
    (hy : y.Maximal) :
    y.domain = logisticDomain a ∧ EqOn y.curve (logisticVal a) y.domain := by
  obtain ⟨hsub,heq⟩ := (logisticSolution a).maximal_greatest logistic_local (logistic_maximal a) y
  have hh := (y.maximal_greatest logistic_local hy (logisticSolution a)).1
  exact ⟨Subset.antisymm hsub hh,heq⟩

theorem logistic_unit_invariant (a t : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    t ∈ logisticDomain a ∧ logisticVal a t ∈ Icc (0:ℝ) 1 := by
  have ht : t ∈ logisticDomain a := by rw [logistic_domain_unit a ha]; trivial
  have hpos : 0 < logisticDen a t := ht
  refine ⟨ht,div_nonneg (mul_nonneg ha.1 (Real.exp_pos _).le) hpos.le,?_⟩
  apply (div_le_one hpos).mpr
  dsimp [logisticDen]
  linarith [ha.2]

theorem logistic_nonneg_invariant (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    t ∈ logisticDomain a ∧ 0 ≤ logisticVal a t := by
  have hE : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  have hden : 0 < logisticDen a t := by
    dsimp [logisticDen]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hE)]
  exact ⟨hden,div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hden.le⟩

noncomputable def logisticBound (t : ℝ) := Real.exp t/(Real.exp t-1)
noncomputable def logisticInverse (t b : ℝ) := b/(Real.exp t-b*(Real.exp t-1))

theorem logistic_bound_gt_one (t : ℝ) (ht : 0 < t) : 1 < logisticBound t := by
  have he := Real.one_lt_exp_iff.mpr ht
  apply (lt_div_iff₀ (by linarith : 0 < Real.exp t-1)).mpr
  linarith

theorem logistic_lt_bound (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    0 ≤ logisticVal a t ∧ logisticVal a t < logisticBound t := by
  have hE : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have ⟨hd,hv⟩ := logistic_nonneg_invariant a t ha ht.le
  have hd' : 0 < logisticDen a t := hd
  refine ⟨hv,?_⟩
  unfold logisticVal logisticBound
  rw [div_lt_div_iff₀ hd' (by linarith : 0 < Real.exp t-1)]
  unfold logisticDen
  nlinarith [Real.exp_pos t]

/-- Exact inverse initial value, existence and uniqueness for every nonnegative
terminal state. The algebra is valid only on the genuine positive denominator. -/
theorem logistic_inverse_range (t b : ℝ) (ht : 0 < t) (hb : 0 ≤ b) :
    ((∃ a : ℝ, 0 ≤ a ∧ logisticVal a t = b) ↔ b < logisticBound t) ∧
    (b < logisticBound t →
      0 ≤ logisticInverse t b ∧ logisticVal (logisticInverse t b) t = b ∧
      ∀ a : ℝ, 0 ≤ a → logisticVal a t = b → a = logisticInverse t b) := by
  have hE : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hE' : 0 < Real.exp t-1 := by linarith
  let d := Real.exp t-b*(Real.exp t-1)
  have hpos (h : b < logisticBound t) : 0 < d := by
    have hh := (lt_div_iff₀ hE').mp h
    dsimp [d]
    linarith
  have hsolve (a : ℝ) (ha : 0 ≤ a) :
      logisticVal a t = b ↔ b = a*d := by
    have hp : 0 < logisticDen a t := (logistic_nonneg_invariant a t ha ht.le).1
    unfold logisticVal
    rw [div_eq_iff hp.ne']
    unfold logisticDen
    dsimp [d]
    constructor <;> intro h <;> linarith
  have hInv (h : b < logisticBound t) :
      0 ≤ logisticInverse t b ∧ logisticVal (logisticInverse t b) t = b ∧
      ∀ a : ℝ, 0 ≤ a → logisticVal a t = b → a = logisticInverse t b := by
    have hd := hpos h
    have hi : 0 ≤ logisticInverse t b := div_nonneg hb hd.le
    refine ⟨hi, (hsolve _ hi).mpr ?_,?_⟩
    · change b = b/d*d
      field_simp [hd.ne']
    · intro a ha he
      have H := (hsolve a ha).mp he
      change a = b/d
      exact (eq_div_iff hd.ne').mpr H.symm
  refine ⟨⟨?_,fun h => ⟨logisticInverse t b,(hInv h).1,(hInv h).2.1⟩⟩,hInv⟩
  rintro ⟨a,ha,he⟩
  rw [← he]
  exact (logistic_lt_bound a t ha ht).2

theorem logistic_backward_domain (t b : ℝ) (ht : 0 < t) :
    ((-t) ∈ logisticDomain b ↔ b < logisticBound t) ∧
    (b < logisticBound t → logisticVal b (-t) = logisticInverse t b) ∧
    (b = logisticBound t → logisticDen b (-t) = 0) ∧
    (logisticBound t < b → logisticDen b (-t) < 0) := by
  have he := Real.exp_pos t
  have hE' : 0 < Real.exp t-1 := by linarith [Real.one_lt_exp_iff.mpr ht]
  let d := Real.exp t-b*(Real.exp t-1)
  have hd : logisticDen b (-t) * Real.exp t = d := by
    unfold logisticDen
    rw [Real.exp_neg]
    dsimp [d]
    field_simp [he.ne']
    ring
  have hiff : b < logisticBound t ↔ 0 < d := by
    unfold logisticBound
    rw [lt_div_iff₀ hE']
    dsimp [d]
    constructor <;> intro h <;> linarith
  refine ⟨?_,?_,?_,?_⟩
  · change 0 < logisticDen b (-t) ↔ b < logisticBound t
    rw [hiff,← hd]
    exact ⟨fun h => mul_pos h he, fun h => pos_of_mul_pos_left h he.le⟩
  · intro h
    have hdp := hiff.mp h
    have hp : 0 < logisticDen b (-t) := pos_of_mul_pos_left (hd ▸ hdp) he.le
    unfold logisticVal logisticInverse
    rw [Real.exp_neg]
    change b * (Real.exp t)⁻¹ / logisticDen b (-t) = b / d
    rw [← hd]
    field_simp [he.ne',hp.ne']
  · intro h
    have hz : d = 0 := by
      dsimp [d]
      have hh : b*(Real.exp t-1) = Real.exp t := (eq_div_iff hE'.ne').mp h
      linarith
    rw [hz] at hd
    exact (mul_eq_zero.mp hd).resolve_right he.ne'
  · intro h
    have hneg : d < 0 := by
      have hh := (div_lt_iff₀ hE').mp h
      dsimp [d]
      linarith
    exact neg_of_mul_neg_left (hd ▸ hneg) he.le

/-- For terminal states beyond the inverse range, the left logarithmic
endpoint is equal to or later than the requested negative time. -/
theorem logistic_backward_pole (t b : ℝ) (ht : 0 < t) (hb : logisticBound t ≤ b) :
    1 < b ∧ logisticDomain b = Ioi (logisticPole b) ∧ -t ≤ logisticPole b ∧
    (b = logisticBound t → -t = logisticPole b) ∧
    (logisticBound t < b → -t < logisticPole b) := by
  have hb1 := (logistic_bound_gt_one t ht).trans_le hb
  have hd := (logistic_domain_gt_one b hb1).1
  have hback := logistic_backward_domain t b ht
  have hn : -t ∉ logisticDomain b := fun h => (not_lt_of_ge hb) (hback.1.mp h)
  have hn' : -t ≤ logisticPole b := by rw [hd] at hn; exact le_of_not_gt hn
  have hb0 : 0 < b := by linarith
  have harg : 0 < 1-1/b := by have := (div_lt_one hb0).mpr hb1; linarith
  refine ⟨hb1,hd,hn',?_,?_⟩
  · intro h
    have hz := hback.2.2.1 h
    rw [logistic_den_factor b (-t) hb0.ne'] at hz
    have hE : Real.exp (-t) = 1-1/b := by
      have := (mul_eq_zero.mp hz).resolve_left hb0.ne'
      linarith
    rw [← Real.log_exp (-t),hE,logisticPole]
  · intro h
    have hneg := hback.2.2.2 h
    rw [logistic_den_factor b (-t) hb0.ne'] at hneg
    have hh := neg_of_mul_neg_right hneg hb0.le
    exact (Real.lt_log_iff_exp_lt harg).mpr (by linarith)

theorem logistic_nonneg_image (t : ℝ) (ht : 0 < t) :
    (fun a => logisticVal a t) '' Ici (0:ℝ) = Ico 0 (logisticBound t) := by
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact logistic_lt_bound a t ha ht
  · intro hb
    obtain ⟨a,ha,he⟩ := (logistic_inverse_range t b ht hb.1).1.mpr hb.2
    exact ⟨a,ha,he⟩

/-- The actual logistic scalar field is not globally Lipschitz. -/
theorem logistic_not_global_lipschitz :
    ¬ ∃ L : NNReal, LipschitzWith L (fun x : ℝ => x*(1-x)) := by
  rintro ⟨L,hL⟩
  let x : ℝ := (L : ℝ)+2
  have hx : 0 < x := by dsimp [x]; positivity
  have h := hL.norm_sub_le x 0
  simp only [zero_mul,sub_zero,Real.norm_eq_abs,abs_mul,abs_of_pos hx] at h
  have hneg : 1-x ≤ 0 := by dsimp [x]; linarith [L.coe_nonneg]
  rw [abs_of_nonpos hneg] at h
  have hh : - (1-x) ≤ (L : ℝ) := le_of_mul_le_mul_left (by simpa [mul_comm] using h) hx
  dsimp [x] at hh
  linarith

/-- Math Workspace anchor: h-f8c688a0cd3dc107
The actual logistic solution family restricts to a full unit-interval flow
and nonnegative-state nonnegative-time semiflow, but not to a full real
semiflow or a full nonnegative-state flow. -/
theorem logistic_flow_classification :
    (∃ Φ : Flow ℝ (Icc (0:ℝ) 1), ∀ a t, (Φ t a : ℝ) = logisticVal a t) ∧
    (∃ Φ : Flow NNReal (Ici (0:ℝ)), ∀ a t, (Φ t a : ℝ) = logisticVal a t) ∧
    (¬ ∀ a : ℝ, ∀ t ≥ 0, t ∈ logisticDomain a) ∧
    (¬ ∀ a ≥ 0, ∀ t : ℝ, t ∈ logisticDomain a) := by
  have hc : ContDiffOn ℝ 1 (fun x : ℝ => x*(1-x)) univ ∨
      ((univ : Set ℝ) = univ ∧ ∃ L : NNReal, LipschitzWith L (fun x : ℝ => x*(1-x))) :=
    Or.inl (by fun_prop)
  let x : ∀ a : (univ : Set ℝ), ScalarSolution univ (fun x => x*(1-x)) a :=
    fun a => logisticSolution a
  have h1 := scalar_local_flow_restrictions (X := Icc 0 1) isOpen_univ ordConnected_univ hc
    x (fun a => logistic_maximal a) (subset_univ _)
  have h2 := scalar_local_flow_restrictions (X := Ici 0) isOpen_univ ordConnected_univ hc
    x (fun a => logistic_maximal a) (subset_univ _)
  refine ⟨h1.1 (fun a t => (logistic_unit_invariant a t a.property).1)
    (fun a t => (logistic_unit_invariant a t a.property).2),
    h2.2 (fun a t => (logistic_nonneg_invariant a t a.property t.coe_nonneg).1)
    (fun a t => (logistic_nonneg_invariant a t a.property t.coe_nonneg).2), ?_,?_⟩
  · intro h
    have ⟨hd,hp⟩ := logistic_domain_neg (-1) (by norm_num)
    have he := h (-1) (logisticPole (-1)) hp.le
    rw [hd] at he
    exact (lt_irrefl _) (mem_Iio.mp he)
  · intro h
    have ⟨hd,_⟩ := logistic_domain_gt_one 2 (by norm_num)
    have he := h 2 (by norm_num) (logisticPole 2)
    rw [hd] at he
    exact (lt_irrefl _) (mem_Ioi.mp he)

/-- The half-open image is strictly smaller than the nonnegative reals for
every positive time, and this holds for the actual restricted semiflow. -/
theorem logistic_semiflow_not_surj (Φ : Flow NNReal (Ici (0:ℝ)))
    (hΦ : ∀ a t, (Φ t a : ℝ) = logisticVal a t) (t : NNReal) (ht : 0 < (t : ℝ)) :
    ¬ Surjective (Φ t) := by
  let b : Ici (0:ℝ) := ⟨logisticBound t, (logistic_bound_gt_one t ht).le.trans' (by norm_num)⟩
  intro hs
  obtain ⟨a,ha⟩ := hs b
  have hv := (logistic_lt_bound a t a.property ht).2
  rw [← hΦ a t,ha] at hv
  exact (lt_irrefl _) hv

/-- Math Workspace anchor: h-6abe4453b7f9de2c
Source exercise: all inverse assertions refer to actual maximum domains,
including zero denominator at the limiting endpoint and nonexistence beyond it. -/
theorem logistic_inverse_exercise (t : ℝ) (ht : 0 < t) :
    (fun a => logisticVal a t) '' Ici (0:ℝ) = Ico 0 (logisticBound t) ∧
    ∀ b ≥ 0,
      ((∃ a : ℝ, 0 ≤ a ∧ t ∈ logisticDomain a ∧ logisticVal a t = b) ↔
        b < logisticBound t) ∧
      (b < logisticBound t → 0 ≤ logisticInverse t b ∧
        t ∈ logisticDomain (logisticInverse t b) ∧ logisticVal (logisticInverse t b) t = b ∧
        (-t) ∈ logisticDomain b ∧ logisticVal b (-t) = logisticInverse t b ∧
        ∀ a : ℝ, 0 ≤ a → logisticVal a t = b → a = logisticInverse t b) ∧
      (logisticBound t ≤ b → (-t) ∉ logisticDomain b ∧
        1 < b ∧ logisticDomain b = Ioi (logisticPole b) ∧ -t ≤ logisticPole b ∧
        (b = logisticBound t → -t = logisticPole b) ∧
        (logisticBound t < b → -t < logisticPole b)) := by
  refine ⟨logistic_nonneg_image t ht,?_⟩
  intro b hb
  have H := logistic_inverse_range t b ht hb
  have Hb := logistic_backward_domain t b ht
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨a,ha,_,he⟩
    exact H.1.mp ⟨a,ha,he⟩
  · intro h
    obtain ⟨a,ha,he⟩ := H.1.mpr h
    exact ⟨a,ha,(logistic_nonneg_invariant a t ha ht.le).1,he⟩
  · intro h
    obtain ⟨ha,he,hu⟩ := H.2 h
    exact ⟨ha,(logistic_nonneg_invariant _ t ha ht.le).1,he,Hb.1.mpr h,Hb.2.1 h,hu⟩
  · intro h
    exact ⟨fun h' => (not_lt_of_ge h) (Hb.1.mp h'),logistic_backward_pole t b ht h⟩

end MathLibrary.Dynamics

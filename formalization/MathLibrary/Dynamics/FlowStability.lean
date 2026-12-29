import MathLibrary.Dynamics.PoincareRotation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter Metric Function
open scoped Topology Matrix Matrix.Norms.L2Operator
namespace MathLibrary.Dynamics
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform positive duration on an actual compact subset of the state domain.
The only local-flow assumptions are precisely those in the book's stated
finite-dimensional local-flow prerequisite. -/
theorem compact_flow_uniform_duration {U : Set E} {X : E→E}
    (Φ : C1LocalFlow U X) {K : Set E} (hK : IsCompact K) (hKU : K⊆U) :
    ∃ d : ℝ, 0<d ∧ ∀ x∈K, ∀ t∈Ioo (-d) d, (x,t)∈Φ.domain := by
  have hsub : K ×ˢ {(0:ℝ)} ⊆ Φ.domain := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have ht' : t=0 := ht
    subst t
    exact Φ.initial_mem x (hKU hx)
  obtain ⟨V,J,hVo,hJo,hKV,h0J,hVJ⟩ :=
    generalized_tube_lemma hK isCompact_singleton Φ.open_domain hsub
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hJo.mem_nhds (h0J (show (0:ℝ) ∈ {(0:ℝ)} by simp)))
  refine ⟨d,hd,fun x hx t ht => hVJ ⟨hKV hx,hball ?_⟩⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ht

/-- Math Workspace anchor: h-b9f7636a38e1bea2
A genuine compact-set continuation argument: use a uniform actual
positive time step, the actual flow's translation law and order-connected
time domain. It proves global forward availability directly rather than
postulating a limit extension. -/
theorem compact_flow_continues {U : Set E} {X : E→E}
    (Φ : C1LocalFlow U X) {K : Set E} (hK : IsCompact K) (hKU : K⊆U)
    (x : E) (hx : x∈U)
    (hstay : ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain → Φ.curve (x,t)∈K) :
    ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain := by
  obtain ⟨d,hd,hstep⟩ := compact_flow_uniform_duration Φ hK hKU
  let δ := d/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδwin : δ∈Ioo (-d) d := by
    dsimp [δ]
    exact ⟨by linarith,by linarith⟩
  have h0 := Φ.initial_mem x hx
  have hn (n : ℕ) : (x,(n:ℝ)*δ)∈Φ.domain := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hpos : 0≤(n:ℝ)*δ := by positivity
      have hk := hstay _ hpos ih
      have hs := hstep _ hk δ hδwin
      have hh := (Φ.translate_domain _ _ ih δ).mp hs
      convert hh using 2
      push_cast
      ring
  intro t ht
  obtain ⟨n,hn'⟩ := exists_nat_gt (t/δ)
  have ht' : t≤(n:ℝ)*δ := (div_lt_iff₀ hδ).mp hn' |>.le
  have hseg := (ordConnected_iff.mp (Φ.time_ordConnected x hx)) 0 h0 ((n:ℝ)*δ)
    (hn n) (by positivity)
  exact hseg ⟨ht,ht'⟩

/-- Explicit finite endpoint formulation of the same compact continuation
conclusion. -/
theorem compact_flow_no_finite_endpoint {U : Set E} {X : E→E}
    (Φ : C1LocalFlow U X) {K : Set E} (hK : IsCompact K) (hKU : K⊆U)
    (x : E) (hx : x∈U)
    (hstay : ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain → Φ.curve (x,t)∈K) :
    ¬ BddAbove {t : ℝ | 0≤t ∧ (x,t)∈Φ.domain} := by
  rintro ⟨B,hB⟩
  let t := max (B+1) 0
  have ht : 0≤t := le_max_right _ _
  have hdom := compact_flow_continues Φ hK hKU x hx hstay t ht
  have hle := hB (show t∈{t : ℝ | 0≤t ∧ (x,t)∈Φ.domain} from ⟨ht,hdom⟩)
  have hgt : B<t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  exact (not_lt_of_ge hle) hgt

def FlowStable {U : Set E} {X : E→E} (Φ : C1LocalFlow U X) (p : E) : Prop :=
  p∈U ∧ X p=0 ∧ ∀ ε>0, ∃ δ>0, ball p δ⊆U ∧
    ∀ x∈ball p δ, ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain ∧ ‖Φ.curve (x,t)-p‖<ε

def FlowAttractive {U : Set E} {X : E→E} (Φ : C1LocalFlow U X) (p : E) : Prop :=
  p∈U ∧ X p=0 ∧ ∃ ρ>0, ball p ρ⊆U ∧
    ∀ x∈ball p ρ, (∀ t : ℝ, 0≤t → (x,t)∈Φ.domain) ∧
      Tendsto (fun t : ℝ => Φ.curve (x,t)) atTop (𝓝 p)

def FlowAsymptoticallyStable {U : Set E} {X : E→E} (Φ : C1LocalFlow U X) (p : E) : Prop :=
  FlowStable Φ p ∧ FlowAttractive Φ p

def FlowExponentiallyStable {U : Set E} {X : E→E} (Φ : C1LocalFlow U X) (p : E) : Prop :=
  p∈U ∧ X p=0 ∧ ∃ ρ>0, ∃ C≥1, ∃ γ>0, ball p ρ⊆U ∧
    ∀ x∈ball p ρ, ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain ∧
      ‖Φ.curve (x,t)-p‖≤C*Real.exp (-γ*t)*‖x-p‖

/-- Math Workspace anchor: h-ffc84418060c045a -/
theorem exponential_flow_stability_implies_asymptotic {U : Set E} {X : E→E}
    (Φ : C1LocalFlow U X) (p : E) (h : FlowExponentiallyStable Φ p) :
    FlowAsymptoticallyStable Φ p := by
  obtain ⟨hp,hXp,ρ,hρ,C,hC,γ,hγ,hU,hbound⟩ := h
  have hC0 : 0<C := by linarith
  refine ⟨⟨hp,hXp,?_⟩,⟨hp,hXp,ρ,hρ,hU,?_⟩⟩
  · intro ε hε
    let δ := min ρ (ε/C)
    have hδ : 0<δ := lt_min hρ (div_pos hε hC0)
    have hδρ : δ≤ρ := min_le_left _ _
    have hδC : δ≤ε/C := min_le_right _ _
    have hsub : ball p δ⊆ball p ρ := ball_subset_ball hδρ
    refine ⟨δ,hδ,hsub.trans hU,?_⟩
    intro x hx t ht
    have hx' : ‖x-p‖<δ := by simpa [mem_ball,dist_eq_norm] using hx
    have ⟨hdom,hbd⟩ := hbound x (hsub hx) t ht
    have he : Real.exp (-γ*t)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht)
    refine ⟨hdom,hbd.trans_lt ?_⟩
    calc
      C*Real.exp (-γ*t)*‖x-p‖ ≤ C*1*‖x-p‖ := by gcongr
      _ = C*‖x-p‖ := by ring
      _ < C*(ε/C) := mul_lt_mul_of_pos_left (hx'.trans_le hδC) hC0
      _ = ε := by field_simp
  · intro x hx
    refine ⟨fun t ht => (hbound x hx t ht).1,?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he : Tendsto (fun t : ℝ => Real.exp (-γ*t)) atTop (𝓝 0) := by
      have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hγ (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop))
      simpa [Function.comp_def,neg_mul] using ht
    have hg : Tendsto (fun t : ℝ => C*Real.exp (-γ*t)*‖x-p‖) atTop (𝓝 0) := by
      simpa using (he.const_mul C).mul_const ‖x-p‖
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      ((eventually_ge_atTop (0:ℝ)).mono (fun t ht => (hbound x hx t ht).2)) hg


def transientMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![-1,4;0,-1]
def transientNilpotent : Matrix (Fin 2) (Fin 2) ℝ := !![0,4;0,0]

theorem transientNilpotent_sq : transientNilpotent^2=0 := by
  rw [pow_two,transientNilpotent,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem transientMatrix_split : transientMatrix = -1+transientNilpotent := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [transientMatrix,transientNilpotent,Matrix.one_apply]

theorem real_matrix_exp_square_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M^2=0) :
    NormedSpace.exp M=1+M := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  change (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • M^k)=_
  rw [tsum_eq_sum (s:=Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    have hk' : 2≤k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    have hz : M^k=0 := by rw [← Nat.add_sub_of_le hk',pow_add,hM,zero_mul]
    rw [hz,smul_zero]

theorem transient_matrix_exp (t : ℝ) :
    NormedSpace.exp (t • transientMatrix) =
      Real.exp (-t) • (!![1,4*t;0,1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := t • transientNilpotent
  let R : Matrix (Fin 2) (Fin 2) ℝ := algebraMap ℝ _ (-t)
  have hN : N^2=0 := by dsimp [N]; rw [smul_pow,transientNilpotent_sq,smul_zero]
  have hsplit : t • transientMatrix=R+N := by
    rw [transientMatrix_split,smul_add,smul_neg]
    simp [R,N,Algebra.algebraMap_eq_smul_one,neg_smul]
  have hR : R=Matrix.diagonal (fun _ : Fin 2 => -t) := by
    rw [show R=(-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [R,Algebra.algebraMap_eq_smul_one]]
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul]
    congr
    funext i
    simp
  have hExpR : NormedSpace.exp R=Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hR,Matrix.exp_diagonal,← Matrix.diagonal_one,← Matrix.diagonal_smul]
    congr
    funext i
    simp [Real.exp_eq_exp_ℝ]
  have hcomm : Commute R N := Algebra.commutes (-t) N
  rw [hsplit,Matrix.exp_add_of_commute _ _ hcomm,hExpR,real_matrix_exp_square_zero hN,smul_mul_assoc,one_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [N,transientNilpotent,Matrix.one_apply,smul_eq_mul]; ring

def transientField (x : ℝ × ℝ) : ℝ × ℝ := (-x.1+4*x.2,-x.2)
def transientCurve (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((x.1+4*t*x.2)*Real.exp (-t),x.2*Real.exp (-t))

theorem transient_curve_velocity (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (transientCurve x) (transientField (transientCurve x t)) t := by
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp)
  have hlin : HasDerivAt (fun t : ℝ => x.1+4*t*x.2) (4*x.2) t := by
    simpa using (((hasDerivAt_id t).const_mul 4).mul_const x.2).const_add x.1
  have h : HasDerivAt (transientCurve x)
      (4*x.2*Real.exp (-t)+(x.1+4*t*x.2)*(-Real.exp (-t)),x.2*(-Real.exp (-t))) t :=
    (hlin.mul hE).prodMk (hE.const_mul x.2)
  convert h using 1
  apply Prod.ext <;> simp [transientField,transientCurve]; ring

theorem transient_curve_translate (x : ℝ × ℝ) (s t : ℝ) :
    transientCurve (transientCurve x s) t=transientCurve x (s+t) := by
  apply Prod.ext <;> simp [transientCurve,Real.exp_add] <;> ring

def transientFlow : C1LocalFlow (univ : Set (ℝ × ℝ)) transientField where
  domain := univ
  curve z := transientCurve z.1 z.2
  open_domain := isOpen_univ
  smooth := by
    have hE : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => Real.exp (-z.2)) :=
      Real.contDiff_exp.comp contDiff_snd.neg
    have h1 : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) :=
      contDiff_fst.comp contDiff_fst
    have h2 : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.2) :=
      contDiff_snd.comp contDiff_fst
    exact (((h1.add ((contDiff_const.mul contDiff_snd).mul h2)).mul hE).prodMk
      (h2.mul hE)).contDiffOn
  range_mem := fun _ _ => mem_univ _
  initial_mem := fun _ _ => mem_univ _
  initial := by intro x _; simp [transientCurve]
  time_ordConnected := by intro x _; simpa using (ordConnected_univ : OrdConnected (univ : Set ℝ))
  velocity := fun x t _ => transient_curve_velocity x t
  translate_domain := by intro x s _ t; simp
  translate_value := fun x s t _ _ => transient_curve_translate x s t

theorem transient_curve_matrix_action (x : ℝ × ℝ) (t : ℝ) :
    (NormedSpace.exp (t • transientMatrix)).mulVec ![x.1,x.2] =
      ![(transientCurve x t).1,(transientCurve x t).2] := by
  rw [transient_matrix_exp]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct,Fin.sum_univ_two,transientCurve,smul_eq_mul] <;> ring

theorem transient_curve_tendsto (x : ℝ × ℝ) :
    Tendsto (transientCurve x) atTop (𝓝 (0,0)) := by
  have hE := Real.tendsto_exp_neg_atTop_nhds_zero
  have hT : Tendsto (fun t : ℝ => t*Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h1 : Tendsto (fun t : ℝ => (x.1+4*t*x.2)*Real.exp (-t)) atTop (𝓝 0) := by
    have h := (hE.const_mul x.1).add (hT.const_mul (4*x.2))
    simp only [mul_zero,add_zero] at h
    convert h using 1
    funext t
    ring
  have h2 : Tendsto (fun t : ℝ => x.2*Real.exp (-t)) atTop (𝓝 0) := by
    simpa using hE.const_mul x.2
  exact h1.prodMk_nhds h2

def transientDistSq (x : ℝ × ℝ) (t : ℝ) : ℝ :=
  (transientCurve x t).1^2+(transientCurve x t).2^2

theorem transient_initial_growth (h : ℝ) (hh : h≠0) :
    HasDerivAt (transientCurve (h,h)) (3*h,-h) 0 ∧
    HasDerivAt (transientDistSq (h,h)) (4*h^2) 0 ∧
    0<4*h^2 := by
  have hd := transient_curve_velocity (h,h) 0
  have hvel : transientField (transientCurve (h,h) 0)=(3*h,-h) := by
    simp [transientField,transientCurve]
    ring
  rw [hvel] at hd
  have hd1 : HasDerivAt (fun t => (transientCurve (h,h) t).1) (3*h) 0 := hd.fst
  have hd2 : HasDerivAt (fun t => (transientCurve (h,h) t).2) (-h) 0 := hd.snd
  refine ⟨hd,?_,by positivity⟩
  convert (hd1.pow 2).add (hd2.pow 2) using 1
  norm_num [transientCurve]
  ring


theorem transientDistSq_radius (x : ℝ × ℝ) (t : ℝ) :
    (planarRadius (transientCurve x t))^2=transientDistSq x t := by
  exact Real.sq_sqrt (by positivity)

theorem transientDistSq_smooth (x : ℝ × ℝ) : ContDiff ℝ 1 (transientDistSq x) := by
  have hE : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-t)) :=
    Real.contDiff_exp.comp contDiff_id.neg
  have h1 : ContDiff ℝ 1 (fun t : ℝ => (x.1+4*t*x.2)*Real.exp (-t)) :=
    (contDiff_const.add ((contDiff_const.mul contDiff_id).mul contDiff_const)).mul hE
  have h2 : ContDiff ℝ 1 (fun t : ℝ => x.2*Real.exp (-t)) :=
    contDiff_const.mul hE
  exact (h1.pow 2).add (h2.pow 2)

theorem transient_initial_strict_growth (h : ℝ) (hh : h≠0) :
    ∃ δ>0, StrictMonoOn (fun t => planarRadius (transientCurve (h,h) t)) (Icc 0 δ) := by
  have hd := (transient_initial_growth h hh).2.1
  have hpos := (transient_initial_growth h hh).2.2
  have hdpos : 0<deriv (transientDistSq (h,h)) 0 := by rw [hd.deriv]; exact hpos
  have hc : ContinuousAt (deriv (transientDistSq (h,h))) 0 := (transientDistSq_smooth (h,h)).continuous_deriv_one.continuousAt
  have hnear : {t : ℝ | 0<deriv (transientDistSq (h,h)) t}∈𝓝 0 :=
    continuousAt_const.eventually_lt hc hdpos
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := r/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hm : StrictMonoOn (transientDistSq (h,h)) (Icc 0 δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (transientDistSq_smooth _).continuous.continuousOn
    intro t ht
    have ht' := interior_subset ht
    have hm : t∈ball 0 r := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht'.1]
      dsimp [δ] at ht'
      linarith [ht'.2]
    exact hsub hm
  refine ⟨δ,hδ,?_⟩
  intro a ha b hb hab
  have hs := hm ha hb hab
  rw [← transientDistSq_radius (h,h) a,← transientDistSq_radius (h,h) b] at hs
  have ha' : 0≤planarRadius (transientCurve (h,h) a) := Real.sqrt_nonneg _
  have hb' : 0≤planarRadius (transientCurve (h,h) b) := Real.sqrt_nonneg _
  nlinarith

/-- Math Workspace anchor: h-b3752813fc25c746
The actual complete linear flow has true matrix exponential, convergence,
and transient strictly increasing Euclidean distance from any nonzero
diagonal small initial state. -/
theorem transient_linear_example (h : ℝ) (hh : h≠0) :
    (∀ t : ℝ, ((h,h),t)∈transientFlow.domain ∧
      transientFlow.curve ((h,h),t)=(h*(1+4*t)*Real.exp (-t),h*Real.exp (-t))) ∧
    (∀ t : ℝ, NormedSpace.exp (t • transientMatrix) =
      Real.exp (-t) • (!![1,4*t;0,1] : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    Tendsto (transientCurve (h,h)) atTop (𝓝 (0,0)) ∧
    HasDerivAt (transientCurve (h,h)) (3*h,-h) 0 ∧
    HasDerivAt (transientDistSq (h,h)) (4*h^2) 0 ∧
    0<4*h^2 ∧
    (∃ δ>0, StrictMonoOn (fun t => planarRadius (transientCurve (h,h) t)) (Icc 0 δ)) := by
  have ⟨hv,hd,hpos⟩ := transient_initial_growth h hh
  refine ⟨?_,transient_matrix_exp,transient_curve_tendsto _,hv,hd,hpos,
    transient_initial_strict_growth h hh⟩
  intro t
  refine ⟨mem_univ _,?_⟩
  change transientCurve (h,h) t=_
  apply Prod.ext <;> simp [transientCurve]; ring

end
end MathLibrary.Dynamics

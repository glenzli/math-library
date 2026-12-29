import MathLibrary.Dynamics.LyapunovIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Matrix Set Filter Metric NormedSpace Module
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
namespace MathLibrary.Dynamics
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
private abbrev V := EuclideanSpace ℝ n
private abbrev op := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n)

theorem op_transpose_adjoint (A : Matrix n n ℝ) : op Aᵀ=(op A).adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
  change op (star A)=(op A).adjoint
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact op.toStarRingEquiv.map_star' A

theorem op_lyapunov_equation {A P : Matrix n n ℝ}
    (h : Aᵀ*P+P*A= -1) :
    (op A).adjoint * op P + op P * op A = -1 := by
  have hh := congrArg (fun X : Matrix n n ℝ => op X) h
  simpa only [map_add,map_mul,map_neg,map_one,op_transpose_adjoint] using hh

theorem energy_derivative_formula (P : Matrix n n ℝ) (y : ℝ→V (n:=n))
    {v : V (n:=n)} {t : ℝ} (hd : HasDerivAt y v t) :
    HasDerivAt (fun s => lyapunovEnergy P (y s))
      (⟪y t,op P v⟫_ℝ+⟪v,op P (y t)⟫_ℝ) t := by
  exact hd.inner ℝ ((op P).hasFDerivAt.comp_hasDerivAt t hd)

theorem energy_derivative_bound (A P : Matrix n n ℝ) (hP : Pᵀ=P)
    (hEq : Aᵀ*P+P*A= -1) {L : ℝ} (hL : 0<L) (hPL : ‖P‖≤L)
    (x r : V (n:=n)) (hr : ‖r‖≤(1/(4*L))*‖x‖) :
    ⟪x,op P (op A x+r)⟫_ℝ+⟪op A x+r,op P x⟫_ℝ ≤ -(1/2:ℝ)*‖x‖^2 := by
  have hAdj : (op P).adjoint=op P := by rw [← op_transpose_adjoint,hP]
  have h := congrArg (fun T : V (n:=n) →L[ℝ] V (n:=n) => T x) (op_lyapunov_equation hEq)
  change (op A).adjoint (op P x)+op P (op A x)= -x at h
  have hlin := congrArg (fun z : V (n:=n) => ⟪x,z⟫_ℝ) h
  change ⟪x,(op A).adjoint (op P x)+op P (op A x)⟫_ℝ = ⟪x,-x⟫_ℝ at hlin
  rw [inner_add_right,ContinuousLinearMap.adjoint_inner_right,inner_neg_right,
    inner_self_eq_norm_sq_to_K] at hlin
  change ⟪op A x,op P x⟫_ℝ+⟪x,op P (op A x)⟫_ℝ=-(‖x‖^2) at hlin
  have hrEq : ⟪r,op P x⟫_ℝ=⟪x,op P r⟫_ℝ := calc
    _ = ⟪(op P).adjoint r,x⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := by rw [hAdj,real_inner_comm]
  have hterm : ⟪x,op P r⟫_ℝ≤L*‖x‖*‖r‖ := calc
    _ ≤ ‖x‖*‖op P r‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖*(‖op P‖*‖r‖) :=
      mul_le_mul_of_nonneg_left ((op P).le_opNorm r) (norm_nonneg _)
    _ ≤ ‖x‖*(L*‖r‖) := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM] at hPL
      gcongr
    _ = _ := by ring
  have hterm' : ⟪x,op P r⟫_ℝ≤(1/4:ℝ)*‖x‖^2 :=
    hterm.trans (calc
      L*‖x‖*‖r‖ ≤ L*‖x‖*((1/(4*L))*‖x‖) := by gcongr
      _ = _ := by field_simp)
  rw [map_add,inner_add_right,inner_add_left,hrEq]
  linarith

theorem linearization_residual_closedBall {U : Set (V (n:=n))} {X : V (n:=n)→V (n:=n)}
    {p : V (n:=n)} (hU : IsOpen U) (hp : p∈U) (hzero : X p=0)
    (A : Matrix n n ℝ) (hA : HasFDerivAt X (op A) p) (L : ℝ) (hL : 0<L) :
    ∃ R>0, closedBall p R⊆U ∧ ∀ x∈closedBall p R,
      ‖X x-op A (x-p)‖≤(1/(4*L))*‖x-p‖ := by
  have hres := hA.isLittleO.def (by positivity : 0<1/(4*L))
  have hres' : {x | ‖X x-op A (x-p)‖≤(1/(4*L))*‖x-p‖}∈𝓝 p := by
    simpa [hzero] using hres
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) hres')
  let R := ε/2
  have hR : 0<R := by dsimp [R]; positivity
  have hRb : closedBall p R⊆ball p ε := closedBall_subset_ball (by dsimp [R]; linarith)
  refine ⟨R,hR,fun x hx => (hsub (hRb hx)).1,fun x hx => (hsub (hRb hx)).2⟩

omit [DecidableEq n] in
theorem actual_flow_segment {U : Set (V (n:=n))} {X : V (n:=n)→V (n:=n)}
    (Φ : C1LocalFlow U X) {x : V (n:=n)} (hx : x∈U) {t : ℝ}
    (ht : 0≤t) (hdom : (x,t)∈Φ.domain) :
    ∀ s∈Icc 0 t, (x,s)∈Φ.domain := by
  exact fun s hs => (ordConnected_iff.mp (Φ.time_ordConnected x hx)) _
    (Φ.initial_mem x hx) _ hdom ht hs

theorem sink_energy_estimate {U : Set (V (n:=n))} {X : V (n:=n)→V (n:=n)}
    (Φ : C1LocalFlow U X) (A P : Matrix n n ℝ) (hP : Pᵀ=P)
    (hEq : Aᵀ*P+P*A= -1) {L R : ℝ} (hL : 0<L) (hPL : ‖P‖≤L)
    (hV : ∀ y : V (n:=n), lyapunovEnergy P y≤L*‖y‖^2)
    (p x : V (n:=n)) (hx : x∈U)
    (hres : ∀ z∈closedBall p R, ‖X z-op A (z-p)‖≤(1/(4*L))*‖z-p‖)
    {t : ℝ} (ht : 0≤t) (hdom : (x,t)∈Φ.domain)
    (hstay : ∀ s∈Icc 0 t, Φ.curve (x,s)∈closedBall p R) :
    lyapunovEnergy P (Φ.curve (x,t)-p) ≤
      Real.exp (-t/(2*L))*lyapunovEnergy P (x-p) := by
  let y : ℝ→V (n:=n) := fun s => Φ.curve (x,s)-p
  let W : ℝ→ℝ := fun s => lyapunovEnergy P (y s)
  let k := 1/(2*L)
  let G : ℝ→ℝ := fun s => Real.exp (k*s)*W s
  have hseg := actual_flow_segment Φ hx ht hdom
  have hd (s : ℝ) (hs : s∈Icc 0 t) :
      HasDerivAt y (X (Φ.curve (x,s))) s :=
    (Φ.velocity x s (hseg s hs)).sub_const p
  have hWd (s : ℝ) (hs : s∈Icc 0 t) :
      HasDerivAt W (⟪y s,op P (X (Φ.curve (x,s)))⟫_ℝ+
        ⟪X (Φ.curve (x,s)),op P (y s)⟫_ℝ) s :=
    energy_derivative_formula P y (hd s hs)
  have hbound (s : ℝ) (hs : s∈Icc 0 t) : deriv W s≤ -k*W s := by
    let r := X (Φ.curve (x,s))-op A (y s)
    have hr : ‖r‖≤(1/(4*L))*‖y s‖ := hres _ (hstay s hs)
    have heq : X (Φ.curve (x,s))=op A (y s)+r := by dsimp [r]; abel
    rw [(hWd s hs).deriv,heq]
    apply (energy_derivative_bound A P hP hEq hL hPL (y s) r hr).trans
    have hV' := hV (y s)
    change -(1/2:ℝ)*‖y s‖^2≤ -(1/(2*L))*lyapunovEnergy P (y s)
    have hh := mul_le_mul_of_nonneg_left hV' (by positivity : 0≤1/(2*L))
    have hEqL : (1/(2*L))*(L*‖y s‖^2)=(1/2:ℝ)*‖y s‖^2 := by field_simp
    rw [hEqL] at hh
    linarith
  have hGd (s : ℝ) (hs : s∈Icc 0 t) :
      HasDerivAt G (Real.exp (k*s)*(k*W s+deriv W s)) s := by
    have hE := ((hasDerivAt_id s).const_mul k).exp
    have hh := hE.mul (hWd s hs)
    convert hh using 1
    rw [(hWd s hs).deriv]
    simp only [id_eq]
    ring
  have hanti : AntitoneOn G (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact fun s hs => (hGd s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hGd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hGd s (interior_subset hs)).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith [hbound s (interior_subset hs)]
  have hmon : G t≤G 0 := hanti ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  have h0 : W 0=lyapunovEnergy P (x-p) := by simp [W,y,Φ.initial x hx]
  have hW : Real.exp (k*t)*W t≤lyapunovEnergy P (x-p) := by
    simpa only [G,mul_zero,Real.exp_zero,one_mul,h0] using hmon
  calc
    lyapunovEnergy P (Φ.curve (x,t)-p) = Real.exp (-k*t)*(Real.exp (k*t)*W t) := by
      rw [← mul_assoc,← Real.exp_add,show -k*t+k*t=0 by ring,Real.exp_zero,one_mul]
    _ ≤ Real.exp (-k*t)*lyapunovEnergy P (x-p) :=
      mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
    _ = _ := by congr 2; dsimp [k]; ring


/-- A continuous trajectory that begins strictly inside a radius and later
reaches/exceeds it has a first actual level crossing on that segment. -/
theorem continuous_first_radius_crossing {f : ℝ→ℝ} {t R : ℝ}
    (ht : 0≤t) (hc : ContinuousOn f (Icc 0 t)) (h0 : f 0<R) (hend : R≤f t) :
    ∃ u∈Icc 0 t, f u=R ∧ ∀ s∈Icc 0 u, f s≤R := by
  let S := Icc 0 t ∩ f ⁻¹' {R}
  have hSn : S.Nonempty := by
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht hc (show R∈Icc (f 0) (f t) from ⟨h0.le,hend⟩)
    exact ⟨u,hu,he⟩
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset hSc inter_subset_left
  obtain ⟨u,hu,hmin⟩ := hS.exists_isMinOn hSn continuous_id.continuousOn
  refine ⟨u,hu.1,hu.2,?_⟩
  intro s hs
  by_contra! hgt
  have hsu : s<u := lt_of_le_of_ne hs.2 (fun e => by
    have he : f u=R := hu.2
    rw [e,he] at hgt
    exact (lt_irrefl R) hgt)
  obtain ⟨v,hv,hvf⟩ := intermediate_value_Icc hs.1
    (hc.mono fun a ha => ⟨ha.1,ha.2.trans (hs.2.trans hu.1.2)⟩)
    (show R∈Icc (f 0) (f s) from ⟨h0.le,hgt.le⟩)
  have hvS : v∈S := ⟨⟨hv.1,hv.2.trans (hs.2.trans hu.1.2)⟩,hvf⟩
  exact (not_lt_of_ge (hmin hvS)) (hv.2.trans_lt hsu)

theorem sink_trapping_and_energy {U : Set (V (n:=n))} {X : V (n:=n)→V (n:=n)}
    (Φ : C1LocalFlow U X) (A P : Matrix n n ℝ) (hP : Pᵀ=P)
    (hEq : Aᵀ*P+P*A= -1) {m L R : ℝ}
    (hm : 0<m) (hmL : m≤L) (hPL : ‖P‖≤L) (hR : 0<R)
    (hV : ∀ y : V (n:=n), m*‖y‖^2≤lyapunovEnergy P y ∧ lyapunovEnergy P y≤L*‖y‖^2)
    (p x : V (n:=n)) (hx : x∈U)
    (hinit : ‖x-p‖<R/2) (hinitE : lyapunovEnergy P (x-p)<m*(R/2)^2)
    (hres : ∀ z∈closedBall p R, ‖X z-op A (z-p)‖≤(1/(4*L))*‖z-p‖)
    {t : ℝ} (ht : 0≤t) (hdom : (x,t)∈Φ.domain) :
    ‖Φ.curve (x,t)-p‖<R/2 ∧
      lyapunovEnergy P (Φ.curve (x,t)-p)≤
        Real.exp (-t/(2*L))*lyapunovEnergy P (x-p) := by
  have hL : 0<L := hm.trans_le hmL
  have hseg := actual_flow_segment Φ hx ht hdom
  let q : ℝ→ℝ := fun s => ‖Φ.curve (x,s)-p‖
  have hqc : ContinuousOn q (Icc 0 t) :=
    fun s hs => (((Φ.velocity x s (hseg s hs)).sub_const p).continuousAt.norm).continuousWithinAt
  have hq0 : q 0=‖x-p‖ := by simp [q,Φ.initial x hx]
  have hq0lt : q 0<R := by rw [hq0]; linarith
  have hstay : ∀ s∈Icc 0 t, Φ.curve (x,s)∈closedBall p R := by
    intro s hs
    by_contra! hbad
    have hbad' : R<q s := by simpa [q,Metric.mem_closedBall,dist_eq_norm] using hbad
    obtain ⟨u,hu,hcross,hprior⟩ := continuous_first_radius_crossing hs.1
      (hqc.mono (fun r hr => ⟨hr.1,hr.2.trans hs.2⟩)) hq0lt hbad'.le
    have hu' : u∈Icc 0 t := ⟨hu.1,hu.2.trans hs.2⟩
    have hcare : ∀ v∈Icc 0 u, Φ.curve (x,v)∈closedBall p R := by
      intro v hv
      simpa [q,Metric.mem_closedBall,dist_eq_norm] using hprior v hv
    have he := sink_energy_estimate Φ A P hP hEq hL hPL (fun y => (hV y).2)
      p x hx hres hu.1 (hseg u hu') hcare
    have he' : lyapunovEnergy P (Φ.curve (x,u)-p)≤lyapunovEnergy P (x-p) := he.trans
      (by
        have he1 : Real.exp (-u/(2*L))≤1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) (by positivity))
        have hv0 : 0≤lyapunovEnergy P (x-p) :=
          (mul_nonneg hm.le (sq_nonneg _)).trans (hV _).1
        exact (mul_le_mul_of_nonneg_right he1 hv0).trans (by simp))
    have hlower := (hV (Φ.curve (x,u)-p)).1
    change m*(q u)^2≤_ at hlower
    rw [hcross] at hlower
    nlinarith [mul_pos hm (sq_pos_of_pos hR)]
  have he := sink_energy_estimate Φ A P hP hEq hL hPL (fun y => (hV y).2)
    p x hx hres ht hdom hstay
  refine ⟨?_,he⟩
  have he1 : Real.exp (-t/(2*L))≤1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity))
  have hv0 : 0≤lyapunovEnergy P (x-p) :=
    (mul_nonneg hm.le (sq_nonneg _)).trans (hV _).1
  have he' : lyapunovEnergy P (Φ.curve (x,t)-p)≤lyapunovEnergy P (x-p) :=
    he.trans ((mul_le_mul_of_nonneg_right he1 hv0).trans (by simp))
  have hlower := (hV (Φ.curve (x,t)-p)).1
  have hs : ‖Φ.curve (x,t)-p‖^2<(R/2)^2 :=
    (lt_of_mul_lt_mul_left (hlower.trans_lt (he'.trans_lt hinitE)) hm.le)
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0≤R/2)).mp hs

theorem sink_local_exponential_with_lyapunov {U : Set (V (n:=n))}
    {X : V (n:=n)→V (n:=n)} (Φ : C1LocalFlow U X)
    (A P : Matrix n n ℝ) (hP : Pᵀ=P) (hEq : Aᵀ*P+P*A= -1)
    {m L : ℝ} (hm : 0<m) (hmL : m≤L) (hPL : ‖P‖≤L)
    (hV : ∀ y : V (n:=n), m*‖y‖^2≤lyapunovEnergy P y ∧ lyapunovEnergy P y≤L*‖y‖^2)
    (p : V (n:=n)) (hU : IsOpen U) (hp : p∈U) (hzero : X p=0)
    (hA : HasFDerivAt X (op A) p) :
    FlowExponentiallyStable Φ p := by
  have hL : 0<L := hm.trans_le hmL
  obtain ⟨R,hR,hRU,hres⟩ := linearization_residual_closedBall hU hp hzero A hA L hL
  let ρ := (R/2)*Real.sqrt (m/L)
  let C := Real.sqrt (L/m)
  let γ := 1/(4*L)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hC : 1≤C := by
    dsimp [C]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hm).mpr (by simpa using hmL))
  have hρR : ρ≤R/2 := by
    have h : Real.sqrt (m/L)≤1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ hL).mpr (by simpa using hmL))
    dsimp [ρ]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)
  have hρU : ball p ρ⊆U := (ball_subset_closedBall.trans (closedBall_subset_closedBall (hρR.trans (by linarith)))).trans hRU
  refine ⟨hp,hzero,ρ,hρ,C,hC,γ,hγ,hρU,?_⟩
  intro x hx
  have hxU := hρU hx
  have hxn : ‖x-p‖<ρ := by simpa [mem_ball,dist_eq_norm] using hx
  have hinit := hxn.trans_le hρR
  have hinitE : lyapunovEnergy P (x-p)<m*(R/2)^2 := by
    have he := (hV (x-p)).2
    have hs : ‖x-p‖^2<ρ^2 := (sq_lt_sq₀ (norm_nonneg _) hρ.le).mpr hxn
    have heq : L*ρ^2=m*(R/2)^2 := by
      dsimp [ρ]
      rw [mul_pow,Real.sq_sqrt (div_nonneg hm.le hL.le)]
      field_simp
    exact he.trans_lt ((mul_lt_mul_of_pos_left hs hL).trans_eq heq)
  have htK : ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain → Φ.curve (x,t)∈closedBall p (R/2) := by
    intro t ht hdom
    exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact
      (sink_trapping_and_energy Φ A P hP hEq hm hmL hPL hR hV p x hxU hinit hinitE hres ht hdom).1.le)
  have hK : closedBall p (R/2)⊆U :=
    (closedBall_subset_closedBall (by linarith)).trans hRU
  have hglobal := compact_flow_continues Φ (isCompact_closedBall p (R/2)) hK x hxU htK
  intro t ht
  have hdom := hglobal t ht
  have he := (sink_trapping_and_energy Φ A P hP hEq hm hmL hPL hR hV
    p x hxU hinit hinitE hres ht hdom).2
  have hupper := (hV (x-p)).2
  have hlower := (hV (Φ.curve (x,t)-p)).1
  have htotal := hlower.trans (he.trans (mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le))
  refine ⟨hdom,?_⟩
  have hs : ‖Φ.curve (x,t)-p‖^2≤(C*Real.exp (-γ*t)*‖x-p‖)^2 := by
    have hC2 : C^2=L/m := Real.sq_sqrt (div_nonneg hL.le hm.le)
    have hE2 : Real.exp (-γ*t)^2=Real.exp (-t/(2*L)) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      dsimp [γ]
      field_simp
      ring
    rw [mul_pow,mul_pow,hC2,hE2]
    have heq : m*((L/m)*Real.exp (-t/(2*L))*‖x-p‖^2)=
        Real.exp (-t/(2*L))*(L*‖x-p‖^2)  := by field_simp
    apply le_of_mul_le_mul_left _ hm
    rw [heq]
    exact htotal
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs


/-- Math Workspace anchor: h-3514b2fd258dd99e
Original source's nonlinear exponential stability criterion, with
actual real Euclidean space, actual derivative and actual local flow. -/
theorem hyperbolic_sink_exponential [Nonempty n]
    {U : Set (V (n:=n))} {X : V (n:=n)→V (n:=n)}
    (Φ : C1LocalFlow U X) (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (p : V (n:=n)) (hp : p∈U) (hzero : X p=0)
    (hstable : ∀ z∈spectrum ℂ (complexifyMatrix (op.symm (fderiv ℝ X p))), z.re<0) :
    FlowExponentiallyStable Φ p := by
  let A : Matrix n n ℝ := op.symm (fderiv ℝ X p)
  let P := lyapunovIntegral A
  have hA : HasFDerivAt X (op A) p := by
    have h := ((hX.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    simpa [A] using h
  obtain ⟨_,_,hP,hEq,m,L,hm,hmL,hPL,hV⟩ := lyapunov_integral_stable_spectrum A hstable
  exact sink_local_exponential_with_lyapunov Φ A P hP hEq hm hmL hPL hV p hU hp hzero hA


def lyapunovCongruence (A D : Matrix n n ℝ) (t : ℝ) :=
  (lyapunovExp A t)ᵀ*D*lyapunovExp A t

theorem lyapunovCongruence_derivative (A D : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (lyapunovCongruence A D)
      ((lyapunovExp A t)ᵀ*(Aᵀ*D+D*A)*lyapunovExp A t) t := by
  have hE : HasDerivAt (lyapunovExp A) (A*lyapunovExp A t) t :=
    hasDerivAt_exp_smul_const' A t
  have hT := (matrixTransposeCLM (n:=n)).hasFDerivAt.comp_hasDerivAt t hE
  have hT' : HasDerivAt (fun t => (lyapunovExp A t)ᵀ) ((lyapunovExp A t)ᵀ*Aᵀ) t := by
    simpa only [matrixTransposeCLM_apply,Matrix.transpose_mul] using hT
  convert (hT'.mul_const D).mul hE using 1
  simp [mul_add,add_mul,mul_assoc]

theorem lyapunov_homogeneous_zero [Nonempty n] (A D : Matrix n n ℝ)
    (hstable : ∀ z∈spectrum ℂ (complexifyMatrix A), z.re<0)
    (hD : Aᵀ*D+D*A=0) : D=0 := by
  obtain ⟨M,hM,a,ha,hdecay⟩ := real_stable_exp_decay A hstable
  have hd (t : ℝ) : HasDerivAt (lyapunovCongruence A D) 0 t := by
    simpa [hD] using lyapunovCongruence_derivative A D t
  have hc (t : ℝ) : lyapunovCongruence A D t=D := by
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simpa [lyapunovCongruence,lyapunovExp] using h
  have hbd (t : ℝ) (ht : 0≤t) :
      ‖lyapunovCongruence A D t‖≤(M^2*‖D‖)*Real.exp (-(2*a)*t) := by
    calc
      _ ≤ (‖(lyapunovExp A t)ᵀ‖*‖D‖)*‖lyapunovExp A t‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖lyapunovExp A t‖*‖D‖)*‖lyapunovExp A t‖ := by rw [real_l2_transpose_norm]
      _ ≤ ((M*Real.exp (-a*t))*‖D‖)*(M*Real.exp (-a*t)) := by gcongr <;> exact hdecay t ht
      _ = _ := by rw [show -(2*a)*t=(-a*t)+(-a*t) by ring,Real.exp_add]; ring
  have hzero : Tendsto (lyapunovCongruence A D) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (by positivity : 0<2*a) (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop))
    have hg : Tendsto (fun t : ℝ => (M^2*‖D‖)*Real.exp (-(2*a)*t)) atTop (𝓝 0) := by
      simpa [Function.comp_def,neg_mul] using he.const_mul (M^2*‖D‖)
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => hbd t ht) hg
  have hDlim : Tendsto (lyapunovCongruence A D) atTop (𝓝 D) :=
    tendsto_const_nhds.congr (fun t => (hc t).symm)
  exact tendsto_nhds_unique hDlim hzero

theorem lyapunov_equation_unique [Nonempty n] (A : Matrix n n ℝ)
    (hstable : ∀ z∈spectrum ℂ (complexifyMatrix A), z.re<0) :
    ∃! P : Matrix n n ℝ, Aᵀ*P+P*A= -1 := by
  have hP := (lyapunov_integral_stable_spectrum A hstable).2.2.2.1
  refine ⟨lyapunovIntegral A,hP,?_⟩
  intro Q hQ
  have hD : Aᵀ*(Q-lyapunovIntegral A)+(Q-lyapunovIntegral A)*A=0 := by
    calc
      _ = (Aᵀ*Q+Q*A)-(Aᵀ*lyapunovIntegral A+lyapunovIntegral A*A) := by noncomm_ring
      _ = 0 := by rw [hP,hQ,sub_self]
  exact sub_eq_zero.mp (lyapunov_homogeneous_zero A _ hstable hD)


theorem complexify_transpose (A : Matrix n n ℝ) :
    complexifyMatrix Aᵀ=(complexifyMatrix A)ᴴ := by
  ext i j
  simp [complexifyMatrix,Matrix.conjTranspose_apply,Matrix.transpose_apply]

theorem complexify_mulVec_re (P : Matrix n n ℝ) (z : n→ℂ) (i : n) :
    (((complexifyMatrix P) *ᵥ z) i).re = (P *ᵥ (fun j => (z j).re)) i := by
  simp [Matrix.mulVec,dotProduct,complexifyMatrix,Complex.re_sum,Complex.mul_re]

theorem complexify_mulVec_im (P : Matrix n n ℝ) (z : n→ℂ) (i : n) :
    (((complexifyMatrix P) *ᵥ z) i).im = (P *ᵥ (fun j => (z j).im)) i := by
  simp [Matrix.mulVec,dotProduct,complexifyMatrix,Complex.im_sum,Complex.mul_im]

theorem complexify_quadratic_re (P : Matrix n n ℝ) (z : n→ℂ) :
    (star z ⬝ᵥ ((complexifyMatrix P) *ᵥ z)).re =
      (fun i => (z i).re) ⬝ᵥ (P *ᵥ (fun j => (z j).re)) +
      (fun i => (z i).im) ⬝ᵥ (P *ᵥ (fun j => (z j).im)) := by
  simp only [dotProduct,Complex.re_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.mul_re]
  simp only [Pi.star_apply,Complex.star_def,Complex.conj_re,Complex.conj_im]
  rw [complexify_mulVec_re,complexify_mulVec_im]
  ring

theorem complexify_quadratic_re_pos {P : Matrix n n ℝ} (hP : P.PosDef)
    {z : n→ℂ} (hz : z≠0) :
    0<(star z ⬝ᵥ ((complexifyMatrix P) *ᵥ z)).re := by
  rw [complexify_quadratic_re]
  let x : n→ℝ := fun i => (z i).re
  let y : n→ℝ := fun i => (z i).im
  have hx : 0≤x ⬝ᵥ (P *ᵥ x) := by
    by_cases h : x=0
    · simp [h]
    · simpa only [star_trivial] using (hP.dotProduct_mulVec_pos h).le
  have hy : 0≤y ⬝ᵥ (P *ᵥ y) := by
    by_cases h : y=0
    · simp [h]
    · simpa only [star_trivial] using (hP.dotProduct_mulVec_pos h).le
  by_cases hx0 : x=0
  · have hy0 : y≠0 := by
      intro h
      apply hz
      funext i
      apply Complex.ext
      · exact congrFun hx0 i
      · exact congrFun h i
    have hp : 0<y ⬝ᵥ (P *ᵥ y) := by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hy0
    exact add_pos_of_nonneg_of_pos hx hp
  · have hp : 0<x ⬝ᵥ (P *ᵥ x) := by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hx0
    exact add_pos_of_pos_of_nonneg hp hy

theorem lyapunov_positive_solution_implies_stable_spectrum (A P : Matrix n n ℝ)
    (hP : P.PosDef) (hEq : Aᵀ*P+P*A= -1) :
    ∀ lam∈spectrum ℂ (complexifyMatrix A), lam.re<0 := by
  intro lam hlam
  let B := complexifyMatrix A
  let Q := complexifyMatrix P
  let f : Module.End ℂ (n→ℂ) := B.toLin'
  have hB : f.HasEigenvalue lam := Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    (by change lam∈spectrum ℂ B.toLin'; rw [Matrix.spectrum_toLin']; exact hlam)
  obtain ⟨z,hz⟩ := hB.exists_hasEigenvector
  have hz' := Module.End.hasEigenvector_iff.mp hz
  have hv : B *ᵥ z=lam • z := Module.End.mem_eigenspace_iff.mp hz'.1
  have he := congrArg (fun X : Matrix n n ℝ=> complexifyMatrix X) hEq
  change Complex.ofRealHom.mapMatrix (Aᵀ*P+P*A)=Complex.ofRealHom.mapMatrix (-1) at he
  rw [map_add,map_mul,map_mul,map_neg,map_one] at he
  change complexifyMatrix Aᵀ*Q+Q*B= -1 at he
  rw [complexify_transpose] at he
  have he' : Bᴴ*Q+Q*B= -1 := he
  have hleft : star z ⬝ᵥ ((Bᴴ*Q) *ᵥ z)=star lam*(star z ⬝ᵥ (Q *ᵥ z)) := by
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec,hv,star_smul,
      smul_dotProduct,smul_eq_mul]
  have hright : star z ⬝ᵥ ((Q*B) *ᵥ z)=lam*(star z ⬝ᵥ (Q *ᵥ z)) := by
    rw [← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  have h := congrArg (fun X : Matrix n n ℂ=>star z ⬝ᵥ (X *ᵥ z)) he'
  change star z ⬝ᵥ ((Bᴴ*Q+Q*B) *ᵥ z)=star z ⬝ᵥ ((-1 : Matrix n n ℂ) *ᵥ z) at h
  rw [Matrix.add_mulVec,dotProduct_add,hleft,hright,← add_mul,Matrix.neg_mulVec,
    Matrix.one_mulVec,dotProduct_neg] at h
  have hreal := congrArg Complex.re h
  have hreal' : 2*lam.re*(star z ⬝ᵥ (Q *ᵥ z)).re= - (star z ⬝ᵥ z).re := by
    simpa [two_mul,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.star_def] using hreal
  have hqpos : 0<(star z ⬝ᵥ (Q *ᵥ z)).re := complexify_quadratic_re_pos hP hz'.2
  have hone : (complexifyMatrix (1 : Matrix n n ℝ))=(1 : Matrix n n ℂ) := map_one _
  have hnorm : 0<(star z ⬝ᵥ z).re := by
    have hpos := complexify_quadratic_re_pos (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef) hz'.2
    simpa [hone] using hpos
  by_contra! hnonneg
  nlinarith [mul_nonneg hnonneg hqpos.le]

/-- Math Workspace anchor: h-c7bcae49b7493066 -/
theorem lyapunov_spectral_criterion_exercise [Nonempty n] (A : Matrix n n ℝ) :
    ((∀ z∈spectrum ℂ (complexifyMatrix A), z.re<0) →
      ∃! P : Matrix n n ℝ, Aᵀ*P+P*A= -1) ∧
    ((∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ*P+P*A= -1) →
      ∀ z∈spectrum ℂ (complexifyMatrix A), z.re<0) := by
  refine ⟨lyapunov_equation_unique A,?_⟩
  rintro ⟨P,hP,hEq⟩
  exact lyapunov_positive_solution_implies_stable_spectrum A P hP hEq

end
end MathLibrary.Dynamics

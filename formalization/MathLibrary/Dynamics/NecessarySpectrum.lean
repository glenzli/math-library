import MathLibrary.Dynamics.NonlinearSink
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Matrix Set Filter Metric NormedSpace Module MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
namespace MathLibrary.Dynamics
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
private abbrev V := EuclideanSpace ℝ n
private abbrev op := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n)

theorem necessary_exp_clm_derivative (A : Matrix n n ℝ) (t s : ℝ) :
    HasDerivAt (fun r => op (lyapunovExp A (t-r))) (-(op (lyapunovExp A (t-s))*op A)) s := by
  have hi : HasDerivAt (fun r : ℝ => t-r) (-1) s := by
    simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have h := (lyapunovExp_derivative A (t-s)).scomp s hi
  let L : Matrix n n ℝ →L[ℝ] (V (n:=n) →L[ℝ] V (n:=n)) := op.toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hh := L.hasFDerivAt.comp_hasDerivAt s h
  change HasDerivAt (fun r => op (lyapunovExp A (t-r))) (op ((-1:ℝ) • (lyapunovExp A (t-s)*A))) s at hh
  simpa [map_mul] using hh

theorem necessary_variation {U : Set (V (n:=n))} {X : V (n:=n)→V (n:=n)}
    (Φ : C1LocalFlow U X) (hX : ContinuousOn X U) (A : Matrix n n ℝ)
    (p x : V (n:=n)) (hx : x∈U) (t : ℝ) (ht : 0≤t) (hd : (x,t)∈Φ.domain) :
    Φ.curve (x,t)-p-op (lyapunovExp A t) (x-p) =
      ∫ s in 0..t, op (lyapunovExp A (t-s)) (X (Φ.curve (x,s))-op A (Φ.curve (x,s)-p)) := by
  let y := fun s : ℝ => Φ.curve (x,s)-p
  let G := fun s : ℝ => op (lyapunovExp A (t-s)) (y s)
  let r := fun s : ℝ => X (Φ.curve (x,s))-op A (y s)
  have hseg := actual_flow_segment Φ hx ht hd
  have hdG (s : ℝ) (hs : s∈Icc 0 t) :
      HasDerivAt G (op (lyapunovExp A (t-s)) (r s)) s := by
    have hy : HasDerivAt y (X (Φ.curve (x,s))) s := (Φ.velocity x s (hseg s hs)).sub_const p
    convert (necessary_exp_clm_derivative A t s).clm_apply hy using 1
    simp [r,ContinuousLinearMap.mul_apply]
    abel
  have hc : ContinuousOn (fun s => Φ.curve (x,s)) (Icc 0 t) := by
    intro s hs
    exact (Φ.velocity x s (hseg s hs)).continuousAt.continuousWithinAt
  have hr : ContinuousOn r (Icc 0 t) :=
    (hX.comp hc (fun s hs => Φ.range_mem (hseg s hs))).sub ((op A).continuous.comp_continuousOn (hc.sub continuousOn_const))
  have hE : ContinuousOn (fun s => op (lyapunovExp A (t-s))) (Icc 0 t) :=
    fun s _ => (necessary_exp_clm_derivative A t s).continuousAt.continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hdG s (by simpa [uIcc_of_le ht] using hs))
    ((hE.clm_apply hr).intervalIntegrable_of_Icc ht)
  have hGt : G t=Φ.curve (x,t)-p := by simp [G,y,lyapunovExp]
  have hG0 : G 0=op (lyapunovExp A t) (x-p) := by simp [G,y,Φ.initial x hx]
  rw [hGt,hG0] at hi
  exact hi.symm

set_option maxHeartbeats 400000 in
theorem necessary_linear_bound {U : Set (V (n:=n))} {X : V (n:=n)→V (n:=n)}
    (Φ : C1LocalFlow U X) (hX : ContinuousOn X U) (A : Matrix n n ℝ)
    (p : V (n:=n)) (hzero : X p=0) (hA : HasFDerivAt X (op A) p)
    (ρ C γ : ℝ) (hρ : 0<ρ) (hC : 1≤C) (hγ : 0<γ) (hU : ball p ρ⊆U)
    (hb : ∀ x∈ball p ρ, ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain ∧ ‖Φ.curve (x,t)-p‖≤C*Real.exp (-γ*t)*‖x-p‖)
    (v : V (n:=n)) (t : ℝ) (ht : 0≤t) :
    ‖op (lyapunovExp A t) v‖≤C*Real.exp (-γ*t)*‖v‖ := by
  have hEc : Continuous (fun s : ℝ => ‖op (lyapunovExp A (t-s))‖) :=
    continuous_iff_continuousAt.mpr (fun s => (necessary_exp_clm_derivative A t s).continuousAt.norm)
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) t) hEc.continuousOn
  let K := max M 1
  have hK : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  have hE (s : ℝ) (hs : s∈Icc 0 t) : ‖op (lyapunovExp A (t-s))‖≤K :=
    (hM ⟨s,hs,rfl⟩).trans (le_max_left _ _)
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε/(K*C*‖v‖*t+1)
  have hη : 0<η := div_pos hε (by positivity)
  have hres := hA.isLittleO.def hη
  have hres' : {x | ‖X x-op A (x-p)‖≤η*‖x-p‖}∈𝓝 p := by simpa [hzero] using hres
  obtain ⟨δ,hδ,hresδ⟩ := Metric.mem_nhds_iff.mp hres'
  let h := min ρ δ/(2*(C*‖v‖+1))
  have hh : 0<h := div_pos (lt_min hρ hδ) (by positivity)
  have hhmin : h*(C*‖v‖) < min ρ δ := by
    dsimp [h]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (show 0<2*(C*‖v‖+1) by positivity)).mpr
    have hm : 0<min ρ δ := lt_min hρ hδ
    nlinarith [mul_nonneg hm.le (show 0≤C*‖v‖ by positivity)]
  let x := p+h•v
  have hxsub : x-p=h•v := by dsimp [x]; abel
  have hxnorm : ‖x-p‖=h*‖v‖ := by rw [hxsub,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  have hx : x∈ball p ρ := by
    rw [mem_ball,dist_eq_norm,hxnorm]
    have hc := mul_le_mul_of_nonneg_left (show ‖v‖≤C*‖v‖ by nlinarith [norm_nonneg v]) hh.le
    exact (hc.trans_lt hhmin).trans_le (min_le_left _ _)
  have htraj (s : ℝ) (hs : s∈Icc 0 t) : ‖Φ.curve (x,s)-p‖≤C*h*‖v‖ := by
    have hbS := (hb x hx s hs.1).2
    rw [hxnorm] at hbS
    have he : Real.exp (-γ*s)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) hs.1)
    calc
      _ ≤ C*Real.exp (-γ*s)*(h*‖v‖) := hbS
      _ ≤ C*1*(h*‖v‖) := by gcongr
      _ = _ := by ring
  have hnear (s : ℝ) (hs : s∈Icc 0 t) : Φ.curve (x,s)∈ball p δ := by
    rw [mem_ball,dist_eq_norm]
    have hhS := htraj s hs
    rw [show C*h*‖v‖=h*(C*‖v‖) by ring] at hhS
    exact (hhS.trans_lt hhmin).trans_le (min_le_right _ _)
  let r := fun s : ℝ => op (lyapunovExp A (t-s)) (X (Φ.curve (x,s))-op A (Φ.curve (x,s)-p))
  have hr (s : ℝ) (hs : s∈Ioc 0 t) : ‖r s‖≤K*(η*(C*h*‖v‖)) := by
    have hs' : s∈Icc 0 t := ⟨hs.1.le,hs.2⟩
    have hresS := hresδ (hnear s hs')
    change ‖X (Φ.curve (x,s))-op A (Φ.curve (x,s)-p)‖≤η*‖Φ.curve (x,s)-p‖ at hresS
    calc
      _ ≤ ‖op (lyapunovExp A (t-s))‖*‖X (Φ.curve (x,s))-op A (Φ.curve (x,s)-p)‖ := by
        change ‖op (lyapunovExp A (t-s)) (X (Φ.curve (x,s))-op A (Φ.curve (x,s)-p))‖ ≤ _
        exact (op (lyapunovExp A (t-s))).le_opNorm (X (Φ.curve (x,s))-op A (Φ.curve (x,s)-p))
      _ ≤ K*(η*(C*h*‖v‖)) := mul_le_mul (hE s hs')
        (hresS.trans (mul_le_mul_of_nonneg_left (htraj s hs') hη.le))
        (norm_nonneg _) hK.le
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=t)
    (f:=r) (fun s hs => hr s (by simpa [uIoc_of_le ht] using hs))
  rw [sub_zero,abs_of_nonneg ht] at hI
  have hvar := necessary_variation Φ hX A p x (hU hx) t ht (hb x hx t ht).1
  change Φ.curve (x,t)-p-op (lyapunovExp A t) (x-p) = ∫ s in 0..t, r s at hvar
  rw [hxsub,map_smul] at hvar
  have hnorm : h*‖op (lyapunovExp A t) v‖≤C*Real.exp (-γ*t)*(h*‖v‖)+K*(η*(C*h*‖v‖))*t := by
    have heq : h•op (lyapunovExp A t) v=(Φ.curve (x,t)-p)-(∫ s in 0..t, r s) := by
      change h•op (lyapunovExp A t) v=(Φ.curve (x,t)-p)-_
      rw [← hvar]; abel
    have hh' := norm_sub_le (Φ.curve (x,t)-p) (∫ s in 0..t, r s)
    rw [← heq,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hh'
    have hbd := (hb x hx t ht).2
    rw [hxnorm] at hbd
    exact hh'.trans (add_le_add hbd hI)
  have hηbd : K*η*C*‖v‖*t≤ε := by
    dsimp [η]
    have hp : 0<K*C*‖v‖*t+1 := by positivity
    field_simp [hp.ne']
    nlinarith
  apply le_of_mul_le_mul_left _ hh
  calc
    _ ≤ C*Real.exp (-γ*t)*(h*‖v‖)+K*(η*(C*h*‖v‖))*t := hnorm
    _ = h*(C*Real.exp (-γ*t)*‖v‖+K*η*C*‖v‖*t) := by ring
    _ ≤ _ := by gcongr


omit [DecidableEq n] in
theorem necessary_complex_norm_sq (z : EuclideanSpace ℂ n) :
    ‖z‖^2=‖(WithLp.toLp 2 (fun i => (z i).re) : V (n:=n))‖^2+
      ‖(WithLp.toLp 2 (fun i => (z i).im) : V (n:=n))‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

private abbrev cop := Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=n)

theorem necessary_complex_lift (B : Matrix n n ℝ) (D : ℝ) (hD : 0≤D)
    (hb : ∀ v : V (n:=n), ‖op B v‖≤D*‖v‖) (z : EuclideanSpace ℂ n) :
    ‖cop (complexifyMatrix B) z‖≤D*‖z‖ := by
  let x : V (n:=n) := WithLp.toLp 2 (fun i => (z i).re)
  let y : V (n:=n) := WithLp.toLp 2 (fun i => (z i).im)
  let w := cop (complexifyMatrix B) z
  have hx : (WithLp.toLp 2 (fun i => (w i).re) : V (n:=n))=op B x := by
    apply WithLp.ofLp_injective
    funext i
    change (w i).re=(op B x) i
    change (((cop (complexifyMatrix B) z).ofLp) i).re=((op B x).ofLp) i
    rw [Matrix.ofLp_toEuclideanCLM,Matrix.ofLp_toEuclideanCLM,complexify_mulVec_re]
  have hy : (WithLp.toLp 2 (fun i => (w i).im) : V (n:=n))=op B y := by
    apply WithLp.ofLp_injective
    funext i
    change (((cop (complexifyMatrix B) z).ofLp) i).im=((op B y).ofLp) i
    rw [Matrix.ofLp_toEuclideanCLM,Matrix.ofLp_toEuclideanCLM,complexify_mulVec_im]
  have hsqx := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤D*‖x‖)).mpr (hb x)
  have hsqy := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤D*‖y‖)).mpr (hb y)
  change ‖w‖≤D*‖z‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [necessary_complex_norm_sq w,hx,hy,mul_pow,necessary_complex_norm_sq z]
  change ‖op B x‖^2+‖op B y‖^2≤D^2*(‖x‖^2+‖y‖^2)
  rw [mul_pow] at hsqx hsqy
  linarith [add_le_add hsqx hsqy]

theorem necessary_real_linear_spectrum (A : Matrix n n ℝ) (C γ : ℝ) (hC : 1≤C)
    (hb : ∀ (v : V (n:=n)) (t : ℝ), 0≤t → ‖op (lyapunovExp A t) v‖≤C*Real.exp (-γ*t)*‖v‖) :
    ∀ lam∈spectrum ℂ (complexifyMatrix A), lam.re≤ -γ := by
  intro lam hlam
  let B := complexifyMatrix A
  let f : Module.End ℂ (n→ℂ) := B.toLin'
  have hB : f.HasEigenvalue lam := Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    (by change lam∈spectrum ℂ B.toLin'; rw [Matrix.spectrum_toLin']; exact hlam)
  obtain ⟨z,hz⟩ := hB.exists_hasEigenvector
  have hz' := Module.End.hasEigenvector_iff.mp hz
  have hv : B *ᵥ z=lam • z := Module.End.mem_eigenspace_iff.mp hz'.1
  let w : EuclideanSpace ℂ n := WithLp.toLp 2 z
  have hw : 0<‖w‖ := norm_pos_iff.mpr (fun h => hz'.2 (by
    have hh := congrArg WithLp.ofLp h
    exact hh))
  have hbd (t : ℝ) (ht : 0≤t) : Real.exp ((lam.re+γ)*t)≤C := by
    have hh := necessary_complex_lift (lyapunovExp A t) (C*Real.exp (-γ*t)) (by positivity) (fun v => hb v t ht) w
    have hE : cop (complexifyMatrix (lyapunovExp A t)) w=Complex.exp ((t:ℂ)*lam) • w := by
      rw [complexifyMatrix_exp]
      apply WithLp.ofLp_injective
      rw [Matrix.ofLp_toEuclideanCLM]
      change complexFlowExp B t *ᵥ z=Complex.exp ((t:ℂ)*lam) • z
      exact complex_exp_mulVec_eigen ((t:ℂ) • B) ((t:ℂ)*lam) z
        (by rw [Matrix.smul_mulVec,hv,smul_smul])
    rw [hE,norm_smul,Complex.norm_exp] at hh
    have hre : ((t:ℂ)*lam).re=t*lam.re := by simp [Complex.mul_re]
    rw [hre] at hh
    have he := le_of_mul_le_mul_right hh hw
    have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (γ*t)).le
    rw [←Real.exp_add,mul_assoc,←Real.exp_add,show -γ*t+γ*t=0 by ring,Real.exp_zero,mul_one] at hm
    rw [show (lam.re+γ)*t=t*lam.re+γ*t by ring]
    exact hm
  by_contra! h
  let t := (C+1)/(lam.re+γ)
  have hp : 0<lam.re+γ := by linarith
  have ht : 0≤t := div_nonneg (by linarith) hp.le
  have he := hbd t ht
  have heq : (lam.re+γ)*t=C+1 := by dsimp [t]; field_simp [hp.ne']
  rw [heq] at he
  linarith [Real.add_one_le_exp (C+1)]

/-- Math Workspace anchor: h-147f26efd6032330
The actual derivative at the equilibrium inherits the same quantitative
semigroup estimate, hence all complex eigenvalues satisfy the necessary
closed spectral half-plane condition at the given rate. -/
theorem necessary_spectrum_exercise {U : Set (V (n:=n))} {X : V (n:=n)→V (n:=n)}
    (Φ : C1LocalFlow U X) (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (p : V (n:=n)) (hp : p∈U) (hzero : X p=0)
    (ρ C γ : ℝ) (hρ : 0<ρ) (hC : 1≤C) (hγ : 0<γ) (hu : ball p ρ⊆U)
    (hb : ∀ x∈ball p ρ, ∀ t : ℝ, 0≤t → (x,t)∈Φ.domain ∧ ‖Φ.curve (x,t)-p‖≤C*Real.exp (-γ*t)*‖x-p‖) :
    ∀ lam∈spectrum ℂ (complexifyMatrix (op.symm (fderiv ℝ X p))), lam.re≤ -γ := by
  let A : Matrix n n ℝ := op.symm (fderiv ℝ X p)
  have hA : HasFDerivAt X (op A) p := by
    have h := ((hX.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
    simpa [A] using h
  exact necessary_real_linear_spectrum A C γ hC
    (necessary_linear_bound Φ hX.continuousOn A p hzero hA ρ C γ hρ hC hγ hu hb)
end
end MathLibrary.Dynamics

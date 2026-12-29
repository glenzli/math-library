import MathLibrary.Dynamics.FlowStability
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

open Matrix MeasureTheory NormedSpace Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
namespace MathLibrary.Dynamics
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

def lyapunovExp (A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  exp (t • A)
def lyapunovGram (A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  (lyapunovExp A t)ᵀ * lyapunovExp A t
def lyapunovIntegral (A : Matrix n n ℝ) : Matrix n n ℝ :=
  ∫ t in Ioi (0:ℝ), lyapunovGram A t

def matrixTransposeCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap

omit [DecidableEq n] in
theorem matrixTransposeCLM_apply (A : Matrix n n ℝ) : matrixTransposeCLM A=Aᵀ := rfl

theorem real_l2_transpose_norm (A : Matrix n n ℝ) : ‖Aᵀ‖=‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact norm_star A

theorem lyapunovExp_derivative (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (lyapunovExp A) (lyapunovExp A t*A) t :=
  hasDerivAt_exp_smul_const A t

theorem lyapunovGram_derivative (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (lyapunovGram A) (Aᵀ*lyapunovGram A t+lyapunovGram A t*A) t := by
  have hE := lyapunovExp_derivative A t
  have hT := (matrixTransposeCLM (n:=n)).hasFDerivAt.comp_hasDerivAt t hE
  have hT' : HasDerivAt (fun t => (lyapunovExp A t)ᵀ) (Aᵀ*(lyapunovExp A t)ᵀ) t := by
    simpa only [matrixTransposeCLM_apply,Matrix.transpose_mul] using hT
  convert hT'.mul hE using 1
  simp [lyapunovGram,mul_assoc]

theorem lyapunovGram_continuous (A : Matrix n n ℝ) : Continuous (lyapunovGram A) :=
  continuous_iff_continuousAt.mpr fun t => (lyapunovGram_derivative A t).continuousAt

theorem lyapunovGram_zero (A : Matrix n n ℝ) : lyapunovGram A 0=1 := by
  simp [lyapunovGram,lyapunovExp]

theorem lyapunovGram_norm_bound (A : Matrix n n ℝ) {M a : ℝ} (hM : 0≤M)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t))
    {t : ℝ} (ht : 0≤t) :
    ‖lyapunovGram A t‖≤ M^2*Real.exp (-(2*a)*t) := by
  calc
    ‖lyapunovGram A t‖ ≤ ‖(lyapunovExp A t)ᵀ‖ * ‖lyapunovExp A t‖ := norm_mul_le _ _
    _ = ‖lyapunovExp A t‖ * ‖lyapunovExp A t‖ := by rw [real_l2_transpose_norm]
    _ ≤ (M*Real.exp (-a*t))*(M*Real.exp (-a*t)) := by gcongr <;> exact hdecay t ht
    _ = M^2*Real.exp (-(2*a)*t) := by rw [show -(2*a)*t=(-a*t)+(-a*t) by ring,Real.exp_add]; ring

theorem lyapunovGram_integrable (A : Matrix n n ℝ) {M a : ℝ} (hM : 0≤M) (ha : 0<a)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t)) :
    IntegrableOn (lyapunovGram A) (Ioi (0:ℝ)) := by
  have hi : IntegrableOn (fun t : ℝ => M^2*Real.exp (-(2*a)*t)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2*a)<0) 0).const_mul _
  refine hi.mono' (lyapunovGram_continuous A).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact lyapunovGram_norm_bound A hM hdecay ht.le

theorem lyapunovGram_tendsto (A : Matrix n n ℝ) {M a : ℝ} (hM : 0≤M) (ha : 0<a)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t)) :
    Tendsto (lyapunovGram A) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hg : Tendsto (fun t : ℝ => M^2*Real.exp (-(2*a)*t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (by positivity : 0<2*a) (tendsto_id : Tendsto (id : ℝ→ℝ) atTop atTop))
    simpa [Function.comp_def,neg_mul] using h.const_mul (M^2)
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => lyapunovGram_norm_bound A hM hdecay ht) hg

theorem lyapunovIntegral_equation (A : Matrix n n ℝ) {M a : ℝ}
    (hM : 0≤M) (ha : 0<a)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t)) :
    Aᵀ*lyapunovIntegral A+lyapunovIntegral A*A = -1 := by
  have hi := lyapunovGram_integrable A hM ha hdecay
  have hdint : IntegrableOn (fun t : ℝ => Aᵀ*lyapunovGram A t+lyapunovGram A t*A) (Ioi (0:ℝ)) :=
    (hi.const_mul _).add (hi.mul_const _)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_ : t∈Ici (0:ℝ)) =>
    lyapunovGram_derivative A t) hdint (lyapunovGram_tendsto A hM ha hdecay)
  rw [integral_add (hi.const_mul _) (hi.mul_const _),integral_const_mul_of_integrable hi,
    integral_mul_const_of_integrable hi,lyapunovGram_zero,zero_sub] at he
  exact he

theorem lyapunovGram_symm (A : Matrix n n ℝ) (t : ℝ) :
    (lyapunovGram A t)ᵀ=lyapunovGram A t := by
  simp [lyapunovGram,Matrix.transpose_mul]

theorem lyapunovIntegral_symm (A : Matrix n n ℝ) {M a : ℝ}
    (hM : 0≤M) (ha : 0<a)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t)) :
    (lyapunovIntegral A)ᵀ=lyapunovIntegral A := by
  rw [← matrixTransposeCLM_apply]
  unfold lyapunovIntegral
  rw [← ContinuousLinearMap.integral_comp_comm _ (lyapunovGram_integrable A hM ha hdecay)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => lyapunovGram_symm A t


def lyapunovQuadraticEval (v : n→ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  ({ toFun := fun X => star v ⬝ᵥ (X *ᵥ v)
     map_add' := by intro X Y; simp [Matrix.add_mulVec,dotProduct_add]
     map_smul' := by intro r X; simp [Matrix.smul_mulVec,dotProduct_smul] } :
    Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

omit [DecidableEq n] in
theorem lyapunovQuadraticEval_apply (v : n→ℝ) (X : Matrix n n ℝ) :
    lyapunovQuadraticEval v X=star v ⬝ᵥ (X *ᵥ v) := rfl

theorem lyapunovGram_posDef (A : Matrix n n ℝ) (t : ℝ) : (lyapunovGram A t).PosDef := by
  letI : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hu : IsUnit (lyapunovExp A t) := NormedSpace.isUnit_exp _
  simpa [lyapunovGram,Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hu)

theorem lyapunovQuadratic_integral (A : Matrix n n ℝ) {M a : ℝ}
    (hM : 0≤M) (ha : 0<a)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t))
    (v : n→ℝ) :
    lyapunovQuadraticEval v (lyapunovIntegral A)=
      ∫ t in Ioi (0:ℝ), lyapunovQuadraticEval v (lyapunovGram A t) := by
  exact (ContinuousLinearMap.integral_comp_comm _ (lyapunovGram_integrable A hM ha hdecay)).symm

theorem lyapunovIntegral_posDef (A : Matrix n n ℝ) {M a : ℝ}
    (hM : 0≤M) (ha : 0<a)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t)) :
    (lyapunovIntegral A).PosDef := by
  have hHerm : (lyapunovIntegral A).IsHermitian := by
    change (lyapunovIntegral A)ᴴ=lyapunovIntegral A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact lyapunovIntegral_symm A hM ha hdecay
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
  intro v hv
  change 0<lyapunovQuadraticEval v (lyapunovIntegral A)
  rw [lyapunovQuadratic_integral A hM ha hdecay]
  let f := fun t => lyapunovQuadraticEval v (lyapunovGram A t)
  have hp (t : ℝ) : 0<f t := (lyapunovGram_posDef A t).dotProduct_mulVec_pos hv
  have hi : IntegrableOn f (Ioi (0:ℝ)) :=
    (lyapunovQuadraticEval v).integrable_comp (lyapunovGram_integrable A hM ha hdecay)
  apply (integral_pos_iff_support_of_nonneg (fun t => (hp t).le) hi).mpr
  have hs : Function.support f=univ := Set.eq_univ_of_forall fun t => (hp t).ne'
  rw [hs,Measure.restrict_apply_univ,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

def lyapunovEnergy (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ⟪x,Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) P x⟫_ℝ

theorem lyapunovEnergy_eq_quadratic (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    lyapunovEnergy P x=lyapunovQuadraticEval x.ofLp P := by
  calc
    lyapunovEnergy P x = (Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) P x).ofLp ⬝ᵥ star x.ofLp :=
      EuclideanSpace.inner_eq_star_dotProduct x _
    _ = _ := by rw [Matrix.ofLp_toEuclideanCLM,dotProduct_comm]; rfl

theorem lyapunovEnergy_pos {P : Matrix n n ℝ} (hP : P.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x≠0) : 0<lyapunovEnergy P x := by
  rw [lyapunovEnergy_eq_quadratic,lyapunovQuadraticEval_apply]
  exact hP.dotProduct_mulVec_pos (fun h => hx ((WithLp.ofLp_injective 2) h))

theorem lyapunovEnergy_upper (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    lyapunovEnergy P x≤‖P‖*‖x‖^2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  calc
    lyapunovEnergy P x ≤ ‖x‖*‖Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) P x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖*(‖Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) P‖*‖x‖) :=
      mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) P).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem lyapunovEnergy_homogeneous (P : Matrix n n ℝ) (x : EuclideanSpace ℝ n) (r : ℝ) :
    lyapunovEnergy P (r • x)=r^2*lyapunovEnergy P x := by
  simp [lyapunovEnergy,real_inner_smul_left,real_inner_smul_right,pow_two,mul_assoc]

theorem lyapunovEnergy_bounds [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ m L : ℝ, 0<m ∧ m≤L ∧ ‖P‖≤L ∧ ∀ x : EuclideanSpace ℝ n,
      m*‖x‖^2≤lyapunovEnergy P x ∧ lyapunovEnergy P x≤L*‖x‖^2 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ n) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty n)
    refine ⟨EuclideanSpace.single i (1:ℝ),?_⟩
    simp [S]
  have hcont : Continuous (lyapunovEnergy P) :=
    continuous_id.inner (Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) P).continuous
  obtain ⟨y,hy,hymin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  have hyn : ‖y‖=1 := by simpa [S,Metric.mem_sphere,dist_zero_right] using hy
  have hy0 : y≠0 := by intro h; simp [h] at hyn
  let m := lyapunovEnergy P y
  have hm : 0<m := lyapunovEnergy_pos hP hy0
  have hmL : m≤‖P‖ := by simpa [m,hyn] using lyapunovEnergy_upper P y
  refine ⟨m,‖P‖,hm,hmL,le_rfl,?_⟩
  intro x
  refine ⟨?_,lyapunovEnergy_upper P x⟩
  by_cases hx : x=0
  · simp [hx,lyapunovEnergy]
  · have hxpos : 0<‖x‖ := norm_pos_iff.mpr hx
    let z := ‖x‖⁻¹ • x
    have hzn : ‖z‖=1 := by
      rw [show z=‖x‖⁻¹ • x by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hxpos)]
      exact inv_mul_cancel₀ hxpos.ne'
    have hz : z∈S := by simp [S,hzn]
    have hmin : m≤lyapunovEnergy P z := hymin hz
    have hxz : x=‖x‖ • z := by simp [z,smul_smul,mul_inv_cancel₀ hxpos.ne']
    calc
      m*‖x‖^2 ≤ ‖x‖^2*lyapunovEnergy P z := by nlinarith
      _ = lyapunovEnergy P (‖x‖ • z) := (lyapunovEnergy_homogeneous P z _).symm
      _ = lyapunovEnergy P x := by rw [← hxz]

/-- Conditional completion of the integral construction, NOT a spectral
decay theorem. Its matrix exponential bound is an explicit premise. -/
theorem lyapunov_integral_from_decay [Nonempty n] (A : Matrix n n ℝ) {M a : ℝ}
    (hM : 0≤M) (ha : 0<a)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t)) :
    IntegrableOn (lyapunovGram A) (Ioi (0:ℝ)) ∧
    (lyapunovIntegral A).PosDef ∧
    (lyapunovIntegral A)ᵀ=lyapunovIntegral A ∧
    Aᵀ*lyapunovIntegral A+lyapunovIntegral A*A = -1 ∧
    ∃ m L : ℝ, 0<m ∧ m≤L ∧ ‖lyapunovIntegral A‖≤L ∧
      ∀ x : EuclideanSpace ℝ n, m*‖x‖^2≤lyapunovEnergy (lyapunovIntegral A) x ∧
        lyapunovEnergy (lyapunovIntegral A) x≤L*‖x‖^2 :=
  ⟨lyapunovGram_integrable A hM ha hdecay,
   lyapunovIntegral_posDef A hM ha hdecay,lyapunovIntegral_symm A hM ha hdecay,
   lyapunovIntegral_equation A hM ha hdecay,lyapunovEnergy_bounds (lyapunovIntegral_posDef A hM ha hdecay)⟩


/-- Matrix exponential evaluated on a true complex eigenvector via its
actual convergent series. -/
theorem complex_exp_mulVec_eigen (A : Matrix n n ℂ) (lam : ℂ) (v : n→ℂ)
    (hv : A *ᵥ v=lam • v) : exp A *ᵥ v=Complex.exp lam • v := by
  let F : Matrix n n ℂ →L[ℂ] (n→ℂ) :=
    ({toFun := fun B => B *ᵥ v,
      map_add' := fun B C => Matrix.add_mulVec B C v,
      map_smul' := fun r B => Matrix.smul_mulVec r B v} :
      Matrix n n ℂ →ₗ[ℂ] (n→ℂ)).toContinuousLinearMap
  have hpow (k : ℕ) : A^k *ᵥ v=lam^k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,ih,smul_smul,pow_succ,mul_comm]
  change F (exp A)=_
  rw [show exp A=∑' k : ℕ, ((k.factorial:ℂ)⁻¹) • A^k from congrFun (exp_eq_tsum ℂ) A]
  rw [F.map_tsum (expSeries_summable' (𝕂:=ℂ) A)]
  have hterm (k : ℕ) : F (((k.factorial:ℂ)⁻¹) • A^k)=
      (((k.factorial:ℂ)⁻¹)*lam^k) • v := by
    change (((k.factorial:ℂ)⁻¹) • A^k) *ᵥ v=_
    rw [Matrix.smul_mulVec,hpow,smul_smul]
  simp_rw [hterm]
  have hs : Summable (fun k : ℕ => ((k.factorial:ℂ)⁻¹)*lam^k) :=
    expSeries_summable' (𝕂:=ℂ) lam
  rw [hs.tsum_smul_const,Complex.exp_eq_exp_ℂ]
  congr 1
  exact (congrFun (exp_eq_tsum ℂ) lam).symm

/-- Reverse spectral mapping for a finite complex matrix. Unlike a
one-sided spectral mapping lemma this genuinely selects an eigenvector
in an invariant eigenspace of the exponential. -/
theorem complex_matrix_exp_spectrum_reverse (A : Matrix n n ℂ) (z : ℂ)
    (hz : z∈spectrum ℂ (exp A)) :
    ∃ lam∈spectrum ℂ A, z=Complex.exp lam := by
  let f : Module.End ℂ (n→ℂ) := A.toLin'
  let g : Module.End ℂ (n→ℂ) := (exp A).toLin'
  have hg : g.HasEigenvalue z := Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    (by change z∈spectrum ℂ (exp A).toLin'; rwa [Matrix.spectrum_toLin'])
  let W := g.eigenspace z
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
    (Module.End.hasEigenvalue_iff.mp hg)
  let C : Commute A (exp A) := (Commute.refl A).exp_right
  have hinv : ∀ x∈W, f x∈W := by
    intro x hx
    change x∈g.eigenspace z at hx
    change f x∈g.eigenspace z
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    calc
      g (f x) = f (g x) := by
        change (exp A).toLin' (A.toLin' x)=A.toLin' ((exp A).toLin' x)
        rw [← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,C.eq]
      _ = z • f x := by rw [hx,map_smul]
  let fW : Module.End ℂ W := f.restrict hinv
  obtain ⟨lam,hlam⟩ := Module.End.exists_eigenvalue fW
  obtain ⟨w,hw⟩ := hlam.exists_hasEigenvector
  have hwe := Module.End.hasEigenvector_iff.mp hw
  have hlamw := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hwe.1)
  have hwne : (w : n→ℂ)≠0 := by
    intro h
    exact hwe.2 (Subtype.ext h)
  have hA : A *ᵥ (w:n→ℂ)=lam • (w:n→ℂ) := hlamw
  have hG : exp A *ᵥ (w:n→ℂ)=z • (w:n→ℂ) :=
    Module.End.mem_eigenspace_iff.mp w.property
  have hlamspec : lam∈spectrum ℂ A := by
    rw [← Matrix.spectrum_toLin']
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mp
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=(w:n→ℂ))
    exact ⟨Module.End.mem_eigenspace_iff.mpr hA,hwne⟩
  refine ⟨lam,hlamspec,?_⟩
  have hE := complex_exp_mulVec_eigen A lam (w:n→ℂ) hA
  rw [hG] at hE
  exact (smul_left_injective ℂ hwne) hE


theorem complex_stable_exp_power_contracts [Nonempty n] (A : Matrix n n ℂ)
    (hstable : ∀ z∈spectrum ℂ A, z.re<0) :
    ∃ N : ℕ, 0<N ∧ ‖(exp A)^N‖<1 := by
  have hr : spectralRadius ℂ (exp A)<1 := by
    have h := spectrum.spectralRadius_lt_of_forall_lt_of_nonempty
      (spectrum.nonempty (exp A)) (r:=1) (fun z hz => ?_)
    · exact_mod_cast h
    · obtain ⟨lam,hlam,hz'⟩ := complex_matrix_exp_spectrum_reverse A z hz
      change ‖z‖<1
      rw [hz',Complex.norm_exp,Real.exp_lt_one_iff]
      exact hstable _ hlam
  have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (exp A)
  have he : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (‖(exp A)^k‖^(1/(k:ℝ)))<1 :=
    ht.eventually (gt_mem_nhds hr)
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  let N := k+1
  refine ⟨N,by dsimp [N]; omega,?_⟩
  have hN := hk N (by dsimp [N]; omega)
  by_contra! h
  have hpow : 1≤‖(exp A)^N‖^(1/(N:ℝ)) := Real.one_le_rpow h (by positivity)
  have he' : 1≤ENNReal.ofReal (‖(exp A)^N‖^(1/(N:ℝ))) := by
    exact (by simpa using ENNReal.ofReal_le_ofReal hpow)
  exact (not_lt_of_ge he') hN

def complexFlowExp (A : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := exp ((t:ℂ) • A)

theorem complexFlowExp_add (A : Matrix n n ℂ) (s t : ℝ) :
    complexFlowExp A (s+t)=complexFlowExp A s*complexFlowExp A t := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold complexFlowExp
  rw [Complex.ofReal_add,add_smul]
  apply NormedSpace.exp_add_of_commute
  exact ((Commute.refl A).smul_left (s:ℂ)).smul_right (t:ℂ)

theorem complexFlowExp_nat (A : Matrix n n ℂ) (N : ℕ) :
    complexFlowExp A N=(exp A)^N := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold complexFlowExp
  rw [Complex.ofReal_natCast,Nat.cast_smul_eq_nsmul,NormedSpace.exp_nsmul]

theorem complexFlowExp_blocks (A : Matrix n n ℂ) (N k : ℕ) :
    complexFlowExp A ((k:ℝ)*N)=(complexFlowExp A N)^k := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  unfold complexFlowExp
  rw [Complex.ofReal_mul,SemigroupAction.mul_smul,Complex.ofReal_natCast,Nat.cast_smul_eq_nsmul,NormedSpace.exp_nsmul]

theorem complexFlowExp_continuous (A : Matrix n n ℂ) : Continuous (complexFlowExp A) := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)

theorem complex_stable_exp_decay [Nonempty n] (A : Matrix n n ℂ)
    (hstable : ∀ z∈spectrum ℂ A, z.re<0) :
    ∃ M≥1, ∃ a>0, ∀ t : ℝ, 0≤t → ‖complexFlowExp A t‖≤M*Real.exp (-a*t) := by
  obtain ⟨N,hN,hcontract⟩ := complex_stable_exp_power_contracts A hstable
  have hNreal : 0<(N:ℝ) := by exact_mod_cast hN
  rw [← complexFlowExp_nat] at hcontract
  let q := (‖complexFlowExp A N‖+1)/2
  have hq0 : 0<q := by dsimp [q]; positivity
  have hq1 : q<1 := by dsimp [q]; linarith
  have hq : ‖complexFlowExp A N‖≤q := by dsimp [q]; linarith
  let a := -(Real.log q)/(N:ℝ)
  have ha : 0<a := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) hNreal
  have haq : -a*(N:ℝ)=Real.log q := by dsimp [a]; field_simp
  have hS : (Icc (0:ℝ) N).Nonempty := ⟨0,le_rfl,hNreal.le⟩
  obtain ⟨u,hu,hmax⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=(N:ℝ))).exists_isMaxOn hS
    ((complexFlowExp_continuous A).norm.continuousOn)
  let C := max 1 ‖complexFlowExp A u‖
  have hC : 1≤C := le_max_left _ _
  have hCpos : 0<C := by linarith
  let M := C*Real.exp (a*N)
  have hM : 1≤M := by
    have he : 1≤Real.exp (a*N) := Real.one_le_exp_iff.mpr (mul_nonneg ha.le hNreal.le)
    exact (le_trans he (le_mul_of_one_le_left (Real.exp_pos _).le hC))
  refine ⟨M,hM,a,ha,?_⟩
  intro t ht
  let k := ⌊t/(N:ℝ)⌋₊
  let r := t-(k:ℝ)*N
  have hkr : (k:ℝ)≤t/(N:ℝ) := Nat.floor_le (div_nonneg ht hNreal.le)
  have hkupper : t/(N:ℝ)<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hr0 : 0≤r := by dsimp [r]; linarith [(le_div_iff₀ hNreal).mp hkr]
  have hrN : r<(N:ℝ) := by dsimp [r]; linarith [(div_lt_iff₀ hNreal).mp hkupper]
  have hrem : ‖complexFlowExp A r‖≤C := (hmax ⟨hr0,hrN.le⟩).trans (le_max_right _ _)
  have hblock : ‖complexFlowExp A ((k:ℝ)*N)‖≤q^k := by
    rw [complexFlowExp_blocks]
    exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hq _)
  have hqexp : q^k=Real.exp (-a*((k:ℝ)*N)) := by
    rw [← Real.exp_log hq0,← Real.exp_nat_mul]
    congr 1
    rw [← haq]
    ring
  calc
    ‖complexFlowExp A t‖ = ‖complexFlowExp A (((k:ℝ)*N)+r)‖ := by congr 2; dsimp [r]; ring
    _ ≤ ‖complexFlowExp A ((k:ℝ)*N)‖*‖complexFlowExp A r‖ := by
      rw [complexFlowExp_add]
      exact norm_mul_le _ _
    _ ≤ q^k*C := by gcongr
    _ = C*Real.exp (a*r)*Real.exp (-a*t) := by
      rw [hqexp,mul_comm (Real.exp _) C,mul_assoc,← Real.exp_add]
      congr 2
      dsimp [r]
      ring
    _ ≤ M*Real.exp (-a*t) := by
      dsimp [M]
      gcongr


def complexifyMatrix (A : Matrix n n ℝ) : Matrix n n ℂ :=
  Complex.ofRealHom.mapMatrix A

theorem complexifyMatrix_exp (A : Matrix n n ℝ) (t : ℝ) :
    complexifyMatrix (lyapunovExp A t)=complexFlowExp (complexifyMatrix A) t := by
  letI : NormedAlgebra ℚ (Matrix n n ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  letI : NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℂ :=
    Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap
  have hcont : Continuous (complexifyMatrix (n:=n)) := L.continuous
  have h := NormedSpace.map_exp (Complex.ofRealHom.mapMatrix (m:=n)) hcont (t • A)
  change Complex.ofRealHom.mapMatrix (exp (t • A))=exp ((t:ℂ) • complexifyMatrix A)
  rw [h]
  congr 1
  ext i j
  change ((t * A i j : ℝ):ℂ)=(t:ℂ)*(A i j:ℂ)
  exact Complex.ofReal_mul _ _

theorem real_matrix_norm_le_complexify (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ C≥1, ∀ A : Matrix n n ℝ, ‖A‖≤C*‖complexifyMatrix A‖ := by
  letI : NormedSpace ℝ (Matrix n n ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  let R : Matrix n n ℂ →L[ℝ] Matrix n n ℝ :=
    Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap
  let C := max 1 ‖R‖
  refine ⟨C,le_max_left _ _,?_⟩
  intro A
  have hRA : R (complexifyMatrix A)=A := by
    ext i j
    exact Complex.ofReal_re (A i j)
  calc
    ‖A‖ = ‖R (complexifyMatrix A)‖ := by rw [hRA]
    _ ≤ ‖R‖*‖complexifyMatrix A‖ := R.le_opNorm _
    _ ≤ C*‖complexifyMatrix A‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Math Workspace anchor: h-3444cbd6844f0e7e
The exact original spectral decay theorem for real finite matrices,
using the eigenvalues of the actual complexification, with no
diagonalizability assumption. -/
theorem real_stable_exp_decay [Nonempty n] (A : Matrix n n ℝ)
    (hstable : ∀ z∈spectrum ℂ (complexifyMatrix A), z.re<0) :
    ∃ M≥1, ∃ a>0, ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t) := by
  obtain ⟨M,hM,a,ha,hbd⟩ := complex_stable_exp_decay (complexifyMatrix A) hstable
  obtain ⟨C,hC,hbdC⟩ := real_matrix_norm_le_complexify n
  have hC0 : 0≤C := by linarith
  refine ⟨C*M,by nlinarith,a,ha,?_⟩
  intro t ht
  calc
    ‖lyapunovExp A t‖ ≤ C*‖complexifyMatrix (lyapunovExp A t)‖ := hbdC _
    _ = C*‖complexFlowExp (complexifyMatrix A) t‖ := by rw [complexifyMatrix_exp]
    _ ≤ C*(M*Real.exp (-a*t)) := mul_le_mul_of_nonneg_left (hbd t ht) hC0
    _ = _ := by ring

/-- Math Workspace anchor: h-8cb069dfd68fd633
The complete original Lyapunov construction under its actual
complex spectral hypothesis, now with the spectral-to-decay bridge proved. -/
theorem lyapunov_integral_stable_spectrum [Nonempty n] (A : Matrix n n ℝ)
    (hstable : ∀ z∈spectrum ℂ (complexifyMatrix A), z.re<0) :
    IntegrableOn (lyapunovGram A) (Ioi (0:ℝ)) ∧
    (lyapunovIntegral A).PosDef ∧
    (lyapunovIntegral A)ᵀ=lyapunovIntegral A ∧
    Aᵀ*lyapunovIntegral A+lyapunovIntegral A*A = -1 ∧
    ∃ m L : ℝ, 0<m ∧ m≤L ∧ ‖lyapunovIntegral A‖≤L ∧
      ∀ x : EuclideanSpace ℝ n, m*‖x‖^2≤lyapunovEnergy (lyapunovIntegral A) x ∧
        lyapunovEnergy (lyapunovIntegral A) x≤L*‖x‖^2 := by
  obtain ⟨M,hM,a,ha,hbd⟩ := real_stable_exp_decay A hstable
  exact lyapunov_integral_from_decay A (by linarith) ha hbd


theorem complexifyMatrix_eigenvalue_iff_root (A : Matrix n n ℝ) (z : ℂ) :
    z∈spectrum ℂ (complexifyMatrix A) ↔
      Polynomial.IsRoot (complexifyMatrix A).charpoly z :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

theorem lyapunovGram_energy_eq_norm (A : Matrix n n ℝ) (t : ℝ) (x : EuclideanSpace ℝ n) :
    lyapunovEnergy (lyapunovGram A t) x =
      ‖Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) (lyapunovExp A t) x‖^2 := by
  let E := lyapunovExp A t
  let y := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) E x
  have he : lyapunovGram A t=Eᵀ*E := rfl
  rw [he,lyapunovEnergy_eq_quadratic,lyapunovQuadraticEval_apply]
  have hs : star x.ofLp=x.ofLp := star_trivial _
  rw [hs,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  have hinner : ⟪y,y⟫_ℝ = y.ofLp ⬝ᵥ star y.ofLp :=
    EuclideanSpace.inner_eq_star_dotProduct y y
  have hy : y.ofLp=E *ᵥ x.ofLp := Matrix.ofLp_toEuclideanCLM E x
  rw [hy] at hinner
  -- use the actual Euclidean inner product and its norm-square law
  calc
    (E *ᵥ x.ofLp) ⬝ᵥ (E *ᵥ x.ofLp) = ⟪y,y⟫_ℝ := by
      rw [hinner,star_trivial]
    _ = ‖y‖^2 := inner_self_eq_norm_sq_to_K y

theorem lyapunovIntegral_energy_eq_integral (A : Matrix n n ℝ) {M a : ℝ}
    (hM : 0≤M) (ha : 0<a)
    (hdecay : ∀ t : ℝ, 0≤t → ‖lyapunovExp A t‖≤M*Real.exp (-a*t))
    (x : EuclideanSpace ℝ n) :
    lyapunovEnergy (lyapunovIntegral A) x =
      ∫ t in Ioi (0:ℝ), ‖Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) (lyapunovExp A t) x‖^2 := by
  rw [lyapunovEnergy_eq_quadratic,lyapunovQuadratic_integral A hM ha hdecay]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change lyapunovQuadraticEval x.ofLp (lyapunovGram A t)=_
    rw [← lyapunovEnergy_eq_quadratic,lyapunovGram_energy_eq_norm]


/-- Math Workspace anchor: h-8cb069dfd68fd633
Actual future squared Euclidean distance integral under the source
spectral hypothesis, complementary to the matrix identity and bounds. -/
theorem lyapunov_stable_spectrum_energy_integral [Nonempty n] (A : Matrix n n ℝ)
    (hstable : ∀ z∈spectrum ℂ (complexifyMatrix A), z.re<0)
    (x : EuclideanSpace ℝ n) :
    lyapunovEnergy (lyapunovIntegral A) x =
      ∫ t in Ioi (0:ℝ), ‖Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=n) (lyapunovExp A t) x‖^2 := by
  obtain ⟨M,hM,a,ha,hbd⟩ := real_stable_exp_decay A hstable
  exact lyapunovIntegral_energy_eq_integral A (by linarith) ha hbd x

end
end MathLibrary.Dynamics

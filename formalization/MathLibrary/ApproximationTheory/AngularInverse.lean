import MathLibrary.ApproximationTheory.JacksonModulus
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Angular approximation rates and quantitative inverse estimates
The inverse proof uses a complex-polynomial disk estimate and Cauchy's
inequality. It establishes the required O(n) angular derivative bound
without assuming or claiming the sharper Bernstein inequality.
-/

namespace MathLibrary.ApproximationTheory
open Polynomial Set Metric
open scoped BigOperators
noncomputable section

/-- The true complexification p(cos w). -/
private def angularComplex (p : ℝ[X]) (w : ℂ) : ℂ :=
  (p.map Complex.ofRealHom).eval (Complex.cos w)

private theorem angular_complex_real (p : ℝ[X]) (t : ℝ) :
    angularComplex p (t:ℂ) = ((p.eval (Real.cos t):ℝ):ℂ) := by
  unfold angularComplex
  rw [← Complex.ofReal_cos,Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply Complex.ofRealHom (Real.cos t)

private theorem angular_complex_diff (p : ℝ[X]) : Differentiable ℂ (angularComplex p) :=
  (p.map Complex.ofRealHom).differentiable.comp Complex.differentiable_cos

/-- The actual polynomial after clearing the Laurent denominator z^n,
with z=exp(iw). The coefficients are those of the original p, not
assumed bounds on its complex extension. -/
private def diskPolynomial (p : ℝ[X]) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n+1),
    Polynomial.C ((p.coeff k:ℂ)/(2:ℂ)^k)*X^(n-k)*(X^2+1)^k

private theorem disk_poly_identity (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n) (w : ℂ) :
    (diskPolynomial p n).eval (Complex.exp (w*Complex.I)) =
      (Complex.exp (w*Complex.I))^n*angularComplex p w := by
  let z := Complex.exp (w*Complex.I)
  have hz : z≠0 := Complex.exp_ne_zero _
  have hcos : Complex.cos w=(z^2+1)/(2*z) := by
    unfold Complex.cos
    rw [show -w*Complex.I= -(w*Complex.I) by ring,Complex.exp_neg]
    change (z+z⁻¹)/2=_
    field_simp
  unfold angularComplex
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum_range' _ (by omega : p.natDegree<n+1)]
  unfold diskPolynomial
  rw [eval_finset_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_one,hcos]
  change ((p.coeff k:ℂ)/2^k)*z^(n-k)*(z^2+1)^k =
    z^n*((p.coeff k:ℂ)*((z^2+1)/(2*z))^k)
  rw [div_pow,mul_pow,show z^n=z^(n-k)*z^k by rw [← pow_add,Nat.sub_add_cancel hk']]
  field_simp

private theorem disk_poly_unit_norm (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n)
    {B : ℝ} (hB : ∀ x : JacksonInterval, |p.eval x.val|≤B) (z : ℂ) (hz : ‖z‖=1) :
    ‖(diskPolynomial p n).eval z‖≤B := by
  have hzexp : Complex.exp ((z.arg:ℂ)*Complex.I)=z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  rw [← hzexp,disk_poly_identity p n hp,angular_complex_real,norm_mul,norm_pow,
    hzexp,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact hB ⟨Real.cos z.arg,Real.neg_one_le_cos _,Real.cos_le_one _⟩

private theorem disk_poly_closed_norm (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n)
    {B : ℝ} (hB : ∀ x : JacksonInterval, |p.eval x.val|≤B)
    (z : ℂ) (hz : ‖z‖≤1) :
    ‖(diskPolynomial p n).eval z‖≤B := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U:=ball (0:ℂ) 1) isBounded_ball (diskPolynomial p n).differentiable.diffContOnCl
  · intro w hw
    rw [frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hw
    exact disk_poly_unit_norm p n hp hB w hw
  · rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right]
    exact hz

private theorem complex_angular_growth_pos (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n)
    {B : ℝ} (hB : ∀ x : JacksonInterval, |p.eval x.val|≤B)
    (w : ℂ) (hw : 0≤w.im) :
    ‖angularComplex p w‖≤B*Real.exp ((n:ℝ)*w.im) := by
  let z := Complex.exp (w*Complex.I)
  have hz : ‖z‖=Real.exp (-w.im) := by dsimp [z]; rw [Complex.norm_exp,Complex.mul_I_re]
  have hzle : ‖z‖≤1 := by rw [hz,← Real.exp_zero,Real.exp_le_exp]; linarith
  have hnorm := disk_poly_closed_norm p n hp hB z hzle
  change ‖(diskPolynomial p n).eval (Complex.exp (w*Complex.I))‖≤B at hnorm
  rw [disk_poly_identity p n hp,norm_mul,norm_pow] at hnorm
  change ‖z‖^n*‖angularComplex p w‖≤B at hnorm
  rw [hz,← Real.exp_nat_mul,mul_neg,Real.exp_neg] at hnorm
  have hpos := Real.exp_pos ((n:ℝ)*w.im)
  rw [inv_mul_eq_div,div_le_iff₀ hpos] at hnorm
  exact hnorm

private theorem complex_angular_growth (p : ℝ[X]) (n : ℕ) (hp : p.natDegree≤n)
    {B : ℝ} (hB : ∀ x : JacksonInterval, |p.eval x.val|≤B) (w : ℂ) :
    ‖angularComplex p w‖≤B*Real.exp ((n:ℝ)*|w.im|) := by
  by_cases hw : 0≤w.im
  · rw [abs_of_nonneg hw]
    exact complex_angular_growth_pos p n hp hB w hw
  · have h := complex_angular_growth_pos p n hp hB (-w) (by simp; linarith)
    simpa [angularComplex,Complex.cos_neg,Complex.neg_im,abs_of_neg (lt_of_not_ge hw)] using h

/-- Genuine angular increment bound of order n for any degree-at-most-n
real polynomial. A Cauchy disk of radius 1/n, together with the actual
polynomial disk-growth estimate, yields the constant exp(1). -/
theorem angular_polynomial_increment (p : ℝ[X]) (n : ℕ) (hn : 0<n)
    (hp : p.natDegree≤n) {B : ℝ} (hB : ∀ x : JacksonInterval, |p.eval x.val|≤B)
    (s t : ℝ) :
    |p.eval (Real.cos s)-p.eval (Real.cos t)|≤Real.exp 1*(n:ℝ)*B*|s-t| := by
  have hB0 : 0≤B := (abs_nonneg (p.eval 0)).trans (hB ⟨0,by norm_num,by norm_num⟩)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let F := angularComplex p
  have hF := angular_complex_diff p
  have hderiv (x : ℝ) : ‖deriv F (x:ℂ)‖≤Real.exp 1*(n:ℝ)*B := by
    have hC : ∀ w∈sphere (x:ℂ) (1/(n:ℝ)), ‖F w‖≤B*Real.exp 1 := by
      intro w hw
      have him : |w.im|≤1/(n:ℝ) := by
        have h1 := Complex.abs_im_le_norm (w-(x:ℂ))
        rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h1
        rw [mem_sphere,dist_eq_norm] at hw
        exact h1.trans_eq hw
      have hmul : (n:ℝ)*|w.im|≤1 := by
        calc
          _ ≤ (n:ℝ)*(1/(n:ℝ)) := mul_le_mul_of_nonneg_left him hnR.le
          _ = _ := by field_simp
      exact (complex_angular_growth p n hp hB w).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) hB0)
    have hD := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (show 0<1/(n:ℝ) by positivity) hF.diffContOnCl hC
    exact hD.trans_eq (by field_simp)
  let g (x : ℝ) : ℝ := p.eval (Real.cos x)
  have hg (x : ℝ) : HasDerivAt g (deriv F (x:ℂ)).re x := by
    have hh := (hF (x:ℂ)).hasDerivAt.real_of_complex
    have he : (fun t : ℝ => (F (t:ℂ)).re)=g := by
      funext t
      change (angularComplex p (t:ℂ)).re=_
      rw [angular_complex_real,Complex.ofReal_re]
    rw [he] at hh
    exact hh
  have hbound (x : ℝ) : ‖deriv g x‖≤Real.exp 1*(n:ℝ)*B := by
    rw [(hg x).deriv,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hderiv x)
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ)
      (fun x _ => (hg x).differentiableAt) (fun x _ => hbound x) convex_univ
      (Set.mem_univ t) (Set.mem_univ s)
  simpa [g,Real.norm_eq_abs] using he


open MeasureTheory
open scoped Interval

private theorem angular_lift_cont (f : C(JacksonInterval,ℝ)) : Continuous (jacksonLift f) :=
  f.continuous.comp (Real.continuous_cos.subtype_mk _)

private theorem angular_lift_even (f : C(JacksonInterval,ℝ)) (t : ℝ) :
    jacksonLift f (-t)=jacksonLift f t := by
  unfold jacksonLift
  congr 1
  exact Subtype.ext (Real.cos_neg t)

/-- A direct estimate for the genuine Jackson integral when increments
of its actual angle lift are bounded by B(1+m|t|). -/
private theorem angular_convolution_linear_bound {m : ℕ} (hm : 0<m)
    (f : C(JacksonInterval,ℝ)) (θ B : ℝ) (hB : 0≤B)
    (hinc : ∀ t : ℝ, |jacksonLift f (θ-t)-jacksonLift f θ|≤B*(1+(m:ℝ)* |t|)) :
    |jacksonQ m f θ-jacksonLift f θ|≤B*(1+3*Real.pi/2) := by
  let g := jacksonLift f
  let J := jacksonJ m
  have hg : Continuous g := angular_lift_cont f
  have hJ : Continuous J := by
    unfold J jacksonJ jacksonS
    fun_prop
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have hJnonneg (t) : 0≤J t := (jacksonJ_calibration hm).2.1 t
  have hmass : (∫ t in -Real.pi..Real.pi,J t)/(2*Real.pi)=1 := (jacksonJ_calibration hm).2.2.2.1
  have hmomt : (∫ t in -Real.pi..Real.pi, |t| * J t)/(2*Real.pi)≤3*Real.pi/(2*(m:ℝ)) :=
    (jacksonJ_calibration hm).2.2.2.2
  have hmass' : (∫ t in -Real.pi..Real.pi,J t)=2*Real.pi := by
    exact (div_eq_iff (by positivity : (2*Real.pi)≠0)).mp hmass |>.trans (by ring)
  have hdiff : jacksonQ m f θ-g θ =
        (∫ t in -Real.pi..Real.pi,(g (θ-t)-g θ)*J t)/(2*Real.pi) := by
    unfold jacksonQ
    change (∫ t in -Real.pi..Real.pi, g (θ-t)*J t)/(2*Real.pi)-g θ=_
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
       (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,hmass']
    field_simp
  have hI :
      (∫ t in -Real.pi..Real.pi, |(g (θ-t)-g θ)*J t|)≤
      ∫ t in -Real.pi..Real.pi,B*(1+(m:ℝ)* |t|)*J t := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    rw [abs_mul,abs_of_nonneg (hJnonneg t)]
    exact mul_le_mul_of_nonneg_right (hinc t) (hJnonneg t)
  have hintegral :
      (∫ t in -Real.pi..Real.pi,B*(1+(m:ℝ)* |t|)*J t)/(2*Real.pi) =
      B*(1+(m:ℝ)*((∫ t in -Real.pi..Real.pi, |t| * J t)/(2*Real.pi))) := by
    rw [show (fun t : ℝ => B*(1+(m:ℝ)* |t|)*J t)=
      (fun t : ℝ => B*J t+(B*(m:ℝ))*(|t| * J t)) by funext t; ring]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hmass']
    field_simp
  rw [show jacksonLift f θ=g θ from rfl,hdiff,abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
  apply le_trans ((div_le_div_iff_of_pos_right (by positivity : 0<2*Real.pi)).mpr
    ((intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans hI))
  rw [hintegral]
  have hmul := mul_le_mul_of_nonneg_left hmomt hmr.le
  have he : (m:ℝ)*(3*Real.pi/(2*(m:ℝ)))=3*Real.pi/2 := by field_simp
  rw [he] at hmul
  exact mul_le_mul_of_nonneg_left (by linarith) hB

private theorem rpow_linear_bound (u α : ℝ) (hu : 0≤u) (hα0 : 0≤α) (hα1 : α≤1) :
    u^α≤1+u := by
  by_cases hu1 : u≤1
  · exact (Real.rpow_le_one hu hu1 hα0).trans (by linarith)
  · have hh : 1≤u := le_of_not_ge hu1
    have h := Real.rpow_le_rpow_of_exponent_le hh hα1
    rw [Real.rpow_one] at h
    exact h.trans (by linarith)

private theorem unit_rpow (x α : ℝ) (hx : 0≤x) : (1/x)^α=x^(-α) := by
  rw [Real.div_rpow (by norm_num : (0:ℝ)≤1) hx,Real.one_rpow,Real.rpow_neg hx,one_div]

/-- The actual Jackson polynomial gives a uniform direct angle-scale
Hölder rate. The explicit constant is independent of the particular
function; no assertion of its optimality is made. -/
theorem angular_direct_rate (f : C(JacksonInterval,ℝ)) (α H : ℝ)
    (hα0 : 0<α) (hα1 : α≤1) (hH : 0≤H)
    (hh : ∀ s t : ℝ, |jacksonLift f s-jacksonLift f t|≤H* |s-t|^α)
    (n : ℕ) :
    best_error (-1) 1 n f ≤ (1+3*Real.pi/2)*2^α*H*((n:ℝ)+1)^(-α) := by
  let m := n/2+1
  have hm : 0<m := by dsimp [m]; omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hdeg : (jacksonP m f).natDegree≤n :=
    (jacksonP_unique_repr hm f).1.trans (by dsimp [m]; omega)
  let δ : ℝ := 1/(m:ℝ)
  have hδ : 0<δ := by positivity
  let B := H*δ^α
  have hB : 0≤B := mul_nonneg hH (Real.rpow_nonneg hδ.le _)
  have hpoint (θ : ℝ) : |jacksonQ m f θ-jacksonLift f θ|≤B*(1+3*Real.pi/2) := by
    apply angular_convolution_linear_bound hm f θ B hB
    intro t
    have hfact : |t|=δ*((m:ℝ)* |t|) := by dsimp [δ]; field_simp
    calc
      _ ≤ H* |t|^α := by simpa [sub_sub_cancel_left,abs_neg] using hh (θ-t) θ
      _ = B*((m:ℝ)* |t|)^α := by
        nth_rewrite 1 [hfact]; rw [Real.mul_rpow hδ.le (mul_nonneg hmR.le (abs_nonneg _))]
        unfold B
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_linear_bound _ _ (by positivity) hα0.le hα1) hB
  have herr : ‖(jacksonP m f).toContinuousMapOn (Set.Icc (-1:ℝ) 1)-f‖≤B*(1+3*Real.pi/2) := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hB (by positivity))).mpr
    intro x
    have h := hpoint (Real.arccos x.val)
    rw [← jacksonP_eval_Q hm f,Real.cos_arccos x.property.1 x.property.2] at h
    have he : jacksonLift f (Real.arccos x.val)=f x := by
      unfold jacksonLift
      congr 1
      exact Subtype.ext (Real.cos_arccos x.property.1 x.property.2)
    rw [he] at h
    exact h
  have hmδ : δ≤2/((n:ℝ)+1) := by
    have hnm : (n:ℝ)+1≤2*(m:ℝ) := by
      exact_mod_cast (show n+1≤2*m by dsimp [m]; omega)
    exact (div_le_div_iff₀ hmR (by positivity)).mpr (by simpa using hnm)
  have hpower : δ^α≤2^α*((n:ℝ)+1)^(-α) := by
    apply (Real.rpow_le_rpow hδ.le hmδ hα0.le).trans_eq
    rw [Real.div_rpow (by norm_num : (0:ℝ)≤2) (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv]
  obtain ⟨p,hp,hval,hbest⟩ := best_polynomial (-1) 1 n f
  rw [← hval]
  calc
    _ ≤ ‖f-(jacksonP m f).toContinuousMapOn (Set.Icc (-1:ℝ) 1)‖ := hbest _ hdeg
    _ = ‖(jacksonP m f).toContinuousMapOn (Set.Icc (-1:ℝ) 1)-f‖ := norm_sub_rev _ _
    _ ≤ B*(1+3*Real.pi/2) := herr
    _ ≤ _ := by
      have Hh := mul_le_mul_of_nonneg_left hpower hH
      have hh := mul_le_mul_of_nonneg_right Hh (show 0≤1+3*Real.pi/2 by positivity)
      unfold B
      nlinarith


private def cosPoint (θ : ℝ) : JacksonInterval :=
  ⟨Real.cos θ,Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

private theorem angle_lift_eq (f : C(JacksonInterval,ℝ)) (θ : ℝ) :
    jacksonLift f θ=f (cosPoint θ) := rfl

private theorem dyadic_rpow (j : ℕ) (α : ℝ) :
    ((2:ℝ)^j)^α=((2:ℝ)^α)^j := by
  rw [← Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)),mul_comm,
    Real.rpow_mul (by norm_num : 0≤(2:ℝ)),Real.rpow_natCast]

private def inverseFactor (α : ℝ) : ℝ := 2/((2:ℝ)^α)

def angularInverseConstant (α : ℝ) : ℝ :=
  4+6*Real.exp 1*inverseFactor α/(inverseFactor α-1)

/-- The quantitative inverse bound. Dyadic best approximants, actual
uniform residual bounds, and the proved angular O(n) increment bound
yield the same Hölder exponent throughout angle space. -/
theorem angular_inverse_rate (f : C(JacksonInterval,ℝ)) (α A : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hA : 0 ≤ A)
    (hE : ∀ n : ℕ, best_error (-1) 1 n f ≤ A*((n:ℝ)+1)^(-α)) :
    ∀ s t : ℝ, |jacksonLift f s-jacksonLift f t| ≤
      angularInverseConstant α*A*|s-t|^α := by
  classical
  let r : ℝ := (2:ℝ)^α
  let u := inverseFactor α
  have hr1 : 1 < r := by
    simpa [r,Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(2:ℝ)) hα0
  have hr2 : r < 2 := by
    simpa [r,Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(2:ℝ)) hα1
  have hr : 0 < r := lt_trans zero_lt_one hr1
  have hu1 : 1 < u := by
    change 1<2/r
    exact (lt_div_iff₀ hr).mpr (by simpa using hr2)
  have hu : 0 < u := lt_trans zero_lt_one hu1
  have hc : 0 < angularInverseConstant α := by
    change 0<4+6*Real.exp 1*u/(u-1)
    have hd : 0 < u-1 := by linarith
    positivity
  have hc2 : 2 ≤ angularInverseConstant α := by
    change 2≤4+6*Real.exp 1*u/(u-1)
    have hd : 0 < u-1 := by linarith
    have hh : 0≤6*Real.exp 1*u/(u-1) := by positivity
    linarith
  obtain ⟨q,hq,hqval,_⟩ := best_polynomial (-1) 1 0 f
  have hqconst : q=Polynomial.C (q.coeff 0) :=
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
  have hqeval (z : ℝ) : q.eval z=q.coeff 0 := by
    nth_rewrite 1 [hqconst]
    simp
  have hqerr (x : JacksonInterval) : |f x-q.eval x.val| ≤ A := by
    have hv := ContinuousMap.norm_coe_le_norm (f-q.toContinuousMapOn _) x
    change |f x-q.eval x.val|≤‖f-q.toContinuousMapOn (Set.Icc (-1:ℝ) 1)‖ at hv
    rw [hqval] at hv
    exact hv.trans (by simpa using hE 0)
  have hex (j : ℕ) : ∃ p : ℝ[X], p.natDegree ≤ 2^j ∧
      ∀ x : JacksonInterval, |f x-p.eval x.val| ≤ A/r^j := by
    obtain ⟨p,hp,hval,_⟩ := best_polynomial (-1) 1 (2^j) f
    refine ⟨p,hp,fun x => ?_⟩
    have he := ContinuousMap.norm_coe_le_norm (f-p.toContinuousMapOn _) x
    change |f x-p.eval x.val|≤‖f-p.toContinuousMapOn (Set.Icc (-1:ℝ) 1)‖ at he
    rw [hval] at he
    have hpow : (((2^j:ℕ):ℝ)+1)^(-α)≤(r^j)⁻¹ := by
      push_cast
      have hbase : 0<(2:ℝ)^j := by positivity
      have hh := Real.rpow_le_rpow_of_nonpos hbase (show (2:ℝ)^j≤(2:ℝ)^j+1 by linarith) (show -α≤0 by linarith)
      rw [Real.rpow_neg hbase.le,dyadic_rpow] at hh
      exact hh
    calc
      _ ≤ best_error (-1) 1 (2^j) f := he
      _ ≤ _ := (hE _).trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hpow hA)
  choose p hp hperr using hex
  intro s t
  let δ := |s-t|
  have hδ : 0 ≤ δ := abs_nonneg _
  have hgq (θ : ℝ) : |jacksonLift f θ-q.coeff 0| ≤ A := by
    rw [angle_lift_eq]
    simpa only [hqeval] using hqerr (cosPoint θ)
  by_cases hd0 : δ=0
  · have he : s=t := sub_eq_zero.mp (abs_eq_zero.mp hd0)
    subst s
    rw [sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg hc.le hA) (Real.rpow_nonneg (by norm_num) _)
  have hd : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hd0)
  by_cases hd1 : 1 < δ
  · have hdiff : |jacksonLift f s-jacksonLift f t| ≤ 2*A := by
      calc
        _ ≤ |jacksonLift f s-q.coeff 0|+|q.coeff 0-jacksonLift f t| := abs_sub_le _ _ _
        _ ≤ _ := by rw [abs_sub_comm (q.coeff 0)]; linarith [hgq s,hgq t]
    change _≤angularInverseConstant α*A*δ^α
    have hpow : 1 ≤ δ^α := by
      simpa using Real.rpow_le_rpow (by norm_num : 0≤(1:ℝ)) hd1.le hα0.le
    exact hdiff.trans (by
      have h1 := mul_le_mul_of_nonneg_right hc2 hA
      have h2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hc.le hA)
      nlinarith)
  have hdle : δ ≤ 1 := le_of_not_gt hd1
  have hinc (j : ℕ) :
      |(p j).eval (Real.cos s)-(p j).eval (Real.cos t)|≤
        (3*Real.exp 1*A*δ)*∑ k∈Finset.range (j+1), u^k := by
    induction j with
    | zero =>
      let D := p 0-q
      have hdeg : D.natDegree≤1 :=
        (natDegree_sub_le _ _).trans (max_le (by simpa using hp 0) (hq.trans (by omega)))
      have hb (x : JacksonInterval) : |D.eval x.val| ≤ 2*A := by
        change |(p 0-q).eval x.val| ≤ 2*A
        rw [eval_sub]
        calc
          _ ≤ |(p 0).eval x.val-f x|+|f x-q.eval x.val| := abs_sub_le _ _ _
          _ ≤ _ := by rw [abs_sub_comm ((p 0).eval x.val)]; have h := hperr 0 x; simp at h; linarith [hqerr x]
      have he := angular_polynomial_increment D 1 (by omega) hdeg hb s t
      have hEq : D.eval (Real.cos s)-D.eval (Real.cos t) =
          (p 0).eval (Real.cos s)-(p 0).eval (Real.cos t) := by
        simp only [D,eval_sub,hqeval]
        ring
      rw [hEq] at he
      simp only [Nat.cast_one] at he
      simpa [δ] using he.trans (by
        simp
        have h0 : 0≤Real.exp 1*A*|s-t| := by positivity
        linarith)
    | succ j ih =>
      let D := p (j+1)-p j
      have hdeg : D.natDegree ≤ 2^(j+1) :=
        (natDegree_sub_le _ _).trans (max_le (hp _) ((hp _).trans
          (pow_le_pow_right₀ (by omega : 1≤(2:ℕ)) (by omega))))
      have hb (x : JacksonInterval) : |D.eval x.val|≤3*A/r^(j+1) := by
        change |(p (j+1)-p j).eval x.val|≤_
        rw [eval_sub]
        calc
          _ ≤ |(p (j+1)).eval x.val-f x|+|f x-(p j).eval x.val| := abs_sub_le _ _ _
          _ ≤ A/r^(j+1)+A/r^j := by
            rw [abs_sub_comm ((p (j+1)).eval x.val)]
            exact add_le_add (hperr _ _) (hperr _ _)
          _ ≤ 3*A/r^(j+1) := by
            have hEq : A/r^j=(A*r)/r^(j+1) := by rw [pow_succ]; field_simp
            rw [hEq,← add_div]
            exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have he := angular_polynomial_increment D (2^(j+1)) (by positivity) hdeg hb s t
      have hEq : (p (j+1)).eval (Real.cos s)-(p (j+1)).eval (Real.cos t) =
          ((p j).eval (Real.cos s)-(p j).eval (Real.cos t))+
            (D.eval (Real.cos s)-D.eval (Real.cos t)) := by simp [D]; ring
      have hnum : Real.exp 1*((2^(j+1):ℕ):ℝ)*(3*A/r^(j+1))*|s-t| =
          (3*Real.exp 1*A*δ)*u^(j+1) := by
        rw [Nat.cast_pow,Nat.cast_ofNat]
        change _= (3*Real.exp 1*A*δ)*(2/r)^(j+1)
        rw [div_pow]
        dsimp [δ]
        ring
      rw [hnum] at he
      rw [hEq,show j+1+1=(j+1)+1 by rfl,Finset.sum_range_succ,mul_add]
      exact (abs_add_le _ _).trans (add_le_add ih he)
  obtain ⟨J,hJlo,hJhi⟩ := exists_nat_pow_near
    ((le_div_iff₀ hd).mpr (by simpa using hdle)) (by norm_num : 1<(2:ℝ))
  have hJprod : δ*(2:ℝ)^J≤1 := by
    simpa [mul_comm] using (le_div_iff₀ hd).mp hJlo
  have hJprod' : 1 < δ*(2:ℝ)^(J+1) := by
    simpa [mul_comm] using (div_lt_iff₀ hd).mp hJhi
  have hpow : 1 ≤ δ^α*(r^J*r) := by
    have hh := Real.rpow_le_rpow (by norm_num : 0≤(1:ℝ)) hJprod'.le hα0.le
    rw [Real.one_rpow,Real.mul_rpow hδ (by positivity),dyadic_rpow,pow_succ] at hh
    exact hh
  have hTail : 1/r^J ≤ 2*δ^α := by
    apply (div_le_iff₀ (pow_pos hr J)).mpr
    have hnonneg : 0 ≤ δ^α*r^J := mul_nonneg (Real.rpow_nonneg hδ _) (pow_nonneg hr.le _)
    nlinarith [mul_le_mul_of_nonneg_left hr2.le hnonneg]
  have hLow : δ*u^J ≤ 2*δ^α := by
    change δ*(2/r)^J≤_
    rw [div_pow,← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hJprod (pow_nonneg hr.le _)).trans hTail
  have hGeom : ∑ k∈Finset.range (J+1),u^k ≤ u^(J+1)/(u-1) := by
    rw [geom_sum_eq (ne_of_gt hu1)]
    apply div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hLowTotal :
      (3*Real.exp 1*A*δ)*∑ k∈Finset.range (J+1),u^k≤
        (6*Real.exp 1*u/(u-1))*A*δ^α := by
    have hcoef : 0≤3*Real.exp 1*A*δ := by positivity
    have hC : 0≤3*Real.exp 1*A*u/(u-1) := by
      have h' : 0 < u-1 := by linarith
      positivity
    calc
      _ ≤ (3*Real.exp 1*A*δ)*(u^(J+1)/(u-1)) := mul_le_mul_of_nonneg_left hGeom hcoef
      _ = (3*Real.exp 1*A*u/(u-1))*(δ*u^J) := by rw [pow_succ]; ring
      _ ≤ (3*Real.exp 1*A*u/(u-1))*(2*δ^α) := mul_le_mul_of_nonneg_left hLow hC
      _ = _ := by ring
  have hsErr : |jacksonLift f s-(p J).eval (Real.cos s)| ≤ A/r^J := by
    rw [angle_lift_eq]
    exact hperr J (cosPoint s)
  have htErr : |jacksonLift f t-(p J).eval (Real.cos t)| ≤ A/r^J := by
    rw [angle_lift_eq]
    exact hperr J (cosPoint t)
  calc
    _ ≤ |jacksonLift f s-(p J).eval (Real.cos s)| +
      (|(p J).eval (Real.cos s)-(p J).eval (Real.cos t)|+
       |(p J).eval (Real.cos t)-jacksonLift f t|) :=
       (abs_sub_le (jacksonLift f s) ((p J).eval (Real.cos s)) (jacksonLift f t)).trans
         (add_le_add le_rfl (abs_sub_le ((p J).eval (Real.cos s)) ((p J).eval (Real.cos t)) (jacksonLift f t)))
    _ ≤ A/r^J+((6*Real.exp 1*u/(u-1))*A*δ^α+A/r^J) := by
      rw [abs_sub_comm ((p J).eval (Real.cos t))]
      exact add_le_add hsErr (add_le_add ((hinc J).trans hLowTotal) htErr)
    _ ≤ angularInverseConstant α*A*δ^α := by
      have hTailA := mul_le_mul_of_nonneg_left hTail hA
      have he : A*(1/r^J)= A/r^J := by ring
      rw [he] at hTailA
      change _ ≤ (4+6*Real.exp 1*u/(u-1))*A*δ^α
      linarith


/-- Math Workspace anchor: h-d8568d4858531202
The direct and inverse angle-scale approximation theorem, for every
0 < α < 1. Both constants are explicit and depend only on α. -/
theorem angular_direct_inverse {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ f : C(JacksonInterval,ℝ), ∀ H≥0,
        (∀ s t : ℝ, |jacksonLift f s-jacksonLift f t|≤H* |s-t|^α) →
        ∀ n : ℕ, best_error (-1) 1 n f≤C₁*H*((n:ℝ)+1)^(-α)) ∧
      (∀ f : C(JacksonInterval,ℝ), ∀ A≥0,
        (∀ n : ℕ, best_error (-1) 1 n f≤A*((n:ℝ)+1)^(-α)) →
        ∀ s t : ℝ, |jacksonLift f s-jacksonLift f t|≤C₂*A* |s-t|^α) := by
  have hr : (2:ℝ)^α<2 := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(2:ℝ)) hα1
  have hu : 1 < inverseFactor α := by
    unfold inverseFactor
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr (by simpa using hr)
  refine ⟨(1+3*Real.pi/2)*2^α,angularInverseConstant α,by positivity,?_,?_,?_⟩
  · unfold angularInverseConstant
    have hp : 0 < inverseFactor α := lt_trans zero_lt_one hu
    have hd : 0 < inverseFactor α-1 := by linarith
    positivity
  · intro f H hH h n
    exact angular_direct_rate f α H hα0 hα1.le hH h n
  · intro f A hA h s t
    exact angular_inverse_rate f α A hα0 hα1 hA h s t

private theorem rpow_abs_diff_le {a b α : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hα0 : 0 < α) (hα1 : α≤1) :
    |a^α-b^α|≤ |a-b|^α := by
  by_cases hab : b ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr hab),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hα0.le))]
    have h := Real.rpow_add_le_add_rpow hb (sub_nonneg.mpr hab) hα0.le hα1
    rw [add_comm b,sub_add_cancel] at h
    linarith
  · have hba : a ≤ b := le_of_not_ge hab
    rw [abs_sub_comm a b,abs_sub_comm (a^α) (b^α),
      abs_of_nonneg (sub_nonneg.mpr hba),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha hba hα0.le))]
    have h := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hba) hα0.le hα1
    rw [add_comm a,sub_add_cancel] at h
    linarith

private theorem sin_abs_holder (α : ℝ) (hα0 : 0 < α) (hα1 : α≤1) (s t : ℝ) :
    |(|Real.sin s|)^α-(|Real.sin t|)^α|≤ |s-t|^α := by
  have h := Real.lipschitzWith_sin.dist_le_mul s t
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
  exact (rpow_abs_diff_le (abs_nonneg _) (abs_nonneg _) hα0 hα1).trans
    (Real.rpow_le_rpow (abs_nonneg _) ((abs_abs_sub_abs_le_abs_sub _ _).trans h) hα0.le)

private theorem small_power_ratio (a b C ε : ℝ) (hb : a < b)
    (hC : 0≤C) (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ h < ε ∧ C*h^b<h^a := by
  let d := b-a
  have hd : 0 < d := sub_pos.mpr hb
  let v := (C+1)^d⁻¹
  have hv : 0 < v := Real.rpow_pos_of_pos (by linarith) _
  have hvpow : v^d=C+1 := Real.rpow_inv_rpow (by linarith) hd.ne'
  let h := min (ε/2) (min 1 v⁻¹)
  have hh : 0 < h := lt_min (by linarith) (lt_min zero_lt_one (inv_pos.mpr hv))
  have hh1 : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hhε : h < ε := (min_le_left _ _).trans_lt (by linarith)
  have hhd : h^d≤(C+1)⁻¹ := by
    have hvh : h≤v⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    calc
      _ ≤ (v⁻¹)^d := Real.rpow_le_rpow hh.le hvh hd.le
      _ = _ := by rw [← one_div,unit_rpow _ _ hv.le,Real.rpow_neg hv.le,hvpow]
  have hmul : C*h^d<1 := by
    have he := mul_le_mul_of_nonneg_left hhd hC
    exact he.trans_lt ((mul_inv_lt_iff₀ (by linarith : 0 < C+1)).mpr (by linarith))
  have heq : h^b = h^a*h^d := by rw [← Real.rpow_add hh]; congr 1; dsimp [d]; ring
  refine ⟨h,hh,hh1,hhε,?_⟩
  calc
    C*h^b = h^a*(C*h^d) := by rw [heq]; ring
    _ < h^a*1 := mul_lt_mul_of_pos_left hmul (Real.rpow_pos_of_pos hh _)
    _ = _ := mul_one _

/-- The actual sharp-at-the-right-endpoint continuous cusp. -/
def endpointCusp (α : ℝ) (hα : 0≤α) : C(JacksonInterval,ℝ) :=
  ⟨fun x => (1-x.val)^(α/2), (continuous_const.sub continuous_subtype_val).rpow_const
    (fun _ => Or.inr (by linarith))⟩

private theorem endpoint_lift (α : ℝ) (hα : 0≤α) (t : ℝ) :
    jacksonLift (endpointCusp α hα) t=(2:ℝ)^(α/2)* |Real.sin (t/2)|^α := by
  change (1-Real.cos t)^(α/2)=_
  have he : 1-Real.cos t=2*(Real.sin (t/2))^2 := by
    nth_rewrite 1 [show t=2*(t/2) by ring]
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (t/2)]
  rw [he,← sq_abs,Real.mul_rpow (by norm_num) (sq_nonneg _),← Real.rpow_two,
    ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  congr 1
  ring

private theorem endpoint_lift_holder (α : ℝ) (hα0 : 0 < α) (hα1 : α≤1) (s t : ℝ) :
    |jacksonLift (endpointCusp α hα0.le) s-jacksonLift (endpointCusp α hα0.le) t|≤
      (2:ℝ)^(α/2)* |s-t|^α := by
  rw [endpoint_lift,endpoint_lift,← mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
  have hh := sin_abs_holder α hα0 hα1 (s/2) (t/2)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  apply hh.trans
  apply Real.rpow_le_rpow (abs_nonneg _) _ hα0.le
  rw [← sub_div,abs_div,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  exact div_le_self (abs_nonneg _) (by norm_num)

/-- Math Workspace anchor: h-0fa3f481f7bbd1fa
The explicit endpoint cusp has the angular Hölder rate and the corresponding
polynomial approximation upper rate, but no strictly higher ordinary
Hölder exponent at the endpoint, even on arbitrarily small neighborhoods. -/
theorem endpoint_cusp_sharp_angle (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ n : ℕ, best_error (-1) 1 n (endpointCusp α hα0.le) ≤
      (1+3*Real.pi/2)*2^α*2^(α/2)*((n:ℝ)+1)^(-α)) ∧
    (∀ β : ℝ, α/2<β → ∀ C≥0, ∀ ε>0, ∃ x : JacksonInterval,
      0<1-x.val ∧ 1-x.val < ε ∧
      C*(1-x.val)^β < |endpointCusp α hα0.le x-endpointCusp α hα0.le ⟨1,by norm_num,le_rfl⟩|) := by
  refine ⟨fun n => angular_direct_rate _ α _ hα0 hα1.le (by positivity)
    (endpoint_lift_holder α hα0 hα1.le) n,?_⟩
  intro β hβ C hC ε hε
  obtain ⟨h,hh,hh1,hhε,hsharp⟩ := small_power_ratio (α/2) β C ε hβ hC hε
  let x : JacksonInterval := ⟨1-h,by linarith,by linarith⟩
  refine ⟨x,?_,?_,?_⟩
  · change 0<1-(1-h); linarith
  · change 1-(1-h)<ε; linarith
  · change C*(1-(1-h))^β< |(1-(1-h))^(α/2)-(1-1)^(α/2)|
    rw [show (1:ℝ)-(1-h)=h by ring,sub_self,Real.zero_rpow (by linarith : α/2≠0),sub_zero,
      abs_of_nonneg (Real.rpow_nonneg hh.le _)]
    exact hsharp

def bothEndpointCusp (α : ℝ) (hα : 0≤α) : C(JacksonInterval,ℝ) :=
  ⟨fun x => (1-x.val^2)^(α/2),
    (continuous_const.sub (continuous_subtype_val.pow 2)).rpow_const (fun _ => Or.inr (by linarith))⟩

private theorem both_endpoint_lift (α : ℝ) (hα : 0≤α) (t : ℝ) :
    jacksonLift (bothEndpointCusp α hα) t=|Real.sin t|^α := by
  change (1-Real.cos t^2)^(α/2)=_
  rw [show 1-Real.cos t^2=Real.sin t^2 by nlinarith [Real.sin_sq_add_cos_sq t],
    ← sq_abs,← Real.rpow_two,← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring

/-- Math Workspace anchor: h-ac4d5f4f74070f0e
Both endpoint cusps have a degree-n error upper bound of order n^−α,
and neither endpoint admits a better ordinary Hölder exponent. -/
theorem both_endpoint_cusp_rates (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ n : ℕ, best_error (-1) 1 n (bothEndpointCusp α hα0.le) ≤
      (1+3*Real.pi/2)*2^α*((n:ℝ)+1)^(-α)) ∧
    (∀ β : ℝ, α/2<β → ∀ C≥0, ∀ ε>0, ∀ e : ℝ, e=1 ∨ e= -1 →
      ∃ x : JacksonInterval, ∃ y : JacksonInterval, y.val=e ∧
      0 < |x.val-y.val| ∧ |x.val-y.val|<ε ∧
      C* |x.val-y.val|^β < |bothEndpointCusp α hα0.le x-bothEndpointCusp α hα0.le y|) := by
  refine ⟨?_,?_⟩
  · intro n
    have h := angular_direct_rate (bothEndpointCusp α hα0.le) α 1 hα0 hα1.le (by norm_num)
      (fun s t => by rw [both_endpoint_lift,both_endpoint_lift,one_mul]; exact sin_abs_holder α hα0 hα1.le s t) n
    simpa only [mul_one] using h
  · intro β hβ C hC ε hε e he
    obtain ⟨h,hh,hh1,hhε,hsharp⟩ := small_power_ratio (α/2) β C ε hβ hC hε
    have hpow : h^(α/2)≤(1-(1-h)^2)^(α/2) :=
      Real.rpow_le_rpow hh.le (by nlinarith) (by linarith)
    rcases he with rfl|rfl
    · let x : JacksonInterval := ⟨1-h,by linarith,by linarith⟩
      let y : JacksonInterval := ⟨1,by norm_num,le_rfl⟩
      have hd : |x.val-y.val|=h := by dsimp [x,y]; rw [show 1-h-1= -h by ring,abs_neg,abs_of_pos hh]
      have hval : |bothEndpointCusp α hα0.le x-bothEndpointCusp α hα0.le y| =
          (1-(1-h)^2)^(α/2) := by
        change |(1-(1-h)^2)^(α/2)-(1-(1:ℝ)^2)^(α/2)|=_
        rw [one_pow,sub_self,Real.zero_rpow (by linarith : α/2≠0),sub_zero,
          abs_of_nonneg (Real.rpow_nonneg (by nlinarith) _)]
      exact ⟨x,y,rfl,by rwa [hd],by rwa [hd],by rw [hd,hval]; exact hsharp.trans_le hpow⟩
    · let x : JacksonInterval := ⟨-1+h,by linarith,by linarith⟩
      let y : JacksonInterval := ⟨-1,le_rfl,by norm_num⟩
      have hd : |x.val-y.val|=h := by dsimp [x,y]; rw [show -1+h-(-1)=h by ring,abs_of_pos hh]
      have hval : |bothEndpointCusp α hα0.le x-bothEndpointCusp α hα0.le y| =
          (1-(1-h)^2)^(α/2) := by
        change |(1-(-1+h)^2)^(α/2)-(1-(-1:ℝ)^2)^(α/2)|=_
        rw [show (-1+h)^2=(1-h)^2 by ring,show (-1:ℝ)^2=1 by norm_num,sub_self,
          Real.zero_rpow (by linarith : α/2≠0),sub_zero,
          abs_of_nonneg (Real.rpow_nonneg (by nlinarith) _)]
      exact ⟨x,y,rfl,by rwa [hd],by rwa [hd],by rw [hd,hval]; exact hsharp.trans_le hpow⟩


/-- A genuine second-difference O(n²) bound on the actual angular polynomial,
with an explicit Cauchy constant. -/
theorem angular_polynomial_second_difference (p : ℝ[X]) (n : ℕ) (hn : 0<n)
    (hp : p.natDegree≤n) {B : ℝ} (hB : ∀ x : JacksonInterval, |p.eval x.val|≤B)
    (t δ : ℝ) (hδ : 0≤δ) :
    |p.eval (Real.cos (t+δ))-2*p.eval (Real.cos t)+p.eval (Real.cos (t-δ))|≤
      2*Real.exp 1*(n:ℝ)^2*B*δ^2 := by
  have hB0 : 0≤B := (abs_nonneg (p.eval 0)).trans (hB ⟨0,by norm_num,by norm_num⟩)
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let F := angularComplex p
  have hF := angular_complex_diff p
  have hF' : Differentiable ℂ (deriv F) :=
    differentiableOn_univ.mp (hF.differentiableOn.deriv isOpen_univ)
  let K := 2*Real.exp 1*(n:ℝ)^2*B
  have hK : 0≤K := by dsimp [K]; positivity
  have hD₂ (x : ℝ) : ‖deriv (deriv F) (x:ℂ)‖≤K := by
    have hC : ∀ w∈sphere (x:ℂ) (1/(n:ℝ)), ‖F w‖≤B*Real.exp 1 := by
      intro w hw
      have him : |w.im|≤1/(n:ℝ) := by
        have h1 := Complex.abs_im_le_norm (w-(x:ℂ))
        rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h1
        rw [mem_sphere,dist_eq_norm] at hw
        exact h1.trans_eq hw
      have hmul : (n:ℝ)*|w.im|≤1 := by
        calc
          _ ≤ (n:ℝ)*(1/(n:ℝ)) := mul_le_mul_of_nonneg_left him hnR.le
          _ = _ := by field_simp
      exact (complex_angular_growth p n hp hB w).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) hB0)
    have hD := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      2 (show 0<1/(n:ℝ) by positivity) hF.diffContOnCl hC
    rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one] at hD
    norm_num only [Nat.reduceAdd,Nat.factorial_two,Nat.cast_ofNat] at hD
    exact hD.trans_eq (by dsimp [K]; field_simp)
  let g (x : ℝ) : ℝ := p.eval (Real.cos x)
  have hg (x : ℝ) : HasDerivAt g (deriv F (x:ℂ)).re x := by
    have hh := (hF (x:ℂ)).hasDerivAt.real_of_complex
    have he : (fun t : ℝ => (F (t:ℂ)).re)=g := by
      funext t
      change (angularComplex p (t:ℂ)).re=_
      rw [angular_complex_real,Complex.ofReal_re]
    rw [he] at hh
    exact hh
  have hg' (x : ℝ) : HasDerivAt (deriv g) (deriv (deriv F) (x:ℂ)).re x := by
    have hh := (hF' (x:ℂ)).hasDerivAt.real_of_complex
    have he : (fun t : ℝ => (deriv F (t:ℂ)).re) = deriv g := by
      funext t
      exact (hg t).deriv.symm
    rw [he] at hh
    exact hh
  have hgrad (a b : ℝ) : |deriv g a-deriv g b|≤K*|a-b| := by
    have hnorm (x : ℝ) : ‖deriv (deriv g) x‖≤K := by
      rw [(hg' x).deriv,Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hD₂ x)
    have he := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ)
      (fun x _ => (hg' x).differentiableAt) (fun x _ => hnorm x) convex_univ
      (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using he
  let D (x : ℝ) := g (x+δ)-g x
  have hD (x : ℝ) : HasDerivAt D (deriv g (x+δ)-deriv g x) x := by
    have ha := ((hg (x+δ)).differentiableAt.hasDerivAt).comp x ((hasDerivAt_id x).add_const δ)
    have hb := (hg x).differentiableAt.hasDerivAt
    simpa [D] using ha.sub hb
  have hDnorm (x : ℝ) : ‖deriv D x‖≤K*δ := by
    rw [(hD x).deriv,Real.norm_eq_abs]
    simpa [abs_of_nonneg hδ] using hgrad (x+δ) x
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ)
    (fun x _ => (hD x).differentiableAt) (fun x _ => hDnorm x) convex_univ
    (Set.mem_univ (t-δ)) (Set.mem_univ t)
  rw [show t-(t-δ)=δ by ring,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hδ] at he
  have hEq : D t-D (t-δ)=g (t+δ)-2*g t+g (t-δ) := by simp [D]; ring
  rw [hEq] at he
  change |g (t+δ)-2*g t+g (t-δ)|≤K*δ^2
  exact he.trans_eq (by ring)


/-- Math Workspace anchor: h-bc424333c09c839e
The critical rate implies the actual first and second angular difference
bounds, with one universal constant. -/
theorem angular_critical_rate (f : C(JacksonInterval,ℝ)) (A : ℝ)
    (hA : 0≤ A) (hE : ∀ n : ℕ, best_error (-1) 1 n f≤ A/(n+1:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t δ : ℝ, 0 < δ → δ ≤ 1 →
      |jacksonLift f (t+δ)-jacksonLift f t|≤ C*A*δ*(1+Real.log (1/δ)) ∧
      |jacksonLift f (t+δ)-2*jacksonLift f t+jacksonLift f (t-δ)|≤ C*A*δ := by
  classical
  obtain ⟨q,hq,hqval,_⟩ := best_polynomial (-1) 1 0 f
  have hqconst : q=Polynomial.C (q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
  have hqeval (z : ℝ) : q.eval z=q.coeff 0 := by nth_rewrite 1 [hqconst]; simp
  have hqerr (x : JacksonInterval) : |f x-q.eval x.val|≤ A := by
    have hv := ContinuousMap.norm_coe_le_norm (f-q.toContinuousMapOn _) x
    change |f x-q.eval x.val|≤‖f-q.toContinuousMapOn (Icc (-1:ℝ) 1)‖ at hv
    rw [hqval] at hv
    exact hv.trans (by simpa using hE 0)
  have hex (j : ℕ) : ∃ p : ℝ[X], p.natDegree≤ 2^j ∧
      ∀ x : JacksonInterval, |f x-p.eval x.val|≤ A/(2:ℝ)^j := by
    obtain ⟨p,hp,hval,_⟩ := best_polynomial (-1) 1 (2^j) f
    refine ⟨p,hp,fun x => ?_⟩
    have he := ContinuousMap.norm_coe_le_norm (f-p.toContinuousMapOn _) x
    change |f x-p.eval x.val|≤‖f-p.toContinuousMapOn (Icc (-1:ℝ) 1)‖ at he
    rw [hval] at he
    calc
      _ ≤ _ := he.trans (hE _)
      _ ≤ _ := by
        push_cast
        exact div_le_div_of_nonneg_left hA (by positivity) (by linarith)
  choose p hp hperr using hex
  let qs : ℕ→ℝ[X] := fun j => match j with
    | 0 => q
    | j+1 => p j
  let D (j : ℕ) := qs (j+1)-qs j
  have hDd (j : ℕ) : (D j).natDegree≤ 2^j := by
    cases j with
    | zero =>
      change (p 0-q).natDegree≤ 2^0
      exact (natDegree_sub_le _ _).trans (max_le (hp _) (hq.trans (by norm_num)))
    | succ j =>
      change (p (j+1)-p j).natDegree≤ 2^(j+1)
      exact (natDegree_sub_le _ _).trans (max_le (hp _) ((hp _).trans
        (pow_le_pow_right₀ (by omega : 1≤(2:ℕ)) (by omega))))
  have hDB (j : ℕ) (x : JacksonInterval) : |(D j).eval x.val|≤ 3*A/(2:ℝ)^j := by
    cases j with
    | zero =>
      change |(p 0-q).eval x.val|≤_
      rw [eval_sub]
      have hh := abs_sub_le ((p 0).eval x.val) (f x) (q.eval x.val)
      rw [abs_sub_comm ((p 0).eval x.val) (f x)] at hh
      have hv := hperr 0 x
      simp at hv ⊢
      linarith [hqerr x]
    | succ j =>
      change |(p (j+1)-p j).eval x.val|≤_
      rw [eval_sub]
      calc
        _ ≤ |(p (j+1)).eval x.val-f x|+|f x-(p j).eval x.val| := abs_sub_le _ _ _
        _ ≤ A/(2:ℝ)^(j+1)+A/(2:ℝ)^j := by
          rw [abs_sub_comm ((p (j+1)).eval x.val)]
          exact add_le_add (hperr _ _) (hperr _ _)
        _ = _ := by
          have h : A/(2:ℝ)^j = 2*A/(2:ℝ)^(j+1) := by rw [pow_succ]; field_simp
          rw [h,← add_div]
          ring
  have htel (J : ℕ) : p J=q+∑ j∈Finset.range (J+1),D j := by
    change qs (J+1)=qs 0+∑ j∈Finset.range (J+1),(qs (j+1)-qs j)
    rw [Finset.sum_range_sub]
    abel
  let C := 12+15*Real.exp 1+3*Real.exp 1/Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t δ hδ hδ1
  obtain ⟨J,hJlo,hJhi⟩ := exists_nat_pow_near
    ((le_div_iff₀ hδ).mpr (by simpa using hδ1)) (by norm_num : 1<(2:ℝ))
  have hJprod : δ*(2:ℝ)^J≤1 := by simpa [mul_comm] using (le_div_iff₀ hδ).mp hJlo
  have hJprod' : 1<δ*(2:ℝ)^(J+1) := by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hJhi
  have hTail : A/(2:ℝ)^J≤ 2*A*δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ] at hJprod'
    have h := mul_le_mul_of_nonneg_left hJprod'.le hA
    nlinarith
  have hFirst (j : ℕ) : |(D j).eval (Real.cos (t+δ))-(D j).eval (Real.cos t)|≤ 3*Real.exp 1*A*δ := by
    have hh := angular_polynomial_increment (D j) (2^j) (by positivity) (hDd j) (hDB j) (t+δ) t
    rw [add_sub_cancel_left,abs_of_pos hδ,Nat.cast_pow,Nat.cast_ofNat] at hh
    exact hh.trans_eq (by field_simp)
  have hSecond (j : ℕ) :
      |(D j).eval (Real.cos (t+δ))-2*(D j).eval (Real.cos t)+(D j).eval (Real.cos (t-δ))|≤
        6*Real.exp 1*A*δ^2*(2:ℝ)^j := by
    have hh := angular_polynomial_second_difference (D j) (2^j) (by positivity) (hDd j) (hDB j) t δ hδ.le
    rw [Nat.cast_pow,Nat.cast_ofNat] at hh
    exact hh.trans_eq (by field_simp; ring)
  have hLowFirst :
      |(p J).eval (Real.cos (t+δ))-(p J).eval (Real.cos t)|≤
        3*Real.exp 1*A*δ*((J:ℝ)+1) := by
    rw [htel J,eval_add,eval_add,eval_finset_sum,eval_finset_sum,hqeval,hqeval,
      show ∀ (c a b : ℝ), c+a-(c+b)=a-b by intros; ring,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j∈Finset.range (J+1), |(D j).eval (Real.cos (t+δ))-(D j).eval (Real.cos t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j∈Finset.range (J+1), 3*Real.exp 1*A*δ :=
        Finset.sum_le_sum (fun j _ => hFirst j)
      _ = _ := by simp; ring
  have hLowSecond :
      |(p J).eval (Real.cos (t+δ))-2*(p J).eval (Real.cos t)+(p J).eval (Real.cos (t-δ))|≤
        12*Real.exp 1*A*δ := by
    rw [htel J,eval_add,eval_add,eval_add,eval_finset_sum,eval_finset_sum,eval_finset_sum,
      hqeval,hqeval,hqeval]
    rw [show ∀ c a b d : ℝ, c+a-2*(c+b)+(c+d)=a-2*b+d by intros; ring,
      Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ j∈Finset.range (J+1),
        |(D j).eval (Real.cos (t+δ))-2*(D j).eval (Real.cos t)+(D j).eval (Real.cos (t-δ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j∈Finset.range (J+1),6*Real.exp 1*A*δ^2*(2:ℝ)^j :=
        Finset.sum_le_sum (fun j _ => hSecond j)
      _ = (6*Real.exp 1*A*δ^2)*(∑ j∈Finset.range (J+1),(2:ℝ)^j) := by rw [Finset.mul_sum]
      _ ≤ (6*Real.exp 1*A*δ^2)*(2:ℝ)^(J+1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geom_sum_eq (by norm_num : (2:ℝ)≠1)]
        norm_num
      _ ≤ _ := by
        rw [pow_succ (2:ℝ) J]
        have hh := mul_le_mul_of_nonneg_left hJprod (show 0≤12*Real.exp 1*A*δ by positivity)
        convert hh using 1 <;> ring
  have res (x : ℝ) : |jacksonLift f x-(p J).eval (Real.cos x)|≤ 2*A*δ :=
    (hperr J (cosPoint x)).trans hTail
  have hFirstF :
      |jacksonLift f (t+δ)-jacksonLift f t|≤
        4*A*δ+3*Real.exp 1*A*δ*((J:ℝ)+1) := by
    calc
      _ ≤ |jacksonLift f (t+δ)-(p J).eval (Real.cos (t+δ))|+
          (|(p J).eval (Real.cos (t+δ))-(p J).eval (Real.cos t)|+
            |(p J).eval (Real.cos t)-jacksonLift f t|) :=
          (abs_sub_le (jacksonLift f (t+δ)) ((p J).eval (Real.cos (t+δ))) (jacksonLift f t)).trans
            (add_le_add le_rfl (abs_sub_le ((p J).eval (Real.cos (t+δ))) ((p J).eval (Real.cos t)) _))
      _ ≤ 2*A*δ+(3*Real.exp 1*A*δ*((J:ℝ)+1)+2*A*δ) := by
          rw [abs_sub_comm ((p J).eval (Real.cos t))]
          exact add_le_add (res _) (add_le_add hLowFirst (res _))
      _ = _ := by ring
  have hSecondF :
      |jacksonLift f (t+δ)-2*jacksonLift f t+jacksonLift f (t-δ)|≤
        (8+12*Real.exp 1)*A*δ := by
    have hEq : jacksonLift f (t+δ)-2*jacksonLift f t+jacksonLift f (t-δ)=
        ((p J).eval (Real.cos (t+δ))-2*(p J).eval (Real.cos t)+(p J).eval (Real.cos (t-δ)))+
          ((jacksonLift f (t+δ)-(p J).eval (Real.cos (t+δ)))+
           ((-2)*(jacksonLift f t-(p J).eval (Real.cos t))+
            (jacksonLift f (t-δ)-(p J).eval (Real.cos (t-δ))))) := by ring
    rw [hEq]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 12*Real.exp 1*A*δ+
          (|jacksonLift f (t+δ)-(p J).eval (Real.cos (t+δ))|+
           (|(-2:ℝ)*(jacksonLift f t-(p J).eval (Real.cos t))|+
            |jacksonLift f (t-δ)-(p J).eval (Real.cos (t-δ))|)) :=
        add_le_add hLowSecond ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _)))
      _ ≤ 12*Real.exp 1*A*δ+(2*A*δ+(2*(2*A*δ)+2*A*δ)) := by
        rw [abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ)≤0),neg_neg]
        exact add_le_add le_rfl (add_le_add (res _) (add_le_add
          (mul_le_mul_of_nonneg_left (res _) (by norm_num)) (res _)))
      _ = _ := by ring
  let L := Real.log (1/δ)
  have h1d : 1≤ 1/δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1)
  have hL : 0≤ L := Real.log_nonneg h1d
  have hlog := Real.log_le_log (show 0 < (2:ℝ)^J by positivity) hJlo
  rw [Real.log_pow] at hlog
  have hJbound : (J:ℝ)≤ L/Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
  refine ⟨hFirstF.trans ?_,hSecondF.trans ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hJbound (show 0≤ 3*Real.exp 1*A*δ by positivity)
    change 4*A*δ+3*Real.exp 1*A*δ*((J:ℝ)+1)≤ C*A*δ*(1+L)
    have hAz : 0≤ A*δ := mul_nonneg hA hδ.le
    have hCL1 : 4+3*Real.exp 1≤C := by
      dsimp [C]
      have hq : 0≤3*Real.exp 1/Real.log 2 := by positivity
      linarith [Real.exp_pos 1]
    have hCL2 : 3*Real.exp 1/Real.log 2≤C := by
      dsimp [C]
      linarith [Real.exp_pos 1]
    have hterm1 := mul_le_mul_of_nonneg_right hCL1 hAz
    have hterm2 := mul_le_mul_of_nonneg_right hCL2 (mul_nonneg hL hAz)
    calc
      _ ≤ 4*A*δ+3*Real.exp 1*A*δ*(L/Real.log 2+1) := by linarith
      _ = (4+3*Real.exp 1)*(A*δ)+(3*Real.exp 1/Real.log 2)*(L*(A*δ)) := by ring
      _ ≤ C*(A*δ)+C*(L*(A*δ)) := add_le_add hterm1 hterm2
      _ = _ := by ring

  · have hle : 8+12*Real.exp 1≤ C := by
      dsimp [C]
      have e := Real.exp_pos 1
      have hq : 0≤ 3*Real.exp 1/Real.log 2 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hA) hδ.le


private theorem jacksonQ_second_diff_bound {m : ℕ} (hm : 0<m)
    (f : C(JacksonInterval,ℝ)) (A : ℝ) (hA : 0≤ A)
    (h : ∀ t u : ℝ, |jacksonLift f (t+u)-2*jacksonLift f t+jacksonLift f (t-u)|≤ A* |u|)
    (t : ℝ) :
    |jacksonQ m f t-jacksonLift f t|≤ 3*Real.pi*A/(4*(m:ℝ)) := by
  let g := jacksonLift f
  let J := jacksonJ m
  have hg := angular_lift_cont f
  have hJ : Continuous J := by unfold J jacksonJ jacksonS; fun_prop
  have hJpos (u) : 0≤J u := (jacksonJ_calibration hm).2.1 _
  have hJeven (u) : J (-u)=J u := (jacksonJ_calibration hm).2.2.1 _
  have hmass : (∫ u in -Real.pi..Real.pi,J u)=2*Real.pi := by
    have hM := (jacksonJ_calibration hm).2.2.2.1
    exact (div_eq_iff (by positivity : (2*Real.pi)≠0)).mp hM |>.trans (by ring)
  have hmoment := (jacksonJ_calibration hm).2.2.2.2
  have hsymmetric :
      (∫ u in -Real.pi..Real.pi,g (t+u)*J u) =
      (∫ u in -Real.pi..Real.pi,g (t-u)*J u) := by
    have hh := intervalIntegral.integral_comp_neg (a:= -Real.pi) (b:=Real.pi) (fun u => g (t+u)*J u)
    simpa [hJeven,sub_eq_add_neg] using hh.symm
  let D (u : ℝ) := (g (t+u)-2*g t+g (t-u))*J u
  have hId : jacksonQ m f t-g t=(∫ u in -Real.pi..Real.pi,D u)/(4*Real.pi) := by
    have hfun : D=(fun u : ℝ => (g (t+u)*J u-(2*g t)*J u)+g (t-u)*J u) := by
      funext u; unfold D; ring
    rw [hfun,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
       (by apply Continuous.intervalIntegrable; fun_prop),
       intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
       (by apply Continuous.intervalIntegrable; fun_prop),
       intervalIntegral.integral_const_mul,hsymmetric,hmass]
    unfold jacksonQ
    change (∫ u in -Real.pi..Real.pi, g (t-u)*J u)/(2*Real.pi)-g t=_
    field_simp
    ring
  have hInt : (∫ u in -Real.pi..Real.pi,|D u|)≤∫ u in -Real.pi..Real.pi,A*(|u| * J u) := by
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (by unfold D; apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro u hu
    unfold D
    rw [abs_mul,abs_of_nonneg (hJpos u),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h t u) (hJpos u)
  rw [show jacksonLift f t=g t from rfl,hId,abs_div,abs_of_pos (by positivity : 0<4*Real.pi)]
  apply le_trans ((div_le_div_iff_of_pos_right (by positivity : 0<4*Real.pi)).mpr
    ((intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans hInt))
  rw [intervalIntegral.integral_const_mul]
  change (A*(∫ u in -Real.pi..Real.pi, |u| * J u))/(4*Real.pi)≤_
  have hEq : (A*(∫ u in -Real.pi..Real.pi, |u| * J u))/(4*Real.pi) =
      A/2*((∫ u in -Real.pi..Real.pi, |u| * J u)/(2*Real.pi)) := by ring
  rw [hEq]
  exact (mul_le_mul_of_nonneg_left hmoment (by positivity)).trans_eq (by ring)

/-- The direct side of the critical equivalence, proved from the even
actual Jackson kernel and its actual first absolute moment. -/
theorem angular_second_difference_direct (f : C(JacksonInterval,ℝ)) (A : ℝ)
    (hA : 0≤ A)
    (hh : ∀ t u : ℝ, |jacksonLift f (t+u)-2*jacksonLift f t+jacksonLift f (t-u)|≤ A* |u|)
    (n : ℕ) :
    best_error (-1) 1 n f≤ 3*Real.pi*A/(2*(n+1:ℝ)) := by
  let m := n/2+1
  have hm : 0<m := by dsimp [m]; omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hdeg := (jacksonP_unique_repr hm f).1.trans (show 2*m-2≤n by dsimp [m]; omega)
  have hnorm : ‖(jacksonP m f).toContinuousMapOn (Icc (-1:ℝ) 1)-f‖≤ 3*Real.pi*A/(4*(m:ℝ)) := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    have h := jacksonQ_second_diff_bound hm f A hA hh (Real.arccos x.val)
    rw [← jacksonP_eval_Q hm f,Real.cos_arccos x.property.1 x.property.2,angle_lift_eq] at h
    have hx : cosPoint (Real.arccos x.val)=x := Subtype.ext (Real.cos_arccos x.property.1 x.property.2)
    rwa [hx] at h
  obtain ⟨p,hp,hval,hbest⟩ := best_polynomial (-1) 1 n f
  rw [← hval]
  have hmBound : (n:ℝ)+1≤2*(m:ℝ) := by exact_mod_cast (show n+1≤2*m by dsimp [m]; omega)
  calc
    _ ≤ ‖f-(jacksonP m f).toContinuousMapOn (Icc (-1:ℝ) 1)‖ := hbest _ hdeg
    _ = ‖(jacksonP m f).toContinuousMapOn (Icc (-1:ℝ) 1)-f‖ := norm_sub_rev _ _
    _ ≤ _ := hnorm
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- Math Workspace anchor: h-0d657c003e4f4938
The critical n^−1 rate is equivalent, up to genuine uniform constants,
to the actual global second symmetric angle difference condition. -/
theorem angular_critical_second_difference_equivalence (f : C(JacksonInterval,ℝ)) :
    ((∃ A : ℝ, 0≤ A ∧ ∀ n : ℕ, best_error (-1) 1 n f≤ A/(n+1:ℝ)) ↔
     (∃ A : ℝ, 0≤ A ∧ ∀ t u : ℝ,
      |jacksonLift f (t+u)-2*jacksonLift f t+jacksonLift f (t-u)|≤ A* |u|)) := by
  constructor
  · rintro ⟨A,hA,hE⟩
    obtain ⟨C,hC,hcrit⟩ := angular_critical_rate f A hA hE
    obtain ⟨q,hq,hqval,_⟩ := best_polynomial (-1) 1 0 f
    have hqconst : q=Polynomial.C (q.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
    have hqeval (z : ℝ) : q.eval z=q.coeff 0 := by nth_rewrite 1 [hqconst]; simp
    have heval (t : ℝ) : |jacksonLift f t-q.coeff 0|≤ A := by
      have he := ContinuousMap.norm_coe_le_norm (f-q.toContinuousMapOn _) (cosPoint t)
      change |jacksonLift f t-q.eval (Real.cos t)|≤‖f-q.toContinuousMapOn (Icc (-1:ℝ) 1)‖ at he
      rw [hqval,hqeval] at he
      exact he.trans (by simpa using hE 0)
    refine ⟨(max C 4)*A,mul_nonneg ((le_max_left _ _).trans' hC.le) hA,?_⟩
    intro t u
    let δ := |u|
    have he : jacksonLift f (t+u)-2*jacksonLift f t+jacksonLift f (t-u)=
        jacksonLift f (t+δ)-2*jacksonLift f t+jacksonLift f (t-δ) := by
      by_cases hu : 0 ≤ u
      · simp [δ,abs_of_nonneg hu]
      · dsimp [δ]
        rw [abs_of_neg (lt_of_not_ge hu),show t+(-u)=t-u by ring,sub_neg_eq_add]
        ring
    rw [he]
    by_cases hz : δ=0
    · rw [hz,add_zero,sub_zero,show jacksonLift f t-2*jacksonLift f t+jacksonLift f t=0 by ring,
        abs_zero]
      exact mul_nonneg (mul_nonneg ((le_max_left _ _).trans' hC.le) hA) (abs_nonneg _)
    have hδ : 0 < δ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
    by_cases hδ1 : δ≤1
    · exact ((hcrit t δ hδ hδ1).2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) hδ.le)
    · have hbig : 1 ≤ δ := le_of_lt (lt_of_not_ge hδ1)
      have hEq : jacksonLift f (t+δ)-2*jacksonLift f t+jacksonLift f (t-δ) =
          (jacksonLift f (t+δ)-q.coeff 0)+((-2)*(jacksonLift f t-q.coeff 0)+
            (jacksonLift f (t-δ)-q.coeff 0)) := by ring
      rw [hEq]
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ A+(2*A+A) := by
          apply add_le_add (heval _)
          apply (abs_add_le _ _).trans
          apply add_le_add _ (heval _)
          rw [abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ)≤0),neg_neg]
          exact mul_le_mul_of_nonneg_left (heval _) (by norm_num)
        _ = 4*A := by ring
        _ ≤ (max C 4)*A*δ := by
          have h1 := mul_le_mul_of_nonneg_right (le_max_right C 4) hA
          have h2 := mul_le_mul_of_nonneg_left hbig (mul_nonneg (by positivity) hA)
          nlinarith
  · rintro ⟨A,hA,hh⟩
    refine ⟨3*Real.pi*A/2,by positivity,fun n => ?_⟩
    exact (angular_second_difference_direct f A hA hh n).trans_eq (by field_simp)


private def criticalWeight (k : ℕ) : ℝ := (1/2:ℝ)^(k+2)
private def criticalFrequency (k : ℕ) : ℕ := 2^(k+2)+1

private def criticalTerm (k : ℕ) : C(JacksonInterval,ℝ) :=
  criticalWeight k • (Polynomial.Chebyshev.T ℝ (criticalFrequency k:ℤ)).toContinuousMapOn (Icc (-1:ℝ) 1)

/-- The actual uniformly convergent Chebyshev series in the critical
counterexample. Index k=0 corresponds to the manuscript index 2. -/
def criticalCuspSeries : C(JacksonInterval,ℝ) := ∑' k : ℕ,criticalTerm k

private theorem critical_weight_nonneg (k : ℕ) : 0≤criticalWeight k := by
  unfold criticalWeight; positivity

private theorem critical_weights_summable : Summable criticalWeight := by
  unfold criticalWeight
  simp_rw [pow_add]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num) :
    Summable (fun n => (1/2:ℝ)^n)).mul_right _

private theorem critical_term_norm (k : ℕ) : ‖criticalTerm k‖≤criticalWeight k := by
  unfold criticalTerm
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (critical_weight_nonneg _)]
  have hb : ‖(Polynomial.Chebyshev.T ℝ (criticalFrequency k:ℤ)).toContinuousMapOn (Icc (-1:ℝ) 1)‖≤1 := by
    apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    change |(Polynomial.Chebyshev.T ℝ (criticalFrequency k:ℤ)).eval x.val|≤1
    exact Polynomial.Chebyshev.abs_eval_T_real_le_one _ (abs_le.mpr x.property)
  simpa using mul_le_mul_of_nonneg_left hb (critical_weight_nonneg k)

private theorem critical_terms_summable : Summable criticalTerm :=
  Summable.of_norm_bounded critical_weights_summable critical_term_norm

private theorem critical_weights_tail (N : ℕ) :
    (∑' k : ℕ, criticalWeight (k+N)) = (1/2:ℝ)^(N+1) := by
  have he : (fun k : ℕ => criticalWeight (k+N))=(fun k : ℕ => (1/2:ℝ)^(N+2)*(1/2:ℝ)^k) := by
    funext k
    unfold criticalWeight
    rw [show k+N+2=N+2+k by omega,pow_add]
  rw [he,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
  rw [show N+2=N+1+1 by omega,pow_succ]
  ring

private theorem critical_tail_bound (N : ℕ) :
    ‖criticalCuspSeries-∑ k∈Finset.range N,criticalTerm k‖≤(1/2:ℝ)^(N+1) := by
  have he := critical_terms_summable.sum_add_tsum_nat_add N
  have hdiff : criticalCuspSeries-∑ k∈Finset.range N,criticalTerm k =
      ∑' k : ℕ,criticalTerm (k+N) := by
    unfold criticalCuspSeries
    rw [← he,add_sub_cancel_left]
  have hsn : Summable (fun k => criticalWeight (k+N)) :=
    (summable_nat_add_iff N).mpr critical_weights_summable
  have hNorm : Summable (fun k => ‖criticalTerm (k+N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => critical_term_norm _) hsn
  rw [hdiff,← critical_weights_tail]
  exact (norm_tsum_le_tsum_norm hNorm).trans
    (Summable.tsum_le_tsum (fun k => critical_term_norm _) hNorm hsn)

private theorem critical_series_norm : ‖criticalCuspSeries‖≤1/2 := by
  simpa using critical_tail_bound 0

private def criticalTrunc (N : ℕ) : ℝ[X] :=
  ∑ k∈Finset.range N, Polynomial.C (criticalWeight k)*Polynomial.Chebyshev.T ℝ (criticalFrequency k:ℤ)

private theorem critical_trunc_map (N : ℕ) :
    (criticalTrunc N).toContinuousMapOn (Icc (-1:ℝ) 1)=∑ k∈Finset.range N,criticalTerm k := by
  ext x
  change (criticalTrunc N).eval x.val=_
  simp [criticalTrunc,criticalTerm,eval_finset_sum,eval_mul,eval_C,ContinuousMap.sum_apply]

private theorem critical_trunc_degree {N n : ℕ}
    (hn : ∀ k∈Finset.range N, criticalFrequency k≤n) : (criticalTrunc N).natDegree≤n := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [Polynomial.Chebyshev.natDegree_T,Int.natAbs_natCast]
  exact hn k hk

private theorem critical_rate_bound (n : ℕ) :
    best_error (-1) 1 n criticalCuspSeries≤3/(n+1:ℝ) := by
  obtain ⟨p,hp,hval,hbest⟩ := best_polynomial (-1) 1 n criticalCuspSeries
  rw [← hval]
  by_cases hn : n<5
  · have hzero : (0:ℝ[X]).toContinuousMapOn (Icc (-1:ℝ) 1)=0 := by ext x; simp
    calc
      _ ≤ ‖criticalCuspSeries-(0:ℝ[X]).toContinuousMapOn (Icc (-1:ℝ) 1)‖ := hbest 0 (by simp)
      _ ≤ 1/2 := by rw [hzero,sub_zero]; exact critical_series_norm
      _ ≤ _ := (le_div_iff₀ (by positivity)).mpr (by
        have hh : (n:ℝ)<5 := by exact_mod_cast hn
        linarith)
  · have hn5 : 5≤n := by omega
    have hnR : (5:ℝ)≤(n:ℝ) := by exact_mod_cast hn5
    obtain ⟨J,hJlo,hJhi⟩ := exists_nat_pow_near (show (1:ℝ)≤(n:ℝ)-1 by linarith) (by norm_num : 1<(2:ℝ))
    have hlo : 2^J≤n-1 := by exact_mod_cast (show ((2^J:ℕ):ℝ)≤((n-1:ℕ):ℝ) by
      push_cast [show 1≤n by omega]; exact hJlo)
    have hhi : n-1<2^(J+1) := by exact_mod_cast (show ((n-1:ℕ):ℝ)<((2^(J+1):ℕ):ℝ) by
      push_cast [show 1≤n by omega]; exact hJhi)
    have hJ2 : 2≤J := by
      by_contra h
      have he : J=0 ∨ J=1 := by omega
      rcases he with rfl|rfl <;> norm_num at hhi <;> omega
    let N := J-1
    have hdeg : (criticalTrunc N).natDegree≤n := by
      apply critical_trunc_degree
      intro k hk
      have hkJ : k+2≤J := by
        have hk' := Finset.mem_range.mp hk
        dsimp [N] at hk'
        omega
      have hpow : 2^(k+2)≤2^J := pow_le_pow_right₀ (by omega : 1≤(2:ℕ)) hkJ
      unfold criticalFrequency
      omega
    have hbound : (1/2:ℝ)^(N+1)≤3/(n+1:ℝ) := by
      have hN : N+1=J := by dsimp [N]; omega
      rw [hN,one_div,inv_pow]
      apply (le_div_iff₀ (show 0<(n:ℝ)+1 by positivity)).mpr
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ (show 0<(2:ℝ)^J by positivity)).mpr
      have hN' : n+1≤3*2^J := by
        rw [pow_succ] at hhi
        have hpow : 2≤2^J := by
          simpa using pow_le_pow_right₀ (by omega : 1≤(2:ℕ)) (show 1≤J by omega)
        omega
      exact_mod_cast hN'
    calc
      _ ≤ ‖criticalCuspSeries-(criticalTrunc N).toContinuousMapOn (Icc (-1:ℝ) 1)‖ := hbest _ hdeg
      _ ≤ (1/2:ℝ)^(N+1) := by rw [critical_trunc_map]; exact critical_tail_bound _
      _ ≤ _ := hbound


private theorem critical_term_angle (k : ℕ) (t : ℝ) :
    criticalTerm k (cosPoint t) = criticalWeight k * Real.cos ((criticalFrequency k:ℝ)*t) := by
  simp [criticalTerm,cosPoint,Polynomial.Chebyshev.T_real_cos]

private theorem critical_phase (k : ℕ) (δ : ℝ) :
    Real.cos ((criticalFrequency k:ℝ)*(Real.pi/2+δ)) =
      -Real.sin ((criticalFrequency k:ℝ)*δ) := by
  have hf : (criticalFrequency k:ℝ)=4*(2^k:ℝ)+1 := by
    unfold criticalFrequency
    push_cast
    rw [pow_add]
    norm_num
    ring
  rw [show (criticalFrequency k:ℝ)*(Real.pi/2+δ) =
    ((criticalFrequency k:ℝ)*δ+Real.pi/2)+((2^k:ℕ):ℝ)*(2*Real.pi) by
      push_cast
      rw [hf]
      ring,Real.cos_add_nat_mul_two_pi,Real.cos_add_pi_div_two]

private def criticalDelta (N : ℕ) : ℝ := 1/(2:ℝ)^(N+3)

private theorem critical_delta_pos (N : ℕ) : 0<criticalDelta N := by
  unfold criticalDelta
  positivity

private theorem critical_angle_zero : jacksonLift criticalCuspSeries (Real.pi/2)=0 := by
  change criticalCuspSeries (cosPoint (Real.pi/2))=0
  unfold criticalCuspSeries
  rw [← ContinuousMap.evalCLM_apply ℝ (cosPoint (Real.pi/2)),
    (ContinuousMap.evalCLM ℝ (cosPoint (Real.pi/2))).map_tsum critical_terms_summable]
  simp only [ContinuousMap.evalCLM_apply,critical_term_angle]
  have hz (k : ℕ) : Real.cos ((criticalFrequency k:ℝ)*(Real.pi/2))=0 := by
    simpa using critical_phase k 0
  simp [hz]

private theorem critical_term_lower {N k : ℕ} (hk : k<N) :
    criticalWeight k*Real.sin ((criticalFrequency k:ℝ)*criticalDelta N) ≥ criticalDelta N/2 := by
  let δ := criticalDelta N
  have hδ : 0<δ := critical_delta_pos N
  have hf : (0:ℝ)<(criticalFrequency k:ℝ) := by unfold criticalFrequency; positivity
  have hf2 : (criticalFrequency k:ℝ)≤(2:ℝ)^(N+1)+1 := by
    unfold criticalFrequency
    push_cast
    exact add_le_add_left (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (by omega : k+2≤N+1)) _
  have hpow : 1≤(2:ℝ)^(N+1) := one_le_pow₀ (by norm_num)
  have hf3 : (criticalFrequency k:ℝ)*δ≤1/2 := by
    dsimp [δ,criticalDelta]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^(N+3))).mpr
    rw [show N+3=N+1+2 by omega,pow_add]
    norm_num
    linarith
  have htheta : 0≤(criticalFrequency k:ℝ)*δ := (mul_pos hf hδ).le
  have hs := Real.mul_le_sin htheta (hf3.trans (by
    have hp := Real.pi_gt_three
    linarith))
  have hpi : (1/2:ℝ)≤2/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_lt_four]
  have hs' : (1/2:ℝ)*((criticalFrequency k:ℝ)*δ)≤
      Real.sin ((criticalFrequency k:ℝ)*δ) :=
    (mul_le_mul_of_nonneg_right hpi htheta).trans hs
  have hwf : 1≤criticalWeight k*(criticalFrequency k:ℝ) := by
    unfold criticalWeight criticalFrequency
    push_cast
    rw [mul_add,← mul_pow]
    norm_num
  calc
    _ ≥ criticalWeight k*((1/2:ℝ)*((criticalFrequency k:ℝ)*δ)) :=
      mul_le_mul_of_nonneg_left hs' (critical_weight_nonneg k)
    _ = (criticalWeight k*(criticalFrequency k:ℝ))*(δ/2) := by ring
    _ ≥ 1*(δ/2) := mul_le_mul_of_nonneg_right hwf (by positivity)
    _ = _ := one_mul _

private theorem critical_value_lower (N : ℕ) :
    ((N:ℝ)/2-4)*criticalDelta N ≤
      |jacksonLift criticalCuspSeries (Real.pi/2+criticalDelta N)-
        jacksonLift criticalCuspSeries (Real.pi/2)| := by
  let δ := criticalDelta N
  have htrunc : (∑ k∈Finset.range N, criticalTerm k (cosPoint (Real.pi/2+δ)))
        ≤ -((N:ℝ)*δ/2) := by
    calc
      _ ≤ ∑ _k∈Finset.range N, -(δ/2) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [critical_term_angle,critical_phase]
        linarith [critical_term_lower (Finset.mem_range.mp hk)]
      _ = _ := by simp; ring
  have htail := ContinuousMap.norm_coe_le_norm
    (criticalCuspSeries-∑ k∈Finset.range N,criticalTerm k) (cosPoint (Real.pi/2+δ))
  have habt : |jacksonLift criticalCuspSeries (Real.pi/2+δ)-
      ∑ k∈Finset.range N, criticalTerm k (cosPoint (Real.pi/2+δ))| ≤
        (1/2:ℝ)^(N+1) := by
    apply _root_.le_trans _ (critical_tail_bound N)
    rw [ContinuousMap.sub_apply,ContinuousMap.sum_apply,Real.norm_eq_abs] at htail
    exact htail
  have he : (1/2:ℝ)^(N+1)=4*δ := by
    dsimp [δ,criticalDelta]
    rw [one_div,inv_pow,show N+3=N+1+2 by omega,pow_add]
    norm_num
    field_simp
    rw [pow_add,pow_add]
    norm_num
    ring
  rw [he] at habt
  have hvalue := (abs_le.mp habt).2
  rw [critical_angle_zero,sub_zero]
  have hn := neg_le_abs (jacksonLift criticalCuspSeries (Real.pi/2+δ))
  change ((N:ℝ)/2-4)*δ≤_
  linarith

private theorem critical_delta_small {ε : ℝ} (hε : 0<ε) (K : ℕ)
    (hK : 1/ε<(2:ℝ)^K) {N : ℕ} (hKN : K≤N) : criticalDelta N<ε := by
  have hpow : (2:ℝ)^K≤(2:ℝ)^(N+3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht := (div_lt_iff₀ hε).mp (hK.trans_le hpow)
  unfold criticalDelta
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

/-- Math Workspace anchor: h-7d957ca9b06ce8b3 the actual lacunary Chebyshev series has critical
approximation rate, while arbitrary local Lipschitz bounds fail at both
the middle angle and the ordinary midpoint. -/
theorem critical_rate_non_lipschitz :
    (∀ n : ℕ,best_error (-1) 1 n criticalCuspSeries≤3/(n+1:ℝ)) ∧
    (∀ C ε : ℝ, 0≤C → 0<ε → ∃ δ : ℝ, 0<δ ∧ δ<ε ∧
      C*δ < |jacksonLift criticalCuspSeries (Real.pi/2+δ)-
        jacksonLift criticalCuspSeries (Real.pi/2)|) ∧
    (∀ C ε : ℝ, 0≤C → 0<ε → ∃ x : JacksonInterval,
      |x.val| < ε ∧ C*|x.val| < |criticalCuspSeries x-
        criticalCuspSeries ⟨0,by constructor <;> norm_num⟩|) := by
  refine ⟨critical_rate_bound,?_ ,?_⟩
  · intro C ε hC hε
    obtain ⟨M,hM⟩ := exists_nat_gt (2*(C+4))
    obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : 1<(2:ℝ))
    let N := max M K
    have hlarge : C<(N:ℝ)/2-4 := by
      have hm : (M:ℝ)≤(N:ℝ) := by exact_mod_cast Nat.le_max_left M K
      linarith
    have hδ := critical_delta_pos N
    refine ⟨criticalDelta N,hδ,critical_delta_small hε K hK (Nat.le_max_right M K),?_⟩
    exact (mul_lt_mul_of_pos_right hlarge hδ).trans_le (critical_value_lower N)
  · intro C ε hC hε
    obtain ⟨M,hM⟩ := exists_nat_gt (2*(C+4))
    obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : 1<(2:ℝ))
    let N := max M K
    let δ := criticalDelta N
    have hlarge : C<(N:ℝ)/2-4 := by
      have hm : (M:ℝ)≤(N:ℝ) := by exact_mod_cast Nat.le_max_left M K
      linarith
    have hδ := critical_delta_pos N
    have hsmall := critical_delta_small hε K hK (Nat.le_max_right M K)
    have hcos := Real.lipschitzWith_cos.dist_le_mul (Real.pi/2+δ) (Real.pi/2)
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,Real.cos_pi_div_two,sub_zero,
      add_sub_cancel_left] at hcos
    rw [abs_of_pos (show 0<δ from hδ)] at hcos
    have hz : cosPoint (Real.pi/2)=⟨0,by constructor <;> norm_num⟩ :=
      Subtype.ext Real.cos_pi_div_two
    refine ⟨cosPoint (Real.pi/2+δ),hcos.trans_lt hsmall,?_⟩
    calc
      _ ≤ C*δ := mul_le_mul_of_nonneg_left hcos hC
      _ < ((N:ℝ)/2-4)*δ := mul_lt_mul_of_pos_right hlarge hδ
      _ ≤ _ := by
        have hh := critical_value_lower N
        change ((N:ℝ)/2-4)*δ≤|criticalCuspSeries (cosPoint (Real.pi/2+δ))-
          criticalCuspSeries (cosPoint (Real.pi/2))| at hh
        rwa [hz] at hh

end
end MathLibrary.ApproximationTheory

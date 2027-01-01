import MathLibrary.ApproximationTheory.IndependentNoiseVarianceLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.ApproximationTheory.IndependentNoiseParseval
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.IndependentNoiseVarianceLimit
open MeasureTheory Filter Function Set ContinuousMap
open scoped BigOperators Classical Topology InnerProductSpace ComplexConjugate ENNReal
noncomputable section

def rationalC (d : ℕ) (z : ℂ) : ℂ := (1-z)^(d-1)/(1-z/2)^d

/-- Math Workspace anchor: h-64011380a24de42b -/
theorem generating_series_eval {d : ℕ} (hd : 0<d) {z : ℂ} (hz : ‖z‖<2) :
    Summable (fun t : ℕ=>‖(kCoeff d t:ℂ)*z^t‖) ∧
    HasSum (fun t : ℕ=>(kCoeff d t:ℂ)*z^t) (rationalC d z) := by
  let k := d-1
  have hk : k+1=d := by omega
  let u : ℕ→ℂ := fun i=> (-1:ℂ)^i*(k.choose i:ℂ)*z^i
  let v : ℕ→ℂ := fun i=> ((i+k).choose k:ℂ)*(z/2)^i
  have hu0 : ∀ i ∉ Finset.range (k+1), u i=0 := by
    intro i hi
    have hh : k < i := by simp only [Finset.mem_range] at hi; omega
    simp [u,Nat.choose_eq_zero_of_lt hh]
  have hu : Summable (fun i=>‖u i‖) := by
    apply summable_of_ne_finset_zero (s:=Finset.range (k+1))
    intro i hi
    rw [hu0 i hi,norm_zero]
  have huval : (∑' i,u i)=(1-z)^k := by
    rw [tsum_eq_sum hu0,sub_eq_add_neg,add_comm (1:ℂ) (-z),add_pow]
    apply Finset.sum_congr rfl
    intro i hi
    unfold u
    rw [neg_pow z i]
    simp only [one_pow,mul_one]
    ring
  have hzh : ‖z/2‖<1 := by rw [norm_div]; norm_num; linarith
  have hvH : HasSum v (1/(1-z/2)^d) := by
    rw [←hk]
    exact hasSum_choose_mul_geometric_of_norm_lt_one k hzh
  have hv : Summable (fun i=>‖v i‖) := by
    have HH := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) k
      (r:=‖z/2‖) (by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hzh)).summable
    apply HH.congr
    intro i
    simp [v,norm_pow]
  have hc : ∀ t : ℕ,(∑ i∈Finset.range (t+1),u i*v (t-i))=(kCoeff d t:ℂ)*z^t := by
    intro t
    rw [m_finite_full hd]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i≤t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have htk : t-i+d-1=t-i+k := by omega
    simp only [u,v,mTerm,htk,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
      Complex.ofReal_one,Complex.ofReal_natCast,Complex.ofReal_div]
    change (-1:ℂ)^i*(k.choose i:ℂ)*z^i*(((t-i+k).choose k:ℂ)*(z/2)^(t-i)) =
      (-1:ℂ)^i*(k.choose i:ℂ)*((t-i+k).choose k:ℂ)*(1/2:ℂ)^(t-i)*z^t
    rw [show (z/2:ℂ)=(1/2:ℂ)*z by ring,mul_pow]
    calc
      _=(-1:ℂ)^i*(k.choose i:ℂ)*((t-i+k).choose k:ℂ)*(1/2:ℂ)^(t-i)*(z^i*z^(t-i)) := by ring
      _=_ := by rw [←pow_add,Nat.add_sub_of_le hle]
  have habs := summable_norm_sum_mul_range_of_summable_norm hu hv
  have hsum := hasSum_sum_range_mul_of_summable_norm hu hv
  rw [huval,hvH.tsum_eq] at hsum
  exact ⟨habs.congr (fun t=>congrArg norm (hc t)),by
    simpa [rationalC,k,div_eq_mul_inv] using hsum.congr_fun (fun t=>(hc t).symm)⟩

abbrev AngleCircle := AddCircle (2*Real.pi)
local instance : Fact (0<(2*Real.pi:ℝ)) := ⟨by positivity⟩

def rad : ℝ := Real.sqrt 2

theorem rad_sq : rad^2=2 := Real.sq_sqrt (by norm_num)
theorem rad_pos : 0<rad := Real.sqrt_pos.2 (by norm_num)
theorem rad_lt_two : rad<2 := by nlinarith [rad_sq,rad_pos]

def unitAt (x : AngleCircle) : ℂ := fourier 1 x

theorem unit_norm (x : AngleCircle) : ‖unitAt x‖=1 := by
  change ‖(AddCircle.toCircle (1 • x):ℂ)‖=1
  exact Circle.norm_coe _

theorem fourier_power (x : AngleCircle) (n : ℕ) : fourier (n:ℤ) x=unitAt x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ,unitAt]

def scaledCoeff (d n : ℕ) : ℂ := (kCoeff d n:ℂ)*(rad:ℂ)^n
def geomCoeff (n : ℕ) : ℂ := ((rad:ℂ)/2)^n

def circleSeries (c : ℕ→ℂ) : C(AngleCircle,ℂ) := ∑' n:ℕ,c n • fourier (n:ℤ)

theorem circle_series_absolute {c : ℕ→ℂ} (h : Summable (fun n=>‖c n‖)) :
    Summable (fun n : ℕ=>‖(c n • fourier (n:ℤ):C(AngleCircle,ℂ))‖) := by
  simpa only [norm_smul,fourier_norm,mul_one] using h

theorem circle_series_pointwise {c : ℕ→ℂ} (h : Summable (fun n=>‖c n‖)) (x : AngleCircle) :
    HasSum (fun n=>c n*unitAt x^n) (circleSeries c x) := by
  have hs := (circle_series_absolute h).of_norm.hasSum
  have H := (ContinuousMap.evalCLM ℂ x).hasSum hs
  change HasSum (fun n=> c n * fourier (n:ℤ) x) (circleSeries c x) at H
  simpa only [fourier_power] using H

theorem parseval_circle_series {c : ℕ→ℂ} (ha : Summable (fun n=>‖c n‖))
    (hs : Summable (fun n=>‖c n‖^2)) :
    ∫ x : AngleCircle,‖circleSeries c x‖^2 ∂AddCircle.haarAddCircle = ∑' n:ℕ,‖c n‖^2 := by
  let V : ℕ→Lp ℂ 2 (@AddCircle.haarAddCircle (2*Real.pi) _) := fun n=>fourierLp 2 (n:ℤ)
  let F : Lp ℂ 2 (@AddCircle.haarAddCircle (2*Real.pi) _) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (circleSeries c)
  have hV : Orthonormal ℂ V :=
    orthonormal_fourier.comp (fun n:ℕ=>(n:ℤ)) Int.ofNat_injective
  have hsum : HasSum (fun n=>c n • V n) F := by
    have H := (ContinuousMap.toLp (E:=ℂ) 2 (@AddCircle.haarAddCircle (2*Real.pi) _) ℂ).hasSum
      (circle_series_absolute ha).of_norm.hasSum
    simpa only [map_smul] using H
  have hfinite : ∀ N : ℕ, ‖∑ n∈Finset.range N,c n • V n‖^2=∑ n∈Finset.range N,‖c n‖^2 := by
    intro N
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),hV.inner_sum]
    simp_rw [←Complex.normSq_eq_conj_mul_self]
    change Complex.re (∑ n∈Finset.range N,(Complex.normSq (c n):ℂ)) = _
    rw [←Complex.ofReal_sum,Complex.ofReal_re]
    simp only [Complex.normSq_eq_norm_sq]
  have hlim := hsum.tendsto_sum_nat.norm.pow 2
  have hlim' : Tendsto (fun N : ℕ=>∑ n∈Finset.range N,‖c n‖^2) atTop (𝓝 (‖F‖^2)) :=
    hlim.congr' (Eventually.of_forall hfinite)
  have hnorm : ‖F‖^2=∑' n:ℕ,‖c n‖^2 := tendsto_nhds_unique hlim' hs.hasSum.tendsto_sum_nat
  have hinner := congr_arg RCLike.re (MeasureTheory.L2.inner_def (𝕜:=ℂ) F F)
  rw [← integral_re] at hinner
  · simp only [← norm_sq_eq_re_inner] at hinner
    rw [←hnorm,hinner]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=2) AddCircle.haarAddCircle (circleSeries c)] with x hx
    change F x=circleSeries c x at hx
    rw [hx]
  · exact MeasureTheory.L2.integrable_inner F F

theorem scaled_coeff_abs {d : ℕ} (hd : 0<d) :
    Summable (fun n=>‖scaledCoeff d n‖) := by
  exact (generating_series_eval hd (z:=(rad:ℂ)) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rad_pos] using rad_lt_two)).1

theorem scaled_coeff_square (d n : ℕ) : ‖scaledCoeff d n‖^2=ySquare d n := by
  rw [scaledCoeff,Complex.norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos rad_pos,mul_pow,sq_abs,←pow_mul, Nat.mul_comm n 2,pow_mul,rad_sq,ySquare]
  ring

theorem geom_radius_norm : ‖((rad:ℂ)/2)‖=rad/2 := by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rad_pos]
  norm_num

theorem geom_abs : Summable (fun n=>‖geomCoeff n‖) := by
  apply summable_norm_geometric_of_norm_lt_one
  rw [geom_radius_norm]
  linarith [rad_lt_two]

theorem geom_square (n : ℕ) : ‖geomCoeff n‖^2=(1/2:ℝ)^n := by
  rw [geomCoeff,norm_pow,geom_radius_norm,←pow_mul,Nat.mul_comm n 2,pow_mul,div_pow,rad_sq]
  norm_num

theorem analytic_circle_C {d : ℕ} (hd : 0<d) (x : AngleCircle) :
    circleSeries (scaledCoeff d) x=rationalC d ((rad:ℂ)*unitAt x) := by
  have h : ‖(rad:ℂ)*unitAt x‖<2 := by
    rw [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rad_pos,unit_norm,mul_one]
    exact rad_lt_two
  have H:= (generating_series_eval hd h).2
  have P:=circle_series_pointwise (scaled_coeff_abs hd) x
  have H' : HasSum (fun n=>scaledCoeff d n*unitAt x^n) (rationalC d ((rad:ℂ)*unitAt x)) := by
    apply H.congr_fun
    intro n
    rw [scaledCoeff,mul_pow]
    ring
  exact P.unique H'

theorem geom_circle_eval (x : AngleCircle) :
    circleSeries geomCoeff x=(1-(rad:ℂ)*unitAt x/2)⁻¹ := by
  have h : ‖(rad:ℂ)*unitAt x/2‖<1 := by
    rw [norm_div,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rad_pos,unit_norm,mul_one]
    norm_num
    linarith [rad_lt_two]
  have H:=hasSum_geometric_of_norm_lt_one h
  have P:=circle_series_pointwise geom_abs x
  have H' : HasSum (fun n=>geomCoeff n*unitAt x^n) ((1-(rad:ℂ)*unitAt x/2)⁻¹) := by
    apply H.congr_fun
    intro n
    rw [geomCoeff,←mul_pow]
    congr 1
    ring
  exact P.unique H'

theorem boundary_modulus_identity (x : AngleCircle) :
    ‖1-(rad:ℂ)*unitAt x‖^2=2*‖1-(rad:ℂ)*unitAt x/2‖^2 := by
  have hunit : Complex.normSq (unitAt x)=1 := by rw [Complex.normSq_eq_norm_sq,unit_norm];norm_num
  have haux (a : ℝ) : Complex.normSq (1-(a:ℂ)*unitAt x) =
      1+a^2-2*a*(unitAt x).re := by
    rw [Complex.normSq_sub,Complex.normSq_one,Complex.normSq_mul,Complex.normSq_ofReal,hunit,mul_one,one_mul]
    simp only [Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have heq : (rad:ℂ)*unitAt x/2=((rad/2:ℝ):ℂ)*unitAt x := by push_cast;ring
  rw [Complex.sq_norm,Complex.sq_norm,heq,haux,haux]
  nlinarith [rad_sq]

theorem boundary_den_ne (x : AngleCircle) : 1-(rad:ℂ)*unitAt x/2≠0 := by
  have H : ‖(rad:ℂ)*unitAt x/2‖<1 := by
    rw [norm_div,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rad_pos,unit_norm,mul_one]
    norm_num
    linarith [rad_lt_two]
  intro he
  have h : (rad:ℂ)*unitAt x/2=1 := by linear_combination -he
  rw [h,norm_one] at H
  exact (lt_irrefl _ H)

theorem rational_modulus {d : ℕ} (hd : 0<d) (x : AngleCircle) :
    ‖circleSeries (scaledCoeff d) x‖^2=(2:ℝ)^(d-1)*‖circleSeries geomCoeff x‖^2 := by
  rw [analytic_circle_C hd,geom_circle_eval,rationalC]
  let den := ‖1-(rad:ℂ)*unitAt x/2‖^2
  have hn : den≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (boundary_den_ne x))
  calc
    _ = (‖1-(rad:ℂ)*unitAt x‖^2)^(d-1)/den^d := by
      rw [norm_div,norm_pow,norm_pow,div_pow,←pow_mul,←pow_mul,Nat.mul_comm (d-1) 2,Nat.mul_comm d 2,pow_mul,pow_mul]
    _ = (2:ℝ)^(d-1)*den⁻¹ := by
      rw [boundary_modulus_identity,mul_pow]
      change (2:ℝ)^(d-1)*den^(d-1)/den^d=(2:ℝ)^(d-1)*den⁻¹
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
      simp only [Nat.succ_sub_one,pow_succ]
      field_simp [hn]
    _ = _ := by rw [norm_inv,inv_pow]

theorem J_parseval {d : ℕ} (hd : 0<d) :
    yJ d = ∫ x : AngleCircle,‖circleSeries (scaledCoeff d) x‖^2 ∂AddCircle.haarAddCircle := by
  have hsq : Summable (fun n=>‖scaledCoeff d n‖^2) := by
    simpa only [scaled_coeff_square] using y_square_summable hd
  rw [parseval_circle_series (scaled_coeff_abs hd) hsq,yJ]
  simp only [scaled_coeff_square]

theorem geom_parseval :
    (∫ x : AngleCircle,‖circleSeries geomCoeff x‖^2 ∂AddCircle.haarAddCircle)=2 := by
  have hgeo := hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have hs : Summable (fun n=>‖geomCoeff n‖^2) := by
    simpa only [geom_square] using hgeo.summable
  rw [parseval_circle_series geom_abs hs]
  simp only [geom_square]
  convert hgeo.tsum_eq using 1; norm_num

/-- Math Workspace anchor: h-64011380a24de42b -/
theorem J_exact {d : ℕ} (hd : 0<d) : yJ d = (2:ℝ)^d := by
  rw [J_parseval hd]
  simp_rw [rational_modulus hd]
  rw [integral_const_mul,geom_parseval,←pow_succ]
  congr 1
  omega

theorem unitAt_coe (θ : ℝ) : unitAt (θ:AngleCircle)=Complex.exp (Complex.I*θ) := by
  rw [unitAt,fourier_coe_apply]
  congr 1
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hπ]

/-- Math Workspace anchor: h-64011380a24de42b -/
theorem J_angle_integral {d : ℕ} (hd : 0<d) :
    yJ d = (1/(2*Real.pi))*∫ θ in (0:ℝ)..2*Real.pi,
      ‖rationalC d ((rad:ℂ)*Complex.exp (Complex.I*θ))‖^2 := by
  have H := J_parseval hd
  rw [AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*Real.pi) 0] at H
  simpa only [zero_add,smul_eq_mul,one_div,analytic_circle_C hd,unitAt_coe] using H

/-- Math Workspace anchor: h-64011380a24de42b -/
theorem geom_angle_integral :
    (1/(2*Real.pi))*∫ θ in (0:ℝ)..2*Real.pi,
      ‖(1-(rad:ℂ)*Complex.exp (Complex.I*θ)/2)⁻¹‖^2=2 := by
  have H := geom_parseval
  rw [AddCircle.integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*Real.pi) 0] at H
  simpa only [zero_add,smul_eq_mul,one_div,geom_circle_eval,unitAt_coe] using H

end
end MathLibrary.ApproximationTheory.IndependentNoiseParseval

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set
noncomputable section

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
def exponentialQuadraticPerturbation (n : ℕ) (z : ℂ) : ℂ :=
  z^2-1/4+Complex.exp z/(n:ℂ)

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
def exponentialQuadraticThreshold : ℝ := max (16*Real.exp (3/4)/3) (4*Real.exp 1/3)

private theorem threshold_pos {n : ℕ} (hn : exponentialQuadraticThreshold<(n:ℝ)) :
    0<(n:ℝ) := by
  have h := (le_max_left (16*Real.exp (3/4)/3) (4*Real.exp 1/3)).trans_lt hn
  exact lt_trans (by positivity) h

private theorem small_exp_ratio {n : ℕ} (hn : exponentialQuadraticThreshold<(n:ℝ)) :
    Real.exp (3/4)/(n:ℝ)<3/16 := by
  have h := (le_max_left (16*Real.exp (3/4)/3) (4*Real.exp 1/3)).trans_lt hn
  exact (div_lt_iff₀ (threshold_pos hn)).mpr (by linarith)

private theorem unit_exp_ratio {n : ℕ} (hn : exponentialQuadraticThreshold<(n:ℝ)) :
    Real.exp 1/(n:ℝ)<1/4 := by
  have he : Real.exp (1/4)≤4/3 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x:=1/4) (by norm_num) (by norm_num)
    norm_num at h ⊢; exact h
  have h := small_exp_ratio hn
  have he1 : Real.exp 1=Real.exp (1/4)*Real.exp (3/4) := by rw [← Real.exp_add]; norm_num
  rw [he1,mul_div_assoc]
  calc
    Real.exp (1/4)*(Real.exp (3/4)/(n:ℝ)) ≤ (4/3)*(Real.exp (3/4)/(n:ℝ)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ < 1/4 := by linarith

private theorem exp_norm_bound {n : ℕ} {z : ℂ} {R : ℝ}
    (hn : exponentialQuadraticThreshold<(n:ℝ)) (hz : ‖z‖≤R) :
    ‖Complex.exp z/(n:ℂ)‖≤Real.exp R/(n:ℝ) := by
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.mpr hz))
    (threshold_pos hn).le

private theorem center_norm {c : ℂ} (hc : c=1/2 ∨ c= -(1/2)) : ‖c‖=1/2 := by
  rcases hc with rfl|rfl <;> norm_num [norm_div]

private theorem small_disk_geometry {z c : ℂ} (hc : c=1/2 ∨ c= -(1/2))
    (hz : z∈closedBall c (1/4)) : ‖z‖≤3/4 ∧ 1/4≤‖z‖ ∧ 3/4≤‖z+c‖ := by
  have hzc : ‖z-c‖≤1/4 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
  have hcn := center_norm hc
  have h1 := norm_sub_norm_le z c
  have h2 := norm_sub_norm_le c z
  rw [norm_sub_rev] at h2
  have h2c : ‖2*c‖=1 := by rw [norm_mul,hcn]; norm_num
  have h3 : ‖2*c‖≤‖z+c‖+‖z-c‖ := by
    calc
      ‖2*c‖=‖(z+c)-(z-c)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [h2c] at h3
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem factor_eq {z c : ℂ} (hc : c=1/2 ∨ c= -(1/2)) :
    z^2-1/4=(z-c)*(z+c) := by
  rcases hc with rfl|rfl <;> ring

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
theorem exponential_quadratic_perturbation_entire (n : ℕ) :
    Differentiable ℂ (exponentialQuadraticPerturbation n) := by
  unfold exponentialQuadraticPerturbation
  fun_prop

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
theorem exponential_quadratic_perturbation_deriv (n : ℕ) (z : ℂ) :
    deriv (exponentialQuadraticPerturbation n) z = 2*z+Complex.exp z/(n:ℂ) := by
  unfold exponentialQuadraticPerturbation
  have h := (((hasDerivAt_id z).pow 2).sub_const (1/4:ℂ)).add ((Complex.hasDerivAt_exp z).div_const (n:ℂ))
  convert h.deriv using 1
  simp [id_eq]

private def realPert (n : ℕ) (x : ℝ) := x^2-1/4+Real.exp x/(n:ℝ)

private theorem realPert_coe (n : ℕ) (x : ℝ) :
    exponentialQuadraticPerturbation n (x:ℂ)=(realPert n x:ℂ) := by
  simp [exponentialQuadraticPerturbation,realPert,Complex.ofReal_exp]

private theorem realPert_quarter_neg {n : ℕ} (hn : exponentialQuadraticThreshold<(n:ℝ))
    {x : ℝ} (hx : x=1/4 ∨ x= -(1/4)) : realPert n x<0 := by
  have hle : Real.exp x/(n:ℝ)≤Real.exp (3/4)/(n:ℝ) :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by rcases hx with rfl|rfl <;> norm_num))
      (threshold_pos hn).le
  have h := small_exp_ratio hn
  rcases hx with rfl|rfl <;> unfold realPert <;> nlinarith

private theorem realPert_half_pos {n : ℕ} (hn : exponentialQuadraticThreshold<(n:ℝ))
    {x : ℝ} (hx : x=1/2 ∨ x= -(1/2)) : 0<realPert n x := by
  have hp : 0<Real.exp x/(n:ℝ) := div_pos (Real.exp_pos x) (threshold_pos hn)
  rcases hx with rfl|rfl <;> unfold realPert <;> nlinarith

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
theorem exponential_quadratic_perturbation_exists (n : ℕ)
    (hn : exponentialQuadraticThreshold<(n:ℝ)) :
    ∃ zp zm : ℂ, zp∈ball (1/2:ℂ) (1/4) ∧ zm∈ball (-(1/2):ℂ) (1/4) ∧
      exponentialQuadraticPerturbation n zp=0 ∧ exponentialQuadraticPerturbation n zm=0 := by
  have hh : Continuous (realPert n) := by unfold realPert; fun_prop
  have hp1 := realPert_quarter_neg hn (x:=1/4) (Or.inl rfl)
  have hp2 := realPert_half_pos hn (x:=1/2) (Or.inl rfl)
  have hm1 := realPert_half_pos hn (x:= -(1/2)) (Or.inr rfl)
  have hm2 := realPert_quarter_neg hn (x:= -(1/4)) (Or.inr rfl)
  obtain ⟨p,hp,hp0⟩ := intermediate_value_Icc (show (1/4:ℝ)≤1/2 by norm_num)
    hh.continuousOn (show (0:ℝ)∈Icc (realPert n (1/4)) (realPert n (1/2)) from ⟨hp1.le,hp2.le⟩)
  obtain ⟨q,hq,hq0⟩ := intermediate_value_Icc' (show (-(1/2):ℝ)≤ -(1/4) by norm_num)
    hh.continuousOn (show (0:ℝ)∈Icc (realPert n (-(1/4))) (realPert n (-(1/2))) from ⟨hm2.le,hm1.le⟩)
  have hp' : 1/4<p := by
    refine lt_of_le_of_ne hp.1 ?_; intro h; rw [← h] at hp0; linarith
  have hq' : q< -(1/4) := by
    refine lt_of_le_of_ne hq.2 ?_; intro h; rw [h] at hq0; linarith
  refine ⟨p,q,?_,?_,by rw [realPert_coe,hp0,ofReal_zero],by rw [realPert_coe,hq0,ofReal_zero]⟩
  · apply mem_ball.mpr
    rw [dist_eq_norm,← ofReal_one,← ofReal_ofNat,← ofReal_div,← ofReal_sub,norm_real,Real.norm_eq_abs]
    rw [abs_lt]; constructor <;> linarith [hp.2]
  · apply mem_ball.mpr
    rw [dist_eq_norm,← ofReal_one,← ofReal_ofNat,← ofReal_div,← ofReal_neg,← ofReal_sub,norm_real,Real.norm_eq_abs]
    rw [abs_lt]; constructor <;> linarith [hq.1]

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
theorem exponential_quadratic_perturbation_injOn_small_disk {n : ℕ} {c : ℂ}
    (hn : exponentialQuadraticThreshold<(n:ℝ)) (hc : c=1/2 ∨ c= -(1/2)) :
    InjOn (exponentialQuadraticPerturbation n) (closedBall c (1/4)) := by
  intro z hz w hw hEq
  have hzd : ‖z-c‖≤1/4 := by simpa [dist_eq_norm] using mem_closedBall.mp hz
  have hwd : ‖w-c‖≤1/4 := by simpa [dist_eq_norm] using mem_closedBall.mp hw
  have h2c : ‖2*c‖=1 := by rw [norm_mul,center_norm hc]; norm_num
  have hsum : 1/2≤‖z+w‖ := by
    have htri : ‖2*c‖≤‖z+w‖+‖z-c‖+‖w-c‖ := by
      calc
        ‖2*c‖=‖z+w-(z-c)-(w-c)‖ := by congr 1; ring
        _ ≤ ‖z+w-(z-c)‖+‖w-c‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add_left (norm_sub_le _ _) _
    rw [h2c] at htri; linarith
  have hdb : ∀ x∈closedBall c (1/4), ‖deriv Complex.exp x‖≤Real.exp (3/4) := by
    intro x hx
    rw [Complex.deriv_exp]
    exact (Complex.norm_exp_le_exp_norm x).trans (Real.exp_le_exp.mpr (small_disk_geometry hc hx).1)
  have hD := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=Complex.exp) (C:=Real.exp (3/4)) (fun x _=>Complex.differentiable_exp x)
    hdb (convex_closedBall c (1/4)) hw hz
  have he : (z-w)*(z+w)=Complex.exp w/(n:ℂ)-Complex.exp z/(n:ℂ) := by
    unfold exponentialQuadraticPerturbation at hEq
    linear_combination hEq
  have hbound : ‖(z-w)*(z+w)‖≤(Real.exp (3/4)/(n:ℝ))*‖z-w‖ := by
    rw [he,← sub_div,norm_div,norm_sub_rev,Complex.norm_natCast]
    calc
      ‖Complex.exp z-Complex.exp w‖/(n:ℝ) ≤ (Real.exp (3/4)*‖z-w‖)/(n:ℝ) :=
        div_le_div_of_nonneg_right hD (threshold_pos hn).le
      _ = _ := by ring
  rw [norm_mul] at hbound
  by_contra hne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h : ‖z+w‖≤Real.exp (3/4)/(n:ℝ) := by
    by_contra hnle
    have hgt := mul_lt_mul_of_pos_left (lt_of_not_ge hnle) hp
    exact (not_lt_of_ge hbound) (by simpa [mul_comm] using hgt)
  linarith [small_exp_ratio hn]

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
theorem exponential_quadratic_perturbation_simple {n : ℕ} {z c : ℂ}
    (hn : exponentialQuadraticThreshold<(n:ℝ)) (hc : c=1/2 ∨ c= -(1/2))
    (hz : z∈closedBall c (1/4)) (hzero : exponentialQuadraticPerturbation n z=0) :
    analyticOrderAt (exponentialQuadraticPerturbation n) z=1 := by
  have hgeom := small_disk_geometry hc hz
  have hd : deriv (exponentialQuadraticPerturbation n) z≠0 := by
    rw [exponential_quadratic_perturbation_deriv]
    intro he
    have heq : 2*z= -(Complex.exp z/(n:ℂ)) := eq_neg_of_add_eq_zero_left he
    have hh := congrArg norm heq
    rw [norm_mul,norm_neg] at hh
    norm_num at hh
    have hbound := exp_norm_bound hn hgeom.1
    rw [norm_div,Complex.norm_natCast] at hbound
    linarith [hgeom.2.1,small_exp_ratio hn]
  exact ((exponential_quadratic_perturbation_entire n).analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hd

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
theorem exponential_quadratic_perturbation_error {n : ℕ} {z c : ℂ}
    (hn : exponentialQuadraticThreshold<(n:ℝ)) (hc : c=1/2 ∨ c= -(1/2))
    (hz : z∈closedBall c (1/4)) (hzero : exponentialQuadraticPerturbation n z=0) :
    ‖z-c‖≤4*Real.exp (3/4)/(3*(n:ℝ)) := by
  have hgeom := small_disk_geometry hc hz
  have he : (z-c)*(z+c)= -(Complex.exp z/(n:ℂ)) := by
    rw [← factor_eq hc]
    unfold exponentialQuadraticPerturbation at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hh := congrArg norm he
  rw [norm_mul,norm_neg] at hh
  have hle : ‖z-c‖*(3/4)≤Real.exp (3/4)/(n:ℝ) :=
    (mul_le_mul_of_nonneg_left hgeom.2.2 (norm_nonneg _)).trans (hh.trans_le (exp_norm_bound hn hgeom.1))
  calc
    ‖z-c‖ ≤ (Real.exp (3/4)/(n:ℝ))/(3/4) := (le_div_iff₀ (by norm_num)).mpr hle
    _ = _ := by ring

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
theorem exponential_quadratic_perturbation_no_other {n : ℕ} {z : ℂ}
    (hn : exponentialQuadraticThreshold<(n:ℝ)) (hz : z∈ball (0:ℂ) 1)
    (hp : z∉ball (1/2:ℂ) (1/4)) (hm : z∉ball (-(1/2):ℂ) (1/4)) :
    exponentialQuadraticPerturbation n z≠0 := by
  intro hzero
  have hEq : z^2-1/4= -(Complex.exp z/(n:ℂ)) := by
    unfold exponentialQuadraticPerturbation at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hnorm := congrArg norm hEq
  rw [norm_neg] at hnorm
  by_cases hsmall : ‖z‖≤3/4
  · have hp' : 1/4≤‖z-1/2‖ := by
      simpa [mem_ball,dist_eq_norm,not_lt] using hp
    have hm' : 1/4≤‖z+1/2‖ := by
      simpa [mem_ball,dist_eq_norm,not_lt,sub_neg_eq_add] using hm
    have hs : 1≤‖z+1/2‖+‖z-1/2‖ := by
      calc
        1=‖(z+1/2)-(z-1/2)‖ := by rw [show (z+1/2)-(z-1/2)=1 by ring,norm_one]
        _ ≤ _ := norm_sub_le _ _
    have hprod : 3/16≤‖z-1/2‖*‖z+1/2‖ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hm')]
    rw [factor_eq (c:=1/2) (Or.inl rfl),norm_mul] at hnorm
    linarith [exp_norm_bound hn hsmall,small_exp_ratio hn]
  · have hlarge : 3/4<‖z‖ := lt_of_not_ge hsmall
    have hh := norm_sub_norm_le (z^2) (1/4:ℂ)
    rw [norm_pow] at hh
    norm_num [norm_div] at hh
    have ht : 5/16<‖z^2-1/4‖ := by nlinarith
    have hunit : ‖z‖≤1 := (mem_ball_zero_iff.mp hz).le
    linarith [exp_norm_bound hn hunit,unit_exp_ratio hn]

/-- Math Workspace anchor: h-82b08d5c7107ae9c -/
theorem exponential_quadratic_perturbation_exact_two_zeros (n : ℕ)
    (hn : exponentialQuadraticThreshold<(n:ℝ)) :
    ∃ zp zm : ℂ, zp∈ball (1/2:ℂ) (1/4) ∧ zm∈ball (-(1/2):ℂ) (1/4) ∧
      zp∈ball (0:ℂ) 1 ∧ zm∈ball (0:ℂ) 1 ∧ zp≠zm ∧
      exponentialQuadraticPerturbation n zp=0 ∧ exponentialQuadraticPerturbation n zm=0 ∧
      analyticOrderAt (exponentialQuadraticPerturbation n) zp=1 ∧
      analyticOrderAt (exponentialQuadraticPerturbation n) zm=1 ∧
      ‖zp-1/2‖≤4*Real.exp (3/4)/(3*(n:ℝ)) ∧
      ‖zm+1/2‖≤4*Real.exp (3/4)/(3*(n:ℝ)) ∧
      ∀ z∈ball (0:ℂ) 1, exponentialQuadraticPerturbation n z=0 ↔ z=zp ∨ z=zm := by
  obtain ⟨p,q,hp,hq,hp0,hq0⟩ := exponential_quadratic_perturbation_exists n hn
  have hp' := ball_subset_closedBall hp
  have hq' := ball_subset_closedBall hq
  have hpc : (1/2:ℂ)=1/2 ∨ (1/2:ℂ)= -(1/2) := Or.inl rfl
  have hqc : (-(1/2):ℂ)=1/2 ∨ (-(1/2):ℂ)= -(1/2) := Or.inr rfl
  have hpU : p∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith [(small_disk_geometry hpc hp').1])
  have hqU : q∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith [(small_disk_geometry hqc hq').1])
  have hpq : p≠q := by
    intro he; subst q
    have ha : ‖p-(1/2:ℂ)‖<1/4 := by simpa [dist_eq_norm] using mem_ball.mp hp
    have hb : ‖p+(1/2:ℂ)‖<1/4 := by simpa [dist_eq_norm,sub_neg_eq_add] using mem_ball.mp hq
    linarith [(small_disk_geometry hpc hp').2.2]
  refine ⟨p,q,hp,hq,hpU,hqU,hpq,hp0,hq0,
    exponential_quadratic_perturbation_simple hn hpc hp' hp0,
    exponential_quadratic_perturbation_simple hn hqc hq' hq0,
    exponential_quadratic_perturbation_error hn hpc hp' hp0,
    by simpa [sub_neg_eq_add] using exponential_quadratic_perturbation_error hn hqc hq' hq0,?_⟩
  intro z hz
  constructor
  · intro hz0
    by_cases hzp : z∈ball (1/2:ℂ) (1/4)
    · exact Or.inl (exponential_quadratic_perturbation_injOn_small_disk hn hpc
        (ball_subset_closedBall hzp) hp' (hz0.trans hp0.symm))
    by_cases hzm : z∈ball (-(1/2):ℂ) (1/4)
    · exact Or.inr (exponential_quadratic_perturbation_injOn_small_disk hn hqc
        (ball_subset_closedBall hzm) hq' (hz0.trans hq0.symm))
    exact False.elim ((exponential_quadratic_perturbation_no_other hn hz hzp hzm) hz0)
  · rintro (rfl|rfl) <;> assumption
end
end MathLibrary.ComplexAnalysis

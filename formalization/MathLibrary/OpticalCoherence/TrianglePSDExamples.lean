import MathLibrary.OpticalCoherence.TrianglePSD
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Matrix Complex Set MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
def triangleThreshold (x y z:ℝ) : ℝ := (x^2+y^2+z^2-1)/(2*x*y*z)

/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_argument_bound (a b c:ℂ) (ha:0<‖a‖) (hb:0<‖b‖) (hc:0<‖c‖)
    (ha1:‖a‖≤1) (hb1:‖b‖≤1) :
    (triangleMatrix a b c).PosSemidef ↔
      triangleThreshold ‖a‖ ‖b‖ ‖c‖ ≤ Real.cos ((a*b*conj c).arg) := by
  rw [triangle_psd_iff_nonnegative_det a b c ha1 hb1,triangle_det_formula,Complex.nonneg_iff]
  simp only [Complex.ofReal_re,Complex.ofReal_im,and_true]
  simp only [Complex.normSq_eq_norm_sq,← Complex.norm_mul_cos_arg (a*b*conj c),norm_mul,Complex.norm_conj]
  unfold triangleThreshold
  rw [div_le_iff₀ (by positivity : 0<2*‖a‖*‖b‖*‖c‖)]
  constructor <;> intro h <;> nlinarith

/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_threshold_impossible (T φ:ℝ) (h:1<T) : ¬ T≤Real.cos φ :=
  not_le.mpr ((Real.cos_le_one φ).trans_lt h)

/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_threshold_all (T φ:ℝ) (h:T≤ -1) : T≤Real.cos φ :=
  h.trans (Real.neg_one_le_cos φ)

/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_threshold_arc (T φ:ℝ) (hT0:-1<T) (hT1:T≤1)
    (hφ0:-Real.pi≤φ) (hφ1:φ≤Real.pi) :
    T≤Real.cos φ ↔ |φ|≤Real.arccos T := by
  have ha : 0≤|φ| := abs_nonneg _
  have hπ : |φ|≤Real.pi := abs_le.mpr ⟨hφ0,hφ1⟩
  rw [← Real.cos_abs φ]
  have hcos := Real.cos_arccos hT0.le hT1
  constructor
  · intro h
    by_contra hh
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg T) hπ (lt_of_not_ge hh)
    rw [hcos] at hlt
    exact (not_le_of_gt hlt) h
  · intro h
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi ha (Real.arccos_le_pi T) h
    rwa [hcos] at hh

def triangleUnit (φ:ℝ) : ℂ := (Real.cos φ:ℂ)+(Real.sin φ:ℂ)*Complex.I

theorem triangle_unit_norm (φ:ℝ) : ‖triangleUnit φ‖=1 := by
  simp [triangleUnit,Complex.ofReal_cos,Complex.ofReal_sin,Complex.norm_cos_add_sin_mul_I]

/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_angle_realization (x y z φ:ℝ) (hx:0<x) (hy:0<y) (hz:0<z)
    (hx1:x≤1) (hy1:y≤1) (hφ:φ∈Ioc (-Real.pi) Real.pi) :
    let a:ℂ := x
    let b:ℂ := y
    let c:ℂ := (z:ℂ)*conj (triangleUnit φ)
    ‖a‖=x ∧ ‖b‖=y ∧ ‖c‖=z ∧ (a*b*conj c).arg=φ ∧
      ((triangleMatrix a b c).PosSemidef ↔ triangleThreshold x y z≤Real.cos φ) := by
  dsimp only
  have ha : ‖(x:ℂ)‖=x := by simp [abs_of_pos hx]
  have hb : ‖(y:ℂ)‖=y := by simp [abs_of_pos hy]
  have hc : ‖(z:ℂ)*conj (triangleUnit φ)‖=z := by
    rw [norm_mul,Complex.norm_conj,triangle_unit_norm,mul_one];simp [abs_of_pos hz]
  have hprod : (x:ℂ)*(y:ℂ)*conj ((z:ℂ)*conj (triangleUnit φ))=
      ((x*y*z:ℝ):ℂ)*triangleUnit φ := by push_cast;simp;ring
  have hang : ((x:ℂ)*(y:ℂ)*conj ((z:ℂ)*conj (triangleUnit φ))).arg=φ := by
    rw [hprod,triangleUnit,Complex.ofReal_cos,Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I (show 0<x*y*z by positivity) hφ
  refine ⟨ha,hb,hc,hang,?_⟩
  rw [triangle_argument_bound _ _ _ (by rwa [ha]) (by rwa [hb]) (by rwa [hc])
      (by rwa [ha]) (by rwa [hb]),ha,hb,hc,hang]

/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_angle_exists_iff (x y z φ:ℝ) (hx:0<x) (hy:0<y) (hz:0<z)
    (hx1:x≤1) (hy1:y≤1) (hφ:φ∈Ioc (-Real.pi) Real.pi) :
    (∃ a b c:ℂ, ‖a‖=x ∧ ‖b‖=y ∧ ‖c‖=z ∧ (a*b*conj c).arg=φ ∧
      (triangleMatrix a b c).PosSemidef) ↔ triangleThreshold x y z ≤ Real.cos φ := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,harg,hp⟩
    have h := (triangle_argument_bound a b c (by rwa [ha]) (by rwa [hb]) (by rwa [hc])
      (by rwa [ha]) (by rwa [hb])).mp hp
    rwa [ha,hb,hc,harg] at h
  · intro h
    obtain ⟨ha,hb,hc,harg,hpsd⟩ := triangle_angle_realization x y z φ hx hy hz hx1 hy1 hφ
    exact ⟨x,y,(z:ℂ)*conj (triangleUnit φ),ha,hb,hc,harg,hpsd.mpr h⟩

/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_threshold_equal_radius_examples :
    triangleThreshold (1/2) (1/2) (1/2) = -1 ∧
    triangleThreshold (2/3) (2/3) (2/3) = 9/16 ∧
    triangleThreshold 1 1 1=1 := by norm_num [triangleThreshold]

/-- Math Workspace anchor: h-dc3d1b232ec2c677。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_example_real_35 (c:ℂ) :
    (triangleMatrix (3/5) (3/5) c).PosSemidef ↔ ‖c-(9/25:ℂ)‖≤16/25 := by
  rw [triangle_psd_disk]
  have hnorm : ‖(3/5:ℂ)‖=3/5 := by norm_num [norm_div]
  rw [hnorm]
  have hm : (3/5:ℂ)*(3/5)=9/25 := by norm_num
  rw [hm]
  have hs : Real.sqrt ((1-(3/5:ℝ)^2)*(1-(3/5:ℝ)^2))=16/25 := by
    rw [show (1-(3/5:ℝ)^2)*(1-(3/5:ℝ)^2)=(16/25:ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num

/-- Math Workspace anchor: h-dc3d1b232ec2c677。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_example_real_interval (t:ℝ) :
    (triangleMatrix (3/5) (3/5) (t:ℂ)).PosSemidef ↔ -7/25≤t ∧ t≤1 := by
  rw [triangle_example_real_35]
  have hnorm : ‖(t:ℂ)-(9/25:ℂ)‖=|t-9/25| := by
    rw [show (9/25:ℂ)=((9/25:ℝ):ℂ) by norm_num,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [hnorm,abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

/-- Math Workspace anchor: h-dc3d1b232ec2c677。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_example_pure_imag (t:ℝ) :
    (triangleMatrix (3/5) (3/5) ((t:ℂ)*Complex.I)).PosSemidef ↔ t^2≤7/25 := by
  rw [triangle_example_real_35]
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤16/25),
      ← Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_apply]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  constructor <;> intro h <;> nlinarith

/-- Math Workspace anchor: h-2fafd063584960b6。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_zero_edge_case (b c:ℂ) :
    (triangleMatrix 0 b c).PosSemidef ↔ ‖b‖^2+‖c‖^2≤1 := by
  rw [triangle_psd_iff_normSq]
  simp [Complex.normSq_eq_norm_sq]
  constructor <;> intro h
  · linarith [h.2]
  · refine ⟨?_,?_⟩
    · nlinarith [sq_nonneg ‖c‖]
    · linarith

/-- Math Workspace anchor: h-3b7574aedc702cb6。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_determinant_max_unique (a b:ℂ) (ha:‖a‖<1) (hb:‖b‖<1) :
    let maximum := (1-Complex.normSq a)*(1-Complex.normSq b)
    (triangleMatrix a b (a*b)).PosDef ∧
      (triangleMatrix a b (a*b)).det=(maximum:ℂ) ∧
      (∀ c:ℂ,(triangleMatrix a b c).det.re≤maximum) ∧
      (∀ c:ℂ,(triangleMatrix a b c).det.re=maximum ↔ c=a*b) := by
  have ha' : 0<1-Complex.normSq a := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg a]
  have hb' : 0<1-Complex.normSq b := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg b]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · apply (triangle_posdef_disk _ _ _ ha hb).mpr
    rw [sub_self,norm_zero]
    apply Real.sqrt_pos.mpr
    simpa [Complex.normSq_eq_norm_sq] using mul_pos ha' hb'
  · rw [triangle_det_residual_identity,sub_self,Complex.normSq_zero,sub_zero]
  · intro c
    rw [triangle_det_residual_identity,Complex.ofReal_re]
    exact sub_le_self _ (Complex.normSq_nonneg _)
  · intro c
    rw [triangle_det_residual_identity,Complex.ofReal_re]
    constructor
    · intro h
      have h0 : Complex.normSq (c-a*b)=0 := by linarith
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)
    · intro h; rw [h,sub_self,Complex.normSq_zero,sub_zero]


/-- Math Workspace anchor: h-1fa2928bf6dfbccb。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_source_ex01 (c:ℂ) :
    let b:ℂ := (3+4*Complex.I)/5
    ((triangleMatrix 1 b c).PosSemidef ↔ c=b) ∧
    (triangleMatrix 1 b b).rank=1 ∧
    (1*b*conj b)=1 ∧ (1*b*conj b).arg=0 := by
  dsimp only
  let b:ℂ := (3+4*Complex.I)/5
  have hn : Complex.normSq b=1 := by norm_num [b,Complex.normSq_apply,Complex.div_re,Complex.div_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hn' : ‖b‖=1 := by
    have h := hn
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg b]
  change ((triangleMatrix 1 b c).PosSemidef ↔ c=b) ∧ _ ∧ _ ∧ _
  have hprod : 1*b*conj b=1 := by rw [one_mul,Complex.mul_conj,hn,Complex.ofReal_one]
  refine ⟨?_,?_,hprod,by rw [hprod,Complex.arg_one]⟩
  · simpa [hn'] using triangle_disk_degenerate 1 b c (by simp) hn'.le (Or.inl (by simp))
  · simpa using triangle_degenerate_rank 1 b (by simp) hn'

/-- Math Workspace anchor: h-60c061ca49bdc69c。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_source_ex02 (t:ℝ) :
    let a:ℂ := 3/5
    let b:ℂ := (4/5:ℂ)*Complex.I
    a*b=(12/25:ℂ)*Complex.I ∧
    Real.sqrt ((1-‖a‖^2)*(1-‖b‖^2))=12/25 ∧
    ((triangleMatrix a b (t:ℂ)).PosSemidef ↔ t=0) ∧
    (triangleMatrix a b 0).rank=2 := by
  dsimp only
  let a:ℂ:=3/5
  let b:ℂ:=(4/5:ℂ)*Complex.I
  have ha : ‖a‖=3/5 := by norm_num [a,norm_div]
  have hb : ‖b‖=4/5 := by norm_num [b,norm_mul,norm_div]
  have hcenter : a*b=(12/25:ℂ)*Complex.I := by unfold a b;ring
  have hs : Real.sqrt ((1-‖a‖^2)*(1-‖b‖^2))=12/25 := by
    rw [ha,hb,show (1-(3/5:ℝ)^2)*(1-(4/5:ℝ)^2)=(12/25:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  change a*b=(12/25:ℂ)*Complex.I ∧ _ ∧ ((triangleMatrix a b (t:ℂ)).PosSemidef ↔ t=0) ∧
    (triangleMatrix a b 0).rank=2
  refine ⟨hcenter,hs,?_,?_⟩
  · rw [triangle_psd_disk,ha,hb,hcenter]
    have hr : Real.sqrt ((1-(3/5:ℝ)^2)*(1-(4/5:ℝ)^2))=12/25 := by simpa [ha,hb] using hs
    rw [hr]
    norm_num
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤12/25),← Complex.normSq_eq_norm_sq]
    norm_num [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    constructor
    · intro ht
      nlinarith
    · intro ht;subst t;norm_num
  · apply triangle_disk_boundary_rank a b 0 (by rw [ha];norm_num) (by rw [hb];norm_num)
    rw [hs,hcenter,zero_sub,norm_neg,norm_mul]
    norm_num [norm_div]

/-- Math Workspace anchor: h-7999f2d287cfdb19。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_rank_zero_det (a b c:ℂ) (ha:‖a‖<1) (hb:‖b‖<1)
    (hd:(triangleMatrix a b c).det=0) : (triangleMatrix a b c).rank=2 := by
  rw [triangle_det_residual_identity] at hd
  have h : ((1-Complex.normSq a)*(1-Complex.normSq b)-Complex.normSq (c-a*b):ℝ)=0 :=
    Complex.ofReal_eq_zero.mp hd
  have heq : ‖c-a*b‖^2=(1-‖a‖^2)*(1-‖b‖^2) := by
    simpa [Complex.normSq_eq_norm_sq] using (sub_eq_zero.mp h).symm
  have hn : 0≤(1-‖a‖^2)*(1-‖b‖^2) := by rw [← heq];positivity
  have hc : ‖c-a*b‖=Real.sqrt ((1-‖a‖^2)*(1-‖b‖^2)) := by
    rw [← heq,Real.sqrt_sq (norm_nonneg _)]
  exact triangle_disk_boundary_rank a b c ha hb hc

/-- Math Workspace anchor: h-7999f2d287cfdb19。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_source_ex03 (a b c:ℂ) (ha:‖a‖=3/4) (hb:‖b‖=3/4) (hc:‖c‖=3/4) :
    let φ := (a*b*conj c).arg
    ((triangleMatrix a b c).PosSemidef ↔ |φ|≤Real.arccos (22/27)) ∧
    (φ=Real.pi/3→¬(triangleMatrix a b c).PosSemidef) ∧
    (|φ|=Real.arccos (22/27)→(triangleMatrix a b c).rank=2) := by
  dsimp only
  let φ := (a*b*conj c).arg
  have hT : triangleThreshold (3/4) (3/4) (3/4)=22/27 := by norm_num [triangleThreshold]
  have hφ0 : -Real.pi≤φ := (Complex.neg_pi_lt_arg _).le
  have hφ1 : φ≤Real.pi := Complex.arg_le_pi _
  have hbound := triangle_argument_bound a b c (by rw [ha];norm_num)
      (by rw [hb];norm_num) (by rw [hc];norm_num) (by rw [ha];norm_num) (by rw [hb];norm_num)
  rw [ha,hb,hc,hT] at hbound
  refine ⟨hbound.trans (triangle_threshold_arc _ _ (by norm_num) (by norm_num) hφ0 hφ1),?_,?_⟩
  · intro he hpsd
    have hcos:=hbound.mp hpsd
    rw [he,Real.cos_pi_div_three] at hcos
    norm_num at hcos
  · intro h
    have hcos : Real.cos φ=22/27 := by
      change |φ|=Real.arccos (22/27) at h
      rw [← Real.cos_abs φ,h,Real.cos_arccos (by norm_num) (by norm_num)]
    apply triangle_rank_zero_det a b c (by rw [ha];norm_num) (by rw [hb];norm_num)
    rw [triangle_det_formula,←Complex.norm_mul_cos_arg (a*b*conj c),norm_mul,norm_mul,
      Complex.norm_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      ha,hb,hc,hcos]
    norm_num

/-- Math Workspace anchor: h-7999f2d287cfdb19。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_source_ex03_sharp (φ:ℝ) (hφ:φ∈Ioc (-Real.pi) Real.pi) :
    (∃ a b c:ℂ, ‖a‖=3/4 ∧ ‖b‖=3/4 ∧ ‖c‖=3/4 ∧ (a*b*conj c).arg=φ ∧
      (triangleMatrix a b c).PosSemidef) ↔ |φ|≤Real.arccos (22/27) := by
  rw [triangle_angle_exists_iff _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hφ]
  have hT : triangleThreshold (3/4) (3/4) (3/4)=22/27 := by norm_num [triangleThreshold]
  rw [hT]
  exact triangle_threshold_arc _ _ (by norm_num) (by norm_num) hφ.1.le hφ.2

/-- Math Workspace anchor: h-2fafd063584960b6。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_source_ex04_upper (b c:ℂ) (hb:‖b‖=3/5)
    (h:(triangleMatrix 0 b c).PosSemidef) : ‖c‖≤4/5 := by
  have h' := (triangle_zero_edge_case b c).mp h
  rw [hb] at h'
  nlinarith [norm_nonneg c]

/-- Math Workspace anchor: h-2fafd063584960b6。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_source_ex04_explicit :
    (triangleMatrix 0 (3/5) (4/5)).PosSemidef ∧ ‖(4/5:ℂ)‖=4/5 ∧
    (triangleMatrix 0 (3/5) (4/5)).rank=2 := by
  have ha : ‖(0:ℂ)‖<1 := by norm_num
  have hb : ‖(3/5:ℂ)‖=3/5 := by norm_num [norm_div]
  have hc : ‖(4/5:ℂ)‖=4/5 := by norm_num [norm_div]
  refine ⟨?_,hc,?_⟩
  · apply (triangle_zero_edge_case _ _).mpr
    rw [hb,hc];norm_num
  · apply triangle_rank_zero_det _ _ _ ha (by rw [hb];norm_num)
    rw [triangle_det_formula]
    norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]

/-- Math Workspace anchor: h-2fafd063584960b6。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_source_ex04_actual_span [MeasurableSpace (Option (Fin 3))]
    [DiscreteMeasurableSpace (Option (Fin 3))] :
    let ν:=ProbabilityTheory.uniformOn (Set.univ : Set (Option (Fin 3)))
    ∃ A:Fin 3→Option (Fin 3)→ℂ,
      (∀ j,MeasureTheory.MemLp (A j) 2 ν) ∧
      coherence ν A=triangleMatrix 0 (3/5) (4/5) ∧
      A 2 =ᵐ[ν] fun ω=>(4/5:ℂ)*A 0 ω+(3/5:ℂ)*A 1 ω := by
  obtain ⟨hν,A,hA,hK,_⟩ := triangle_actual_probability_realization 0 (3/5) (4/5) triangle_source_ex04_explicit.1
  let ν:=ProbabilityTheory.uniformOn (Set.univ : Set (Option (Fin 3)))
  refine ⟨A,hA,hK,?_⟩
  let v:Fin 3→ℂ:=![-4/5,-3/5,1]
  have hmem : MeasureTheory.MemLp (fun ω=>∑ i:Fin 3,v i*A i ω) 2 ν :=
    MeasureTheory.memLp_finset_sum _ (fun i _=>(hA i).const_mul (v i))
  have hquad := (coherence_quadratic hA v).1
  rw [hK] at hquad
  have hkernel : (triangleMatrix 0 (3/5) (4/5)).mulVec v=0 := by
    ext i
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.zero_apply]
    fin_cases i
    · change (1*(-4/5:ℂ)+0*(-3/5)+4/5*1)=0
      norm_num
    · change (conj (0:ℂ)*(-4/5)+1*(-3/5)+3/5*1)=0
      norm_num
    · change (conj (4/5:ℂ)*(-4/5)+conj (3/5:ℂ)*(-3/5)+1*1)=0
      have h4 : conj (4/5:ℂ)=4/5 := by apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
      have h3 : conj (3/5:ℂ)=3/5 := by apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
      rw [h4,h3]
      norm_num
  have hz : dotProduct (star v) ((triangleMatrix 0 (3/5) (4/5)).mulVec v)=0 := by
    rw [hkernel,dotProduct_zero]
  rw [hz] at hquad
  have hzero : intensity ν (fun ω=>∑ i:Fin 3,v i*A i ω)=0 := by exact_mod_cast hquad.symm
  filter_upwards [(intensity_eq_zero_iff hmem).mp hzero] with ω hw
  change (∑ i:Fin 3,v i*A i ω)=0 at hw
  simp [v,Fin.sum_univ_three] at hw
  linear_combination hw


/-- Math Workspace anchor: h-ba35014aa6946eec。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_angle_closed_interval (x y z φ:ℝ) (hx:0<x) (hy:0<y) (hz:0<z)
    (hx1:x≤1) (hy1:y≤1) (hφ:φ∈Icc (-Real.pi) Real.pi) :
    (∃ a b c:ℂ, ‖a‖=x ∧ ‖b‖=y ∧ ‖c‖=z ∧
       ((a*b*conj c).arg=φ ∨ φ= -Real.pi ∧ (a*b*conj c).arg=Real.pi) ∧
       (triangleMatrix a b c).PosSemidef) ↔ triangleThreshold x y z≤Real.cos φ := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,harg,hpsd⟩
    have h := (triangle_argument_bound a b c (by rwa [ha]) (by rwa [hb]) (by rwa [hc])
      (by rwa [ha]) (by rwa [hb])).mp hpsd
    rw [ha,hb,hc] at h
    rcases harg with harg|⟨heq,harg⟩
    · rwa [harg] at h
    · rw [harg] at h
      rwa [heq,Real.cos_neg]
  · intro h
    by_cases heq : φ= -Real.pi
    · have h' : triangleThreshold x y z≤Real.cos Real.pi := by simpa [heq,Real.cos_neg] using h
      obtain ⟨a,b,c,ha,hb,hc,harg,hpc⟩ :=
        (triangle_angle_exists_iff x y z Real.pi hx hy hz hx1 hy1 ⟨by linarith [Real.pi_pos],le_rfl⟩).mpr h'
      exact ⟨a,b,c,ha,hb,hc,Or.inr ⟨heq,harg⟩,hpc⟩
    · have h' : φ∈Ioc (-Real.pi) Real.pi := ⟨lt_of_le_of_ne hφ.1 (Ne.symm heq),hφ.2⟩
      obtain ⟨a,b,c,ha,hb,hc,harg,hpc⟩ :=
        (triangle_angle_exists_iff x y z φ hx hy hz hx1 hy1 h').mpr h
      exact ⟨a,b,c,ha,hb,hc,Or.inl harg,hpc⟩

/-- Math Workspace anchor: h-dc3d1b232ec2c677。真实复 Hermitian 矩阵的纯数学断言。 -/
theorem triangle_example_negative_real_phase (t:ℝ) (ht:t<0)
    (hp:(triangleMatrix (3/5) (3/5) (t:ℂ)).PosSemidef) :
    |t|≤7/25 ∧ ((3/5:ℂ)*(3/5)*conj (t:ℂ)).arg=Real.pi := by
  have h := (triangle_example_real_interval t).mp hp
  refine ⟨by rw [abs_of_neg ht];linarith [h.1],?_⟩
  have he : (3/5:ℂ)*(3/5)*conj (t:ℂ)=((9/25*t:ℝ):ℂ) := by rw [Complex.conj_ofReal];push_cast;ring
  rw [he]
  exact Complex.arg_ofReal_of_neg (by linarith)

end MathLibrary.OpticalCoherence

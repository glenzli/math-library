import MathLibrary.DifferentialGeometry.SphereConjugate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace MathLibrary.DifferentialGeometry.HopfDistance
open Set Filter MeasureTheory Matrix
open scoped Real InnerProductSpace ContDiff Topology Matrix BigOperators ComplexConjugate
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (integral_derivWithin_closed)

noncomputable section

section RoundSphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Genuine unit sphere in a real Euclidean ambient space. Its induced
round metric reads the squared Euclidean norm on the tangent hyperplane. -/
abbrev UnitPoint (E : Type*) [Norm E] := {x : E // ‖x‖=1}

def pieceLength (γ : ℝ→UnitPoint E) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, ‖derivWithin (fun t => (γ t:E)) (Icc a b) t‖

/-- C¹ in the ambient space is the intrinsic C¹ condition for an embedded
sphere. Each piece has actual endpoint derivatives within its interval. -/
inductive Pieces (γ : ℝ→UnitPoint E) : ℝ→ℝ→Type
  | nil (a : ℝ) : Pieces γ a a
  | cons {a b c : ℝ} (hab : a<b)
      (hγ : ContDiffOn ℝ 1 (fun t => (γ t:E)) (Icc a b))
      (tail : Pieces γ b c) : Pieces γ a c

def length {γ : ℝ→UnitPoint E} {a b : ℝ} : Pieces γ a b → ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail => pieceLength γ a b+length tail

def lengths (p q : UnitPoint E) : Set ℝ :=
  {L | ∃ (γ : ℝ→UnitPoint E) (a b : ℝ) (P : Pieces γ a b),
    γ a=p ∧ γ b=q ∧ length P=L}

def roundDistance (p q : UnitPoint E) : ℝ := sInf (lengths p q)

theorem length_nonneg {γ : ℝ→UnitPoint E} {a b : ℝ} (P : Pieces γ a b) : 0≤length P := by
  induction P with
  | nil => rfl
  | cons _ _ _ ih => exact add_nonneg (integral_nonneg (fun _ => norm_nonneg _)) ih

theorem tangent_derivative {γ : ℝ→UnitPoint E} {a b t : ℝ}
    (hab : a<b) (hγ : ContDiffOn ℝ 1 (fun t => (γ t:E)) (Icc a b)) (ht : t∈Icc a b) :
    inner ℝ (γ t:E) (derivWithin (fun t => (γ t:E)) (Icc a b) t)=0 := by
  let x := fun t => (γ t:E)
  let v := derivWithin x (Icc a b) t
  have HD : HasDerivWithinAt x v (Icc a b) t :=
    (hγ.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have HC : HasDerivWithinAt (fun u => inner ℝ (x u) (x u)) 0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) (1:ℝ)).congr_of_mem (fun u _ => by
      rw [real_inner_self_eq_norm_sq]; change ‖(γ u:E)‖^2=1
      rw [(γ u).property,one_pow]) ht
  have he := ((HD.inner ℝ HD).derivWithin (uniqueDiffOn_Icc hab t ht)).symm.trans
    (HC.derivWithin (uniqueDiffOn_Icc hab t ht))
  change inner ℝ (x t) v+inner ℝ v (x t)=0 at he
  have hcomm := real_inner_comm v (x t)
  change inner ℝ (x t) v=0
  linarith

theorem projection_norm (p x : UnitPoint E) :
    ‖(p:E)-inner ℝ (p:E) (x:E) • (x:E)‖^2=1-(inner ℝ (p:E) (x:E))^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,p.property,x.property,one_pow,mul_one,
    Real.norm_eq_abs,sq_abs]
  ring

theorem regular_range (p x : UnitPoint E) {r : ℝ} (hr : 0<r) (hr' : r<1) :
    r*inner ℝ (p:E) (x:E)∈Ioo (-1:ℝ) 1 := by
  apply abs_lt.mp
  rw [abs_mul,abs_of_pos hr]
  have H := abs_real_inner_le_norm (p:E) (x:E)
  rw [p.property,x.property,mul_one] at H
  exact (mul_le_mul_of_nonneg_left H hr.le).trans_lt (by simpa using hr')

def regularAngle (r : ℝ) (p x : UnitPoint E) : ℝ :=
  Real.arccos (r*inner ℝ (p:E) (x:E))

theorem regular_angle_c1 (p : UnitPoint E) {r a b : ℝ} (hr : 0<r) (hr' : r<1)
    {γ : ℝ→UnitPoint E} (hγ : ContDiffOn ℝ 1 (fun t => (γ t:E)) (Icc a b)) :
    ContDiffOn ℝ 1 (regularAngle r p ∘ γ) (Icc a b) := by
  have ha : ContDiffOn ℝ 1 Real.arccos (Ioo (-1:ℝ) 1) := by
    intro x hx
    exact (Real.contDiffAt_arccos hx.1.ne' hx.2.ne).contDiffWithinAt
  exact ha.comp (contDiffOn_const.mul (contDiffOn_const.inner ℝ hγ))
    (fun t _ => regular_range p (γ t) hr hr')

theorem regular_angle_bound (p : UnitPoint E) {r a b t : ℝ} (hr : 0<r) (hr' : r<1)
    {γ : ℝ→UnitPoint E} (hab : a<b) (hγ : ContDiffOn ℝ 1 (fun t => (γ t:E)) (Icc a b))
    (ht : t∈Icc a b) :
    |derivWithin (regularAngle r p ∘ γ) (Icc a b) t|≤
      ‖derivWithin (fun t => (γ t:E)) (Icc a b) t‖ := by
  let x := γ t
  let z := inner ℝ (p:E) (x:E)
  let v := derivWithin (fun t => (γ t:E)) (Icc a b) t
  have HD : HasDerivWithinAt (fun t => (γ t:E)) v (Icc a b) t :=
    (hγ.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have Hd := ((hasDerivWithinAt_const t (Icc a b) (p:E)).inner ℝ HD).const_mul r
  simp only [inner_zero_left,add_zero] at Hd
  have hz : r*z∈Ioo (-1:ℝ) 1 := regular_range p x hr hr'
  have HA := (Real.hasDerivAt_arccos hz.1.ne' hz.2.ne).comp_hasDerivWithinAt t Hd
  change HasDerivWithinAt (regularAngle r p ∘ γ)
    (-(1/Real.sqrt (1-(r*z)^2))*(r*inner ℝ (p:E) v)) (Icc a b) t at HA
  rw [HA.derivWithin (uniqueDiffOn_Icc hab t ht)]
  let d := Real.sqrt (1-(r*z)^2)
  have hd : 0<d := Real.sqrt_pos.mpr (by nlinarith [hz.1,hz.2])
  have hdsq : d^2=1-(r*z)^2 := Real.sq_sqrt (by nlinarith [hz.1,hz.2])
  let q := (p:E)-z • (x:E)
  have hq : ‖q‖^2=1-z^2 := projection_norm p x
  have hv : inner ℝ (x:E) v=0 := tangent_derivative hab hγ ht
  have HB := abs_real_inner_le_norm q v
  change |inner ℝ ((p:E)-z • (x:E)) v|≤‖q‖*‖v‖ at HB
  rw [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero] at HB
  have hrd : r*‖q‖≤d := by
    have H : (r*‖q‖)^2≤d^2 := by
      rw [mul_pow,hq,hdsq]
      nlinarith [sq_nonneg r,hr',hr]
    nlinarith [mul_nonneg hr.le (norm_nonneg q)]
  change |-(1/d)*(r*inner ℝ (p:E) v)|≤‖v‖
  rw [abs_mul,abs_neg,abs_div,abs_one,abs_of_pos hd,abs_mul,abs_of_pos hr,
    one_div_mul_eq_div,div_le_iff₀ hd]
  calc
    r*|inner ℝ (p:E) v| ≤ r*(‖q‖*‖v‖) := mul_le_mul_of_nonneg_left HB hr.le
    _ = (r*‖q‖)*‖v‖ := by ring
    _ ≤ d*‖v‖ := mul_le_mul_of_nonneg_right hrd (norm_nonneg v)
    _ = ‖v‖*d := mul_comm _ _

theorem regular_angle_piece_lower (p : UnitPoint E) {r a b : ℝ} (hr : 0<r) (hr' : r<1)
    {γ : ℝ→UnitPoint E} (hab : a<b) (hγ : ContDiffOn ℝ 1 (fun t => (γ t:E)) (Icc a b)) :
    regularAngle r p (γ b)-regularAngle r p (γ a)≤pieceLength γ a b := by
  change (regularAngle r p ∘ γ) b-(regularAngle r p ∘ γ) a≤_
  rw [←integral_derivWithin_closed hab (regular_angle_c1 p hr hr' hγ),pieceLength]
  apply setIntegral_mono_on
    (((regular_angle_c1 p hr hr' hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).integrableOn_compact isCompact_Icc)
    (((hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm).integrableOn_compact isCompact_Icc)
    measurableSet_Icc
  intro t ht
  exact (le_abs_self _).trans (regular_angle_bound p hr hr' hab hγ ht)

theorem regular_angle_lower (p : UnitPoint E) {r : ℝ} (hr : 0<r) (hr' : r<1)
    {γ : ℝ→UnitPoint E} {a b : ℝ} (P : Pieces γ a b) :
    regularAngle r p (γ b)-regularAngle r p (γ a)≤length P := by
  induction P with
  | nil => simp [length]
  | @cons a b c hab hγ tail ih =>
    have H := regular_angle_piece_lower p hr hr' hab hγ
    change _ ≤ pieceLength γ a b+length tail
    linarith

theorem angle_lower {γ : ℝ→UnitPoint E} {a b : ℝ} (P : Pieces γ a b) :
    Real.arccos (inner ℝ (γ a:E) (γ b:E))≤length P := by
  let p := γ a
  let S : Set ℝ := {r | regularAngle r p (γ b)-regularAngle r p (γ a)≤length P}
  have hc : IsClosed S := isClosed_le
    ((Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub
      (Real.continuous_arccos.comp (continuous_id.mul continuous_const))) continuous_const
  have hS : Ioo (0:ℝ) 1⊆S := fun r hr => regular_angle_lower p hr.1 hr.2 P
  have h1 : (1:ℝ)∈closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num)]; simp
  have H := closure_minimal hS hc h1
  change Real.arccos (1*inner ℝ (p:E) (γ b:E))-
    Real.arccos (1*inner ℝ (p:E) (γ a:E))≤length P at H
  rw [one_mul,one_mul] at H
  have hp : inner ℝ (p:E) (γ a:E)=1 := by
    change inner ℝ (p:E) (p:E)=1
    rw [real_inner_self_eq_norm_sq,p.property,one_pow]
  rwa [hp,Real.arccos_one,sub_zero] at H

def arc (p n : UnitPoint E) (h : inner ℝ (p:E) (n:E)=0) (t : ℝ) : UnitPoint E :=
  ⟨Real.cos t • (p:E)+Real.sin t • (n:E),by
    have H : ‖Real.cos t • (p:E)+Real.sin t • (n:E)‖^2=1 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,mul_zero,mul_zero,
        norm_smul,norm_smul,p.property,n.property,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
        sq_abs,sq_abs]
      linarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (Real.cos t • (p:E)+Real.sin t • (n:E))]⟩

theorem arc_start (p n : UnitPoint E) (h : inner ℝ (p:E) (n:E)=0) : arc p n h 0=p := by
  apply Subtype.ext
  simp [arc]

theorem arc_c1 (p n : UnitPoint E) (h : inner ℝ (p:E) (n:E)=0) :
    ContDiff ℝ 1 (fun t => (arc p n h t:E)) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem arc_speed (p n : UnitPoint E) (h : inner ℝ (p:E) (n:E)=0)
    {a b t : ℝ} (hab : a<b) (ht : t∈Icc a b) :
    ‖derivWithin (fun t => (arc p n h t:E)) (Icc a b) t‖=1 := by
  have HD : HasDerivAt (fun t => (arc p n h t:E))
      ((-Real.sin t) • (p:E)+Real.cos t • (n:E)) t := by
    convert ((Real.hasDerivAt_cos t).smul_const (p:E)).add
      ((Real.hasDerivAt_sin t).smul_const (n:E)) using 1
  rw [HD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
  have H : ‖(-Real.sin t) • (p:E)+Real.cos t • (n:E)‖^2=1 := by
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h,mul_zero,mul_zero,
      norm_smul,norm_smul,p.property,n.property,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,neg_sq]
    linarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg ((-Real.sin t) • (p:E)+Real.cos t • (n:E))]

theorem arc_length (p n : UnitPoint E) (h : inner ℝ (p:E) (n:E)=0) {t : ℝ} (ht : 0<t) :
    pieceLength (arc p n h) 0 t=t := by
  rw [pieceLength]
  calc
    _ = ∫ u in Icc 0 t, (1:ℝ) := setIntegral_congr_fun measurableSet_Icc
      (fun u hu => arc_speed p n h ht hu)
    _ = t := by simp [ht.le]

theorem angle_attained (p q : UnitPoint E)
    (orth : ∃ n : UnitPoint E, inner ℝ (p:E) (n:E)=0) :
    Real.arccos (inner ℝ (p:E) (q:E))∈lengths p q := by
  let c := inner ℝ (p:E) (q:E)
  have hc : c∈Icc (-1:ℝ) 1 := abs_le.mp (by simpa [c,p.property,q.property] using abs_real_inner_le_norm (p:E) (q:E))
  by_cases h1 : c=1
  · have H : ‖(p:E)-(q:E)‖^2=0 := by rw [norm_sub_sq_real,p.property,q.property,one_pow]; change 1-2*c+1=0; rw [h1]; norm_num
    have hpq : p=q := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖(p:E)-(q:E)‖=0)))
    change Real.arccos c∈lengths p q
    rw [h1,Real.arccos_one]
    exact ⟨fun _ => p,0,0,.nil 0,rfl,hpq,rfl⟩
  let θ := Real.arccos c
  have hθ : 0<θ := Real.arccos_pos.mpr (lt_of_le_of_ne hc.2 h1)
  have ha : ∃ (n : UnitPoint E) (h : inner ℝ (p:E) (n:E)=0), arc p n h θ=q := by
    by_cases hm : c = -1
    · obtain ⟨n,hn⟩ := orth
      have H : ‖(p:E)+(q:E)‖^2=0 := by rw [norm_add_sq_real,p.property,q.property,one_pow]; change 1+2*c+1=0; rw [hm]; norm_num
      have he : (q:E)=-(p:E) := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (by nlinarith : ‖(p:E)+(q:E)‖=0))
      refine ⟨n,hn,Subtype.ext ?_⟩
      change Real.cos θ • (p:E)+Real.sin θ • (n:E)=(q:E)
      rw [show θ=Real.pi by simp [θ,hm],Real.cos_pi,Real.sin_pi,zero_smul,add_zero,neg_one_smul,he]
    · let d := Real.sqrt (1-c^2)
      have hd : 0<d := Real.sqrt_pos.mpr (by nlinarith [hc.1,hc.2,lt_of_le_of_ne hc.1 (Ne.symm hm),lt_of_le_of_ne hc.2 h1])
      have hnrm : ‖(q:E)-c • (p:E)‖^2=1-c^2 := by
        rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,q.property,p.property,one_pow,mul_one,Real.norm_eq_abs,sq_abs,real_inner_comm (p:E) (q:E)]
        change 1-2*(c*c)+c^2=1-c^2
        ring
      have dn : ‖(q:E)-c • (p:E)‖=d := by
        have hs : d^2=1-c^2 := Real.sq_sqrt (by nlinarith [hc.1,hc.2])
        nlinarith [norm_nonneg ((q:E)-c • (p:E))]
      let n : UnitPoint E := ⟨d⁻¹ • ((q:E)-c • (p:E)),by rw [norm_smul,dn,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']⟩
      have hn : inner ℝ (p:E) (n:E)=0 := by
        change inner ℝ (p:E) (d⁻¹ • ((q:E)-c • (p:E)))=0
        rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,p.property,one_pow,mul_one]
        change d⁻¹*(c-c)=0
        ring
      refine ⟨n,hn,Subtype.ext ?_⟩
      change Real.cos θ • (p:E)+Real.sin θ • (d⁻¹ • ((q:E)-c • (p:E)))=(q:E)
      rw [Real.cos_arccos hc.1 hc.2,Real.sin_arccos,smul_smul]
      change c • (p:E)+(d*d⁻¹) • ((q:E)-c • (p:E))=(q:E)
      rw [mul_inv_cancel₀ hd.ne',one_smul]
      abel
  obtain ⟨n,hn,hend⟩ := ha
  refine ⟨arc p n hn,0,θ,.cons hθ (arc_c1 p n hn).contDiffOn (.nil θ),arc_start p n hn,hend,?_⟩
  change pieceLength (arc p n hn) 0 θ+0=θ
  rw [add_zero,arc_length p n hn hθ]

theorem round_distance_formula (p q : UnitPoint E)
    (orth : ∃ n : UnitPoint E, inner ℝ (p:E) (n:E)=0) :
    roundDistance p q=Real.arccos (inner ℝ (p:E) (q:E)) := by
  have H := angle_attained p q orth
  have lower : ∀ L∈lengths p q, Real.arccos (inner ℝ (p:E) (q:E))≤L := by
    rintro L ⟨γ,a,b,P,ha,hb,rfl⟩
    simpa [ha,hb] using angle_lower P
  exact le_antisymm (csInf_le ⟨_,lower⟩ H) (le_csInf ⟨_,H⟩ lower)

end RoundSphere

abbrev C2 := EuclideanSpace ℂ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)

def phase (θ : ℝ) (z : UnitPoint C2) : UnitPoint C2 :=
  ⟨Complex.exp ((θ:ℂ)*Complex.I) • (z:C2),by
    rw [norm_smul,Complex.norm_exp_ofReal_mul_I,z.property,mul_one]⟩

theorem complex_re_inner (z w : C2) : inner ℝ z w=(inner ℂ z w).re := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem complex_orth (z : UnitPoint C2) :
    ∃ n : UnitPoint C2, inner ℝ (z:C2) (n:C2)=0 := by
  refine ⟨⟨Complex.I • (z:C2),by rw [norm_smul,Complex.norm_I,z.property,mul_one]⟩,?_⟩
  rw [complex_re_inner,inner_smul_right,inner_self_eq_norm_sq_to_K,z.property]
  norm_num

theorem complex_overlap_bound (z w : UnitPoint C2) : ‖inner ℂ (z:C2) (w:C2)‖≤1 := by
  simpa [z.property,w.property] using norm_inner_le_norm (z:C2) (w:C2)

theorem phase_inner (z w : UnitPoint C2) (θ : ℝ) :
    inner ℝ (z:C2) (phase θ w:C2)=(Complex.exp ((θ:ℂ)*Complex.I)*inner ℂ (z:C2) (w:C2)).re := by
  rw [complex_re_inner]
  exact congrArg Complex.re (inner_smul_right _ _ _)

theorem phase_inner_max (z w : UnitPoint C2) :
    (∀ θ, inner ℝ (z:C2) (phase θ w:C2) ≤ ‖inner ℂ (z:C2) (w:C2)‖) ∧
    ∃ θ, inner ℝ (z:C2) (phase θ w:C2)=‖inner ℂ (z:C2) (w:C2)‖ := by
  let c := inner ℂ (z:C2) (w:C2)
  constructor
  · intro θ
    rw [phase_inner]
    exact (Complex.re_le_norm _).trans (by rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul])
  · refine ⟨-Complex.arg c,?_⟩
    rw [phase_inner]
    change (Complex.exp (((-Complex.arg c:ℝ):ℂ)*Complex.I)*c).re=‖c‖
    have he : Complex.exp (((-Complex.arg c:ℝ):ℂ)*Complex.I)*c=(‖c‖:ℂ) := by
      calc
        _ = Complex.exp (-((Complex.arg c:ℂ)*Complex.I))*
            ((‖c‖:ℂ)*Complex.exp ((Complex.arg c:ℂ)*Complex.I)) := by
          rw [Complex.ofReal_neg,neg_mul,Complex.norm_mul_exp_arg_mul_I]
        _ = (‖c‖:ℂ)*(Complex.exp (-((Complex.arg c:ℂ)*Complex.I))*Complex.exp ((Complex.arg c:ℂ)*Complex.I)) := by ring
        _ = (‖c‖:ℂ) := by rw [←Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
    exact by rw [he,Complex.ofReal_re]

def fiber (w : UnitPoint C2) : Set (UnitPoint C2) := Set.range (fun θ => phase θ w)

def fiberDistance (z w : UnitPoint C2) : ℝ := sInf (roundDistance z '' fiber w)

theorem fiber_distance_attained (z w : UnitPoint C2) :
    fiberDistance z w=Real.arccos ‖inner ℂ (z:C2) (w:C2)‖ ∧
    ∃ θ, roundDistance z (phase θ w)=fiberDistance z w := by
  obtain ⟨hb,θ,hθ⟩ := phase_inner_max z w
  have hd : roundDistance z (phase θ w)=Real.arccos ‖inner ℂ (z:C2) (w:C2)‖ := by
    rw [round_distance_formula _ _ (complex_orth z),hθ]
  have hmem : Real.arccos ‖inner ℂ (z:C2) (w:C2)‖∈roundDistance z '' fiber w :=
    ⟨phase θ w,⟨θ,rfl⟩,hd⟩
  have lower : ∀ L∈roundDistance z '' fiber w, Real.arccos ‖inner ℂ (z:C2) (w:C2)‖≤L := by
    rintro L ⟨_,⟨φ,rfl⟩,rfl⟩
    rw [round_distance_formula _ _ (complex_orth z)]
    exact Real.arccos_le_arccos (hb φ)
  have he : fiberDistance z w=Real.arccos ‖inner ℂ (z:C2) (w:C2)‖ :=
    le_antisymm (csInf_le ⟨_,lower⟩ hmem) (le_csInf ⟨_,hmem⟩ lower)
  exact ⟨he,θ,hd.trans he.symm⟩

open MathLibrary.DifferentialGeometry.CurvatureExamples (vec3 vec3_0 vec3_1 vec3_2 vec3_dot)

theorem unit_complex_coordinates (z : UnitPoint C2) :
    Complex.normSq ((z:C2) 0)+Complex.normSq ((z:C2) 1)=1 := by
  have H := EuclideanSpace.norm_sq_eq (z:C2)
  rw [z.property,one_pow,Fin.sum_univ_two] at H
  simpa only [Complex.normSq_eq_norm_sq] using H.symm

def hopfMatrix (z : UnitPoint C2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (z:C2) i * conj ((z:C2) j)-if i=j then 1/2 else 0

def tCoord (z : UnitPoint C2) : ℝ := Complex.normSq ((z:C2) 0)-1/2

def wCoord (z : UnitPoint C2) : ℂ := (z:C2) 0 * conj ((z:C2) 1)

def hopfVec (z : UnitPoint C2) : R3 :=
  vec3 (tCoord z) (wCoord z).re (wCoord z).im

theorem hopf_matrix_coordinates (z : UnitPoint C2) :
    hopfMatrix z=!![(tCoord z:ℂ),wCoord z;conj (wCoord z),-(tCoord z:ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change ((z:C2) 0 * conj ((z:C2) 0)-1/2)=(↑(tCoord z):ℂ)
    simp [tCoord,Complex.normSq_eq_conj_mul_self,mul_comm]
  · simp [hopfMatrix,wCoord]
  · simp [hopfMatrix,wCoord,mul_comm]
  · change ((z:C2) 1 * conj ((z:C2) 1)-1/2)=-(↑(tCoord z):ℂ)
    rw [mul_comm ((z:C2) 1),←Complex.normSq_eq_conj_mul_self]
    have H := congrArg (fun r : ℝ => (r:ℂ)) (unit_complex_coordinates z)
    push_cast at H
    unfold tCoord
    push_cast
    linear_combination H

theorem hopf_trace_inner (z w : UnitPoint C2) :
    (Matrix.trace (hopfMatrix z * hopfMatrix w)).re/2=
      inner ℝ (hopfVec z) (hopfVec w) := by
  rw [hopf_matrix_coordinates,hopf_matrix_coordinates,Matrix.trace_fin_two,Matrix.mul_apply,Matrix.mul_apply,
    Fin.sum_univ_two,Fin.sum_univ_two,hopfVec,hopfVec,vec3_dot]
  simp [Complex.mul_re,Complex.add_re,Complex.conj_re,Complex.conj_im]
  ring

theorem hopf_inner_identity (z w : UnitPoint C2) :
    inner ℝ (hopfVec z) (hopfVec w)=
      (‖inner ℂ (z:C2) (w:C2)‖^2-1/2)/2 := by
  rw [hopfVec,hopfVec,vec3_dot,Complex.sq_norm,PiLp.inner_apply,Fin.sum_univ_two]
  have hz := unit_complex_coordinates z
  have hw := unit_complex_coordinates w
  simp only [tCoord,wCoord,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.conj_re,Complex.conj_im,RCLike.inner_apply] at *
  ring_nf at hz hw ⊢
  linear_combination (1/2:ℝ)*((((z:C2) 0).re^2+((z:C2) 0).im^2-1)*hw -
    (((w:C2) 1).re^2+((w:C2) 1).im^2)*hz)

theorem hopf_radius (z : UnitPoint C2) : ‖hopfVec z‖=1/2 := by
  have H := hopf_inner_identity z z
  rw [real_inner_self_eq_norm_sq,inner_self_eq_norm_sq_to_K,z.property] at H
  norm_num at H
  nlinarith [norm_nonneg (hopfVec z)]

theorem phase_projection (w : UnitPoint C2) (θ : ℝ) :
    hopfMatrix (phase θ w)=hopfMatrix w := by
  let c := Complex.exp ((θ:ℂ)*Complex.I)
  have hc : c * conj c=1 := by
    rw [mul_comm,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    change (↑(‖Complex.exp ((θ:ℂ)*Complex.I)‖^2):ℂ)=1
    rw [Complex.norm_exp_ofReal_mul_I]
    norm_num
  ext i j
  change (c*(w:C2) i)*conj (c*(w:C2) j)-(if i=j then 1/2 else 0)=
    (w:C2) i*conj ((w:C2) j)-(if i=j then 1/2 else 0)
  rw [map_mul]
  calc
    _ = (c*conj c)*((w:C2) i*conj ((w:C2) j))-(if i=j then 1/2 else 0) := by ring
    _ = _ := by rw [hc,one_mul]

theorem actual_fiber_eq (z w : UnitPoint C2) : z∈fiber w ↔ hopfMatrix z=hopfMatrix w := by
  constructor
  · rintro ⟨θ,rfl⟩
    exact phase_projection w θ
  · intro hm
    have h := (hopf_trace_inner z w).trans (hopf_inner_identity z w)
    rw [hm] at h
    have hw := (hopf_trace_inner w w).trans (hopf_inner_identity w w)
    rw [inner_self_eq_norm_sq_to_K,w.property] at hw
    norm_num at hw
    have hc : ‖inner ℂ (z:C2) (w:C2)‖=1 := by
      nlinarith [norm_nonneg (inner ℂ (z:C2) (w:C2))]
    obtain ⟨_,θ,hθ⟩ := phase_inner_max z w
    rw [hc] at hθ
    have H : ‖(z:C2)-(phase θ w:C2)‖^2=0 := by
      rw [norm_sub_sq_real,z.property,(phase θ w).property,hθ]
      norm_num
    have he : z=phase θ w := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖(z:C2)-(phase θ w:C2)‖=0)))
    exact ⟨θ,he.symm⟩


def hopfUnit (z : UnitPoint C2) : UnitPoint R3 :=
  ⟨(2:ℝ) • hopfVec z,by rw [norm_smul,hopf_radius,Real.norm_eq_abs]; norm_num⟩

theorem actual_half_point (z : UnitPoint C2) : (1/2:ℝ) • (hopfUnit z:R3)=hopfVec z := by
  change (1/2:ℝ) • (2:ℝ) • hopfVec z=hopfVec z
  rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]


theorem hopf_unit_inner (z w : UnitPoint C2) :
    inner ℝ (hopfUnit z:R3) (hopfUnit w:R3)=2*‖inner ℂ (z:C2) (w:C2)‖^2-1 := by
  change inner ℝ ((2:ℝ) • hopfVec z) ((2:ℝ) • hopfVec w)=_
  rw [real_inner_smul_left,real_inner_smul_right,hopf_inner_identity]
  ring

theorem base_orth (p : UnitPoint R3) :
    ∃ n : UnitPoint R3, inner ℝ (p:R3) (n:R3)=0 := by
  let v := (p:R3)
  let u := if v 0=0 ∧ v 1=0 then vec3 1 0 0 else vec3 (-(v 1)) (v 0) 0
  have hne : u≠0 := by
    intro he
    unfold u at he
    split at he
    · have H := congrArg (fun x:R3 => x 0) he
      simp at H
    · rename_i hn
      apply hn
      have H0 := congrArg (fun x:R3 => x 0) he
      have H1 := congrArg (fun x:R3 => x 1) he
      simp at H0 H1
      exact ⟨H1,H0⟩
  have hp : inner ℝ v u=0 := by
    unfold u
    split
    · rename_i h
      simp [PiLp.inner_apply,Fin.sum_univ_three,h.1]
    · simp [PiLp.inner_apply,Fin.sum_univ_three,real_inner_comm]
  refine ⟨⟨‖u‖⁻¹ • u,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩,?_⟩
  change inner ℝ v (‖u‖⁻¹ • u)=0
  rw [real_inner_smul_right,hp,mul_zero]

/-- Actual radius 1/2 sphere is coordinatized by dilation of its unit sphere.
Its induced metric is one quarter of the unit round metric; actual
curve lengths are divided by two, not abstract angular distances. -/
def halfPieceLength (γ : ℝ→UnitPoint R3) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, ‖derivWithin (fun t => (1/2:ℝ) • (γ t:R3)) (Icc a b) t‖

theorem half_piece_length {γ : ℝ→UnitPoint R3} {a b : ℝ}
    (hab : a<b) (hγ : ContDiffOn ℝ 1 (fun t => (γ t:R3)) (Icc a b)) :
    halfPieceLength γ a b=(1/2)*pieceLength γ a b := by
  rw [halfPieceLength,pieceLength,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have HD : HasDerivWithinAt (fun t => (γ t:R3)) (derivWithin (fun t => (γ t:R3)) (Icc a b) t) (Icc a b) t :=
    (hγ.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have H : HasDerivWithinAt (fun t => (1/2:ℝ) • (γ t:R3)) ((1/2:ℝ) • derivWithin (fun t => (γ t:R3)) (Icc a b) t) (Icc a b) t := HD.const_smul (1/2:ℝ)
  change ‖derivWithin (fun t => (1/2:ℝ) • (γ t:R3)) (Icc a b) t‖=_
  rw [H.derivWithin (uniqueDiffOn_Icc hab t ht),norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]

def halfLength {γ : ℝ→UnitPoint R3} {a b : ℝ} : Pieces γ a b→ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail => halfPieceLength γ a b+halfLength tail

theorem half_length_scale {γ : ℝ→UnitPoint R3} {a b : ℝ} (P : Pieces γ a b) :
    halfLength P=(1/2)*length P := by
  induction P with
  | nil => simp [halfLength,length]
  | cons hab hγ tail ih =>
    rw [halfLength,length,half_piece_length hab hγ,ih]
    ring

def baseLengths (p q : UnitPoint R3) : Set ℝ :=
  {L | ∃ (γ : ℝ→UnitPoint R3) (a b : ℝ) (P : Pieces γ a b),
    γ a=p ∧ γ b=q ∧ halfLength P=L}

def baseDistance (p q : UnitPoint R3) : ℝ := sInf (baseLengths p q)

theorem base_distance_formula (p q : UnitPoint R3) :
    baseDistance p q=(1/2)*Real.arccos (inner ℝ (p:R3) (q:R3)) := by
  have H := angle_attained p q (base_orth p)
  obtain ⟨γ,a,b,P,ha,hb,hL⟩ := H
  have hmem : (1/2)*Real.arccos (inner ℝ (p:R3) (q:R3))∈baseLengths p q :=
    ⟨γ,a,b,P,ha,hb,by rw [half_length_scale,hL]⟩
  have lower : ∀ L∈baseLengths p q,(1/2)*Real.arccos (inner ℝ (p:R3) (q:R3))≤L := by
    rintro L ⟨δ,c,d,Q,hc,hd,rfl⟩
    rw [half_length_scale]
    exact mul_le_mul_of_nonneg_left (by simpa [hc,hd] using angle_lower Q) (by norm_num)
  exact le_antisymm (csInf_le ⟨_,lower⟩ hmem) (le_csInf ⟨_,hmem⟩ lower)

theorem angle_double (r : ℝ) (hr : 0≤r) (hr' : r≤1) :
    Real.arccos (2*r^2-1)=2*Real.arccos r := by
  have hθ : Real.arccos r≤Real.pi/2 := by
    rw [←Real.arccos_zero]
    exact Real.arccos_le_arccos hr
  rw [← show Real.cos (2*Real.arccos r)=2*r^2-1 by
    rw [Real.cos_two_mul,Real.cos_arccos (by linarith) hr']]
  exact Real.arccos_cos (by linarith [Real.arccos_nonneg r]) (by linarith)

/-- Math Workspace anchor: h-e83b235c7bbd2eefe
Ex23.1: the actual (finite piecewise C¹ intrinsic round-length) distance to
the entire phase fiber is attained, with the projection-matrix calculation
independently giving the same actual distance on the radius-half sphere. -/
theorem hopf_source_exercise (z w : UnitPoint C2) :
    fiberDistance z w=Real.arccos ‖inner ℂ (z:C2) (w:C2)‖ ∧
    (∃ θ, roundDistance z (phase θ w)=fiberDistance z w) ∧
    (Matrix.trace (hopfMatrix z * hopfMatrix w)).re/2=
      (‖inner ℂ (z:C2) (w:C2)‖^2-1/2)/2 ∧
    baseDistance (hopfUnit z) (hopfUnit w)=fiberDistance z w := by
  obtain ⟨h,ha⟩ := fiber_distance_attained z w
  refine ⟨h,ha,(hopf_trace_inner z w).trans (hopf_inner_identity z w),?_⟩
  rw [base_distance_formula,hopf_unit_inner,angle_double _ (norm_nonneg _) (complex_overlap_bound z w),h]
  ring

end
end MathLibrary.DifferentialGeometry.HopfDistance

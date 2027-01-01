import MathLibrary.ClassicalNumberTheory.GoldenOneOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

namespace MathLibrary.ClassicalNumberTheory
open scoped goldenRatio

private theorem gmU : 1<φ^2 := golden_orbit_root_scale.2.2.2.2.2.2
private theorem gmUp : 0<φ^2 := lt_trans zero_lt_one gmU
private theorem gmS : 2<Real.sqrt 5 := (Real.lt_sqrt (by norm_num : (0:ℝ)≤2)).2 (by norm_num)
private theorem gm_act_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2→ℤ) :
    goldenOrbitAct (M*N) z=goldenOrbitAct M (goldenOrbitAct N z) := by
  simp [goldenOrbitAct,Matrix.SpecialLinearGroup.coe_mul,Matrix.mulVec_mulVec]
private theorem gm_act_one (z : Fin 2→ℤ) : goldenOrbitAct 1 z=z := by
  simp [goldenOrbitAct,Matrix.SpecialLinearGroup.coe_one]
private theorem gm_form_neg (z : Fin 2→ℤ) : goldenOrbitForm (-z)=goldenOrbitForm z := by
  simp [goldenOrbitForm]
private theorem gm_v_neg (z : Fin 2→ℤ) : goldenOrbitV (-z)= -(goldenOrbitV z) := by
  simp only [goldenOrbitV,Pi.neg_apply,Int.cast_neg]; ring
private theorem gm_prod (z : Fin 2→ℤ) (h : goldenOrbitForm z= -1) :
    goldenOrbitU z*goldenOrbitV z= -1 := (golden_orbit_root_coordinates z).1.trans (by exact_mod_cast h)

/-- The actual half-open condition for the original golden equation at norm−1.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
def goldenMinusHalfOpen (z : Fin 2→ℤ) : Prop :=
  goldenOrbitForm z= -1 ∧ 1≤goldenOrbitV z ∧ goldenOrbitV z<φ^2

/-- Original real half-open bounds, including the paired answer's
2/sqrt5≤Y<3/sqrt5<2, and precise integral Y=1.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_half_open_bounds (z : Fin 2→ℤ) (h : goldenMinusHalfOpen z) :
    goldenOrbitU z= -1/goldenOrbitV z ∧
    2/Real.sqrt 5≤(z 1:ℝ) ∧ (z 1:ℝ)<3/Real.sqrt 5 ∧ z 1=1 := by
  let u := goldenOrbitU z
  let v := goldenOrbitV z
  let U := φ^2
  let W := ψ^2
  obtain ⟨hn,hv1,hvU⟩ := h
  have hv1' : 1≤v := hv1
  have hvU' : v<U := hvU
  have hvp : 0<v := by linarith
  have hup : u*v= -1 := gm_prod z hn
  have hEq : u= -1/v := (eq_div_iff hvp.ne').2 hup
  have hd : v-u=Real.sqrt 5*(z 1:ℝ) := (golden_orbit_root_coordinates z).2
  have hUW : U*W=1 := golden_orbit_root_scale.2.2.2.1
  have hsum : U+W=3 := by dsimp [U,W]; rw [Real.goldenRatio_sq,Real.goldenConj_sq]; linarith only [Real.goldenRatio_add_goldenConj]
  have hW : W<1 := by dsimp [W]; rw [Real.goldenConj_sq]; linarith [Real.goldenConj_neg]
  have hp := mul_pos (sub_pos.mpr hvU') (show 0<v-W by linarith)
  have he : (U-v)*(v-W)=3*v-v^2-1 := by
    calc
      _=(U+W)*v-v^2-U*W := by ring
      _=_ := by rw [hsum,hUW]
  rw [he] at hp
  have hlow : 2≤v-u := by
    by_contra hh
    have hm := mul_lt_mul_of_pos_right (lt_of_not_ge hh) hvp
    nlinarith only [hm,hup,sq_nonneg (v-1)]
  have hhigh : v-u<3 := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hvp.le
    nlinarith only [hm,hup,hp]
  have hs : 0<Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hylo : 2/Real.sqrt 5≤(z 1:ℝ) := (div_le_iff₀ hs).2 (by linarith only [hlow,hd,mul_comm (z 1:ℝ) (Real.sqrt 5)])
  have hyhi : (z 1:ℝ)<3/Real.sqrt 5 := (lt_div_iff₀ hs).2 (by linarith only [hhigh,hd,mul_comm (z 1:ℝ) (Real.sqrt 5)])
  have hyp : 0<(z 1:ℝ) := (div_pos (by norm_num) hs).trans_le hylo
  have hy2 : (z 1:ℝ)<2 := hyhi.trans ((div_lt_iff₀ hs).2 (by linarith [gmS]))
  have hy0i : 0<z 1 := by exact_mod_cast hyp
  have hy2i : z 1<2 := by exact_mod_cast hy2
  exact ⟨hEq,hylo,hyhi,by omega⟩

/-- Exact unique actual half-open representative (1,1); the possible (0,1)
has the wrong positive root coordinate smaller than one.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_half_open_iff (z : Fin 2→ℤ) : goldenMinusHalfOpen z ↔ z=![1,1] := by
  constructor
  · intro h
    have hy := (golden_minus_half_open_bounds z h).2.2.2
    obtain ⟨hn,hv,_⟩ := h
    have hx : z 0*(z 0-1)=0 := by
      unfold goldenOrbitForm at hn
      rw [hy] at hn
      nlinarith only [hn]
    have hx1 : z 0=1 := by
      rcases mul_eq_zero.mp hx with hx|hx
      · simp [goldenOrbitV,hx,hy] at hv
        linarith [Real.neg_one_lt_goldenConj]
      · omega
    funext i
    fin_cases i <;> simp [hx1,hy]
  · rintro rfl
    refine ⟨by norm_num [goldenOrbitForm],?_,?_⟩
    · simp only [goldenOrbitV,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_one, mul_one]
      rw [Real.one_sub_goldenRatio]
      exact Real.one_lt_goldenRatio.le
    · simp only [goldenOrbitV,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_one,mul_one]
      rw [Real.one_sub_goldenRatio,Real.goldenRatio_sq]
      linarith

/-- Every original positive-root norm−1 representation is sent to the
actual unique half-open vector by a genuine integer matrix power.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_positive_normalizes (z : Fin 2→ℤ) (hn : goldenOrbitForm z= -1) (hv : 0<goldenOrbitV z) :
    ∃ k : ℤ, goldenOrbitAct (goldenOrbitMatrix^k) z=![1,1] := by
  obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow hv gmU
  have hkpos : 0<(φ^2)^k := zpow_pos gmUp k
  have hlo' : 1≤goldenOrbitV z/(φ^2)^k := (le_div_iff₀ hkpos).2 (by simpa using hlo)
  have hhi' : goldenOrbitV z/(φ^2)^k<φ^2 := (div_lt_iff₀ hkpos).2 (by
    rw [zpow_add₀ gmUp.ne',zpow_one] at hhi
    simpa [mul_comm] using hhi)
  have hvscale : goldenOrbitV (goldenOrbitAct (goldenOrbitMatrix^(-k)) z)=goldenOrbitV z/(φ^2)^k := by
    rw [golden_orbit_power_scale,zpow_neg,div_eq_mul_inv,mul_comm]
  refine ⟨-k,(golden_minus_half_open_iff _).1 ⟨?_,?_,?_⟩⟩
  · rw [golden_orbit_power_preserves,hn]
  · rw [hvscale]; exact hlo'
  · rw [hvscale]; exact hhi'

/-- The complete native signed matrix-power parametrization of the actual
negative-norm golden equation from its single genuine representative.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
noncomputable def goldenMinusPoint (p : Bool×ℤ) : Fin 2→ℤ :=
  if p.1 then -(goldenOrbitAct (goldenOrbitMatrix^p.2) ![1,1]) else goldenOrbitAct (goldenOrbitMatrix^p.2) ![1,1]

/-- Actual norm−1 representations are all and only these points.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_norm_iff (z : Fin 2→ℤ) : goldenOrbitForm z= -1 ↔ ∃ p : Bool×ℤ, goldenMinusPoint p=z := by
  constructor
  · intro hn
    have hp := gm_prod z hn
    have hv : goldenOrbitV z≠0 := by intro hz; rw [hz,mul_zero] at hp; norm_num at hp
    rcases lt_or_gt_of_ne hv with h|h
    · obtain ⟨k,hk⟩ := golden_minus_positive_normalizes (-z) (by rw [gm_form_neg,hn]) (by rw [gm_v_neg]; linarith)
      have hb : goldenOrbitAct (goldenOrbitMatrix^(-k)) (goldenOrbitAct (goldenOrbitMatrix^k) (-z))= -z := by
        rw [←gm_act_mul,←zpow_add,neg_add_cancel,zpow_zero,gm_act_one]
      rw [hk] at hb
      refine ⟨(true,-k),?_⟩
      change -(goldenOrbitAct (goldenOrbitMatrix^(-k)) ![1,1])=z
      rw [hb,neg_neg]
    · obtain ⟨k,hk⟩ := golden_minus_positive_normalizes z hn h
      have hb : goldenOrbitAct (goldenOrbitMatrix^(-k)) (goldenOrbitAct (goldenOrbitMatrix^k) z)=z := by
        rw [←gm_act_mul,←zpow_add,neg_add_cancel,zpow_zero,gm_act_one]
      rw [hk] at hb
      exact ⟨(false,-k),hb⟩
  · rintro ⟨⟨ε,k⟩,rfl⟩
    cases ε
    · change goldenOrbitForm (goldenOrbitAct (goldenOrbitMatrix^k) ![1,1])= -1
      rw [golden_orbit_power_preserves]; norm_num [goldenOrbitForm]
    · change goldenOrbitForm (-(goldenOrbitAct (goldenOrbitMatrix^k) ![1,1]))= -1
      rw [gm_form_neg,golden_orbit_power_preserves]; norm_num [goldenOrbitForm]

private theorem gm_vpoint (ε : Bool) (k : ℤ) :
    goldenOrbitV (goldenMinusPoint (ε,k))=(if ε then -((φ^2)^k) else (φ^2)^k)*φ := by
  have hbase : goldenOrbitV (![1,1]:Fin 2→ℤ)=φ := by
    simp only [goldenOrbitV,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_one,mul_one]
    exact Real.one_sub_goldenRatio
  cases ε
  · change goldenOrbitV (goldenOrbitAct (goldenOrbitMatrix^k) ![1,1])=(φ^2)^k*φ
    rw [golden_orbit_power_scale,hbase]
  · change goldenOrbitV (-(goldenOrbitAct (goldenOrbitMatrix^k) ![1,1]))= -((φ^2)^k)*φ
    rw [gm_v_neg,golden_orbit_power_scale,hbase,neg_mul]

/-- Each sign and integer exponent gives a different actual vector.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_point_injective : Function.Injective goldenMinusPoint := by
  rintro ⟨ε,k⟩ ⟨δ,l⟩ h
  have he := congrArg goldenOrbitV h
  rw [gm_vpoint,gm_vpoint] at he
  have h := mul_right_cancel₀ Real.goldenRatio_ne_zero he
  have hk := zpow_pos gmUp k
  have hl := zpow_pos gmUp l
  have hi := zpow_right_injective₀ gmUp (ne_of_gt gmU)
  cases ε <;> cases δ
  · exact Prod.ext rfl (hi h)
  · change (φ^2)^k= -((φ^2)^l) at h
    linarith
  · change -((φ^2)^k)=(φ^2)^l at h
    linarith
  · change -((φ^2)^k)= -((φ^2)^l) at h
    exact Prod.ext rfl (hi (neg_inj.mp h))

/-- The actual unsigned root coordinates at exponent k, respectively
φU^k and ψU^(-k), thus opposite signs at every exponent.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_root_powers (k : ℤ) :
    goldenOrbitV (goldenMinusPoint (false,k))=(φ^2)^k*φ ∧
    goldenOrbitU (goldenMinusPoint (false,k))=(φ^2)^(-k)*ψ := by
  have hv := gm_vpoint false k
  change goldenOrbitV (goldenMinusPoint (false,k))=(φ^2)^k*φ at hv
  have hn := (golden_minus_norm_iff _).2 ⟨(false,k),rfl⟩
  have hp := gm_prod _ hn
  have hvp : 0<goldenOrbitV (goldenMinusPoint (false,k)) := by rw [hv]; exact mul_pos (zpow_pos gmUp _) Real.goldenRatio_pos
  have he : ((φ^2)^(-k)*ψ)*goldenOrbitV (goldenMinusPoint (false,k))= -1 := by
    rw [hv,zpow_neg]
    calc
      _=((φ^2)^k)⁻¹*(φ^2)^k*(ψ*φ) := by ring
      _=_ := by rw [inv_mul_cancel₀ (zpow_pos gmUp k).ne',one_mul,Real.goldenConj_mul_goldenRatio]
  exact ⟨hv,mul_right_cancel₀ hvp.ne' (hp.trans he.symm)⟩

private theorem gm_inverse_x (z : Fin 2→ℤ) :
    Real.sqrt 5*(z 0:ℝ)=φ*goldenOrbitV z-ψ*goldenOrbitU z := by
  unfold goldenOrbitV goldenOrbitU
  rw [←Real.goldenRatio_sub_goldenConj]
  ring

/-- For the original negative-norm branch, Y is always positive at positive
root sign. The exact first-coordinate numerator is U^(k+1)−U^(-(k+1)).
Hence the first quadrant occurs exactly for that sign and k≥0; the negative
norm does not lose the infinite positive direction.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_quadrant_iff (p : Bool×ℤ) :
    (0<goldenMinusPoint p 0 ∧ 0<goldenMinusPoint p 1) ↔ p.1=false ∧ 0≤p.2 := by
  rcases p with ⟨ε,k⟩
  let z := goldenMinusPoint (false,k)
  have hv : goldenOrbitV z=(φ^2)^k*φ := (golden_minus_root_powers k).1
  have hu : goldenOrbitU z=(φ^2)^(-k)*ψ := (golden_minus_root_powers k).2
  have hvp : 0<goldenOrbitV z := by rw [hv]; exact mul_pos (zpow_pos gmUp _) Real.goldenRatio_pos
  have hup : goldenOrbitU z<0 := by rw [hu]; exact mul_neg_of_pos_of_neg (zpow_pos gmUp _) Real.goldenConj_neg
  have hd := (golden_orbit_root_coordinates z).2
  have hy : 0<(z 1:ℝ) := by
    by_contra hh
    have hm := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 5) (le_of_not_gt hh)
    linarith only [hm,hd,hvp,hup]
  have hyi : 0<z 1 := by exact_mod_cast hy
  have hx : Real.sqrt 5*(z 0:ℝ)=(φ^2)^(k+1)-(φ^2)^(-(k+1)) := by
    rw [gm_inverse_x,hv,hu]
    have h1 : φ*((φ^2)^k*φ)=(φ^2)^(k+1) := by rw [zpow_add₀ gmUp.ne',zpow_one]; ring
    have h2 : ψ*((φ^2)^(-k)*ψ)=(φ^2)^(-(k+1)) := by
      rw [show -(k+1)= -k+(-1) by omega,zpow_add₀ gmUp.ne',zpow_neg_one,←golden_orbit_root_scale.2.2.2.2.1]
      ring
    rw [h1,h2]
  have hxp : 0<z 0 ↔ 0≤k := by
    have hh : 0<(z 0:ℝ) ↔ (φ^2)^(-(k+1))<(φ^2)^(k+1) := by
      constructor
      · intro h
        have hm := mul_pos (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<5)) h
        linarith only [hm,hx]
      · intro h
        by_contra hh
        have hm := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 5) (le_of_not_gt hh)
        linarith only [hm,h,hx]
    have hm := (zpow_right_strictMono₀ gmU).lt_iff_lt (a:= -(k+1)) (b:=k+1)
    constructor
    · intro hi
      have hir : 0<(z 0:ℝ) := by exact_mod_cast hi
      have hn := hm.1 (hh.1 hir)
      omega
    · intro hi
      have hir := hh.2 (hm.2 (by omega))
      exact_mod_cast hir
  cases ε
  · change (0<z 0 ∧ 0<z 1) ↔ false=false ∧ 0≤k
    exact ⟨fun h=>⟨rfl,hxp.1 h.1⟩,fun h=>⟨hxp.2 h.2,hyi⟩⟩
  · have he : goldenMinusPoint (true,k)= -z := rfl
    rw [he]
    change (0< -(z 0) ∧ 0< -(z 1)) ↔ true=false ∧ 0≤k
    constructor
    · rintro ⟨_,h⟩; omega
    · rintro ⟨h,_⟩; cases h

private theorem gm_phi_conj_bounds : (1:ℝ)/2< -ψ ∧ -ψ<1 := by
  have hprod : φ*(-ψ)=1 := by norm_num [mul_neg,Real.goldenRatio_mul_goldenConj]
  have hlow : (1:ℝ)/2< -ψ := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hh) Real.goldenRatio_pos.le
    linarith [Real.goldenRatio_lt_two]
  exact ⟨hlow,by linarith [Real.neg_one_lt_goldenConj]⟩

private theorem gm_height_unsigned (k : ℤ) :
    (φ^2)^|k|/6≤max |(goldenMinusPoint (false,k) 0:ℝ)| |(goldenMinusPoint (false,k) 1:ℝ)| ∧
      max |(goldenMinusPoint (false,k) 0:ℝ)| |(goldenMinusPoint (false,k) 1:ℝ)|≤4*(φ^2)^|k| := by
  let z := goldenMinusPoint (false,k)
  let a := (φ^2)^|k|
  let H := max |(z 0:ℝ)| |(z 1:ℝ)|
  let u := goldenOrbitU z
  let v := goldenOrbitV z
  have hA : 0<a := zpow_pos gmUp _
  have hH : 0≤H := (abs_nonneg (z 0:ℝ)).trans (le_max_left _ _)
  have hv : v=(φ^2)^k*φ := (golden_minus_root_powers k).1
  have hu : u=(φ^2)^(-k)*ψ := (golden_minus_root_powers k).2
  have hvp : 0<v := by rw [hv]; exact mul_pos (zpow_pos gmUp _) Real.goldenRatio_pos
  have hup : u<0 := by rw [hu]; exact mul_neg_of_pos_of_neg (zpow_pos gmUp _) Real.goldenConj_neg
  have hk1 : (φ^2)^k≤a := zpow_le_zpow_right₀ gmU.le (le_abs_self k)
  have hk2 : (φ^2)^(-k)≤a := zpow_le_zpow_right₀ gmU.le (neg_le_abs k)
  have hneg : -u=(φ^2)^(-k)*(-ψ) := by rw [hu,mul_neg]
  have hvhi : v≤2*a := by
    rw [hv]
    exact (mul_le_mul_of_nonneg_right hk1 Real.goldenRatio_pos.le).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le hA.le)
  have huhi : -u≤2*a := by
    rw [hneg]
    exact (mul_le_mul_of_nonneg_right hk2 (by linarith [gm_phi_conj_bounds.1])).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith [gm_phi_conj_bounds.2]) hA.le)
  have hxH := abs_le.mp (show |(z 0:ℝ)|≤H from le_max_left _ _)
  have hyH := abs_le.mp (show |(z 1:ℝ)|≤H from le_max_right _ _)
  have hvH : v≤3*H := by
    have h1 := mul_le_mul_of_nonneg_left hyH.2 (by linarith [gm_phi_conj_bounds.1] : 0≤ -ψ)
    have h2 := mul_le_mul_of_nonneg_right gm_phi_conj_bounds.2.le hH
    dsimp [v,goldenOrbitV]
    linarith only [h1,h2,hxH.2,hH]
  have huH : -u≤3*H := by
    have h1 := mul_le_mul_of_nonneg_left hyH.2 Real.goldenRatio_pos.le
    have h2 := mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le hH
    dsimp [u,goldenOrbitU]
    linarith only [h1,h2,hxH.1]
  have hlow : a/2≤3*H := by
    by_cases hk : 0≤k
    · have he : a=(φ^2)^k := by dsimp [a]; rw [abs_of_nonneg hk]
      rw [he]
      have h1 := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤φ by linarith [Real.one_lt_goldenRatio]) (zpow_pos gmUp k).le
      rw [←hv] at h1
      linarith only [h1,hvH]
    · have he : a=(φ^2)^(-k) := by dsimp [a]; rw [abs_of_neg (lt_of_not_ge hk)]
      rw [he]
      have h1 := mul_le_mul_of_nonneg_left gm_phi_conj_bounds.1.le (zpow_pos gmUp (-k)).le
      rw [←hneg] at h1
      linarith only [h1,huH]
  have hxx := gm_inverse_x z
  change Real.sqrt 5*(z 0:ℝ)=φ*v-ψ*u at hxx
  have hyy := (golden_orbit_root_coordinates z).2
  change v-u=Real.sqrt 5*(z 1:ℝ) at hyy
  have hpv : φ*v≤4*a := by
    have h1 := mul_le_mul_of_nonneg_left hvhi Real.goldenRatio_pos.le
    have h2 := mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le hA.le
    linarith only [h1,h2]
  have hpu : ψ*u≤2*a := by
    have h1 := mul_le_mul_of_nonneg_left huhi (by linarith [gm_phi_conj_bounds.1] : 0≤ -ψ)
    have h2 := mul_le_mul_of_nonneg_right gm_phi_conj_bounds.2.le hA.le
    linarith only [h1,h2]
  have h1 : 0≤φ*v := mul_nonneg Real.goldenRatio_pos.le hvp.le
  have h2 : 0≤ψ*u := mul_nonneg_of_nonpos_of_nonpos Real.goldenConj_neg.le hup.le
  have hSx : Real.sqrt 5*|(z 0:ℝ)|≤4*a := by
    rw [←abs_of_nonneg (Real.sqrt_nonneg 5),←abs_mul,hxx]
    apply abs_le.mpr
    constructor <;> linarith only [hpv,hpu,h1,h2,hA]
  have hSy : Real.sqrt 5*|(z 1:ℝ)|≤4*a := by
    rw [←abs_of_nonneg (Real.sqrt_nonneg 5),←abs_mul,←hyy]
    apply abs_le.mpr
    constructor <;> linarith only [hvhi,huhi,hvp,hup,hA]
  have hx : |(z 0:ℝ)|≤4*a := by
    have hm := mul_le_mul_of_nonneg_right gmS.le (abs_nonneg (z 0:ℝ))
    linarith only [hm,hSx,hA]
  have hy : |(z 1:ℝ)|≤4*a := by
    have hm := mul_le_mul_of_nonneg_right gmS.le (abs_nonneg (z 1:ℝ))
    linarith only [hm,hSy,hA]
  exact ⟨by change a/6≤H; linarith only [hlow],max_le hx hy⟩

/-- Uniform exponential bounds on the actual original coordinate height for
both signs of every integer matrix exponent, from the true inverse roots.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_height (p : Bool×ℤ) :
    (φ^2)^|p.2|/6≤max |(goldenMinusPoint p 0:ℝ)| |(goldenMinusPoint p 1:ℝ)| ∧
      max |(goldenMinusPoint p 0:ℝ)| |(goldenMinusPoint p 1:ℝ)|≤4*(φ^2)^|p.2| := by
  rcases p with ⟨ε,k⟩
  cases ε
  · exact gm_height_unsigned k
  · have he : goldenMinusPoint (true,k)= -(goldenMinusPoint (false,k)) := rfl
    rw [he]
    simpa only [Pi.neg_apply,Int.cast_neg,abs_neg] using gm_height_unsigned k

private noncomputable def gml (R : ℝ) : ℤ := ⌊Real.log (R/4)/Real.log (φ^2)⌋
private noncomputable def gmh (R : ℝ) : ℤ := ⌊Real.log (6*R)/Real.log (φ^2)⌋
private theorem gmr_nonneg (R : ℝ) (hR : 4≤R) : 0≤gml R ∧ 0≤gmh R := by
  exact ⟨Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos gmU).le),
    Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos gmU).le)⟩
private theorem gmr_iff (k : ℤ) (r : ℝ) (hr : 0<r) :
    k≤⌊Real.log r/Real.log (φ^2)⌋ ↔ (φ^2)^k≤r := by
  rw [←Real.log_le_log_iff (zpow_pos gmUp _) hr,Real.log_zpow,Int.le_floor,le_div_iff₀ (Real.log_pos gmU)]
private theorem gmr_low (R : ℝ) (hR : 4≤R) (p : Bool×ℤ) (hp : |p.2|≤gml R) :
    |(goldenMinusPoint p 0:ℝ)|≤R ∧ |(goldenMinusPoint p 1:ℝ)|≤R := by
  have hl := (gmr_iff _ _ (show 0<R/4 by linarith)).1 hp
  have hh := (golden_minus_height p).2
  have he : max |(goldenMinusPoint p 0:ℝ)| |(goldenMinusPoint p 1:ℝ)|≤R := by linarith only [hl,hh]
  exact max_le_iff.mp he
private theorem gmr_high (R : ℝ) (hR : 4≤R) (p : Bool×ℤ)
    (hp : |(goldenMinusPoint p 0:ℝ)|≤R ∧ |(goldenMinusPoint p 1:ℝ)|≤R) : |p.2|≤gmh R := by
  apply (gmr_iff _ _ (show 0<6*R by linarith)).2
  have hh := (golden_minus_height p).1
  have hp' := max_le_iff.mpr hp
  linarith only [hp',hh]
private noncomputable def gmrange (m : ℤ) : Finset (Bool×ℤ) := Finset.univ ×ˢ Finset.Icc (-m) m
private noncomputable def gmqpoint (k : ℤ) : Fin 2→ℤ := goldenMinusPoint (false,k)
private theorem gmq_inj : Function.Injective gmqpoint := by
  intro k l h
  change goldenMinusPoint (false,k)=goldenMinusPoint (false,l) at h
  exact congrArg Prod.snd (golden_minus_point_injective h)
private theorem gmrange_card (m : ℤ) (hm : 0≤m) : ((gmrange m).card:ℤ)=4*m+2 := by
  unfold gmrange
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool,Int.natCast_mul]
  rw [Int.card_Icc_of_le (-m) m (by omega)]
  ring
private theorem gmqrange_card (m : ℤ) (hm : 0≤m) : ((Finset.Icc (0:ℤ) m).card:ℤ)=m+1 := by
  rw [Int.card_Icc_of_le 0 m (by omega),sub_zero]

/-- Actual finite vectors in the box (constructed with the upper exponent
range and the true coordinate test, not a fabricated count expression).
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
noncomputable def goldenMinusBox (R : ℝ) : Finset (Fin 2→ℤ) := by
  classical
  exact ((gmrange (gmh R)).image goldenMinusPoint).filter (fun z=>|(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R)

/-- Actual first-quadrant finite vector set, with the proved positive
sign and nonnegative exponent range.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
noncomputable def goldenMinusQuadrant (R : ℝ) : Finset (Fin 2→ℤ) := by
  classical
  exact ((Finset.Icc 0 (gmh R)).image gmqpoint).filter (fun z=>|(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R)

/-- Exact original box membership over the entire integer plane.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_box_membership (R : ℝ) (hR : 4≤R) (z : Fin 2→ℤ) :
    z∈goldenMinusBox R ↔ goldenOrbitForm z= -1 ∧ |(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R := by
  classical
  unfold goldenMinusBox
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h,hx,hy⟩
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
    exact ⟨(golden_minus_norm_iff _).2 ⟨p,he⟩,hx,hy⟩
  · rintro ⟨hn,hx,hy⟩
    obtain ⟨⟨ε,k⟩,rfl⟩ := (golden_minus_norm_iff _).1 hn
    have hh := abs_le.mp (gmr_high R hR (ε,k) ⟨hx,hy⟩)
    exact ⟨Finset.mem_image.mpr ⟨(ε,k),by simpa [gmrange] using hh,rfl⟩,hx,hy⟩

/-- The exact strict first-quadrant condition on actual original vectors.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_quadrant_membership (R : ℝ) (hR : 4≤R) (z : Fin 2→ℤ) :
    z∈goldenMinusQuadrant R ↔ z∈goldenMinusBox R ∧ 0<z 0 ∧ 0<z 1 := by
  classical
  unfold goldenMinusQuadrant
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hm,hx,hy⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hm
    have hn := (golden_minus_norm_iff (gmqpoint k)).2 ⟨(false,k),rfl⟩
    have hpos := (golden_minus_quadrant_iff (false,k)).2 ⟨rfl,(Finset.mem_Icc.mp hk).1⟩
    exact ⟨(golden_minus_box_membership R hR _).2 ⟨hn,hx,hy⟩,hpos⟩
  · rintro ⟨hz,hx,hy⟩
    obtain ⟨hn,hbx,hby⟩ := (golden_minus_box_membership R hR z).1 hz
    obtain ⟨⟨ε,k⟩,rfl⟩ := (golden_minus_norm_iff _).1 hn
    obtain ⟨hs,hk0⟩ := (golden_minus_quadrant_iff (ε,k)).1 ⟨hx,hy⟩
    change ε=false at hs
    subst ε
    have hk := gmr_high R hR (false,k) ⟨hbx,hby⟩
    have hkl : k≤gmh R := (le_abs_self k).trans hk
    exact ⟨Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk0,hkl⟩,rfl⟩,hbx,hby⟩

/-- The true finite set cardinalities are between actual integer exponent
interval cardinalities. Two directions and two signs in the whole box,
one positive direction and sign in the first quadrant.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_count_sandwich (R : ℝ) (hR : 4≤R) :
    4*gml R+2≤((goldenMinusBox R).card:ℤ) ∧ ((goldenMinusBox R).card:ℤ)≤4*gmh R+2 ∧
    gml R+1≤((goldenMinusQuadrant R).card:ℤ) ∧ ((goldenMinusQuadrant R).card:ℤ)≤gmh R+1 := by
  classical
  obtain ⟨hl,hh⟩ := gmr_nonneg R hR
  have hs : (gmrange (gml R)).image goldenMinusPoint ⊆ goldenMinusBox R := by
    intro z hz
    obtain ⟨⟨ε,k⟩,hk,rfl⟩ := Finset.mem_image.mp hz
    have hkv : -gml R≤k ∧ k≤gml R := by simpa [gmrange] using hk
    exact (golden_minus_box_membership R hR _).2 ⟨(golden_minus_norm_iff _).2 ⟨(ε,k),rfl⟩,gmr_low R hR _ (abs_le.mpr hkv)⟩
  have hsq : (Finset.Icc 0 (gml R)).image gmqpoint ⊆ goldenMinusQuadrant R := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    have hkv := Finset.mem_Icc.mp hk
    have hka : |k|≤gml R := by rw [abs_of_nonneg hkv.1]; exact hkv.2
    have hn := (golden_minus_norm_iff (gmqpoint k)).2 ⟨(false,k),rfl⟩
    have hb := (golden_minus_box_membership R hR _).2 ⟨hn,gmr_low R hR (false,k) hka⟩
    have hpos := (golden_minus_quadrant_iff (false,k)).2 ⟨rfl,hkv.1⟩
    exact (golden_minus_quadrant_membership R hR _).2 ⟨hb,hpos⟩
  have h1 := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ golden_minus_point_injective] at h1
  have h2 : (goldenMinusBox R).card≤(gmrange (gmh R)).card := by
    unfold goldenMinusBox
    exact (Finset.card_filter_le ((gmrange (gmh R)).image goldenMinusPoint) (fun z=>|(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R)).trans_eq (Finset.card_image_of_injective _ golden_minus_point_injective)
  have h3 := Finset.card_le_card hsq
  rw [Finset.card_image_of_injective _ gmq_inj] at h3
  have h4 : (goldenMinusQuadrant R).card≤(Finset.Icc 0 (gmh R)).card := by
    unfold goldenMinusQuadrant
    exact (Finset.card_filter_le ((Finset.Icc 0 (gmh R)).image gmqpoint) (fun z=>|(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R)).trans_eq (Finset.card_image_of_injective _ gmq_inj)
  have h1' : ((gmrange (gml R)).card:ℤ)≤((goldenMinusBox R).card:ℤ) := by exact_mod_cast h1
  have h2' : ((goldenMinusBox R).card:ℤ)≤((gmrange (gmh R)).card:ℤ) := by exact_mod_cast h2
  have h3' : ((Finset.Icc 0 (gml R)).card:ℤ)≤((goldenMinusQuadrant R).card:ℤ) := by exact_mod_cast h3
  have h4' : ((goldenMinusQuadrant R).card:ℤ)≤((Finset.Icc 0 (gmh R)).card:ℤ) := by exact_mod_cast h4
  rw [gmrange_card _ hl] at h1'
  rw [gmrange_card _ hh] at h2'
  rw [gmqrange_card _ hl] at h3'
  rw [gmqrange_card _ hh] at h4'
  exact ⟨h1',h2',h3',h4'⟩

/-- The source's two logarithmic main terms with a single explicit uniform
bounded error, from the actual finite sets, for every real R≥4. No general
representation-counting theorem is assumed.
Math Workspace anchor: h-0cbc8c1d8bc18618 -/
theorem golden_minus_log_main_terms (R : ℝ) (hR : 4≤R) :
    let C := 4*(1+Real.log 4/Real.log (φ^2)+Real.log 6/Real.log (φ^2))+2
    |((goldenMinusBox R).card:ℝ)-4*Real.log R/Real.log (φ^2)|≤C ∧
    |((goldenMinusQuadrant R).card:ℝ)-Real.log R/Real.log (φ^2)|≤C := by
  have hRp : 0<R := by linarith
  let L := Real.log R/Real.log (φ^2)
  let D := Real.log 4/Real.log (φ^2)
  let E := Real.log 6/Real.log (φ^2)
  have hD : 0≤D := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos gmU).le
  have hE : 0≤E := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos gmU).le
  have hlo : L-D<(gml R:ℝ)+1 := by
    have h := Int.lt_floor_add_one (Real.log (R/4)/Real.log (φ^2))
    change Real.log (R/4)/Real.log (φ^2)<(gml R:ℝ)+1 at h
    rw [Real.log_div hRp.ne' (by norm_num : (4:ℝ)≠0),sub_div] at h
    exact h
  have hhi : (gmh R:ℝ)≤L+E := by
    have h := Int.floor_le (Real.log (6*R)/Real.log (φ^2))
    change (gmh R:ℝ)≤Real.log (6*R)/Real.log (φ^2) at h
    rw [Real.log_mul (by norm_num : (6:ℝ)≠0) hRp.ne',add_div] at h
    change (gmh R:ℝ)≤E+L at h
    linarith only [h]
  obtain ⟨ha,hb,hc,hd⟩ := golden_minus_count_sandwich R hR
  have ha' : 4*(gml R:ℝ)+2≤((goldenMinusBox R).card:ℝ) := by exact_mod_cast ha
  have hb' : ((goldenMinusBox R).card:ℝ)≤4*(gmh R:ℝ)+2 := by exact_mod_cast hb
  have hc' : (gml R:ℝ)+1≤((goldenMinusQuadrant R).card:ℝ) := by exact_mod_cast hc
  have hd' : ((goldenMinusQuadrant R).card:ℝ)≤(gmh R:ℝ)+1 := by exact_mod_cast hd
  have he : 4*Real.log R/Real.log (φ^2)=4*L := by dsimp [L]; ring
  dsimp only
  rw [he]
  change |((goldenMinusBox R).card:ℝ)-4*L|≤4*(1+D+E)+2 ∧
    |((goldenMinusQuadrant R).card:ℝ)-L|≤4*(1+D+E)+2
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ha',hb',hc',hd',hlo,hhi,hD,hE]

#check goldenMinusHalfOpen
#print axioms goldenMinusHalfOpen
#check golden_minus_half_open_bounds
#print axioms golden_minus_half_open_bounds
#check golden_minus_half_open_iff
#print axioms golden_minus_half_open_iff
#check golden_minus_positive_normalizes
#print axioms golden_minus_positive_normalizes
#check goldenMinusPoint
#print axioms goldenMinusPoint
#check golden_minus_norm_iff
#print axioms golden_minus_norm_iff
#check golden_minus_point_injective
#print axioms golden_minus_point_injective
#check golden_minus_root_powers
#print axioms golden_minus_root_powers
#check golden_minus_quadrant_iff
#print axioms golden_minus_quadrant_iff
#check golden_minus_height
#print axioms golden_minus_height
#check goldenMinusBox
#print axioms goldenMinusBox
#check goldenMinusQuadrant
#print axioms goldenMinusQuadrant
#check golden_minus_box_membership
#print axioms golden_minus_box_membership
#check golden_minus_quadrant_membership
#print axioms golden_minus_quadrant_membership
#check golden_minus_count_sandwich
#print axioms golden_minus_count_sandwich
#check golden_minus_log_main_terms
#print axioms golden_minus_log_main_terms

end MathLibrary.ClassicalNumberTheory

import MathLibrary.ClassicalNumberTheory.PellOneLogCount
import MathLibrary.ClassicalNumberTheory.PellMinusOneOrbit
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.GCD

namespace MathLibrary.ClassicalNumberTheory

/-- Original two variable form and the actual root coordinates of norm seven.
Math Workspace anchor: h-351a7b2494b83aa3 -/
def pellSevenForm (z : Fin 2→ℤ) : ℤ := z 0^2-2*z 1^2

private noncomputable def sv (z : Fin 2→ℤ) : ℝ := pellTwoRootV (z 0) (z 1)
private noncomputable def su (z : Fin 2→ℤ) : ℝ := pellTwoRootU (z 0) (z 1)
private theorem sU : 1<pellCountU := by unfold pellCountU; linarith [Real.sqrt_nonneg 2]
private theorem sUp : 0<pellCountU := lt_trans zero_lt_one sU
private theorem s2p : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
private theorem s7p : 0<Real.sqrt 7 := Real.sqrt_pos.2 (by norm_num)
private theorem s2b : 1<Real.sqrt 2 ∧ Real.sqrt 2<3/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  constructor
  · by_contra hh
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh)) (show 0≤1+Real.sqrt 2 by linarith [s2p])
    nlinarith only [hm,h]
  · by_contra hh
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh)) (show 0≤Real.sqrt 2+3/2 by linarith [s2p])
    nlinarith only [hm,h]
private theorem s7b : 2<Real.sqrt 7 ∧ Real.sqrt 7<3 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  constructor
  · by_contra hh
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh)) (show 0≤2+Real.sqrt 7 by linarith [s7p])
    nlinarith only [hm,h]
  · by_contra hh
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hh)) (show 0≤Real.sqrt 7+3 by linarith [s7p])
    nlinarith only [hm,h]

private theorem sv_prod (z : Fin 2→ℤ) (h : pellSevenForm z=7) : su z*sv z=7 := by
  have hh : (z 0:ℝ)^2-2*(z 1:ℝ)^2=7 := by exact_mod_cast h
  exact (pell_two_actual_root_coordinates (z 0) (z 1)).1.trans hh
private theorem sv_diff (z : Fin 2→ℤ) : sv z-su z=2*Real.sqrt 2*(z 1:ℝ) :=
  (pell_two_actual_root_coordinates (z 0) (z 1)).2
private theorem sv_sum (z : Fin 2→ℤ) : sv z+su z=2*(z 0:ℝ) := by
  unfold sv su pellTwoRootV pellTwoRootU; ring
private theorem sv_neg (z : Fin 2→ℤ) : sv (-z)= -(sv z) := by
  simp only [sv,pellTwoRootV,Pi.neg_apply,Int.cast_neg]; ring
private theorem sf_neg (z : Fin 2→ℤ) : pellSevenForm (-z)=pellSevenForm z := by simp [pellSevenForm]
private theorem sa_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2→ℤ) :
    integerOrbitAct (M*N) z=integerOrbitAct M (integerOrbitAct N z) := by
  simp [integerOrbitAct,Matrix.SpecialLinearGroup.coe_mul,Matrix.mulVec_mulVec]
private theorem sa_one (z : Fin 2→ℤ) : integerOrbitAct 1 z=z := by
  simp [integerOrbitAct,Matrix.SpecialLinearGroup.coe_one]
private theorem sa_neg (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2→ℤ) :
    integerOrbitAct M (-z)= -(integerOrbitAct M z) := by simp [integerOrbitAct,Matrix.mulVec_neg]
private theorem sv_step (z : Fin 2→ℤ) :
    integerOrbitRoot (-Real.sqrt 2) (integerOrbitAct pellTwoOrbitGenerator z)=
      pellCountU*integerOrbitRoot (-Real.sqrt 2) z := by
  have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> simp
  have h := (pell_two_basic_root_scaling (z 0) (z 1)).2
  rw [←hz] at h
  simpa [integerOrbitRoot,integerOrbitAct,pellCountU,pellTwoRootV,mul_comm] using h
private theorem sv_eq (z : Fin 2→ℤ) : sv z=integerOrbitRoot (-Real.sqrt 2) z := by
  simp [sv,pellTwoRootV,integerOrbitRoot,mul_comm]
private theorem sv_pow (k : ℤ) (z : Fin 2→ℤ) :
    sv (integerOrbitAct (pellTwoOrbitGenerator^k) z)=pellCountU^k*sv z := by
  rw [sv_eq,sv_eq,integer_orbit_root_zpow _ _ _ sU sv_step]
private theorem sf_pow (k : ℤ) (z : Fin 2→ℤ) :
    pellSevenForm (integerOrbitAct (pellTwoOrbitGenerator^k) z)=pellSevenForm z := by
  have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> simp
  let r := (pellTwoBase^k).x
  let s := (pellTwoBase^k).y
  have hn : r^2-2*s^2=1 := (pellTwoBase^k).prop
  unfold integerOrbitAct
  rw [pell_two_orbit_power_matrix]
  conv_lhs => rw [hz]
  simp [pellSevenForm,pellTwoStabilizer,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  change (r*z 0+2*s*z 1)^2-2*(s*z 0+r*z 1)^2=z 0^2-2*z 1^2
  linear_combination (z 0^2-2*z 1^2)*hn

/-- The exact original half-open condition. Both roots must correspond to
actual integer coordinates and the actual represented value seven.
Math Workspace anchor: h-351a7b2494b83aa3 -/
def pellSevenHalfOpen (z : Fin 2→ℤ) : Prop :=
  pellSevenForm z=7 ∧ Real.sqrt 7≤sv z ∧ sv z<pellCountU*Real.sqrt 7

/-- Original half-open interval bounds and positivity of the first integer
coordinate. The actual finite search is over only 0≤Y<6 and 0<X<8.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_half_open_bound (z : Fin 2→ℤ) (h : pellSevenHalfOpen z) :
    0≤z 1 ∧ z 1<6 ∧ 0<z 0 ∧ z 0<8 := by
  let u := su z
  let v := sv z
  let s := Real.sqrt 2
  let t := Real.sqrt 7
  let U := pellCountU
  let W := 3-2*s
  obtain ⟨hn,hv0,hvU⟩ := h
  have hv1 : t≤v := hv0
  have hv2 : v<U*t := hvU
  have ht : 0<t := s7p
  have hs : 0<s := s2p
  have ht2 : t^2=7 := Real.sq_sqrt (by norm_num)
  have hs2 : s^2=2 := Real.sq_sqrt (by norm_num)
  have hvp : 0<v := ht.trans_le hv1
  have hpr : u*v=7 := sv_prod z hn
  have hup : 0<u := by
    by_contra hh
    have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hvp.le
    linarith
  have hUW : U*W=1 := by dsimp [U,W,pellCountU]; nlinarith only [hs2]
  have hWp : 0<W := by dsimp [W]; linarith [s2b.2]
  have hut : u≤t := by
    by_contra hh
    have hm := mul_lt_mul_of_pos_right (lt_of_not_ge hh) ht
    have hn := mul_le_mul_of_nonneg_left hv1 hup.le
    nlinarith only [hm,hn,hpr,ht2]
  have hWt : W*t<u := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hvp.le
    have hf := mul_lt_mul_of_pos_left hv2 (mul_pos hWp ht)
    have he : (W*t)*(U*t)=7 := by calc
      _ = (U*W)*t^2 := by ring
      _ = _ := by rw [hUW,ht2,one_mul]
    linarith only [hm,hf,he,hpr]
  have hgap : U*t-W*t=4*s*t := by dsimp [U,W,pellCountU]; ring
  have hd : v-u=2*s*(z 1:ℝ) := sv_diff z
  have hlo : 0≤v-u := by linarith
  have hhi : v-u<4*s*t := by linarith only [hv2,hWt,hgap]
  have hy0 : (0:ℝ)≤(z 1:ℝ) := by
    by_contra hh
    have hm := mul_neg_of_pos_of_neg (show 0<2*s by positivity) (lt_of_not_ge hh)
    linarith only [hm,hlo,hd]
  have hy1 : (z 1:ℝ)<2*t := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hh) (show 0≤2*s by positivity)
    nlinarith only [hm,hhi,hd]
  have hy6 : (z 1:ℝ)<6 := by linarith [s7b.2]
  have hx0 : (0:ℝ)<(z 0:ℝ) := by have he := sv_sum z; change v+u=2*(z 0:ℝ) at he; linarith
  have hyi : 0≤z 1 := by exact_mod_cast hy0
  have hyj : z 1<6 := by exact_mod_cast hy6
  have hxi : 0<z 0 := by exact_mod_cast hx0
  have hy2 : z 1^2≤25 := by
    change z 1^2≤(5:ℤ)^2
    apply sq_le_sq.mpr
    rw [abs_of_nonneg hyi]
    norm_num
    omega
  have hx2 : z 0^2≤57 := by unfold pellSevenForm at hn; nlinarith only [hn,hy2]
  have hx8 : z 0<8 := by
    by_contra hh
    have he : (8:ℤ)^2≤z 0^2 := sq_le_sq.mpr (by rw [abs_of_pos hxi]; norm_num; omega)
    nlinarith only [he,hx2]
  exact ⟨hyi,hyj,hxi,hx8⟩

/-- Exactly the two source representatives, no surrogate branches.
Math Workspace anchor: h-351a7b2494b83aa3 -/
def pellSevenRep (i : Bool) : Fin 2→ℤ := if i then ![5,3] else ![3,1]

/-- Exact half-open enumeration of the actual two distinct representatives.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_half_open_iff (z : Fin 2→ℤ) : pellSevenHalfOpen z ↔ ∃ i : Bool, z=pellSevenRep i := by
  constructor
  · intro h
    obtain ⟨h0,h6,hx0,hx8⟩ := pell_seven_half_open_bound z h
    have hn := h.1
    unfold pellSevenForm at hn
    have hd : (z 0=3 ∧ z 1=1) ∨ (z 0=5 ∧ z 1=3) := by
      interval_cases (z 0) <;> interval_cases (z 1) <;> norm_num at hn
      all_goals norm_num
    rcases hd with ⟨hx,hy⟩|⟨hx,hy⟩
    · refine ⟨false,?_⟩; funext i; fin_cases i <;> simp [pellSevenRep,hx,hy]
    · refine ⟨true,?_⟩; funext i; fin_cases i <;> simp [pellSevenRep,hx,hy]
  · rintro ⟨i,rfl⟩
    have h1 : 10<pellCountU*Real.sqrt 7 := by
      have hu : 5<pellCountU := by unfold pellCountU; linarith [s2b.1]
      have hm := mul_lt_mul_of_pos_right hu s7p
      linarith [s7b.1]
    cases i
    · refine ⟨by norm_num [pellSevenRep,pellSevenForm],?_,?_⟩
      · simp [pellSevenRep,sv,pellTwoRootV]; linarith [s7b.2,s2p]
      · simp [pellSevenRep,sv,pellTwoRootV]; linarith [s2b.2,h1]
    · refine ⟨by norm_num [pellSevenRep,pellSevenForm],?_,?_⟩
      · simp [pellSevenRep,sv,pellTwoRootV]; linarith [s7b.2,s2p]
      · simp [pellSevenRep,sv,pellTwoRootV]; linarith [s2b.2,h1]

private theorem rep_half (i : Bool) : pellSevenHalfOpen (pellSevenRep i) :=
  (pell_seven_half_open_iff _).2 ⟨i,rfl⟩
private theorem rep_bounds (i : Bool) :
    1/2<su (pellSevenRep i) ∧ su (pellSevenRep i)<10 ∧
    Real.sqrt 7<sv (pellSevenRep i) ∧ sv (pellSevenRep i)<10 := by
  cases i <;> simp [pellSevenRep,su,sv,pellTwoRootV,pellTwoRootU] <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [s2b.1,s2b.2,s7b.2]

/-- True positive-root solutions normalize into one of the actual two
half-open representatives by a genuine integer matrix power.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_positive_normalizes (z : Fin 2→ℤ) (hn : pellSevenForm z=7) (hv : 0<sv z) :
    ∃ k : ℤ, ∃ i : Bool, integerOrbitAct (pellTwoOrbitGenerator^k) z=pellSevenRep i := by
  let t := Real.sqrt 7
  obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow (div_pos hv s7p) sU
  have hk := zpow_pos sUp k
  have hlo' : t*pellCountU^k≤sv z := by
    have h := (le_div_iff₀ s7p).1 hlo
    linarith only [h]
  have hhi' : sv z<pellCountU*t*pellCountU^k := by
    have h := (div_lt_iff₀ s7p).1 hhi
    rw [zpow_add₀ sUp.ne',zpow_one] at h
    nlinarith only [h]
  have hs : sv (integerOrbitAct (pellTwoOrbitGenerator^(-k)) z)=sv z/pellCountU^k := by
    rw [sv_pow,zpow_neg,div_eq_mul_inv,mul_comm]
  have hr : pellSevenHalfOpen (integerOrbitAct (pellTwoOrbitGenerator^(-k)) z) := by
    refine ⟨(sf_pow _ _).trans hn,?_,?_⟩
    · rw [hs]; exact (le_div_iff₀ hk).2 hlo'
    · rw [hs]; exact (div_lt_iff₀ hk).2 hhi'
  exact ⟨-k,(pell_seven_half_open_iff _).1 hr⟩

/-- Actual signed integer-power coordinates, first Boolean selects the
representative, second Boolean selects the global sign.
Math Workspace anchor: h-351a7b2494b83aa3 -/
noncomputable def pellSevenPoint (p : Bool×Bool×ℤ) : Fin 2→ℤ :=
  integerOrbitSignedPower pellTwoOrbitGenerator p.2.1 p.2.2 (pellSevenRep p.1)

/-- Genuine complete two-orbit classification, derived from the half-open
normalization rather than assumed from the preceding textbook example.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_point_norm (z : Fin 2→ℤ) : pellSevenForm z=7 ↔ ∃ p : Bool×Bool×ℤ, pellSevenPoint p=z := by
  constructor
  · intro hn
    have hp := sv_prod z hn
    have hv : sv z≠0 := by intro h; rw [h,mul_zero] at hp; norm_num at hp
    rcases lt_or_gt_of_ne hv with h|h
    · obtain ⟨k,i,he⟩ := pell_seven_positive_normalizes (-z) (by rw [sf_neg,hn]) (by rw [sv_neg]; linarith)
      have hback : integerOrbitAct (pellTwoOrbitGenerator^(-k)) (integerOrbitAct (pellTwoOrbitGenerator^k) (-z))= -z := by
        rw [←sa_mul,←zpow_add,neg_add_cancel,zpow_zero,sa_one]
      rw [he] at hback
      refine ⟨(i,true,-k),?_⟩
      change -(integerOrbitAct (pellTwoOrbitGenerator^(-k)) (pellSevenRep i))=z
      rw [hback,neg_neg]
    · obtain ⟨k,i,he⟩ := pell_seven_positive_normalizes z hn h
      have hback : integerOrbitAct (pellTwoOrbitGenerator^(-k)) (integerOrbitAct (pellTwoOrbitGenerator^k) z)=z := by
        rw [←sa_mul,←zpow_add,neg_add_cancel,zpow_zero,sa_one]
      rw [he] at hback
      exact ⟨(i,false,-k),hback⟩
  · rintro ⟨⟨i,ε,k⟩,rfl⟩
    cases ε
    · change pellSevenForm (integerOrbitAct (pellTwoOrbitGenerator^k) (pellSevenRep i))=7
      rw [sf_pow]; exact (rep_half i).1
    · change pellSevenForm (-(integerOrbitAct (pellTwoOrbitGenerator^k) (pellSevenRep i)))=7
      rw [sf_neg,sf_pow]; exact (rep_half i).1

private theorem sv_point (i ε : Bool) (k : ℤ) :
    sv (pellSevenPoint (i,ε,k))=(if ε then -(pellCountU^k) else pellCountU^k)*sv (pellSevenRep i) := by
  cases ε
  · exact sv_pow k (pellSevenRep i)
  · change sv (-(integerOrbitAct (pellTwoOrbitGenerator^k) (pellSevenRep i)))= -(pellCountU^k)*sv (pellSevenRep i)
    rw [sv_neg,sv_pow,neg_mul]

private theorem sv_branch_unique (i j : Bool) (k l : ℤ)
    (h : pellCountU^k*sv (pellSevenRep i)=pellCountU^l*sv (pellSevenRep j)) : i=j ∧ k=l := by
  have hi := (rep_half i).2
  have hj := (rep_half j).2
  have hk := zpow_pos sUp k
  have hl := zpow_pos sUp l
  have hneq (a b : Bool) (m n : ℤ) (hm : m<n) :
      pellCountU^m*sv (pellSevenRep a)<pellCountU^n*sv (pellSevenRep b) := by
    have ha := (rep_half a).2.2
    have hb := (rep_half b).2.1
    have h1 := mul_lt_mul_of_pos_left ha (zpow_pos sUp m)
    have h2 := zpow_le_zpow_right₀ sU.le (show m+1≤n by omega)
    have he : pellCountU^m*(pellCountU*Real.sqrt 7)=pellCountU^(m+1)*Real.sqrt 7 := by
      rw [zpow_add₀ sUp.ne',zpow_one]; ring
    rw [he] at h1
    exact h1.trans_le ((mul_le_mul_of_nonneg_right h2 s7p.le).trans (mul_le_mul_of_nonneg_left hb (zpow_pos sUp n).le))
  have hkl : k=l := by
    rcases lt_trichotomy k l with hlt|he|hgt
    · exact ((ne_of_lt (hneq i j k l hlt)) h).elim
    · exact he
    · exact ((ne_of_lt (hneq j i l k hgt)) h.symm).elim
  rw [hkl] at h
  have hv := mul_left_cancel₀ hl.ne' h
  have hij : i=j := by
    cases i <;> cases j <;> try rfl
    all_goals simp [pellSevenRep,sv,pellTwoRootV] at hv
    all_goals linarith [s2p]
  exact ⟨hij,hkl⟩

/-- There are exactly two distinct signed orbits and no repeated vector for
any branch, sign, or integer exponent parameter.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_point_injective : Function.Injective pellSevenPoint := by
  rintro ⟨i,ε,k⟩ ⟨j,δ,l⟩ h
  have he := congrArg sv h
  rw [sv_point,sv_point] at he
  have hk := mul_pos (zpow_pos sUp k) (s7p.trans_le (rep_half i).2.1)
  have hl := mul_pos (zpow_pos sUp l) (s7p.trans_le (rep_half j).2.1)
  cases ε <;> cases δ
  · obtain ⟨hij,hkl⟩ := sv_branch_unique i j k l he
    exact Prod.ext hij (Prod.ext rfl hkl)
  · change pellCountU^k*sv (pellSevenRep i)= -(pellCountU^l)*sv (pellSevenRep j) at he
    linarith only [he,hk,hl]
  · change -(pellCountU^k)*sv (pellSevenRep i)=pellCountU^l*sv (pellSevenRep j) at he
    linarith only [he,hk,hl]
  · have hh : pellCountU^k*sv (pellSevenRep i)=pellCountU^l*sv (pellSevenRep j) := by
      change -(pellCountU^k)*sv (pellSevenRep i)= -(pellCountU^l)*sv (pellSevenRep j) at he
      linarith only [he]
    obtain ⟨hij,hkl⟩ := sv_branch_unique i j k l hh
    exact Prod.ext hij (Prod.ext rfl hkl)

/-- Every actual norm-seven representation is primitive, verified on the
original coordinates via divisibility of the squared positive gcd.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_primitive (z : Fin 2→ℤ) (h : pellSevenForm z=7) : Int.gcd (z 0) (z 1)=1 := by
  let d := Int.gcd (z 0) (z 1)
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left (z 0) (z 1)
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right (z 0) (z 1)
  change z 0=(d:ℤ)*a at ha
  change z 1=(d:ℤ)*b at hb
  have hdiv : (d:ℤ)^2∣(7:ℤ) := by
    refine ⟨a^2-2*b^2,?_⟩
    unfold pellSevenForm at h
    rw [ha,hb] at h
    calc
      _ = ((d:ℤ)*a)^2-2*((d:ℤ)*b)^2 := h.symm
      _ = _ := by ring
  have hnat : d^2∣(7:ℕ) := by exact_mod_cast hdiv
  have hle := Nat.le_of_dvd (by decide : 0<(7:ℕ)) hnat
  have hdlt : d<3 := by
    by_contra hh
    have hdge : 3≤d := by omega
    have hm := Nat.mul_le_mul hdge hdge
    rw [pow_two] at hle
    omega
  have hdne : d≠0 := by intro hz; rw [hz] at hnat; norm_num at hnat
  have hd2 : d≠2 := by intro hz; rw [hz] at hnat; norm_num at hnat
  change d=1
  omega

private theorem seven_signed_height (i : Bool) (k : ℤ) :
    0<(pellSevenPoint (i,false,k) 0:ℝ) ∧
    |(pellSevenPoint (i,false,k) 1:ℝ)|<(pellSevenPoint (i,false,k) 0:ℝ) ∧
    pellCountU^|k|/4≤(pellSevenPoint (i,false,k) 0:ℝ) ∧
    (pellSevenPoint (i,false,k) 0:ℝ)≤10*pellCountU^|k| := by
  let z := pellSevenPoint (i,false,k)
  let v0 := sv (pellSevenRep i)
  let u0 := su (pellSevenRep i)
  have hp := rep_bounds i
  have huv0 : u0*v0=7 := sv_prod _ (rep_half i).1
  have hprod : su z*sv z=7 := sv_prod _ ((pell_seven_point_norm _).2 ⟨(i,false,k),rfl⟩)
  have hv : sv z=pellCountU^k*v0 := sv_point i false k
  have hvp : 0<sv z := by rw [hv]; exact mul_pos (zpow_pos sUp _) (s7p.trans hp.2.2.1)
  have he : (pellCountU^(-k)*u0)*sv z=7 := by
    rw [hv,zpow_neg]
    calc
      _=(pellCountU^k)⁻¹*(pellCountU^k)*(u0*v0) := by ring
      _=_ := by rw [inv_mul_cancel₀ (zpow_pos sUp k).ne',one_mul,huv0]
  have hu : su z=pellCountU^(-k)*u0 := mul_right_cancel₀ hvp.ne' (hprod.trans he.symm)
  have hup : 0<su z := by rw [hu]; exact mul_pos (zpow_pos sUp _) (by linarith [hp.1])
  have hx : 0<(z 0:ℝ) := by linarith [sv_sum z]
  have hn := (pell_seven_point_norm z).2 ⟨(i,false,k),rfl⟩
  have hnr : (z 0:ℝ)^2-2*(z 1:ℝ)^2=7 := by exact_mod_cast hn
  have hy : |(z 1:ℝ)|<(z 0:ℝ) := by
    have h := sq_lt_sq.mp (show (z 1:ℝ)^2<(z 0:ℝ)^2 by nlinarith [sq_nonneg (z 1:ℝ)])
    rwa [abs_of_pos hx] at h
  have hsum := sv_sum z
  have hk1 : pellCountU^k≤pellCountU^|k| := zpow_le_zpow_right₀ sU.le (le_abs_self k)
  have hk2 : pellCountU^(-k)≤pellCountU^|k| := zpow_le_zpow_right₀ sU.le (neg_le_abs k)
  have hvh : sv z≤10*pellCountU^|k| := by
    rw [hv]
    exact (mul_le_mul_of_nonneg_right hk1 (s7p.trans hp.2.2.1).le).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp.2.2.2.le (zpow_pos sUp _).le)
  have huh : su z≤10*pellCountU^|k| := by
    rw [hu]
    exact (mul_le_mul_of_nonneg_right hk2 (by linarith [hp.1])).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp.2.1.le (zpow_pos sUp _).le)
  have hhalf : pellCountU^|k|/2≤sv z+su z := by
    by_cases hk : 0≤k
    · rw [abs_of_nonneg hk]
      have h := mul_le_mul_of_nonneg_left (show (1:ℝ)/2≤v0 by linarith [s7b.1,hp.2.2.1]) (zpow_pos sUp k).le
      rw [←hv] at h
      linarith only [h,hup]
    · rw [abs_of_neg (lt_of_not_ge hk)]
      have h := mul_le_mul_of_nonneg_left hp.1.le (zpow_pos sUp (-k)).le
      rw [←hu] at h
      linarith only [h,hvp]
  exact ⟨hx,hy,by linarith only [hhalf,hsum],by linarith only [hvh,huh,hsum]⟩

/-- Uniform height estimates for all genuine branches, signs, and exponents.
The actual height is the absolute first coordinate and is bounded above and
below by fixed positive multiples of U^|k|. No asymptotic theorem is assumed.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_height (p : Bool×Bool×ℤ) :
    |(pellSevenPoint p 1:ℝ)|≤|(pellSevenPoint p 0:ℝ)| ∧
    pellCountU^|p.2.2|/4≤|(pellSevenPoint p 0:ℝ)| ∧
    |(pellSevenPoint p 0:ℝ)|≤10*pellCountU^|p.2.2| := by
  rcases p with ⟨i,ε,k⟩
  obtain ⟨hx,hy,hlo,hhi⟩ := seven_signed_height i k
  cases ε
  · simp only [abs_of_pos hx]
    exact ⟨hy.le,hlo,hhi⟩
  · have he : pellSevenPoint (i,true,k)= -(pellSevenPoint (i,false,k)) := rfl
    rw [he]
    simp only [Pi.neg_apply,Int.cast_neg,abs_neg,abs_of_pos hx]
    exact ⟨hy.le,hlo,hhi⟩

/-- Because both half-open representatives have positive Y and norm seven,
for positive-root signed powers the strict first quadrant is exactly the
nonnegative exponents. Negative-sign powers have X<0. This explicit sign
result preserves the leading coefficient of one direction per orbit.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_first_quadrant_iff (p : Bool×Bool×ℤ) :
    (0<pellSevenPoint p 0 ∧ 0<pellSevenPoint p 1) ↔ p.2.1=false ∧ 0≤p.2.2 := by
  rcases p with ⟨i,ε,k⟩
  let z := pellSevenPoint (i,false,k)
  have hx : 0<(z 0:ℝ) := (seven_signed_height i k).1
  have hxi : 0<z 0 := by exact_mod_cast hx
  have hv : sv z=pellCountU^k*sv (pellSevenRep i) := sv_point i false k
  have hn := (pell_seven_point_norm z).2 ⟨(i,false,k),rfl⟩
  have hprod := sv_prod z hn
  have hvp : 0<sv z := by rw [hv]; exact mul_pos (zpow_pos sUp _) (s7p.trans (rep_bounds i).2.2.1)
  have hd := sv_diff z
  have ht2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  have hy : 0<z 1 ↔ 0≤k := by
    constructor
    · intro hyp
      by_contra hk
      have hkp : k≤ -1 := by omega
      have hle := zpow_le_zpow_right₀ sU.le hkp
      rw [zpow_neg_one] at hle
      have hvlt : sv z<Real.sqrt 7 := by
        rw [hv]
        have hm := mul_le_mul_of_nonneg_right hle (s7p.trans (rep_bounds i).2.2.1).le
        have hh := mul_lt_mul_of_pos_left (rep_half i).2.2 (inv_pos.mpr sUp)
        rw [←mul_assoc,inv_mul_cancel₀ sUp.ne',one_mul] at hh
        exact hm.trans_lt hh
      have hbig : Real.sqrt 7<su z := by
        by_contra h
        have hm := mul_le_mul_of_nonneg_right (le_of_not_gt h) hvp.le
        have hg := mul_lt_mul_of_pos_left hvlt s7p
        nlinarith only [hm,hg,hprod,ht2]
      have hyr : 0<(z 1:ℝ) := by exact_mod_cast hyp
      have hp := mul_pos (show 0<2*Real.sqrt 2 by positivity) hyr
      linarith only [hd,hvlt,hbig,hp]
    · intro hk
      have hle : 1≤pellCountU^k := by simpa using zpow_le_zpow_right₀ sU.le hk
      have hvgt : Real.sqrt 7<sv z := by
        rw [hv]
        exact (rep_bounds i).2.2.1.trans_le (by simpa using mul_le_mul_of_nonneg_right hle (s7p.trans (rep_bounds i).2.2.1).le)
      have hsmall : su z<Real.sqrt 7 := by
        by_contra hh
        have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hvp.le
        have hg := mul_lt_mul_of_pos_left hvgt s7p
        nlinarith only [hm,hg,hprod,ht2]
      have hyr : 0<(z 1:ℝ) := by
        by_contra hh
        have hm := mul_nonpos_of_nonneg_of_nonpos (show 0≤2*Real.sqrt 2 by positivity) (le_of_not_gt hh)
        linarith only [hd,hvgt,hsmall,hm]
      exact_mod_cast hyr
  cases ε
  · change (0<z 0 ∧ 0<z 1) ↔ false=false ∧ 0≤k
    exact ⟨fun h=>⟨rfl,hy.1 h.2⟩,fun h=>⟨hxi,hy.2 h.2⟩⟩
  · have he : pellSevenPoint (i,true,k)= -z := rfl
    rw [he]
    change (0< -z 0 ∧ 0< -z 1) ↔ true=false ∧ 0≤k
    constructor
    · rintro ⟨h,_⟩; omega
    · rintro ⟨h,_⟩; cases h

private noncomputable def sl (R : ℝ) : ℤ := ⌊Real.log (R/10)/Real.log pellCountU⌋
private noncomputable def sh (R : ℝ) : ℤ := ⌊Real.log (4*R)/Real.log pellCountU⌋
private theorem sr_nonneg (R : ℝ) (hR : 10≤R) : 0≤sl R ∧ 0≤sh R := by
  exact ⟨Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos sU).le),
    Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos sU).le)⟩
private theorem sr_iff (k : ℤ) (r : ℝ) (hr : 0<r) :
    k≤⌊Real.log r/Real.log pellCountU⌋ ↔ pellCountU^k≤r := by
  rw [←Real.log_le_log_iff (zpow_pos sUp _) hr,Real.log_zpow,Int.le_floor,le_div_iff₀ (Real.log_pos sU)]
private theorem s_range_low (R : ℝ) (hR : 10≤R) (p : Bool×Bool×ℤ) (hp : |p.2.2|≤sl R) :
    |(pellSevenPoint p 0:ℝ)|≤R ∧ |(pellSevenPoint p 1:ℝ)|≤R := by
  have hh := (sr_iff _ _ (show 0<R/10 by linarith)).1 hp
  obtain ⟨hy,_,hx⟩ := pell_seven_height p
  have hb : |(pellSevenPoint p 0:ℝ)|≤R := by linarith only [hh,hx]
  exact ⟨hb,hy.trans hb⟩
private theorem s_range_high (R : ℝ) (hR : 10≤R) (p : Bool×Bool×ℤ) (hp : |(pellSevenPoint p 0:ℝ)|≤R) :
    |p.2.2|≤sh R := by
  apply (sr_iff _ _ (show 0<4*R by linarith)).2
  have hh := (pell_seven_height p).2.1
  linarith only [hp,hh]

private noncomputable def srange (m : ℤ) : Finset (Bool×Bool×ℤ) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ Finset.Icc (-m) m)
private noncomputable def qrange (m : ℤ) : Finset (Bool×ℤ) := Finset.univ ×ˢ Finset.Icc 0 m
private noncomputable def qpoint (p : Bool×ℤ) : Fin 2→ℤ := pellSevenPoint (p.1,false,p.2)
private theorem qpoint_inj : Function.Injective qpoint := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  change pellSevenPoint (i,false,k)=pellSevenPoint (j,false,l) at h
  have he := pell_seven_point_injective h
  exact Prod.ext (congrArg (fun p : Bool×Bool×ℤ => p.1) he) (congrArg (fun p : Bool×Bool×ℤ => p.2.2) he)
private theorem srange_card (m : ℤ) (hm : 0≤m) : ((srange m).card:ℤ)=8*m+4 := by
  unfold srange
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool,Int.natCast_mul]
  rw [Int.card_Icc_of_le (-m) m (by omega)]
  ring
private theorem qrange_card (m : ℤ) (hm : 0≤m) : ((qrange m).card:ℤ)=2*m+2 := by
  unfold qrange
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool,Int.natCast_mul]
  rw [Int.card_Icc_of_le 0 m (by omega)]
  ring

/-- Real finite set of all norm-seven vectors inside the box. It is
constructed from the proved upper parameter interval and actual height test.
Math Workspace anchor: h-351a7b2494b83aa3 -/
noncomputable def pellSevenBox (R : ℝ) : Finset (Fin 2→ℤ) := by
  classical
  exact ((srange (sh R)).image pellSevenPoint).filter (fun z=>|(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R)

/-- Real finite set of original primitive vectors, using actual Int.gcd.
Math Workspace anchor: h-351a7b2494b83aa3 -/
noncomputable def pellSevenPrimBox (R : ℝ) : Finset (Fin 2→ℤ) := by
  classical
  exact (pellSevenBox R).filter (fun z=>Int.gcd (z 0) (z 1)=1)

/-- First-quadrant actual vector set, constructed with each genuine branch's
positive orientation and nonnegative exponent range.
Math Workspace anchor: h-351a7b2494b83aa3 -/
noncomputable def pellSevenQuadrant (R : ℝ) : Finset (Fin 2→ℤ) := by
  classical
  exact ((qrange (sh R)).image qpoint).filter (fun z=>|(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R)

/-- The actual finite box membership is precisely the original equation and
height condition (on the entire unbounded integer lattice).
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_box_membership (R : ℝ) (hR : 10≤R) (z : Fin 2→ℤ) :
    z∈pellSevenBox R ↔ pellSevenForm z=7 ∧ |(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R := by
  classical
  unfold pellSevenBox
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h,hx,hy⟩
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
    exact ⟨(pell_seven_point_norm _).2 ⟨p,he⟩,hx,hy⟩
  · rintro ⟨hn,hx,hy⟩
    obtain ⟨⟨i,ε,k⟩,rfl⟩ := (pell_seven_point_norm _).1 hn
    have hh := abs_le.mp (s_range_high R hR (i,ε,k) hx)
    exact ⟨Finset.mem_image.mpr ⟨(i,ε,k),by simpa [srange] using hh,rfl⟩,hx,hy⟩

/-- All original representations are primitive and the first-quadrant set
has exactly the strictly positive original coordinates.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_primitive_quadrant (R : ℝ) (hR : 10≤R) :
    pellSevenPrimBox R=pellSevenBox R ∧ ∀ z : Fin 2→ℤ,
    z∈pellSevenQuadrant R ↔ z∈pellSevenBox R ∧ 0<z 0 ∧ 0<z 1 := by
  classical
  constructor
  · ext z
    simp only [pellSevenPrimBox,Finset.mem_filter]
    exact ⟨And.left,fun hz=>⟨hz,pell_seven_primitive z ((pell_seven_box_membership R hR z).1 hz).1⟩⟩
  · intro z
    unfold pellSevenQuadrant
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hm,hx,hy⟩
      obtain ⟨⟨i,k⟩,hk,rfl⟩ := Finset.mem_image.mp hm
      have hn := (pell_seven_point_norm (qpoint (i,k))).2 ⟨(i,false,k),rfl⟩
      have hkv : 0≤k ∧ k≤sh R := by simpa [qrange] using hk
      have hpos := (pell_seven_first_quadrant_iff (i,false,k)).2 ⟨rfl,hkv.1⟩
      exact ⟨(pell_seven_box_membership R hR _).2 ⟨hn,hx,hy⟩,hpos⟩
    · rintro ⟨hz,hx,hy⟩
      obtain ⟨hn,hbx,hby⟩ := (pell_seven_box_membership R hR z).1 hz
      obtain ⟨⟨i,ε,k⟩,rfl⟩ := (pell_seven_point_norm _).1 hn
      obtain ⟨hs,hk0⟩ := (pell_seven_first_quadrant_iff (i,ε,k)).1 ⟨hx,hy⟩
      change ε=false at hs
      subst ε
      have hk := s_range_high R hR (i,false,k) hbx
      have hkl : k≤sh R := (le_abs_self k).trans hk
      exact ⟨Finset.mem_image.mpr ⟨(i,k),by simp [qrange,hk0,hkl],rfl⟩,hbx,hby⟩

/-- Actual finite counts are sandwiched between explicit integer intervals.
Four sign/branch choices and two exponent directions in the box; two branch
choices and one exponent direction in the first quadrant.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_count_sandwich (R : ℝ) (hR : 10≤R) :
    8*sl R+4≤((pellSevenBox R).card:ℤ) ∧ ((pellSevenBox R).card:ℤ)≤8*sh R+4 ∧
    2*sl R+2≤((pellSevenQuadrant R).card:ℤ) ∧ ((pellSevenQuadrant R).card:ℤ)≤2*sh R+2 := by
  classical
  obtain ⟨hl,hh⟩ := sr_nonneg R hR
  have hsub : (srange (sl R)).image pellSevenPoint ⊆ pellSevenBox R := by
    intro z hz
    obtain ⟨⟨i,ε,k⟩,hk,rfl⟩ := Finset.mem_image.mp hz
    have hkv : -sl R≤k ∧ k≤sl R := by simpa [srange] using hk
    exact (pell_seven_box_membership R hR _).2 ⟨(pell_seven_point_norm _).2 ⟨(i,ε,k),rfl⟩,s_range_low R hR _ (abs_le.mpr hkv)⟩
  have hsubq : (qrange (sl R)).image qpoint ⊆ pellSevenQuadrant R := by
    intro z hz
    obtain ⟨⟨i,k⟩,hk,rfl⟩ := Finset.mem_image.mp hz
    have hkv : 0≤k ∧ k≤sl R := by simpa [qrange] using hk
    have hka : |k|≤sl R := by rw [abs_of_nonneg hkv.1]; exact hkv.2
    have hn := (pell_seven_point_norm (qpoint (i,k))).2 ⟨(i,false,k),rfl⟩
    have hb := (pell_seven_box_membership R hR _).2 ⟨hn,s_range_low R hR (i,false,k) hka⟩
    have hpos := (pell_seven_first_quadrant_iff (i,false,k)).2 ⟨rfl,hkv.1⟩
    exact ((pell_seven_primitive_quadrant R hR).2 _).2 ⟨hb,hpos⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ pell_seven_point_injective] at h1
  have h2 : (pellSevenBox R).card≤(srange (sh R)).card := by
    unfold pellSevenBox
    exact (Finset.card_filter_le ((srange (sh R)).image pellSevenPoint) (fun z=>|(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R)).trans_eq (Finset.card_image_of_injective _ pell_seven_point_injective)
  have h3 := Finset.card_le_card hsubq
  rw [Finset.card_image_of_injective _ qpoint_inj] at h3
  have h4 : (pellSevenQuadrant R).card≤(qrange (sh R)).card := by
    unfold pellSevenQuadrant
    exact (Finset.card_filter_le ((qrange (sh R)).image qpoint) (fun z=>|(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R)).trans_eq (Finset.card_image_of_injective _ qpoint_inj)
  have h1' : ((srange (sl R)).card:ℤ)≤((pellSevenBox R).card:ℤ) := by exact_mod_cast h1
  have h2' : ((pellSevenBox R).card:ℤ)≤((srange (sh R)).card:ℤ) := by exact_mod_cast h2
  have h3' : ((qrange (sl R)).card:ℤ)≤((pellSevenQuadrant R).card:ℤ) := by exact_mod_cast h3
  have h4' : ((pellSevenQuadrant R).card:ℤ)≤((qrange (sh R)).card:ℤ) := by exact_mod_cast h4
  rw [srange_card _ hl] at h1'
  rw [srange_card _ hh] at h2'
  rw [qrange_card _ hl] at h3'
  rw [qrange_card _ hh] at h4'
  exact ⟨h1',h2',h3',h4'⟩

/-- Both actual norm-seven all/primitive counts have the original main
term 8 log R/log U and the first quadrant has 2 log R/log U. We prove
a common uniform explicit bounded error for all R≥10 instead of assuming
the general source theorem. Thus this is a genuine O(1) conclusion.
Math Workspace anchor: h-351a7b2494b83aa3 -/
theorem pell_seven_log_main_terms (R : ℝ) (hR : 10≤R) :
    let C := 8*(1+Real.log 10/Real.log pellCountU+Real.log 4/Real.log pellCountU)+4
    |((pellSevenBox R).card:ℝ)-8*Real.log R/Real.log pellCountU|≤C ∧
    |((pellSevenPrimBox R).card:ℝ)-8*Real.log R/Real.log pellCountU|≤C ∧
    |((pellSevenQuadrant R).card:ℝ)-2*Real.log R/Real.log pellCountU|≤C := by
  have hRp : 0<R := by linarith
  let L := Real.log R/Real.log pellCountU
  let D := Real.log 10/Real.log pellCountU
  let E := Real.log 4/Real.log pellCountU
  have hD : 0≤D := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos sU).le
  have hE : 0≤E := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos sU).le
  have hlow : L-D<(sl R:ℝ)+1 := by
    have h := Int.lt_floor_add_one (Real.log (R/10)/Real.log pellCountU)
    change Real.log (R/10)/Real.log pellCountU<(sl R:ℝ)+1 at h
    rw [Real.log_div hRp.ne' (by norm_num : (10:ℝ)≠0),sub_div] at h
    exact h
  have hhigh : (sh R:ℝ)≤L+E := by
    have h := Int.floor_le (Real.log (4*R)/Real.log pellCountU)
    change (sh R:ℝ)≤Real.log (4*R)/Real.log pellCountU at h
    rw [Real.log_mul (by norm_num : (4:ℝ)≠0) hRp.ne',add_div] at h
    change (sh R:ℝ)≤E+L at h
    linarith only [h]
  obtain ⟨ha,hb,hc,hd⟩ := pell_seven_count_sandwich R hR
  have ha' : 8*(sl R:ℝ)+4≤((pellSevenBox R).card:ℝ) := by exact_mod_cast ha
  have hb' : ((pellSevenBox R).card:ℝ)≤8*(sh R:ℝ)+4 := by exact_mod_cast hb
  have hc' : 2*(sl R:ℝ)+2≤((pellSevenQuadrant R).card:ℝ) := by exact_mod_cast hc
  have hd' : ((pellSevenQuadrant R).card:ℝ)≤2*(sh R:ℝ)+2 := by exact_mod_cast hd
  have he1 : 8*Real.log R/Real.log pellCountU=8*L := by dsimp [L]; ring
  have he2 : 2*Real.log R/Real.log pellCountU=2*L := by dsimp [L]; ring
  dsimp only
  rw [(pell_seven_primitive_quadrant R hR).1,he1,he2]
  change |((pellSevenBox R).card:ℝ)-8*L|≤8*(1+D+E)+4 ∧
    |((pellSevenBox R).card:ℝ)-8*L|≤8*(1+D+E)+4 ∧
    |((pellSevenQuadrant R).card:ℝ)-2*L|≤8*(1+D+E)+4
  have hbox : |((pellSevenBox R).card:ℝ)-8*L|≤8*(1+D+E)+4 := by
    apply abs_le.mpr; constructor <;> linarith only [ha',hb',hlow,hhigh,hD,hE]
  have hquad : |((pellSevenQuadrant R).card:ℝ)-2*L|≤8*(1+D+E)+4 := by
    apply abs_le.mpr; constructor <;> linarith only [hc',hd',hlow,hhigh,hD,hE]
  exact ⟨hbox,hbox,hquad⟩

#check pellSevenForm
#print axioms pellSevenForm
#check pellSevenHalfOpen
#print axioms pellSevenHalfOpen
#check pell_seven_half_open_bound
#print axioms pell_seven_half_open_bound
#check pellSevenRep
#print axioms pellSevenRep
#check pell_seven_half_open_iff
#print axioms pell_seven_half_open_iff
#check pell_seven_positive_normalizes
#print axioms pell_seven_positive_normalizes
#check pellSevenPoint
#print axioms pellSevenPoint
#check pell_seven_point_norm
#print axioms pell_seven_point_norm
#check pell_seven_point_injective
#print axioms pell_seven_point_injective
#check pell_seven_primitive
#print axioms pell_seven_primitive
#check pell_seven_height
#print axioms pell_seven_height
#check pell_seven_first_quadrant_iff
#print axioms pell_seven_first_quadrant_iff
#check pellSevenBox
#print axioms pellSevenBox
#check pellSevenPrimBox
#print axioms pellSevenPrimBox
#check pellSevenQuadrant
#print axioms pellSevenQuadrant
#check pell_seven_box_membership
#print axioms pell_seven_box_membership
#check pell_seven_primitive_quadrant
#print axioms pell_seven_primitive_quadrant
#check pell_seven_count_sandwich
#print axioms pell_seven_count_sandwich
#check pell_seven_log_main_terms
#print axioms pell_seven_log_main_terms

end MathLibrary.ClassicalNumberTheory

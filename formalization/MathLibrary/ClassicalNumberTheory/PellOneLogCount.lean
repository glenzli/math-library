import MathLibrary.ClassicalNumberTheory.PellOneOrbit
import MathLibrary.ClassicalNumberTheory.IndefiniteOrbitFree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

namespace MathLibrary.ClassicalNumberTheory

/-- The true expanding factor of [[3,4],[2,3]].
Math Workspace anchor: h-10e61cedb3f27618 -/
noncomputable def pellCountU : ℝ := 3+2*Real.sqrt 2

private theorem pell_count_U_gt : 1<pellCountU := by
  unfold pellCountU
  linarith [Real.sqrt_nonneg 2]

private theorem pell_count_step (z : Fin 2→ℤ) :
    integerOrbitRoot (-Real.sqrt 2) (integerOrbitAct pellTwoOrbitGenerator z)=
      pellCountU*integerOrbitRoot (-Real.sqrt 2) z := by
  have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> simp
  have h := (pell_two_basic_root_scaling (z 0) (z 1)).2
  rw [←hz] at h
  simpa [integerOrbitRoot,integerOrbitAct,pellCountU,pellTwoRootV,mul_comm] using h

/-- True signed powers of the source's native integer preserving matrix on
its unique representative, not a surrogate enumeration of coordinates.
Math Workspace anchor: h-10e61cedb3f27618 -/
noncomputable def pellCountPoint (p : Bool×ℤ) : Fin 2→ℤ :=
  integerOrbitSignedPower pellTwoOrbitGenerator p.1 p.2 ![1,0]

/-- The exact actual matrix power column and the coordinate conjugation for
negative integer exponents, preserving the first and negating the second
coordinate.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_point_coordinates (k : ℤ) :
    pellCountPoint (false,k)=![(pellTwoBase^k).x,(pellTwoBase^k).y] ∧
    pellCountPoint (true,k)=![-(pellTwoBase^k).x,-(pellTwoBase^k).y] ∧
    (pellTwoBase^(-k)).x=(pellTwoBase^k).x ∧
    (pellTwoBase^(-k)).y= -(pellTwoBase^k).y := by
  refine ⟨pell_two_orbit_power_column k,?_,?_,?_⟩
  · change -(((pellTwoOrbitGenerator^k:Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,0])= _
    rw [pell_two_orbit_power_column]
    funext i
    fin_cases i <;> rfl
  · rw [zpow_neg,Pell.Solution₁.x_inv]
  · rw [zpow_neg,Pell.Solution₁.y_inv]

/-- All integer exponents give different signed original vectors.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_point_injective : Function.Injective pellCountPoint := by
  exact integer_orbit_signed_power_injective 1 0 (-2) pellTwoOrbitGenerator
    (Real.sqrt 2) (-Real.sqrt 2) pellCountU ![1,0]
    (by simp) (by simp) (by norm_num [integerOrbitForm]) pell_count_U_gt pell_count_step

/-- The actual signed power parameterization exhausts the original norm-one
equation, and every actual parameter has norm one.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_point_norm (z : Fin 2→ℤ) :
    z 0^2-2*z 1^2=1 ↔ ∃ p : Bool×ℤ, pellCountPoint p=z := by
  constructor
  · intro h
    have hz : z=![z 0,z 1] := by funext i; fin_cases i <;> simp
    obtain ⟨k,hk⟩ := (pell_two_one_full_orbit (z 0) (z 1)).1 h
    rcases hk with hk|hk
    · exact ⟨(false,k),hk.symm.trans hz.symm⟩
    · exact ⟨(true,k),hk.symm.trans hz.symm⟩
  · rintro ⟨⟨ε,k⟩,rfl⟩
    cases ε
    · rw [(pell_count_point_coordinates k).1]
      exact (pellTwoBase^k).prop
    · rw [(pell_count_point_coordinates k).2.1]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,neg_sq]
      exact (pellTwoBase^k).prop

/-- Exact real root coordinates of the original column: the expanding
coordinate is U^k, and its conjugate is U^(-k).
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_root_coordinates (k : ℤ) :
    pellTwoRootV (pellTwoBase^k).x (pellTwoBase^k).y=pellCountU^k ∧
    pellTwoRootU (pellTwoBase^k).x (pellTwoBase^k).y=pellCountU^(-k) := by
  have hv (j : ℤ) : pellTwoRootV (pellTwoBase^j).x (pellTwoBase^j).y=pellCountU^j := by
    have hh := integer_orbit_root_zpow pellTwoOrbitGenerator (-Real.sqrt 2) pellCountU
      pell_count_U_gt pell_count_step j ![1,0]
    unfold integerOrbitAct at hh
    rw [pell_two_orbit_power_column] at hh
    simpa [integerOrbitRoot,pellTwoRootV,mul_comm] using hh
  refine ⟨hv k,?_⟩
  have hh := hv (-k)
  rw [(pell_count_point_coordinates k).2.2.1,(pell_count_point_coordinates k).2.2.2] at hh
  simpa [pellTwoRootV,pellTwoRootU] using hh

/-- For every integer exponent, X is positive, |Y|<X, and the actual
coordinate formula is twice X = U^k+U^(-k). Thus the height of the original
integer vector is exactly X, for either sign and either exponent direction.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_height (k : ℤ) :
    0<(pellTwoBase^k).x ∧ |(pellTwoBase^k).y|<(pellTwoBase^k).x ∧
    2*((pellTwoBase^k).x:ℝ)=pellCountU^k+pellCountU^(-k) := by
  have hx := Pell.Solution₁.x_zpow_pos (a:=pellTwoBase) (by decide) k
  have hn := (pellTwoBase^k).prop
  have hsq : (pellTwoBase^k).y^2<(pellTwoBase^k).x^2 := by nlinarith [sq_nonneg (pellTwoBase^k).y]
  have hlt := sq_lt_sq.mp hsq
  rw [abs_of_pos hx] at hlt
  obtain ⟨hu,hv⟩ := pell_count_root_coordinates k
  unfold pellTwoRootV at hu
  unfold pellTwoRootU at hv
  exact ⟨hx,hlt,by linarith only [hu,hv]⟩

private theorem pell_count_abs_formula (k : ℤ) :
    2*((pellTwoBase^k).x:ℝ)=pellCountU^|k|+(pellCountU^|k|)⁻¹ := by
  have h := (pell_count_height k).2.2
  by_cases hk : 0≤k
  · rw [abs_of_nonneg hk]
    rw [zpow_neg] at h
    exact h
  · rw [abs_of_neg (lt_of_not_ge hk)]
    have he : (pellCountU^(-k))⁻¹=pellCountU^k := by rw [←zpow_neg,neg_neg]
    rw [he,add_comm]
    exact h

/-- The exact positive threshold in the real height condition. It is obtained
from the original quadratic identity t+t⁻¹=2X, t=U^|k|≥1.
Math Workspace anchor: h-10e61cedb3f27618 -/
noncomputable def pellCountThreshold (R : ℝ) : ℝ := R+Real.sqrt (R^2-1)

/-- For actual powers, the height bound is equivalent to this explicit
root and exponential inequality, including the endpoint R=1.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_threshold_iff (R : ℝ) (hR : 1≤R) (k : ℤ) :
    ((pellTwoBase^k).x:ℝ)≤R ↔ pellCountU^|k|≤pellCountThreshold R := by
  let t := pellCountU^|k|
  let s := Real.sqrt (R^2-1)
  have hU := pell_count_U_gt
  have ht1 : 1≤t := by
    have h := zpow_le_zpow_right₀ hU.le (abs_nonneg k)
    simpa [t] using h
  have ht : 0<t := lt_of_lt_of_le zero_lt_one ht1
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs : s^2=R^2-1 := Real.sq_sqrt (by nlinarith [sq_nonneg (R-1)])
  have hlow : R-1≤s := by
    by_contra hh
    have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hh)) (show 0<R-1+s by linarith)
    nlinarith only [hpos,hs,hR]
  have hform : 2*((pellTwoBase^k).x:ℝ)=t+t⁻¹ := pell_count_abs_formula k
  have he : t*(2*((pellTwoBase^k).x:ℝ)-2*R)=(t-(R+s))*(t-(R-s)) := by
    rw [hform]
    calc
      _ = t^2+t*t⁻¹-2*t*R := by ring
      _ = _ := by rw [mul_inv_cancel₀ ht.ne']; nlinarith only [hs]
  change ((pellTwoBase^k).x:ℝ)≤R ↔ t≤R+s
  constructor
  · intro hx
    by_contra hh
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hh)) (show 0<t-(R-s) by linarith)
    have hn := mul_nonpos_of_nonneg_of_nonpos ht.le (show 2*((pellTwoBase^k).x:ℝ)-2*R≤0 by linarith)
    linarith only [hp,hn,he]
  · intro htR
    have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htR) (show 0≤t-(R-s) by linarith)
    by_contra hx
    have hp := mul_pos ht (show 0<2*((pellTwoBase^k).x:ℝ)-2*R by linarith [lt_of_not_ge hx])
    linarith only [hn,hp,he]

/-- The precise integer exponent radius determined by the actual height
threshold, with logarithms in the base U from the original Pell unit.
Math Workspace anchor: h-10e61cedb3f27618 -/
noncomputable def pellCountRadius (R : ℝ) : ℤ :=
  ⌊Real.log (pellCountThreshold R)/Real.log pellCountU⌋

private theorem pell_count_radius_nonneg (R : ℝ) (hR : 1≤R) : 0≤pellCountRadius R := by
  have hT : 1≤pellCountThreshold R := by unfold pellCountThreshold; linarith [Real.sqrt_nonneg (R^2-1)]
  exact Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg hT) (Real.log_pos pell_count_U_gt).le)

/-- The exact bound on the actual integer exponent, not a rough asymptotic.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_radius_iff (R : ℝ) (hR : 1≤R) (k : ℤ) :
    ((pellTwoBase^k).x:ℝ)≤R ↔ |k|≤pellCountRadius R := by
  have hT : 0<pellCountThreshold R := by unfold pellCountThreshold; linarith [Real.sqrt_nonneg (R^2-1)]
  have hU : 0<pellCountU := lt_trans zero_lt_one pell_count_U_gt
  rw [pell_count_threshold_iff R hR,←Real.log_le_log_iff (zpow_pos hU _) hT,Real.log_zpow,pellCountRadius,Int.le_floor,le_div_iff₀ (Real.log_pos pell_count_U_gt)]

/-- The actual finite sets of vectors in the original box and first quadrant.
Both are enumerated by true matrix powers, not by scanning coordinate pairs.
Math Workspace anchor: h-10e61cedb3f27618 -/
noncomputable def pellCountBox (R : ℝ) : Finset (Fin 2→ℤ) :=
  ((Finset.univ : Finset Bool) ×ˢ Finset.Icc (-pellCountRadius R) (pellCountRadius R)).image pellCountPoint

/-- Actual first-quadrant points, exactly the positive powers with positive
sign; membership is proved below against the original equation.
Math Workspace anchor: h-10e61cedb3f27618 -/
noncomputable def pellCountFirstQuadrant (R : ℝ) : Finset (Fin 2→ℤ) :=
  (Finset.Icc 1 (pellCountRadius R)).image (fun k => pellCountPoint (false,k))

private theorem pell_count_signed_box (R : ℝ) (hR : 1≤R) (p : Bool×ℤ) :
    (|(pellCountPoint p 0:ℝ)|≤R ∧ |(pellCountPoint p 1:ℝ)|≤R) ↔ |p.2|≤pellCountRadius R := by
  rcases p with ⟨ε,k⟩
  have hx : 0<((pellTwoBase^k).x:ℝ) := by exact_mod_cast (pell_count_height k).1
  have hy : |((pellTwoBase^k).y:ℝ)|<((pellTwoBase^k).x:ℝ) := by
    exact_mod_cast (pell_count_height k).2.1
  have h : ((pellTwoBase^k).x:ℝ)≤R ↔ |k|≤pellCountRadius R := pell_count_radius_iff R hR k
  cases ε
  · rw [(pell_count_point_coordinates k).1]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,abs_of_pos hx]
    exact ⟨fun hh => h.1 hh.1,fun hh => ⟨h.2 hh,hy.le.trans (h.2 hh)⟩⟩
  · rw [(pell_count_point_coordinates k).2.1]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_neg,abs_neg,abs_of_pos hx]
    exact ⟨fun hh => h.1 hh.1,fun hh => ⟨h.2 hh,hy.le.trans (h.2 hh)⟩⟩

/-- Exact source box membership including both axes and sign choices.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_box_membership (R : ℝ) (hR : 1≤R) (z : Fin 2→ℤ) :
    z∈pellCountBox R ↔ z 0^2-2*z 1^2=1 ∧ |(z 0:ℝ)|≤R ∧ |(z 1:ℝ)|≤R := by
  unfold pellCountBox
  constructor
  · intro h
    obtain ⟨⟨ε,k⟩,hm,rfl⟩ := Finset.mem_image.mp h
    have hk : -pellCountRadius R≤k ∧ k≤pellCountRadius R := by simpa using hm
    exact ⟨(pell_count_point_norm _).2 ⟨(ε,k),rfl⟩,(pell_count_signed_box R hR (ε,k)).2 (abs_le.mpr hk)⟩
  · rintro ⟨hn,hx,hy⟩
    obtain ⟨⟨ε,k⟩,rfl⟩ := (pell_count_point_norm z).1 hn
    have hk := abs_le.mp ((pell_count_signed_box R hR (ε,k)).1 ⟨hx,hy⟩)
    exact Finset.mem_image.mpr ⟨(ε,k),by simpa using hk,rfl⟩

private theorem pell_count_y_pos_iff (k : ℤ) : 0<(pellTwoBase^k).y ↔ 0<k := by
  constructor
  · intro h
    by_contra hh
    rcases eq_or_lt_of_le (le_of_not_gt hh) with he|he
    · rw [he,zpow_zero,Pell.Solution₁.y_one] at h
      omega
    · have hy := Pell.Solution₁.y_zpow_pos (a:=pellTwoBase) (by decide) (by decide) (show 0< -k by omega)
      rw [(pell_count_point_coordinates k).2.2.2] at hy
      omega
  · exact Pell.Solution₁.y_zpow_pos (a:=pellTwoBase) (by decide) (by decide)

/-- Exact original first-quadrant membership, with X,Y strictly positive.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_quadrant_membership (R : ℝ) (hR : 1≤R) (z : Fin 2→ℤ) :
    z∈pellCountFirstQuadrant R ↔ z∈pellCountBox R ∧ 0<z 0 ∧ 0<z 1 := by
  unfold pellCountFirstQuadrant
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
    have hrad := pell_count_radius_nonneg R hR
    have hb : pellCountPoint (false,k)∈pellCountBox R := by
      unfold pellCountBox
      exact Finset.mem_image.mpr ⟨(false,k),by simpa using (show -pellCountRadius R≤k ∧ k≤pellCountRadius R by omega),rfl⟩
    rw [(pell_count_point_coordinates k).1] at hb ⊢
    exact ⟨hb,(pell_count_height k).1,(pell_count_y_pos_iff k).2 (by omega)⟩
  · rintro ⟨hb,hx,hy⟩
    unfold pellCountBox at hb
    obtain ⟨⟨ε,k⟩,hm,rfl⟩ := Finset.mem_image.mp hb
    have hk : -pellCountRadius R≤k ∧ k≤pellCountRadius R := by simpa using hm
    cases ε
    · have hy' : 0<(pellTwoBase^k).y := by rw [(pell_count_point_coordinates k).1] at hy; exact hy
      exact Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨by have h := (pell_count_y_pos_iff k).1 hy'; omega,hk.2⟩,rfl⟩
    · rw [(pell_count_point_coordinates k).2.1] at hx
      have hx' := (pell_count_height k).1
      change 0< -(pellTwoBase^k).x at hx
      omega

/-- Exact cardinalities of the actual vector sets for all real R≥1.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_cardinality (R : ℝ) (hR : 1≤R) :
    ((pellCountBox R).card:ℤ)=4*pellCountRadius R+2 ∧
    ((pellCountFirstQuadrant R).card:ℤ)=pellCountRadius R := by
  have hm := pell_count_radius_nonneg R hR
  have hi : Function.Injective (fun k : ℤ => pellCountPoint (false,k)) := by
    intro k l h
    exact congrArg Prod.snd (pell_count_point_injective h)
  constructor
  · unfold pellCountBox
    rw [Finset.card_image_of_injective _ pell_count_point_injective,Finset.card_product,Finset.card_univ,Fintype.card_bool,Int.natCast_mul,Int.card_Icc_of_le (-pellCountRadius R) (pellCountRadius R) (by omega)]
    ring
  · unfold pellCountFirstQuadrant
    rw [Finset.card_image_of_injective _ hi,Int.card_Icc_of_le 1 (pellCountRadius R) (by omega)]
    ring

/-- Original first five nonnegative powers, computed with the actual Pell
multiplication/matrix recurrence, not exhaustive coordinate search.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_first_five :
    pellCountPoint (false,0)=![1,0] ∧ pellCountPoint (false,1)=![3,2] ∧
    pellCountPoint (false,2)=![17,12] ∧ pellCountPoint (false,3)=![99,70] ∧
    pellCountPoint (false,4)=![577,408] := by
  rw [(pell_count_point_coordinates 0).1,(pell_count_point_coordinates 1).1,(pell_count_point_coordinates 2).1,
    (pell_count_point_coordinates 3).1,(pell_count_point_coordinates 4).1]
  simp only [zpow_ofNat]
  norm_num [pellTwoBase,pow_succ]

/-- At R=100, exact exponent radius 3, hence fourteen integer solutions in
the box and precisely three in the (strict) first quadrant.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_at_hundred : pellCountRadius 100=3 ∧
    (pellCountBox 100).card=14 ∧ (pellCountFirstQuadrant 100).card=3 := by
  have h3 : ((pellTwoBase^(3:ℤ)).x:ℝ)≤100 := by
    have h := congrFun pell_count_first_five.2.2.2.1 0
    rw [(pell_count_point_coordinates 3).1] at h
    change (pellTwoBase^(3:ℤ)).x=99 at h
    rw [h]
    norm_num
  have h4 : ¬(((pellTwoBase^(4:ℤ)).x:ℝ)≤100) := by
    have h := congrFun pell_count_first_five.2.2.2.2 0
    rw [(pell_count_point_coordinates 4).1] at h
    change (pellTwoBase^(4:ℤ)).x=577 at h
    rw [h]
    norm_num
  have ha := (pell_count_radius_iff 100 (by norm_num) 3).1 h3
  have hb := mt (pell_count_radius_iff 100 (by norm_num) 4).2 h4
  norm_num at ha hb
  have he : pellCountRadius 100=3 := by omega
  obtain ⟨hc,hd⟩ := pell_count_cardinality 100 (by norm_num)
  rw [he] at hc hd
  norm_num at hc hd
  exact ⟨he,by exact_mod_cast hc,by exact_mod_cast hd⟩

/-- A genuine uniform explicit O(1) error for both original counts, valid
for every real R≥1, so it proves both claimed logarithmic main terms
without assuming the general count theorem of the chapter.
Math Workspace anchor: h-10e61cedb3f27618 -/
theorem pell_count_log_main_terms (R : ℝ) (hR : 1≤R) :
    |((pellCountBox R).card:ℝ)-4*Real.log R/Real.log pellCountU|≤
      4*(1+Real.log 2/Real.log pellCountU)+2 ∧
    |((pellCountFirstQuadrant R).card:ℝ)-Real.log R/Real.log pellCountU|≤
      1+Real.log 2/Real.log pellCountU := by
  have hRp : 0<R := lt_of_lt_of_le zero_lt_one hR
  have hTlo : R≤pellCountThreshold R := by unfold pellCountThreshold; linarith [Real.sqrt_nonneg (R^2-1)]
  have hThi : pellCountThreshold R≤2*R := by
    unfold pellCountThreshold
    have hs0 := Real.sqrt_nonneg (R^2-1)
    have hs := Real.sq_sqrt (by nlinarith [sq_nonneg (R-1)] : 0≤R^2-1)
    by_contra hh
    have hm := mul_pos (show 0<Real.sqrt (R^2-1)-R by linarith [lt_of_not_ge hh])
      (show 0<Real.sqrt (R^2-1)+R by linarith)
    nlinarith only [hm,hs]
  have hL1 := Real.log_le_log hRp hTlo
  have hL2 := Real.log_le_log (hRp.trans_le hTlo) hThi
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hRp.ne'] at hL2
  have hUp := Real.log_pos pell_count_U_gt
  let L := Real.log R/Real.log pellCountU
  let D := Real.log 2/Real.log pellCountU
  let T := Real.log (pellCountThreshold R)/Real.log pellCountU
  have hd0 : 0≤D := div_nonneg (Real.log_nonneg (by norm_num)) hUp.le
  have hlo : L≤T := div_le_div_of_nonneg_right hL1 hUp.le
  have hhi : T≤L+D := by
    dsimp [T,L,D]
    rw [←add_div,add_comm (Real.log R)]
    exact div_le_div_of_nonneg_right hL2 hUp.le
  have hf1 : (pellCountRadius R:ℝ)≤T := Int.floor_le _
  have hf2 : T<(pellCountRadius R:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨hc,hd⟩ := pell_count_cardinality R hR
  have hc' : ((pellCountBox R).card:ℝ)=4*(pellCountRadius R:ℝ)+2 := by exact_mod_cast hc
  have hd' : ((pellCountFirstQuadrant R).card:ℝ)=(pellCountRadius R:ℝ) := by exact_mod_cast hd
  rw [hc',hd']
  have haux : 4*Real.log R/Real.log pellCountU=4*L := by dsimp [L]; ring
  rw [haux]
  change |4*(pellCountRadius R:ℝ)+2-4*L|≤4*(1+D)+2 ∧ |(pellCountRadius R:ℝ)-L|≤1+D
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

#check pellCountU
#print axioms pellCountU
#check pellCountPoint
#print axioms pellCountPoint
#check pell_count_point_coordinates
#print axioms pell_count_point_coordinates
#check pell_count_point_injective
#print axioms pell_count_point_injective
#check pell_count_point_norm
#print axioms pell_count_point_norm
#check pell_count_root_coordinates
#print axioms pell_count_root_coordinates
#check pell_count_height
#print axioms pell_count_height
#check pellCountThreshold
#print axioms pellCountThreshold
#check pell_count_threshold_iff
#print axioms pell_count_threshold_iff
#check pellCountRadius
#print axioms pellCountRadius
#check pell_count_radius_iff
#print axioms pell_count_radius_iff
#check pellCountBox
#print axioms pellCountBox
#check pellCountFirstQuadrant
#print axioms pellCountFirstQuadrant
#check pell_count_box_membership
#print axioms pell_count_box_membership
#check pell_count_quadrant_membership
#print axioms pell_count_quadrant_membership
#check pell_count_cardinality
#print axioms pell_count_cardinality
#check pell_count_first_five
#print axioms pell_count_first_five
#check pell_count_at_hundred
#print axioms pell_count_at_hundred
#check pell_count_log_main_terms
#print axioms pell_count_log_main_terms

end MathLibrary.ClassicalNumberTheory

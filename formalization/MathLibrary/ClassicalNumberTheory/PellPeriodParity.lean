import MathLibrary.ClassicalNumberTheory.CFSquareNorm
import MathLibrary.ClassicalNumberTheory.SqrtCFReturnDivisibility
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions

namespace MathLibrary.ClassicalNumberTheory
open GenContFract

private theorem norm_one_coprime (D u v e : ℤ) (he : e=1 ∨ e= -1)
    (h : u^2-D*v^2=e) : IsCoprime u v := by
  rcases he with rfl | rfl
  · exact ⟨u,-D*v,by linear_combination h⟩
  · exact ⟨-u,D*v,by linear_combination -h⟩

/-- Every positive norm ±1 integer solution is exactly the numerator and
denominator of an actual convergent, using the exact Mathlib Legendre lemma.
Math Workspace anchor: h-614bca0a3048903e -/
theorem norm_one_is_actual_convergent (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D)
    (u v e : ℤ) (hu : 0<u) (hv : 0<v) (he : e=1 ∨ e= -1)
    (h : u^2-(D:ℤ)*v^2=e) :
    ∃ n : ℕ, (GenContFract.of (Real.sqrt (D:ℝ))).nums n=(u:ℝ) ∧
      (GenContFract.of (Real.sqrt (D:ℝ))).dens n=(v:ℝ) := by
  have hi : Irrational (Real.sqrt (D:ℝ)) := irrational_sqrt_natCast_iff.mpr hD
  have hco := Int.isCoprime_iff_nat_coprime.mp (norm_one_coprime D u v e he h)
  let r : ℚ := (u:ℚ)/v
  have hrden : (r.den:ℤ)=v := Rat.den_div_eq_of_coprime hv hco
  have hrdenR : (r.den:ℝ)=(v:ℝ) := by exact_mod_cast hrden
  have hvR : (0:ℝ)<v := by exact_mod_cast hv
  have huR : (0:ℝ)<u := by exact_mod_cast hu
  have hD2R : (2:ℝ)≤D := by exact_mod_cast hD2
  have hv1 : (1:ℝ)≤v := by exact_mod_cast (show (1:ℤ)≤v by omega)
  have hα : 1<Real.sqrt (D:ℝ) := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hsq : (Real.sqrt (D:ℝ))^2=D := Real.sq_sqrt (Nat.cast_nonneg D)
  have hn : (u:ℝ)^2-(D:ℝ)*(v:ℝ)^2=(e:ℝ) := by exact_mod_cast h
  have helo : (-1:ℝ)≤e := by rcases he with rfl | rfl <;> norm_num
  have hev : (v:ℝ)≤u := (sq_le_sq₀ hvR.le huR.le).mp (by
    have hd := mul_le_mul_of_nonneg_right hD2R (sq_nonneg (v:ℝ))
    have hv2 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) hvR.le).mpr hv1
    nlinarith)
  have hratio : (1:ℝ)≤(u:ℝ)/(v:ℝ) := (le_div_iff₀ hvR).mpr (by simpa using hev)
  let a := Real.sqrt (D:ℝ)
  let b := (u:ℝ)/(v:ℝ)
  have hsum : 2<a+b := by dsimp [a,b]; linarith
  have hsumpos : 0<a+b := by linarith
  have hcross : (a-b)*(a+b)=-(e:ℝ)/(v:ℝ)^2 := by
    dsimp [a,b]
    field_simp
    linear_combination (v:ℝ)^2*hsq-hn
  have habse : |(-(e:ℝ))|=1 := by rcases he with rfl | rfl <;> norm_num
  have herrmul : |a-b| *(a+b)=1/(v:ℝ)^2 := by
    rw [←abs_of_pos hsumpos,←abs_mul,hcross,abs_div,habse,abs_of_pos (sq_pos_of_pos hvR)]
  have herr : |a-b|=1/((v:ℝ)^2*(a+b)) := by
    apply (eq_div_iff (by positivity : (v:ℝ)^2*(a+b)≠0)).mpr
    have hz := (eq_div_iff (by positivity : (v:ℝ)^2≠0)).mp herrmul
    linear_combination hz
  have hstrict : |a-b|<1/(2*(v:ℝ)^2) := by
    rw [herr]
    apply one_div_lt_one_div_of_lt (by positivity)
    have hmul := mul_lt_mul_of_pos_left hsum (sq_pos_of_pos hvR)
    nlinarith only [hmul]
  have hrcast : (r:ℝ)=b := by dsimp [r,b]; push_cast; rfl
  have hleg : |Real.sqrt (D:ℝ)-(r:ℝ)|<1/(2*(r.den:ℝ)^2) := by
    rw [hrcast,hrdenR]
    exact hstrict
  obtain ⟨n,hn⟩ := Real.exists_convs_eq_rat hleg
  obtain ⟨p,q,hp,hq,hcop,hqpos,hval⟩ := cf_convergent_in_lowest_terms hi n
  have hratR : (p:ℝ)/(q:ℝ)=(u:ℝ)/(v:ℝ) := hval.symm.trans (hn.trans hrcast)
  have hratQ : (p:ℚ)/(q:ℚ)=(u:ℚ)/(v:ℚ) := by exact_mod_cast hratR
  obtain ⟨rfl,rfl⟩ := Rat.div_int_inj hqpos hv (Int.isCoprime_iff_nat_coprime.mp hcop) hco hratQ
  exact ⟨n,hp,hq⟩

private theorem sqrt_convergent_positive (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D)
    (n : ℕ) : 0<(GenContFract.of (Real.sqrt (D:ℝ))).nums n := by
  have hi : Irrational (Real.sqrt (D:ℝ)) := irrational_sqrt_natCast_iff.mpr hD
  let g := GenContFract.of (Real.sqrt (D:ℝ))
  have hD2R : (2:ℝ)≤D := by exact_mod_cast hD2
  have hα : 1<Real.sqrt (D:ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  have hden : ∀ n, 1≤g.dens n := by
    intro n
    have hf : (1:ℝ)≤(Nat.fib (n+1):ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.fib_pos.mpr (by omega : 0<n+1)))
    exact hf.trans (irrational_cf_fib_le_den hi n)
  have hprod : 1≤g.dens n*g.dens (n+1) := by
    simpa using mul_le_mul (hden n) (hden (n+1)) (by norm_num : (0:ℝ)≤1) (by linarith [hden n])
  have hdenrec : 1/(g.dens n*g.dens (n+1))≤1 := by
    apply (div_le_iff₀ (by linarith : 0<g.dens n*g.dens (n+1))).mpr
    simpa using hprod
  have herr := (cf_convergent_error_bounds hi n).2.trans_le hdenrec
  change |Real.sqrt (D:ℝ)-g.convs n|<1 at herr
  have hconv : 0<g.convs n := by
    have h := (abs_lt.mp herr).2
    linarith
  rw [conv_eq_num_div_den] at hconv
  simpa using (lt_div_iff₀ (by linarith [hden n] : 0<g.dens n)).mp hconv

private theorem cf_den_monotone {x : ℝ} (hx : Irrational x) :
    Monotone (fun n : ℕ => (GenContFract.of x).dens n) := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => rw [(cf_initial_denominators hx).1]; exact (cf_initial_denominators hx).2
  | succ n => exact (irrational_cf_den_strict_after_first hx n).le

/-- At any actual positive-index denominator-one state, the convergent is a
positive norm-one-in-absolute-value solution with the exact sign.
Math Workspace anchor: h-614bca0a3048903e -/
theorem sqrt_cf_norm_one_at (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) (j : ℕ)
    (hj : 0<j) (hQ : (sqrtCFState D j).2=1) :
    ∃ p q : ℤ, 0<p ∧ 0<q ∧
      (GenContFract.of (Real.sqrt (D:ℝ))).nums (j-1)=(p:ℝ) ∧
      (GenContFract.of (Real.sqrt (D:ℝ))).dens (j-1)=(q:ℝ) ∧
      p^2-(D:ℤ)*q^2=(-1:ℤ)^j := by
  obtain ⟨p,q,hp,hq,hqpos,hn⟩ := sqrt_cf_convergent_square_norm D hD (j-1)
  have hpp := sqrt_convergent_positive D hD hD2 (j-1)
  rw [hp] at hpp
  rw [show j-1+1=j by omega,hQ,mul_one] at hn
  exact ⟨p,q,by exact_mod_cast hpp,hqpos,hp,hq,hn⟩

/-- Conversely every positive norm ±1 solution occurs at a genuine
denominator-one state, with the exact sign from the actual index.
Math Workspace anchor: h-614bca0a3048903e -/
theorem sqrt_cf_norm_one_exhaustive (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D)
    (u v e : ℤ) (hu : 0<u) (hv : 0<v) (he : e=1 ∨ e= -1)
    (h : u^2-(D:ℤ)*v^2=e) :
    ∃ j : ℕ, 0<j ∧ (sqrtCFState D j).2=1 ∧ (-1:ℤ)^j=e ∧
      (GenContFract.of (Real.sqrt (D:ℝ))).nums (j-1)=(u:ℝ) ∧
      (GenContFract.of (Real.sqrt (D:ℝ))).dens (j-1)=(v:ℝ) := by
  obtain ⟨n,hu',hv'⟩ := norm_one_is_actual_convergent D hD hD2 u v e hu hv he h
  obtain ⟨p,q,hp,hq,_,hn⟩ := sqrt_cf_convergent_square_norm D hD n
  have hp' : p=u := by exact_mod_cast hp.symm.trans hu'
  have hq' : q=v := by exact_mod_cast hq.symm.trans hv'
  subst p; subst q
  have hQpos := (sqrtCFState_reduced_bounds D hD hD2 n).1
  have hsign : (-1:ℤ)^(n+1)=1 ∨ (-1:ℤ)^(n+1)= -1 := neg_one_pow_eq_or ℤ _
  have hQ : (sqrtCFState D (n+1)).2=1 := by
    rcases he with hh | hh <;> rcases hsign with hs | hs <;> rw [hh] at h <;> rw [hs] at hn <;> linarith
  refine ⟨n+1,by omega,hQ,?_,?_,?_⟩
  · rw [hQ,mul_one] at hn
    exact hn.symm.trans h
  · simpa only [Nat.add_sub_cancel] using hu'
  · simpa only [Nat.add_sub_cancel] using hv'

/-- The literal source notion of a least positive solution at the specified
actual convergent index one less than a positive return time.
Math Workspace anchor: h-614bca0a3048903e -/
def cfNormMinimumAt (D : ℕ) (e : ℤ) (j : ℕ) : Prop :=
  0<j ∧ ∃ p q : ℤ, 0<p ∧ 0<q ∧ p^2-(D:ℤ)*q^2=e ∧
    (GenContFract.of (Real.sqrt (D:ℝ))).nums (j-1)=(p:ℝ) ∧
    (GenContFract.of (Real.sqrt (D:ℝ))).dens (j-1)=(q:ℝ) ∧
    ∀ u v : ℤ, 0<u → 0<v → u^2-(D:ℤ)*v^2=e → p≤u ∧ q≤v

private theorem least_norm_index (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D)
    (e : ℤ) (he : e=1 ∨ e= -1) (j : ℕ) (hj : 0<j)
    (hQ : (sqrtCFState D j).2=1) (hs : (-1:ℤ)^j=e)
    (hmin : ∀ k : ℕ, 0<k → (sqrtCFState D k).2=1 → (-1:ℤ)^k=e → j≤k) :
    cfNormMinimumAt D e j := by
  obtain ⟨p,q,hp,hq,hpn,hqd,hn⟩ := sqrt_cf_norm_one_at D hD hD2 j hj hQ
  rw [hs] at hn
  refine ⟨hj,p,q,hp,hq,hn,hpn,hqd,?_⟩
  intro u v hu hv huv
  obtain ⟨k,hk,hkQ,hks,hu',hv'⟩ := sqrt_cf_norm_one_exhaustive D hD hD2 u v e hu hv he huv
  have hle := hmin k hk hkQ hks
  have hi : Irrational (Real.sqrt (D:ℝ)) := irrational_sqrt_natCast_iff.mpr hD
  have hd := cf_den_monotone hi (show j-1≤k-1 by omega)
  change (GenContFract.of (Real.sqrt (D:ℝ))).dens (j-1)≤
    (GenContFract.of (Real.sqrt (D:ℝ))).dens (k-1) at hd
  rw [hqd,hv'] at hd
  have hqv : q≤v := by exact_mod_cast hd
  have hs2 := (sq_le_sq₀ hq.le hv.le).mpr hqv
  have hprod := mul_le_mul_of_nonneg_left hs2 (by positivity : (0:ℤ)≤D)
  exact ⟨(sq_le_sq₀ hp.le hu.le).mp (by nlinarith),hqv⟩

/-- Complete theorem 20.3, with actual period, least positive solution at
the exact claimed index, and the iff for existence of negative norm.
Math Workspace anchor: h-614bca0a3048903e -/
theorem sqrt_cf_norm_period_parity (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) :
    ∃ ell : ℕ, 0<ell ∧
      cfCompleteQuotient (Real.sqrt (D:ℝ)) 1=cfCompleteQuotient (Real.sqrt (D:ℝ)) (ell+1) ∧
      (∀ k : ℕ, 0<k → k<ell → cfCompleteQuotient (Real.sqrt (D:ℝ)) 1≠
        cfCompleteQuotient (Real.sqrt (D:ℝ)) (k+1)) ∧
      (Even ell → cfNormMinimumAt D 1 ell) ∧
      (Odd ell → cfNormMinimumAt D 1 (2*ell)) ∧
      ((∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2-(D:ℤ)*v^2= -1) ↔ Odd ell) ∧
      (Odd ell → cfNormMinimumAt D (-1) ell) := by
  obtain ⟨ell,hp,hr,hm,hQ⟩ := sqrtCF_minimal_period_denominator_one D hD hD2
  refine ⟨ell,hp,hr,hm,?_,?_,?_,?_⟩
  · intro he
    apply least_norm_index D hD hD2 1 (Or.inl rfl) ell hp ((hQ ell hp).mpr (dvd_refl _)) he.neg_one_pow
    intro k hk hkQ _
    exact Nat.le_of_dvd hk ((hQ k hk).mp hkQ)
  · intro ho
    have hp2 : 0<2*ell := by omega
    have hd : ell∣2*ell := ⟨2,by omega⟩
    have he : Even (2*ell) := even_two_mul ell
    apply least_norm_index D hD hD2 1 (Or.inl rfl) (2*ell) hp2 ((hQ _ hp2).mpr hd) he.neg_one_pow
    intro k hk hkQ hs
    obtain ⟨t,rfl⟩ := (hQ k hk).mp hkQ
    have he' := (neg_one_pow_eq_one_iff_even (by decide : (-1:ℤ)≠1)).mp hs
    have ht : Even t := (Nat.even_mul.mp he').resolve_left (Nat.not_even_iff_odd.mpr ho)
    have htpos : 0<t := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hk)
    obtain ⟨b,hb⟩ := ht
    have hb2 : 2≤t := by omega
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left ell hb2
  · constructor
    · rintro ⟨u,v,hu,hv,hn⟩
      obtain ⟨j,hj,hjQ,hjs,_,_⟩ := sqrt_cf_norm_one_exhaustive D hD hD2 u v (-1) hu hv (Or.inr rfl) hn
      have ho := (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:ℤ)≠1)).mp hjs
      obtain ⟨t,rfl⟩ := (hQ j hj).mp hjQ
      exact (Nat.odd_mul.mp ho).1
    · intro ho
      obtain ⟨p,q,hp',hq',_,_,hn⟩ := sqrt_cf_norm_one_at D hD hD2 ell hp ((hQ ell hp).mpr (dvd_refl _))
      rw [ho.neg_one_pow] at hn
      exact ⟨p,q,hp',hq',hn⟩
  · intro ho
    apply least_norm_index D hD hD2 (-1) (Or.inr rfl) ell hp ((hQ ell hp).mpr (dvd_refl _)) ho.neg_one_pow
    intro k hk hkQ _
    exact Nat.le_of_dvd hk ((hQ k hk).mp hkQ)

/-- Explicit unconditional positive solution, as in the first source conclusion.
Math Workspace anchor: h-614bca0a3048903e -/
theorem sqrt_cf_positive_norm_exists (D : ℕ) (hD : ¬IsSquare D) (hD2 : 2≤D) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2-(D:ℤ)*v^2=1 := by
  obtain ⟨ell,_,_,_,he,ho,_,_⟩ := sqrt_cf_norm_period_parity D hD hD2
  by_cases h : Even ell
  · obtain ⟨_,u,v,hu,hv,hn,_,_,_⟩ := he h
    exact ⟨u,v,hu,hv,hn⟩
  · obtain ⟨_,u,v,hu,hv,hn,_,_,_⟩ := ho (Nat.not_even_iff_odd.mp h)
    exact ⟨u,v,hu,hv,hn⟩

end MathLibrary.ClassicalNumberTheory

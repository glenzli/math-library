import MathLibrary.AnalyticCombinatorics.DominantPoles
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Choose

noncomputable section
open scoped Topology BigOperators
open Filter Asymptotics Set Polynomial
namespace MathLibrary.AnalyticCombinatorics

/-- Source 5.6. A genuine complex unit-circle exponential enters every
nonempty relatively open set at arbitrary late natural indices.
Math Workspace anchor: h-590a815195b96fdb -/
theorem irrational_rotation_tail (α : ℝ) (hα : Irrational α)
    (L : ℕ) (U : Set Circle) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n : ℕ, L ≤ n ∧ Circle.exp (2 * Real.pi * n * α) ∈ U := by
  letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  let x : AddCircle (1:ℝ) := α
  have hd : DenseRange (fun k : ℤ => k • x) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa using hα
  let e := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  obtain ⟨y,hy⟩ := hne
  let v := e.symm y
  have hv : e v ∈ U := by simpa [v] using hy
  have hc : MapClusterPt v atTop (fun n : ℕ => n • x) := by
    apply mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples.mpr
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples]
    exact hd v
  have hopen : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hf : ∃ᶠ n : ℕ in atTop, e (n • x) ∈ U :=
    hc.frequently (hopen.mem_nhds hv)
  obtain ⟨n, hn, hLn⟩ := (hf.and_eventually (eventually_ge_atTop L)).exists
  refine ⟨n,hLn,?_⟩
  have he : e (n • x) = Circle.exp (2 * Real.pi * n * α) := by
    rw [AddCircle.homeomorphCircle_apply]
    change AddCircle.toCircle (n • (α : AddCircle (1:ℝ))) = _
    rw [← AddCircle.coe_nsmul, AddCircle.toCircle_apply_mk]
    congr 1
    simp [nsmul_eq_mul, mul_assoc]
  simpa only [← he] using hn

/-- Math Workspace anchor: h-590a815195b96fdb -/
theorem irrational_rotation_complex_tail (α : ℝ) (hα : Irrational α)
    (L : ℕ) (U : Set Circle) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n : ℕ, L ≤ n ∧ ∃ z : Circle, z ∈ U ∧
      (z : ℂ) = Complex.exp (2 * (Real.pi:ℂ) * n * α * Complex.I) := by
  obtain ⟨n,hn,hz⟩ := irrational_rotation_tail α hα L U hU hne
  refine ⟨n,hn,_,hz,?_⟩
  rw [Circle.coe_exp]
  push_cast
  rfl

private def normRising (k n : ℕ) : ℂ :=
  (((n+1).ascFactorial k : ℕ) : ℂ)/(n:ℂ)^k

private theorem inverse_nat_bigO_one :
    (fun n : ℕ => (n:ℂ)⁻¹) =O[atTop] (fun _ => (1:ℂ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [norm_inv, Complex.norm_natCast,norm_one,one_mul]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)

private theorem normRising_succ (k n : ℕ) (hn : 0 < n) :
    normRising (k+1) n = normRising k n*(1+(k+1:ℂ)/(n:ℂ)) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normRising,normRising,Nat.ascFactorial_succ]
  push_cast
  rw [pow_succ]
  field_simp
  ring

private theorem normRising_error (k : ℕ) :
    (fun n => normRising k n-1) =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
  induction k with
  | zero =>
    apply IsBigO.of_bound 0
    simp [normRising]
  | succ k ih =>
    have hb : normRising k =O[atTop] (fun _ : ℕ => (1:ℂ)) := by
      have hh := (ih.trans inverse_nat_bigO_one).add
        (isBigO_const_const (1:ℂ) one_ne_zero atTop)
      exact hh.congr' (Eventually.of_forall (fun n => sub_add_cancel _ _)) (Eventually.of_forall fun _ => rfl)
    have hc := hb.mul ((isBigO_refl (fun n : ℕ => (n:ℂ)⁻¹) atTop).const_mul_left (k+1:ℂ))
    have hc' : (fun n => normRising k n*((k+1:ℂ)/(n:ℂ))) =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
      exact hc.congr' (Eventually.of_forall (fun n => by simp [div_eq_mul_inv]))
        (Eventually.of_forall fun n => by simp)
    apply (ih.add hc').congr'
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      rw [normRising_succ k n (by omega)]
      ring
    · exact Eventually.of_forall fun _ => rfl

def normalizedShiftedChoose (j n : ℕ) : ℂ := ((n+j).choose j : ℂ)/(n:ℂ)^j

private theorem normChoose_eq (j n : ℕ) :
    normalizedShiftedChoose j n = normRising j n / (j.factorial:ℂ) := by
  unfold normalizedShiftedChoose normRising
  rw [Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  calc
    _ = (((j.factorial:ℂ)*((n+j).choose j:ℂ))/(n:ℂ)^j)/(j.factorial:ℂ) := by
      rw [div_div, mul_comm (j.factorial:ℂ)]
      rw [mul_div_mul_right _ _ hfac]
    _ = _ := rfl

/-- Quantitative binomial asymptotics, including j=0.
Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem normalized_shifted_choose_error (j : ℕ) :
    (fun n => normalizedShiftedChoose j n-(1:ℂ)/(j.factorial:ℂ)) =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
  have hh := (normRising_error j).const_mul_left ((j.factorial:ℂ)⁻¹)
  apply hh.congr'
  · exact Eventually.of_forall fun n => by dsimp only; rw [normChoose_eq]; ring
  · exact Eventually.of_forall fun _ => rfl

private theorem normalized_shifted_choose_bounded (j : ℕ) :
    normalizedShiftedChoose j =O[atTop] (fun _:ℕ => (1:ℂ)) := by
  have hh := ((normalized_shifted_choose_error j).trans inverse_nat_bigO_one).add
    (isBigO_const_const ((1:ℂ)/(j.factorial:ℂ)) one_ne_zero atTop)
  exact hh.congr' (Eventually.of_forall (fun n => sub_add_cancel _ _)) (Eventually.of_forall fun _ => rfl)

private def phase (R : ℝ) (a : ℂ) (n : ℕ) : ℂ := ((R:ℂ)*a⁻¹)^n

private theorem phase_norm_eq_one (R : ℝ) (a : ℂ) (hR : 0 < R) (ha : ‖a‖=R) (n : ℕ) :
    ‖phase R a n‖ = 1 := by
  simp [phase,norm_pow,norm_inv,ha,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hR,hR.ne']

private theorem phase_bounded (R : ℝ) (a : ℂ) (hR : 0 < R) (ha : ‖a‖=R) :
    phase R a =O[atTop] (fun _ : ℕ => (1:ℂ)) := by
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun n => by simp [phase_norm_eq_one R a hR ha]

private theorem inv_pow_nat_bounded (d : ℕ) :
    (fun n : ℕ => ((n:ℂ)^d)⁻¹) =O[atTop] (fun _ => (1:ℂ)) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [norm_inv,norm_pow,Complex.norm_natCast,norm_one,one_mul]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hn))

private theorem inv_pow_nat_error {d : ℕ} (hd : 0 < d) :
    (fun n : ℕ => ((n:ℂ)^d)⁻¹) =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hh := (inv_pow_nat_bounded d).mul (isBigO_refl (fun n : ℕ => (n:ℂ)⁻¹) atTop)
  exact hh.congr' (Eventually.of_forall fun n => by simp [pow_succ,mul_inv_rev,mul_comm])
    (Eventually.of_forall fun n => by simp)

private def normalizedTerm (R : ℝ) (a A : ℂ) (j d n : ℕ) : ℂ :=
    A*((n+j).choose j:ℂ) / (n:ℂ)^d * phase R a n

private theorem normalizedTerm_top_error (R : ℝ) (a A : ℂ) (d : ℕ)
    (hR : 0 < R) (ha : ‖a‖=R) :
    (fun n => normalizedTerm R a A d d n - A/(d.factorial:ℂ)*phase R a n)
      =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
  have h := ((normalized_shifted_choose_error d).mul (phase_bounded R a hR ha)).const_mul_left A
  apply h.congr'
  · exact Eventually.of_forall (fun n => by simp [normalizedTerm,normalizedShiftedChoose]; ring)
  · exact Eventually.of_forall fun n => by simp

private theorem normalizedTerm_lower_error (R : ℝ) (a A : ℂ) (j d : ℕ)
    (hR : 0 < R) (ha : ‖a‖=R) (hjd : j < d) :
    normalizedTerm R a A j d =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
  have h := (((normalized_shifted_choose_bounded j).mul
    (inv_pow_nat_error (d:=d-j) (by omega))).mul (phase_bounded R a hR ha)).const_mul_left A
  apply h.congr'
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp [normalizedShiftedChoose,normalizedTerm]
    rw [← div_eq_mul_inv,div_div,← pow_add,Nat.add_sub_of_le hjd.le]
    ring
  · exact Eventually.of_forall fun n => by simp

private theorem normalizedTerm_far_error (R : ℝ) (a A : ℂ) (j d : ℕ)
    (hR : 0 < R) (ha : R < ‖a‖) :
    normalizedTerm R a A j d =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
  have hnorm : ‖(R:ℂ)*a⁻¹‖ < ‖(1:ℂ)‖ := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,norm_inv,norm_one]
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by linarith)).mpr ha
  have hdecay : (fun n : ℕ => (n:ℂ)^(j+1)*phase R a n) =O[atTop] (fun _ => (1:ℂ)) := by
    simpa [phase] using (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (j+1) hnorm).isBigO
  have hh := ((((normalized_shifted_choose_bounded j).mul hdecay).mul
    (isBigO_refl (fun n : ℕ => (n:ℂ)⁻¹) atTop)).mul (inv_pow_nat_bounded d)).const_mul_left A
  apply hh.congr'
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp [normalizedShiftedChoose,normalizedTerm]
    rw [pow_succ]
    field_simp
  · exact Eventually.of_forall fun n => by simp

private theorem farther_raw_term (r : ℝ) (a A : ℂ) (j : ℕ)
    (hr : 0 < r) (ha : r < ‖a‖) :
    poleCoeffTerm a A j =O[atTop] (fun n : ℕ => ((r:ℂ)⁻¹)^n) := by
  have hnorm : ‖a⁻¹‖ < ‖(r:ℂ)⁻¹‖ := by
    simpa [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using inv_strictAnti₀ hr ha
  have hdecay : (fun n : ℕ => (n:ℂ)^j*a⁻¹^n) =O[atTop] (fun n : ℕ => ((r:ℂ)⁻¹)^n) := by
    apply isBigO_norm_right.mp
    simpa only [norm_pow] using (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt j hnorm).isBigO
  have hh := ((normalized_shifted_choose_bounded j).mul hdecay).const_mul_left A
  apply hh.congr'
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp [normalizedShiftedChoose,poleCoeffTerm]
    field_simp
  · exact Eventually.of_forall fun n => by simp

def primaryRing (Q : ℂ[X]) (R : ℝ) : Finset ℂ :=
  (poleSet Q).filter fun a => ‖a‖=R

def highestRing (Q : ℂ[X]) (R : ℝ) (d : ℕ) : Finset ℂ :=
  (primaryRing Q R).filter fun a => poleMultiplicity Q a=d+1

def IsDominantLayer (Q : ℂ[X]) (R : ℝ) (d : ℕ) : Prop :=
  0 < R ∧ (∀ a ∈ poleSet Q, R ≤ ‖a‖) ∧
    (∀ a ∈ primaryRing Q R, poleMultiplicity Q a ≤ d+1) ∧
    (highestRing Q R d).Nonempty

/-- The dominant radius and highest order are attained on the actual root set.
Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem actual_dominant_layer_exists (Q : ℂ[X]) (hQ0 : Q.eval 0 ≠ 0) (hS : (poleSet Q).Nonempty) :
    ∃ R d, IsDominantLayer Q R d := by
  classical
  let S := poleSet Q
  let R := (S.image norm).min' (hS.image norm)
  obtain ⟨a,ha,hRa⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image norm))
  change ‖a‖ = R at hRa
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ0
  have han : a ≠ 0 := by
    intro he
    apply hQ0
    have hroot := (Polynomial.mem_roots hQ).mp (Multiset.mem_toFinset.mp ha)
    simpa [he,IsRoot] using hroot
  have hR : 0 < R := by rw [← hRa]; exact norm_pos_iff.mpr han
  have hD : (primaryRing Q R).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hRa⟩⟩
  let m := ((primaryRing Q R).image (poleMultiplicity Q)).max' (hD.image _)
  obtain ⟨b,hb,hbm⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hD.image (poleMultiplicity Q)))
  change poleMultiplicity Q b = m at hbm
  have hbm' : 0 < m := by
    rw [← hbm,poleMultiplicity,← Polynomial.count_roots]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hb).1)
  refine ⟨R,m-1,hR,?_,?_,⟨b,Finset.mem_filter.mpr ⟨hb,by omega⟩⟩⟩
  · intro c hc
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
  · intro c hc
    have hh := Finset.le_max' ((primaryRing Q R).image (poleMultiplicity Q)) (poleMultiplicity Q c) (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
    change poleMultiplicity Q c ≤ m at hh
    omega

def layerCoefficient (Q H : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ) (n : ℕ) : ℂ :=
  H.coeff n + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a), poleCoeffTerm a (A a j) j.val n

private def headTerm (R : ℝ) (a A : ℂ) (j d n : ℕ) : ℂ :=
  if ‖a‖=R ∧ j=d then A/(d.factorial:ℂ)*phase R a n else 0

def layerHead (Q : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (R : ℝ) (d n : ℕ) : ℂ :=
  ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a), headTerm R a (A a j) j.val d n

/-- The principal layer has an additive, not relative, error even if the
angular terms cancel along infinitely many indices.
Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem dominant_layer_normalized_error (Q H : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (R : ℝ) (d : ℕ) (hl : IsDominantLayer Q R d) :
    (fun n => (R:ℂ)^n * layerCoefficient Q H A n/(n:ℂ)^d - layerHead Q A R d n)
      =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
  classical
  obtain ⟨hR,hmin,hmax,_⟩ := hl
  have hh : (fun n => ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
      (normalizedTerm R a (A a j) j.val d n - headTerm R a (A a j) j.val d n))
      =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) := by
    apply IsBigO.sum
    intro a ha
    apply IsBigO.sum
    intro j _
    by_cases he : ‖a‖=R
    · have hj := j.isLt
      have hjd := hmax a (Finset.mem_filter.mpr ⟨ha,he⟩)
      by_cases hj' : j.val=d
      · simpa [headTerm,he,hj'] using normalizedTerm_top_error R a (A a j) d hR he
      · have hlt : j.val < d := by omega
        simpa [headTerm,he,hj'] using normalizedTerm_lower_error R a (A a j) j.val d hR he hlt
    · have hlt : R < ‖a‖ := lt_of_le_of_ne (hmin a ha) (Ne.symm he)
      simpa [headTerm,he] using normalizedTerm_far_error R a (A a j) j.val d hR hlt
  apply hh.congr'
  · filter_upwards [eventually_ge_atTop (H.natDegree+1)] with n hn
    dsimp [layerCoefficient,layerHead]
    rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_add]
    simp only [Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro j hj
    simp [normalizedTerm,phase,poleCoeffTerm,mul_pow]
    ring
  · exact Eventually.of_forall fun _ => rfl

/-- Simple dominant layer: every dominant term is exact and all farther
poles give an exponential error for every admissible intermediate radius.
Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem dominant_simple_layer_exponential_error (Q H : ℂ[X])
    (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ) (R r : ℝ)
    (hl : IsDominantLayer Q R 0) (hRr : R < r)
    (hr : ∀ a ∈ poleSet Q, R < ‖a‖ → r < ‖a‖) :
    (fun n => layerCoefficient Q H A n - ((R:ℂ)⁻¹)^n*layerHead Q A R 0 n)
       =O[atTop] (fun n : ℕ => ((r:ℂ)⁻¹)^n) := by
  classical
  obtain ⟨hR,hmin,hmax,_⟩ := hl
  have hh : (fun n => ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
      (poleCoeffTerm a (A a j) j.val n - ((R:ℂ)⁻¹)^n*headTerm R a (A a j) j.val 0 n))
      =O[atTop] (fun n : ℕ => ((r:ℂ)⁻¹)^n) := by
    apply IsBigO.sum
    intro a ha
    apply IsBigO.sum
    intro j _
    by_cases he : ‖a‖=R
    · have hj := j.isLt
      have hjd := hmax a (Finset.mem_filter.mpr ⟨ha,he⟩)
      have hj' : j.val=0 := by omega
      apply IsBigO.of_bound 0
      exact Eventually.of_forall fun n => by
        simp [headTerm,he,hj',poleCoeffTerm,phase,mul_pow,← mul_assoc]
        have hRn : (R:ℂ)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR.ne')
        field_simp
        simp
    · have hlt : R < ‖a‖ := lt_of_le_of_ne (hmin a ha) (Ne.symm he)
      simpa [headTerm,he] using farther_raw_term r a (A a j) j.val (by linarith) (hr a ha hlt)
  apply hh.congr'
  · filter_upwards [eventually_ge_atTop (H.natDegree+1)] with n hn
    dsimp [layerCoefficient,layerHead]
    rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_add]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  · exact Eventually.of_forall fun _ => rfl

private theorem phase_eq_exp (R : ℝ) (a : ℂ) (θ : ℝ) (hR : 0 < R)
    (ha : a = (R:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)) (n : ℕ) :
    phase R a n = Complex.exp (-(n:ℂ)*Complex.I*(θ:ℂ)) := by
  have h : (R:ℂ)*a⁻¹ = Complex.exp (-((θ:ℂ)*Complex.I)) := by
    rw [ha,mul_inv_rev,Complex.exp_neg]
    have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp
  rw [phase,h,← Complex.exp_nat_mul]
  congr 1
  ring

def angularHead (Q : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (R : ℝ) (d : ℕ) (θ : ℂ → ℝ) (n : ℕ) : ℂ :=
  ∑ a ∈ highestRing Q R d, if h : d < poleMultiplicity Q a then
    A a ⟨d,h⟩/(d.factorial:ℂ)*Complex.exp (-(n:ℂ)*Complex.I*(θ a:ℂ)) else 0

/-- The actual phase factors are precisely the source's finite angular
sum over the highest-order principal poles, for any choices of arguments.
Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem angularHead_eq (Q : ℂ[X]) (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ)
    (R : ℝ) (d : ℕ) (θ : ℂ → ℝ) (hl : IsDominantLayer Q R d)
    (hθ : ∀ a ∈ highestRing Q R d, a = (R:ℂ)*Complex.exp ((θ a:ℂ)*Complex.I))
    (n : ℕ) :
    layerHead Q A R d n = angularHead Q A R d θ n := by
  classical
  obtain ⟨hR,_,hm,_⟩ := hl
  rw [layerHead,angularHead,highestRing,primaryRing,Finset.filter_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases he : ‖a‖=R
  · have hma := hm a (Finset.mem_filter.mpr ⟨ha,he⟩)
    by_cases hj : poleMultiplicity Q a = d+1
    · have hd : d < poleMultiplicity Q a := by omega
      let j0 : Fin (poleMultiplicity Q a) := ⟨d,hd⟩
      have hmem : a ∈ highestRing Q R d := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,he⟩,hj⟩
      rw [Fintype.sum_eq_single j0]
      · simp [headTerm,he,hj,j0,phase_eq_exp R a (θ a) hR (hθ a hmem)]
      · intro j hj0
        have h : j.val ≠ d := by intro he; apply hj0; exact Fin.ext he
        simp [headTerm,h]
    · simp only [he,hj,and_false,if_false]
      apply Finset.sum_eq_zero
      intro j _
      have h : j.val ≠ d := by have := j.isLt; omega
      simp [headTerm,h]
  · simp [headTerm,he]

/-- Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem actual_dominant_angles_exist (Q : ℂ[X]) (R : ℝ) (d : ℕ) :
    ∃ θ : ℂ → ℝ, ∀ a ∈ highestRing Q R d, a = (R:ℂ)*Complex.exp ((θ a:ℂ)*Complex.I) := by
  refine ⟨Complex.arg,?_⟩
  intro a ha
  have he := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  rw [← he,Complex.norm_mul_exp_arg_mul_I]

/-- Proposition 5.3, actual quotient and Taylor series; M is d+1.
The normalized additive remainder and the simple-layer exponential
remainder are both quantified over the actual root set.
Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem rational_dominant_layer_5_3 (P Q : ℂ[X]) (hQ0 : Q.eval 0 ≠ 0)
    (hcop : ∀ a : ℂ, P.eval a ≠ 0 ∨ Q.eval a ≠ 0) (hQnc : Q.degree ≠ 0) :
    ∃ H A R d, IsDominantLayer Q R d ∧
      (∀ z, Q.eval z ≠ 0 → rationalFunction P Q z =
        H.eval z + ∑ a ∈ poleSet Q, ∑ j : Fin (poleMultiplicity Q a),
          A a j/(1-z/a)^(j.val+1)) ∧
      HasFPowerSeriesAt (rationalFunction P Q)
        (FormalMultilinearSeries.ofScalars ℂ (layerCoefficient Q H A)) 0 ∧
      (∀ a ∈ highestRing Q R d, ∀ j : Fin (poleMultiplicity Q a),
        j.val=d → A a j ≠ 0) ∧
      (∃ θ : ℂ → ℝ, ∀ a ∈ highestRing Q R d, a = (R:ℂ)*Complex.exp ((θ a:ℂ)*Complex.I)) ∧
      (∀ θ : ℂ → ℝ, (∀ a ∈ highestRing Q R d, a = (R:ℂ)*Complex.exp ((θ a:ℂ)*Complex.I)) →
        (fun n => (R:ℂ)^n*layerCoefficient Q H A n/(n:ℂ)^d - angularHead Q A R d θ n)
          =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹)) ∧
      (d=0 → ∀ r : ℝ, R < r → (∀ a ∈ poleSet Q, R < ‖a‖ → r < ‖a‖) →
        ∀ θ : ℂ → ℝ, (∀ a ∈ highestRing Q R d, a = (R:ℂ)*Complex.exp ((θ a:ℂ)*Complex.I)) →
        (fun n => layerCoefficient Q H A n - ((R:ℂ)⁻¹)^n*angularHead Q A R d θ n)
          =O[atTop] (fun n : ℕ => ((r:ℂ)⁻¹)^n)) := by
  obtain ⟨hS,H,A,hpf,hser,htop,_⟩ := rational_partial_fraction_unique_5_2 P Q hQ0 hcop hQnc
  obtain ⟨R,d,hl⟩ := actual_dominant_layer_exists Q hQ0 hS
  refine ⟨H,A,R,d,hl,hpf,hser,?_,actual_dominant_angles_exist Q R d,?_,?_⟩
  · intro a ha j hj
    have hm := (Finset.mem_filter.mp ha).2
    have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have h := (htop a ha').1
    convert h using 2
    apply Fin.ext
    simp [Fin.val_rev,hm,hj]
  · intro θ hθ
    have hh := dominant_layer_normalized_error Q H A R d hl
    exact hh.congr' (Eventually.of_forall fun n => by
      dsimp only; rw [angularHead_eq Q A R d θ hl hθ])
      (Eventually.of_forall fun _ => rfl)
  · intro hd
    subst d
    intro r hRr hr θ hθ
    have hh := dominant_simple_layer_exponential_error Q H A R r hl hRr hr
    exact hh.congr' (Eventually.of_forall fun n => by
      dsimp only; rw [angularHead_eq Q A R 0 θ hl hθ])
      (Eventually.of_forall fun _ => rfl)

/-- The next larger radius, or infinity when there is no farther pole.
The intermediate-radius premise is exactly the source's strict inequality.
Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem next_farther_radius_exists (Q : ℂ[X]) (R : ℝ) :
    ∃ Rstar : WithTop ℝ,
      ((¬ ∃ a ∈ poleSet Q, R < ‖a‖) → Rstar=⊤) ∧
      ((∃ a ∈ poleSet Q, R < ‖a‖) →
        ∃ b ∈ poleSet Q, R < ‖b‖ ∧ Rstar=(‖b‖:WithTop ℝ) ∧
          ∀ a ∈ poleSet Q, R < ‖a‖ → ‖b‖ ≤ ‖a‖) ∧
      ∀ r : ℝ, (r:WithTop ℝ) < Rstar ↔ ∀ a ∈ poleSet Q, R < ‖a‖ → r < ‖a‖ := by
  classical
  let S := (poleSet Q).filter fun a => R < ‖a‖
  by_cases hS : S.Nonempty
  · let rs := (S.image norm).min' (hS.image norm)
    obtain ⟨b,hb,hbr⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image norm))
    have hb' : b ∈ poleSet Q ∧ R < ‖b‖ := Finset.mem_filter.mp hb
    change ‖b‖=rs at hbr
    have hmin : ∀ a ∈ poleSet Q, R < ‖a‖ → rs ≤ ‖a‖ := by
      intro a ha hRa
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hRa⟩,rfl⟩)
    refine ⟨(rs:WithTop ℝ),?_,?_,?_⟩
    · intro h
      exact (h ⟨b,hb'.1,hb'.2⟩).elim
    · intro _
      refine ⟨b,hb'.1,hb'.2,by rw [hbr],?_⟩
      simpa [hbr] using hmin
    · intro r
      simp only [WithTop.coe_lt_coe]
      exact ⟨fun hh a ha hra => hh.trans_le (hmin a ha hra),
        fun hh => hbr ▸ hh b hb'.1 hb'.2⟩
  · have he : ∀ a ∈ poleSet Q, ¬ R < ‖a‖ := by
      intro a ha hRa
      exact hS ⟨a,Finset.mem_filter.mpr ⟨ha,hRa⟩⟩
    refine ⟨⊤,fun _ => rfl,?_,?_⟩
    · rintro ⟨a,ha,hRa⟩
      exact (he a ha hRa).elim
    · intro r
      simp only [WithTop.coe_lt_top,true_iff]
      exact fun a ha hRa => (he a ha hRa).elim

/-- Exact eventual equality in the form of (5.3), no division by H_n.
Math Workspace anchor: h-d0c278c53eece3a2 -/
theorem dominant_layer_additive_form (Q H : ℂ[X])
    (A : (a : ℂ) → Fin (poleMultiplicity Q a) → ℂ) (R : ℝ) (d : ℕ) (θ : ℂ → ℝ)
    (hl : IsDominantLayer Q R d)
    (hθ : ∀ a ∈ highestRing Q R d, a = (R:ℂ)*Complex.exp ((θ a:ℂ)*Complex.I)) :
    ∃ e : ℕ → ℂ, e =O[atTop] (fun n : ℕ => (n:ℂ)⁻¹) ∧
      ∀ᶠ n : ℕ in atTop, layerCoefficient Q H A n =
        ((R:ℂ)⁻¹)^n*(n:ℂ)^d*(angularHead Q A R d θ n+e n) := by
  let e := fun n : ℕ => (R:ℂ)^n*layerCoefficient Q H A n/(n:ℂ)^d-
    angularHead Q A R d θ n
  refine ⟨e,?_,?_⟩
  · have hh := dominant_layer_normalized_error Q H A R d hl
    exact hh.congr' (Eventually.of_forall fun n => by
      dsimp [e]; rw [angularHead_eq Q A R d θ hl hθ]) (Eventually.of_forall fun _ => rfl)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hR : (R:ℂ) ≠ 0 := by exact_mod_cast hl.1.ne'
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
    dsimp [e]
    rw [inv_pow]
    field_simp
    ring

end MathLibrary.AnalyticCombinatorics

import MathLibrary.AnalyticCombinatorics.TreeDistanceExact
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.CDF

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory Set
open scoped Classical Topology ENNReal
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-4e08529b86095705 -/
def normalizedTreeDistance (n : ℕ) (a b : Fin n) (T : LabelledTree (Fin n)) : ℝ :=
  (actualTreeDistance T a b:ℝ)/Real.sqrt (n:ℝ)

/-- Math Workspace anchor: h-4e08529b86095705 -/
def distanceFirstLabel (n : ℕ) (hn : 2≤n) : Fin n := ⟨0,by omega⟩
/-- Math Workspace anchor: h-4e08529b86095705 -/
def distanceSecondLabel (n : ℕ) (hn : 2≤n) : Fin n := ⟨1,by omega⟩
/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceLabels_ne (n : ℕ) (hn : 2≤n) :
    distanceFirstLabel n hn ≠ distanceSecondLabel n hn := by
  intro h
  have hh := congrArg Fin.val h
  simp [distanceFirstLabel,distanceSecondLabel] at hh

/-- Math Workspace anchor: h-4e08529b86095705 -/
def normalizedDistanceTail (n : ℕ) (x : ℝ) : ℝ :=
  if hn : 2≤n then (uniformTreeProb n (fun T =>
    x<normalizedTreeDistance n (distanceFirstLabel n hn) (distanceSecondLabel n hn) T):ℝ)
  else 0

/-- Math Workspace anchor: h-4e08529b86095705 -/
def normalizedDistanceCDF (n : ℕ) (x : ℝ) : ℝ :=
  if hn : 2≤n then (uniformTreeProb n (fun T =>
    normalizedTreeDistance n (distanceFirstLabel n hn) (distanceSecondLabel n hn) T≤x):ℝ)
  else 1

/-- Math Workspace anchor: h-4e08529b86095705 -/
def distanceRayleighThreshold (n : ℕ) (x : ℝ) : ℕ := ⌊x*Real.sqrt (n:ℝ)⌋₊+1

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceRayleighThreshold_pos (n : ℕ) (x : ℝ) : 1≤distanceRayleighThreshold n x := by
  unfold distanceRayleighThreshold
  omega

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedTreeDistance_nonneg (n : ℕ) (a b : Fin n) (T : LabelledTree (Fin n)) :
    0≤normalizedTreeDistance n a b T := by
  unfold normalizedTreeDistance
  positivity

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedTreeDistance_gt_iff (n : ℕ) (hn : 2≤n) (a b : Fin n)
    (T : LabelledTree (Fin n)) (x : ℝ) (hx : 0≤x) :
    x<normalizedTreeDistance n a b T ↔ distanceRayleighThreshold n x≤actualTreeDistance T a b := by
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
  unfold normalizedTreeDistance distanceRayleighThreshold
  rw [lt_div_iff₀ hs,←Nat.floor_lt (mul_nonneg hx hs.le)]
  omega

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceTail_actual (n : ℕ) (hn : 2≤n) (a b : Fin n) (hab : a≠b) (x : ℝ) :
    normalizedDistanceTail n x=(uniformTreeProb n (fun T => x<normalizedTreeDistance n a b T):ℝ) := by
  rw [normalizedDistanceTail,dif_pos hn]
  by_cases hx : 0≤x
  · have hh (a b : Fin n) :
        (fun T => x<normalizedTreeDistance n a b T) =
        (fun T => distanceRayleighThreshold n x≤actualTreeDistance T a b) :=
      funext fun T => propext (normalizedTreeDistance_gt_iff n hn a b T x hx)
    rw [hh,hh]
    change (distanceTail n _ _ _ : ℝ)=(distanceTail n a b _ : ℝ)
    by_cases hd : distanceRayleighThreshold n x≤n
    · rw [distanceTail_exact n _ hn (distanceRayleighThreshold_pos n x) hd _ _ (distanceLabels_ne n hn),
        distanceTail_exact n _ hn (distanceRayleighThreshold_pos n x) hd a b hab]
    · rw [distanceTail_zero_of_ge n _ _ _ (by omega),distanceTail_zero_of_ge n a b _ (by omega)]
  · have hh (a b : Fin n) : (fun T => x<normalizedTreeDistance n a b T)=(fun _ => True) :=
      funext fun T => propext (iff_true_intro (lt_of_lt_of_le (lt_of_not_ge hx) (normalizedTreeDistance_nonneg n a b T)))
    rw [hh,hh]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceCDF_compl (n : ℕ) (x : ℝ) :
    normalizedDistanceCDF n x=1-normalizedDistanceTail n x := by
  by_cases hn : 2≤n
  · rw [normalizedDistanceCDF,normalizedDistanceTail,dif_pos hn,dif_pos hn]
    have h : (fun T => normalizedTreeDistance n (distanceFirstLabel n hn) (distanceSecondLabel n hn) T≤x)=
      (fun T => ¬x<normalizedTreeDistance n (distanceFirstLabel n hn) (distanceSecondLabel n hn) T) :=
      funext fun T => propext not_lt.symm
    rw [h,uniformTreeProb_compl n hn]
    push_cast
    rfl
  · simp [normalizedDistanceCDF,normalizedDistanceTail,hn]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceTail_nonneg (n : ℕ) (x : ℝ) : 0≤normalizedDistanceTail n x := by
  unfold normalizedDistanceTail
  split
  · exact_mod_cast uniformTreeProb_nonneg n _
  · exact le_rfl

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceTail_neg (n : ℕ) (hn : 2≤n) (x : ℝ) (hx : x<0) :
    normalizedDistanceTail n x=1 := by
  rw [normalizedDistanceTail,dif_pos hn,←realUniformTreeMean_indicator]
  have h : (fun T => if x<normalizedTreeDistance n (distanceFirstLabel n hn) (distanceSecondLabel n hn) T
      then (1:ℝ) else 0)=(fun _ => 1) := funext fun T => if_pos
        (hx.trans_le (normalizedTreeDistance_nonneg n _ _ T))
  rw [h,realUniformTreeMean_const n hn]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceTail_product (n : ℕ) (hn : 2≤n) (x : ℝ) (hx : 0≤x) :
    normalizedDistanceTail n x =
      if distanceRayleighThreshold n x≤n then
        (distanceTailProduct n (distanceRayleighThreshold n x):ℝ) else 0 := by
  rw [normalizedDistanceTail,dif_pos hn]
  have h : (fun T => x<normalizedTreeDistance n (distanceFirstLabel n hn) (distanceSecondLabel n hn) T)
    = (fun T => distanceRayleighThreshold n x≤actualTreeDistance T (distanceFirstLabel n hn) (distanceSecondLabel n hn)) :=
    funext fun T => propext (normalizedTreeDistance_gt_iff n hn _ _ T x hx)
  rw [h]
  change (distanceTail n _ _ _ : ℝ)=_
  split
  · rw [distanceTail_exact n _ hn (distanceRayleighThreshold_pos n x) (by assumption) _ _ (distanceLabels_ne n hn)]
  · rw [distanceTail_zero_of_ge n _ _ _ (by omega)]
    norm_num

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem rayleighThreshold_rounding (n : ℕ) (x : ℝ) (hx : 0≤x) :
    x*Real.sqrt (n:ℝ)<(distanceRayleighThreshold n x:ℝ) ∧
      (distanceRayleighThreshold n x:ℝ)≤x*Real.sqrt (n:ℝ)+1 := by
  unfold distanceRayleighThreshold
  push_cast
  exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le (mul_nonneg hx (Real.sqrt_nonneg (n:ℝ)))) _⟩

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceRealProduct (n d : ℕ) :
    (distanceTailProduct n d:ℝ)=∏ j∈range (d-1),(1-(2+(j:ℝ))/(n:ℝ)) := by
  simp [distanceTailProduct,Rat.cast_prod]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceSumFactors (d : ℕ) (hd : 1≤d) :
    (∑ j∈range (d-1), (2+(j:ℝ)))=(d:ℝ)*((d:ℝ)+1)/2-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1+(k+1)-1=(1+k-1)+1 := by omega
    rw [h1,sum_range_succ,ih (by omega)]
    have h2 : 1+k-1=k := by omega
    rw [h2]
    push_cast
    ring

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceProduct_gaussian_bound (n d : ℕ) (hn : 2≤n) (hd : 1≤d) (hdn : d≤n) :
    (distanceTailProduct n d:ℝ)≤Real.exp (1/(n:ℝ)-(d:ℝ)*((d:ℝ)+1)/(2*(n:ℝ))) := by
  have hn0 : (n:ℝ)>0 := by positivity
  rw [distanceRealProduct]
  calc
    _ ≤ ∏ j∈range (d-1), Real.exp (-((2+(j:ℝ))/(n:ℝ))) := by
      apply Finset.prod_le_prod
      · intro j hj
        have hj' : j+2≤n := by have := mem_range.mp hj; omega
        have hj'' : 2+(j:ℝ)≤n := by exact_mod_cast (by omega : 2+j≤n)
        exact sub_nonneg.mpr ((div_le_one hn0).mpr hj'')
      · intro j hj
        exact Real.one_sub_le_exp_neg _
    _ = Real.exp (1/(n:ℝ)-(d:ℝ)*((d:ℝ)+1)/(2*(n:ℝ))) := by
      rw [←Real.exp_sum]
      congr 1
      simp_rw [←neg_div]
      rw [←sum_div, sum_neg_distrib,distanceSumFactors d hd]
      ring

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceTail_gaussian_bound (n : ℕ) (x : ℝ) (hx : 0≤x) :
    normalizedDistanceTail n x≤Real.exp 1*Real.exp (-x^2/2) := by
  by_cases hn : 2≤n
  · rw [normalizedDistanceTail_product n hn x hx]
    split
    · let d := distanceRayleighThreshold n x
      have hd : 1≤d := distanceRayleighThreshold_pos n x
      have hdn : d≤n := by assumption
      have hn0 : (n:ℝ)>0 := by positivity
      have hs := Real.sq_sqrt hn0.le
      have hround := (rayleighThreshold_rounding n x hx).1
      have hdsq : x^2*(n:ℝ)≤(d:ℝ)^2 := by
        have hnon : 0≤x*Real.sqrt (n:ℝ) := by positivity
        have hsq := pow_le_pow_left₀ hnon hround.le 2
        calc
          _ = (x*Real.sqrt (n:ℝ))^2 := by rw [mul_pow,hs]
          _ ≤ _ := hsq
      have hinv : 1/(n:ℝ)≤1 := (div_le_one hn0).2 (by exact_mod_cast (show 1≤n by omega))
      rw [←Real.exp_add]
      apply (distanceProduct_gaussian_bound n d hn hd hdn).trans
      apply Real.exp_le_exp.mpr
      have hm : x^2/2≤(d:ℝ)*((d:ℝ)+1)/(2*(n:ℝ)) := by
        apply (le_div_iff₀ (by positivity : 0<2*(n:ℝ))).2
        nlinarith [show 0≤(d:ℝ) from Nat.cast_nonneg d]
      linarith
    · positivity
  · simp [normalizedDistanceTail,hn]; positivity

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceThreshold_sqrt_limit (x : ℝ) (hx : 0≤x) :
    Tendsto (fun n : ℕ => (distanceRayleighThreshold n x:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 x) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  have htop : Tendsto (fun n : ℕ => x+(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs0 : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    exact (le_div_iff₀ hs0).2 (rayleighThreshold_rounding n x hx).1.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs0 : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    apply (div_le_iff₀ hs0).2
    rw [add_mul,inv_mul_cancel₀ hs0.ne']
    exact (rayleighThreshold_rounding n x hx).2

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceThreshold_n_limit (x : ℝ) (hx : 0≤x) :
    Tendsto (fun n : ℕ => (distanceRayleighThreshold n x:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  have hm := (distanceThreshold_sqrt_limit x hx).mul hi
  rw [mul_zero] at hm
  apply hm.congr' (Eventually.of_forall fun n => ?_)
  dsimp
  rw [div_eq_mul_inv,mul_assoc,←mul_inv,←pow_two,Real.sq_sqrt (Nat.cast_nonneg n),div_eq_mul_inv]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceThreshold_square_limit (x : ℝ) (hx : 0≤x) :
    Tendsto (fun n : ℕ => (distanceRayleighThreshold n x:ℝ)^2/(n:ℝ)) atTop (𝓝 (x^2)) := by
  have h := (distanceThreshold_sqrt_limit x hx).pow 2
  apply h.congr' (Eventually.of_forall fun n => ?_)
  dsimp
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceThreshold_cube_limit (x : ℝ) (hx : 0≤x) :
    Tendsto (fun n : ℕ => (distanceRayleighThreshold n x:ℝ)^3/(n:ℝ)^2) atTop (𝓝 0) := by
  have h := (distanceThreshold_square_limit x hx).mul (distanceThreshold_n_limit x hx)
  rw [mul_zero] at h
  apply h.congr' (Eventually.of_forall fun n => ?_)
  dsimp
  rw [div_mul_div_comm]
  ring

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceThreshold_half_eventually (x : ℝ) (hx : 0≤x) :
    ∀ᶠ n : ℕ in atTop, 2≤n ∧ (distanceRayleighThreshold n x:ℝ)/(n:ℝ)≤1/2 := by
  have h := distanceThreshold_n_limit x hx
  filter_upwards [eventually_ge_atTop 2,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hn'
  exact ⟨hn,hn'.le⟩

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceProduct_pos (n d : ℕ) (hdn : d<n) : 0<(distanceTailProduct n d:ℝ) := by
  rw [distanceRealProduct]
  apply Finset.prod_pos
  intro j hj
  have hj' : j+2<n := by have := mem_range.mp hj; omega
  have hj'' : 2+(j:ℝ)<n := by exact_mod_cast (by omega : 2+j<n)
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n)).2 hj'')

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem rayleigh_log_error {v : ℝ} (hv : 0≤v) (hv' : v≤1/2) :
    |Real.log (1-v)+v|≤2*v^2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=v)
    (by rw [abs_of_nonneg hv]; linarith) 1
  norm_num [sum_range_succ,abs_of_nonneg hv] at h
  rw [add_comm] at h
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0<1-v)).2
  nlinarith [mul_nonneg (sq_nonneg v) (show 0≤1-2*v by linarith)]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceProduct_log_error (n d : ℕ) (hn : 2≤n) (hd : 1≤d)
    (hh : (d:ℝ)/(n:ℝ)≤1/2) :
    |Real.log (distanceTailProduct n d:ℝ)+((d:ℝ)*((d:ℝ)+1)/2-1)/(n:ℝ)|≤2*(d:ℝ)^3/(n:ℝ)^2 := by
  have hn0 : 0<(n:ℝ) := by positivity
  have hj (j : ℕ) (hj : j∈range (d-1)) : (2+(j:ℝ))/(n:ℝ)≤(d:ℝ)/(n:ℝ) := by
    apply div_le_div_of_nonneg_right _ hn0.le
    exact_mod_cast (show 2+j≤d by have := mem_range.mp hj; omega)
  rw [distanceRealProduct,Real.log_prod (fun j hj' => sub_ne_zero.mpr (by
    have := (hj j hj').trans hh
    linarith))]
  rw [←distanceSumFactors d hd,sum_div,←sum_add_distrib]
  calc
    _ ≤ ∑ j∈range (d-1), |Real.log (1-(2+(j:ℝ))/(n:ℝ))+(2+(j:ℝ))/(n:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈range (d-1), 2*((d:ℝ)/(n:ℝ))^2 := by
      apply sum_le_sum
      intro j hj'
      have h0 : 0≤(2+(j:ℝ))/(n:ℝ) := by positivity
      exact (rayleigh_log_error h0 ((hj j hj').trans hh)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (hj j hj') 2) (by norm_num))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hd]
      have hdp : 0≤((d:ℝ)/(n:ℝ))^2 := sq_nonneg _
      calc
        _ ≤ (d:ℝ)*(2*((d:ℝ)/(n:ℝ))^2) := by gcongr; norm_num
        _ = _ := by ring

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem distanceThreshold_exponent_limit (x : ℝ) (hx : 0≤x) :
    Tendsto (fun n : ℕ => -(((distanceRayleighThreshold n x:ℝ)*((distanceRayleighThreshold n x:ℝ)+1)/2-1)/(n:ℝ)))
      atTop (𝓝 (-x^2/2)) := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (((distanceThreshold_square_limit x hx).add (distanceThreshold_n_limit x hx)).div_const 2).sub hi
  have hn := h.neg
  simp only [add_zero,sub_zero] at hn
  rw [show -(x^2/2) = -x^2/2 by ring] at hn
  apply hn.congr' (Eventually.of_forall fun n => ?_)
  dsimp
  ring

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceTail_tendsto (x : ℝ) (hx : 0≤x) :
    Tendsto (fun n : ℕ => normalizedDistanceTail n x) atTop (𝓝 (Real.exp (-x^2/2))) := by
  let d := fun n => distanceRayleighThreshold n x
  let a := fun n : ℕ => -(((d n:ℝ)*((d n:ℝ)+1)/2-1)/(n:ℝ))
  let err := fun n : ℕ => 2*(d n:ℝ)^3/(n:ℝ)^2
  have ha : Tendsto a atTop (𝓝 (-x^2/2)) := distanceThreshold_exponent_limit x hx
  have he : Tendsto err atTop (𝓝 0) := by
    have h := (distanceThreshold_cube_limit x hx).const_mul 2
    rw [mul_zero] at h
    apply h.congr' (Eventually.of_forall fun n => ?_)
    dsimp [err,d]
    ring
  have hlow : Tendsto (fun n => a n-err n) atTop (𝓝 (-x^2/2)) := by simpa using ha.sub he
  have hhigh : Tendsto (fun n => a n+err n) atTop (𝓝 (-x^2/2)) := by simpa using ha.add he
  have hlog : Tendsto (fun n => Real.log (distanceTailProduct n (d n):ℝ)) atTop (𝓝 (-x^2/2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    · filter_upwards [distanceThreshold_half_eventually x hx] with n hn
      have h := (abs_le.mp (distanceProduct_log_error n (d n) hn.1 (distanceRayleighThreshold_pos n x) hn.2)).1
      dsimp [a,err]
      linarith
    · filter_upwards [distanceThreshold_half_eventually x hx] with n hn
      have h := (abs_le.mp (distanceProduct_log_error n (d n) hn.1 (distanceRayleighThreshold_pos n x) hn.2)).2
      dsimp [a,err]
      linarith
  have h := Real.continuous_exp.continuousAt.tendsto.comp hlog
  apply h.congr'
  filter_upwards [distanceThreshold_half_eventually x hx] with n hn
  have hn0 : (0:ℝ)<n := by have := hn.1; positivity
  have hd : d n<n := by
    have hh := (div_le_iff₀ hn0).mp hn.2
    exact_mod_cast (show (d n:ℝ)<n by linarith)
  dsimp
  rw [Real.exp_log (distanceProduct_pos n (d n) hd),normalizedDistanceTail_product n hn.1 x hx,if_pos (show d n≤n by omega)]

/-- Math Workspace anchor: h-4e08529b86095705 -/
def actualRayleighVariable (u : ℝ) : ℝ := Real.sqrt (-2*Real.log u)

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem actualRayleighVariable_measurable : Measurable actualRayleighVariable :=
  Real.continuous_sqrt.measurable.comp (measurable_const.mul Real.measurable_log)

/-- Math Workspace anchor: h-4e08529b86095705 -/
def actualRayleighMeasure : Measure ℝ :=
  Measure.map actualRayleighVariable (volume.restrict (Ioo 0 1))

/-- Math Workspace anchor: h-4e08529b86095705 -/
instance actualRayleighMeasure_probability : IsProbabilityMeasure actualRayleighMeasure :=
  ⟨by rw [actualRayleighMeasure,Measure.map_apply actualRayleighVariable_measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]; norm_num⟩

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem actualRayleighMeasure_nonnegative :
    actualRayleighMeasure (Iio 0)=0 := by
  rw [actualRayleighMeasure,Measure.map_apply actualRayleighVariable_measurable measurableSet_Iio]
  have he : actualRayleighVariable ⁻¹' Iio 0=∅ := by
    ext u
    simp [actualRayleighVariable,not_lt.mpr (Real.sqrt_nonneg _)]
  rw [he,measure_empty]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem actualRayleighMeasure_tail (x : ℝ) (hx : 0≤x) :
    actualRayleighMeasure (Ioi x)=ENNReal.ofReal (Real.exp (-x^2/2)) := by
  rw [actualRayleighMeasure,Measure.map_apply actualRayleighVariable_measurable measurableSet_Ioi,
    Measure.restrict_apply (actualRayleighVariable_measurable measurableSet_Ioi)]
  have hle : Real.exp (-x^2/2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have he : actualRayleighVariable ⁻¹' Ioi x ∩ Ioo 0 1=Ioo 0 (Real.exp (-x^2/2)) := by
    ext u
    simp only [mem_inter_iff,Set.mem_preimage,Set.mem_Ioi,Set.mem_Ioo,actualRayleighVariable]
    constructor
    · rintro ⟨h,hu,hu1⟩
      refine ⟨hu,(Real.log_lt_iff_lt_exp hu).mp ?_⟩
      have hh := (Real.lt_sqrt hx).mp h
      linarith [hh]
    · rintro ⟨hu,hu'⟩
      refine ⟨(Real.lt_sqrt hx).mpr ?_,hu,hu'.trans_le hle⟩
      have hh := (Real.log_lt_iff_lt_exp hu).mpr hu'
      linarith
  rw [he,Real.volume_Ioo,sub_zero]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem actualRayleighMeasure_cdf (x : ℝ) :
    ProbabilityTheory.cdf actualRayleighMeasure x=
      if 0≤x then 1-Real.exp (-x^2/2) else 0 := by
  rw [ProbabilityTheory.cdf_eq_real]
  by_cases hx : 0≤x
  · rw [if_pos hx,←compl_Ioi,measureReal_compl measurableSet_Ioi]
    simp [Measure.real,actualRayleighMeasure_tail x hx,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  · rw [if_neg hx]
    unfold Measure.real
    have hle : actualRayleighMeasure (Iic x)≤actualRayleighMeasure (Iio 0) :=
      measure_mono (fun u hu => lt_of_le_of_lt hu (lt_of_not_ge hx))
    rw [actualRayleighMeasure_nonnegative] at hle
    have he : actualRayleighMeasure (Iic x)=0 := le_antisymm hle bot_le
    rw [he,ENNReal.toReal_zero]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem actualRayleighMeasure_cdf_continuous :
    Continuous (fun x => ProbabilityTheory.cdf actualRayleighMeasure x) := by
  have he : (fun x => ProbabilityTheory.cdf actualRayleighMeasure x)=
      (fun x : ℝ => 1-Real.exp (-(max x 0)^2/2)) := by
    funext x
    rw [actualRayleighMeasure_cdf]
    by_cases hx : 0≤x
    · simp [hx]
    · simp [hx,max_eq_right (le_of_not_ge hx)]
  rw [he]
  fun_prop

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceCDF_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => normalizedDistanceCDF n x) atTop
      (𝓝 (ProbabilityTheory.cdf actualRayleighMeasure x)) := by
  rw [actualRayleighMeasure_cdf]
  by_cases hx : 0≤x
  · rw [if_pos hx]
    simp_rw [normalizedDistanceCDF_compl]
    exact tendsto_const_nhds.sub (normalizedDistanceTail_tendsto x hx)
  · rw [if_neg hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [normalizedDistanceCDF_compl,normalizedDistanceTail_neg n hn x (lt_of_not_ge hx),sub_self]

/-- Math Workspace anchor: h-4e08529b86095705 -/
def normalizedDistanceMoment (n k : ℕ) : ℝ :=
  if hn : 2≤n then realUniformTreeMean n (fun T =>
    normalizedTreeDistance n (distanceFirstLabel n hn) (distanceSecondLabel n hn) T^(k+1)) else 0

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem nonnegative_power_tail_integrable (k : ℕ) (y : ℝ) :
    Integrable (fun x : ℝ => ((k+1:ℕ):ℝ)*x^k*(if x<y then 1 else 0))
      (volume.restrict (Ioi 0)) := by
  let f := fun x : ℝ => ((k+1:ℕ):ℝ)*x^k
  have hf : Continuous f := by fun_prop
  have hi : Integrable (Set.indicator (Ioo 0 y) f) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply hi.restrict.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hx0 : 0<x := hx
  by_cases h : x<y
  · simp [f,h,not_le.mpr hx0]
  · simp [f,h]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem nonnegative_power_tail_integral (k : ℕ) {y : ℝ} (hy : 0≤y) :
    (∫ x in Ioi (0:ℝ), ((k+1:ℕ):ℝ)*x^k*(if x<y then 1 else 0)) = y^(k+1) := by
  let f := fun x : ℝ => ((k+1:ℕ):ℝ)*x^k
  have hh : (fun x : ℝ => ((k+1:ℕ):ℝ)*x^k*(if x<y then 1 else 0))=
      (Iio y).indicator f := by
    funext x
    by_cases h : x<y <;> simp [f,h,Set.indicator]
  rw [hh,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  have he : Iio y ∩ Ioi 0=Ioo 0 y := by ext x; simp [and_comm]
  rw [he,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hy]
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num [Nat.cast_add]
  have hk : (k:ℝ)+1≠0 := by positivity
  field_simp

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceTail_sum (n : ℕ) (hn : 2≤n) (x : ℝ) :
    normalizedDistanceTail n x =
      (∑ T : LabelledTree (Fin n), if x<normalizedTreeDistance n (distanceFirstLabel n hn)
        (distanceSecondLabel n hn) T then 1 else 0)/(labelledTreeCount n:ℝ) := by
  rw [normalizedDistanceTail,dif_pos hn,←realUniformTreeMean_indicator,realUniformTreeMean]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceMoment_layer_cake (n k : ℕ) :
    normalizedDistanceMoment n k=
      ∫ x in Ioi (0:ℝ), ((k+1:ℕ):ℝ)*x^k*normalizedDistanceTail n x := by
  by_cases hn : 2≤n
  · rw [normalizedDistanceMoment,dif_pos hn,realUniformTreeMean]
    let f := fun (T : LabelledTree (Fin n)) (x : ℝ) =>
      ((k+1:ℕ):ℝ)*x^k*(if x<normalizedTreeDistance n (distanceFirstLabel n hn)
        (distanceSecondLabel n hn) T then 1 else 0)
    have he : (fun x : ℝ => ((k+1:ℕ):ℝ)*x^k*normalizedDistanceTail n x)=
        (fun x : ℝ => (∑ T,f T x)/(labelledTreeCount n:ℝ)) := by
      funext x
      rw [normalizedDistanceTail_sum n hn,←mul_div_assoc,mul_sum]
    rw [he,integral_div,integral_finset_sum univ (fun T _ =>
      nonnegative_power_tail_integrable k (normalizedTreeDistance n _ _ T))]
    congr 1
    apply sum_congr rfl
    intro T hT
    exact (nonnegative_power_tail_integral k (normalizedTreeDistance_nonneg n _ _ T)).symm
  · simp [normalizedDistanceMoment,normalizedDistanceTail,hn]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceMoment_integrand_measurable (n k : ℕ) :
    Measurable (fun x : ℝ => ((k+1:ℕ):ℝ)*x^k*normalizedDistanceTail n x) := by
  by_cases hn : 2≤n
  · simp_rw [normalizedDistanceTail_sum n hn]
    apply Measurable.mul (by fun_prop)
    apply Measurable.div _ measurable_const
    apply Finset.measurable_sum
    intro T hT
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · simp [normalizedDistanceTail,hn]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem rayleighMoment_integrable (k : ℕ) :
    Integrable (fun x : ℝ => ((k+1:ℕ):ℝ)*x^k*Real.exp (-x^2/2))
      (volume.restrict (Ioi 0)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=2) (s:=(k:ℝ)) (b:=1/2)
    (by linarith [Nat.cast_nonneg (α:=ℝ) k] : -1<(k:ℝ)) (by norm_num) (by norm_num)
  have he : (fun x : ℝ => x^(k:ℝ)*Real.exp (-(1/2)*x^(2:ℝ)))=
      (fun x : ℝ => x^k*Real.exp (-x^2/2)) := by
    funext x
    rw [Real.rpow_natCast,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
    congr 2
    ring
  rw [he] at h
  convert h.const_mul ((k+1:ℕ):ℝ) using 1
  ext x
  ring

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceMoment_tendsto_integral (k : ℕ) :
    Tendsto (fun n : ℕ => normalizedDistanceMoment n k) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), ((k+1:ℕ):ℝ)*x^k*Real.exp (-x^2/2))) := by
  simp_rw [normalizedDistanceMoment_layer_cake]
  let bound := fun x : ℝ => Real.exp 1*(((k+1:ℕ):ℝ)*x^k*Real.exp (-x^2/2))
  apply tendsto_integral_of_dominated_convergence bound
  · exact fun n => (normalizedDistanceMoment_integrand_measurable n k).aestronglyMeasurable
  · exact (rayleighMoment_integrable k).const_mul _
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx0 : 0<x := hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by
      exact mul_nonneg (by positivity) (normalizedDistanceTail_nonneg n x))]
    dsimp [bound]
    calc
      _ ≤ ((k+1:ℕ):ℝ)*x^k*(Real.exp 1*Real.exp (-x^2/2)) :=
        mul_le_mul_of_nonneg_left (normalizedDistanceTail_gaussian_bound n x hx0.le) (by positivity)
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (normalizedDistanceTail_tendsto x (le_of_lt hx)).const_mul _

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem rayleighMoment_first :
    (∫ x in Ioi (0:ℝ), ((0+1:ℕ):ℝ)*x^0*Real.exp (-x^2/2))=Real.sqrt (Real.pi/2) := by
  simp only [zero_add,Nat.cast_one,pow_zero,mul_one,one_mul]
  have h := integral_gaussian_Ioi (1/2)
  have he : (fun x : ℝ => Real.exp (-(1/2)*x^2))=(fun x : ℝ => Real.exp (-x^2/2)) := by
    funext x
    congr 1
    ring
  rw [he] at h
  rw [h]
  have hp := Real.pi_pos
  have hsq := Real.sq_sqrt (show 0≤Real.pi/2 by positivity)
  have hs := Real.sq_sqrt (show 0≤Real.pi/(1/2) by positivity)
  have heq : Real.sqrt (Real.pi/(1/2))/2=Real.sqrt (Real.pi/2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,hs,hsq]
    ring
  exact heq

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem rayleighMoment_second :
    (∫ x in Ioi (0:ℝ), ((1+1:ℕ):ℝ)*x^1*Real.exp (-x^2/2))=2 := by
  have h := integral_comp_rpow_Ioi_of_pos (g:=fun u : ℝ => Real.exp (-u/2)) (p:=2) (by norm_num)
  have he : (fun x : ℝ => ((2:ℝ)*x^((2:ℝ)-1)) • Real.exp (-(x^(2:ℝ))/2))=
      (fun x : ℝ => ((1+1:ℕ):ℝ)*x^1*Real.exp (-x^2/2)) := by
    funext x
    norm_num [Real.rpow_two,Real.rpow_one,smul_eq_mul]
  rw [he] at h
  rw [h]
  have he' : (fun u : ℝ => Real.exp (-u/2))=(fun u : ℝ => u^(1-(1:ℝ))*Real.exp (-((1/2)*u))) := by
    funext u
    norm_num [Real.rpow_zero]
    ring
  rw [he',Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1) (r:=1/2) (by norm_num) (by norm_num)]
  norm_num [Real.Gamma_one]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceMoment_first_limit :
    Tendsto (fun n : ℕ => normalizedDistanceMoment n 0) atTop (𝓝 (Real.sqrt (Real.pi/2))) := by
  have h := normalizedDistanceMoment_tendsto_integral 0
  rw [rayleighMoment_first] at h
  exact h

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceMoment_second_limit :
    Tendsto (fun n : ℕ => normalizedDistanceMoment n 1) atTop (𝓝 2) := by
  have h := normalizedDistanceMoment_tendsto_integral 1
  rw [rayleighMoment_second] at h
  exact h

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceCDF_actual (n : ℕ) (hn : 2≤n) (a b : Fin n) (hab : a≠b) (x : ℝ) :
    normalizedDistanceCDF n x=(uniformTreeProb n (fun T => normalizedTreeDistance n a b T≤x):ℝ) := by
  rw [normalizedDistanceCDF_compl,normalizedDistanceTail_actual n hn a b hab]
  have he : (fun T => normalizedTreeDistance n a b T≤x)=(fun T => ¬x<normalizedTreeDistance n a b T) :=
    funext fun T => propext not_lt.symm
  rw [he,uniformTreeProb_compl n hn]
  push_cast
  rfl

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceMoment_actual (n k : ℕ) (hn : 2≤n) (a b : Fin n) (hab : a≠b) :
    normalizedDistanceMoment n k=realUniformTreeMean n (fun T => normalizedTreeDistance n a b T^(k+1)) := by
  obtain ⟨e,ha,hb⟩ := degreePair_relabel_exists (distanceLabels_ne n hn) hab
  rw [normalizedDistanceMoment,dif_pos hn,realUniformTreeMean,realUniformTreeMean]
  congr 1
  apply Fintype.sum_equiv (labelledTree_relabel e)
  intro T
  simp only [normalizedTreeDistance]
  rw [←ha,←hb,actualTreeDistance_relabel]

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem normalizedDistanceMoment_raw (n k : ℕ) (hn : 2≤n) (a b : Fin n) (hab : a≠b) :
    normalizedDistanceMoment n k=
      realUniformTreeMean n (fun T => (actualTreeDistance T a b:ℝ)^(k+1))/(Real.sqrt (n:ℝ))^(k+1) := by
  rw [normalizedDistanceMoment_actual n k hn a b hab,realUniformTreeMean,realUniformTreeMean]
  simp_rw [normalizedTreeDistance,div_pow,←sum_div]
  ring

/-- Math Workspace anchor: h-4e08529b86095705 -/
def scaledDistanceMean (n : ℕ) : ℝ :=
  if hn : 2≤n then realUniformTreeMean n (fun T =>
      (actualTreeDistance T (distanceFirstLabel n hn) (distanceSecondLabel n hn):ℝ))/Real.sqrt (n:ℝ) else 0

/-- Math Workspace anchor: h-4e08529b86095705 -/
def scaledDistanceSecondMean (n : ℕ) : ℝ :=
  if hn : 2≤n then realUniformTreeMean n (fun T =>
      (actualTreeDistance T (distanceFirstLabel n hn) (distanceSecondLabel n hn):ℝ)^2)/(n:ℝ) else 0

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem scaledDistanceMean_rayleigh_limit :
    Tendsto scaledDistanceMean atTop (𝓝 (Real.sqrt (Real.pi/2))) := by
  apply normalizedDistanceMoment_first_limit.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [scaledDistanceMean,dif_pos hn,normalizedDistanceMoment_raw n 0 hn _ _ (distanceLabels_ne n hn)]
  simp

/-- Math Workspace anchor: h-4e08529b86095705 -/
theorem scaledDistanceSecondMean_rayleigh_limit :
    Tendsto scaledDistanceSecondMean atTop (𝓝 2) := by
  apply normalizedDistanceMoment_second_limit.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [scaledDistanceSecondMean,dif_pos hn,normalizedDistanceMoment_raw n 1 hn _ _ (distanceLabels_ne n hn)]
  norm_num [Real.sq_sqrt (Nat.cast_nonneg n)]

end
end MathLibrary.AnalyticCombinatorics
